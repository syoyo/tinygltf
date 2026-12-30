import GlTF.C.Proofs.T7Embedded

/-! Model buffer serializer (331). Only the branch that embeds data needs
    a readable payload. An explicit URI takes precedence. -/
namespace GlTF.C.Proofs.Convert.Record.ModelBuffer
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def data := Expr.load .ptr (.field (get 24) 0)
def count := intE IntTy.u64 (.field (get 24) 8)
def length := Expr.cond (load64 16) (load64 16) count
def hasUri := Expr.land (.load .ptr (.field (get 40) 0))
  (.bin .gt (some IntTy.u32) (intE IntTy.u32 (.field (get 40) 8)) (.cast IntTy.u32 zero))
def embedTest := Expr.land (.land (.var 2) data) (.bin .gt (some IntTy.u64) count zero64)
def embedStmt (dst : Nat) := Stmt.callS (some (dst+1)) 339 [.var dst,data,count]
def choose (dst : Nat) := Stmt.ite hasUri (strStmt dst 4719 (get 40))
  (.ite embedTest (embedStmt dst) .skip)

def Payload (m : Mem) (p : Val) (v : Write.WBuffer) :=
  let bs := Write.bufBytes v
  (Load m p data .null ∧ bs = []) ∨
  ∃ ib io, Load m p data (.ptr ib io) ∧ v.core.dataCount.toNat = bs.length ∧
    (bs ≠ [] → Slice m ib io bs ∧ bs.length < 4611686018427387904)

structure Source (m : Mem) (p : Val) (fuel embed : Nat) (v : Write.WBuffer) : Prop where
  name : StringAt m p (get 0) v.name
  length : Load m p (load64 16) (.int IntTy.u64 v.core.byteLength.toNat)
  count : Load m p ModelBuffer.count (.int IntTy.u64 v.core.dataCount.toNat)
  uri : StringAt m p (get 40) v.uri
  payload : v.uri = [] → embed ≠ 0 → Payload m p v
  ext : ExtAt m p fuel (get 56) v.ext

variable {m : Mem} {p : Val} {fuel embed b depth wd : Nat} {v : Write.WBuffer} {c : Ctx}
  {fs : Fields} {r : Stmt} {w : Value}

theorem selected (src : Source m p fuel embed v) :
    Load m p length (.int IntTy.u64
      (if v.core.byteLength = 0 then v.core.dataCount else v.core.byteLength).toNat) := by
  intro n l rd hp
  have eq : v.core.byteLength = 0 ↔ v.core.byteLength.toNat = 0 := UInt64.toNat_inj.symm
  split
  · next h => exact EvE.cond (bc := false) (src.length rd hp) (by simp [truthy,eq.mp h]) (src.count rd hp)
  · next h => exact EvE.cond (bc := true) (src.length rd hp) (by simp [truthy,mt eq.mpr h]) (src.length rd hp)

theorem uriTest {bs : Bytes} (src : StringAt m p (get 40) bs) :
    Load m p hasUri (boolVal (decide (bs ≠ []))) := by
  intro n l rd hp
  obtain ⟨a,o,addr,field⟩ := src
  obtain ⟨cell,q,sb,so,buf,h,_⟩ := stringNow field rd
  have base := evFieldShift (off := 0) (addr rd hp) h.block (by have := h.data.1; omega)
  rcases h.source.address with e | ⟨e,_,_,hl⟩
  · subst q
    obtain ⟨hb,ho,hf⟩ := h.bounds (by simp)
    have cmp := evalBin_gt_u32 bs.length 0 hf.2.2 (by decide)
    have eq : bs.length > 0 ↔ bs ≠ [] := List.length_pos_iff
    simp only [eq] at cmp
    exact EvE.land_true (evLoadPtrK base h.block h.data hb ho) rfl
      (EvE.bin (evLoadU32Fld (evFieldShift (addr rd hp) h.block (by have := hf.1; omega))
        h.block hf) (EvE.cast (EvE.const _) rfl) cmp) (truthy_boolVal _)
  · subst q
    have eq := List.length_eq_zero_iff.mp hl
    subst bs
    exact EvE.land_false (evLoadNullAt base h.block h.data) rfl

theorem embeddedStep {ib io : Nat} {bs : Bytes} (room : c.depth < 65536)
    (lit : c.orig 4096 = some Gen.literals) (ptr : Load c.orig c.p data (.ptr ib io))
    (len : Load c.orig c.p count (.int IntTy.u64 bs.length)) (src : Slice c.orig ib io bs)
    (small : bs.length < 4611686018427387904) (ne : str "uri" ∉ names fs) (size : fs.length ≤ 16) :
    Step c (emitted fs) (embedStmt c.dst) (emitted (add fs "uri" (some (.string (Uri.bytes bs))))) := by
  apply basic ne size
  intro ref m l rd vars h limit
  have read := rd.trans h.reads
  obtain ⟨blk,hm,space,slice⟩ := src.data
  exact Uri.embedded h room ((rd _ (by decide) (by simp [lit])).trans lit) limit
    (ib := ib) (io := io) (bs := bs)
    ⟨⟨_,(read _ src.low (by simp [hm])).trans hm,space,slice⟩,src.low,src.size⟩ small
    (.cons (.var vars.dest) (.cons (ptr read vars.input) (.cons (len read vars.input) .nil)))

theorem uriTail (dst : c.dst = 3) (room : c.depth < 65536) (lit : c.orig 4096 = some Gen.literals)
    (src : Source c.orig c.p fuel c.embed v) (ne : str "uri" ∉ names fs) (size : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "uri" (Write.oStr (Write.bufUri v (c.embed != 0))))) r w) :
    Tail c (emitted fs) (.seq (guarded c.d (choose c.dst)) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have test := uriTest src.uri h.reads vars.input
    by_cases empty : v.uri = []
    · rw [decide_eq_false (show ¬v.uri ≠ [] from fun h => h empty)] at test
      have skip (ev : EvE Gen.prog ⟨l,m,false⟩ embedTest (boolVal false))
          (eq : Write.bufUri v (c.embed != 0) = []) :
          Action c m l (guarded c.d (choose c.dst))
            (emitted (add fs "uri" (Write.oStr (Write.bufUri v (c.embed != 0))))) := by
        refine ⟨true,m,?_,?_⟩
        · rw [skipFlag flag]
          exact ExS.ite (bc := true) (.var flag) rfl (ExS.ite (bc := false) test rfl
            (ExS.ite (bc := false) ev rfl ExS.skip))
        · simpa [eq,Write.oStr,add,emitted,List.filterMap] using state
      by_cases off : c.embed = 0
      · exact skip (EvE.land_false (EvE.land_false (EvE.var (vars.embed dst)) (by simp [truthy,off])) rfl)
          (by simp [Write.bufUri,off,empty])
      have on : truthy (.int IntTy.i32 c.embed) = .ok true := by simp [truthy,off]
      rcases src.payload empty off with ⟨ptr,no⟩ | ⟨ib,io,ptr,eq,valid⟩
      · exact skip (EvE.land_false (EvE.land_true (.var (vars.embed dst)) on (ptr h.reads vars.input) rfl) rfl)
          (by simp [Write.bufUri,no,empty])
      have read : Load c.orig c.p count (.int IntTy.u64 (Write.bufBytes v).length) := eq ▸ src.count
      have cmp := evalBin_gt_u64 (Write.bufBytes v).length 0
        (by rw [← eq]; exact v.core.dataCount.toNat_lt) (by decide)
      have ev : EvE Gen.prog ⟨l,m,false⟩ embedTest (boolVal (decide ((Write.bufBytes v).length > 0))) :=
        EvE.land_true (EvE.land_true (.var (vars.embed dst)) on (ptr h.reads vars.input) rfl) rfl
          (EvE.bin (read h.reads vars.input) (EvE.cast (.const _) rfl) cmp) (truthy_boolVal _)
      by_cases no : Write.bufBytes v = []
      · rw [no] at ev
        exact skip ev (by simp [Write.bufUri,no,empty])
      rw [decide_eq_true (List.length_pos_iff.mpr no)] at ev
      obtain ⟨slice,small⟩ := valid no
      obtain ⟨z,out,ex,post⟩ := embeddedStep room lit ptr read slice small ne size vars h (state.2 rfl)
      have write : Write.oStr (Write.bufUri v (c.embed != 0)) = some (.string (Uri.bytes (Write.bufBytes v))) := by
        have nz : Write.embedPrefix ≠ [] := by decide
        simp [Write.bufUri,empty,no,off,Write.oStr,nz,Uri.bytes]
      rw [write]
      exact ⟨z,out,ExS.ite (bc := true) (.var flag) rfl (ExS.ite (bc := false) test rfl
        (ExS.ite (bc := true) ev rfl ex)),post⟩
    · rw [decide_eq_true empty] at test
      rw [show Write.bufUri v (c.embed != 0) = v.uri by simp [Write.bufUri,empty]]
      obtain ⟨z,out,ex,post⟩ := strStep room (Keys.ofLiterals lit).uri src.uri ne size vars h (state.2 rfl)
      exact ⟨z,out,ExS.ite (bc := true) (.var flag) rfl (ExS.ite (bc := true) test rfl ex),post⟩

theorem run (src : Source m p fuel embed v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2,3] [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0])
      Gen.tg3__serialize_buffer.body (Write.wBuffer (embed != 0) v) := by
  let c : Ctx := {orig := m,p,b,depth,wd,embed,dst := 3}
  let l := frameLocals [0,1,2,3] [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,fun _ => rfl,by simp [c],.inr (.inl rfl)⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (u64Step cap keys.length (selected src) (by recordKeys) (by recordSize)) ?_
  refine uriTail rfl cap lit src (by recordKeys) (by recordSize) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_buffer {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel embed v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]) :
    Called m depth b l d 331 args (Write.wBuffer (embed != 0) v) :=
  call (fn := Gen.tg3__serialize_buffer) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_buffer (wd : Nat) (src : Source m p fuel embed v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 331 [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wBuffer (embed != 0) v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_buffer) (f := 331)
    (args := [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩

end GlTF.C.Proofs.Convert.Record.ModelBuffer
