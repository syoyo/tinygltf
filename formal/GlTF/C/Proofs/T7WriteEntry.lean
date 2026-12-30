import GlTF.C.Proofs.T7WriteTree

/-! Public memory writer through the start of stringification. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C Convert Convert.Record
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def configured (m : Mem) (depth : Nat) (opt : Val) :=
  if opt = .null then m.upd (stackSlot depth) (WriteOptions.bytes {}) else m

def selected (depth : Nat) (opt : Val) :=
  if opt = .null then Val.ptr (stackSlot depth) 0 else opt

def options := Stmt.ite (missing 4) (.seq (.call none 329 [.var 5]) (.set 4 (.var 5))) .skip

def Flags (m : Mem) (opt : Val) (wd images buffers : Nat) :=
  (opt = .null ∧ wd = 0 ∧ images = 0 ∧ buffers = 0) ∨
  ∃ a o blk, opt = .ptr a o ∧ m a = some blk ∧ Fld32 blk (o+20) wd ∧
    Fld32 blk (o+12) images ∧ Fld32 blk (o+16) buffers

variable {m : Mem} {l : Locals} {opt err model : Val} {depth fuel wd images buffers : Nat}
  {v : Write.WModel}

theorem selectOptions (h : m (stackSlot depth) = some (List.replicate 160 0))
    (ho : l 4 = some opt) (hd : l 5 = some (.ptr (stackSlot depth) 0))
    (flags : Flags m opt wd images buffers) :
    ∃ lc, ExS Gen.prog ⟨l,m,false⟩ options .normal ⟨lc,configured m depth opt,false⟩ ∧
      (∀ i, i ≠ 4 → lc i = l i) ∧ lc 4 = some (selected depth opt) ∧
      ∃ a o blk, lc 4 = some (.ptr a o) ∧ configured m depth opt a = some blk ∧
        Fld32 blk (o+20) wd ∧ Fld32 blk (o+12) images ∧ Fld32 blk (o+16) buffers := by
  rcases flags with ⟨rfl,rfl,rfl,rfl⟩ | ⟨a,o,blk,rfl,hm,fields⟩
  · obtain ⟨out,run,wr,blk,len,cap,data⟩ := WriterOptions.call (q := stackSlot depth) (o := 0)
      ⟨_,h,by simp⟩ (args := [.var 5]) (.cons (.var hd) .nil)
    obtain ⟨x,y,hx,hy,same,_⟩ := wr.same
    rw [h] at hx
    rw [len] at hy
    cases hx
    cases hy
    have eq : blk = WriteOptions.bytes {} := by
      have size : (WriteOptions.bytes {}).length = 160 := by decide
      rw [List.drop_zero,size, List.take_of_length_le (by simpa using Nat.le_of_eq same)] at data
      exact data
    subst blk
    have mem : out = configured m depth .null := by
      funext i
      by_cases hi : i = stackSlot depth
      · simp [hi,configured,len]
      · simp [configured,hi,wr.other i hi]
    subst out
    exact ⟨_,ExS.ite (bc := true) (evLnotNull (.var ho)) rfl (ExS.seq run (ExS.set (.var hd))),
      fun i ne => by simp [ne],by simp [selected],stackSlot depth,0,WriteOptions.bytes {},
      by simp,len,by exact ⟨by decide,rfl,by decide⟩,by exact ⟨by decide,rfl,by decide⟩,by exact ⟨by decide,rfl,by decide⟩⟩
  · exact ⟨l,ExS.ite (bc := false) (evLnotPtr (.var ho)) rfl ExS.skip,
      fun _ _ => rfl,ho,a,o,blk,ho,hm,fields⟩

theorem flag {a o k val : Nat} {blk : Block} (ho : l 4 = some (.ptr a o)) (hm : m a = some blk)
    (h : Fld32 blk (o+k) val) :
    EvE Gen.prog ⟨l,m,false⟩ (.load (.int IntTy.i32) (.field (.var 4) k)) (.int IntTy.i32 val) := by
  obtain ⟨bound,bytes,small⟩ := h
  refine EvE.load (EvE.field (.var ho) (r := .ptr a (o+k)) (by
    simp [ptrAddN,hm,show o+k ≤ blk.length by omega])) ?_
  simp [load,readBytes,hm,show (Ty.int IntTy.i32).size = 4 by rfl,bound,bytes,
    decodeLE_encodeLE,Nat.mod_eq_of_lt (show val < 256^4 from small)]

theorem onStack {a o i : Nat} (low : a < stackBlockBase) :
    clear m (.ptr a o) (stackSlot i) = m (stackSlot i) := by
  have ne : stackSlot i ≠ a := by unfold stackSlot; omega
  cases ha : m a <;> simp [clear,ha,ne]

def ready (m : Mem) (depth : Nat) (p q opt : Val) :=
  configured (prepared m depth p q) depth opt

theorem readyStack {a o d j : Nat} (low : a < stackBlockBase) (low' : d < stackBlockBase)
    (st : StackPrefix m depth) (room : depth+3 ≤ 65536) (opt : Val) :
    let n := prepared m depth (.ptr a o) (.ptr d j)
    n (stackSlot depth) = some (List.replicate 160 0) ∧
    StackPrefix (configured n depth opt) (depth+3) ∧ Cell (configured n depth opt) (stackSlot (depth+1)) := by
  let n := prepared m depth (.ptr a o) (.ptr d j)
  have eq (i : Nat) : n (stackSlot i) = stack m depth (stackSlot i) := by
    unfold n prepared
    rw [onStack low',onStack low]
  have st' : StackPrefix (stack m depth) (depth+3) :=
    ((st.push (by omega) _).push (by omega) _).push (by omega) _
  have first : n (stackSlot depth) = some (List.replicate 160 0) := by
    rw [eq]; simp [stack,stackSlot]
  have second : n (stackSlot (depth+1)) = some (List.replicate 24 0) := by
    rw [eq]; simp [stack,stackSlot]
  have bounds := stackSlot_bounds (i := depth+1) (by omega)
  refine ⟨first,⟨room,?_,?_⟩,bounds.1,bounds.2.2,List.replicate 24 0,?_,by simp⟩
  · intro i hi
    by_cases h : i = depth
    · change ((configured n depth opt) _).isSome
      simp [configured,h]; split <;> simp [first]
    · have ne : stackSlot i ≠ stackSlot depth := by simp [stackSlot,h]
      change ((configured n depth opt) _).isSome
      unfold configured; split <;> simp [ne,eq,st'.used i hi]
  · intro i hi cap
    have ne : stackSlot i ≠ stackSlot depth := by simp [stackSlot]; omega
    change configured n depth opt _ = none
    unfold configured; split <;> simp [ne,eq,st'.free i hi cap]
  · change configured n depth opt _ = _
    unfold configured; split <;> simp [second,show stackSlot (depth+1) ≠ stackSlot depth by simp [stackSlot]]

structure Input (m : Mem) (depth fuel wd images buffers : Nat) (model err p q opt : Val)
    (v : Write.WModel) : Prop where
  stack : StackPrefix m depth
  room : depth+3+fuel+9 ≤ 65536
  valid : ∃ a o, model = .ptr a o
  errors : errArg err
  data : Writable m p ∧ ∃ a o, p = .ptr a o ∧ a < stackBlockBase
  size : Writable m q ∧ ∃ a o, q = .ptr a o ∧ a < stackBlockBase
  flags : Flags (prepared m depth p q) opt wd images buffers
  literals : ready m depth p q opt 4096 = some Gen.literals
  source : Model.Source (ready m depth p q opt) model (stackSlot (depth+1)) (depth+3)
    fuel wd images buffers v

variable {p q : Val}

def Finish (orig : Mem) (depth : Nat) (model err p q opt : Val) (doc : Json.Value)
    (P : Nat → Mem → Prop) :=
  ∀ n (l : Locals), Post orig n (stackSlot (depth+1)) doc true → StackPrefix n (depth+3) →
    valNonfinite doc = false → l 0 = some model → l 1 = some err →
    l 2 = some p → l 3 = some q → l 4 = some (selected depth opt) →
    l 6 = some (.ptr (stackSlot (depth+1)) 0) → l 8 = some (.ptr (stackSlot (depth+2)) 0) →
    ∃ code loc out, ExS Gen.prog ⟨l,n,false⟩ stringify (resultCode code)
      ⟨loc,out,false⟩ ∧ P code out

theorem write {P : Nat → Mem → Prop}
    (input : Input m depth fuel wd images buffers model err p q opt v)
    (next : Finish (ready m depth p q opt) depth model err p q opt
      (Write.toJson (wd != 0) (buffers != 0) v) P) :
    ∃ code out K, (∀ n, K ≤ n → callFunc Gen.prog n 368 [model,err,p,q,opt] m =
      .ok (some (.int IntTy.u32 code),out)) ∧
      ((Failed (ready m depth p q opt) out (stackSlot (depth+1)) code ∧
        (code = 81 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) v))) ∨
        (P code out ∧ valNonfinite (Write.toJson (wd != 0) (buffers != 0) v) = false)) := by
  obtain ⟨a,o,rfl,low⟩ := input.data.2
  obtain ⟨d,j,rfl,low'⟩ := input.size.2
  obtain ⟨mb,mo,rfl⟩ := input.valid
  let L := frameLocals [0,1,2,3,4] [.ptr mb mo,err,.ptr a o,.ptr d j,opt]
  let n := prepared m depth (.ptr a o) (.ptr d j)
  obtain ⟨first,stack,cell⟩ := readyStack low low' input.stack (by have := input.room; omega) opt
  obtain ⟨lc,sel,keep,which,r,t,blk,ho,hm,f1,f2,f3⟩ :=
    selectOptions (l := locals L depth) first rfl rfl input.flags
  have root : lc 6 = some (.ptr (stackSlot (depth+1)) 0) := keep 6 (by decide)
  have ev : EvArgs Gen.prog ⟨lc,configured n depth opt,false⟩ args
      (Model.inputs (.ptr mb mo) (stackSlot (depth+1)) wd images buffers) :=
    .cons (.var (keep 0 (by decide))) (.cons (flag ho hm f1) (.cons (flag ho hm f2)
      (.cons (flag ho hm f3) (.cons (.var root) .nil))))
  obtain ⟨code,loc,out,run,hp⟩ := checkTree (P := P) (rest := stringify) input.source
    input.literals stack input.room cell (keep 1 (by decide)) input.errors root ev (by
      intro x post st finite
      refine next x _ post st finite ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp; exact keep 0 (by decide)
      · simp; exact keep 1 (by decide)
      · simp; exact keep 2 (by decide)
      · simp; exact keep 3 (by decide)
      · simp [which]
      · simp [root]
      · simp; exact keep 8 (by decide))
  have good : EvE Gen.prog ⟨locals L depth,n,false⟩ invalid (boolVal false) :=
    test (model := .ptr mb mo) (p := .ptr a o) (q := .ptr d j) rfl rfl rfl
      (.inr ⟨_,_,rfl⟩) (.inr ⟨_,_,rfl⟩) (.inr ⟨_,_,rfl⟩)
  have ex : ExS Gen.prog ⟨L,m,false⟩ Gen.tg3_write_to_memory.body (resultCode code) ⟨loc,out,false⟩ :=
    enter input.stack (by have := input.room; omega) rfl rfl input.data.1 input.size.1
      (ExS.seq (ExS.ite (bc := false) good rfl ExS.skip) (ExS.seq sel run))
  obtain ⟨K,hK⟩ := callFunc_of_ExS (fn := Gen.tg3_write_to_memory) (f := 368)
    (args := [.ptr mb mo,err,.ptr a o,.ptr d j,opt]) rfl rfl ex
  exact ⟨code,out,K,hK,hp⟩

theorem nonfinite (input : Input m depth fuel wd images buffers model err p q opt v)
    (bad : valNonfinite (Write.toJson (wd != 0) (buffers != 0) v)) :
    ∃ code out K, (∀ n, K ≤ n → callFunc Gen.prog n 368 [model,err,p,q,opt] m =
      .ok (some (.int IntTy.u32 code),out)) ∧
      Failed (ready m depth p q opt) out (stackSlot (depth+1)) code := by
  obtain ⟨code,out,K,run,hp⟩ := write (P := fun _ _ => False) input (by
    intro n l post st finite
    simp [bad] at finite)
  exact ⟨code,out,K,run,(hp.resolve_right (fun x => x.1)).1⟩

end GlTF.C.Proofs.PublicWrite
