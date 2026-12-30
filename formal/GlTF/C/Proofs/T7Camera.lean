import GlTF.C.Proofs.T7Required
import GlTF.C.Proofs.T7Projection
import GlTF.C.Proofs.T7Child

/-! Discriminated camera projections and their stack-owned scratch cell. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {c : Ctx} {fs : Fields}
  {s : Bytes} {l : Locals} {e : Expr} {d ko : Nat}

def isType (d : Nat) (e : Expr) (ko : Nat) :=
  Expr.land (.land (.var d) (.load .ptr (.field e 0))) (.call 26 [e,keyE ko])

def Discriminator (m : Mem) (p : Val) (e : Expr) (s : Bytes) :=
  ∃ a o cell ptr sb so src, Load m p e (.ptr a o) ∧
    ModelString m a o cell ptr sb so s.length src ∧ a < stackBlockBase ∧
    sb < stackBlockBase ∧ so < 4294967295 ∧ (src.drop so).take s.length = s

theorem Discriminator.field (h : Discriminator m p e s) : StringAt m p e s := by
  obtain ⟨a,o,cell,ptr,sb,so,src,addr,rep,lo,sl,_,bs⟩ := h
  exact ⟨a,o,addr,cell,ptr,sb,so,src,rep,lo,sl,bs⟩

theorem typeTest {n : Mem} {cs : Bytes} (h : Discriminator n p e s)
    (lit : n 4096 = some Gen.literals) (rd : Reads n m) (hp : l 0 = some p)
    (flag : l d = some (status true))
    (data : (Gen.literals.drop ko).take cs.length = cs)
    (nul : Gen.literals[ko+cs.length]? = some 0)
    (nz : 0 ∉ cs) (ne : cs ≠ []) (small : cs.length < 4294967296) :
    EvE Gen.prog ⟨l,m,false⟩ (isType d e ko) (boolVal (decide (s = cs))) := by
  obtain ⟨a,o,cell,ptr,sb,so,src,addr,rep,lo,sl,off,bs⟩ := h
  have block := (rd a lo (by simp [rep.block])).trans rep.block
  have cur := (rd sb sl (by simp [rep.source.block])).trans rep.source.block
  have lits := (rd 4096 (by decide) (by simp [lit])).trans lit
  have base := evFieldShift (off := 0) (addr rd hp) block (by have := rep.data.1; omega)
  rcases rep.source.address with eq | ⟨eq,_,_,hl⟩
  · subst ptr
    obtain ⟨hb,ho,len⟩ := rep.bounds (by simp)
    have cmp := evStrEqCstr l m false a o 4096 ko ⟨sb,so⟩ cell Gen.literals src s cs e
      (addr rd hp) block lits (by have := len.1; omega) len.2.1 len.2.2
      (fun _ => rep.data.2.1) ⟨by show sb < _; omega,off⟩ cur rep.source.space bs data nul
      (fun i _ eq => nz (List.mem_of_getElem? eq)) small
    have hv : Val.int IntTy.i32 (if s = cs then 1 else 0) = boolVal (decide (s = cs)) := by
      by_cases h : s = cs <;> simp [h,boolVal]
    rw [hv] at cmp
    exact EvE.land_true (EvE.land_true (.var flag) rfl
      (evLoadPtrK base block rep.data hb ho) rfl) rfl cmp (truthy_boolVal _)
  · subst ptr
    rw [decide_eq_false (show s ≠ cs by rw [List.eq_nil_of_length_eq_zero hl]; exact Ne.symm ne)]
    exact EvE.land_false (EvE.land_true (.var flag) rfl (evLoadNullAt base block rep.data) rfl) rfl

namespace Camera
variable {v : Write.WCamera}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WCamera) : Prop where
  name : StringAt m p (get 0) v.name
  type : Discriminator m p (get 16) v.core.type
  persp : v.core.type = str "perspective" → ∀ {n}, Reads m n → Perspective.Source n p fuel v
  ortho : v.core.type = str "orthographic" → ∀ {n}, Reads m n → Orthographic.Source n p fuel v
  ext : ExtAt m p fuel (get 240) v.ext

def select (c : Ctx) :=
  Stmt.ite (isType c.d (get 16) 24)
    (.seq (build c.d 359) (guarded c.d (take c.dst 24)))
    (.ite (isType c.d (get 16) 36)
      (.seq (build c.d 360) (guarded c.d (take c.dst 36))) .skip)

theorem choose {r : Stmt} {w : Value} {t : Nat}
    (slot : c.tmp = some t) (src : Source c.orig c.p fuel v)
    (lit : c.orig 4096 = some Gen.literals) (room : c.depth+fuel+3 ≤ 65536)
    (np : str "perspective" ∉ names fs) (no : str "orthographic" ∉ names fs)
    (size : fs.length ≤ 16)
    (tail : Tail c (emitted (add (add fs "perspective"
      (if v.core.type = str "perspective" then some (Perspective.doc v) else none))
      "orthographic" (if v.core.type = str "orthographic" then some (Orthographic.doc v) else none))) r w) :
    Tail c (emitted fs) (.seq (select c) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl
      (ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl ExS.skip)
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have pt := typeTest (ko := 24) (cs := str "perspective") src.type lit h.reads vars.input flag
      rfl rfl (by decide) (by decide) (by decide)
    have ot := typeTest (ko := 36) (cs := str "orthographic") src.type lit h.reads vars.input flag
      rfl rfl (by decide) (by decide) (by decide)
    by_cases pe : v.core.type = str "perspective"
    · have oe : v.core.type ≠ str "orthographic" := by rw [pe]; decide
      rw [decide_eq_true pe] at pt
      have key : key c.orig 24 "perspective" := by apply keyOf lit <;> first | rfl | decide
      have child : Child c 359 (Perspective.doc v) := by
        intro n _ _ _ _ rd st cell ev
        exact Perspective.call_perspective (src.persp pe rd)
          ((rd 4096 (by decide) (by simp [lit])).trans lit) st room cell ev
      obtain ⟨z,out,run,post⟩ := childStep slot key np size child vars h (state.2 rfl)
      refine ⟨z,out,ExS.ite (bc := true) pt rfl run,?_⟩
      simpa [pe,add,emitted,show str "perspective" ≠ str "orthographic" by decide] using post
    rw [decide_eq_false pe] at pt
    by_cases oe : v.core.type = str "orthographic"
    · rw [decide_eq_true oe] at ot
      have key : key c.orig 36 "orthographic" := by apply keyOf lit <;> first | rfl | decide
      have child : Child c 360 (Orthographic.doc v) := by
        intro n _ _ _ _ rd st cell ev
        exact Orthographic.call_orthographic (src.ortho oe rd)
          ((rd 4096 (by decide) (by simp [lit])).trans lit) st room cell ev
      obtain ⟨z,out,run,post⟩ := childStep slot key no size child vars h (state.2 rfl)
      refine ⟨z,out,ExS.ite (bc := false) pt rfl (ExS.ite (bc := true) ot rfl run),?_⟩
      simpa [oe,add,emitted,show str "orthographic" ≠ str "perspective" by decide] using post
    rw [decide_eq_false oe] at ot
    refine ⟨true,m,?_,?_⟩
    · rw [skipFlag flag]
      exact ExS.ite (bc := false) pt rfl (ExS.ite (bc := false) ot rfl ExS.skip)
    · simpa [pe,oe,add,emitted] using state

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_camera.body (Write.wCamera v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have keys := Keys.ofLiterals lit
  refine startSlot st (by omega) cell (strStep (c := c) (fs := []) cap keys.name src.name
    (by decide) (by decide)) ?_
  refine thenStep (requiredStep cap keys.type src.type.field (by recordKeys) (by recordSize)) ?_
  refine choose (t := stackSlot depth) rfl src lit room' (by recordKeys) (by recordKeys) (by recordSize) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room' keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_camera {args : List Expr}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 361 args (Write.wCamera v) :=
  call (fn := Gen.tg3__serialize_camera) st cell ev rfl rfl (run src lit st room cell wd)

end Camera
end GlTF.C.Proofs.Convert.Record
