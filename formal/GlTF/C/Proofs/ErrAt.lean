/-
  The error-stack pointer in a parse context: null or the caller's error
  stack. Every push reads it from there.
-/
import GlTF.C.Logic
import GlTF.C.Gen
import GlTF.C.Splice

namespace GlTF.C.Proofs
open GlTF GlTF.C
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The 8 bytes at `o` are the address of the caller's error stack, or null. -/
def ErrAt (blk : Block) (o : Nat) : Prop :=
  ∃ v, errArg v = true ∧ o + 8 ≤ blk.length ∧ (blk.drop o).take 8 = encodeLE 8 (ptrPack v)

theorem ErrAt.ev {blk : Block} {lc : Locals} {m : Mem} {rr : Bool} {cb cq : Nat} (h : ErrAt blk (cq + 8)) (h0 : lc 0 = some (.ptr cb cq))
    (hm : m cb = some blk) : ∃ v, EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr (.field (.var 0) 8)) v ∧ errArg v = true := by
  obtain ⟨v, hv, hl, ht⟩ := h
  refine ⟨v, EvE.load (EvE.field (EvE.var h0) (r := .ptr cb (cq + 8)) (by simp [ptrAddN, hm]; omega)) ?_, hv⟩
  simp only [load, readBytes, hm, Ty.size, hl, if_true, Res.bind_eq, Res.bind_ok, ht]
  match v, hv with
  | .null, _ => rfl
  | .ptr b o, hv =>
    simp only [errArg, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    rfl

/-- Only the 8 bytes matter. -/
theorem ErrAt.congr {c c' : Block} {o : Nat} (h : ErrAt c o) (hl : c'.length = c.length)
    (hs : ∀ i, o ≤ i → i < o + 8 → c'[i]? = c[i]?) : ErrAt c' o := by
  obtain ⟨v, hv, h1, h2⟩ := h
  refine ⟨v, hv, by omega, ?_⟩
  rw [← h2]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rw [List.getElem?_drop, List.getElem?_drop]; exact hs _ (by omega) (by omega)
  · rfl

end GlTF.C.Proofs
