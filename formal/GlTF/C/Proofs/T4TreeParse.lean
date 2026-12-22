/-
  T4 JSON tree parser: the mutual length induction combining value, array and
  object correctness.
-/
import GlTF.C.Proofs.T4TreeClaims
import GlTF.C.Proofs.T4TreeArray
import GlTF.C.Proofs.T4TreeObject
import GlTF.C.Proofs.T4TreeValue

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- All three grammar refinements at remaining input length `L`. -/
theorem tree_parse_claims (L : Nat) :
    ValueClaim L ∧ ArrayClaim L ∧ ObjectClaim L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    have hIH : ∀ L' < L, ValueClaim L' := fun L' hL => (ih L' hL).1
    have hA : ArrayClaim L := array_claim L hIH
    have hO : ObjectClaim L := object_claim L hIH
    have hV : ValueClaim L := value_claim_succ L hIH hA hO
    exact ⟨hV, hA, hO⟩

theorem value_claim_all (L : Nat) : ValueClaim L := (tree_parse_claims L).1
theorem array_claim_all (L : Nat) : ArrayClaim L := (tree_parse_claims L).2.1
theorem object_claim_all (L : Nat) : ObjectClaim L := (tree_parse_claims L).2.2

end GlTF.C.Proofs
