/-
  Specification of the counters kept by the diagnostic-reporting passes.

  Message text is outside the proof; what is specified is how many
  diagnostics a pass pushes (through the MiniC `.sink`), which bounds the
  error-stack growth caused by validation.
-/
namespace GlTF.Report

/-- Cap on spec-rule diagnostics per validation (`TG3__SPEC_REPORT_CAP`). -/
def specCap : Nat := 64

/-- Number of rules (message entries) for each object kind
    (`TG3__SPEC_KIND_*`): model, buffer, bufferView, accessor, mesh,
    material, camera, sampler, skin, light, animation. -/
def specRuleCount (kind : Nat) : Nat :=
  ([1, 1, 3, 5, 2, 4, 2, 3, 1, 2, 4] : List Nat)[kind]?.getD 0

/-- One rule of `tg3__spec_report`: push (and count) iff bit `k` of `mask`
    is set and the cap has not been reached. -/
def specStep (mask k r : Nat) : Nat :=
  if mask / 2 ^ k % 2 = 1 ∧ r < specCap then r + 1 else r

/-- Push counter after rules `0, …, n-1` of `mask`. -/
def specReportUpTo (mask r : Nat) : Nat → Nat
  | 0 => r
  | k + 1 => specStep mask k (specReportUpTo mask r k)

/-- `tg3__spec_report`: the updated push counter. -/
def specReport (reported mask kind : Nat) : Nat :=
  if mask = 0 then reported else specReportUpTo mask reported (specRuleCount kind)

end GlTF.Report
