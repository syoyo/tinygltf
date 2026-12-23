/-
  T5: lights.
-/
import GlTF.C.Proofs.T5Objects
import GlTF.C.Proofs.T5Fixed

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
  {op : Val} {ov : Value}

/-- Whether a member is acceptable does not depend on its default. -/
theorem memb_default {α : Type} {conv : Value → Option α} {o : Value} {key : String} {req : Bool} {d d' x : α}
    (h : memb conv o key req d = some x) : ∃ y, memb conv o key req d' = some y := by
  unfold memb at *
  split at h <;> simp_all

theorem light_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_light 232 LightC FromJson.light := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_light) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 48, D q qo 64 ⟨0⟩, D q qo 40 ⟨0⟩, D q qo 72 ⟨0⟩, D q qo 80 ⟨0⟩] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 ⟨4605249457297327840⟩ r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.string true "type" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.double false "intensity" (F64.one) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.double false "range" (F64.zero) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.fixedU (n := 3) "color" r a (by key_lit r.T.st) rfl (by omega) (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.get' "spot" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [⟨48, 16, StrC q (qo + 48) x1⟩, D q qo 64 x3])
    (fun x => (((FromJson.string ov "name" = some x0 ∧ FromJson.string ov "type" true = some x1) ∧
      FromJson.double ov "intensity" F64.one = some x2) ∧ FromJson.double ov "range" F64.zero = some x3) ∧
      ∃ y, ifObj (obj? ov "spot") F64.zero (fun s => do
        let _ ← FromJson.double s "innerConeAngle" F64.zero
        FromJson.double s "outerConeAngle" F64.zero) = some y) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
    · refine Goal.double false "innerConeAngle" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y0 r => ?_
      norm_run r
      refine Goal.double false "outerConeAngle" (⟨4605249457297327840⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y1 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      refine Goal.partEnd () r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], ?_⟩
      obtain ⟨y, hy⟩ := memb_default (d' := F64.zero) h.2
      exact ⟨y, by simp only [ht, ifObj]; rw [show FromJson.double t "innerConeAngle" F64.zero = some y0 from h.1.2]; exact hy⟩
    · exact Goal.partEnd () r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [ht, ifObj]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨48, 16, StrC q (qo + 48) x1⟩ (by fd_mem), h (D q qo 64 x3) (by fd_mem)⟩
  · obtain ⟨h1, y, h2⟩ := h; simp only [Option.bind_eq_bind, Option.pure_def] at h2; simp [FromJson.light, h1, h2]

end World
end GlTF.C.Proofs
