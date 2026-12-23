/-
  T5: audio emitters.
-/
import GlTF.C.Proofs.T5ObjL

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

theorem numbers_cons {o : Value} {k : String} {ks : List String} {d x : F64}
    (h : FromJson.double o k d = some x) (h' : numbers o ks = some ()) : numbers o (k :: ks) = some () := by
  obtain ⟨y, hy⟩ := memb_default (d' := F64.zero) h
  have : FromJson.double o k F64.zero = some y := hy
  simp only [numbers, List.foldlM_cons, this, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  exact h'

theorem audioEmitter_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_audio_emitter 264 EmitterC FromJson.audioEmitter := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_audio_emitter) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 32, Sz q qo 48, D q qo 16 ⟨0⟩, I q qo 24 0, I q qo 28 0, I q qo 184 0, D q qo 64 ⟨0⟩, D q qo 72 ⟨0⟩, D q qo 80 ⟨0⟩, D q qo 88 ⟨0⟩, D q qo 96 ⟨0⟩, D q qo 104 ⟨0⟩] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 ⟨4618760256179416344⟩ r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 ⟨4618760256179416344⟩ r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 ⟨4636737291354636288⟩ r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.double false "gain" (F64.one) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.bool "loop" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.bool "playing" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.string false "type" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  refine Goal.string false "distanceModel" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x5 r => ?_
  norm_run r
  refine Goal.int false "source" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x6 r => ?_
  norm_run r
  refine Goal.get' "positional" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 184 x6])
    (fun x => ((((((FromJson.string ov "name" = some x0 ∧ FromJson.double ov "gain" F64.one = some x1) ∧
      FromJson.bool ov "loop" = some x2) ∧ FromJson.bool ov "playing" = some x3) ∧
      FromJson.string ov "type" = some x4) ∧ FromJson.string ov "distanceModel" = some x5) ∧
      FromJson.int ov "source" (-1) = some x6) ∧
      ifObj (obj? ov "positional") () (numbers · ["coneInnerAngle", "coneOuterAngle", "coneOuterGain",
        "maxDistance", "refDistance", "rolloffFactor"]) = some ()) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
    · refine Goal.double false "coneInnerAngle" (⟨4618760256179416344⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y0 r => ?_
      norm_run r
      refine Goal.double false "coneOuterAngle" (⟨4618760256179416344⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y1 r => ?_
      norm_run r
      refine Goal.double false "coneOuterGain" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y2 r => ?_
      norm_run r
      refine Goal.double false "maxDistance" (⟨4636737291354636288⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y3 r => ?_
      norm_run r
      refine Goal.double false "refDistance" (F64.one) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y4 r => ?_
      norm_run r
      refine Goal.double false "rolloffFactor" (F64.one) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y5 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      refine Goal.partEnd () r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], ?_⟩
      obtain ⟨⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
      simp only [ht, ifObj]
      exact numbers_cons h0 (numbers_cons h1 (numbers_cons h2 (numbers_cons h3 (numbers_cons h4 (numbers_cons h5 rfl)))))
    · exact Goal.partEnd () r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [ht, ifObj]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x6⟩ (fun m h => ?_) fun _ h => ?_
  · exact h (I q qo 184 x6) (by fd_mem)
  · simp [FromJson.audioEmitter, h.1, h.2, numbers_cons h.1.1.1.1.1.1.2 (rfl : numbers ov [] = some ())]

end World
end GlTF.C.Proofs
