/-
  T5: animation channels and scenes.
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

theorem animationChannel_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_animation_channel 176 ChannelC FromJson.animationChannel := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_animation_channel) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [I q qo 0 0, I q qo 8 0, Sz q qo 16] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.int true "sampler" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.get' "target" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := Int32 × Bytes) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 0 x0, I q qo 8 x.1, ⟨16, 16, StrC q (qo + 16) x.2⟩])
    (fun x => FromJson.int ov "sampler" (-1) true = some x0 ∧ ifObj (obj? ov "target") (-1, []) (fun t => do
      return (← FromJson.int t "node" (-1), ← FromJson.string t "path" true)) = some x) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
    · refine Goal.int false "node" (-1) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c x1 r => ?_
      norm_run r
      refine Goal.string true "path" r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c x2 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      exact Goal.partEnd (x1, x2) r (by args_ok) (by fds_sub) fun h => by simp [ht, ifObj, h]
    · have r := r.strZ (d := 16) (by fd_mem)
      exact Goal.partEnd (-1, []) r (by args_ok) (by fds_sub) fun h => by simp [ht, ifObj, h]
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x0, x.1, x.2⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x0) (by fd_mem), h (I q qo 8 x.1) (by fd_mem), h ⟨16, 16, StrC q (qo + 16) x.2⟩ (by fd_mem)⟩
  · have h2 := h.2; simp only [Option.bind_eq_bind, Option.pure_def] at h2; simp [FromJson.animationChannel, h.1, h2]

theorem scene_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_scene 120 SceneC FromJson.scene := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_scene) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Az q qo 16, Az q qo 32] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.ints false "nodes" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.get' "extensions" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := List Int32) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [⟨16, 12, ArrC 4 I32 q (qo + 16) x1⟩, ⟨32, 12, ArrC 4 I32 q (qo + 32) x⟩])
    (fun x => (FromJson.string ov "name" false = some x0 ∧ FromJson.ints ov "nodes" false = some x1) ∧
      ifObj (ext? ov "KHR_audio") [] (fun e => FromJson.ints e "emitters") = some x) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun e he hp => ?_) fun he => ?_
    · refine Goal.oget "KHR_audio" r.T.st (by rfl) hp ?_ fun p1 hp1 => ?_
      · key_lit r.T.st
      refine Goal.isObj r.T.st rfl hp1 (fun t ht hp1 => ?_) fun ht => ?_
      · refine Goal.last ?_
        refine Goal.ints false "emitters" r (by args_ok : w.Args _ 4 2 p1 t q qo) (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c x2 r => ?_
        norm_run r
        exact Goal.partEnd x2 r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [ext?, ifObj, he, ht, h]⟩
      · have r := r.arrZ (sz := 4) (C := I32) (d := 32) (by fd_mem)
        exact Goal.partEnd [] r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [ext?, ifObj, he, ht]⟩
    · have r := r.arrZ (sz := 4) (C := I32) (d := 32) (by fd_mem)
      exact Goal.partEnd [] r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [ext?, ifObj, he]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨16, 12, ArrC 4 I32 q (qo + 16) x1⟩ (by fd_mem), h ⟨32, 12, ArrC 4 I32 q (qo + 32) x⟩ (by fd_mem)⟩
  · simp [FromJson.scene, h, h.1, h.2]

end World
end GlTF.C.Proofs
