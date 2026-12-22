/-
  T5: cameras.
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

def CameraC (q qo : Nat) (x : Camera) (m : Mem) : Prop :=
  StrC q (qo + 16) x.type m ∧ D64 q (qo + 32) x.perspective.aspectRatio m ∧ D64 q (qo + 40) x.perspective.yfov m ∧
    D64 q (qo + 48) x.perspective.zfar m ∧ D64 q (qo + 56) x.perspective.znear m ∧
    D64 q (qo + 136) x.orthographic.xmag m ∧ D64 q (qo + 144) x.orthographic.ymag m ∧
    D64 q (qo + 152) x.orthographic.zfar m ∧ D64 q (qo + 160) x.orthographic.znear m

theorem camera_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_camera 312 CameraC FromJson.camera := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_camera) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 16, D q qo 32 ⟨0⟩, D q qo 40 ⟨0⟩, D q qo 48 ⟨0⟩, D q qo 56 ⟨0⟩, D q qo 136 ⟨0⟩, D q qo 144 ⟨0⟩, D q qo 152 ⟨0⟩, D q qo 160 ⟨0⟩] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.string true "type" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.part (β := PerspectiveCamera × OrthographicCamera) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [⟨16, 16, StrC q (qo + 16) x1⟩, D q qo 32 x.1.aspectRatio, D q qo 40 x.1.yfov, D q qo 48 x.1.zfar, D q qo 56 x.1.znear, D q qo 136 x.2.xmag, D q qo 144 x.2.ymag, D q qo 152 x.2.zfar, D q qo 160 x.2.znear])
    (fun x => (FromJson.string ov "name" = some x0 ∧ FromJson.string ov "type" true = some x1) ∧
      FromJson.perspective x1 ov = some x.1 ∧
      FromJson.orthographic x1 ov = some x.2) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.ite (str_is_ev (j := 2) (cs := str "perspective") r.T.st r.out rfl rfl (by omega) (r.now (off := 16) (wd := 16) (by fd_mem))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (truthy_boolVal _) (fun h1 => ?_) fun h1 => ?_
    · replace h1 := of_decide_eq_true h1
      have h2 : x1 ≠ str "orthographic" := by rw [h1]; decide
      refine Goal.get' "perspective" r.T.st a.ho hv ?_ fun p hp => ?_
      · key_lit r.T.st
      refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
      · refine Goal.double false "aspectRatio" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y0 r => ?_
        norm_run r
        refine Goal.double true "yfov" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y1 r => ?_
        norm_run r
        refine Goal.double false "zfar" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y2 r => ?_
        norm_run r
        refine Goal.double true "znear" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y3 r => ?_
        norm_run r
        refine Goal.last ?_
        refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
        norm_run r
        exact Goal.partEnd (⟨y0, y1, y2, y3⟩, {}) r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by
          obtain ⟨⟨⟨⟨-, g0⟩, g1⟩, g2⟩, g3⟩ := h
          simp only [FromJson.perspective, show F64.zero = ⟨0⟩ from rfl, h1, if_true, ht, ifObj, g0, g1, g2, g3]; rfl, by simp [FromJson.orthographic, h2]⟩
      · exact Goal.partEnd ({}, {}) r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [FromJson.perspective, h1, ht, ifObj], by simp [FromJson.orthographic, h2]⟩
    · replace h1 := of_decide_eq_false h1
      refine Goal.ite (str_is_ev (j := 2) (cs := str "orthographic") r.T.st r.out rfl rfl (by omega) (r.now (off := 16) (wd := 16) (by fd_mem))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (truthy_boolVal _) (fun h2 => ?_) fun h2 => ?_
      · replace h2 := of_decide_eq_true h2
        refine Goal.get' "orthographic" r.T.st a.ho hv ?_ fun p hp => ?_
        · key_lit r.T.st
        refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
        · refine Goal.double true "xmag" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y0 r => ?_
          norm_run r
          refine Goal.double true "ymag" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y1 r => ?_
          norm_run r
          refine Goal.double true "zfar" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y2 r => ?_
          norm_run r
          refine Goal.double true "znear" (⟨0⟩) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y3 r => ?_
          norm_run r
          refine Goal.last ?_
          refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
          norm_run r
          exact Goal.partEnd ({}, ⟨y0, y1, y2, y3⟩) r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [FromJson.perspective, h1], by
            obtain ⟨⟨⟨⟨-, g0⟩, g1⟩, g2⟩, g3⟩ := h
            simp only [FromJson.orthographic, show F64.zero = ⟨0⟩ from rfl, h2, if_true, ht, ifObj, g0, g1, g2, g3]; rfl⟩
        · exact Goal.partEnd ({}, {}) r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [FromJson.perspective, h1], by simp [FromJson.orthographic, h2, ht, ifObj]⟩
      · exact Goal.partEnd ({}, {}) r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [FromJson.perspective, h1], by simp [FromJson.orthographic, of_decide_eq_false h2]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x.1, x.2⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨16, 16, StrC q (qo + 16) x1⟩ (by fd_mem), h (D q qo 32 x.1.aspectRatio) (by fd_mem), h (D q qo 40 x.1.yfov) (by fd_mem), h (D q qo 48 x.1.zfar) (by fd_mem), h (D q qo 56 x.1.znear) (by fd_mem), h (D q qo 136 x.2.xmag) (by fd_mem), h (D q qo 144 x.2.ymag) (by fd_mem), h (D q qo 152 x.2.zfar) (by fd_mem), h (D q qo 160 x.2.znear) (by fd_mem)⟩
  · simp only [FromJson.camera, h.1.1, h.1.2, h.2.1, h.2.2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end World
end GlTF.C.Proofs
