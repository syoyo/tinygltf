/-
  T5: from the JSON document to the model.
-/
import GlTF.C.Proofs.T5Layout

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m m' m0 : Mem} {A A' A0 : Arena} {c c' c0 : Block} {q qo N d : Nat} {lc : Locals} {F : List Fd} {Q : Prop}
  {Post : Outcome → State → Prop} {rest : Stmt} {pe ce : Expr} {kp op : Val} {ov : Value} {jo jp dst : Nat}

/-- The same members under weaker claims. -/
theorem Run.weaken {F' : List Fd} {Q' : Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (h : ∀ f ∈ F', ∃ g ∈ F, g.off = f.off ∧ g.wd = f.wd ∧ ∀ m, g.P m → f.P m) (hQ : ¬ hasErr c → Q → Q') :
    w.Run m0 A0 c0 q qo N F' Q' m A c := by
  refine ⟨r.T, r.O, fun f hf => ?_, fun he => hQ he (r.sp he)⟩
  obtain ⟨g, hg, h1, h2, h3⟩ := h f hf
  obtain ⟨g1, g2⟩ := r.fd g hg
  rw [h1, h2] at g1 g2
  exact ⟨g1, g2.imp h3⟩

theorem ne_ev {v : Nat} {i : Nat} (h : lc i = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var i)) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (boolVal (decide (v ≠ 0))) :=
  EvE.bin (va := .int IntTy.u32 v) (EvE.cast (EvE.var h) (by simp [evalCast, IntTy.u32, IntTy.modulus]; omega)) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega)))
    (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])

/-- One top-level array. -/
theorem sec_run {α : Type} {S sz : Nat} {C : Nat → Nat → α → Mem → Prop} {spec : Value → String → Option (List α)}
    (hS : w.SecOk S sz C spec) (dst : Nat) (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c) (a : w.Args lc jo jp op ov q qo)
    (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) :
    ∃ v m' A' c' x, v < 4294967296 ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some dst) S [.var 0, .var jo, .const kp, pe, ce]) .normal
        ⟨lc.upd dst (.int IntTy.u32 v), m', false⟩ ∧
      w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz C q (qo + d) x⟩ :: cutFd d 12 F) (Q ∧ (if v = 0 then spec ov key else none) = some x) m' A' c' := by
  obtain ⟨v, m', hv, hx, hr⟩ := hS (d := dst) (args := [.var 0, .var jo, .const kp, pe, ce]) r.T.st (r.out.sub (qo' := qo + d) (n' := 12) (by omega) (by omega)) (r.now hF) a.jv hk
    (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega)) EvArgs.nil)))))
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact ⟨v, m', A', c', x, hv, hx, r'⟩

/-- What a failing step leaves. -/
def Bad (w : World) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat) (o : Outcome) (s : State) : Prop :=
  ∃ v A' c', v < 4294967296 ∧ v ≠ 0 ∧ o = .ret (some (.int IntTy.u32 v)) ∧ w.To m0 A0 c0 s.mem A' c' (Reg q qo N) ∧ hasErr c'

/-- `err = section(...); if (err) return err;` -/
theorem Goal.sec {α : Type} {S sz : Nat} {C : Nat → Nat → α → Mem → Prop} {spec : Value → String → Option (List α)}
    (hS : w.SecOk S sz C spec) (key : String) (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s)
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (a : w.Args lc jo jp op ov q qo)
    (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz C q (qo + d) x⟩ :: cutFd d 12 F) (Q ∧ spec ov key = some x) m' A' c' →
      Wp Post (lc.upd dst (.int IntTy.u32 0)) m' rest) :
    Wp Post lc m (.seq (.call (some dst) S [.var 0, .var jo, .const kp, pe, ce])
      (.seq (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var dst)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var dst))) .skip) rest)) := by
  obtain ⟨v, m', A', c', x, hv, hx, r'⟩ := sec_run hS dst key r a hk hd hd2 hN hF
  have hd0 : (lc.upd dst (.int IntTy.u32 v)) dst = some (.int IntTy.u32 v) := by simp [Locals.upd]
  refine Goal.seq hx (Goal.guard (ne_ev hd0 hv) (truthy_boolVal _) (fun h => ?_) fun h => ?_)
  · have h0 : v ≠ 0 := by simpa using h
    exact ⟨_, _, ExS.ret (EvE.var hd0), ⟨_, rfl⟩, fail _ _ ⟨v, A', c', hv, h0, rfl, r'.T, Classical.byContradiction fun he => by
      have := (r'.sp he).2; simp [h0] at this⟩⟩
  · have h0 : v = 0 := by simpa using h
    subst h0
    simp only [if_true] at r'
    exact k _ _ _ x r'

/-- No stream callbacks. -/
theorem stream_ev (hst : Fld w.c0 184 0) (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.field (.var 0) 16) 168)) .null := by
  have hcl := S.env.ctxLen
  exact ctx_field_ptr (x := none) (o := 184) S (EvE.field (r := .ptr w.cb 184) (evFieldVar (o := 16) h0 S.env.ctx (by omega))
    (by simp only [ptrAddN, S.env.ctx]; exact if_pos (by omega))) hst (by simp) (by omega)

theorem Goal.stream {st : Stmt} (hst : Fld w.c0 184 0) (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) (k : Wp Post lc m rest) :
    Wp Post lc m (.seq (.ite (.load .ptr (.field (.field (.var 0) 16) 168)) st .skip) rest) :=
  Goal.seq (ExS.ite (bc := false) (stream_ev hst S h0) rfl ExS.skip) k

theorem Args.upd {v : Val} (a : w.Args lc jo jp op ov q qo) (h : 0 ≠ dst ∧ jo ≠ dst ∧ jp ≠ dst) : w.Args (lc.upd dst v) jo jp op ov q qo :=
  ⟨by simp [Locals.upd, h.1, a.h0], by simp [Locals.upd, h.2.1, a.ho], by simp [Locals.upd, h.2.2, a.hp], a.jv⟩

/-! ### The sections -/

section
variable (hopt : w.Opts)
include hopt
theorem files_ok : w.SecOk 189 104 UnitC (section' file) := section_ok (f := 187) rfl (by omega) (ObjOk.el (file_ok hopt))
theorem buffers_ok {bin : Bin} (hb : w.BinOk bin) : w.SecOk 190 128 BufferC (sectionIdx (buffer bin)) := section_ok (f := 165) rfl (by omega) (buffer_ok hopt hb)
theorem bufferViews_ok : w.SecOk 191 128 BufferViewC (section' bufferView) := section_ok (f := 166) rfl (by omega) (ObjOk.el (bufferView_ok hopt))
theorem accessors_ok : w.SecOk 192 416 AccessorC (section' accessor) := section_ok (f := 161) rfl (by omega) (ObjOk.el (accessor_ok hopt))
theorem meshes_ok : w.SecOk 193 120 MeshC (section' mesh) := section_ok (f := 175) rfl (by omega) (ObjOk.el (mesh_ok hopt))
theorem nodes_ok : w.SecOk 194 376 NodeC (section' node) := section_ok (f := 176) rfl (by omega) (ObjOk.el (node_ok hopt))
theorem materials_ok : w.SecOk 195 696 MaterialC (section' material) := section_ok (f := 170) rfl (by omega) (ObjOk.el (material_ok hopt))
theorem textures_ok : w.SecOk 196 96 TextureC (section' texture) := section_ok (f := 169) rfl (by omega) (ObjOk.el (texture_ok hopt))
theorem samplers_ok : w.SecOk 197 104 SamplerC (section' sampler) := section_ok (f := 168) rfl (by omega) (ObjOk.el (sampler_ok hopt))
theorem images_ok : w.SecOk 198 176 ImageC (section' image) := section_ok (f := 167) rfl (by omega) (ObjOk.el (image_ok hopt))
theorem skins_ok : w.SecOk 199 112 SkinC (section' skin) := section_ok (f := 177) rfl (by omega) (ObjOk.el (skin_ok hopt))
theorem animations_ok : w.SecOk 200 120 AnimC (section' animation) := section_ok (f := 182) rfl (by omega) (ObjOk.el (animation_ok hopt))
theorem cameras_ok : w.SecOk 201 312 CameraC (section' camera) := section_ok (f := 183) rfl (by omega) (ObjOk.el (camera_ok hopt))
theorem scenes_ok : w.SecOk 202 120 SceneC (section' scene) := section_ok (f := 184) rfl (by omega) (ObjOk.el (scene_ok hopt))
theorem lights_ok : w.SecOk 203 232 LightC (section' light) := section_ok (f := 185) rfl (by omega) (ObjOk.el (light_ok hopt))
theorem audioSources_ok : w.SecOk 204 128 AudioSourceC (section' audioSource) := section_ok (f := 186) rfl (by omega) (ObjOk.el (audioSource_ok hopt))
theorem audioEmitters_ok : w.SecOk 205 264 EmitterC (section' audioEmitter) := section_ok (f := 188) rfl (by omega) (ObjOk.el (audioEmitter_ok hopt))
end

/-! ### KHR_lights_punctual and KHR_audio -/

def khrFds (q qo : Nat) (F : List Fd) (x : List Light) (y : List AudioSource) (z : List AudioEmitter) : List Fd :=
  ⟨232, 12, ArrC 264 EmitterC q (qo + 232) z⟩ :: cutFd 232 12 (⟨248, 12, ArrC 128 AudioSourceC q (qo + 248) y⟩ :: cutFd 248 12
    (⟨216, 12, ArrC 232 LightC q (qo + 216) x⟩ :: cutFd 216 12 F))

def khrQ (ov : Value) (x : List Light) (y : List AudioSource) (z : List AudioEmitter) : Prop :=
  ifObj (ext? ov "KHR_lights_punctual") [] (section' light · "lights") = some x ∧
    ifObj (ext? ov "KHR_audio") [] (section' audioSource · "sources") = some y ∧
    ifObj (ext? ov "KHR_audio") [] (section' audioEmitter · "emitters") = some z

theorem arrC_zero {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {q qo : Nat} {m : Mem} (h : ArrZ q qo m) : ArrC sz C q qo [] m :=
  ⟨h.2, by simp, Or.inl ⟨rfl, h.1⟩⟩

/-- A section that is absent. -/
theorem Run.absent {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {Q' : Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) (hQ : Q') : w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz C q (qo + d) []⟩ :: cutFd d 12 F) (Q ∧ Q') m A c := by
  refine r.weaken (fun f hf => ?_) fun _ h => ⟨h, hQ⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨_, hF, rfl, rfl, fun _ h => arrC_zero h⟩
  · exact ⟨f, (mem_cutFd hf).1, rfl, rfl, fun _ h => h⟩

theorem khr_ok (hopt : w.Opts) (hst : Fld w.c0 184 0) {args : List Expr} (r : w.Run m0 A0 c0 q qo 536 F Q m A c) (hv : w.JV op (some ov))
    (h1 : ⟨216, 12, ArrZ q (qo + 216)⟩ ∈ F) (h2 : ⟨248, 12, ArrZ q (qo + 248)⟩ ∈ F) (h3 : ⟨232, 12, ArrZ q (qo + 232)⟩ ∈ F)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo]) :
    ∃ v s', v < 4294967296 ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some 4) 206 args) .normal ⟨lc.upd 4 (.int IntTy.u32 v), s'.mem, false⟩ ∧
      (w.Bad m0 A0 c0 q qo 536 (.ret (some (.int IntTy.u32 v))) s' ∨
        (v = 0 ∧ ∃ A' c' x y z, w.Run m0 A0 c0 q qo 536 (khrFds q qo F x y z) (Q ∧ khrQ ov x y z) s'.mem A' c')) := by
  suffices H : Wp (fun o s => w.Bad m0 A0 c0 q qo 536 o s ∨ (o = .ret (some (.int IntTy.u32 0)) ∧
      ∃ A' c' x y z, w.Run m0 A0 c0 q qo 536 (khrFds q qo F x y z) (Q ∧ khrQ ov x y z) s.mem A' c'))
      (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) m Gen.tg3__parse_khr_extensions.body by
    obtain ⟨o, s', hx, h | ⟨rfl, h⟩⟩ := H
    · obtain ⟨v, A', c', g1, g2, rfl, g3⟩ := id h
      exact ⟨v, s', g1, ExS.call_dst (fn := Gen.tg3__parse_khr_extensions) ha rfl rfl hx, Or.inl h⟩
    · exact ⟨0, s', by omega, ExS.call_dst (fn := Gen.tg3__parse_khr_extensions) ha rfl rfl hx, Or.inr ⟨rfl, h⟩⟩
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  generalize frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo] = l at a ⊢
  have h2' : (⟨248, 12, ArrZ q (qo + 248)⟩ : Fd) ∈ cutFd 216 12 F := cutFd_keep h2 (Or.inl (by simp))
  have h3' : (⟨232, 12, ArrZ q (qo + 232)⟩ : Fd) ∈ cutFd 248 12 (cutFd 216 12 F) := cutFd_keep (cutFd_keep h3 (Or.inl (by simp))) (Or.inr (by simp))
  refine Goal.get "extensions" r.T.st a.ho hv (by key_lit r.T.st) fun p hp => ?_
  have e1 := ev_lnot (is_object_ev (s := ⟨l.upd 3 p, m, false⟩) (a := .var 3) (EvE.var rfl) (hp.at r.T.st).at)
  refine Goal.guard e1 (truthy_boolVal _) (fun h => ?_) fun h => ?_
  · have hn : obj? ov "extensions" = none := by
      unfold obj?; cases hg : get? ov (str "extensions") with
      | none => rfl
      | some v => rw [hg] at h; cases v <;> simp [isObjV] at h <;> rfl
    refine ⟨_, _, ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega))), ⟨_, rfl⟩, Or.inr ⟨rfl, A, c, [], [], [], ?_⟩⟩
    have r3 := ((r.absent (sz := 232) (C := LightC) h1 trivial).absent (sz := 128) (C := AudioSourceC) (List.mem_cons_of_mem _ h2') trivial).absent (sz := 264) (C := EmitterC)
      (List.mem_cons_of_mem _ (cutFd_keep (List.mem_cons_of_mem _ (cutFd_keep h3 (Or.inl (by simp)))) (Or.inr (by simp)))) trivial
    exact r3.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1.1.1, by simp [khrQ, ext?, hn, ifObj]⟩
  obtain ⟨es, he⟩ : ∃ es, get? ov (str "extensions") = some (.object es) := by
    cases hg : get? ov (str "extensions") with
    | none => rw [hg] at h; simp [isObjV] at h
    | some v => rw [hg] at h; cases v <;> simp [isObjV] at h; exact ⟨_, rfl⟩
  have hext : ∀ n, ext? ov n = obj? (.object es) n := fun n => by unfold ext?; rw [show obj? ov "extensions" = some (.object es) by unfold obj?; rw [he]]; rfl
  rw [he] at hp
  refine Goal.get' "KHR_lights_punctual" r.T.st (jo := 3) rfl hp (by key_lit r.T.st) fun p4 hp4 => ?_
  refine Goal.get' "KHR_audio" r.T.st (jo := 3) rfl hp (by key_lit r.T.st) fun p5 hp5 => ?_
  generalize hl' : ((l.upd 3 p).upd 4 p4).upd 5 p5 = l'
  have b0 : l' 0 = some (.ptr w.cb 0) := by rw [← hl']; exact a.h0
  have b2 : l' 2 = some (.ptr q qo) := by rw [← hl']; exact a.hp
  have b4 : l' 4 = some p4 := by rw [← hl']; rfl
  have b5 : l' 5 = some p5 := by rw [← hl']; rfl
  clear hl' e1 a
  refine Goal.either (fun l1 m1 => (l1 0 = some (.ptr w.cb 0) ∧ l1 2 = some (.ptr q qo) ∧ l1 5 = some p5) ∧ ∃ A1 c1 x,
      w.Run m0 A0 c0 q qo 536 (⟨216, 12, ArrC 232 LightC q (qo + 216) x⟩ :: cutFd 216 12 F)
        (Q ∧ ifObj (ext? ov "KHR_lights_punctual") [] (section' light · "lights") = some x) m1 A1 c1) ?_ ?_
  · refine Goal.isObj r.T.st b4 hp4 (fun v hov hv4 => ?_) fun hn => ?_
    · refine Goal.sec (lights_ok hopt) "lights" (fun o s h => Or.inr ⟨by obtain ⟨_, _, _, _, _, rfl, _⟩ := id h; exact ⟨_, rfl⟩, Or.inl h⟩) r
        ⟨b0, b4, b2, hv4⟩ (by key_lit r.T.st) rfl rfl (by omega) h1 fun m1 A1 c1 x r1 => ?_
      refine ⟨_, _, ExS.ite (bc := false) (stream_ev hst r1.T.st (by exact b0)) rfl ExS.skip, Or.inl ⟨rfl, rfl, ⟨b0, b2, b5⟩, A1, c1, x, ?_⟩⟩
      rw [hext, hov]; exact r1
    · refine Goal.skip (Or.inl ⟨rfl, rfl, ⟨b0, b2, b5⟩, A, c, [], r.absent h1 ?_⟩)
      rw [hext, hn]; rfl
  rintro l1 m1 ⟨⟨b0, b2, b5⟩, A1, c1, x, r1⟩
  refine Goal.either (fun l2 m2 => ∃ A2 c2 y z, w.Run m0 A0 c0 q qo 536 (khrFds q qo F x y z) (Q ∧ khrQ ov x y z) m2 A2 c2) ?_ ?_
  · refine Goal.isObj r1.T.st b5 hp5 (fun v hov hv5 => ?_) fun hn => ?_
    · refine Goal.sec (audioSources_ok hopt) "sources" (fun o s h => Or.inr ⟨by obtain ⟨_, _, _, _, _, rfl, _⟩ := id h; exact ⟨_, rfl⟩, Or.inl h⟩) r1
        ⟨b0, b5, b2, hv5⟩ (by key_lit r1.T.st) rfl rfl (by omega) (List.mem_cons_of_mem _ h2') fun m2 A2 c2 y r2 => ?_
      have a2 : w.Args (l1.upd 6 (.int IntTy.u32 0)) 5 2 p5 v q qo := ⟨b0, b5, b2, hv5⟩
      obtain ⟨k, m3, A3, c3, z, hk, hx, r3⟩ := sec_run (audioEmitters_ok hopt) 6 "emitters" (kp := .ptr 4096 5956) (d := 232)
        (pe := .field (.var 2) 232) (ce := .field (.var 2) 240) r2 a2 (by key_lit r2.T.st) rfl rfl (by omega)
        (List.mem_cons_of_mem _ (cutFd_keep (List.mem_cons_of_mem _ (cutFd_keep h3 (Or.inl (by simp)))) (Or.inr (by simp))))
      refine Goal.seq hx (Goal.ite (ne_ev (i := 6) rfl hk) (truthy_boolVal _) (fun h => ?_) fun h => ?_)
      · have h0 : k ≠ 0 := by simpa using h
        exact ⟨_, _, ExS.ret (EvE.var (i := 6) rfl), Or.inr ⟨⟨_, rfl⟩, Or.inl ⟨k, A3, c3, hk, h0, rfl, r3.T, Classical.byContradiction fun he => by
          have := (r3.sp he).2; simp [h0] at this⟩⟩⟩
      · have h0 : k = 0 := by simpa using h
        subst h0
        refine Goal.skip (Or.inl ⟨rfl, rfl, A3, c3, y, z, r3.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1.1.1, h.1.1.2, ?_, ?_⟩⟩)
        · rw [hext, hov]; exact h.1.2
        · rw [hext, hov]; exact h.2
    · refine Goal.skip (Or.inl ⟨rfl, rfl, A1, c1, [], [], ?_⟩)
      have r3 := (r1.absent (sz := 128) (C := AudioSourceC) (List.mem_cons_of_mem _ h2') trivial).absent (sz := 264) (C := EmitterC)
        (List.mem_cons_of_mem _ (cutFd_keep (List.mem_cons_of_mem _ (cutFd_keep h3 (Or.inl (by simp)))) (Or.inr (by simp)))) trivial
      exact r3.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1.1.1, h.1.1.2, by rw [hext, hn]; rfl, by rw [hext, hn]; rfl⟩
  · rintro l2 m2 ⟨A2, c2, y, z, r2⟩
    exact ⟨_, _, ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega))), Or.inr ⟨rfl, A2, c2, x, y, z, r2⟩⟩

/-! ### The document -/

/-- `tg3__model_init` -/
def ModelInit (q qo : Nat) (m : Mem) : Prop := Zs q qo 292 m ∧ I32 q (qo + 292) (-1) m ∧ Zs q (qo + 296) 240 m

/-- The parse options as the specification sees them. Callbacks other than the
    allocator are absent. -/
structure DocOpts (w : World) (bin : Bin) (req : Bool) (o : Validate.Options) : Prop where
  base : w.Opts
  bin : w.BinOk bin
  noStream : Fld w.c0 184 0
  req : ∃ n, Fld32 w.c0 16 n ∧ decide (n % 2 = 1) = req
  indices : ∃ n, Fld32 w.c0 232 n ∧ decide (n ≠ 0) = o.validateIndices
  ranges : ∃ n, Fld32 w.c0 236 n ∧ decide (n ≠ 0) = o.validateRanges
  strict : ∃ n, Fld32 w.c0 20 n ∧ decide (n = 1) = (o.strictness == .strict)

def assetSpec (req : Bool) (doc : Value) : Option Bytes :=
  match obj? doc "asset" with
  | some a => asset a
  | none => if req then none else some []

theorem DocOpts.at {bin : Bin} {req : Bool} {o : Validate.Options} (h : w.DocOpts bin req o) (S : w.St m A c) : OptsAt m w.cb 0 o := by
  have hl := S.env.ctxLen
  obtain ⟨a, a1, a2⟩ := h.indices
  obtain ⟨b, b1, b2⟩ := h.ranges
  obtain ⟨d, d1, d2⟩ := h.strict
  have a1 := S.fld32 a1 (by omega); have b1 := S.fld32 b1 (by omega); have d1 := S.fld32 d1 (by omega)
  exact ⟨c, S.env.ctx, by omega, ⟨a, a1.2.2, a1.2.1, a2⟩, ⟨b, b1.2.2, b1.2.1, b2⟩, ⟨d, d1.2.2, d1.2.1, d2⟩⟩

def initFds (q qo : Nat) : List Fd := [Az q qo 8, Az q qo 24, Az q qo 40, Az q qo 56, Az q qo 72, Az q qo 88, Az q qo 104, Az q qo 120, Az q qo 136, Az q qo 152,
      Az q qo 168, Az q qo 184, Az q qo 200, Az q qo 216, Az q qo 232, Az q qo 248, Az q qo 264, Az q qo 280, Az q qo 296, Az q qo 312,
      ⟨328, 136, AssetC q (qo + 328) []⟩]

theorem init_fds (S : w.St m A c) (O : w.Out m A q qo 536) (h : ModelInit q qo m) :
    w.Run m A c q qo 536 (initFds q qo) True m A c := by
  obtain ⟨h1, _, h2⟩ := h
  have T : w.To m A c m A c Nil := S.refl _
  have g1 : ∀ d, d + 12 ≤ 292 → d + 12 ≤ 536 ∧ Holds w.ap w.cb m A (Rest m A q (qo + d) 12) (ArrZ q (qo + d)) := fun d hd =>
    ⟨by omega, (zs_holds (O.sub (Nat.le_refl _) (by omega)) T h1 hd).imp fun _ h => h.arrZ⟩
  have g2 : ∀ d, 296 ≤ d → d + 12 ≤ 536 → d + 12 ≤ 536 ∧ Holds w.ap w.cb m A (Rest m A q (qo + d) 12) (ArrZ q (qo + d)) := fun d hd hd' => by
    have := zs_holds (d := d - 296) (k := 12) (O.sub (qo' := qo + 296) (n' := 240) (by omega) (by omega)) T h2 (by omega)
    rw [show qo + 296 + (d - 296) = qo + d by omega] at this
    exact ⟨hd', this.imp fun _ h => h.arrZ⟩
  have g3 : Holds w.ap w.cb m A (Rest m A q (qo + 328) 136) (AssetC q (qo + 328) []) := by
    have := zs_holds (d := 32) (k := 136) (O.sub (qo' := qo + 296) (n' := 240) (by omega) (by omega)) T h2 (by omega)
    exact this.imp fun _ h => strC_nil (h.at (Nat.le_refl _) (by omega)) (h.at (by omega) (by omega))
  refine ⟨T.any, O, ?_, fun _ => trivial⟩
  unfold initFds
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega),
    g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega), g1 _ (by omega),
    g1 _ (by omega), g2 _ (by omega) (by omega), g2 _ (by omega) (by omega), by omega, g3⟩

theorem Goal.strings (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c) {par : Val} {path : Expr}
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d)
    (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC 16 StrC q (qo + d) x⟩ :: cutFd d 12 F)
      (Q ∧ some (FromJson.strings ov key) = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 140 [.var 0, .var jo, .const kp, pe, ce, .const (boolVal false), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := strings_call r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega))
        (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil))))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

/-- The result of building and validating the model. -/
def DocR (w : World) (bin : Bin) (req : Bool) (vo : Validate.Options) (doc : Value) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo : Nat)
    (o : Outcome) (s : State) : Prop :=
  w.Bad m0 A0 c0 q qo 536 o s ∨ ∃ mo A' c', o = .ret (some (.int IntTy.u32 (Code.toC (Validate.validate vo mo)))) ∧
    fromJson bin req doc = some mo ∧ w.To m0 A0 c0 s.mem A' c' (Reg q qo 536) ∧ ¬ hasErr c' ∧ ModelC q qo mo s.mem

/-- `tg3__str_eq_cstr(s, "literal")`; an empty string may be a null pointer. -/
theorem str_eq_ev {s cs : Bytes} {k : Nat} (S : w.St m A c) (O : w.Out m A q qo N) (hj : lc jp = some (.ptr q qo))
    (hd : offE jp pe = some d) (hN : d + 16 ≤ N) (h : StrC q (qo + d) s m)
    (hl : k + cs.length < Gen.literals.length) (hc : (Gen.literals.drop k).take cs.length = cs)
    (h0 : Gen.literals[k + cs.length]? = some 0) (hnz : ∀ i < cs.length, cs[i]? ≠ some 0) (hlen : cs.length < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 26 [pe, .const (.ptr 4096 k)]) (boolVal (decide (s = cs))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have he := O.offE hj hd (by omega)
  obtain ⟨blk, hO⟩ := O.ex
  have hb := hO.len
  have g := h1.get hO.mem
  rw [encodeLE_length] at g
  have hv : (Val.int IntTy.i32 (if s = cs then 1 else 0)) = boolVal (decide (s = cs)) := by
    by_cases h : s = cs <;> simp [h, boolVal]
  rw [← hv]
  rcases h3 with ⟨rfl, h3⟩ | ⟨b, o, hb32, ho, h3, h4⟩
  · exact evStrEqCstr lc m false q (qo + d) 4096 k ⟨4096, 0⟩ blk Gen.literals Gen.literals [] cs pe he hO.mem S.lits (by omega)
      g.2 h2 (fun h => by simp at h) ⟨by decide, by decide⟩ S.lits (by simp) (by simp) hc h0 hnz hlen
  · obtain ⟨sb, g1, g2, g3⟩ := h4.left
    have g' := h3.get hO.mem
    rw [encodeLE_length] at g'
    exact evStrEqCstr lc m false q (qo + d) 4096 k ⟨b, o⟩ blk Gen.literals sb s cs pe he hO.mem S.lits (by omega)
      g.2 h2 (fun _ => g'.2) ⟨by show b < _; omega, by show o < _; omega⟩ g1 g2 g3 hc h0 hnz hlen

theorem hasErr_of_run (r : w.Run m0 A0 c0 q qo N F Q m A c) (h : ¬ Q) : hasErr c := Classical.byContradiction fun he => h (r.sp he)

theorem bufErr_step' (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {code msg : Nat} {p : Val} (hc : code < 2147483648) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (errJ [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 code))), (.const (.ptr 4096 msg)), (.const p),
      (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .normal ⟨lc, m', false⟩ ∧ w.To m A c m' A c' Nil ∧ hasErr c' := by
  refine err_step S h0 fun m' c' S' => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ctxp S' h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) (vfree_cast_u32_i32 _ hc)⟩,
    ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩⟩

/-- `if (ctx->out_of_memory) return TG3_ERR_OUT_OF_MEMORY;` -/
theorem Goal.oom (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s) (r : w.Run m0 A0 c0 q qo N F Q m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (k : Wp Post lc m rest) :
    Wp Post lc m (.seq (.ite (.load (.int IntTy.i32) (.field (.var 0) 288)) (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 50))))) .skip) rest) :=
  Goal.guard (ctx_flag r.T.st h0 (by omega)) (truthy_i32 _) (fun h => ⟨_, _, ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 50 (by omega))), ⟨_, rfl⟩,
    fail _ _ ⟨50, A, c, by omega, by omega, rfl, r.T, r.T.st.inv (show flagAt c 288 ≠ 0 from by simpa using h)⟩⟩) fun _ => k

theorem code_ok {x : Validate.Code} : Code.toC x < 2147483648 := by cases x <;> decide

theorem from_json_ok {bin : Bin} {req : Bool} {vo : Validate.Options} (H : w.DocOpts bin req vo) {doc : Value} {args : List Expr}
    (S : w.St m A c) (O : w.Out m A q qo 536) (hi : ModelInit q qo m) (hv : w.JV op (some doc))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo]) :
    ∃ v s', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 207 args) .normal ⟨lc.upd d (.int IntTy.u32 v), s'.mem, false⟩ ∧
      w.DocR bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 v))) s' := by
  suffices X : Wp (w.DocR bin req vo doc m A c q qo) (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) m Gen.tg3__parse_from_json.body by
    obtain ⟨o, s', hx, h⟩ := X
    have : ∃ v, o = .ret (some (.int IntTy.u32 v)) := by
      rcases h with ⟨v, _, _, _, _, h, _⟩ | ⟨mo, _, _, h, _⟩ <;> exact ⟨_, h⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, s', ExS.call_dst (fn := Gen.tg3__parse_from_json) ha rfl rfl hx, h⟩
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op doc q qo := ⟨rfl, rfl, rfl, hv⟩
  generalize frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo] = l at a ⊢
  have r := init_fds S O hi
  clear ha
  have fail : ∀ o s, w.Bad m A c q qo 536 o s → w.DocR bin req vo doc m A c q qo o s := fun _ _ h => Or.inl h
  have hst := H.noStream
  have hopt := H.base
  refine Goal.get "asset" S a.ho hv (by key_lit S) fun p hp => ?_
  replace a : w.Args (l.upd 3 p) 1 2 op doc q qo := a.upd (by omega)
  have b3 : (l.upd 3 p) 3 = some p := rfl
  generalize l.upd 3 p = l3 at a b3 ⊢
  refine Goal.either (fun l1 m1 => l1 = l3 ∧ ∃ A1 c1 v, w.Run m A c q qo 536 (⟨328, 136, AssetC q (qo + 328) v⟩ :: cutFd 328 136 (initFds q qo)) (True ∧ assetSpec req doc = some v) m1 A1 c1) ?_ ?_
  · refine Goal.isObj S b3 hp (fun v hov hv3 => ?_) fun hn => ?_
    · obtain ⟨m', hx, hr⟩ := asset_ok hopt S (O.sub (qo' := qo + 328) (n' := 136) (by omega) (by omega)) hv3
        (args := [.var 0, .var 3, .field (.var 2) 328]) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var b3) (EvArgs.cons (O.offE a.hp rfl (by omega)) EvArgs.nil)))
      obtain ⟨A', c', x, r'⟩ := r.res (by omega) hr
      exact ⟨_, _, hx, Or.inl ⟨rfl, rfl, rfl, A', c', x, by rw [assetSpec, hov]; exact r'⟩⟩
    · obtain ⟨n, hn1, hn2⟩ := H.req
      have hf := S.fld32 hn1 (by omega)
      have hcl := S.env.ctxLen
      have e : EvE Gen.prog ⟨l3, m, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 0)) (.int IntTy.u32 n) :=
        evLoadIntAt l3 m false _ w.cb 16 c IntTy.u32 4 n (EvE.field (r := .ptr w.cb 16) (evFieldVar (o := 16) a.h0 S.env.ctx (by omega))
          (by simp only [ptrAddN, S.env.ctx]; exact if_pos (by omega))) rfl S.env.ctx hf.1 (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hf.2.2) hf.2.1
      have e2 : EvE Gen.prog ⟨l3, m, false⟩ (.bin .band (some IntTy.u32) (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 0)) (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
          (.int IntTy.u32 (n % 2)) := EvE.bin e (EvE.cast (EvE.const _) (vfree_cast_u32_i32 1 (by omega))) (by
        have := hf.2.2
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus])
      have ht : truthy (.int IntTy.u32 (n % 2)) = .ok req := by
        rw [← hn2]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl
      refine Goal.ite e2 ht (fun h => ?_) fun h => ?_
      · obtain ⟨m', c', hx, T, he⟩ := bufErr_step' (lc := l3) S a.h0 (code := 30) (msg := 6278) (p := .ptr 4096 1135) (by omega)
        exact ⟨_, _, ExS.seq hx (ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 30 (by omega)))), Or.inr ⟨⟨_, rfl⟩, fail _ _ ⟨30, A, c', by omega, by omega, rfl, T.any, he⟩⟩⟩
      · refine Goal.skip (Or.inl ⟨rfl, rfl, rfl, A, c, [], r.weaken (fun f hf => ?_) fun _ h' => ⟨h', by rw [assetSpec, hn, h]; rfl⟩⟩)
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨⟨328, 136, AssetC q (qo + 328) []⟩, by unfold initFds; fd_mem, rfl, rfl, fun _ h => h⟩
        · exact ⟨f, (mem_cutFd hf).1, rfl, rfl, fun _ h => h⟩
  clear r
  rintro l1 m1 ⟨hl, A1, c1, ver, r⟩
  subst hl
  clear hi b3 hp
  unfold initFds at r
  norm_run r
  refine Goal.oom fail r a.h0 ?_
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.strings "extensionsUsed" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m2 A2 c2 xU r => ?_
  norm_run r
  refine Goal.strings "extensionsRequired" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m2 A2 c2 xR r => ?_
  norm_run r
  refine Goal.ints false "thumbnails" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m2 A2 c2 xT r => ?_
  norm_run r
  refine Goal.sec (files_ok hopt) "files" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xF r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m2 A2 c2 r => ?_
  norm_run r
  refine Goal.int false "scene" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m2 A2 c2 xS r => ?_
  norm_run r
  refine Goal.sec (buffers_ok hopt H.bin) "buffers" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xB r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (bufferViews_ok hopt) "bufferViews" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xV r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (accessors_ok hopt) "accessors" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xA r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (meshes_ok hopt) "meshes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xM r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (nodes_ok hopt) "nodes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xN r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (materials_ok hopt) "materials" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xMa r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (textures_ok hopt) "textures" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xTe r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (samplers_ok hopt) "samplers" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSa r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (images_ok hopt) "images" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xI r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (skins_ok hopt) "skins" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSk r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (animations_ok hopt) "animations" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xAn r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (cameras_ok hopt) "cameras" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xC r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream hst r.T.st a.h0 ?_
  refine Goal.sec (scenes_ok hopt) "scenes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSc r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  have hsc : ArrC 120 SceneC q (qo + 200) xSc m2 := r.now (off := 200) (wd := 12) (by fd_mem)
  have hver : AssetC q (qo + 328) ver m2 := r.now (off := 328) (wd := 136) (by fd_mem)
  have eg : EvE Gen.prog ⟨l2, m2, false⟩ (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.var 2) 208)) (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
      (boolVal (decide (xSc.length > 1))) :=
    EvE.bin (ld32 (d := 208) r.out a.hp rfl (by omega) hsc.1 hsc.2.1 rfl) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 1 (by omega))) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have es := str_eq_ev (cs := str "2.1") (k := 6392) (pe := .field (.field (.var 2) 328) 0) (d := 328) r.T.st r.out a.hp rfl (by omega) hver
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 := evLandBool _ _ false _ _ _ _ eg es
  have x1 : ∀ {args : List Expr}, (∃ vs, EvArgs Gen.prog ⟨l2, m2, false⟩ args vs) → ExS Gen.prog ⟨l2, m2, false⟩ (.ite _ (.sink args) .skip) .normal ⟨l2, m2, false⟩ :=
    fun ⟨vs, h⟩ => by
      cases hb : decide (xSc.length > 1) && decide (ver = str "2.1") with
      | true => rw [hb] at e1; exact ExS.ite (bc := true) e1 rfl (ExS.sink h rfl)
      | false => rw [hb] at e1; exact ExS.ite (bc := false) e1 rfl ExS.skip
  refine Goal.seq (x1 (evArgs_ex ?_)) ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ctxp r.T.st a.h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩,
      ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩⟩
  clear x1 e1 es eg hsc hver
  refine Goal.stream hst r.T.st a.h0 ?_
  obtain ⟨v, s', hv32, hx, hr⟩ := khr_ok hopt hst (args := [.var 0, .var 1, .var 2]) r hv (by fd_mem) (by fd_mem) (by fd_mem)
    (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.var a.hp) EvArgs.nil)))
  refine Goal.seq hx ?_
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 v) (by omega)
  have e4 : (l2.upd 4 (.int IntTy.u32 v)) 4 = some (.int IntTy.u32 v) := rfl
  generalize l2.upd 4 (.int IntTy.u32 v) = l5 at a e4 ⊢
  rcases hr with hbad | ⟨rfl, A3, c3, xL, xAs, xAe, r'⟩
  · have hv0 : v ≠ 0 := by obtain ⟨u, _, _, _, g, h, _⟩ := id hbad; cases h; exact g
    refine Goal.guard (ne_ev e4 hv32) (truthy_boolVal _) (fun _ => ⟨_, _, ExS.ret (EvE.var e4), ⟨_, rfl⟩, fail _ _ hbad⟩) fun h => ?_
    simp at h; exact absurd h hv0
  clear r hx
  have r := r'
  clear r'
  generalize s'.mem = m3 at r ⊢
  refine Goal.guard (ne_ev e4 hv32) (truthy_boolVal _) (fun h => by simp at h) fun _ => ?_
  unfold khrFds at r
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m2 A2 c2 r => ?_
  norm_run r
  refine Goal.oom fail r a.h0 ?_
  have hM : ModelC q qo { version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } m2 := {
    accessors := r.now (off := 8) (wd := 12) (by fd_mem)
    animations := r.now (off := 24) (wd := 12) (by fd_mem)
    buffers := r.now (off := 40) (wd := 12) (by fd_mem)
    bufferViews := r.now (off := 56) (wd := 12) (by fd_mem)
    materials := r.now (off := 72) (wd := 12) (by fd_mem)
    meshes := r.now (off := 88) (wd := 12) (by fd_mem)
    nodes := r.now (off := 104) (wd := 12) (by fd_mem)
    textures := r.now (off := 120) (wd := 12) (by fd_mem)
    images := r.now (off := 136) (wd := 12) (by fd_mem)
    skins := r.now (off := 152) (wd := 12) (by fd_mem)
    samplers := r.now (off := 168) (wd := 12) (by fd_mem)
    cameras := r.now (off := 184) (wd := 12) (by fd_mem)
    scenes := r.now (off := 200) (wd := 12) (by fd_mem)
    lights := r.now (off := 216) (wd := 12) (by fd_mem)
    audioEmitters := r.now (off := 232) (wd := 12) (by fd_mem)
    audioSources := r.now (off := 248) (wd := 12) (by fd_mem)
    thumbnails := r.now (off := 280) (wd := 12) (by fd_mem)
    defaultScene := r.now (off := 292) (wd := 4) (by fd_mem)
    extensionsUsed := r.now (off := 296) (wd := 12) (by fd_mem)
    extensionsRequired := r.now (off := 312) (wd := 12) (by fd_mem)
    version := r.now (off := 328) (wd := 136) (by fd_mem) }
  have hspec : ¬ hasErr c2 → fromJson bin req doc = some { version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } := fun he => by
    have h := r.sp he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20, h21, h22⟩ := h
    unfold assetSpec at h1
    unfold fromJson
    have e2 := Option.some.inj h2
    have e3 := Option.some.inj h3
    cases ho : obj? doc "asset" with
    | some a =>
      rw [ho] at h1
      simp only [Option.bind_eq_bind, Option.bind_some, h1, h5, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, e2, e3]
      rfl
    | none =>
      rw [ho] at h1
      cases req with
      | true => simp at h1
      | false =>
        have hv : ver = [] := by simpa using h1.symm
        subst hv
        simp only [Option.bind_eq_bind, Option.bind_some, h5, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, e2, e3]
        rfl
  have hT := r.T
  generalize hmo : ({ version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } : Model) = mo at hM hspec
  clear r hmo
  obtain ⟨mblk, ⟨hL⟩⟩ := modelLayout hT.st.lits hM
  have hcl := hT.st.env.ctxLen
  have hval := validate_model_call l5 m2 4 [.var 0, .var 2] w.cb 0 q qo mblk vo mo (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.hp) EvArgs.nil))
    ⟨⟨c2, hT.st.env.ctx, by omega⟩⟩ (H.at hT.st) hL
  refine Goal.seq hval ?_
  have hcode := code_ok (x := Validate.validate vo mo)
  have ok : ¬ hasErr c2 → ∀ {l' : Locals}, w.DocR bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 (Code.toC (Validate.validate vo mo))))) ⟨l', m2, false⟩ :=
    fun he l' => Or.inr ⟨mo, A2, c2, rfl, hspec he, hT, he, hM⟩
  have ef := ctx_flag (lc := l5.upd 4 (.int IntTy.u32 (Code.toC (Validate.validate vo mo)))) hT.st a.h0 (k := 284) (by omega)
  refine Goal.guard (ne_ev (i := 4) rfl (by omega)) (truthy_boolVal _) (fun h => ?_) fun h => ?_
  · refine ⟨_, _, ExS.ret (EvE.var (i := 4) rfl), ⟨_, rfl⟩, ?_⟩
    by_cases he : hasErr c2
    · exact Or.inl ⟨_, A2, c2, by omega, by simpa using h, rfl, hT, he⟩
    · exact ok he
  · have h0 : Code.toC (Validate.validate vo mo) = 0 := by simpa using h
    by_cases he : hasErr c2
    · have he' : flagAt c2 284 ≠ 0 := he
      exact ⟨_, _, ExS.ret (EvE.cast (EvE.cond (bc := true) ef (by rw [truthy_i32]; simp [he']) (EvE.const _)) (vfree_cast_u32_i32 10 (by omega))),
        Or.inl ⟨10, A2, c2, by omega, by omega, rfl, hT, he⟩⟩
    · have he' : flagAt c2 284 = 0 := Classical.byContradiction he
      refine ⟨_, _, ExS.ret (EvE.cast (EvE.cond (bc := false) ef (by rw [truthy_i32]; simp [he']) (EvE.const _)) (vfree_cast_u32_i32 0 (by omega))), ?_⟩
      have := ok he (l' := l5.upd 4 (.int IntTy.u32 (Code.toC (Validate.validate vo mo))))
      rw [h0] at this ⊢; exact this

/-- `tg3__model_init(out)` establishes the precondition of `from_json_ok`. -/
theorem model_init_ok {args : List Expr} (S : w.St m A c) (O : w.Out m A q qo 536) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo]) :
    ∃ m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (.call none 142 args) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A' c' (Reg q qo 536) ∧ ModelInit q qo m' := by
  obtain ⟨m1, A1, c1, x1, T1, z⟩ := zero_call (lc := frameLocals [0] [.ptr q qo]) (args := [.var 0, .const (.int IntTy.u64 536)]) S O (by omega)
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have O1 := O.next T1
  obtain ⟨m2, x2, T2, a2⟩ := store_i32 (lc := frameLocals [0] [.ptr q qo]) (vE := .un .neg IntTy.i32 (.const (.int IntTy.i32 1))) (v := wrap32 (-1)) T1.st (O1.sub (qo' := qo + 292) (n' := 4) (by omega) (by omega))
    (O1.ev_field (k := 292) (EvE.var (i := 0) rfl) (by omega)) (EvE.un (EvE.const _) rfl)
  have keep : ∀ d k, d + k ≤ 536 → (d + k ≤ 292 ∨ 296 ≤ d) → Zs q (qo + d) k m2 := fun d k h1 h2 => by
    have := (zs_holds O T1 z h1).step (R := Reg q (qo + 292) 4) T2.step (fun x i _ _ h => ⟨by
      obtain ⟨rfl, h3, h4⟩ := h; exact O.old (by omega) (by omega), fun h' => by have := h.2; have := h'.2; omega⟩) T2.st.env.nodup
    exact this.now T2.st.env.own
  refine ⟨m2, A1, c1, ExS.call_any (fn := Gen.tg3__model_init) ha rfl rfl (ExS.seq x1 x2) (Or.inl rfl), T1.trans T2 fun x i _ _ h => ⟨h.1, by have := h.2; omega, by have := h.2; omega⟩, ?_, a2, ?_⟩
  · exact keep 0 292 (by omega) (by omega)
  · exact keep 296 240 (by omega) (by omega)

/-- If the parser returns `TG3_OK`, the document has a model by the
    specification, the model passes validation, and it is what the output
    struct holds, in the layout of the validator's theorems. -/
theorem DocR.ok {bin : Bin} {req : Bool} {vo : Validate.Options} {doc : Value} {s : State}
    (h : w.DocR bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 0))) s) :
    ∃ mo mblk, fromJson bin req doc = some mo ∧ Validate.validate vo mo = .ok ∧ ModelC q qo mo s.mem ∧ Nonempty (ModelLayout s.mem q qo mblk mo) := by
  rcases h with ⟨v, _, _, _, hv, h, _⟩ | ⟨mo, A', c', h, h1, T, _, h2⟩
  · simp at h; omega
  · obtain ⟨mblk, hL⟩ := modelLayout T.st.lits h2
    refine ⟨mo, mblk, h1, ?_, h2, hL⟩
    have h0 : Code.toC (Validate.validate vo mo) = 0 := by simpa using h.symm
    revert h0
    cases Validate.validate vo mo <;> simp [Code.toC]

end World
end GlTF.C.Proofs
