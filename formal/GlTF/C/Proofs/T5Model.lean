/-
  T5: from the JSON document to the model.
-/
import GlTF.C.Proofs.T5Layout
import GlTF.C.Proofs.T5Stream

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
theorem sec_run {α : Type} {S sz : Nat} {C : Nat → Nat → α → Mem → Prop} {P : Value → String → List α → Prop}
    (hS : w.SecOkP S sz C P) (dst : Nat) (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c) (a : w.Args lc jo jp op ov q qo)
    (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) :
    ∃ v m' A' c' x, v < 4294967296 ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some dst) S [.var 0, .var jo, .const kp, pe, ce]) .normal
        ⟨lc.upd dst (.int IntTy.u32 v), m', false⟩ ∧
      w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz (Full sz C) q (qo + d) x⟩ :: cutFd d 12 F) (Q ∧ (v = 0 ∧ P ov key x)) m' A' c' := by
  obtain ⟨v, m', hv, hx, hr⟩ := hS (d := dst) (args := [.var 0, .var jo, .const kp, pe, ce]) r.T.st (r.out.sub (qo' := qo + d) (n' := 12) (by omega) (by omega)) (r.now hF) a.jv hk
    (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega)) EvArgs.nil)))))
  obtain ⟨A', c', x, r'⟩ := r.resP hN hr
  exact ⟨v, m', A', c', x, hv, hx, r'⟩

/-- What a failing step leaves. -/
def Bad (w : World) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat) (o : Outcome) (s : State) : Prop :=
  ∃ v A' c', v < 4294967296 ∧ v ≠ 0 ∧ o = .ret (some (.int IntTy.u32 v)) ∧ w.To m0 A0 c0 s.mem A' c' (Reg q qo N) ∧ (hasErr c' ∨ v = 70)

/-- `err = section(...); if (err) return err;` -/
theorem Goal.sec {α : Type} {S sz : Nat} {C : Nat → Nat → α → Mem → Prop} {P : Value → String → List α → Prop}
    (hS : w.SecOkP S sz C P) (key : String) (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s)
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (a : w.Args lc jo jp op ov q qo)
    (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz (Full sz C) q (qo + d) x⟩ :: cutFd d 12 F) (Q ∧ P ov key x) m' A' c' →
      Wp Post (lc.upd dst (.int IntTy.u32 0)) m' rest) :
    Wp Post lc m (.seq (.call (some dst) S [.var 0, .var jo, .const kp, pe, ce])
      (.seq (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var dst)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var dst))) .skip) rest)) := by
  obtain ⟨v, m', A', c', x, hv, hx, r'⟩ := sec_run hS dst key r a hk hd hd2 hN hF
  have hd0 : (lc.upd dst (.int IntTy.u32 v)) dst = some (.int IntTy.u32 v) := by simp [Locals.upd]
  refine Goal.seq hx (Goal.guard (ne_ev hd0 hv) (truthy_boolVal _) (fun h => ?_) fun h => ?_)
  · have h0 : v ≠ 0 := by simpa using h
    exact ⟨_, _, ExS.ret (EvE.var hd0), ⟨_, rfl⟩, fail _ _ ⟨v, A', c', hv, h0, rfl, r'.T, Or.inl (Classical.byContradiction fun he => h0 (r'.sp he).2.1)⟩⟩
  · have h0 : v = 0 := by simpa using h
    subst h0
    exact k _ _ _ x (r'.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1, h.2.2⟩)

theorem Args.upd {v : Val} (a : w.Args lc jo jp op ov q qo) (h : 0 ≠ dst ∧ jo ≠ dst ∧ jp ≠ dst) : w.Args (lc.upd dst v) jo jp op ov q qo :=
  ⟨by simp [Locals.upd, h.1, a.h0], by simp [Locals.upd, h.2.1, a.ho], by simp [Locals.upd, h.2.2, a.hp], a.jv⟩

theorem stream_ptr (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var 0) 16) 168) (.ptr w.cb 184) := by
  have hcl := S.env.ctxLen
  exact EvE.field (r := .ptr w.cb 184) (evFieldVar (o := 16) h0 S.env.ctx (by omega)) (by simp only [ptrAddN, S.env.ctx]; exact if_pos (by omega))

/-- `if (opts.stream) { err = tg3__stream_x(opts.stream, ...); if (err) return err; }` -/
theorem stream_blk {G : Nat} {fn : Func} {args : List Expr} {vs : List Val} (hst : w.StreamOk) (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s)
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (h0 : lc 0 = some (.ptr w.cb 0)) (hG : Gen.prog G = some fn) (hl : fn.params.length = vs.length + 1)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs)
    (h : ∀ b o blk, w.J b → w.mj b = some blk → o + 128 ≤ blk.length → Wp (w.StreamR m A c) (frameLocals fn.params (.ptr b o :: vs)) m fn.body)
    (k : ∀ m' lc', (lc' = lc ∨ lc' = lc.upd dst (.int IntTy.u32 0)) → w.Run m0 A0 c0 q qo N F Q m' A c → Post .normal ⟨lc', m', false⟩) :
    Wp Post lc m (.ite (.load .ptr (.field (.field (.var 0) 16) 168)) (.seq (.call (some dst) G (.load .ptr (.field (.field (.var 0) 16) 168) :: args))
      (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var dst)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var dst))) .skip)) .skip) := by
  have S := r.T.st
  rcases hst with hf | ⟨b, o, blk, hf, h1, h2, h3, h4, h5⟩
  · exact ⟨_, _, ExS.ite (bc := false) (ctx_field_ptr (x := none) (o := 184) S (stream_ptr S h0) hf (by simp) (by omega)) rfl ExS.skip, k _ _ (Or.inl rfl) r⟩
  have e : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.field (.var 0) 16) 168)) (.ptr b o) :=
    evLoadFldPtr' (stream_ptr S h0) S.env.ctx (hf.ctxTo S.ctx (by omega)) (by omega) h3
  obtain ⟨o, s', hx, v, hv, rfl, T⟩ := h b o blk h1 h4 h5
  have x := ExS.call_dst (d := dst) (EvArgs.cons e ha) hG (by simpa using hl) hx
  have hd0 : (lc.upd dst (.int IntTy.u32 v)) dst = some (.int IntTy.u32 v) := by simp [Locals.upd]
  have hv32 : v < 4294967296 := by omega
  rcases hv with rfl | rfl
  · exact ⟨_, _, ExS.ite (bc := true) e rfl (ExS.seq x (ExS.ite (bc := false) (ne_ev hd0 hv32) rfl ExS.skip)), k _ _ (Or.inr rfl) (r.nil T.to)⟩
  · exact ⟨_, _, ExS.ite (bc := true) e rfl (ExS.seq x (ExS.ite (bc := true) (ne_ev hd0 hv32) rfl (ExS.ret (EvE.var hd0)))),
      fail _ _ ⟨70, A, c, by omega, by omega, rfl, (r.nil T.to).T, Or.inr rfl⟩⟩

/-- Streaming the array at `(q, qo + d)`. -/
theorem stream_arr {G ko sz : Nat} {α : Type} {C : Nat → Nat → α → Mem → Prop} {xs : List α} (hG : Gen.prog G = some (streamF ko sz)) (hko : ko + 8 ≤ 128)
    (hst : w.StreamOk) (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s) (r : w.Run m0 A0 c0 q qo N F Q m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (hp : lc jp = some (.ptr q qo)) (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrC sz (Full sz C) q (qo + d) xs⟩ ∈ F)
    (k : ∀ m' lc', (lc' = lc ∨ lc' = lc.upd dst (.int IntTy.u32 0)) → w.Run m0 A0 c0 q qo N F Q m' A c → Post .normal ⟨lc', m', false⟩) :
    Wp Post lc m (.ite (.load .ptr (.field (.field (.var 0) 16) 168)) (.seq (.call (some dst) G [.load .ptr (.field (.field (.var 0) 16) 168), .load .ptr pe, .load (.int IntTy.u32) ce])
      (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var dst)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var dst))) .skip)) .skip) := by
  obtain ⟨pv, e1, e2, hn, hel⟩ := elems_readable (w := w) ((r.fd _ hF).2.clean r.T.st.env.own)
  exact stream_blk (vs := [pv, .int IntTy.u32 xs.length]) hst fail r h0 hG rfl
    (EvArgs.cons (e1 (r.out.offE hp hd (by omega))) (EvArgs.cons (e2 (by rw [Nat.add_assoc]; exact r.out.offE hp hd2 (by omega))) EvArgs.nil))
    (fun b o blk h1 h2 h3 => stream_body r.T.st h1 h2 h3 hko hn hel) k

theorem Args.of {lc' : Locals} {v : Val} (a : w.Args lc jo jp op ov q qo) (h : 0 ≠ dst ∧ jo ≠ dst ∧ jp ≠ dst) (e : lc' = lc ∨ lc' = lc.upd dst v) :
    w.Args lc' jo jp op ov q qo := by
  rcases e with rfl | rfl
  · exact a
  · exact a.upd h

theorem Goal.then {st : Stmt} (h : Wp (fun o s => (o = .normal ∧ s.ro = false ∧ Wp Post s.locals s.mem rest) ∨ ((∃ r, o = .ret r) ∧ Post o s)) lc m st) :
    Wp Post lc m (.seq st rest) := Goal.either (fun l m => Wp Post l m rest) h fun _ _ h => h

theorem Bad.ret {o : Outcome} {s : State} (h : w.Bad m0 A0 c0 q qo N o s) : ∃ r, o = .ret r := by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := h; exact ⟨_, rfl⟩

theorem Goal.stream {G ko sz : Nat} {α : Type} {C : Nat → Nat → α → Mem → Prop} {xs : List α} (hG : Gen.prog G = some (streamF ko sz)) (hko : ko + 8 ≤ 128)
    (hst : w.StreamOk) (fail : ∀ o s, w.Bad m0 A0 c0 q qo N o s → Post o s) (r : w.Run m0 A0 c0 q qo N F Q m A c) (a : w.Args lc jo jp op ov q qo)
    (hd : offE jp pe = some d) (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrC sz (Full sz C) q (qo + d) xs⟩ ∈ F) (hdst : 0 ≠ dst ∧ jo ≠ dst ∧ jp ≠ dst)
    (k : ∀ m' lc', w.Args lc' jo jp op ov q qo → w.Run m0 A0 c0 q qo N F Q m' A c → Wp Post lc' m' rest) :
    Wp Post lc m (.seq (.ite (.load .ptr (.field (.field (.var 0) 16) 168)) (.seq (.call (some dst) G [.load .ptr (.field (.field (.var 0) 16) 168), .load .ptr pe, .load (.int IntTy.u32) ce])
      (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var dst)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var dst))) .skip)) .skip) rest) :=
  Goal.then (stream_arr hG hko hst (fun o s h => Or.inr ⟨h.ret, fail o s h⟩) r a.h0 a.hp hd hd2 hN hF fun m' lc' e r' => Or.inl ⟨rfl, rfl, k m' lc' (a.of hdst e) r'⟩)

theorem Goal.streamAsset (hst : w.StreamOk) (fail : ∀ o s, w.Bad m0 A0 c0 q qo 536 o s → Post o s) (r : w.Run m0 A0 c0 q qo 536 F Q m A c)
    (a : w.Args lc 1 2 op ov q qo) (k : ∀ m' lc', w.Args lc' 1 2 op ov q qo → w.Run m0 A0 c0 q qo 536 F Q m' A c → Wp Post lc' m' rest) :
    Wp Post lc m (.seq (.ite (.load .ptr (.field (.field (.var 0) 16) 168)) (.seq (.call (some 4) 231 [.load .ptr (.field (.field (.var 0) 16) 168), .field (.var 2) 328])
      (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var 4)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.ret (some (.var 4))) .skip)) .skip) rest) := by
  obtain ⟨blk, hO⟩ := r.out.ex
  have hOl := hO.len
  exact Goal.then (stream_blk (vs := [.ptr q (qo + 328)]) (fn := Gen.tg3__stream_asset) hst (fun o s h => Or.inr ⟨h.ret, fail o s h⟩) r a.h0 rfl rfl
    (EvArgs.cons (r.out.offE a.hp rfl (by omega)) EvArgs.nil) (fun b o blk h1 h2 h3 => stream_asset_body r.T.st h1 h2 h3 hO.mem (by omega))
    fun m' lc' e r' => Or.inl ⟨rfl, rfl, k m' lc' (a.of (by omega) e) r'⟩)

/-- Any answers of the caller's `read_file`; without that function there are no files. -/
def BuffersP (w : World) (bin : Bin) (ov : Value) (key : String) (xs : List Buffer) : Prop :=
  ∃ files : Files, (Fld w.c0 88 0 → files = fun _ _ => none) ∧ (∀ i u d, files i u = some d → Served w.mj (joinPath w.dir u) d) ∧ sectionIdx (fun i => buffer bin (files i) i) ov key = some xs

/-! ### The sections -/

section
variable (hopt : w.Opts)
include hopt
theorem files_ok : w.SecOk 189 104 UnitC (section' file) := section_ok (f := 187) rfl (by omega) (ObjOk.el (file_ok hopt))
theorem buffers_ok {bin : Bin} (hb : w.BinOk bin) : w.SecOkP 190 128 BufferC (w.BuffersP bin) := by
  intro m A c q qo d lc args op kp ov key S O hz hv hk ha
  obtain ⟨r, m', hr, hx, A', c', x, T, H, hs⟩ := sectionP_ok (f := 165) (F := 190) rfl (by omega) (buffer_ok hopt hb) S O hz hv hk ha (d := d)
  refine ⟨r, m', hr, hx, A', c', x, T, H, fun he => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hs he
  have h3 : ∀ i, ∃ f : Bytes → Option Bytes, (Fld w.c0 88 0 → f = fun _ => none) ∧ (∀ u d, f u = some d → Served w.mj (joinPath w.dir u) d) ∧ (i < (arr ov key).length → ∃ y es, x[i]? = some y ∧ (arr ov key)[i]? = some (.object es) ∧
      buffer bin f i (.object es) = some y) := fun i => by
    by_cases hi : i < (arr ov key).length
    · obtain ⟨y, es, g1, g2, f, g3, g5, g4⟩ := h2 i hi
      exact ⟨f, g3, g5, fun _ => ⟨y, es, g1, g2, g4⟩⟩
    · exact ⟨fun _ => none, fun _ => rfl, fun _ _ h => (by cases h), fun h => absurd h hi⟩
  refine ⟨h0, fun i => (h3 i).choose, fun h => funext fun i => (h3 i).choose_spec.1 h, fun i => (h3 i).choose_spec.2.1, mapM_zipIdx h1 fun i hi => ?_⟩
  obtain ⟨y, es, g1, g2, g3⟩ := (h3 i).choose_spec.2.2 hi
  rw [g1, g2]; simpa using g3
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
  ⟨232, 12, ArrC 264 (Full 264 EmitterC) q (qo + 232) z⟩ :: cutFd 232 12 (⟨248, 12, ArrC 128 (Full 128 AudioSourceC) q (qo + 248) y⟩ :: cutFd 248 12
    (⟨216, 12, ArrC 232 (Full 232 LightC) q (qo + 216) x⟩ :: cutFd 216 12 F))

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

theorem arrC_full {α : Type} {sz n : Nat} {C : Nat → Nat → α → Mem → Prop} {q qo : Nat} {xs : List α} {m : Mem} (h : ArrC sz (Full n C) q qo xs m) : ArrC sz C q qo xs m := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, h3.imp id fun ⟨b, o, g1, g2, g3, g4⟩ => ⟨b, o, g1, g2, g3, fun i hi => (g4 i hi).1⟩⟩

theorem khr_ok (hopt : w.Opts) (hst : w.StreamOk) {args : List Expr} (r : w.Run m0 A0 c0 q qo 536 F Q m A c) (hv : w.JV op (some ov))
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
    have r3 := ((r.absent (sz := 232) (C := Full 232 LightC) h1 trivial).absent (sz := 128) (C := Full 128 AudioSourceC) (List.mem_cons_of_mem _ h2') trivial).absent (sz := 264) (C := Full 264 EmitterC)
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
      w.Run m0 A0 c0 q qo 536 (⟨216, 12, ArrC 232 (Full 232 LightC) q (qo + 216) x⟩ :: cutFd 216 12 F)
        (Q ∧ ifObj (ext? ov "KHR_lights_punctual") [] (section' light · "lights") = some x) m1 A1 c1) ?_ ?_
  · refine Goal.isObj r.T.st b4 hp4 (fun v hov hv4 => ?_) fun hn => ?_
    · refine Goal.sec (lights_ok hopt) "lights" (fun o s h => Or.inr ⟨by obtain ⟨_, _, _, _, _, rfl, _⟩ := id h; exact ⟨_, rfl⟩, Or.inl h⟩) r
        ⟨b0, b4, b2, hv4⟩ (by key_lit r.T.st) rfl rfl (by omega) h1 fun m1 A1 c1 x r1 => ?_
      refine stream_arr (dst := 6) (jp := 2) (d := 216) (G := 245) (ko := 112) rfl (by omega) hst (fun o s h => Or.inr ⟨h.ret, Or.inl h⟩) r1 (by exact b0) (by exact b2) rfl rfl (by omega)
        (List.mem_cons_self ..) fun m' lc' e r1 => Or.inl ⟨rfl, rfl, by rcases e with rfl | rfl <;> exact ⟨b0, b2, b5⟩, A1, c1, x, ?_⟩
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
        exact ⟨_, _, ExS.ret (EvE.var (i := 6) rfl), Or.inr ⟨⟨_, rfl⟩, Or.inl ⟨k, A3, c3, hk, h0, rfl, r3.T, Or.inl (Classical.byContradiction fun he => h0 (r3.sp he).2.1)⟩⟩⟩
      · have h0 : k = 0 := by simpa using h
        subst h0
        refine Goal.skip (Or.inl ⟨rfl, rfl, A3, c3, y, z, r3.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1.1.1, h.1.1.2, ?_, ?_⟩⟩)
        · rw [hext, hov]; exact h.1.2
        · rw [hext, hov]; exact h.2.2
    · refine Goal.skip (Or.inl ⟨rfl, rfl, A1, c1, [], [], ?_⟩)
      have r3 := (r1.absent (sz := 128) (C := Full 128 AudioSourceC) (List.mem_cons_of_mem _ h2') trivial).absent (sz := 264) (C := Full 264 EmitterC)
        (List.mem_cons_of_mem _ (cutFd_keep (List.mem_cons_of_mem _ (cutFd_keep h3 (Or.inl (by simp)))) (Or.inr (by simp)))) trivial
      exact r3.weaken (fun f hf => ⟨f, hf, rfl, rfl, fun _ h => h⟩) fun _ h => ⟨h.1.1.1, h.1.1.2, by rw [hext, hn]; rfl, by rw [hext, hn]; rfl⟩
  · rintro l2 m2 ⟨A2, c2, y, z, r2⟩
    exact ⟨_, _, ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega))), Or.inr ⟨rfl, A2, c2, x, y, z, r2⟩⟩

/-! ### The document -/

/-- An initialised model whose `arena_` field holds the pointer `av`. The
    parse functions set that field before they build the model. -/
def ModelInit (av q qo : Nat) (m : Mem) : Prop :=
  At m q (qo + 0) (encodeLE 8 av) ∧ Zs q (qo + 8) 284 m ∧ I32 q (qo + 292) (-1) m ∧ Zs q (qo + 296) 240 m

/-- The parse options as the specification sees them. -/
structure DocOpts (w : World) (bin : Bin) (req : Bool) (o : Validate.Options) : Prop where
  base : w.Opts
  bin : w.BinOk bin
  stream : w.StreamOk
  req : ∃ n, Fld32 w.c0 16 n ∧ decide (n % 2 = 1) = req
  indices : ∃ n, Fld32 w.c0 232 n ∧ decide (n ≠ 0) = o.validateIndices
  ranges : ∃ n, Fld32 w.c0 236 n ∧ decide (n ≠ 0) = o.validateRanges
  strict : ∃ n, Fld32 w.c0 20 n ∧ decide (n = 1) = (o.strictness == .strict)

/-- What the specification says about the model of a document, for some answers
    of the caller's `read_file`. -/
def Parses (w : World) (bin : Bin) (req : Bool) (doc : Value) (mo : Model) : Prop :=
  ∃ files : Files, (Fld w.c0 88 0 → files = fun _ _ => none) ∧ (∀ i u d, files i u = some d → Served w.mj (joinPath w.dir u) d) ∧ fromJson bin files req doc = some mo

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

def initFds (av q qo : Nat) : List Fd := [⟨0, 8, (At · q (qo + 0) (encodeLE 8 av))⟩, Az q qo 8, Az q qo 24, Az q qo 40, Az q qo 56, Az q qo 72, Az q qo 88, Az q qo 104, Az q qo 120, Az q qo 136, Az q qo 152,
      Az q qo 168, Az q qo 184, Az q qo 200, Az q qo 216, Az q qo 232, Az q qo 248, Az q qo 264, Az q qo 280, Az q qo 296, Az q qo 312,
      ⟨328, 136, AssetC q (qo + 328) []⟩]

theorem init_fds {av : Nat} (S : w.St m A c) (O : w.Out m A q qo 536) (h : ModelInit av q qo m) :
    w.Run m A c q qo 536 (initFds av q qo) True m A c := by
  obtain ⟨h0, h1, _, h2⟩ := h
  have T : w.To m A c m A c Nil := S.refl _
  have g0 : Holds w.ap w.cb m A (Rest m A q (qo + 0) 8) (At · q (qo + 0) (encodeLE 8 av)) :=
    (O.sub (qo' := qo + 0) (n' := 8) (by omega) (by omega)).holds T h0 (Nat.le_refl _) (by simp)
  have g1 : ∀ d, 8 ≤ d → d + 12 ≤ 292 → d + 12 ≤ 536 ∧ Holds w.ap w.cb m A (Rest m A q (qo + d) 12) (ArrZ q (qo + d)) := fun d hd hd' => by
    have := zs_holds (d := d - 8) (k := 12) (O.sub (qo' := qo + 8) (n' := 284) (by omega) (by omega)) T h1 (by omega)
    rw [show qo + 8 + (d - 8) = qo + d by omega] at this
    exact ⟨by omega, this.imp fun _ h => h.arrZ⟩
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
  exact ⟨⟨by omega, g0⟩, g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g1 _ (by omega) (by omega), g2 _ (by omega) (by omega), g2 _ (by omega) (by omega), by omega, g3⟩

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
def DocR (w : World) (av : Nat) (bin : Bin) (req : Bool) (vo : Validate.Options) (doc : Value) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo : Nat)
    (o : Outcome) (s : State) : Prop :=
  w.Bad m0 A0 c0 q qo 536 o s ∨ ∃ mo A' c', o = .ret (some (.int IntTy.u32 (Code.toC (Validate.validate vo mo)))) ∧
    w.Parses bin req doc mo ∧ w.To m0 A0 c0 s.mem A' c' (Reg q qo 536) ∧ ¬ hasErr c' ∧
      Holds w.ap w.cb s.mem A' (Rest m0 A0 q qo 536) (fun m => At m q (qo + 0) (encodeLE 8 av) ∧ ModelC q qo mo m)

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
    fail _ _ ⟨50, A, c, by omega, by omega, rfl, r.T, Or.inl (r.T.st.inv (show flagAt c 288 ≠ 0 from by simpa using h))⟩⟩) fun _ => k

theorem code_ok {x : Validate.Code} : Code.toC x < 2147483648 := by cases x <;> decide

theorem from_json_ok {av : Nat} {bin : Bin} {req : Bool} {vo : Validate.Options} (H : w.DocOpts bin req vo) {doc : Value} {args : List Expr}
    (S : w.St m A c) (O : w.Out m A q qo 536) (hi : ModelInit av q qo m) (hv : w.JV op (some doc))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo]) :
    ∃ v s', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 207 args) .normal ⟨lc.upd d (.int IntTy.u32 v), s'.mem, false⟩ ∧
      w.DocR av bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 v))) s' := by
  suffices X : Wp (w.DocR av bin req vo doc m A c q qo) (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) m Gen.tg3__parse_from_json.body by
    obtain ⟨o, s', hx, h⟩ := X
    have : ∃ v, o = .ret (some (.int IntTy.u32 v)) := by
      rcases h with ⟨v, _, _, _, _, h, _⟩ | ⟨mo, _, _, h, _⟩ <;> exact ⟨_, h⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, s', ExS.call_dst (fn := Gen.tg3__parse_from_json) ha rfl rfl hx, h⟩
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op doc q qo := ⟨rfl, rfl, rfl, hv⟩
  generalize frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo] = l at a ⊢
  have r := init_fds S O hi
  clear ha
  have fail : ∀ o s, w.Bad m A c q qo 536 o s → w.DocR av bin req vo doc m A c q qo o s := fun _ _ h => Or.inl h
  have hst := H.stream
  have hopt := H.base
  refine Goal.get "asset" S a.ho hv (by key_lit S) fun p hp => ?_
  replace a : w.Args (l.upd 3 p) 1 2 op doc q qo := a.upd (by omega)
  have b3 : (l.upd 3 p) 3 = some p := rfl
  generalize l.upd 3 p = l3 at a b3 ⊢
  refine Goal.either (fun l1 m1 => l1 = l3 ∧ ∃ A1 c1 v, w.Run m A c q qo 536 (⟨328, 136, AssetC q (qo + 328) v⟩ :: cutFd 328 136 (initFds av q qo)) (True ∧ assetSpec req doc = some v) m1 A1 c1) ?_ ?_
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
        exact ⟨_, _, ExS.seq hx (ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 30 (by omega)))), Or.inr ⟨⟨_, rfl⟩, fail _ _ ⟨30, A, c', by omega, by omega, rfl, T.any, Or.inl he⟩⟩⟩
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
  refine Goal.streamAsset hst fail r a fun m1 l1 a r => ?_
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
  refine Goal.stream (G := 232) (ko := 8) (d := 40) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (bufferViews_ok hopt) "bufferViews" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xV r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 233) (ko := 16) (d := 56) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (accessors_ok hopt) "accessors" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xA r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 234) (ko := 24) (d := 8) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (meshes_ok hopt) "meshes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xM r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 235) (ko := 32) (d := 88) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (nodes_ok hopt) "nodes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xN r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 236) (ko := 40) (d := 104) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (materials_ok hopt) "materials" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xMa r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 237) (ko := 48) (d := 72) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (textures_ok hopt) "textures" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xTe r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 238) (ko := 56) (d := 120) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (samplers_ok hopt) "samplers" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSa r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 239) (ko := 72) (d := 168) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (images_ok hopt) "images" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xI r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 240) (ko := 64) (d := 136) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (skins_ok hopt) "skins" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSk r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 241) (ko := 88) (d := 152) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (animations_ok hopt) "animations" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xAn r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 242) (ko := 80) (d := 24) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (cameras_ok hopt) "cameras" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xC r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  refine Goal.stream (G := 243) (ko := 96) (d := 184) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
  refine Goal.sec (scenes_ok hopt) "scenes" fail r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) fun m2 A2 c2 xSc r => ?_
  norm_run r
  replace a := a.upd (dst := 4) (v := .int IntTy.u32 0) (by omega)
  generalize Locals.upd _ 4 (.int IntTy.u32 0) = l2 at a ⊢
  have hsc : ArrC 120 (Full 120 SceneC) q (qo + 200) xSc m2 := r.now (off := 200) (wd := 12) (by fd_mem)
  have hver : AssetC q (qo + 328) ver m2 := r.now (off := 328) (wd := 136) (by fd_mem)
  have eg : EvE Gen.prog ⟨l2, m2, false⟩ (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.var 2) 208)) (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
      (boolVal (decide (xSc.length > 1))) :=
    EvE.bin (ld32 (d := 208) r.out a.hp rfl (by omega) hsc.1 hsc.2.1 rfl) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 1 (by omega))) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have es := str_eq_ev (cs := str "2.1") (k := 6392) (pe := .field (.field (.var 2) 328) 0) (d := 328) r.T.st r.out a.hp rfl (by omega) hver
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 := evLandBool _ _ false _ _ _ _ eg es
  have x1 : ∀ {args : List Expr}, (∃ vs, EvArgs Gen.prog ⟨l2, m2, false⟩ args vs) → args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true → ExS Gen.prog ⟨l2, m2, false⟩ (.ite _ (.sink args) .skip) .normal ⟨l2, m2, false⟩ :=
    fun ⟨vs, h⟩ hhd => by
      obtain ⟨v0, g1, g2⟩ := r.T.st.env.ctxErr.ev (cq := 0) (rr := false) a.h0 r.T.st.env.ctx
      cases hb : decide (xSc.length > 1) && decide (ver = str "2.1") with
      | true => rw [hb] at e1; exact ExS.ite (bc := true) e1 rfl (ExS.sink h rfl (h.sinkOk hhd g1 g2))
      | false => rw [hb] at e1; exact ExS.ite (bc := false) e1 rfl ExS.skip
  refine Goal.seq (x1 (evArgs_ex ?_) ⟨rfl, rfl⟩) ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨ctxp r.T.st a.h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩,
      ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩⟩
  clear x1 e1 es eg hsc hver
  refine Goal.stream (G := 244) (ko := 104) (d := 200) rfl (by omega) hst fail r a rfl rfl (by omega) (by fd_mem) (by omega) fun m2 l2 a r => ?_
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
  have hH : Holds w.ap w.cb m2 A2 (Rest m A q qo 536) (fun m => At m q (qo + 0) (encodeLE 8 av) ∧ ModelC q qo { version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } m) := r.all.imp fun m h => ⟨fdNow h (off := 0) (wd := 8) (by fd_mem), {
    accessors := arrC_full (fdNow h (off := 8) (wd := 12) (by fd_mem))
    animations := arrC_full (fdNow h (off := 24) (wd := 12) (by fd_mem))
    buffers := arrC_full (fdNow h (off := 40) (wd := 12) (by fd_mem))
    bufferViews := arrC_full (fdNow h (off := 56) (wd := 12) (by fd_mem))
    materials := arrC_full (fdNow h (off := 72) (wd := 12) (by fd_mem))
    meshes := arrC_full (fdNow h (off := 88) (wd := 12) (by fd_mem))
    nodes := arrC_full (fdNow h (off := 104) (wd := 12) (by fd_mem))
    textures := arrC_full (fdNow h (off := 120) (wd := 12) (by fd_mem))
    images := arrC_full (fdNow h (off := 136) (wd := 12) (by fd_mem))
    skins := arrC_full (fdNow h (off := 152) (wd := 12) (by fd_mem))
    samplers := arrC_full (fdNow h (off := 168) (wd := 12) (by fd_mem))
    cameras := arrC_full (fdNow h (off := 184) (wd := 12) (by fd_mem))
    scenes := arrC_full (fdNow h (off := 200) (wd := 12) (by fd_mem))
    lights := arrC_full (fdNow h (off := 216) (wd := 12) (by fd_mem))
    audioEmitters := arrC_full (fdNow h (off := 232) (wd := 12) (by fd_mem))
    audioSources := arrC_full (fdNow h (off := 248) (wd := 12) (by fd_mem))
    thumbnails := fdNow h (off := 280) (wd := 12) (by fd_mem)
    defaultScene := fdNow h (off := 292) (wd := 4) (by fd_mem)
    extensionsUsed := fdNow h (off := 296) (wd := 12) (by fd_mem)
    extensionsRequired := fdNow h (off := 312) (wd := 12) (by fd_mem)
    version := fdNow h (off := 328) (wd := 136) (by fd_mem) }⟩
  have hspec : ¬ hasErr c2 → w.Parses bin req doc { version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } := fun he => by
    have h := r.sp he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, files, hfiles, hserved, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20, h21, h22⟩ := h
    refine ⟨files, hfiles, hserved, ?_⟩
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
  generalize hmo : ({ version := ver, accessors := xA, animations := xAn, buffers := xB, bufferViews := xV, materials := xMa, meshes := xM, nodes := xN, textures := xTe, images := xI, skins := xSk, samplers := xSa, cameras := xC, scenes := xSc, lights := xL, audioEmitters := xAe, audioSources := xAs, thumbnails := xT, defaultScene := xS, extensionsUsed := xU, extensionsRequired := xR } : Model) = mo at hH hspec
  clear r hmo
  have hM := (hH.now hT.st.env.own).2
  obtain ⟨mblk, ⟨hL⟩⟩ := modelLayout hT.st.lits hM
  have hcl := hT.st.env.ctxLen
  have hval := validate_model_call l5 m2 4 [.var 0, .var 2] w.cb 0 q qo mblk vo mo (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.hp) EvArgs.nil))
    ⟨⟨c2, hT.st.env.ctx, by omega⟩, fun _ h => by have := hT.st.env.ctx; rw [this] at h; cases h; exact hT.st.env.ctxErr⟩ (H.at hT.st) hL
  refine Goal.seq hval ?_
  have hcode := code_ok (x := Validate.validate vo mo)
  have ok : ¬ hasErr c2 → ∀ {l' : Locals}, w.DocR av bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 (Code.toC (Validate.validate vo mo))))) ⟨l', m2, false⟩ :=
    fun he l' => Or.inr ⟨mo, A2, c2, rfl, hspec he, hT, he, hH⟩
  have ef := ctx_flag (lc := l5.upd 4 (.int IntTy.u32 (Code.toC (Validate.validate vo mo)))) hT.st a.h0 (k := 284) (by omega)
  refine Goal.guard (ne_ev (i := 4) rfl (by omega)) (truthy_boolVal _) (fun h => ?_) fun h => ?_
  · refine ⟨_, _, ExS.ret (EvE.var (i := 4) rfl), ⟨_, rfl⟩, ?_⟩
    by_cases he : hasErr c2
    · exact Or.inl ⟨_, A2, c2, by omega, by simpa using h, rfl, hT, Or.inl he⟩
    · exact ok he
  · have h0 : Code.toC (Validate.validate vo mo) = 0 := by simpa using h
    by_cases he : hasErr c2
    · have he' : flagAt c2 284 ≠ 0 := he
      exact ⟨_, _, ExS.ret (EvE.cast (EvE.cond (bc := true) ef (by rw [truthy_i32]; simp [he']) (EvE.const _)) (vfree_cast_u32_i32 10 (by omega))),
        Or.inl ⟨10, A2, c2, by omega, by omega, rfl, hT, Or.inl he⟩⟩
    · have he' : flagAt c2 284 = 0 := Classical.byContradiction he
      refine ⟨_, _, ExS.ret (EvE.cast (EvE.cond (bc := false) ef (by rw [truthy_i32]; simp [he']) (EvE.const _)) (vfree_cast_u32_i32 0 (by omega))), ?_⟩
      have := ok he (l' := l5.upd 4 (.int IntTy.u32 (Code.toC (Validate.validate vo mo))))
      rw [h0] at this ⊢; exact this

/-- If the parser returns `TG3_OK`, the document has a model by the
    specification, the model passes validation, and it is what the output
    struct holds, in the layout of the validator's theorems. -/
theorem DocR.ok {av : Nat} {bin : Bin} {req : Bool} {vo : Validate.Options} {doc : Value} {s : State}
    (h : w.DocR av bin req vo doc m A c q qo (.ret (some (.int IntTy.u32 0))) s) :
    ∃ mo mblk, w.Parses bin req doc mo ∧ Validate.validate vo mo = .ok ∧ ModelC q qo mo s.mem ∧ Nonempty (ModelLayout s.mem q qo mblk mo) := by
  rcases h with ⟨v, _, _, _, hv, h, _⟩ | ⟨mo, A', c', h, h1, T, _, h2⟩
  · simp at h; omega
  · have h2 := (h2.now T.st.env.own).2
    obtain ⟨mblk, hL⟩ := modelLayout T.st.lits h2
    refine ⟨mo, mblk, h1, ?_, h2, hL⟩
    have h0 : Code.toC (Validate.validate vo mo) = 0 := by simpa using h.symm
    revert h0
    cases Validate.validate vo mo <;> simp [Code.toC]

end World
end GlTF.C.Proofs
