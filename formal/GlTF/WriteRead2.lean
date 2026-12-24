/-
  Continues `WriteRead.lean`: nodes, skins, animations, cameras, scenes,
  lights, audio and the 2.1 files.
-/
import GlTF.WriteRead

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

section
variable (fmt : Binary64 → GlTF.Bytes) (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)

/-! ### Nodes -/

/-- With a matrix, the node has no translation, rotation or scale. -/
def TransformOk (n : WNode) : Prop :=
  match n.matrix with
  | some m => m.length = 16 ∧ n.translation = [F64.zero, F64.zero, F64.zero] ∧
      n.rotation = [F64.zero, F64.zero, F64.zero, F64.one] ∧ n.scale = [F64.one, F64.one, F64.one]
  | none => FixedOk n.translation [F64.zero, F64.zero, F64.zero] ∧
      FixedOk n.rotation [F64.zero, F64.zero, F64.zero, F64.one] ∧ FixedOk n.scale [F64.one, F64.one, F64.one]

def OkNode (n : WNode) : Prop :=
  IdxOk n.core.camera ∧ IdxOk n.core.skin ∧ IdxOk n.core.mesh ∧ TransformOk n ∧
  ExtIdxOk fmt n.core.light (rawExts n.ext) "KHR_lights_punctual" "light" ∧
  ExtIdxOk fmt n.core.emitter (rawExts n.ext) "KHR_audio" "emitter" ∧
  ExtIntsOk fmt n.core.lods (rawExts n.ext) "MSFT_lod" "ids"
def nNode (n : WNode) : WNode := { n with ext := nExt fmt n.ext (nodeExts n.core) }

include hfmt in
theorem transform_ok (wd) (n : WNode) (h : TransformOk n) (hm : (n.matrix.bind oNums).all finite = true)
    (h1 : (trs n (dNums n.translation [F64.zero, F64.zero, F64.zero] wd)).all finite = true)
    (h2 : (trs n (dNums n.rotation [F64.zero, F64.zero, F64.zero, F64.one] wd)).all finite = true)
    (h3 : (trs n (dNums n.scale [F64.one, F64.one, F64.one] wd)).all finite = true) :
    (((n.matrix.bind oNums).map (canon fmt)).map fun _ => rFixed ((n.matrix.bind oNums).map (canon fmt)) identity) = n.matrix ∧
    rFixed ((trs n (dNums n.translation [F64.zero, F64.zero, F64.zero] wd)).map (canon fmt)) [F64.zero, F64.zero, F64.zero] = n.translation ∧
    rFixed ((trs n (dNums n.rotation [F64.zero, F64.zero, F64.zero, F64.one] wd)).map (canon fmt)) [F64.zero, F64.zero, F64.zero, F64.one] = n.rotation ∧
    rFixed ((trs n (dNums n.scale [F64.one, F64.one, F64.one] wd)).map (canon fmt)) [F64.one, F64.one, F64.one] = n.scale := by
  unfold TransformOk at h
  cases hc : n.matrix with
  | some m =>
    rw [hc] at h hm
    obtain ⟨g0, g1, g2, g3⟩ := h
    have hne : m ≠ [] := by rintro rfl; simp at g0
    simp only [trs, hc, Option.isSome_some, if_true, g1, g2, g3]
    refine ⟨?_, rfl, rfl, rfl⟩
    simp only [Option.bind_some, oNums, oList, if_neg hne, Option.all_some] at hm ⊢
    simp only [Option.map_some]
    rw [r_nums fmt hfmt m identity (by rw [g0]; rfl) hm]
  | none =>
    rw [hc] at h
    simp only [trs, hc, Option.isSome_none, Bool.false_eq_true, if_false] at h1 h2 h3 ⊢
    exact ⟨rfl, r_dNums fmt hfmt _ _ wd h.1 (by simp) h1, r_dNums fmt hfmt _ _ wd h.2.1 (by simp) h2,
      r_dNums fmt hfmt _ _ wd h.2.2 (by simp) h3⟩

include hfmt in
theorem readNode_ok (wd) (n : WNode) (h : OkNode fmt n) (hf : finite (wNode wd n) = true) :
    readNode (canon fmt (wNode wd n)) = some (nNode fmt n) := by
  have he : readExt (canon fmt (wNode wd n)) = nExt fmt n.ext (nodeExts n.core) := by
    unfold wNode; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hx : ∀ name, ext? (canon fmt (wNode wd n)) name = extIn fmt (nodeExts n.core (rawExts n.ext)) name := fun name => by
    rw [ext?_eq, readEntries_canon fmt _ n.ext (nodeExts n.core) (by unfold wNode; look)]; rfl
  have x1 : ifObj (ext? (canon fmt (wNode wd n)) "KHR_lights_punctual") (-1) (fun e => int e "light" (-1)) = some n.core.light := by
    rw [hx]; unfold nodeExts setLods
    exact (extRead_ne fmt (by decide) _ _ _ _).trans ((extRead_ne fmt (by decide) _ _ _ _).trans (extIdx_set fmt _ _ _ _ h5))
  have x2 : ifObj (ext? (canon fmt (wNode wd n)) "KHR_audio") (-1) (fun e => int e "emitter" (-1)) = some n.core.emitter := by
    rw [hx]; unfold nodeExts setLods
    refine (extRead_ne fmt (by decide) _ _ _ _).trans (extIdx_set fmt _ _ _ _ fun hc => ?_)
    exact (extRead_ne fmt (by decide) _ _ _ _).trans (h6 hc)
  have x3 : FromJson.lods (canon fmt (wNode wd n)) = some n.core.lods := by
    unfold FromJson.lods
    rw [hx]; unfold nodeExts setLods
    refine extInts_set fmt _ _ _ _ fun hc => ?_
    exact (extRead_ne fmt (by decide) _ _ _ _).trans ((extRead_ne fmt (by decide) _ _ _ _).trans (h7 hc))
  unfold readNode FromJson.node; rw [he, x1, x2, x3]; unfold wNode at hf ⊢
  split_finite hf
  obtain ⟨t1, t2, t3, t4⟩ := transform_ok fmt hfmt wd n h4 hf.1.2.2.2.2.2.1 hf.1.2.2.2.2.2.2.1 hf.1.2.2.2.2.2.2.2.1 hf.1.2.2.2.2.2.2.2.2.1
  reads [h1, h2, h3, t1, t2, t3, t4, r_oNums fmt hfmt, hf]; rfl

/-! ### Skins and animations -/

def OkSkin (s : WSkin) : Prop := IdxOk s.core.inverseBindMatrices ∧ IdxOk s.core.skeleton
def nSkin (s : WSkin) : WSkin := { s with ext := nExt fmt s.ext }

theorem readSkin_ok (s : WSkin) (h : OkSkin s) : readSkin (canon fmt (wSkin s)) = some (nSkin fmt s) := by
  have he : readExt (canon fmt (wSkin s)) = nExt fmt s.ext := by
    unfold wSkin; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold readSkin FromJson.skin; rw [he]; unfold wSkin
  reads [h.1, h.2, r_ints_list]; rfl

def OkChannel (c : WChannel) : Prop := IdxOk c.core.targetNode
def nChannel (c : WChannel) : WChannel := { c with targetExt := nExt fmt c.targetExt, ext := nExt fmt c.ext }

theorem readChannel_ok (c : WChannel) (h : OkChannel c) : readChannel (canon fmt (wChannel c)) = some (nChannel fmt c) := by
  have he : readExt (canon fmt (wChannel c)) = nExt fmt c.ext := by
    unfold wChannel; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have ht : subExt (some (canon fmt (wChannel c))) "target" = nExt fmt c.targetExt := by
    have hk : get? (canon fmt (wChannel c)) (str "target") = some (canon fmt (mk ([("node", oIdx c.core.targetNode),
        ("path", some (.string c.core.path))] ++ extMembers c.targetExt))) := by unfold wChannel; look
    rw [subExt_eq]; simp only [Option.bind_some, hk, r_obj]
    exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold OkChannel at h
  unfold readChannel animationChannel; rw [he, ht]; unfold wChannel
  reads [h]; rfl

def OkAnimSampler (s : WAnimSampler) : Prop := s.core.interpolation ≠ []
def nAnimSampler (s : WAnimSampler) : WAnimSampler := { s with ext := nExt fmt s.ext }

theorem readAnimSampler_ok (s : WAnimSampler) (h : OkAnimSampler s) :
    readAnimSampler (canon fmt (wAnimSampler s)) = some (nAnimSampler fmt s) := by
  have he : readExt (canon fmt (wAnimSampler s)) = nExt fmt s.ext := by
    unfold wAnimSampler; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have hi : orDefault s.core.interpolation (str "LINEAR") = s.core.interpolation := if_neg h
  unfold readAnimSampler animationSampler; rw [he]; unfold wAnimSampler
  reads [hi]; rfl

def OkAnimation (a : WAnimation) : Prop := (∀ c ∈ a.channels, OkChannel c) ∧ ∀ s ∈ a.samplers, OkAnimSampler s
def nAnimation (a : WAnimation) : WAnimation :=
  { a with channels := a.channels.map (nChannel fmt), samplers := a.samplers.map (nAnimSampler fmt), ext := nExt fmt a.ext }

theorem readAnimation_ok (a : WAnimation) (h : OkAnimation a) :
    readAnimation (canon fmt (wAnimation a)) = some (nAnimation fmt a) := by
  have he : readExt (canon fmt (wAnimation a)) = nExt fmt a.ext := by
    unfold wAnimation; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have h1 := mapM_some readChannel (fun x => canon fmt (wChannel x)) (nChannel fmt) a.channels fun x hx => readChannel_ok fmt x (h.1 x hx)
  have h2 := mapM_some readAnimSampler (fun x => canon fmt (wAnimSampler x)) (nAnimSampler fmt) a.samplers
    fun x hx => readAnimSampler_ok fmt x (h.2 x hx)
  unfold readAnimation; rw [he]; unfold wAnimation
  reads [r_arr, h1, h2]; rfl

/-! ### Cameras and scenes -/

/-- Only the projection named by `type` is set. -/
def OkCamera (c : WCamera) : Prop :=
  if c.core.type = str "perspective" then
    PosOk c.core.perspective.aspectRatio ∧ PosOk c.core.perspective.zfar ∧ c.core.orthographic = {}
  else if c.core.type = str "orthographic" then c.core.perspective = {}
  else c.core.perspective = {} ∧ c.core.orthographic = {} ∧ c.projExt = {}
def nCamera (c : WCamera) : WCamera := { c with projExt := nExt fmt c.projExt, ext := nExt fmt c.ext }

include hfmt in
theorem readCamera_ok (c : WCamera) (h : OkCamera c) (hf : finite (wCamera c) = true) :
    readCamera (canon fmt (wCamera c)) = some (nCamera fmt c) := by
  have he : readExt (canon fmt (wCamera c)) = nExt fmt c.ext := by
    unfold wCamera; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have k1 := show get? (canon fmt (wCamera c)) (str "perspective") = _ by unfold wCamera; look; rfl
  have k2 := show get? (canon fmt (wCamera c)) (str "orthographic") = _ by unfold wCamera; look; rfl
  have k3 : string (canon fmt (wCamera c)) "type" true = some c.core.type := by unfold wCamera; reads []
  have k4 : string (canon fmt (wCamera c)) "name" = some c.name := by unfold wCamera; reads []
  have ne : str "perspective" ≠ str "orthographic" := by decide
  unfold wCamera at hf
  split_finite hf
  obtain ⟨⟨_, _, f1, f2⟩, _⟩ := hf
  unfold OkCamera at h
  unfold readCamera FromJson.camera
  rw [he, k3, k4]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, FromJson.perspective, FromJson.orthographic, subExt_eq, obj_eq, k1, k2]
  by_cases hp : c.core.type = str "perspective"
  · simp only [if_pos hp, Option.all_some] at h f1
    obtain ⟨h1, h2, h3⟩ := h
    split_finite f1
    have e1 : ∀ v, v = mk ([("aspectRatio", positive c.core.perspective.aspectRatio), ("yfov", some (num c.core.perspective.yfov)),
        ("zfar", positive c.core.perspective.zfar), ("znear", some (num c.core.perspective.znear))] ++ extMembers c.projExt) →
        readExt (canon fmt v) = nExt fmt c.projExt := by
      rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    have n2 : c.core.type ≠ str "orthographic" := by rw [hp]; exact ne
    simp only [if_pos hp, if_neg n2]
    reads [q_positive fmt hfmt, r_num fmt hfmt, h1, h2, f1, if_pos hp, e1 _ rfl]
    rw [← h3]; rfl
  · by_cases ho : c.core.type = str "orthographic"
    · simp only [if_neg hp, if_pos ho, Option.all_some] at h f2
      split_finite f2
      have e1 : ∀ v, v = mk ([("xmag", some (num c.core.orthographic.xmag)), ("ymag", some (num c.core.orthographic.ymag)),
          ("zfar", some (num c.core.orthographic.zfar)), ("znear", some (num c.core.orthographic.znear))] ++ extMembers c.projExt) →
          readExt (canon fmt v) = nExt fmt c.projExt := by
        rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
      simp only [if_neg hp, if_pos ho]
      reads [r_num fmt hfmt, f2, if_neg hp, if_pos ho, e1 _ rfl]
      rw [← h]; rfl
    · simp only [if_neg hp, if_neg ho] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [if_neg hp, if_neg ho, Option.bind_some, nCamera, h3, nExt_empty]
      rw [← h1, ← h2]

def OkScene (s : WScene) : Prop := ExtIntsOk fmt s.core.audioEmitters (rawExts s.ext) "KHR_audio" "emitters"
def nScene (s : WScene) : WScene :=
  { s with ext := nExt fmt s.ext (setExt "KHR_audio" "emitters" (oInts s.core.audioEmitters)) }

theorem readScene_ok (s : WScene) (h : OkScene fmt s) : readScene (canon fmt (wScene s)) = some (nScene fmt s) := by
  have he : readExt (canon fmt (wScene s)) = nExt fmt s.ext (setExt "KHR_audio" "emitters" (oInts s.core.audioEmitters)) := by
    unfold wScene; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have hx : ifObj (ext? (canon fmt (wScene s)) "KHR_audio") [] (fun e => ints e "emitters") = some s.core.audioEmitters := by
    rw [ext?_eq, readEntries_canon fmt _ s.ext (setExt "KHR_audio" "emitters" (oInts s.core.audioEmitters)) (by unfold wScene; look)]
    exact extInts_set fmt _ _ _ _ h
  unfold readScene FromJson.scene; rw [he, hx]; unfold wScene
  reads []; rfl

/-! ### Lights, audio and files -/

def OkLight (l : WLight) : Prop :=
  NumOk l.intensity F64.one ∧ NumOk l.range F64.zero ∧ FixedOk l.color [F64.one, F64.one, F64.one] ∧
  if l.type = str "spot" then NumOk l.spot.innerConeAngle F64.zero ∧ NumOk l.spot.outerConeAngle quarterPi else l.spot = {}
def nLight (l : WLight) : WLight := { l with spot := { l.spot with ext := nExt fmt l.spot.ext }, ext := nExt fmt l.ext }

include hfmt in
theorem readLight_ok (wd) (l : WLight) (h : OkLight l) (hf : finite (wLight wd l) = true) :
    readLight (canon fmt (wLight wd l)) = some (nLight fmt l) := by
  have he : readExt (canon fmt (wLight wd l)) = nExt fmt l.ext := by
    unfold wLight; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold readLight; rw [he]; unfold wLight at hf ⊢
  split_finite hf
  have f3 := r_dNums fmt hfmt l.color [F64.one, F64.one, F64.one] wd h3 (by simp) hf.1.2.2.2.2.1
  by_cases hs : l.type = str "spot"
  · simp only [if_pos hs, Option.all_some] at hf h4 ⊢
    have f5 := hf.1.2.2.2.2.2
    split_finite f5
    have e1 : ∀ v, v = mk ([("innerConeAngle", dNum l.spot.innerConeAngle F64.zero wd),
        ("outerConeAngle", dNum l.spot.outerConeAngle quarterPi wd)] ++ extMembers l.spot.ext) →
        readExt (canon fmt v) = nExt fmt l.spot.ext := by
      rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    reads [q_dNum fmt hfmt, h1, h2, f3, h4, hf, f5, e1 _ rfl]; rfl
  · simp only [if_neg hs] at hf h4 ⊢
    reads [q_dNum fmt hfmt, h1, h2, f3, hf, rObj]
    simp only [nLight, h4]; rfl

def OkAudioSource (a : WAudioSource) : Prop := IdxOk a.bufferView
def nAudioSource (a : WAudioSource) : WAudioSource := { a with ext := nExt fmt a.ext }

theorem readAudioSource_ok (a : WAudioSource) (h : OkAudioSource a) :
    readAudioSource (canon fmt (wAudioSource a)) = some (nAudioSource fmt a) := by
  have he : readExt (canon fmt (wAudioSource a)) = nExt fmt a.ext := by
    unfold wAudioSource; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold OkAudioSource at h
  unfold readAudioSource; rw [he]; unfold wAudioSource
  reads [h]; rfl

def OkAudioEmitter (e : WAudioEmitter) : Prop :=
  NumOk e.gain F64.one ∧ BoolOk e.loop ∧ BoolOk e.playing ∧ IdxOk e.source ∧
  NumOk e.positional.coneInnerAngle twoPi ∧ NumOk e.positional.coneOuterAngle twoPi ∧
  NumOk e.positional.coneOuterGain F64.zero ∧ NumOk e.positional.maxDistance hundred ∧
  NumOk e.positional.refDistance F64.one ∧ NumOk e.positional.rolloffFactor F64.one
def nAudioEmitter (e : WAudioEmitter) : WAudioEmitter :=
  { e with positional := { e.positional with ext := nExt fmt e.positional.ext }, ext := nExt fmt e.ext }

theorem finite_nonEmpty {ms} (h : (nonEmpty (mk ms)).all finite = true) : finite (mk ms) = true := by
  cases hc : mk ms with
  | object es => cases es with
    | nil => rfl
    | cons e es => simpa [hc, nonEmpty] using h
  | _ => simp [mk] at hc

include hfmt in
theorem readAudioEmitter_ok (wd) (e : WAudioEmitter) (h : OkAudioEmitter e) (hf : finite (wAudioEmitter wd e) = true) :
    readAudioEmitter (canon fmt (wAudioEmitter wd e)) = some (nAudioEmitter fmt e) := by
  have he : readExt (canon fmt (wAudioEmitter wd e)) = nExt fmt e.ext := by
    unfold wAudioEmitter; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hf' := hf
  unfold wAudioEmitter at hf'
  simp only [finite_mk (_ ++ extMembers e.ext), List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hf'
  have fp := finite_nonEmpty hf'.1.2.2.2.2.2.2.2
  have k := show get? (canon fmt (wAudioEmitter wd e)) (str "positional") = _ by unfold wAudioEmitter; look; rfl
  have hp := ifObj_nonEmpty fmt _ ({} : WPositional) { e.positional with ext := nExt fmt e.positional.ext } (fun p => do
      return { coneInnerAngle := ← double p "coneInnerAngle" twoPi
               coneOuterAngle := ← double p "coneOuterAngle" twoPi
               coneOuterGain := ← double p "coneOuterGain" F64.zero
               maxDistance := ← double p "maxDistance" hundred
               refDistance := ← double p "refDistance" F64.one
               rolloffFactor := ← double p "rolloffFactor" F64.one, ext := readExt p }) _
    (rfl : mk ([("coneInnerAngle", dNum e.positional.coneInnerAngle twoPi wd),
      ("coneOuterAngle", dNum e.positional.coneOuterAngle twoPi wd),
      ("coneOuterGain", dNum e.positional.coneOuterGain F64.zero wd),
      ("maxDistance", dNum e.positional.maxDistance hundred wd), ("refDistance", dNum e.positional.refDistance F64.one wd),
      ("rolloffFactor", dNum e.positional.rolloffFactor F64.one wd)] ++ extMembers e.positional.ext) = _) (by
        split_finite fp
        have e1 : ∀ v, v = mk ([("coneInnerAngle", dNum e.positional.coneInnerAngle twoPi wd),
          ("coneOuterAngle", dNum e.positional.coneOuterAngle twoPi wd),
          ("coneOuterGain", dNum e.positional.coneOuterGain F64.zero wd),
          ("maxDistance", dNum e.positional.maxDistance hundred wd), ("refDistance", dNum e.positional.refDistance F64.one wd),
          ("rolloffFactor", dNum e.positional.rolloffFactor F64.one wd)] ++ extMembers e.positional.ext) →
            readExt (canon fmt v) = nExt fmt e.positional.ext := by
          rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
        reads [q_dNum fmt hfmt, h5, h6, h7, h8, h9, h10, fp, e1 _ rfl]) rfl
  unfold readAudioEmitter
  rw [he, obj_eq, k, hp]
  unfold wAudioEmitter
  reads [q_dNum fmt hfmt, h1, h2, h3, h4, hf']; rfl

def nFile (f : WFile) : WFile := { f with ext := nExt fmt f.ext }

theorem readFile_ok (f : WFile) : readFile (canon fmt (wFile f)) = some (nFile fmt f) := by
  have he : readExt (canon fmt (wFile f)) = nExt fmt f.ext := by
    unfold wFile; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold readFile; rw [he]; unfold wFile
  reads []; rfl

end

end GlTF.Write
