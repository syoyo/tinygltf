/-
  The reader of all members (`readDoc`) and the specification of the C parser
  (`fromJson`) agree: `fromJson` gives the part of the model that `Model` keeps.
  With `WriteDoc.lean`, the parser gives the model back that was written.
-/
import GlTF.WriteDoc
import GlTF.C.Proofs.T6Parse

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

macro "opened" h:ident : tactic => `(tactic|
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at $h:ident)

theorem ifObj_link {α β : Type} {v : Option Value} {d : α} {f : Value → Option α} {g : Value → Option β} (c : α → β) {x : α}
    (h : ifObj v d f = some x) (hf : ∀ o y, f o = some y → g o = some (c y)) : ifObj v (c d) g = some (c x) := by
  cases v with
  | none => simp only [ifObj, Option.some.injEq] at h ⊢; rw [h]
  | some o => exact hf o x h

theorem mapM_link {α β γ : Type} {f : γ → Option α} {g : γ → Option β} (c : α → β) (hf : ∀ o y, f o = some y → g o = some (c y)) :
    ∀ (l : List γ) (xs : List α), l.mapM f = some xs → l.mapM g = some (xs.map c)
  | [], xs, h => by simp at h; subst h; rfl
  | v :: l, xs, h => by
    simp only [List.mapM_cons] at h ⊢
    opened h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    simp [hf v y hy, mapM_link c hf l ys hys]

theorem sectionIdx_link {α β : Type} {f : Nat → Value → Option α} {g : Nat → Value → Option β} (c : α → β)
    (hf : ∀ i o y, f i o = some y → g i o = some (c y)) {o : Value} {key : String} {xs : List α}
    (h : sectionIdx f o key = some xs) : sectionIdx g o key = some (xs.map c) := by
  unfold sectionIdx at h ⊢
  refine mapM_link c ?_ _ _ h
  rintro ⟨v, i⟩ y hy
  cases v <;> first | exact hf i _ y hy | cases hy

theorem section_link {α β : Type} {f : Value → Option α} {g : Value → Option β} (c : α → β)
    (hf : ∀ o y, f o = some y → g o = some (c y)) {o : Value} {key : String} {xs : List α}
    (h : section' f o key = some xs) : section' g o key = some (xs.map c) :=
  sectionIdx_link c (fun _ => hf) h

/-- Whether a double can be read does not depend on the default. -/
theorem double_any {o : Value} {k : String} {d x : F64} (h : double o k d = some x) (d' : F64) : ∃ y, double o k d' = some y := by
  unfold double memb at h ⊢
  cases hc : field (fun v => (toDouble? v).map f64) o (str k) false with
  | error => rw [hc] at h; cases h
  | absent => exact ⟨_, rfl⟩
  | value a => exact ⟨_, rfl⟩

/-! ### Core of each object -/

def cTex (t : WTex) : TextureInfo := { index := t.index, texCoord := t.texCoord }
def cNormal (t : WScaledTex) : NormalTextureInfo := { index := t.index, texCoord := t.texCoord, scale := t.factor }
def cOcclusion (t : WScaledTex) : OcclusionTextureInfo := { index := t.index, texCoord := t.texCoord, strength := t.factor }
def cPbr (p : WPbr) : PbrMetallicRoughness :=
  { baseColorFactor := p.baseColorFactor, baseColorTexture := cTex p.baseColorTexture, metallicFactor := p.metallicFactor
    roughnessFactor := p.roughnessFactor, metallicRoughnessTexture := cTex p.metallicRoughnessTexture }
def cMaterial (m : WMaterial) : Material :=
  { emissiveFactor := m.emissiveFactor, alphaMode := m.alphaMode, alphaCutoff := m.alphaCutoff, lods := m.lods
    pbr := cPbr m.pbr, normalTexture := cNormal m.normalTexture, occlusionTexture := cOcclusion m.occlusionTexture
    emissiveTexture := cTex m.emissiveTexture }
def cMesh (m : WMesh) : Mesh := { primitives := m.primitives.map (·.core) }
def cAnimation (a : WAnimation) : Animation := { channels := a.channels.map (·.core), samplers := a.samplers.map (·.core) }
def cLight (l : WLight) : Light := { type := l.type, range := l.range }

/-- The part of a model that `Model` keeps. -/
def core (m : WModel) : Model where
  version := m.asset.version
  accessors := m.accessors.map (·.core)
  animations := m.animations.map cAnimation
  buffers := m.buffers.map (·.core)
  bufferViews := m.bufferViews.map (·.core)
  materials := m.materials.map cMaterial
  meshes := m.meshes.map cMesh
  nodes := m.nodes.map (·.core)
  textures := m.textures.map (·.core)
  images := m.images.map fun i => { bufferView := i.bufferView }
  skins := m.skins.map (·.core)
  samplers := m.samplers.map (·.core)
  cameras := m.cameras.map (·.core)
  scenes := m.scenes.map (·.core)
  lights := m.lights.map cLight
  audioEmitters := m.audioEmitters.map fun e => { source := e.source }
  audioSources := m.audioSources.map fun a => { bufferView := a.bufferView }
  thumbnails := m.thumbnails
  defaultScene := m.defaultScene
  extensionsUsed := m.extensionsUsed
  extensionsRequired := m.extensionsRequired

theorem tex_link {o key t} (h : readTex o key = some t) : textureInfo o key = some (cTex t) := by
  refine ifObj_link cTex h fun o y hy => ?_
  opened hy; obtain ⟨_, h1, _, h2, rfl⟩ := hy; simp [h1, h2, cTex]
theorem normal_link {o key t} (h : readScaledTex o key "scale" = some t) : normalTextureInfo o key = some (cNormal t) := by
  refine ifObj_link cNormal h fun o y hy => ?_
  opened hy; obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := hy; simp [h1, h2, h3, cNormal]
theorem occlusion_link {o key t} (h : readScaledTex o key "strength" = some t) : occlusionTextureInfo o key = some (cOcclusion t) := by
  refine ifObj_link cOcclusion h fun o y hy => ?_
  opened hy; obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := hy; simp [h1, h2, h3, cOcclusion]
theorem pbr_link {o p} (h : readPbr o = some p) : pbr o = some (cPbr p) := by
  refine ifObj_link cPbr h fun o y hy => ?_
  opened hy; obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := hy
  simp [h1, h2, tex_link h3, tex_link h4, cPbr]
theorem material_link {o m} (h : readMaterial o = some m) : material o = some (cMaterial m) := by
  unfold readMaterial at h
  opened h; obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, rfl⟩ := h
  simp [material, h1, pbr_link h2, normal_link h3, occlusion_link h4, tex_link h5, h6, h7, h8, h9, cMaterial]

theorem bufferView_link {o m} (h : readBufferView o = some m) : bufferView o = some m.core := by
  unfold readBufferView at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem accessor_link {o m} (h : readAccessor o = some m) : accessor o = some m.core := by
  unfold readAccessor at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem buffer_link {bin file i o m} (h : readBuffer bin file i o = some m) : FromJson.buffer bin file i o = some m.core := by
  unfold readBuffer at h; opened h; obtain ⟨_, _, _, _, _, h2, rfl⟩ := h; exact h2
theorem sampler_link {o m} (h : readSampler o = some m) : sampler o = some m.core := by
  unfold readSampler at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem texture_link {o m} (h : readTexture o = some m) : texture o = some m.core := by
  unfold readTexture at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem image_link {o m} (h : readImage o = some m) : image o = some { bufferView := m.bufferView } := by
  unfold readImage at h; opened h; obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h; simp [image, h1, h2, h3, h4]
theorem primitive_link {o m} (h : readPrimitive o = some m) : primitive o = some m.core := by
  unfold readPrimitive at h; opened h; obtain ⟨_, h2, rfl⟩ := h; exact h2
theorem mesh_link {o m} (h : readMesh o = some m) : mesh o = some (cMesh m) := by
  unfold readMesh at h; opened h; obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h
  simp [mesh, h1, h3, mapM_link (·.core) (fun _ _ => primitive_link) _ _ h2, cMesh]
theorem node_link {o m} (h : readNode o = some m) : node o = some m.core := by
  unfold readNode at h; opened h; obtain ⟨_, _, _, h2, _, _, rfl⟩ := h; exact h2
theorem skin_link {o m} (h : readSkin o = some m) : skin o = some m.core := by
  unfold readSkin at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem channel_link {o m} (h : readChannel o = some m) : animationChannel o = some m.core := by
  unfold readChannel at h; opened h; obtain ⟨_, h2, rfl⟩ := h; exact h2
theorem animSampler_link {o m} (h : readAnimSampler o = some m) : animationSampler o = some m.core := by
  unfold readAnimSampler at h; opened h; obtain ⟨_, h2, rfl⟩ := h; exact h2
theorem animation_link {o m} (h : readAnimation o = some m) : animation o = some (cAnimation m) := by
  unfold readAnimation at h; opened h; obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h
  simp [animation, h1, mapM_link (·.core) (fun _ _ => channel_link) _ _ h2, mapM_link (·.core) (fun _ _ => animSampler_link) _ _ h3, cAnimation]
theorem camera_link {o m} (h : readCamera o = some m) : camera o = some m.core := by
  unfold readCamera at h; opened h; obtain ⟨_, h1, _, _, rfl⟩ := h; exact h1
theorem scene_link {o m} (h : readScene o = some m) : scene o = some m.core := by
  unfold readScene at h; opened h; obtain ⟨_, _, _, h2, rfl⟩ := h; exact h2
theorem file_link {o m} (h : readFile o = some m) : file o = some () := by
  unfold readFile at h; opened h; obtain ⟨_, h1, _, h2, rfl⟩ := h; simp [file, h1, h2]

theorem spot_link {v : Option Value} {d x : WSpot} (h : ifObj v d (fun s => do
      return ({ innerConeAngle := ← double s "innerConeAngle" F64.zero
                outerConeAngle := ← double s "outerConeAngle" quarterPi, ext := readExt s } : WSpot)) = some x) :
    ∃ y, ifObj v F64.zero (fun s => do
      let _ ← double s "innerConeAngle" F64.zero
      double s "outerConeAngle" F64.zero) = some y := by
  cases v with
  | none => exact ⟨_, rfl⟩
  | some o =>
    simp only [ifObj] at h ⊢
    opened h; obtain ⟨_, h1, _, h2, _⟩ := h
    obtain ⟨y, hy⟩ := double_any h2 F64.zero
    exact ⟨y, by simp [h1, hy]⟩
theorem light_link {o m} (h : readLight o = some m) : light o = some (cLight m) := by
  unfold readLight at h; opened h; obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, rfl⟩ := h
  obtain ⟨y, hy⟩ := spot_link h5
  simp only [Option.bind_eq_bind] at hy
  simp only [light, h1, h2, h3, h4, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, cLight]
theorem audioSource_link {o m} (h : readAudioSource o = some m) : audioSource o = some { bufferView := m.bufferView } := by
  unfold readAudioSource at h; opened h; obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h; simp [audioSource, h1, h2, h3, h4]

theorem numbers_ok (o : Value) : ∀ (keys : List String), (∀ k ∈ keys, ∃ d x, double o k d = some x) → numbers o keys = some ()
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨d, x, hx⟩ := h k (by simp)
    obtain ⟨y, hy⟩ := double_any hx F64.zero
    have := numbers_ok o ks fun k hk => h k (by simp [hk])
    unfold numbers at this ⊢
    simp only [List.foldlM_cons, hy, Option.map_some, Option.bind_eq_bind, Option.bind_some, this]

theorem audioEmitter_link {o m} (h : readAudioEmitter o = some m) : audioEmitter o = some { source := m.source } := by
  unfold readAudioEmitter at h; opened h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, rfl⟩ := h
  have hp := ifObj_link (g := (numbers · ["coneInnerAngle", "coneOuterAngle", "coneOuterGain",
    "maxDistance", "refDistance", "rolloffFactor"])) (fun _ => ()) h8 fun o y hy => by
      opened hy; obtain ⟨_, a1, _, a2, _, a3, _, a4, _, a5, _, a6, _⟩ := hy
      refine numbers_ok o _ fun k hk => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, _, a1⟩
      · exact ⟨_, _, a2⟩
      · exact ⟨_, _, a3⟩
      · exact ⟨_, _, a4⟩
      · exact ⟨_, _, a5⟩
      · exact ⟨_, _, a6⟩
  have hg := numbers_ok o ["gain"] fun k hk => by simp at hk; subst hk; exact ⟨_, _, h2⟩
  simp only [audioEmitter, h1, h3, h4, h5, h6, h7, hp, hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

def readAssetOf (req : Bool) (doc : Value) : Option WAsset :=
  match obj? doc "asset" with
  | some a => readAsset a
  | none => if req then none else some {}
/-- `readDoc` after the asset. -/
def readRest (bin : Bin) (files : Files) (doc : Value) (asset : WAsset) : Option WModel := do
  return { asset
           defaultScene := ← int doc "scene" (-1)
           extensionsUsed := strings doc "extensionsUsed"
           extensionsRequired := strings doc "extensionsRequired"
           thumbnails := ← ints doc "thumbnails"
           buffers := ← sectionIdx (fun i => readBuffer bin (files i) i) doc "buffers"
           bufferViews := ← section' readBufferView doc "bufferViews"
           accessors := ← section' readAccessor doc "accessors"
           meshes := ← section' readMesh doc "meshes"
           nodes := ← section' readNode doc "nodes"
           materials := ← section' readMaterial doc "materials"
           textures := ← section' readTexture doc "textures"
           samplers := ← section' readSampler doc "samplers"
           images := ← section' readImage doc "images"
           skins := ← section' readSkin doc "skins"
           animations := ← section' readAnimation doc "animations"
           cameras := ← section' readCamera doc "cameras"
           scenes := ← section' readScene doc "scenes"
           files := ← section' readFile doc "files"
           lights := ← ifObj (ext? doc "KHR_lights_punctual") [] (section' readLight · "lights")
           audioSources := ← ifObj (ext? doc "KHR_audio") [] (section' readAudioSource · "sources")
           audioEmitters := ← ifObj (ext? doc "KHR_audio") [] (section' readAudioEmitter · "emitters")
           ext := readExt doc }

theorem readDoc_eq (bin files req doc) : readDoc bin files req doc = (readAssetOf req doc).bind (readRest bin files doc) := by
  unfold readDoc readAssetOf
  cases obj? doc "asset" <;> cases req <;> rfl

/-- `fromJson` gives the core of what `readDoc` gives. -/
theorem fromJson_core {bin : Bin} {files : Files} {req : Bool} {doc : Value} {m : WModel}
    (h : readDoc bin files req doc = some m) : fromJson bin files req doc = some (core m) := by
  rw [readDoc_eq, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  unfold readRest at h
  opened h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, h16,
    _, h17, _, h18, _, h19, rfl⟩ := h
  have hv : (match obj? doc "asset" with
      | some a => FromJson.asset a
      | none => if req then none else some []) = some a.version := by
    unfold readAssetOf at ha
    revert ha
    cases obj? doc "asset" with
    | none => cases req <;> simp; rintro rfl; rfl
    | some v =>
      intro ha
      simp only [readAsset] at ha ⊢
      opened ha; obtain ⟨_, a1, _, _, _, _, _, _, rfl⟩ := ha; exact a1
  have hl : ∀ {α β : Type} {v : Option Value} {f : Value → Option α} {g : Value → Option β} (c : α → β) {k : String} {xs : List α},
      (∀ o y, f o = some y → g o = some (c y)) → ifObj v [] (section' f · k) = some xs →
      ifObj v [] (section' g · k) = some (xs.map c) := fun c _ _ hf h => ifObj_link (List.map c) h fun _ _ => section_link c hf
  unfold fromJson
  revert hv
  cases obj? doc "asset" <;> cases req <;> intro hv <;> first | (cases hv; done) | skip
  all_goals simp only [Bool.false_eq_true, ite_false] at hv
  all_goals simp only [Bool.false_eq_true, ite_false, hv, h1, h2, sectionIdx_link (·.core) (fun _ _ _ => buffer_link) h3, section_link (·.core) (fun _ _ => bufferView_link) h4,
    section_link (·.core) (fun _ _ => accessor_link) h5, section_link cMesh (fun _ _ => mesh_link) h6,
    section_link (·.core) (fun _ _ => node_link) h7, section_link cMaterial (fun _ _ => material_link) h8,
    section_link (·.core) (fun _ _ => texture_link) h9, section_link (·.core) (fun _ _ => sampler_link) h10,
    section_link (fun i : WImage => ({ bufferView := i.bufferView } : Image)) (fun _ _ => image_link) h11,
    section_link (·.core) (fun _ _ => skin_link) h12, section_link cAnimation (fun _ _ => animation_link) h13,
    section_link (·.core) (fun _ _ => camera_link) h14, section_link (·.core) (fun _ _ => scene_link) h15,
    section_link (fun _ => ()) (fun _ _ => file_link) h16, hl cLight (fun _ _ => light_link) h17,
    hl (fun a : WAudioSource => ({ bufferView := a.bufferView } : AudioSource)) (fun _ _ => audioSource_link) h18,
    hl (fun e : WAudioEmitter => ({ source := e.source } : AudioEmitter)) (fun _ _ => audioEmitter_link) h19,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · injection hv with hv; simp only [core]
  all_goals rfl

/-- What a model has to have, and the options, for a file to be a round trip. -/
theorem write_fromJson (fmt : Binary64 → GlTF.Bytes) (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)
    (o : Options) (req : Bool) (files : Files) (m : WModel) (file : GlTF.Bytes)
    (h : Ok fmt o.binary o.embed files m) (hi : fits (toJson o.defaults o.embed m) = true)
    (hw : write fmt o m = some file) :
    ∃ bin text doc, docOf o.binary file = some (bin, text) ∧ parseDocument false text = some doc ∧
      fromJson bin files req doc = some (core (norm fmt o.defaults o.embed m)) := by
  obtain ⟨hf, bin, text, h1, h2, h3⟩ := write_doc fmt hfmt o m file hw hi
  exact ⟨bin, text, _, h1, h3, fromJson_core (read_toJson fmt hfmt _ _ _ _ _ _ _ h h2 hf)⟩

/-- Except for `byteLength`, which is filled in if it was 0, the core is that
    of the model that was written. -/
theorem core_norm (fmt : Binary64 → GlTF.Bytes) (wd embed : Bool) (m : WModel) :
    core (norm fmt wd embed m) =
      { core m with buffers := m.buffers.map fun b => { b.core with byteLength := bufLength b } } := by
  simp [core, norm, Function.comp_def, nAsset, nBuffer, nBufferView, nAccessor, nMesh, cMesh, nPrimitive, nNode, nMaterial, cMaterial,
    nPbr, cPbr, nTex, cTex, nScaledTex, cNormal, cOcclusion, nTexture, nSampler, nImage, nSkin, nAnimation, cAnimation, nChannel,
    nAnimSampler, nCamera, nScene, nLight, cLight, nAudioSource, nAudioEmitter]

/-- The model does not depend on external files, for example because every
    buffer is embedded or in the BIN chunk. -/
def SelfContained (fmt : Binary64 → GlTF.Bytes) (glb embed : Bool) (m : WModel) : Prop := ∀ files, Ok fmt glb embed files m

open GlTF.C GlTF.C.Proofs in
/-- **The C parser reads a written file back.** By the T6 theorems, `TG3_OK`
    from `tg3_parse` means `Parsed`, and from `tg3_parse_glb` `ParsedGlb`. For a
    file from the writer, the output struct then holds the model that was
    written (`core_norm`), and that model is valid. -/
theorem parsed_written (fmt : Binary64 → GlTF.Bytes) (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)
    (o : Options) (m : WModel) (file : GlTF.Bytes) (h : SelfContained fmt o.binary o.embed m)
    (hi : fits (toJson o.defaults o.embed m) = true) (hw : write fmt o m = some file)
    {m' : Mem} {q qo ib : Nat} {P : POpts} {dir sc : GlTF.Bytes} (hf : P.f32 = false) (hb : P.borrow = 0)
    (hp : if o.binary then ParsedGlb m' q qo ib file P dir sc else Parsed m' q qo file P dir sc none) :
    World.ModelC q qo (core (norm fmt o.defaults o.embed m)) m' ∧
      Validate.validate P.vo (core (norm fmt o.defaults o.embed m)) = .ok := by
  have key : ∀ src bin, docOf o.binary file = some (bin, src) → Parsed m' q qo src P dir sc bin →
      World.ModelC q qo (core (norm fmt o.defaults o.embed m)) m' ∧
        Validate.validate P.vo (core (norm fmt o.defaults o.embed m)) = .ok := by
    rintro src bin hd ⟨doc, mo, ap, A, mblk, h1, ⟨files, _, _, h2⟩, h3, _, _, h4, _⟩
    obtain ⟨bin', text, doc', g1, g2, g3⟩ := write_fromJson fmt hfmt o P.reqAsset files m file (h files) hi hw
    rw [hd] at g1
    injection g1 with g1; injection g1 with g1 g1'
    subst g1; subst g1'
    rw [hf, g2] at h1
    injection h1 with h1; subst h1
    rw [g3] at h2
    injection h2 with h2; subst h2
    exact ⟨h4, h3⟩
  cases hg : o.binary with
  | false =>
    rw [hg] at hp
    exact key file none (by rw [hg]; rfl) hp
  | true =>
    rw [hg] at hp
    obtain ⟨f, f1, f2⟩ := hp
    refine key _ _ ?_ f2
    rw [hg, docOf, ite_eq_left rfl, f1]
    simp [Glb.Frame.bin, chunkAt, hb, valueSlice]

/-! ### The conditions can be met -/

/-- A small model: a buffer with data, a view, a mesh and a node, a light. -/
def sample : WModel where
  asset := { version := str "2.0" }
  defaultScene := 0
  buffers := [{ name := str "b", core := { byteLength := 3, dataCount := 3, data := .bytes [1, 2, 3] } }]
  bufferViews := [{ core := { buffer := 0, byteLength := 3 } }]
  meshes := [{ primitives := [{ core := { attributes := [(str "POSITION", 0)] } }] }]
  nodes := [{ name := str "n", core := { mesh := 0, light := 0 } }]
  scenes := [{ core := { nodes := [0] } }]
  lights := [{ type := str "point" }]

theorem sample_ok (fmt : Binary64 → GlTF.Bytes) (glb embed : Bool) (h : (glb || embed) = true) : SelfContained fmt glb embed sample := by
  intro files
  have num : ∀ x, NumOk x x := fun _ _ => rfl
  constructor <;> simp only [sample, List.not_mem_nil, false_implies, implies_true, List.mem_singleton, forall_eq]
  · exact Or.inr (by decide)
  · simp [IdxOk]
  · intro i b hb
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
      cases glb <;> cases embed <;> simp [BufferOk, U64Ok, bufLength, bufBytes] at h ⊢
    | i + 1 => simp at hb
  · simp [OkBufferView, U64Ok, StrideOk]
  · intro p hp; simp at hp; subst hp; simp [OkPrimitive, IdxOk, AttrsOk]
  · exact ⟨by simp [IdxOk], by simp [IdxOk], by simp [IdxOk], ⟨by simp [FixedOk], by simp [FixedOk], by simp [FixedOk]⟩,
      fun hc => absurd hc (by decide), fun _ => rfl, fun _ => rfl⟩
  · exact fun _ => rfl
  · exact ⟨⟨num _, num _, by simp [FixedOk], by rw [ite_eq_right (by decide)]⟩, fun hc => absurd hc (by
      rw [show rawExts {} = [] from rfl]; simp [extEntries, get?])⟩
  · exact ⟨trivial, fun _ => rfl⟩
  · exact ⟨trivial, fun _ => rfl⟩

end GlTF.Write
