/-
  **Round trip of the writer** (T7). `write` makes a file from a model; reading
  that file gives the model back.

  * `read_toJson`: for the JSON tree, with all members of the model;
  * `write_read`: for the bytes, as a `.gltf` or as a GLB file;
  * `write_fromJson`: the same for `Model`, the part that `fromJson` makes and
    that the theorems about the C parser are about.
-/
import GlTF.WriteRead2
import GlTF.WriteBytes

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

section
variable (fmt : Binary64 → GlTF.Bytes) (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)

/-! ### Buffers -/

/-- The part of `FromJson.buffer` after the members are read. -/
def loadBuffer (bin : Bin) (file : GlTF.Bytes → Option GlTF.Bytes) (idx : Nat) (uri : GlTF.Bytes) (byteLength : UInt64) :
    Option Buffer :=
  if uri = [] then
    match bin, idx with
    | some chunk, 0 =>
      match chunk with
      | some ck => if ck.bytes.length < byteLength.toNat then none else
        some { byteLength, dataCount := byteLength, data := ck.data byteLength.toNat }
      | none => none
    | _, _ => some { byteLength }
  else if B64.isDataUri uri = 1 then
    match dataUriBytes uri with
    | some bs => some { byteLength, dataCount := bs.length.toUInt64, data := .bytes bs }
    | none => if 0 < byteLength.toNat then none else some { byteLength }
  else if uriSafe (percentDecode uri) then
    match file uri with
    | some bs => some { byteLength, dataCount := bs.length.toUInt64, data := .bytes bs }
    | none => none
  else none

theorem buffer_eq (bin file idx o) : FromJson.buffer bin file idx o =
    (string o "name").bind fun _ => (string o "uri").bind fun uri => (uint64 o "byteLength" true).bind fun n =>
      loadBuffer bin file idx uri n := by
  unfold FromJson.buffer loadBuffer
  rfl

/-- The `byteLength` that is written. -/
def bufLength (b : WBuffer) : UInt64 := if b.core.byteLength = 0 then b.core.dataCount else b.core.byteLength

/-- Where the data of a buffer is found again. With a URI, loading that URI has
    to give the data that the model has. Without one the data is embedded, or
    it is the BIN chunk (`glb`, buffer 0), or there is none. -/
def BufferOk (glb embed : Bool) (file : GlTF.Bytes → Option GlTF.Bytes) (idx : Nat) (b : WBuffer) : Prop :=
  U64Ok (bufLength b) ∧
  if b.uri = [] then
    b.core.data = .bytes (bufBytes b) ∧ b.core.dataCount = (bufBytes b).length.toUInt64 ∧
    (embed = true ∧ bufBytes b ≠ [] ∨
      if glb = true ∧ idx = 0 then bufBytes b ≠ [] ∧ (bufLength b).toNat = (bufBytes b).length else bufBytes b = [])
  else loadBuffer none file idx b.uri (bufLength b) = some { b.core with byteLength := bufLength b }

def nBuffer (embed : Bool) (b : WBuffer) : WBuffer :=
  { b with uri := bufUri b embed, core := { b.core with byteLength := bufLength b }, ext := nExt fmt b.ext }

/-- The BIN chunk of the file that was written: the data of buffer 0, padded. -/
def BinOk (glb : Bool) (bin : Bin) (data : GlTF.Bytes) : Prop :=
  if glb = true then ∃ c, bin = some c ∧ (data ≠ [] → ∃ q, c = some { bytes := data ++ List.replicate q 0 }) else bin = none

theorem load_uri (bin file idx) {uri : GlTF.Bytes} (h : uri ≠ []) (n) :
    loadBuffer bin file idx uri n = loadBuffer none file idx uri n := by
  unfold loadBuffer; rw [ite_eq_right h, ite_eq_right h]

theorem readBuffer_ok (glb embed : Bool) (bin : Bin) (file idx) (b : WBuffer) (h : BufferOk glb embed file idx b)
    (hb : idx = 0 → BinOk glb bin (bufBytes b)) (hb' : glb = false → bin = none) :
    readBuffer bin file idx (canon fmt (wBuffer embed b)) = some (nBuffer fmt embed b) := by
  have he : readExt (canon fmt (wBuffer embed b)) = nExt fmt b.ext := by
    unfold wBuffer; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have k1 : string (canon fmt (wBuffer embed b)) "name" = some b.name := by unfold wBuffer; reads []
  have k2 : string (canon fmt (wBuffer embed b)) "uri" = some (bufUri b embed) := by unfold wBuffer; reads []
  have k3 : uint64 (canon fmt (wBuffer embed b)) "byteLength" true = some (bufLength b) := by
    unfold wBuffer; rw [show (if b.core.byteLength = 0 then b.core.dataCount else b.core.byteLength) = bufLength b from rfl]
    reads [h.1]
  have load : loadBuffer bin file idx (bufUri b embed) (bufLength b) = some { b.core with byteLength := bufLength b } := by
    obtain ⟨_, h⟩ := h
    by_cases hu : b.uri = []
    · rw [ite_eq_left hu] at h
      obtain ⟨h1, h2, h3⟩ := h
      by_cases hem : embed = true ∧ bufBytes b ≠ []
      · have e : bufUri b embed = embedPrefix ++ b64Encode (bufBytes b) := ite_eq_left ⟨hu, hem.1, hem.2⟩
        have hne : embedPrefix ++ b64Encode (bufBytes b) ≠ [] := by
          intro hc; have := congrArg List.length hc
          rw [List.length_append, show embedPrefix.length = 37 by decide] at this; simp at this
        obtain ⟨d1, d2⟩ := embedded_ok (bufBytes b) hem.2
        rw [e]; unfold loadBuffer
        rw [ite_eq_right hne, ite_eq_left d1, d2]
        simp only [← h2, ← h1]
      · have e : bufUri b embed = [] := by unfold bufUri; rw [ite_eq_right (fun hc => hem ⟨hc.2.1, hc.2.2⟩), hu]
        have h4 := h3.resolve_left hem
        rw [e]; unfold loadBuffer; rw [ite_eq_left rfl]
        split at h4
        · rename_i hg
          obtain ⟨hg1, hg2⟩ := hg
          have hb := hb hg2
          unfold BinOk at hb
          rw [ite_eq_left hg1] at hb
          obtain ⟨c, hc, hq⟩ := hb
          obtain ⟨q, hq⟩ := hq h4.1
          subst hg2; rw [hc, hq]
          have hcount : bufLength b = b.core.dataCount := by
            rw [h2]; apply UInt64.toNat_inj.mp
            have := (bufLength b).toNat_lt
            rw [h4.2]; simp; omega
          simp only
          rw [ite_eq_right (by rw [h4.2]; simp)]
          have hd : Chunk.data { bytes := bufBytes b ++ List.replicate q 0 } (bufLength b).toNat = b.core.data := by
            rw [h1]; simp only [Chunk.data, h4.2, List.take_left' rfl]
          rw [hd, ← hcount]
        · rename_i hg
          rw [h4] at h1 h2
          have hd : b.core.dataCount = 0 := h2
          have goal : (some { byteLength := bufLength b } : Option Buffer) = some { b.core with byteLength := bufLength b } := by
            show _ = some (Buffer.mk (bufLength b) b.core.dataCount b.core.data)
            rw [h1, hd]
          cases bin with
          | none => exact goal
          | some c =>
            cases idx with
            | zero => exact absurd ⟨by cases glb with | true => rfl | false => exact absurd (hb' rfl) (by simp), rfl⟩ hg
            | succ i => exact goal
    · have e : bufUri b embed = b.uri := ite_eq_right fun hc => hu hc.1
      rw [ite_eq_right hu] at h
      rw [e, load_uri bin file idx hu, h]
  unfold readBuffer
  rw [he, k1, k2, buffer_eq, k1, k2, k3]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, load]
  rfl

/-! ### The document -/

theorem mk_wLight (wd l) : ∃ ms, wLight wd l = mk ms := ⟨_, rfl⟩
theorem mk_wAudioSource (l) : ∃ ms, wAudioSource l = mk ms := ⟨_, rfl⟩
theorem mk_wAudioEmitter (wd l) : ∃ ms, wAudioEmitter wd l = mk ms := ⟨_, rfl⟩

/-- A list inside a document extension: written from the model unless the raw
    extensions have it, in which case that has to read as the same list. -/
def ExtListOk {α : Type} (l : List α) (n : α → α) (raw : Entries) (name key : String) (read : Value → Option α) : Prop :=
  l = [] ∨ (get? (.object (extEntries raw name)) (str key)).isSome = true →
    extRead fmt raw name [] (section' read · key) = some (l.map n)

theorem extEntries_canon (raw : Entries) (name : String) (k : GlTF.Bytes) :
    (extIn fmt raw name).bind (get? · k) = (get? (.object (extEntries raw name)) k).map (canon fmt) := by
  unfold extIn extEntries
  rw [obj_eq, get?_entries]
  cases get? (.object raw) (str name) with
  | none => rfl
  | some v => cases v <;> try rfl
              · simp only [Option.map_some, canon]
                unfold reread; split
                · rename_i n _ _
                  unfold numberValue; split
                  · rfl
                  · split
                    · rfl
                    · split <;> rfl
                · rfl
              · simp only [Option.map_some, canon, rObj, Option.bind_some]; exact get?_entries fmt k _

/-- Adding a list that is not there. -/
theorem addExt_read {α : Type} (l : List α) (w : α → Value) (n : α → α) (raw : Entries) (name key : String)
    (read : Value → Option α) (h : ExtListOk fmt l n raw name key read) (ho : ∀ x, ∃ ms, w x = mk ms)
    (hr : (∃ x ∈ l, True) → (get? (.object (extEntries raw name)) (str key)).isSome = false →
      ∀ x ∈ l, read (canon fmt (w x)) = some (n x)) :
    extRead fmt (addExt name key (oList w l) raw) name [] (section' read · key) = some (l.map n) := by
  by_cases hl : l = []
  · rw [show oList w l = none from ite_eq_left hl]; exact h (Or.inl hl)
  · rw [show oList w l = some (.array (l.map w)) from ite_eq_right hl]
    simp only [addExt]
    by_cases hs : (get? (.object (extEntries raw name)) (str key)).isSome = true
    · rw [ite_eq_left hs]
      have h' := h (Or.inr hs)
      have e : extIn fmt (setKey (str name) (.object (extEntries raw name)) raw) name = extIn fmt raw name := by
        simp only [extIn, obj_eq, get?_entries, get?_setKey_same]
        cases hc : get? (.object raw) (str name) with
        | none => simp only [extEntries, hc] at hs; cases hs
        | some v => cases v <;> first | (simp only [extEntries, hc] at hs; cases hs; done) | simp only [extEntries, hc]
      unfold extRead; rw [e]; exact h'
    · rw [ite_eq_right hs]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
      have hr' := hr ⟨x, hx, trivial⟩ (by simpa using hs)
      simp only [extRead, extIn, obj_eq, get?_entries, get?_setKey_same, Option.map_some, canon, rObj, ifObj]
      refine section_ok fmt read w n l _ key ?_ ho hr'
      rw [get?_entries, get?_setKey_same, show oList w l = some (.array (l.map w)) from ite_eq_right hl]

theorem get?_addExt_ne {name name' key : String} (h : str name' ≠ str name) (v es) :
    get? (.object (addExt name' key v es)) (str name) = get? (.object es) (str name) := by
  cases v with
  | none => rfl
  | some v => simp only [addExt, get?_setKey_ne h]

theorem extEntries_addExt_ne {name name' key : String} (h : str name' ≠ str name) (v es) :
    extEntries (addExt name' key v es) name = extEntries es name := by
  unfold extEntries; rw [get?_addExt_ne h]

theorem extRead_addExt_ne {α : Type} {name name' key : String} (h : str name' ≠ str name) (v es) (d : α) (g) :
    extRead fmt (addExt name' key v es) name d g = extRead fmt es name d g := by
  unfold extRead extIn; rw [obj_eq, obj_eq, get?_entries, get?_entries, get?_addExt_ne h]

/-- Another member of the same extension is not touched. -/
theorem get?_addExt_member {name key key' : String} (h : str key' ≠ str key) (v es) :
    get? (.object (extEntries (addExt name key' v es) name)) (str key) = get? (.object (extEntries es name)) (str key) := by
  cases v with
  | none => rfl
  | some v =>
    have : extEntries (addExt name key' (some v) es) name =
        if (get? (.object (extEntries es name)) (str key')).isSome then extEntries es name else setKey (str key') v (extEntries es name) := by
      conv => lhs; unfold extEntries addExt
      simp only [get?_setKey_same]
    rw [this]; split
    · rfl
    · exact get?_setKey_ne h _ _

theorem section_eq {α : Type} (read : Value → Option α) (o : Value) (key : String) :
    section' read o key = section' read (.object ((get? o (str key)).toList.map fun v => (str key, v))) key := by
  unfold section' sectionIdx
  rw [arr_eq, arr_eq]
  cases get? o (str key) <;> simp [get?]

theorem extRead_section {α : Type} (read : Value → Option α) (es : Entries) (name key : String) :
    extRead fmt es name [] (section' read · key) =
      section' read (.object (((extIn fmt es name).bind (get? · (str key))).toList.map fun v => (str key, v))) key := by
  unfold extRead
  cases extIn fmt es name with
  | none => rfl
  | some o => exact section_eq read o key

theorem extRead_addExt_member {α : Type} {name key key' : String} (h : str key' ≠ str key) (v es) (read : Value → Option α) :
    extRead fmt (addExt name key' v es) name [] (section' read · key) = extRead fmt es name [] (section' read · key) := by
  rw [extRead_section, extRead_section, extEntries_canon, extEntries_canon, get?_addExt_member h]

/-- When nothing of a model is lost. `raw` are the extensions of the document
    as they were read; a model that was made without them has `raw = []`. -/
structure Ok (glb embed : Bool) (files : Files) (m : WModel) : Prop where
  asset : OkAsset m.asset
  scene : IdxOk m.defaultScene
  used : ∀ s ∈ m.extensionsUsed, s ≠ []
  required : ∀ s ∈ m.extensionsRequired, s ≠ []
  buffers : ∀ i b, m.buffers[i]? = some b → BufferOk glb embed (files i) i b
  bufferViews : ∀ x ∈ m.bufferViews, OkBufferView x
  accessors : ∀ x ∈ m.accessors, OkAccessor x
  meshes : ∀ x ∈ m.meshes, OkMesh x
  nodes : ∀ x ∈ m.nodes, OkNode fmt x
  materials : ∀ x ∈ m.materials, OkMaterial fmt x
  textures : ∀ x ∈ m.textures, OkTexture x
  samplers : ∀ x ∈ m.samplers, OkSampler x
  images : ∀ x ∈ m.images, OkImage x
  skins : ∀ x ∈ m.skins, OkSkin x
  animations : ∀ x ∈ m.animations, OkAnimation x
  cameras : ∀ x ∈ m.cameras, OkCamera x
  scenes : ∀ x ∈ m.scenes, OkScene fmt x
  lights : (∀ x ∈ m.lights, OkLight x) ∧ ExtListOk fmt m.lights (nLight fmt) (rawExts m.ext) "KHR_lights_punctual" "lights" readLight
  audioSources : (∀ x ∈ m.audioSources, OkAudioSource x) ∧
    ExtListOk fmt m.audioSources (nAudioSource fmt) (rawExts m.ext) "KHR_audio" "sources" readAudioSource
  audioEmitters : (∀ x ∈ m.audioEmitters, OkAudioEmitter x) ∧
    ExtListOk fmt m.audioEmitters (nAudioEmitter fmt) (rawExts m.ext) "KHR_audio" "emitters" readAudioEmitter

/-- The model that is read back: the same, but numbers in extras and extensions
    are as their text reads, extensions have the members that were written into
    them, and `byteLength` and an embedded URI are filled in. -/
def norm (wd embed : Bool) (m : WModel) : WModel :=
  { m with
    asset := nAsset fmt m.asset, buffers := m.buffers.map (nBuffer fmt embed), bufferViews := m.bufferViews.map (nBufferView fmt)
    accessors := m.accessors.map (nAccessor fmt), meshes := m.meshes.map (nMesh fmt), nodes := m.nodes.map (nNode fmt)
    materials := m.materials.map (nMaterial fmt), textures := m.textures.map (nTexture fmt)
    samplers := m.samplers.map (nSampler fmt), images := m.images.map (nImage fmt), skins := m.skins.map (nSkin fmt)
    animations := m.animations.map (nAnimation fmt), cameras := m.cameras.map (nCamera fmt), scenes := m.scenes.map (nScene fmt)
    files := m.files.map (nFile fmt), lights := m.lights.map (nLight fmt), audioSources := m.audioSources.map (nAudioSource fmt)
    audioEmitters := m.audioEmitters.map (nAudioEmitter fmt), ext := nExt fmt m.ext (docExts wd m) }

theorem strings_ok (l : List GlTF.Bytes) (h : ∀ s ∈ l, s ≠ []) (o : Value) (key : String)
    (hk : get? o (str key) = (oStrs l).map (canon fmt)) : strings o key = l := by
  have hl : l.filter (· ≠ []) = l := List.filter_eq_self.mpr fun s hs => by simpa using h s hs
  unfold strings; rw [hk]; unfold oStrs; rw [hl]
  split
  · rename_i hc; rw [hc]; rfl
  · simp [canon, canonList_eq, toStrings?, Function.comp_def, toString?]

/-- Finite numbers in what is set inside the extensions. -/
theorem finite_get {es : Entries} {k : GlTF.Bytes} {v : Value} (h : finite (.object es) = true)
    (hg : get? (.object es) k = some v) : finite v = true := by
  simp only [finite, finiteEntries_eq, List.all_eq_true] at h
  simp only [get?, Option.map_eq_some_iff] at hg
  obtain ⟨e, he, rfl⟩ := hg
  exact h e (List.mem_of_find?_eq_some he)

theorem finite_ext {es : Entries} {name key : String} {v : Value} (h : finite (.object es) = true)
    (hg : get? (.object (extEntries es name)) (str key) = some v) : finite v = true := by
  unfold extEntries at hg
  split at hg
  · rename_i inner hi; exact finite_get (finite_get h hi) hg
  · simp [get?] at hg

theorem get?_addExt_new {name key : String} (v : Value) (es)
    (h : (get? (.object (extEntries es name)) (str key)).isSome = false) :
    get? (.object (extEntries (addExt name key (some v) es) name)) (str key) = some v := by
  have : extEntries (addExt name key (some v) es) name = setKey (str key) v (extEntries es name) := by
    conv => lhs; unfold extEntries addExt
    simp only [get?_setKey_same, h]; rfl
  rw [this, get?_setKey_same]

include hfmt in
/-- **Round trip, JSON tree.** -/
theorem read_toJson (wd embed glb req : Bool) (bin : Bin) (files : Files) (m : WModel) (h : Ok fmt glb embed files m)
    (hb : BinOk glb bin (firstData m)) (hf : finite (toJson wd embed m) = true) :
    readDoc bin files req (canon fmt (toJson wd embed m)) = some (norm fmt wd embed m) := by
  let doc := canon fmt (toJson wd embed m)
  have he : readExt doc = nExt fmt m.ext (docExts wd m) := by
    show readExt (canon fmt (toJson wd embed m)) = _
    unfold toJson; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have hx : ∀ name, ext? doc name = extIn fmt (docExts wd m (rawExts m.ext)) name := fun name => by
    rw [ext?_eq, readEntries_canon fmt _ m.ext (docExts wd m) (by
      show get? (canon fmt (toJson wd embed m)) _ = _
      unfold toJson; look)]; rfl
  have ff := hf
  unfold toJson at ff
  simp only [finite_mk (_ ++ extMembers m.ext (docExts wd m)), List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at ff
  obtain ⟨⟨_, _, _, _, _, _, _, facc, fmesh, fnode, fmat, _, _, _, _, _, fcam, _, _⟩, fext⟩ := ff
  -- the entries that are written are finite
  have fdoc : finite (.object (docExts wd m (rawExts m.ext))) = true := by
    simp only [extMembers, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at fext
    obtain ⟨_, f1, _, f2⟩ := fext
    by_cases hc : m.ext.exts = []
    · by_cases hd : docExts wd m (rawExts m.ext) = []
      · rw [hd]; rfl
      · rw [ite_eq_left ⟨hc, hd⟩] at f2; simpa using f2
    · rw [ite_eq_right hc] at f1; simpa using f1
  have e1 : ifObj (ext? doc "KHR_lights_punctual") [] (section' readLight · "lights") = some (m.lights.map (nLight fmt)) := by
    rw [hx]
    refine (extRead_addExt_ne fmt (by decide) _ _ _ _).trans ((extRead_addExt_ne fmt (by decide) _ _ _ _).trans ?_)
    refine addExt_read fmt _ _ _ _ _ _ _ h.lights.2 (mk_wLight wd) fun ⟨y, hy, _⟩ hn => ?_
    have hne : m.lights ≠ [] := List.ne_nil_of_mem hy
    have fl : (oList (wLight wd) m.lights).all finite = true := by
      rw [show oList (wLight wd) m.lights = some (.array (m.lights.map (wLight wd))) from ite_eq_right hne]
      refine finite_ext (name := "KHR_lights_punctual") (key := "lights") fdoc ?_
      unfold docExts
      rw [extEntries_addExt_ne (by decide), extEntries_addExt_ne (by decide),
        show oList (wLight wd) m.lights = some (.array (m.lights.map (wLight wd))) from ite_eq_right hne]
      exact get?_addExt_new _ _ hn
    exact fun x hx => readLight_ok fmt hfmt wd x (h.lights.1 x hx) (finite_oList fl x hx)
  have e2 : ifObj (ext? doc "KHR_audio") [] (section' readAudioSource · "sources") = some (m.audioSources.map (nAudioSource fmt)) := by
    rw [hx]
    refine (extRead_addExt_member fmt (by decide) _ _ _).trans ?_
    refine addExt_read fmt _ _ _ _ _ _ _ ?_ mk_wAudioSource fun _ _ x hx => readAudioSource_ok fmt x (h.audioSources.1 x hx)
    intro hc
    rw [extEntries_addExt_ne (by decide)] at hc
    exact (extRead_addExt_ne fmt (by decide) _ _ _ _).trans (h.audioSources.2 hc)
  have e3 : ifObj (ext? doc "KHR_audio") [] (section' readAudioEmitter · "emitters") = some (m.audioEmitters.map (nAudioEmitter fmt)) := by
    rw [hx]
    refine addExt_read fmt _ _ _ _ _ _ _ ?_ (mk_wAudioEmitter wd) fun ⟨y, hy, _⟩ hn => ?_
    · intro hc
      rw [get?_addExt_member (by decide), extEntries_addExt_ne (by decide)] at hc
      exact (extRead_addExt_member fmt (by decide) _ _ _).trans
        ((extRead_addExt_ne fmt (by decide) _ _ _ _).trans (h.audioEmitters.2 hc))
    · have hne : m.audioEmitters ≠ [] := List.ne_nil_of_mem hy
      have fl : (oList (wAudioEmitter wd) m.audioEmitters).all finite = true := by
        rw [show oList (wAudioEmitter wd) m.audioEmitters = some (.array (m.audioEmitters.map (wAudioEmitter wd))) from ite_eq_right hne]
        refine finite_ext (name := "KHR_audio") (key := "emitters") fdoc ?_
        unfold docExts
        rw [show oList (wAudioEmitter wd) m.audioEmitters = some (.array (m.audioEmitters.map (wAudioEmitter wd))) from ite_eq_right hne]
        exact get?_addExt_new _ _ hn
      exact fun x hx => readAudioEmitter_ok fmt hfmt wd x (h.audioEmitters.1 x hx) (finite_oList fl x hx)
  have a1 : obj? doc "asset" = some (canon fmt (wAsset m.asset)) := by
    show obj? (canon fmt (toJson wd embed m)) _ = _
    unfold toJson; rw [obj_eq]; look; rfl
  have g : ∀ (α : Type) (w : α → Value) (l : List α) (key : String) (o : Option Value), get? (toJson wd embed m) (str key) = o →
      o = oList w l → get? doc (str key) = (oList w l).map (canon fmt) := by
    rintro α w l key o h1 rfl
    show get? (canon fmt (mk _)) _ = _
    rw [get?_canon_mk]; exact congrArg _ h1
  have s1 := strings_ok fmt m.extensionsUsed h.used doc "extensionsUsed" (by
    show get? (canon fmt (toJson wd embed m)) _ = _; unfold toJson; look)
  have s2 := strings_ok fmt m.extensionsRequired h.required doc "extensionsRequired" (by
    show get? (canon fmt (toJson wd embed m)) _ = _; unfold toJson; look)
  have i1 : int doc "scene" (-1) = some m.defaultScene := by
    show int (canon fmt (toJson wd embed m)) _ _ = _
    have := h.scene
    unfold toJson; reads [this]
  have i2 : ints doc "thumbnails" = some m.thumbnails := by
    show ints (canon fmt (toJson wd embed m)) _ = _
    unfold toJson; reads []
  have b0 : sectionIdx (fun i => readBuffer bin (files i) i) doc "buffers" = some (m.buffers.map (nBuffer fmt embed)) := by
    rw [sectionIdx_ok fmt _ (wBuffer embed) (fun x _ => nBuffer fmt embed x) m.buffers doc "buffers"
      (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun i x hx => ?_]
    · congr 1
      rw [show (fun p : WBuffer × Nat => nBuffer fmt embed p.1) = nBuffer fmt embed ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
    · refine readBuffer_ok fmt glb embed bin (files i) i x (h.buffers i x hx) (fun h0 => ?_) (fun hg => ?_)
      · subst h0
        have : firstData m = bufBytes x := by
          unfold firstData; rw [List.head?_eq_getElem?, hx]; rfl
        rwa [this] at hb
      · unfold BinOk at hb; rwa [ite_eq_right (by simp [hg])] at hb
  have c1 := section_ok fmt readBufferView (wBufferView wd) (nBufferView fmt) m.bufferViews doc "bufferViews"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readBufferView_ok fmt wd x (h.bufferViews x hx)
  have c2 := section_ok fmt readAccessor (wAccessor wd) (nAccessor fmt) m.accessors doc "accessors"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readAccessor_ok fmt hfmt wd x (h.accessors x hx) (finite_oList facc x hx)
  have c3 := section_ok fmt readMesh (wMesh wd) (nMesh fmt) m.meshes doc "meshes"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readMesh_ok fmt hfmt wd x (h.meshes x hx) (finite_oList fmesh x hx)
  have c4 := section_ok fmt readNode (wNode wd) (nNode fmt) m.nodes doc "nodes"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readNode_ok fmt hfmt wd x (h.nodes x hx) (finite_oList fnode x hx)
  have c5 := section_ok fmt readMaterial (wMaterial wd) (nMaterial fmt) m.materials doc "materials"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readMaterial_ok fmt hfmt wd x (h.materials x hx) (finite_oList fmat x hx)
  have c6 := section_ok fmt readTexture wTexture (nTexture fmt) m.textures doc "textures"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readTexture_ok fmt x (h.textures x hx)
  have c7 := section_ok fmt readSampler (wSampler wd) (nSampler fmt) m.samplers doc "samplers"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readSampler_ok fmt wd x (h.samplers x hx)
  have c8 := section_ok fmt readImage wImage (nImage fmt) m.images doc "images"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readImage_ok fmt x (h.images x hx)
  have c9 := section_ok fmt readSkin wSkin (nSkin fmt) m.skins doc "skins"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readSkin_ok fmt x (h.skins x hx)
  have c10 := section_ok fmt readAnimation wAnimation (nAnimation fmt) m.animations doc "animations"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readAnimation_ok fmt x (h.animations x hx)
  have c11 := section_ok fmt readCamera wCamera (nCamera fmt) m.cameras doc "cameras"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readCamera_ok fmt hfmt x (h.cameras x hx) (finite_oList fcam x hx)
  have c12 := section_ok fmt readScene wScene (nScene fmt) m.scenes doc "scenes"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x hx => readScene_ok fmt x (h.scenes x hx)
  have c13 := section_ok fmt readFile wFile (nFile fmt) m.files doc "files"
    (g _ _ _ _ _ (by unfold toJson; look) rfl) (fun _ => ⟨_, rfl⟩) fun x _ => readFile_ok fmt x
  show readDoc bin files req doc = _
  unfold readDoc
  simp only [a1, readAsset_ok fmt m.asset h.asset, i1, i2, s1, s2, b0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, e1, e2, e3, he,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

/-! ### The file -/

/-- The JSON text and the BIN chunk of a file. -/
def docOf (glb : Bool) (file : GlTF.Bytes) : Option (Bin × GlTF.Bytes) :=
  if glb then
    match Glb.parseFrame file with
    | .error _ => none
    | .ok f => some (some (if f.hasBin then some { bytes := (file.drop f.binOff).take f.binLen } else none),
        (file.drop f.jsonOff).take f.jsonLen)
  else some (none, file)

/-- Reading a file: `readDoc` on its document. -/
def readFileBytes (glb req : Bool) (files : Files) (file : GlTF.Bytes) : Option WModel := do
  let (bin, text) ← docOf glb file
  readDoc bin files req (← parseDocument false text)

include hfmt in
/-- What a written file contains. -/
theorem write_doc (o : Options) (m : WModel) (file : GlTF.Bytes) (hw : write fmt o m = some file)
    (hi : fits (toJson o.defaults o.embed m) = true) :
    finite (toJson o.defaults o.embed m) = true ∧ ∃ bin text, docOf o.binary file = some (bin, text) ∧
      BinOk o.binary bin (firstData m) ∧ parseDocument false text = some (canon fmt (toJson o.defaults o.embed m)) := by
  unfold write at hw
  simp only at hw
  split at hw
  · simp at hw
  · rename_i hf
    have hf : finite (toJson o.defaults o.embed m) = true := by simpa using hf
    refine ⟨hf, ?_⟩
    split at hw
    · rename_i hg
      obtain ⟨f, p, q, h1, h2, h3, h4⟩ := glb_ok _ _ _ _ hw
      refine ⟨_, _, by rw [docOf, ite_eq_left hg, h1], ?_, by rw [h2]; exact parse_text hfmt _ _ p hf hi⟩
      unfold BinOk
      rw [ite_eq_left hg]
      refine ⟨_, rfl, fun hne => ⟨q, ?_⟩⟩
      rw [h3, ite_eq_left (by simpa using hne), h4 hne]
    · rename_i hg
      injection hw with hw
      subst hw
      refine ⟨none, _, by rw [docOf, ite_eq_right hg], by unfold BinOk; rw [ite_eq_right hg], ?_⟩
      simpa using parse_text hfmt (if o.pretty then 2 else 0) _ 0 hf hi

include hfmt in
/-- **Round trip.** Reading the file that the writer made for `m` gives `m`,
    normalized as described at `norm`. -/
theorem write_read (o : Options) (req : Bool) (files : Files) (m : WModel) (file : GlTF.Bytes)
    (h : Ok fmt o.binary o.embed files m) (hi : fits (toJson o.defaults o.embed m) = true)
    (hw : write fmt o m = some file) :
    readFileBytes o.binary req files file = some (norm fmt o.defaults o.embed m) := by
  obtain ⟨hf, bin, text, h1, h2, h3⟩ := write_doc fmt hfmt o m file hw hi
  unfold readFileBytes
  rw [h1]
  simp only [Option.bind_eq_bind, Option.bind_some, h3]
  exact read_toJson fmt hfmt _ _ _ _ _ _ _ h h2 hf

end

end GlTF.Write
