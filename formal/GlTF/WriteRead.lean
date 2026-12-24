/-
  Reading the tree of each kind of object gives the object back (`nX`: the
  object with its extras and extensions as they read, see `nExt`).

  `OkX` are the conditions under which nothing is lost. Each one says that a
  value which the writer leaves out is the value that the reader puts in, that
  an integer fits the type it is read with, or that a part the format has no
  place for is empty.
-/
import GlTF.WriteObj

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

/-! ### Conditions on members -/

/-- A double left out as equal to its default is the default (not `-0.0`). -/
def NumOk (x d : F64) : Prop := F64.eq x d = true → x = d
/-- A double that is only written if it is positive. -/
def PosOk (x : F64) : Prop := F64.lt F64.zero x = false → x = F64.zero
/-- The writer makes `int64_t` of `uint64_t`. -/
def U64Ok (n : UInt64) : Prop := n.toNat < 2 ^ 63
/-- An index, or -1 for none. -/
def IdxOk (i : Int32) : Prop := -1 ≤ i.toInt
def BoolOk (b : Int32) : Prop := b = 0 ∨ b = 1

macro "look" : tactic => `(tactic|
  simp (decide := true) only [get?_canon_mk, get?_append, get?_same, get?_ne, get?_nil, get?_ext_extras,
    get?_ext_exts, get?_ext_id, get?_ext_ne, Option.or_none, Option.none_or, Option.map_some, Option.map_none,
    canon_i32, canon_u64, canon_string])

macro "split_finite" h:ident : tactic => `(tactic|
  simp only [finite_mk, List.all_append, List.all_cons, List.all_nil, Option.all_some, Bool.and_eq_true, Bool.and_true] at $h:ident)

theorem ite_opt_map {α β : Type} (c : Prop) [Decidable c] (f : α → β) (x : α) :
    (if c then some x else none).map f = if c then some (f x) else none := by split <;> rfl

section
variable (fmt : Binary64 → GlTF.Bytes) (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)

theorem q_dNum (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x) (x d wd) (hd : NumOk x d) (h : (dNum x d wd).all finite = true) :
    rMemb cNum ((dNum x d wd).map (canon fmt)) false d = some x := r_dNum fmt hfmt x d wd hd h
theorem q_positive (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x) (x) (hd : PosOk x) (h : (positive x).all finite = true) :
    rMemb cNum ((positive x).map (canon fmt)) false F64.zero = some x := r_positive fmt hfmt x hd h
theorem q_oIdx (n) (h : IdxOk n) : rMemb cInt ((oIdx n).map (canon fmt)) false (-1) = some n := r_oIdx fmt n h
theorem q_u64 (n) (h : U64Ok n) (r d) : rMemb cU64 (some (u64 n)) r d = some n := r_u64 n h r d
theorem q_dU64 (n) (h : U64Ok n) (wd) : rMemb cU64 ((dU64 n wd).map (canon fmt)) false 0 = some n := r_dU64 fmt n h wd
theorem q_dBool (n) (h : BoolOk n) (wd) : rMemb cBool ((dBool n wd).map (canon fmt)) false 0 = some n := r_dBool fmt n h wd

macro "reads" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) only [int_eq, uint64_eq, double_eq, bool_eq, string_eq, ints_eq, doubles_eq, obj_eq, arr_eq, fixed_eq,
    get?_canon_mk, get?_append, get?_same, get?_ne, get?_nil, get?_ext_extras,
    get?_ext_exts, get?_ext_id, get?_ext_ne, Option.or_none, Option.none_or, Option.map_some, Option.map_none,
    canon_i32, canon_u64, canon_string, r_i32, r_dInt, r_oStr, r_string, r_oInts, r_obj, ifObj,
    q_oIdx, q_u64, q_dU64, q_dBool, Option.bind_eq_bind, Option.bind_some, Option.pure_def, $ls,*])

/-! ### Extensions of a part -/

theorem nExt_empty : nExt fmt {} = {} := rfl

theorem subExt_eq (o : Option Value) (key : String) :
    subExt o key = match o.bind (fun v => rObj (get? v (str key))) with | some v => readExt v | none => {} := rfl

/-- Members that are written if the object has any. -/
theorem ifObj_nonEmpty {α : Type} (v : Value) (d y : α) (g : Value → Option α) (ms) (hv : v = mk ms)
    (h : g (canon fmt v) = some y) (h0 : g (.object []) = some d) :
    ifObj (rObj ((nonEmpty v).map (canon fmt))) d g = some y := by
  subst hv
  cases hc : mk ms with
  | object es =>
    cases es with
    | nil => rw [hc] at h; simp only [canon, canonEntries, h0] at h; simp only [nonEmpty, Option.map_none, rObj, ifObj, h]
    | cons e es => rw [hc] at h; simpa [nonEmpty, canon, rObj, ifObj] using h
  | _ => simp [mk] at hc

/-! ### Texture references -/

def OkTex (t : WTex) : Prop := t.index.toInt < 0 → t = {}
def nTex (t : WTex) : WTex := { t with ext := nExt fmt t.ext }

theorem readTex_ok (t : WTex) (wd : Bool) (o : Value) (key : String)
    (hk : get? o (str key) = (wTex t wd).map (canon fmt)) (h : OkTex t) :
    readTex o key = some (nTex fmt t) := by
  unfold readTex; rw [obj_eq, hk]; unfold wTex
  split
  · rename_i hc; rw [h hc]; rfl
  · have he : ∀ v, v = mk ([("index", some (i32 t.index)), ("texCoord", dInt t.texCoord 0 wd)] ++ extMembers t.ext) →
        readExt (canon fmt v) = nExt fmt t.ext := by
      rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    reads [he _ rfl]; rfl

def OkScaledTex (t : WScaledTex) : Prop := (t.index.toInt < 0 → t = {}) ∧ NumOk t.factor F64.one
def nScaledTex (t : WScaledTex) : WScaledTex := { t with ext := nExt fmt t.ext }

include hfmt in
theorem readScaledTex_ok (t : WScaledTex) (factor : String) (hfac : factor = "scale" ∨ factor = "strength") (wd : Bool)
    (o : Value) (key : String) (hk : get? o (str key) = (wScaledTex t factor wd).map (canon fmt)) (h : OkScaledTex t)
    (hf : (wScaledTex t factor wd).all finite = true) :
    readScaledTex o key factor = some (nScaledTex fmt t) := by
  unfold readScaledTex; rw [obj_eq, hk]; unfold wScaledTex at hf ⊢
  split
  · rename_i hc; rw [h.1 hc]; rfl
  · rename_i hc
    rw [if_neg hc] at hf
    split_finite hf
    have he : ∀ v, v = mk ([("index", some (i32 t.index)), ("texCoord", dInt t.texCoord 0 wd), (factor, dNum t.factor F64.one wd)] ++ extMembers t.ext) →
        readExt (canon fmt v) = nExt fmt t.ext := by
      rintro _ rfl; rcases hfac with rfl | rfl <;> exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    rcases hfac with rfl | rfl <;> (reads [he _ rfl, q_dNum fmt hfmt, h.2, hf]; rfl)

/-! ### Asset -/

def OkAsset (a : WAsset) : Prop := a.version = [] ∨ versionSupported a.version = true
def nAsset (a : WAsset) : WAsset := { a with ext := nExt fmt a.ext }

theorem readAsset_ok (a : WAsset) (h : OkAsset a) : readAsset (canon fmt (wAsset a)) = some (nAsset fmt a) := by
  have he : readExt (canon fmt (wAsset a)) = nExt fmt a.ext := by
    unfold wAsset; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold OkAsset at h
  unfold readAsset FromJson.asset
  rw [he]; unfold wAsset
  reads [if_pos h]; rfl

/-! ### Buffer views, accessors, images, samplers, textures -/

def StrideOk (s : UInt32) : Prop := s = 0 ∨ 4 ≤ s.toNat ∧ s.toNat ≤ 252

theorem stride_ok (s : UInt32) (h : StrideOk s) :
    rMemb cInt ((if s = 0 then none else some (.int s.toNat)).map (canon fmt)) false 0 = some (Int32.ofNat s.toNat) ∧
    ¬ (Int32.ofNat s.toNat ≠ 0 ∧ ((Int32.ofNat s.toNat).toInt < 4 ∨ 252 < (Int32.ofNat s.toNat).toInt)) ∧
    (Int32.ofNat s.toNat).toUInt32 = s := by
  rcases h with rfl | ⟨h1, h2⟩
  · refine ⟨rfl, by decide, by decide⟩
  · have e : (Int32.ofNat s.toNat).toInt = s.toNat := by
      rw [Int32.toInt_ofNat_of_lt (by omega)]
    have hs : s ≠ 0 := by rintro rfl; simp at h1
    refine ⟨?_, by omega, ?_⟩
    · rw [if_neg hs]
      have := cInt_i32 (Int32.ofNat s.toNat)
      rw [i32, e] at this
      exact this
    · apply UInt32.toNat_inj.mp
      rw [Int32.toUInt32_ofNat']; simp

def OkBufferView (b : WBufferView) : Prop :=
  U64Ok b.core.byteOffset ∧ U64Ok b.core.byteLength ∧ StrideOk b.core.byteStride
def nBufferView (b : WBufferView) : WBufferView := { b with ext := nExt fmt b.ext }

theorem readBufferView_ok (wd) (b : WBufferView) (h : OkBufferView b) :
    readBufferView (canon fmt (wBufferView wd b)) = some (nBufferView fmt b) := by
  have he : readExt (canon fmt (wBufferView wd b)) = nExt fmt b.ext := by
    unfold wBufferView; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨s1, s2, s3⟩ := stride_ok fmt b.core.byteStride h.2.2
  unfold readBufferView FromJson.bufferView
  rw [he]; unfold wBufferView
  reads [h.1, h.2.1, s1, if_neg s2, s3]; rfl

def SparseOk (a : WAccessor) : Prop :=
  if a.core.sparse.isSparse = 0 then
    a.core.sparse = {} ∧ a.indicesExt = {} ∧ a.valuesExt = {} ∧ a.sparseExt = {}
  else a.core.sparse.isSparse = 1 ∧ U64Ok a.core.sparse.indices.byteOffset ∧ U64Ok a.core.sparse.values.byteOffset

def OkAccessor (a : WAccessor) : Prop :=
  IdxOk a.core.bufferView ∧ U64Ok a.core.byteOffset ∧ BoolOk a.core.normalized ∧ U64Ok a.core.count ∧
  accessorType (typeName a.core.type) = a.core.type ∧ SparseOk a
def nAccessor (a : WAccessor) : WAccessor :=
  { a with indicesExt := nExt fmt a.indicesExt, valuesExt := nExt fmt a.valuesExt
           sparseExt := nExt fmt a.sparseExt, ext := nExt fmt a.ext }

theorem sparse_ok (wd) (a : WAccessor) (h : SparseOk a) (o : Value)
    (hk : get? o (str "sparse") = (wSparse wd a).map (canon fmt)) :
    FromJson.sparse o = some a.core.sparse ∧ subExt (obj? o "sparse") "indices" = nExt fmt a.indicesExt ∧
    subExt (obj? o "sparse") "values" = nExt fmt a.valuesExt ∧ subExt (some o) "sparse" = nExt fmt a.sparseExt := by
  unfold SparseOk at h
  simp only [FromJson.sparse, subExt_eq, Option.bind_some, obj_eq, hk]
  unfold wSparse
  split at h
  · rename_i h0
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i h0
    obtain ⟨h1, h2, h3⟩ := h
    simp only [if_neg h0]
    have e1 : ∀ v, v = mk ([("bufferView", some (i32 a.core.sparse.indices.bufferView)),
        ("componentType", some (i32 a.core.sparse.indices.componentType)),
        ("byteOffset", dU64 a.core.sparse.indices.byteOffset wd)] ++ extMembers a.indicesExt) →
        readExt (canon fmt v) = nExt fmt a.indicesExt := by
      rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    have e2 : ∀ v, v = mk ([("bufferView", some (i32 a.core.sparse.values.bufferView)),
        ("byteOffset", dU64 a.core.sparse.values.byteOffset wd)] ++ extMembers a.valuesExt) →
        readExt (canon fmt v) = nExt fmt a.valuesExt := by
      rintro _ rfl; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
    refine ⟨?_, ?_, ?_, ?_⟩
    · reads [h2, h3]
      rw [← h1]
    · reads [e1 _ rfl]
    · reads [e2 _ rfl]
    · simp only [Option.map_some, r_obj]
      exact readExt_canon fmt _ _ _ (by look) (by look) (by look)

include hfmt in
theorem readAccessor_ok (wd) (a : WAccessor) (h : OkAccessor a) (hf : finite (wAccessor wd a) = true) :
    readAccessor (canon fmt (wAccessor wd a)) = some (nAccessor fmt a) := by
  have he : readExt (canon fmt (wAccessor wd a)) = nExt fmt a.ext := by
    unfold wAccessor; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := sparse_ok fmt wd a h6 (canon fmt (wAccessor wd a)) (by unfold wAccessor; look)
  unfold readAccessor FromJson.accessor
  rw [he, s1, s2, s3, s4]; unfold wAccessor at hf ⊢
  split_finite hf
  reads [h1, h2, h3, h4, h5, r_oNums fmt hfmt, hf]; rfl

def OkImage (i : WImage) : Prop := IdxOk i.bufferView
def nImage (i : WImage) : WImage := { i with ext := nExt fmt i.ext }

theorem readImage_ok (i : WImage) (h : OkImage i) : readImage (canon fmt (wImage i)) = some (nImage fmt i) := by
  have he : readExt (canon fmt (wImage i)) = nExt fmt i.ext := by
    unfold wImage; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold OkImage at h
  unfold readImage; rw [he]; unfold wImage
  reads [h]; rfl

def OkSampler (s : WSampler) : Prop := IdxOk s.core.minFilter ∧ IdxOk s.core.magFilter
def nSampler (s : WSampler) : WSampler := { s with ext := nExt fmt s.ext }

theorem readSampler_ok (wd) (s : WSampler) (h : OkSampler s) :
    readSampler (canon fmt (wSampler wd s)) = some (nSampler fmt s) := by
  have he : readExt (canon fmt (wSampler wd s)) = nExt fmt s.ext := by
    unfold wSampler; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold readSampler FromJson.sampler; rw [he]; unfold wSampler
  reads [h.1, h.2]; rfl

def OkTexture (t : WTexture) : Prop := IdxOk t.core.sampler ∧ IdxOk t.core.source
def nTexture (t : WTexture) : WTexture := { t with ext := nExt fmt t.ext }

theorem readTexture_ok (t : WTexture) (h : OkTexture t) :
    readTexture (canon fmt (wTexture t)) = some (nTexture fmt t) := by
  have he : readExt (canon fmt (wTexture t)) = nExt fmt t.ext := by
    unfold wTexture; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  unfold readTexture FromJson.texture; rw [he]; unfold wTexture
  reads [h.1, h.2]; rfl

/-! ### Values inside extensions -/

/-- What `es` says about `extensions[name][key]`, where `conv` is the reader. -/
def extRead {α : Type} (es : Entries) (name : String) (d : α) (g : Value → Option α) : Option α :=
  ifObj (extIn fmt es name) d g

/-- An index that is not set, and which the raw extensions do not set either. -/
def ExtIdxOk (i : Int32) (raw : Entries) (name key : String) : Prop :=
  i.toInt < 0 → extRead fmt raw name (-1) (fun e => int e key (-1)) = some i
def ExtIntsOk (l : List Int32) (raw : Entries) (name key : String) : Prop :=
  l = [] → extRead fmt raw name [] (ints · key) = some []

theorem extIdx_set (i : Int32) (raw name key) (h : ExtIdxOk fmt i raw name key) :
    extRead fmt (setExt name key (oIdx i) raw) name (-1) (fun e => int e key (-1)) = some i := by
  unfold oIdx
  split
  · rename_i hc; exact h hc
  · exact (extIn_set fmt name key (i32 i) raw (-1) (fun e => int e key (-1)) (rMemb cInt · false (-1)) (fun o => int_eq o key (-1) false)).trans (cInt_i32 i)

theorem extInts_set (l : List Int32) (raw name key) (h : ExtIntsOk fmt l raw name key) :
    extRead fmt (setExt name key (oInts l) raw) name [] (ints · key) = some l := by
  unfold oInts oList
  split
  · rename_i hc; subst hc; exact h rfl
  · exact (extIn_set fmt name key _ raw [] (ints · key) (rMemb cInts · false []) (fun o => ints_eq o key false)).trans (r_ints_list fmt l _ _)

theorem extRead_ne {α : Type} {name name' key : String} (h : str name' ≠ str name) (v es) (d : α) (g) :
    extRead fmt (setExt name' key v es) name d g = extRead fmt es name d g := by
  unfold extRead; rw [extIn_set_ne fmt h]

/-! ### Materials -/

def OkPbr (p : WPbr) : Prop :=
  FixedOk p.baseColorFactor [F64.one, F64.one, F64.one, F64.one] ∧ NumOk p.metallicFactor F64.one ∧
  NumOk p.roughnessFactor F64.one ∧ OkTex p.baseColorTexture ∧ OkTex p.metallicRoughnessTexture
def nPbr (p : WPbr) : WPbr :=
  { p with baseColorTexture := nTex fmt p.baseColorTexture
           metallicRoughnessTexture := nTex fmt p.metallicRoughnessTexture, ext := nExt fmt p.ext }

include hfmt in
theorem readPbr_ok (wd) (p : WPbr) (h : OkPbr p) (o : Value) (hf : (nonEmpty (wPbr wd p)).all finite = true)
    (hk : get? o (str "pbrMetallicRoughness") = (nonEmpty (wPbr wd p)).map (canon fmt)) :
    readPbr o = some (nPbr fmt p) := by
  have hf' : finite (wPbr wd p) = true := by
    cases hc : wPbr wd p with
    | object es => cases es with
      | nil => rfl
      | cons e es => simpa [hc, nonEmpty] using hf
    | _ => simp [wPbr, mk] at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold readPbr; rw [obj_eq, hk]
  refine ifObj_nonEmpty fmt _ _ _ _ _ rfl ?_ rfl
  have he : readExt (canon fmt (wPbr wd p)) = nExt fmt p.ext := by
    unfold wPbr; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  simp only [he, readTex_ok fmt p.baseColorTexture wd (canon fmt (wPbr wd p)) "baseColorTexture" (by unfold wPbr; look) h4,
    readTex_ok fmt p.metallicRoughnessTexture wd (canon fmt (wPbr wd p)) "metallicRoughnessTexture" (by unfold wPbr; look) h5]
  unfold wPbr at hf' ⊢
  split_finite hf'
  reads [r_dNums fmt hfmt _ _ wd h1 (by simp) hf'.1.1, q_dNum fmt hfmt, h2, h3, hf']; rfl

def OkMaterial (m : WMaterial) : Prop :=
  OkPbr m.pbr ∧ OkScaledTex m.normalTexture ∧ OkScaledTex m.occlusionTexture ∧ OkTex m.emissiveTexture ∧
  FixedOk m.emissiveFactor [F64.zero, F64.zero, F64.zero] ∧ m.alphaMode ≠ [] ∧ NumOk m.alphaCutoff F64.half ∧
  BoolOk m.doubleSided ∧ ExtIntsOk fmt m.lods (rawExts m.ext) "MSFT_lod" "ids"
def nMaterial (m : WMaterial) : WMaterial :=
  { m with pbr := nPbr fmt m.pbr, normalTexture := nScaledTex fmt m.normalTexture
           occlusionTexture := nScaledTex fmt m.occlusionTexture, emissiveTexture := nTex fmt m.emissiveTexture
           ext := nExt fmt m.ext (setLods m.lods) }

theorem alphaMode_ok (s : GlTF.Bytes) (h : s ≠ []) :
    ∃ t, rMemb toString? ((if s = str "OPAQUE" then none else oStr s).map (canon fmt)) false [] = some t ∧
      orDefault t (str "OPAQUE") = s := by
  split
  · rename_i hc; exact ⟨[], rfl, by rw [hc]; rfl⟩
  · exact ⟨s, r_oStr fmt s, by simp [orDefault, h]⟩

include hfmt in
theorem readMaterial_ok (wd) (m : WMaterial) (h : OkMaterial fmt m) (hf : finite (wMaterial wd m) = true) :
    readMaterial (canon fmt (wMaterial wd m)) = some (nMaterial fmt m) := by
  have he : readExt (canon fmt (wMaterial wd m)) = nExt fmt m.ext (setLods m.lods) := by
    unfold wMaterial; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have hl : FromJson.lods (canon fmt (wMaterial wd m)) = some m.lods := by
    unfold FromJson.lods
    rw [ext?_eq, readEntries_canon fmt _ m.ext (setLods m.lods) (by unfold wMaterial; look)]
    exact extInts_set fmt m.lods _ _ _ h.2.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := h
  have hf' := hf
  unfold wMaterial at hf'
  split_finite hf'
  obtain ⟨t, t1, t2⟩ := alphaMode_ok fmt m.alphaMode h6
  unfold readMaterial
  rw [he, hl, readPbr_ok fmt hfmt wd m.pbr h1 _ hf'.1.2.1 (by unfold wMaterial; look),
    readScaledTex_ok fmt hfmt m.normalTexture "scale" (Or.inl rfl) wd _ _ (by unfold wMaterial; look) h2 hf'.1.2.2.1,
    readScaledTex_ok fmt hfmt m.occlusionTexture "strength" (Or.inr rfl) wd _ _ (by unfold wMaterial; look) h3 hf'.1.2.2.2.1,
    readTex_ok fmt m.emissiveTexture wd _ _ (by unfold wMaterial; look) h4]
  unfold wMaterial
  reads [r_dNums fmt hfmt _ _ wd h5 (by simp) hf'.1.2.2.2.2.2.1, q_dNum fmt hfmt, h7, h8, hf', t1, t2]; rfl

/-! ### Meshes -/

/-- Attribute names are different from each other. -/
def AttrsOk (l : List (GlTF.Bytes × Int32)) : Prop := (l.map (·.1)).Nodup

theorem setKey_new (k v) : ∀ es : Entries, k ∉ es.map (·.1) → setKey k v es = es ++ [(k, v)]
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [setKey, if_neg (fun he => h.1 he.symm), setKey_new k v es h.2]; rfl

theorem wAttrs_fold : ∀ (l : List (GlTF.Bytes × Int32)) (es : Entries), (es.map (·.1) ++ l.map (·.1)).Nodup →
    l.foldl (fun es a => setKey a.1 (i32 a.2) es) es = es ++ l.map fun a => (a.1, i32 a.2)
  | [], es, _ => by simp
  | a :: l, es, h => by
    have hn : a.1 ∉ es.map (·.1) := by
      intro hm
      exact (List.nodup_append.mp h).2.2 _ hm _ (by simp) rfl
    rw [List.foldl_cons, setKey_new _ _ _ hn, wAttrs_fold l _ (by simpa using h)]; simp

theorem attributes_ok (l : List (GlTF.Bytes × Int32)) (h : AttrsOk l) :
    attributes (canon fmt (wAttrs l)) = some l := by
  have e : canon fmt (wAttrs l) = .object (l.map fun a => (a.1, i32 a.2)) := by
    unfold wAttrs; rw [wAttrs_fold l [] (by simpa [AttrsOk] using h)]
    simp [canon, canonEntries_eq, Function.comp_def, canon_i32]
  rw [e]
  have := mapM_some (fun e : GlTF.Bytes × Value => (toInt32? e.2).map fun n => (e.1, Int32.ofInt n))
    (fun a : GlTF.Bytes × Int32 => (a.1, i32 a.2)) id l (fun x _ => by
      have := cInt_i32 x.2
      unfold cInt at this
      cases hc : toInt32? (i32 x.2) with
      | none => rw [hc] at this; simp at this
      | some n => rw [hc] at this; simp at this; simp [hc, this])
  simpa [attributes] using this

def OkPrimitive (p : WPrimitive) : Prop :=
  IdxOk p.core.indices ∧ IdxOk p.core.material ∧ AttrsOk p.core.attributes ∧ ∀ t ∈ p.core.targets, AttrsOk t
def nPrimitive (p : WPrimitive) : WPrimitive := { p with ext := nExt fmt p.ext }

theorem readPrimitive_ok (wd) (p : WPrimitive) (h : OkPrimitive p) :
    readPrimitive (canon fmt (wPrimitive wd p)) = some (nPrimitive fmt p) := by
  have he : readExt (canon fmt (wPrimitive wd p)) = nExt fmt p.ext := by
    unfold wPrimitive; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : ifObj (rObj ((if p.core.attributes = [] then none else some (wAttrs p.core.attributes)).map (canon fmt))) [] attributes =
      some p.core.attributes := by
    split
    · rename_i hc; rw [hc]; rfl
    · exact attributes_ok fmt _ h3
  have ht : (p.core.targets.map fun x => canon fmt (wAttrs x)).mapM attributes = some p.core.targets := by
    have := mapM_some attributes (fun x => canon fmt (wAttrs x)) id p.core.targets fun x hx => attributes_ok fmt x (h4 x hx)
    simpa using this
  unfold readPrimitive FromJson.primitive; rw [he]
  simp only [obj_eq, arr_eq]
  unfold wPrimitive
  simp (decide := true) only [int_eq, get?_canon_mk, get?_append, get?_same, get?_ne, get?_nil, get?_ext_ne, Option.or_none, r_arr,
    r_dInt, q_oIdx, h1, h2, ha, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

def OkMesh (m : WMesh) : Prop := ∀ p ∈ m.primitives, OkPrimitive p
def nMesh (m : WMesh) : WMesh := { m with primitives := m.primitives.map (nPrimitive fmt), ext := nExt fmt m.ext }

include hfmt in
theorem readMesh_ok (wd) (m : WMesh) (h : OkMesh m) (hf : finite (wMesh wd m) = true) :
    readMesh (canon fmt (wMesh wd m)) = some (nMesh fmt m) := by
  have he : readExt (canon fmt (wMesh wd m)) = nExt fmt m.ext := by
    unfold wMesh; exact readExt_canon fmt _ _ _ (by look) (by look) (by look)
  have hp := mapM_some readPrimitive (fun x => canon fmt (wPrimitive wd x)) (nPrimitive fmt) m.primitives
    fun x hx => readPrimitive_ok fmt wd x (h x hx)
  unfold readMesh; rw [he]; unfold wMesh at hf ⊢
  split_finite hf
  reads [r_arr, hp, r_oNums fmt hfmt, hf]; rfl

end

end GlTF.Write
