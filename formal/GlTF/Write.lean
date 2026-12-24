/-
  Specification of the writer (`tg3_write_to_memory`): the JSON tree of a
  model, its text, and the GLB container around it.

  `Model` keeps only what a validation rule reads. The structures here have
  every member that the C structs have, so that reading what was written can be
  compared with all of the model. `readDoc` is the reader for them; its core
  is `FromJson.fromJson` (`WriteRead.lean`).

  `toJson` follows `tg3__serialize_*` member by member, in the same order.
  `wd` is the option `serialize_defaults`, `embed` is `embed_buffers`.
-/
import GlTF.FromJsonModel
import GlTF.Glb

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

abbrev Entries := List (GlTF.Bytes × Value)

/-! ## The full model -/

/-- `tg3_extras_ext` -/
structure Ext where
  extras : Option Value := none
  exts : Entries := []
  id : GlTF.Bytes := []

structure WTex where
  index : Int32 := -1
  texCoord : Int32 := 0
  ext : Ext := {}

structure WScaledTex where
  index : Int32 := -1
  texCoord : Int32 := 0
  /-- `scale` or `strength` -/
  factor : F64 := F64.one
  ext : Ext := {}

structure WAsset where
  version : GlTF.Bytes := []
  generator : GlTF.Bytes := []
  minVersion : GlTF.Bytes := []
  copyright : GlTF.Bytes := []
  ext : Ext := {}

structure WBuffer where
  name : GlTF.Bytes := []
  uri : GlTF.Bytes := []
  core : Buffer := {}
  ext : Ext := {}

structure WBufferView where
  name : GlTF.Bytes := []
  core : BufferView
  ext : Ext := {}

structure WAccessor where
  name : GlTF.Bytes := []
  core : Accessor
  indicesExt : Ext := {}
  valuesExt : Ext := {}
  sparseExt : Ext := {}
  ext : Ext := {}

structure WImage where
  name : GlTF.Bytes := []
  uri : GlTF.Bytes := []
  mimeType : GlTF.Bytes := []
  bufferView : Int32 := -1
  ext : Ext := {}

structure WSampler where
  name : GlTF.Bytes := []
  core : Sampler := {}
  ext : Ext := {}

structure WTexture where
  name : GlTF.Bytes := []
  core : Texture := {}
  ext : Ext := {}

structure WPbr where
  baseColorFactor : List F64 := [F64.one, F64.one, F64.one, F64.one]
  metallicFactor : F64 := F64.one
  roughnessFactor : F64 := F64.one
  baseColorTexture : WTex := {}
  metallicRoughnessTexture : WTex := {}
  ext : Ext := {}

structure WMaterial where
  name : GlTF.Bytes := []
  pbr : WPbr := {}
  normalTexture : WScaledTex := {}
  occlusionTexture : WScaledTex := {}
  emissiveTexture : WTex := {}
  emissiveFactor : List F64 := [F64.zero, F64.zero, F64.zero]
  alphaMode : GlTF.Bytes := str "OPAQUE"
  alphaCutoff : F64 := F64.half
  doubleSided : Int32 := 0
  lods : List Int32 := []
  ext : Ext := {}

structure WPrimitive where
  core : Primitive := {}
  ext : Ext := {}

structure WMesh where
  name : GlTF.Bytes := []
  primitives : List WPrimitive := []
  weights : List F64 := []
  ext : Ext := {}

structure WNode where
  name : GlTF.Bytes := []
  core : Node := {}
  /-- `none` if `has_matrix` is 0 -/
  matrix : Option (List F64) := none
  translation : List F64 := [F64.zero, F64.zero, F64.zero]
  rotation : List F64 := [F64.zero, F64.zero, F64.zero, F64.one]
  scale : List F64 := [F64.one, F64.one, F64.one]
  weights : List F64 := []
  ext : Ext := {}

structure WSkin where
  name : GlTF.Bytes := []
  core : Skin := {}
  ext : Ext := {}

structure WChannel where
  core : AnimationChannel
  targetExt : Ext := {}
  ext : Ext := {}

structure WAnimSampler where
  core : AnimationSampler
  ext : Ext := {}

structure WAnimation where
  name : GlTF.Bytes := []
  channels : List WChannel := []
  samplers : List WAnimSampler := []
  ext : Ext := {}

structure WCamera where
  name : GlTF.Bytes := []
  core : Camera := {}
  /-- of the projection named by `type` -/
  projExt : Ext := {}
  ext : Ext := {}

structure WScene where
  name : GlTF.Bytes := []
  core : Scene := {}
  ext : Ext := {}

/-- The default of `outerConeAngle`, 0.7853981634. -/
def quarterPi : F64 := ⟨0x3FE921FB544486E0⟩

structure WSpot where
  innerConeAngle : F64 := F64.zero
  outerConeAngle : F64 := quarterPi
  ext : Ext := {}

structure WLight where
  name : GlTF.Bytes := []
  type : GlTF.Bytes := []
  intensity : F64 := F64.one
  range : F64 := F64.zero
  color : List F64 := [F64.one, F64.one, F64.one]
  spot : WSpot := {}
  ext : Ext := {}

structure WAudioSource where
  name : GlTF.Bytes := []
  uri : GlTF.Bytes := []
  bufferView : Int32 := -1
  mimeType : GlTF.Bytes := []
  ext : Ext := {}

/-- 6.283185307179586 -/
def twoPi : F64 := ⟨0x401921FB54442D18⟩
def hundred : F64 := ⟨0x4059000000000000⟩

structure WPositional where
  coneInnerAngle : F64 := twoPi
  coneOuterAngle : F64 := twoPi
  coneOuterGain : F64 := F64.zero
  maxDistance : F64 := hundred
  refDistance : F64 := F64.one
  rolloffFactor : F64 := F64.one
  ext : Ext := {}

structure WAudioEmitter where
  name : GlTF.Bytes := []
  gain : F64 := F64.one
  loop : Int32 := 0
  playing : Int32 := 0
  type : GlTF.Bytes := []
  distanceModel : GlTF.Bytes := []
  source : Int32 := -1
  positional : WPositional := {}
  ext : Ext := {}

structure WFile where
  uri : GlTF.Bytes := []
  mimeType : GlTF.Bytes := []
  ext : Ext := {}

structure WModel where
  asset : WAsset := {}
  defaultScene : Int32 := -1
  extensionsUsed : List GlTF.Bytes := []
  extensionsRequired : List GlTF.Bytes := []
  thumbnails : List Int32 := []
  buffers : List WBuffer := []
  bufferViews : List WBufferView := []
  accessors : List WAccessor := []
  meshes : List WMesh := []
  nodes : List WNode := []
  materials : List WMaterial := []
  textures : List WTexture := []
  samplers : List WSampler := []
  images : List WImage := []
  skins : List WSkin := []
  animations : List WAnimation := []
  cameras : List WCamera := []
  scenes : List WScene := []
  files : List WFile := []
  lights : List WLight := []
  audioSources : List WAudioSource := []
  audioEmitters : List WAudioEmitter := []
  ext : Ext := {}

/-! ## Reading all members -/

def readEntries (o : Value) (key : String) : Entries :=
  match get? o (str key) with
  | some (.object es) => es
  | _ => []

def readExt (o : Value) : Ext where
  extras := get? o (str "extras")
  exts := readEntries o "extensions"
  id := ((get? o (str "id")).bind toString?).getD []

def readTex (o : Value) (key : String) : Option WTex :=
  ifObj (obj? o key) {} fun t => do
    return { index := ← int t "index" (-1), texCoord := ← int t "texCoord" 0, ext := readExt t }

def readScaledTex (o : Value) (key factor : String) : Option WScaledTex :=
  ifObj (obj? o key) {} fun t => do
    return { index := ← int t "index" (-1), texCoord := ← int t "texCoord" 0
             factor := ← double t factor F64.one, ext := readExt t }

def readAsset (o : Value) : Option WAsset := do
  let version ← FromJson.asset o
  return { version, generator := ← string o "generator", minVersion := ← string o "minVersion"
           copyright := ← string o "copyright", ext := readExt o }

def readBuffer (bin : Bin) (file : GlTF.Bytes → Option GlTF.Bytes) (idx : Nat) (o : Value) :
    Option WBuffer := do
  return { name := ← string o "name", uri := ← string o "uri"
           core := ← FromJson.buffer bin file idx o, ext := readExt o }

def readBufferView (o : Value) : Option WBufferView := do
  return { name := ← string o "name", core := ← FromJson.bufferView o, ext := readExt o }

/-- `extras`, `extensions` and `id` of a member that is an object. -/
def subExt (o : Option Value) (key : String) : Ext :=
  match o.bind (obj? · key) with
  | some v => readExt v
  | none => {}

def readAccessor (o : Value) : Option WAccessor := do
  return { name := ← string o "name", core := ← FromJson.accessor o
           indicesExt := subExt (obj? o "sparse") "indices"
           valuesExt := subExt (obj? o "sparse") "values"
           sparseExt := subExt (some o) "sparse", ext := readExt o }

def readImage (o : Value) : Option WImage := do
  return { name := ← string o "name", uri := ← string o "uri", mimeType := ← string o "mimeType"
           bufferView := ← int o "bufferView" (-1), ext := readExt o }

def readSampler (o : Value) : Option WSampler := do
  return { name := ← string o "name", core := ← FromJson.sampler o, ext := readExt o }

def readTexture (o : Value) : Option WTexture := do
  return { name := ← string o "name", core := ← FromJson.texture o, ext := readExt o }

def readPbr (o : Value) : Option WPbr :=
  ifObj (obj? o "pbrMetallicRoughness") {} fun p => do
    return { baseColorFactor := fixed p "baseColorFactor" [F64.one, F64.one, F64.one, F64.one]
             metallicFactor := ← double p "metallicFactor" F64.one
             roughnessFactor := ← double p "roughnessFactor" F64.one
             baseColorTexture := ← readTex p "baseColorTexture"
             metallicRoughnessTexture := ← readTex p "metallicRoughnessTexture"
             ext := readExt p }

def readMaterial (o : Value) : Option WMaterial := do
  return { name := ← string o "name", pbr := ← readPbr o
           normalTexture := ← readScaledTex o "normalTexture" "scale"
           occlusionTexture := ← readScaledTex o "occlusionTexture" "strength"
           emissiveTexture := ← readTex o "emissiveTexture"
           emissiveFactor := fixed o "emissiveFactor" [F64.zero, F64.zero, F64.zero]
           alphaMode := orDefault (← string o "alphaMode") (str "OPAQUE")
           alphaCutoff := ← double o "alphaCutoff" F64.half
           doubleSided := ← bool o "doubleSided"
           lods := ← FromJson.lods o, ext := readExt o }

def readPrimitive (o : Value) : Option WPrimitive := do
  return { core := ← FromJson.primitive o, ext := readExt o }

def readMesh (o : Value) : Option WMesh := do
  return { name := ← string o "name", primitives := ← (arr o "primitives").mapM readPrimitive
           weights := ← doubles o "weights", ext := readExt o }

def identity : List F64 :=
  [F64.one, F64.zero, F64.zero, F64.zero, F64.zero, F64.one, F64.zero, F64.zero,
   F64.zero, F64.zero, F64.one, F64.zero, F64.zero, F64.zero, F64.zero, F64.one]

def readNode (o : Value) : Option WNode := do
  return { name := ← string o "name", core := ← FromJson.node o
           matrix := (get? o (str "matrix")).map fun _ => fixed o "matrix" identity
           translation := fixed o "translation" [F64.zero, F64.zero, F64.zero]
           rotation := fixed o "rotation" [F64.zero, F64.zero, F64.zero, F64.one]
           scale := fixed o "scale" [F64.one, F64.one, F64.one]
           weights := ← doubles o "weights", ext := readExt o }

def readSkin (o : Value) : Option WSkin := do
  return { name := ← string o "name", core := ← FromJson.skin o, ext := readExt o }

def readChannel (o : Value) : Option WChannel := do
  return { core := ← animationChannel o, targetExt := subExt (some o) "target", ext := readExt o }

def readAnimSampler (o : Value) : Option WAnimSampler := do
  return { core := ← animationSampler o, ext := readExt o }

def readAnimation (o : Value) : Option WAnimation := do
  return { name := ← string o "name", channels := ← (arr o "channels").mapM readChannel
           samplers := ← (arr o "samplers").mapM readAnimSampler, ext := readExt o }

def readCamera (o : Value) : Option WCamera := do
  let core ← FromJson.camera o
  return { name := ← string o "name", core
           projExt := if core.type = str "perspective" then subExt (some o) "perspective"
             else if core.type = str "orthographic" then subExt (some o) "orthographic" else {}
           ext := readExt o }

def readScene (o : Value) : Option WScene := do
  return { name := ← string o "name", core := ← FromJson.scene o, ext := readExt o }

def readLight (o : Value) : Option WLight := do
  return { name := ← string o "name", type := ← string o "type" true
           intensity := ← double o "intensity" F64.one, range := ← double o "range" F64.zero
           color := fixed o "color" [F64.one, F64.one, F64.one]
           spot := ← ifObj (obj? o "spot") {} fun s => do
             return { innerConeAngle := ← double s "innerConeAngle" F64.zero
                      outerConeAngle := ← double s "outerConeAngle" quarterPi, ext := readExt s }
           ext := readExt o }

def readAudioSource (o : Value) : Option WAudioSource := do
  return { name := ← string o "name", uri := ← string o "uri", bufferView := ← int o "bufferView" (-1)
           mimeType := ← string o "mimeType", ext := readExt o }

def readAudioEmitter (o : Value) : Option WAudioEmitter := do
  return { name := ← string o "name", gain := ← double o "gain" F64.one, loop := ← bool o "loop"
           playing := ← bool o "playing", type := ← string o "type"
           distanceModel := ← string o "distanceModel", source := ← int o "source" (-1)
           positional := ← ifObj (obj? o "positional") {} fun p => do
             return { coneInnerAngle := ← double p "coneInnerAngle" twoPi
                      coneOuterAngle := ← double p "coneOuterAngle" twoPi
                      coneOuterGain := ← double p "coneOuterGain" F64.zero
                      maxDistance := ← double p "maxDistance" hundred
                      refDistance := ← double p "refDistance" F64.one
                      rolloffFactor := ← double p "rolloffFactor" F64.one, ext := readExt p }
           ext := readExt o }

def readFile (o : Value) : Option WFile := do
  return { uri := ← string o "uri", mimeType := ← string o "mimeType", ext := readExt o }

/-- The full model of a document. -/
def readDoc (bin : Bin) (files : Files) (requireAsset : Bool) (doc : Value) : Option WModel := do
  let asset ← match obj? doc "asset" with
    | some a => readAsset a
    | none => if requireAsset then none else some {}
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

/-! ## The JSON tree -/

/-- `tg3json_object_set_take_n`: replaces the first member with this name, or
    appends one. -/
def setKey (k : GlTF.Bytes) (v : Value) : Entries → Entries
  | [] => [(k, v)]
  | e :: es => if e.1 = k then (k, v) :: es else e :: setKey k v es

mutual
/-- `tg3__value_to_json` on a value that was read: of members with the same
    name, the last one is kept, in the place of the first. -/
def dedup : Value → Value
  | .array vs => .array (dedupList vs)
  | .object es => .object (dedupEntries [] es)
  | v => v
def dedupList : List Value → List Value
  | [] => []
  | v :: vs => dedup v :: dedupList vs
def dedupEntries : Entries → Entries → Entries
  | acc, [] => acc
  | acc, (k, v) :: es => dedupEntries (setKey k (dedup v) acc) es
end

/-- An object with the members that are given. -/
def mk (ms : List (String × Option Value)) : Value :=
  .object (ms.filterMap fun m => m.2.map fun v => (str m.1, v))

def num (x : F64) : Value := .real (Binary64.ofBits x.bits.toNat)
def i32 (n : Int32) : Value := .int n.toInt
/-- `(int64_t)` of a `uint64_t`. -/
def u64 (n : UInt64) : Value := .int n.toInt64.toInt

def oStr (s : GlTF.Bytes) : Option Value := if s = [] then none else some (.string s)
def oIdx (i : Int32) : Option Value := if i.toInt < 0 then none else some (i32 i)
def dInt (n d : Int32) (wd : Bool) : Option Value := if n = d ∧ wd = false then none else some (i32 n)
def dU64 (n : UInt64) (wd : Bool) : Option Value := if n = 0 ∧ wd = false then none else some (u64 n)
def dBool (n : Int32) (wd : Bool) : Option Value :=
  if n = 0 ∧ wd = false then none else some (.bool (decide (n ≠ 0)))
def dNum (x d : F64) (wd : Bool) : Option Value :=
  if F64.eq x d = true ∧ wd = false then none else some (num x)
def oList {α : Type} (f : α → Value) (l : List α) : Option Value :=
  if l = [] then none else some (.array (l.map f))
def oInts (l : List Int32) : Option Value := oList i32 l
/-- Array of strings. An empty one, which the reader stores without data, is
    left out. -/
def oStrs (l : List GlTF.Bytes) : Option Value :=
  if l = [] then none else some (.array ((l.filter (· ≠ [])).map .string))
def oNums (l : List F64) : Option Value := oList num l
/-- Fixed-size array, left out if every element equals its default. -/
def dNums (l d : List F64) (wd : Bool) : Option Value :=
  if ((l.zip d).all fun p => F64.eq p.1 p.2) = true ∧ wd = false then none else oNums l

/-- The members of the object `extensions[name]`; empty if there is none. -/
def extEntries (es : Entries) (name : String) : Entries :=
  match get? (.object es) (str name) with
  | some (.object inner) => inner
  | _ => []

/-- `extensions[name][key] = v`, if there is a value. -/
def setExt (name key : String) (v : Option Value) (es : Entries) : Entries :=
  match v with
  | none => es
  | some v => setKey (str name) (.object (setKey (str key) v (extEntries es name))) es

/-- `extensions[name][key] = v`, unless the member is there already. -/
def addExt (name key : String) (v : Option Value) (es : Entries) : Entries :=
  match v with
  | none => es
  | some v =>
    let inner := extEntries es name
    setKey (str name) (.object (if (get? (.object inner) (str key)).isSome then inner
      else setKey (str key) v inner)) es

/-- The raw extensions as they are written. -/
def rawExts (e : Ext) : Entries := dedupEntries [] e.exts

/-- `tg3__serialize_extras_ext`, and then `f` on the extensions. An
    `extensions` member that only `f` makes comes last. -/
def extMembers (e : Ext) (f : Entries → Entries := id) : List (String × Option Value) :=
  let es := f (rawExts e)
  [("extras", e.extras.map dedup),
   ("extensions", if e.exts = [] then none else some (.object es)),
   ("id", oStr e.id),
   ("extensions", if e.exts = [] ∧ es ≠ [] then some (.object es) else none)]

def wTex (t : WTex) (wd : Bool) : Option Value :=
  if t.index.toInt < 0 then none else
    some (mk ([("index", some (i32 t.index)), ("texCoord", dInt t.texCoord 0 wd)] ++ extMembers t.ext))

def wScaledTex (t : WScaledTex) (factor : String) (wd : Bool) : Option Value :=
  if t.index.toInt < 0 then none else
    some (mk ([("index", some (i32 t.index)), ("texCoord", dInt t.texCoord 0 wd),
      (factor, dNum t.factor F64.one wd)] ++ extMembers t.ext))

def wAsset (a : WAsset) : Value :=
  mk ([("version", oStr a.version), ("generator", oStr a.generator),
    ("minVersion", oStr a.minVersion), ("copyright", oStr a.copyright)] ++ extMembers a.ext)

/-! ### Base64 -/

def b64Char (n : Nat) : UInt8 :=
  if n < 26 then (65 + n).toUInt8 else if n < 52 then (97 + (n - 26)).toUInt8
  else if n < 62 then (48 + (n - 52)).toUInt8 else if n = 62 then 43 else 47

/-- `tg3__b64_encode` -/
def b64Encode : GlTF.Bytes → GlTF.Bytes
  | [] => []
  | [a] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16), 0x3d, 0x3d]
  | [a, b] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16 + b.toNat / 16),
      b64Char (b.toNat % 16 * 4), 0x3d]
  | a :: b :: c :: r =>
    b64Char (a.toNat / 4) :: b64Char (a.toNat % 4 * 16 + b.toNat / 16) ::
      b64Char (b.toNat % 16 * 4 + c.toNat / 64) :: b64Char (c.toNat % 64) :: b64Encode r

def embedPrefix : GlTF.Bytes := str "data:application/octet-stream;base64,"

/-- The bytes of a buffer that the writer has. Borrowed data is in the memory
    of the caller, which this specification does not model. -/
def bufBytes (b : WBuffer) : GlTF.Bytes :=
  match b.core.data with
  | .bytes bs => bs
  | .borrowed _ _ => []

/-- The URI that is written. -/
def bufUri (b : WBuffer) (embed : Bool) : GlTF.Bytes :=
  if b.uri = [] ∧ embed = true ∧ bufBytes b ≠ [] then embedPrefix ++ b64Encode (bufBytes b) else b.uri

def wBuffer (embed : Bool) (b : WBuffer) : Value :=
  mk ([("name", oStr b.name),
    ("byteLength", some (u64 (if b.core.byteLength = 0 then b.core.dataCount else b.core.byteLength))),
    ("uri", oStr (bufUri b embed))] ++ extMembers b.ext)

/-! ### Objects -/

def wBufferView (wd : Bool) (b : WBufferView) : Value :=
  mk ([("name", oStr b.name), ("buffer", some (i32 b.core.buffer)),
    ("byteLength", some (u64 b.core.byteLength)), ("byteOffset", dU64 b.core.byteOffset wd),
    ("byteStride", if b.core.byteStride = 0 then none else some (.int b.core.byteStride.toNat)),
    ("target", dInt b.core.target 0 wd)] ++ extMembers b.ext)

def typeName (t : Int32) : GlTF.Bytes :=
  if t = AT.scalar then str "SCALAR" else if t = AT.vec2 then str "VEC2"
  else if t = AT.vec3 then str "VEC3" else if t = AT.vec4 then str "VEC4"
  else if t = AT.mat2 then str "MAT2" else if t = AT.mat3 then str "MAT3"
  else if t = AT.mat4 then str "MAT4" else []

def wSparse (wd : Bool) (a : WAccessor) : Option Value :=
  let s := a.core.sparse
  if s.isSparse = 0 then none else some (mk ([("count", some (i32 s.count)),
    ("indices", some (mk ([("bufferView", some (i32 s.indices.bufferView)),
      ("componentType", some (i32 s.indices.componentType)),
      ("byteOffset", dU64 s.indices.byteOffset wd)] ++ extMembers a.indicesExt))),
    ("values", some (mk ([("bufferView", some (i32 s.values.bufferView)),
      ("byteOffset", dU64 s.values.byteOffset wd)] ++ extMembers a.valuesExt)))] ++
    extMembers a.sparseExt))

def wAccessor (wd : Bool) (a : WAccessor) : Value :=
  mk ([("name", oStr a.name), ("byteOffset", dU64 a.core.byteOffset wd),
    ("componentType", some (i32 a.core.componentType)), ("count", some (u64 a.core.count)),
    ("type", some (.string (typeName a.core.type))), ("normalized", dBool a.core.normalized wd),
    ("min", oNums a.core.minValues), ("max", oNums a.core.maxValues),
    ("bufferView", oIdx a.core.bufferView), ("sparse", wSparse wd a)] ++ extMembers a.ext)

def wImage (i : WImage) : Value :=
  mk ([("name", oStr i.name), ("uri", oStr i.uri), ("mimeType", oStr i.mimeType)] ++
    extMembers i.ext ++ [("bufferView", oIdx i.bufferView)])

def wSampler (wd : Bool) (s : WSampler) : Value :=
  mk ([("name", oStr s.name), ("wrapS", dInt s.core.wrapS 10497 wd),
    ("wrapT", dInt s.core.wrapT 10497 wd)] ++ extMembers s.ext ++
    [("minFilter", oIdx s.core.minFilter), ("magFilter", oIdx s.core.magFilter)])

def wTexture (t : WTexture) : Value :=
  mk ([("name", oStr t.name)] ++ extMembers t.ext ++
    [("sampler", oIdx t.core.sampler), ("source", oIdx t.core.source)])

/-- An object that is left out if it has no members. -/
def nonEmpty : Value → Option Value
  | .object [] => none
  | v => some v

def wPbr (wd : Bool) (p : WPbr) : Value :=
  mk ([("baseColorFactor", dNums p.baseColorFactor [F64.one, F64.one, F64.one, F64.one] wd),
    ("metallicFactor", dNum p.metallicFactor F64.one wd),
    ("roughnessFactor", dNum p.roughnessFactor F64.one wd),
    ("baseColorTexture", wTex p.baseColorTexture wd),
    ("metallicRoughnessTexture", wTex p.metallicRoughnessTexture wd)] ++ extMembers p.ext)

def setLods (l : List Int32) : Entries → Entries := setExt "MSFT_lod" "ids" (oInts l)

def wMaterial (wd : Bool) (m : WMaterial) : Value :=
  mk ([("name", oStr m.name), ("pbrMetallicRoughness", nonEmpty (wPbr wd m.pbr)),
    ("normalTexture", wScaledTex m.normalTexture "scale" wd),
    ("occlusionTexture", wScaledTex m.occlusionTexture "strength" wd),
    ("emissiveTexture", wTex m.emissiveTexture wd),
    ("emissiveFactor", dNums m.emissiveFactor [F64.zero, F64.zero, F64.zero] wd),
    ("alphaMode", if m.alphaMode = str "OPAQUE" then none else oStr m.alphaMode),
    ("alphaCutoff", dNum m.alphaCutoff F64.half wd), ("doubleSided", dBool m.doubleSided wd)] ++
    extMembers m.ext (setLods m.lods))

/-- An attribute map; of attributes with the same name the last one is kept. -/
def wAttrs (l : List (GlTF.Bytes × Int32)) : Value :=
  .object (l.foldl (fun es a => setKey a.1 (i32 a.2) es) [])

def wPrimitive (wd : Bool) (p : WPrimitive) : Value :=
  mk ([("attributes", if p.core.attributes = [] then none else some (wAttrs p.core.attributes)),
    ("indices", oIdx p.core.indices), ("material", oIdx p.core.material),
    ("mode", dInt p.core.mode 4 wd), ("targets", oList wAttrs p.core.targets)] ++ extMembers p.ext)

def wMesh (wd : Bool) (m : WMesh) : Value :=
  mk ([("name", oStr m.name), ("primitives", oList (wPrimitive wd) m.primitives),
    ("weights", oNums m.weights)] ++ extMembers m.ext)

def nodeExts (n : Node) (es : Entries) : Entries :=
  setLods n.lods (setExt "KHR_audio" "emitter" (oIdx n.emitter)
    (setExt "KHR_lights_punctual" "light" (oIdx n.light) es))

def trs (n : WNode) (v : Option Value) : Option Value := if n.matrix.isSome then none else v

def wNode (wd : Bool) (n : WNode) : Value :=
  mk ([("name", oStr n.name), ("children", oInts n.core.children), ("camera", oIdx n.core.camera),
    ("skin", oIdx n.core.skin), ("mesh", oIdx n.core.mesh), ("matrix", n.matrix.bind oNums),
    ("translation", trs n (dNums n.translation [F64.zero, F64.zero, F64.zero] wd)),
    ("rotation", trs n (dNums n.rotation [F64.zero, F64.zero, F64.zero, F64.one] wd)),
    ("scale", trs n (dNums n.scale [F64.one, F64.one, F64.one] wd)),
    ("weights", oNums n.weights)] ++ extMembers n.ext (nodeExts n.core))

def wSkin (s : WSkin) : Value :=
  mk ([("name", oStr s.name), ("joints", some (.array (s.core.joints.map i32)))] ++ extMembers s.ext ++
    [("inverseBindMatrices", oIdx s.core.inverseBindMatrices), ("skeleton", oIdx s.core.skeleton)])

def wChannel (c : WChannel) : Value :=
  mk ([("sampler", some (i32 c.core.sampler)),
    ("target", some (mk ([("node", oIdx c.core.targetNode), ("path", some (.string c.core.path))] ++
      extMembers c.targetExt)))] ++ extMembers c.ext)

def wAnimSampler (s : WAnimSampler) : Value :=
  mk ([("input", some (i32 s.core.input)), ("output", some (i32 s.core.output)),
    ("interpolation", oStr s.core.interpolation)] ++ extMembers s.ext)

def wAnimation (a : WAnimation) : Value :=
  mk ([("name", oStr a.name), ("channels", oList wChannel a.channels),
    ("samplers", oList wAnimSampler a.samplers)] ++ extMembers a.ext)

def positive (x : F64) : Option Value := if F64.lt F64.zero x = true then some (num x) else none

def wCamera (c : WCamera) : Value :=
  let p := c.core.perspective
  let o := c.core.orthographic
  mk ([("name", oStr c.name), ("type", some (.string c.core.type)),
    ("perspective", if c.core.type = str "perspective" then
      some (mk ([("aspectRatio", positive p.aspectRatio), ("yfov", some (num p.yfov)),
        ("zfar", positive p.zfar), ("znear", some (num p.znear))] ++ extMembers c.projExt)) else none),
    ("orthographic", if c.core.type = str "orthographic" then
      some (mk ([("xmag", some (num o.xmag)), ("ymag", some (num o.ymag)),
        ("zfar", some (num o.zfar)), ("znear", some (num o.znear))] ++ extMembers c.projExt)) else none)] ++
    extMembers c.ext)

def wScene (s : WScene) : Value :=
  mk ([("name", oStr s.name), ("nodes", oInts s.core.nodes)] ++
    extMembers s.ext (setExt "KHR_audio" "emitters" (oInts s.core.audioEmitters)))

def wLight (wd : Bool) (l : WLight) : Value :=
  mk ([("name", oStr l.name), ("type", some (.string l.type)), ("intensity", dNum l.intensity F64.one wd),
    ("range", dNum l.range F64.zero wd), ("color", dNums l.color [F64.one, F64.one, F64.one] wd),
    ("spot", if l.type = str "spot" then
      some (mk ([("innerConeAngle", dNum l.spot.innerConeAngle F64.zero wd),
        ("outerConeAngle", dNum l.spot.outerConeAngle quarterPi wd)] ++ extMembers l.spot.ext)) else none)] ++
    extMembers l.ext)

def wAudioSource (a : WAudioSource) : Value :=
  mk ([("name", oStr a.name), ("uri", oStr a.uri), ("bufferView", oIdx a.bufferView),
    ("mimeType", oStr a.mimeType)] ++ extMembers a.ext)

def wAudioEmitter (wd : Bool) (e : WAudioEmitter) : Value :=
  let p := e.positional
  mk ([("name", oStr e.name), ("gain", dNum e.gain F64.one wd), ("loop", dBool e.loop wd),
    ("playing", dBool e.playing wd), ("type", oStr e.type), ("distanceModel", oStr e.distanceModel),
    ("source", oIdx e.source),
    ("positional", nonEmpty (mk ([("coneInnerAngle", dNum p.coneInnerAngle twoPi wd),
      ("coneOuterAngle", dNum p.coneOuterAngle twoPi wd),
      ("coneOuterGain", dNum p.coneOuterGain F64.zero wd),
      ("maxDistance", dNum p.maxDistance hundred wd), ("refDistance", dNum p.refDistance F64.one wd),
      ("rolloffFactor", dNum p.rolloffFactor F64.one wd)] ++ extMembers p.ext)))] ++ extMembers e.ext)

def wFile (f : WFile) : Value :=
  mk ([("uri", oStr f.uri), ("mimeType", oStr f.mimeType)] ++ extMembers f.ext)

/-- The sections inside the extensions of the document. -/
def docExts (wd : Bool) (m : WModel) (es : Entries) : Entries :=
  addExt "KHR_audio" "emitters" (oList (wAudioEmitter wd) m.audioEmitters)
    (addExt "KHR_audio" "sources" (oList wAudioSource m.audioSources)
      (addExt "KHR_lights_punctual" "lights" (oList (wLight wd) m.lights) es))

/-- `tg3__serialize_model` -/
def toJson (wd embed : Bool) (m : WModel) : Value :=
  mk ([("asset", some (wAsset m.asset)), ("scene", oIdx m.defaultScene),
    ("extensionsUsed", oStrs m.extensionsUsed),
    ("extensionsRequired", oStrs m.extensionsRequired), ("thumbnails", oInts m.thumbnails),
    ("buffers", oList (wBuffer embed) m.buffers), ("bufferViews", oList (wBufferView wd) m.bufferViews),
    ("accessors", oList (wAccessor wd) m.accessors), ("meshes", oList (wMesh wd) m.meshes),
    ("nodes", oList (wNode wd) m.nodes), ("materials", oList (wMaterial wd) m.materials),
    ("textures", oList wTexture m.textures), ("samplers", oList (wSampler wd) m.samplers),
    ("images", oList wImage m.images), ("skins", oList wSkin m.skins),
    ("animations", oList wAnimation m.animations), ("cameras", oList wCamera m.cameras),
    ("scenes", oList wScene m.scenes), ("files", oList wFile m.files)] ++
    extMembers m.ext (docExts wd m))

/-! ## Text -/

def natDigits (n : Nat) : GlTF.Bytes :=
  if h : n < 10 then [(48 + n).toUInt8] else natDigits (n / 10) ++ [(48 + n % 10).toUInt8]
termination_by n
decreasing_by omega

def intText : Int → GlTF.Bytes
  | .ofNat n => natDigits n
  | .negSucc n => 0x2d :: natDigits (n + 1)

def hexDigit (n : Nat) : UInt8 := if n < 10 then (48 + n).toUInt8 else (87 + n).toUInt8

def escByte (c : UInt8) : GlTF.Bytes :=
  if c = 0x22 then [0x5c, 0x22] else if c = 0x5c then [0x5c, 0x5c]
  else if c = 0x08 then [0x5c, 0x62] else if c = 0x0c then [0x5c, 0x66]
  else if c = 0x0a then [0x5c, 0x6e] else if c = 0x0d then [0x5c, 0x72]
  else if c = 0x09 then [0x5c, 0x74]
  else if c.toNat < 0x20 then [0x5c, 0x75, 0x30, 0x30, hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def strText (s : GlTF.Bytes) : GlTF.Bytes := 0x22 :: (s.flatMap escByte ++ [0x22])

/-- New line with the indentation of depth `d`; nothing in compact form (`ind = 0`). -/
def nl (ind d : Nat) : GlTF.Bytes := if ind = 0 then [] else 0x0a :: List.replicate (ind * d) 0x20
def colon (ind : Nat) : GlTF.Bytes := if ind = 0 then [0x3a] else [0x3a, 0x20]

mutual
/-- `tg3json__stringify_value_ex`. `fmt` is the text of a finite double, which
    `tg3json__dtoa_c` makes; it is a parameter here. -/
def dump (fmt : Binary64 → GlTF.Bytes) (ind : Nat) (d : Nat) : Value → GlTF.Bytes
  | .null => str "null"
  | .bool b => if b then str "true" else str "false"
  | .int n => intText n
  | .real x => fmt x
  | .string s => strText s
  | .array [] => [0x5b, 0x5d]
  | .array (v :: vs) => 0x5b :: (nl ind (d + 1) ++ dump fmt ind (d + 1) v ++ dumpItems fmt ind d vs)
  | .object [] => [0x7b, 0x7d]
  | .object ((k, v) :: es) =>
    0x7b :: (nl ind (d + 1) ++ strText k ++ colon ind ++ dump fmt ind (d + 1) v ++ dumpMembers fmt ind d es)
/-- The rest of an array after its first element. -/
def dumpItems (fmt : Binary64 → GlTF.Bytes) (ind : Nat) (d : Nat) : List Value → GlTF.Bytes
  | [] => nl ind d ++ [0x5d]
  | v :: vs => 0x2c :: (nl ind (d + 1) ++ dump fmt ind (d + 1) v ++ dumpItems fmt ind d vs)
/-- The rest of an object after its first member. -/
def dumpMembers (fmt : Binary64 → GlTF.Bytes) (ind : Nat) (d : Nat) : Entries → GlTF.Bytes
  | [] => nl ind d ++ [0x7d]
  | (k, v) :: es =>
    0x2c :: (nl ind (d + 1) ++ strText k ++ colon ind ++ dump fmt ind (d + 1) v ++ dumpMembers fmt ind d es)
end

mutual
/-- No NaN and no infinity, which the writer refuses. -/
def finite : Value → Bool
  | .real x => decide (x.exp < 2047)
  | .array vs => finiteList vs
  | .object es => finiteEntries es
  | _ => true
def finiteList : List Value → Bool
  | [] => true
  | v :: vs => finite v && finiteList vs
def finiteEntries : Entries → Bool
  | [] => true
  | (_, v) :: es => finite v && finiteEntries es
end

/-! ## Output -/

structure Options where
  /-- `pretty_print`: two spaces for each level -/
  pretty : Bool := true
  defaults : Bool := false
  embed : Bool := false
  binary : Bool := false
  glb64 : Bool := false

/-- Header of a GLB file with the layout `f`. -/
def glbHeader (f : Glb.Frame) (total : Nat) : GlTF.Bytes :=
  if f.is64 then Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 3 ++ Glb.encLE 8 total ++
    Glb.encLE 8 f.jsonLen ++ Glb.encLE 4 Glb.chunkJSON
  else Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 2 ++ Glb.encLE 4 total ++
    Glb.encLE 4 f.jsonLen ++ Glb.encLE 4 Glb.chunkJSON

def binHeader (f : Glb.Frame) : GlTF.Bytes :=
  if f.is64 then Glb.encLE 8 f.binLen ++ Glb.encLE 4 Glb.chunkBIN
  else Glb.encLE 4 f.binLen ++ Glb.encLE 4 Glb.chunkBIN

/-- The container of a document and the data of buffer 0. -/
def glbBytes (json bin : GlTF.Bytes) (is64 : Bool) : Option GlTF.Bytes :=
  (Glb.layout json.length bin.length is64).map fun (f, total) =>
    glbHeader f total ++ (json ++ List.replicate (f.jsonLen - json.length) 0x20) ++
      if f.hasBin then binHeader f ++ (bin ++ List.replicate (f.binLen - bin.length) 0) else []

def firstData (m : WModel) : GlTF.Bytes := (m.buffers.head?.map bufBytes).getD []

/-- `tg3_write_to_memory` with enough memory: `none` if it reports an error. -/
def write (fmt : Binary64 → GlTF.Bytes) (o : Options) (m : WModel) : Option GlTF.Bytes :=
  let doc := toJson o.defaults o.embed m
  if finite doc = false then none else
    let text := dump fmt (if o.pretty then 2 else 0) 0 doc
    if o.binary then glbBytes text (firstData m) o.glb64 else some text

end GlTF.Write
