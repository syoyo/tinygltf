/-
  Specification of `tg3__parse_from_json`: the glTF model a JSON document
  denotes, or `none` if some member is missing or malformed.

  The rules are those of the C runtime, including its leniencies: a member that
  should be an object and is not is ignored, and so are the top-level sections
  that are not arrays. Members of the C model that no validation rule reads
  (names, weights, matrices, ...) are not part of `Model`; here they only show
  up as checks that can reject the document. Validation (`Validate.validate`)
  is separate.
-/
import GlTF.FromJson
import GlTF.Model
import GlTF.B64

namespace GlTF.FromJson
open GlTF GlTF.Json

def f64 (x : Binary64) : F64 := ⟨x.toBits.toUInt64⟩

/-! ### Members of an object -/

/-- Value of a member, `d` if it is optional and missing, `none` on an error. -/
def memb {α : Type} (conv : Value → Option α) (o : Value) (key : String) (required : Bool)
    (d : α) : Option α :=
  match field conv o (str key) required with
  | .error => none
  | .absent => some d
  | .value a => some a

def int (o : Value) (key : String) (d : Int32) (required : Bool := false) : Option Int32 :=
  memb (fun v => (toInt32? v).map Int32.ofInt) o key required d
def uint64 (o : Value) (key : String) (required : Bool := false) : Option UInt64 :=
  memb (fun v => (toUInt64? v).map Nat.toUInt64) o key required 0
def double (o : Value) (key : String) (d : F64) (required : Bool := false) : Option F64 :=
  memb (fun v => (toDouble? v).map f64) o key required d
def bool (o : Value) (key : String) : Option Int32 :=
  memb (fun v => (toBool? v).map fun b => if b then 1 else 0) o key false 0
def string (o : Value) (key : String) (required : Bool := false) : Option Bytes :=
  memb toString? o key required []
def ints (o : Value) (key : String) (required : Bool := false) : Option (List Int32) :=
  memb (fun v => (toInt32s? v).map (List.map Int32.ofInt)) o key required []
def doubles (o : Value) (key : String) : Option (List F64) :=
  memb (fun v => (toDoubles? v).map (List.map f64)) o key false []

/-- Array of strings; a member that is not an array is ignored. -/
def strings (o : Value) (key : String) : List Bytes :=
  ((get? o (str key)).bind toStrings?).getD []

/-- Fixed-size array: the elements given replace the leading defaults. -/
def fixed (o : Value) (key : String) (d : List F64) : List F64 :=
  let xs := (toFixed o (str key) d.length).map f64
  xs ++ d.drop xs.length

/-- Member that is an object. -/
def obj? (o : Value) (key : String) : Option Value :=
  match get? o (str key) with
  | some (.object es) => some (.object es)
  | _ => none

/-- Elements of a member that is an array; other members give no elements. -/
def arr (o : Value) (key : String) : List Value :=
  match get? o (str key) with
  | some (.array vs) => vs
  | _ => []

/-- `extensions[name]`, if both are objects. -/
def ext? (o : Value) (name : String) : Option Value := (obj? o "extensions").bind (obj? · name)

def ifObj {α : Type} (v : Option Value) (d : α) (f : Value → Option α) : Option α :=
  match v with
  | none => some d
  | some v => f v

/-! ### Objects -/

def textureInfo (o : Value) (key : String) : Option TextureInfo :=
  ifObj (obj? o key) {} fun t => do
    return { index := ← int t "index" (-1), texCoord := ← int t "texCoord" 0 }

def normalTextureInfo (o : Value) (key : String) : Option NormalTextureInfo :=
  ifObj (obj? o key) {} fun t => do
    return { index := ← int t "index" (-1), texCoord := ← int t "texCoord" 0
             scale := ← double t "scale" F64.one }

def occlusionTextureInfo (o : Value) (key : String) : Option OcclusionTextureInfo :=
  ifObj (obj? o key) {} fun t => do
    return { index := ← int t "index" (-1), texCoord := ← int t "texCoord" 0
             strength := ← double t "strength" F64.one }

def accessorType (s : Bytes) : Int32 :=
  if s = str "SCALAR" then AT.scalar
  else if s = str "VEC2" then AT.vec2
  else if s = str "VEC3" then AT.vec3
  else if s = str "VEC4" then AT.vec4
  else if s = str "MAT2" then AT.mat2
  else if s = str "MAT3" then AT.mat3
  else if s = str "MAT4" then AT.mat4
  else -1

def sparse (o : Value) : Option Sparse :=
  ifObj (obj? o "sparse") {} fun s => do
    let count ← int s "count" 0 true
    let indices ← ifObj (obj? s "indices") {} fun t => do
      return ({ bufferView := ← int t "bufferView" (-1) true
                componentType := ← int t "componentType" 0 true
                byteOffset := ← uint64 t "byteOffset" } : SparseIndices)
    let values ← ifObj (obj? s "values") {} fun t => do
      return ({ bufferView := ← int t "bufferView" (-1) true
                byteOffset := ← uint64 t "byteOffset" } : SparseValues)
    return { count, isSparse := 1, indices, values }

def accessor (o : Value) : Option Accessor := do
  let _ ← string o "name"
  return { bufferView := ← int o "bufferView" (-1)
           byteOffset := ← uint64 o "byteOffset"
           normalized := ← bool o "normalized"
           componentType := ← int o "componentType" (-1) true
           count := ← uint64 o "count" true
           type := accessorType (← string o "type" true)
           minValues := ← doubles o "min"
           maxValues := ← doubles o "max"
           sparse := ← sparse o }

/-- A BIN chunk. With `borrow_input_buffers` the model points at the chunk
    itself, whose address is `loan`; otherwise it gets a copy. -/
structure Chunk where
  bytes : Bytes
  loan : Option (Nat × Nat) := none

/-- The BIN chunk of the container: `none` for a `.gltf` file, `some none` for
    a GLB file without one. -/
abbrev Bin := Option (Option Chunk)

/-- The data of buffer 0 if it is the first `n` bytes of the chunk. -/
def Chunk.data (ck : Chunk) (n : Nat) : BufData :=
  match ck.loan with
  | none => .bytes (ck.bytes.take n)
  | some (b, o) => .borrowed b o

/-- The bytes of a base64 data URI, `none` if it cannot be decoded. -/
def dataUriBytes (uri : Bytes) : Option Bytes :=
  match B64.parseDataUri uri uri.length with
  | .ok _ ds dl =>
    let payload := (uri.drop ds).take dl
    if payload = [] then none else some (B64.decode (B64.trimPad payload))
  | _ => none

def isSep (c : UInt8) : Prop := c = 47 ∨ c = 92
instance (c : UInt8) : Decidable (isSep c) := by unfold isSep; infer_instance

/-- URIs of files that may be read: not empty, no NUL, not absolute (`/x`,
    `\\x`, `C:x`), and no segment `..` between separators `/` and `\\`. -/
def uriSafe (u : Bytes) : Prop :=
  u ≠ [] ∧ (∀ i, i < u.length → u.getD i 0 ≠ 0) ∧ ¬ isSep (u.getD 0 0) ∧
  ¬ (2 ≤ u.length ∧ u.getD 1 0 = 58 ∧
      ((65 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 90) ∨ (97 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 122))) ∧
  ∀ i, i < u.length - 1 → ¬ (u.getD i 0 = 46 ∧ u.getD (i + 1) 0 = 46 ∧
    (i = 0 ∨ isSep (u.getD (i - 1) 0)) ∧ (i + 2 = u.length ∨ isSep (u.getD (i + 2) 0)))
instance (u : Bytes) : Decidable (uriSafe u) := by unfold uriSafe; infer_instance

/-- Percent-decoding: `%XX` stands for the byte with that hexadecimal value. A
    `%` without two hexadecimal digits after it stands for itself. -/
def percentDecode : Bytes → Bytes
  | [] => []
  | c :: r =>
    match c, r with
    | 0x25, x :: y :: r' =>
      match hexVal x, hexVal y with
      | some hi, some lo => UInt8.ofNat (hi * 16 + lo) :: percentDecode r'
      | _, _ => 0x25 :: percentDecode (x :: y :: r')
    | c, r => c :: percentDecode r
termination_by u => u.length

/-- The path of the external file with the decoded name `uri`: the base
    directory, a separator unless the directory is empty or ends with one, and
    the name. -/
def joinPath (dir uri : Bytes) : Bytes :=
  (if dir = [] ∨ isSep (dir.getD (dir.length - 1) 0) then dir else dir ++ [47]) ++ uri

/-- The length of the directory part of a path: up to the last separator, or 1
    if that is the first byte (the root), or 0 if there is none. -/
def dirLen (path : Bytes) : Nat :=
  (List.range path.length).foldl (fun n i => if isSep (path.getD i 0) then (if 0 < i then i else 1) else n) 0

/-- The directory part of a path. -/
def dirOf (path : Bytes) : Bytes := path.take (dirLen path)

/-- The path of the external file with the URI `uri` as it is in the document. -/
def uriPath (dir uri : Bytes) : Bytes := joinPath dir (percentDecode uri)

/-- The files outside the document: `files i uri` is the contents of the file
    that was read for entry `i` of `buffers`, which has the URI `uri`, and
    `none` if there is no such file. -/
abbrev Files := Nat → Bytes → Option Bytes

/-- `idx` is the position in the `buffers` array, `file uri` the contents of the
    file for this buffer. As in the C code, its size need not match `byteLength`. -/
def buffer (bin : Bin) (file : Bytes → Option Bytes) (idx : Nat) (o : Value) : Option Buffer := do
  let _ ← string o "name"
  let uri ← string o "uri"
  let byteLength ← uint64 o "byteLength" true
  if uri = [] then
    match bin, idx with
    | some chunk, 0 =>
      match chunk with
      | some ck => if ck.bytes.length < byteLength.toNat then none else
        return { byteLength, dataCount := byteLength, data := ck.data byteLength.toNat }
      | none => none
    | _, _ => return { byteLength }
  else if B64.isDataUri uri = 1 then
    match dataUriBytes uri with
    | some bs => return { byteLength, dataCount := bs.length.toUInt64, data := .bytes bs }
    | none => if 0 < byteLength.toNat then none else return { byteLength }
  else if uriSafe (percentDecode uri) then
    match file uri with
    | some bs => return { byteLength, dataCount := bs.length.toUInt64, data := .bytes bs }
    | none => none
  else none

def bufferView (o : Value) : Option BufferView := do
  let _ ← string o "name"
  let buffer ← int o "buffer" (-1) true
  let byteOffset ← uint64 o "byteOffset"
  let byteLength ← uint64 o "byteLength" true
  let stride ← int o "byteStride" 0
  if stride ≠ 0 ∧ (stride.toInt < 4 ∨ 252 < stride.toInt) then none
  else return { buffer, byteOffset, byteLength, byteStride := stride.toUInt32
                target := ← int o "target" 0 }

def image (o : Value) : Option Image := do
  let _ ← string o "name"
  let _ ← string o "uri"
  let _ ← string o "mimeType"
  return { bufferView := ← int o "bufferView" (-1) }

def sampler (o : Value) : Option Sampler := do
  let _ ← string o "name"
  return { minFilter := ← int o "minFilter" (-1), magFilter := ← int o "magFilter" (-1)
           wrapS := ← int o "wrapS" 10497, wrapT := ← int o "wrapT" 10497 }

def texture (o : Value) : Option Texture := do
  let _ ← string o "name"
  return { sampler := ← int o "sampler" (-1), source := ← int o "source" (-1) }

def orDefault (s d : Bytes) : Bytes := if s = [] then d else s

def pbr (o : Value) : Option PbrMetallicRoughness :=
  ifObj (obj? o "pbrMetallicRoughness") {} fun p => do
    return { baseColorFactor := fixed p "baseColorFactor" [F64.one, F64.one, F64.one, F64.one]
             metallicFactor := ← double p "metallicFactor" F64.one
             roughnessFactor := ← double p "roughnessFactor" F64.one
             baseColorTexture := ← textureInfo p "baseColorTexture"
             metallicRoughnessTexture := ← textureInfo p "metallicRoughnessTexture" }

def lods (o : Value) : Option (List Int32) := ifObj (ext? o "MSFT_lod") [] fun e => ints e "ids"

def material (o : Value) : Option Material := do
  let _ ← string o "name"
  let _ ← bool o "doubleSided"
  return { emissiveFactor := fixed o "emissiveFactor" [F64.zero, F64.zero, F64.zero]
           alphaMode := orDefault (← string o "alphaMode") (str "OPAQUE")
           alphaCutoff := ← double o "alphaCutoff" F64.half
           pbr := ← pbr o
           normalTexture := ← normalTextureInfo o "normalTexture"
           occlusionTexture := ← occlusionTextureInfo o "occlusionTexture"
           emissiveTexture := ← textureInfo o "emissiveTexture"
           lods := ← lods o }

/-- Attribute map: every member has to be an index. -/
def attributes : Value → Option (List (Bytes × Int32))
  | .object es => es.mapM fun e => (toInt32? e.2).map fun n => (e.1, Int32.ofInt n)
  | _ => some []

def primitive (o : Value) : Option Primitive := do
  return { material := ← int o "material" (-1), indices := ← int o "indices" (-1)
           mode := ← int o "mode" 4
           attributes := ← ifObj (obj? o "attributes") [] attributes
           targets := ← (arr o "targets").mapM attributes }

def mesh (o : Value) : Option Mesh := do
  let _ ← string o "name"
  let _ ← doubles o "weights"
  return { primitives := ← (arr o "primitives").mapM primitive }

def node (o : Value) : Option Node := do
  let _ ← string o "name"
  let _ ← doubles o "weights"
  return { camera := ← int o "camera" (-1), skin := ← int o "skin" (-1), mesh := ← int o "mesh" (-1)
           children := ← ints o "children"
           light := ← ifObj (ext? o "KHR_lights_punctual") (-1) fun e => int e "light" (-1)
           emitter := ← ifObj (ext? o "KHR_audio") (-1) fun e => int e "emitter" (-1)
           lods := ← lods o }

def skin (o : Value) : Option Skin := do
  let _ ← string o "name"
  return { inverseBindMatrices := ← int o "inverseBindMatrices" (-1)
           skeleton := ← int o "skeleton" (-1), joints := ← ints o "joints" true }

def animationChannel (o : Value) : Option AnimationChannel := do
  let sampler ← int o "sampler" (-1) true
  let (targetNode, path) ← ifObj (obj? o "target") (-1, []) fun t => do
    return (← int t "node" (-1), ← string t "path" true)
  return { sampler, targetNode, path }

def animationSampler (o : Value) : Option AnimationSampler := do
  return { input := ← int o "input" (-1) true, output := ← int o "output" (-1) true
           interpolation := orDefault (← string o "interpolation") (str "LINEAR") }

def animation (o : Value) : Option Animation := do
  let _ ← string o "name"
  return { channels := ← (arr o "channels").mapM animationChannel
           samplers := ← (arr o "samplers").mapM animationSampler }

/-- Only the projection named by `type` is read. -/
def perspective (type : Bytes) (o : Value) : Option PerspectiveCamera :=
  if type = str "perspective" then
    ifObj (obj? o "perspective") {} fun p => do
      return { aspectRatio := ← double p "aspectRatio" F64.zero
               yfov := ← double p "yfov" F64.zero true
               zfar := ← double p "zfar" F64.zero
               znear := ← double p "znear" F64.zero true }
  else some {}

def orthographic (type : Bytes) (o : Value) : Option OrthographicCamera :=
  if type = str "orthographic" then
    ifObj (obj? o "orthographic") {} fun p => do
      return { xmag := ← double p "xmag" F64.zero true
               ymag := ← double p "ymag" F64.zero true
               zfar := ← double p "zfar" F64.zero true
               znear := ← double p "znear" F64.zero true }
  else some {}

def camera (o : Value) : Option Camera := do
  let _ ← string o "name"
  let type ← string o "type" true
  return { type, perspective := ← perspective type o, orthographic := ← orthographic type o }

def scene (o : Value) : Option Scene := do
  let _ ← string o "name"
  return { nodes := ← ints o "nodes"
           audioEmitters := ← ifObj (ext? o "KHR_audio") [] fun e => ints e "emitters" }

def light (o : Value) : Option Light := do
  let _ ← string o "name"
  let _ ← double o "intensity" F64.one
  let _ ← ifObj (obj? o "spot") F64.zero fun s => do
    let _ ← double s "innerConeAngle" F64.zero
    double s "outerConeAngle" F64.zero
  return { type := ← string o "type" true, range := ← double o "range" F64.zero }

def audioSource (o : Value) : Option AudioSource := do
  let _ ← string o "name"
  let _ ← string o "uri"
  let _ ← string o "mimeType"
  return { bufferView := ← int o "bufferView" (-1) }

/-- The numeric members of `o` named in `keys` are numbers. -/
def numbers (o : Value) (keys : List String) : Option Unit :=
  keys.foldlM (fun _ k => (double o k F64.zero).map fun _ => ()) ()

def audioEmitter (o : Value) : Option AudioEmitter := do
  let _ ← string o "name"
  let _ ← string o "type"
  let _ ← string o "distanceModel"
  let _ ← bool o "loop"
  let _ ← bool o "playing"
  numbers o ["gain"]
  ifObj (obj? o "positional") () (numbers · ["coneInnerAngle", "coneOuterAngle", "coneOuterGain",
    "maxDistance", "refDistance", "rolloffFactor"])
  return { source := ← int o "source" (-1) }

/-- An entry of the glTF 2.1 `files` array, which `Model` does not keep. -/
def file (o : Value) : Option Unit := do
  let _ ← string o "uri"
  let _ ← string o "mimeType"

/-- `2.` followed by at least one digit and nothing else. -/
def versionSupported : Bytes → Bool
  | 0x32 :: 0x2e :: ds => !ds.isEmpty && ds.all fun d => 0x30 ≤ d && d ≤ 0x39
  | _ => false

/-- `asset.version`; empty if not given. -/
def asset (o : Value) : Option Bytes := do
  let version ← string o "version"
  let _ ← string o "generator"
  let _ ← string o "minVersion"
  let _ ← string o "copyright"
  if version = [] ∨ versionSupported version then return version else none

/-! ### The document -/

/-- Top-level array: every element has to be an object. -/
def sectionIdx {α : Type} (f : Nat → Value → Option α) (o : Value) (key : String) :
    Option (List α) :=
  (arr o key).zipIdx.mapM fun (v, i) =>
    match v with
    | .object es => f i (.object es)
    | _ => none

def section' {α : Type} (f : Value → Option α) : Value → String → Option (List α) :=
  sectionIdx fun _ => f

/-- The model of a document. `requireAsset` is the parse option
    `TG3_REQUIRE_VERSION`. -/
def fromJson (bin : Bin) (files : Files) (requireAsset : Bool) (doc : Value) : Option Model := do
  let version ← match obj? doc "asset" with
    | some a => asset a
    | none => if requireAsset then none else some []
  let _ ← section' file doc "files"
  let lightsExt := ext? doc "KHR_lights_punctual"
  let audioExt := ext? doc "KHR_audio"
  return { version
           extensionsUsed := strings doc "extensionsUsed"
           extensionsRequired := strings doc "extensionsRequired"
           thumbnails := ← ints doc "thumbnails"
           defaultScene := ← int doc "scene" (-1)
           buffers := ← sectionIdx (fun i => buffer bin (files i) i) doc "buffers"
           bufferViews := ← section' bufferView doc "bufferViews"
           accessors := ← section' accessor doc "accessors"
           meshes := ← section' mesh doc "meshes"
           nodes := ← section' node doc "nodes"
           materials := ← section' material doc "materials"
           textures := ← section' texture doc "textures"
           samplers := ← section' sampler doc "samplers"
           images := ← section' image doc "images"
           skins := ← section' skin doc "skins"
           animations := ← section' animation doc "animations"
           cameras := ← section' camera doc "cameras"
           scenes := ← section' scene doc "scenes"
           lights := ← ifObj lightsExt [] (section' light · "lights")
           audioSources := ← ifObj audioExt [] (section' audioSource · "sources")
           audioEmitters := ← ifObj audioExt [] (section' audioEmitter · "emitters") }

end GlTF.FromJson
