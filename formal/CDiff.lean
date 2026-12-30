import GlTF.C.Proofs.T7DtoaReference
/-
  Differential-testing driver: runs the MiniC semantics of the translated
  C code (GlTF.C.Gen) and the Lean specification (GlTF.Glb) on inputs read
  from stdin, printing results in the same format as formal/tools/cdiff_c.c
  (which runs the real compiled C). formal/tools/cdiff.py compares them.

  Input lines:
    frame <hex bytes>
    layout <json_len> <bin_len> <is64>
-/
import GlTF.Basic
import GlTF.Model
import GlTF.Validate
import GlTF.Report
import GlTF.Arena
import GlTF.Glb
import GlTF.B64
import GlTF.Json
import GlTF.JsonTree
import GlTF.FromJson
import GlTF.FromJsonModel
import GlTF.Write
import GlTF.C.Proofs.T7DtoaRun
import Std.Data.HashMap
import GlTF.C.Semantics
import GlTF.C.Gen
import GlTF.C.WriteOptions
import GlTF.C.Push

open GlTF GlTF.C

def parseHex (s : String) : List UInt8 :=
  let cs := s.toList
  let rec go : List Char → List UInt8
    | a :: b :: rest =>
      let h (c : Char) : Nat :=
        if c.isDigit then c.toNat - '0'.toNat
        else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
        else c.toNat - 'A'.toNat + 10
      (h a * 16 + h b).toUInt8 :: go rest
    | _ => []
  go cs

def frameFields (blk : List UInt8) : List Nat :=
  let rd (o n : Nat) := decodeLE ((blk.drop o).take n)
  [rd 0 8, rd 8 8, rd 16 8, rd 24 8, rd 32 4, rd 36 4, rd 40 4]

def fuel : Nat := 100000

def showRes (r : Res (Option Val × Mem)) (frameBlk : Nat) : String :=
  match r with
  | .ok (some (.int _ n), m) =>
    match m frameBlk with
    | some blk => s!"{n} " ++ " ".intercalate ((frameFields blk).map toString)
    | none => "ERR"
  | .ok _ => "ERR noval"
  | .ub => "UB"
  | .timeout => "TIMEOUT"

def errCode : Glb.Err → Nat
  | .header => 22 | .magic => 20 | .version => 21 | .sizeMismatch => 24 | .chunk => 23

def specFrame (d : List UInt8) : String :=
  match Glb.parseFrame d with
  | .ok f => s!"0 {f.jsonOff} {f.jsonLen} {f.binOff} {f.binLen} {if f.hasJson then 1 else 0} " ++
             s!"{if f.hasBin then 1 else 0} {if f.is64 then 1 else 0}"
  | .error e => s!"{errCode e}"

def parseInt32 (s : String) : Int32 :=
  match s.toInt? with
  | some i => i.toInt32
  | none => 0

/-- Show the integer a MiniC call returned (as its unsigned pattern). -/
def showInt (r : Res (Option Val × Mem)) : String :=
  match r with
  | .ok (some (.int _ n), _) => toString n
  | .ok _ => "ERR"
  | .ub => "UB"
  | .timeout => "TIMEOUT"

/-- Spec for `tg3_is_data_uri`: non-null pointer to `n` bytes starting with "data:". -/
def specDataUri (d : List UInt8) : Nat := B64.isDataUri d

def showPtrOpt : Option (Nat × Nat) → String
  | none => "N"
  | some (b, o) => s!"{b}:{o}"

/-- Run the arena allocations in MiniC: arena struct in block 1, allocator
    metadata giving ids from 100 and `rem` bytes. -/
def arenaMiniC (bud maxs bsz rem : Nat) (sizes : List Nat) : String := Id.run do
  let m0 : Mem := fun b => if b = 1 then some (List.replicate 80 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 rem)
    else if b = 4096 then some Gen.literals else none
  match callFunc Gen.prog fuel Gen.fid_tg3__arena_init
      [.ptr 1 0, .int IntTy.u64 bud, .int IntTy.u64 maxs, .int IntTy.u32 bsz] m0 with
  | .ok (_, m1) =>
    let mut m := m1
    let mut out := "A"
    for n in sizes do
      match callFunc Gen.prog fuel Gen.fid_tg3__arena_alloc [.ptr 1 0, .int IntTy.u64 n] m with
      | .ok (some (.ptr b o), m2) => out := out ++ s!" {b}:{o}"; m := m2
      | .ok (some .null, m2) => out := out ++ " N"; m := m2
      | .ok _ => return out ++ " ERR"
      | .ub => return out ++ " UB"
      | .timeout => return out ++ " TIMEOUT"
    let live : Nat → Bool := fun b => (m b).isSome
    let before := (List.range 4096).filter (fun i => live (100 + i)) |>.length
    match callFunc Gen.prog fuel Gen.fid_tg3__arena_destroy [.ptr 1 0] m with
    | .ok (_, m3) =>
      let after := (List.range 4096).filter (fun i => (m3 (100 + i)).isSome) |>.length
      let arenaFreed := if (m3 1).isSome then 0 else 1
      return out ++ s!" D{before - after + arenaFreed}"
    | .ub => return out ++ " DUB"
    | _ => return out ++ " DERR"
  | _ => return "INITERR"

def arenaSpec (bud maxs bsz rem : Nat) (sizes : List Nat) : String :=
  let A := Arena.init bud maxs bsz 100 rem
  let (rs, A') := A.allocMany sizes
  "A" ++ String.join (rs.map (fun r => " " ++ showPtrOpt r)) ++ s!" D{A'.blocks.length + 1}"

def hexOf (bs : List UInt8) : String :=
  let d := fun (n : Nat) => "0123456789abcdef".toList.getD n '0'
  String.ofList (bs.flatMap (fun b => [d (b.toNat / 16), d (b.toNat % 16)]))

/-- One operation on the error stack: severity, code, and for a formatted
    message the `tg3__format_error` result and the buffer. -/
abbrev ErrOp := Nat × Nat × Option (Int × List UInt8)

/-- The operations on a stack at offset 8 of block 1, the buffer in block 2. -/
def errsMiniC (rem : Nat) (ops : List ErrOp) : String := Id.run do
  let guard8 := List.replicate 8 0x5a
  let es : Val := .ptr 1 8
  let mut m : Mem := fun b => if b = 1 then some (List.replicate 48 0x5a)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 rem)
    else if b = 4096 then some Gen.literals else none
  let step := fun (f : Nat) (args : List Val) (m : Mem) => callFunc Gen.prog fuel f args m
  match step Gen.fid_tg3_error_stack_init [es] m with
  | .ok (_, m') => m := m'
  | _ => return "INITERR"
  let mut idx := 0
  for (sev, code, t) in ops do
    let r := match t with
      | none => step Gen.fid_tg3__error_record [es, .int IntTy.u32 sev, .int IntTy.u32 code, .null, .null, .int IntTy.i64 idx] m
      | some (n, bs) => step Gen.fid_tg3__error_record_text
          [es, .int IntTy.u32 sev, .int IntTy.u32 code, .null, .ptr 2 0, .int IntTy.u64 bs.length, .int IntTy.i32 (IntTy.i32.wrap n)] (m.upd 2 bs)
    match r with
    | .ok (_, m') => m := m'
    | .ub => return s!"UB at {idx}"
    | .timeout => return s!"TIMEOUT at {idx}"
    idx := idx + 1
  let sblk := (m 1).getD []
  let u32At := fun (b : List UInt8) (o : Nat) => decodeLE ((b.drop o).take 4)
  let cnt := match step Gen.fid_tg3_errors_count [es] m with | .ok (some (.int _ n), _) => n | _ => 999999
  let he := match step Gen.fid_tg3_errors_has_error [es] m with | .ok (some (.int _ n), _) => n | _ => 999999
  let mut out := s!"E {he} {u32At sblk 28} {cnt} {u32At sblk 20}"
  for i in List.range cnt do
    match step Gen.fid_tg3_errors_get [es, .int IntTy.u32 i] m with
    | .ok (some (.ptr b o), _) =>
      let e := (((m b).getD []).drop o).take 32
      let msg := match ptrUnpack (decodeLE ((e.drop 8).take 8)) with
        | .ptr b o => hexOf ((((m b).getD []).drop o).takeWhile (· ≠ 0))
        | _ => "N"
      out := out ++ s!" {u32At e 0},{u32At e 4},{IntTy.i64.toInt (decodeLE ((e.drop 24).take 8))},{msg}"
    | _ => return out ++ " GETERR"
  match step Gen.fid_tg3_errors_get [es, .int IntTy.u32 cnt] m with
  | .ok (some .null, _) => pure ()
  | _ => return out ++ " GETBAD"
  let live := fun (m : Mem) => ((List.range 256).filter (fun i => (m (100 + i)).isSome)).length
  match step Gen.fid_tg3_error_stack_free [es] m with
  | .ok (_, m') =>
    let next := (readAllocMeta m').map (·.1) |>.getD 0
    let freed := next - 100 - live m'
    return out ++ s!" D{freed}{if live m' = 0 then "" else " LEAK"}{if m' 1 = some (guard8 ++ List.replicate 32 0 ++ guard8) then "" else " STRUCTBAD"}"
  | _ => return out ++ " FREEERR"

/-- The same on plain lists: what the theorems about the error stack say. -/
def errsSpec (rem : Nat) (ops : List ErrOp) : String := Id.run do
  let mut rem := rem
  let mut cap := 0
  let mut blocks := 0
  let mut room := 0
  let mut log : List String := []
  let mut err := 0
  let mut errs := 0
  let mut idx := 0
  for (sev, code, t) in ops do
    let mut msg := "N"
    let mut off : Int := idx
    if let some (n, bs) := t then
      off := -1
      let len := min n.toNat (bs.length - 1)
      let mut ok := true
      if room < len + 1 then
        let c := max 4096 (len + 1)
        if 24 + c ≤ rem then rem := rem - (24 + c); blocks := blocks + 1; room := c else ok := false
      if ok then room := room - (len + 1)
      msg := hexOf (if ok then (bs.take len).takeWhile (· ≠ 0) else "(error message unavailable)".toUTF8.toList)
    if sev = 2 then err := 1; errs := errs + 1
    if log.length = cap then
      let c := if cap = 0 then 16 else cap * 2
      if c * 32 ≤ rem then rem := rem - c * 32; blocks := blocks + 1; cap := c
    if log.length < cap then log := log ++ [s!" {sev},{code},{off},{msg}"]
    idx := idx + 1
  return s!"E {err} {errs} {log.length} {cap}{String.join log} D{blocks}"

def parseErrOp (s : String) : ErrOp :=
  match ((s.drop 1).toString.splitOn ",") with
  | [a, b] => (a.toNat!, b.toNat!, none)
  | [a, b, n, h] => (a.toNat!, b.toNat!, some (n.toInt!, parseHex h))
  | _ => (0, 0, none)

/-- `tg3__arena_strdup` of each string (the source in block 2), then read every
    result back (`len + 1` bytes) and destroy the arena. -/
def strdupMiniC (bud maxs bsz rem : Nat) (strs : List (List UInt8)) : String := Id.run do
  let m0 : Mem := fun b => if b = 1 then some (List.replicate 80 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 rem)
    else if b = 4096 then some Gen.literals else none
  match callFunc Gen.prog fuel Gen.fid_tg3__arena_init
      [.ptr 1 0, .int IntTy.u64 bud, .int IntTy.u64 maxs, .int IntTy.u32 bsz] m0 with
  | .ok (_, m1) =>
    let mut m := m1
    let mut out := "S"
    let mut got : List (Option (Nat × Nat) × Nat) := []
    for str in strs do
      let ms := m.upd 2 str
      match callFunc Gen.prog fuel Gen.fid_tg3__arena_strdup
          [.ptr 1 0, .ptr 2 0, .int IntTy.u64 str.length] ms with
      | .ok (some (.ptr b o), m2) => out := out ++ s!" {b}:{o}"; m := m2; got := got ++ [(some (b, o), str.length)]
      | .ok (some .null, m2) => out := out ++ " N"; m := m2; got := got ++ [(none, str.length)]
      | .ok _ => return out ++ " ERR"
      | .ub => return out ++ " UB"
      | .timeout => return out ++ " TIMEOUT"
    out := out ++ " :"
    for (r, n) in got do
      match r with
      | none => out := out ++ " -"
      | some (b, o) =>
        match m b with
        | some blk => out := out ++ " " ++ hexOf ((blk.drop o).take (n + 1))
        | none => out := out ++ " DEAD"
    match callFunc Gen.prog fuel Gen.fid_tg3__arena_destroy [.ptr 1 0] m with
    | .ok (_, m3) =>
      let after := (List.range 4096).filter (fun i => (m3 (100 + i)).isSome) |>.length
      let before := (List.range 4096).filter (fun i => (m (100 + i)).isSome) |>.length
      let arenaFreed := if (m3 1).isSome then 0 else 1
      return out ++ s!" D{before - after + arenaFreed}"
    | .ub => return out ++ " DUB"
    | _ => return out ++ " DERR"
  | _ => return "INITERR"

def strdupSpec (bud maxs bsz rem : Nat) (strs : List (List UInt8)) : String :=
  let A := Arena.init bud maxs bsz 100 rem
  let (rs, A') := A.allocMany (strs.map (fun s => s.length + 1))
  let ptrs := String.join (rs.map (fun r => " " ++ showPtrOpt r))
  let bytes := String.join ((rs.zip strs).map (fun (r, str) =>
    match r with | none => " -" | some _ => " " ++ hexOf (str ++ [0])))
  "S" ++ ptrs ++ " :" ++ bytes ++ s!" D{A'.blocks.length + 1}"

/-! ## Complete JSON document parsing (`doc` lines)

    The canonical text format printed by both the C harness and the specs:
      N                        null
      B0 / B1                  false / true
      I<decimal>               int64 (signed decimal)
      R<16 lowercase hex>      real, as the numeric IEEE binary64 bit pattern
      S<hexbytes> / S-         string bytes (lowercase hex; empty is "-")
      A[<elem>,...]            array (empty: A[])
      O{<keyhex>:<value>,...}  object, insertion order (empty: O{})
    Empty object keys are printed as "-". -/

def docHexOrDash (bs : List UInt8) : String :=
  if bs.isEmpty then "-" else hexOf bs

def docShowAux : Nat → Json.Value → String
  | 0, _ => "?"
  | fuel + 1, v =>
    match v with
    | .null => "N"
    | .bool b => if b then "B1" else "B0"
    | .int n => "I" ++ toString n
    | .real x => "R" ++ hexOf (encodeLE 8 (Json.Binary64.toBits x)).reverse
    | .string s => "S" ++ docHexOrDash s
    | .array vs => "A[" ++ ",".intercalate (vs.map (docShowAux fuel)) ++ "]"
    | .object es =>
      "O{" ++ ",".intercalate
        (es.map (fun kv => docHexOrDash kv.1 ++ ":" ++ docShowAux fuel kv.2)) ++ "}"

def docShow (v : Json.Value) : String := docShowAux 100000 v

def docSpec (f32 : Bool) (bs : List UInt8) : String :=
  match Json.parseDocument f32 bs with
  | none => "0"
  | some v => docShow v

def docPtr (v : Nat) : Option (Nat × Nat) :=
  if v = 0 then none else some ((v - 1) / 4294967296, (v - 1) % 4294967296)

def docRead (m : Mem) (b o n : Nat) : List UInt8 :=
  match m b with
  | some blk => (blk.drop o).take n
  | none => []

/-- Walk a `tg3json_value` tree in MiniC memory (LP64 layout: type i32 at 0,
    union at 8; strings/arrays at 8/16; object entries are 24-byte records). -/
def docWalk (fuel : Nat) (m : Mem) (b o : Nat) : String :=
  match fuel with
  | 0 => "?"
  | f + 1 =>
    let hdr := docRead m b o 24
    let ty := decodeLE (hdr.take 4)
    if ty = 0 then "N"
    else if ty = 1 then
      if decodeLE ((hdr.drop 8).take 4) ≠ 0 then "B1" else "B0"
    else if ty = 2 then
      "I" ++ toString (IntTy.i64.toInt (decodeLE ((hdr.drop 8).take 8)))
    else if ty = 3 then
      "R" ++ hexOf (encodeLE 8 (decodeLE ((hdr.drop 8).take 8))).reverse
    else if ty = 4 then
      let sp := decodeLE ((hdr.drop 8).take 8)
      let sl := decodeLE ((hdr.drop 16).take 8)
      if sl = 0 then "S-"
      else match docPtr sp with
        | some (pb, po) => "S" ++ hexOf (docRead m pb po sl)
        | none => "S?"
    else if ty = 5 then
      let ap := decodeLE ((hdr.drop 8).take 8)
      let ac := decodeLE ((hdr.drop 16).take 8)
      match docPtr ap with
      | none => if ac = 0 then "A[]" else "A?"
      | some (ab, ao) =>
        "A[" ++ ",".intercalate ((List.range ac).map (fun i => docWalk f m ab (ao + i * 24))) ++ "]"
    else if ty = 6 then
      let op := decodeLE ((hdr.drop 8).take 8)
      let oc := decodeLE ((hdr.drop 16).take 8)
      match docPtr op with
      | none => if oc = 0 then "O{}" else "O?"
      | some (ob, oo) =>
        let entries := (List.range oc).map (fun i =>
          let e := docRead m ob (oo + i * 24) 24
          let kp := decodeLE (e.take 8)
          let kl := decodeLE ((e.drop 8).take 8)
          let vp := decodeLE ((e.drop 16).take 8)
          let kh := if kl = 0 then "-"
            else match docPtr kp with
              | some (kb, ko) => hexOf (docRead m kb ko kl)
              | none => "?"
          let vh := match docPtr vp with
            | some (vb, vo) => docWalk f m vb vo
            | none => "?"
          kh ++ ":" ++ vh)
        "O{" ++ ",".intercalate entries ++ "}"
    else "?"

/-- Run `tg3json__parse_impl` (fid 111) on input block 0, output value block 2
    and error-pointer block 3; allocator metadata hands out blocks from id 100. -/
def docMiniC (f32 : Bool) (bs : List UInt8) : String :=
  let m0 : Mem := fun b =>
    if b = 0 then some bs
    else if b = 2 then some (List.replicate 24 0)
    else if b = 3 then some (List.replicate 8 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
    else if b = 4096 then some Gen.literals else none
  match callFunc Gen.prog 5000000 Gen.fid_tg3json__parse_impl
      [.ptr 0 0, .int IntTy.u64 bs.length, .int IntTy.u64 100000,
       .int IntTy.u64 0, .int IntTy.u64 0, .int IntTy.u64 0,
       .int IntTy.i32 (if f32 then 1 else 0), .ptr 2 0, .ptr 3 0] m0 with
  | .ok (some (.int _ 1), m') => docWalk 10000 m' 2 0
  | .ok (some (.int _ 0), _) => "0"
  | .ok _ => "ERR"
  | .ub => "UB"
  | .timeout => "TIMEOUT"


/-! ## Whole models (`mdl` lines): every field of `Model` -/

def mStr (b : Bytes) : String := docHexOrDash b
def mList {α : Type} (f : α → String) (l : List α) : String :=
  s!"{l.length}[" ++ ",".intercalate (l.map f) ++ "]"
def mInts : List Int32 → String := mList fun (i : Int32) => toString i.toInt
def mF (x : F64) : String := toString x.bits
def mFs : List F64 → String := mList mF
def mAttrs : List (Bytes × Int32) → String := mList fun kv => s!"{mStr kv.1}={kv.2.toInt}"
def mTi (t : TextureInfo) : String := s!"{t.index.toInt} {t.texCoord.toInt}"

/-- The bytes of a buffer, or `@` and the offset in the input of a borrowed one. -/
def mData : BufData → String
  | .bytes bs => hexOf bs
  | .borrowed _ o => s!"@{o}"

def showModel (m : Model) : String :=
  let i := fun (x : Int32) => toString x.toInt
  s!"v {mStr m.version} sc {i m.defaultScene} eu {mList mStr m.extensionsUsed} er {mList mStr m.extensionsRequired} th {mInts m.thumbnails}" ++
  " bu " ++ mList (fun (b : Buffer) => s!"{b.byteLength} {b.dataCount} {mData b.data}") m.buffers ++
  " bv " ++ mList (fun (b : BufferView) => s!"{i b.buffer} {b.byteOffset} {b.byteLength} {b.byteStride} {i b.target}") m.bufferViews ++
  " ac " ++ mList (fun (a : Accessor) => s!"{i a.bufferView} {a.byteOffset} {i a.normalized} {i a.componentType} {a.count} {i a.type} {mFs a.minValues} {mFs a.maxValues} {i a.sparse.count} {i a.sparse.isSparse} {a.sparse.indices.byteOffset} {i a.sparse.indices.bufferView} {i a.sparse.indices.componentType} {i a.sparse.values.bufferView} {a.sparse.values.byteOffset}") m.accessors ++
  " me " ++ mList (fun (x : Mesh) => mList (fun (p : Primitive) => s!"{mAttrs p.attributes} {i p.material} {i p.indices} {i p.mode} {mList mAttrs p.targets}") x.primitives) m.meshes ++
  " no " ++ mList (fun (n : Node) => s!"{i n.camera} {i n.skin} {i n.mesh} {i n.light} {i n.emitter} {mInts n.lods} {mInts n.children}") m.nodes ++
  " ma " ++ mList (fun (x : Material) => s!"{mFs x.emissiveFactor} {mStr x.alphaMode} {mF x.alphaCutoff} {mInts x.lods} {mFs x.pbr.baseColorFactor} {mTi x.pbr.baseColorTexture} {mF x.pbr.metallicFactor} {mF x.pbr.roughnessFactor} {mTi x.pbr.metallicRoughnessTexture} {i x.normalTexture.index} {i x.normalTexture.texCoord} {mF x.normalTexture.scale} {i x.occlusionTexture.index} {i x.occlusionTexture.texCoord} {mF x.occlusionTexture.strength} {mTi x.emissiveTexture}") m.materials ++
  " te " ++ mList (fun (t : Texture) => s!"{i t.sampler} {i t.source}") m.textures ++
  " sa " ++ mList (fun (t : Sampler) => s!"{i t.minFilter} {i t.magFilter} {i t.wrapS} {i t.wrapT}") m.samplers ++
  " im " ++ mList (fun (t : Image) => i t.bufferView) m.images ++
  " sk " ++ mList (fun (t : Skin) => s!"{i t.inverseBindMatrices} {i t.skeleton} {mInts t.joints}") m.skins ++
  " an " ++ mList (fun (a : Animation) => mList (fun (c : AnimationChannel) => s!"{i c.sampler} {i c.targetNode} {mStr c.path}") a.channels ++ " " ++ mList (fun (c : AnimationSampler) => s!"{i c.input} {i c.output} {mStr c.interpolation}") a.samplers) m.animations ++
  " ca " ++ mList (fun (c : Camera) => s!"{mStr c.type} {mF c.perspective.aspectRatio} {mF c.perspective.yfov} {mF c.perspective.zfar} {mF c.perspective.znear} {mF c.orthographic.xmag} {mF c.orthographic.ymag} {mF c.orthographic.zfar} {mF c.orthographic.znear}") m.cameras ++
  " se " ++ mList (fun (c : Scene) => s!"{mInts c.nodes} {mInts c.audioEmitters}") m.scenes ++
  " li " ++ mList (fun (c : Light) => s!"{mStr c.type} {mF c.range}") m.lights ++
  " as " ++ mList (fun (c : AudioSource) => i c.bufferView) m.audioSources ++
  " ae " ++ mList (fun (c : AudioEmitter) => i c.source) m.audioEmitters

/-- Read a `tg3_model` at the start of block `b0` back from MiniC memory. -/
def readModel (m : Mem) (b0 : Nat) : Model :=
  let n4 := fun b o => decodeLE (docRead m b o 4)
  let i := fun b o => Int32.ofBitVec (BitVec.ofNat 32 (n4 b o))
  let n8 := fun b o => decodeLE (docRead m b o 8)
  let u := fun b o => (n8 b o).toUInt64
  let f := fun b o => F64.mk (u b o)
  let list {α : Type} (sz : Nat) (rd : Nat → Nat → α) (b o : Nat) (co : Nat := o + 8) : List α :=
    match ptrUnpack (n8 b o) with
    | .ptr ab ao => (List.range (n4 b co)).map fun k => rd ab (ao + sz * k)
    | _ => []
  let s := fun b o => match ptrUnpack (n8 b o) with
    | .ptr sb so => docRead m sb so (n4 b (o + 8))
    | _ => []
  let ints := fun b o => list 4 i b o
  let fs := fun b o k => (List.range k).map fun j => f b (o + 8 * j)
  let ti := fun b o => TextureInfo.mk (i b o) (i b (o + 4))
  let attrs := fun b o => list 24 (fun b o => (s b o, i b (o + 16))) b o
  let prim := fun b o =>
    let tg := match ptrUnpack (n8 b (o + 24)), ptrUnpack (n8 b (o + 32)) with
      | .ptr ab ao, .ptr cb co => (List.range (n4 b (o + 40))).map fun k =>
          match ptrUnpack (n8 ab (ao + 8 * k)) with
          | .ptr xb xo => (List.range (n4 cb (co + 4 * k))).map fun j =>
              (s xb (xo + 24 * j), i xb (xo + 24 * j + 16))
          | _ => []
      | _, _ => []
    {
      attributes := attrs b o, material := i b (o + 12), indices := i b (o + 16),
      mode := i b (o + 20), targets := tg : Primitive }
  {
    version := s b0 328, defaultScene := i b0 292
    extensionsUsed := list 16 s b0 296, extensionsRequired := list 16 s b0 312
    thumbnails := ints b0 280
    buffers := list 128 (fun b o => {
      byteLength := u b (o + 16), dataCount := u b (o + 32)
      -- block 0 is the input
      data := match ptrUnpack (n8 b (o + 24)) with
        | .ptr db d => if db = 0 then .borrowed 0 d else .bytes (docRead m db d (n8 b (o + 32)))
        | _ => .bytes [] }) b0 40
    bufferViews := list 128 (fun b o => ⟨i b (o + 16), u b (o + 24), u b (o + 32), (n4 b (o + 40)).toUInt32, i b (o + 44)⟩) b0 56
    accessors := list 416 (fun b o => {
      bufferView := i b (o + 16), byteOffset := u b (o + 24),
      normalized := i b (o + 32), componentType := i b (o + 36), count := u b (o + 40),
      type := i b (o + 48), minValues := list 8 f b (o + 56), maxValues := list 8 f b (o + 72),
      sparse := ⟨i b (o + 88), i b (o + 92), ⟨u b (o + 96), i b (o + 104), i b (o + 108)⟩, ⟨i b (o + 184), u b (o + 192)⟩⟩ }) b0 8
    meshes := list 120 (fun b o => ⟨list 120 prim b (o + 16)⟩) b0 88
    nodes := list 376 (fun b o => ⟨i b (o + 16), i b (o + 20), i b (o + 24), i b (o + 28), i b (o + 32), ints b (o + 40), ints b (o + 56)⟩) b0 104
    materials := list 696 (fun b o => {
      emissiveFactor := fs b (o + 16) 3, alphaMode := s b (o + 40),
      alphaCutoff := f b (o + 56), lods := ints b (o + 72),
      pbr := ⟨fs b (o + 88) 4, ti b (o + 120), f b (o + 200), f b (o + 208), ti b (o + 216)⟩,
      normalTexture := ⟨i b (o + 368), i b (o + 372), f b (o + 376)⟩,
      occlusionTexture := ⟨i b (o + 456), i b (o + 460), f b (o + 464)⟩,
      emissiveTexture := ti b (o + 544) }) b0 72
    textures := list 96 (fun b o => ⟨i b (o + 16), i b (o + 20)⟩) b0 120
    samplers := list 104 (fun b o => ⟨i b (o + 16), i b (o + 20), i b (o + 24), i b (o + 28)⟩) b0 168
    images := list 176 (fun b o => ⟨i b (o + 56)⟩) b0 136
    skins := list 112 (fun b o => ⟨i b (o + 16), i b (o + 20), ints b (o + 24)⟩) b0 152
    animations := list 120 (fun b o =>
      ⟨list 176 (fun b o => ⟨i b o, i b (o + 8), s b (o + 16)⟩) b (o + 16),
       list 96 (fun b o => ⟨i b o, i b (o + 4), s b (o + 8)⟩) b (o + 32)⟩) b0 24
    cameras := list 312 (fun b o => ⟨s b (o + 16),
      ⟨f b (o + 32), f b (o + 40), f b (o + 48), f b (o + 56)⟩,
      ⟨f b (o + 136), f b (o + 144), f b (o + 152), f b (o + 160)⟩⟩) b0 184
    scenes := list 120 (fun b o => ⟨ints b (o + 16), ints b (o + 32)⟩) b0 200
    lights := list 232 (fun b o => ⟨s b (o + 48), f b (o + 64)⟩) b0 216
    audioSources := list 128 (fun b o => ⟨i b (o + 32)⟩) b0 248
    audioEmitters := list 264 (fun b o => ⟨i b (o + 184)⟩) b0 232 }

/-- The BIN chunk of the `mdl` cases. -/
def testBin (n : Nat) : List UInt8 := (List.range n).map fun i => (i * 31 + 7).toUInt8

/-- `tg3__parse_from_json` on the document `bs`, without callbacks or
    validation. `bin`: `-` for a `.gltf` file, `n` for a GLB file without a BIN
    chunk, otherwise the size of the chunk. -/
def modelMiniC (bin : String) (req bud : Nat) (bs : List UInt8) : String :=
  let binN := bin.toNat?.getD 0
  let ctx := encodeLE 8 (ptrPack (.ptr 1 0)) ++ List.replicate 8 0 ++ encodeLE 4 req ++
    List.replicate 244 0 ++ encodeLE 8 (if bin.toNat?.isSome then ptrPack (.ptr 3 0) else 0) ++
    encodeLE 8 binN ++ encodeLE 4 (if bin == "-" then 0 else 1) ++ List.replicate 4132 0
  let m0 : Mem := fun b =>
    if b = 0 then some bs
    else if b = 1 then some (List.replicate 80 0)
    else if b = 2 then some (List.replicate 24 0)
    else if b = 3 then some (testBin (max 8 binN))
    else if b = 4 then some ctx
    else if b = 5 then some (List.replicate 536 0x11)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
    else if b = extBlockId then some (extMk [] [])
    else if b = 4096 then some Gen.literals else none
  let run := fun f args m => callFunc Gen.prog 5000000 f args m
  match run Gen.fid_tg3json__parse_impl
      [.ptr 0 0, .int IntTy.u64 bs.length, .int IntTy.u64 100000, .int IntTy.u64 0,
       .int IntTy.u64 0, .int IntTy.u64 0, .int IntTy.i32 0, .ptr 2 0, .ptr 3 0] m0 with
  | .ok (some (.int _ 1), m1) =>
    match run Gen.fid_tg3__arena_init
        [.ptr 1 0, .int IntTy.u64 bud, .int IntTy.u64 0, .int IntTy.u32 1] m1 with
    | .ok (_, m2) =>
      match run Gen.fid_tg3__model_init [.ptr 5 0] m2 with
      | .ok (_, m3) =>
        match run Gen.fid_tg3__parse_from_json [.ptr 4 0, .ptr 2 0, .ptr 5 0] m3 with
        | .ok (some (.int _ r), m) =>
          let e := decodeLE (docRead m 4 284 4)
          let oom := decodeLE (docRead m 4 288 4)
          if e = 0 ∧ oom = 0 then s!"{r} " ++ showModel (readModel m 5) else s!"{r} E{e}{oom}"
        | .ub => "UB"
        | _ => "ERR"
      | _ => "INITERR"
    | _ => "INITERR"
  | _ => "NODOC"

def modelSpec (bin : String) (req : Nat) (bs : List UInt8) : String :=
  match Json.parseDocument false bs with
  | none => "NODOC"
  | some doc =>
    match FromJson.fromJson (if bin == "-" then none else some (bin.toNat?.map fun n => { bytes := testBin n })) (fun _ _ => none) (req % 2 = 1) doc with
    | none => "E"
    | some mo => "0 " ++ showModel mo

/-- The options of an `entry` line: `none` for a null pointer, otherwise
    required sections, strictness, index and range validation, `parse_float32`,
    the memory budget, and optionally the size limit for external files and
    `borrow_input_buffers`. -/
def entryOpts (s : String) : Option (List Nat) :=
  if s == "n" then none else some ((s.splitOn ",").map String.toNat!)

/-- Callbacks of a `cbf` line: which are set (1 `read_file`, 2 `free_file`,
    4 the stream callbacks), base directory or file name, and the script. -/
structure CbArg where
  flags : Nat := 0
  dir : Option (List UInt8) := none
  script : List UInt8 := []

/-- An entry point (`tg3__parse_{json,glb,auto,file}_core`) in MiniC. -/
def entrySetup (kind : String) (opt : Option (List Nat)) (bs : List UInt8) (es : Val) (cb : CbArg := {}) : Mem × Nat × List Val :=
  let o := (opt.getD []).toArray
  let fn := fun k => encodeLE 8 (if cb.flags / k % 2 = 1 then ptrPack (.ptr 11 0) else 0)
  let ob : List UInt8 := encodeLE 4 o[0]! ++ encodeLE 4 o[1]! ++ encodeLE 8 o[5]! ++ encodeLE 8 0 ++ encodeLE 4 1 ++
    List.replicate 44 (0 : UInt8) ++ fn 1 ++ fn 2 ++ List.replicate 80 (0 : UInt8) ++
    encodeLE 8 (if cb.flags / 4 % 2 = 1 then ptrPack (.ptr 8 0) else 0) ++ List.replicate 32 (0 : UInt8) ++ encodeLE 4 (o.getD 7 0) ++
    encodeLE 4 o[4]! ++ encodeLE 4 o[2]! ++ encodeLE 4 o[3]! ++ encodeLE 8 (o.getD 6 0)
  let m0 : Mem := fun b =>
    if b = 0 then some bs
    else if b = 1 then some (List.replicate 4416 0x11)
    else if b = 2 then some (List.replicate 24 0x11)
    else if b = 3 then some (List.replicate 312 0x11)
    else if b = 4 then some (List.replicate 48 0x11)
    else if b = 5 then some (List.replicate 536 0x11)
    else if b = 6 then some ob
    else if b = 7 then cb.dir.map (· ++ [0])
    else if b = 8 then some ((List.replicate 15 (encodeLE 8 (ptrPack (.ptr 11 0)))).flatten ++ encodeLE 8 0)
    else if b = 9 then some (List.replicate 16 0x11)
    else if b = extBlockId then some (extMk [] cb.script)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
    else if b = 4096 then some Gen.literals else none
  let dl : List Val := match cb.dir with
    | some d => [.ptr 7 0, .int IntTy.u32 d.length]
    | none => [.null, .int IntTy.u32 0]
  let tl : List Val := [.ptr 5 0, es, .ptr 0 0, .int IntTy.u64 bs.length] ++ dl ++ [if opt.isSome then .ptr 6 0 else .null]
  let sc : List Val := [.ptr 1 0, .ptr 2 0, .ptr 3 0]
  match kind with
    | "j" => (m0, Gen.fid_tg3__parse_json_core, sc ++ tl)
    | "g" => (m0, Gen.fid_tg3__parse_glb_core, sc ++ [Val.ptr 4 0] ++ tl)
    | "f" => (m0, Gen.fid_tg3__parse_file_core, sc ++ [Val.ptr 4 0, Val.ptr 9 0, Val.ptr 5 0, es] ++ dl ++ [Val.ptr 6 0])
    | _ => (m0, Gen.fid_tg3__parse_auto_core, sc ++ [Val.ptr 4 0] ++ tl)

def entryRun (kind : String) (opt : Option (List Nat)) (bs : List UInt8) (cb : CbArg := {}) : Option (Nat × Mem) × String :=
  let (m0, f, vs) := entrySetup kind opt bs .null cb
  match callFunc Gen.prog 5000000 f vs m0 with
  | .ok (some (.int _ r), m) => (some (r, m), if r = 0 then "0 " ++ showModel (readModel m 5) else s!"E{r}")
  | .ub => (none, "UB")
  | _ => (none, "ERR")

def entryMiniC (kind : String) (opt : Option (List Nat)) (bs : List UInt8) : String := (entryRun kind opt bs).2

/-- Open files and unused script after a run with callbacks. -/
def extState (m : Mem) : String :=
  let b := (m extBlockId).getD []
  s!"X {decodeLE (b.take 4)} {b.length - extHead b}"

/-- The same run with real error reporting (`execP`): result, then the error
    stack. Literal messages are shown; of a formatted one only that it is one,
    since `tg3__format_error` is not modelled. -/
def entryPush (kind : String) (opt : Option (List Nat)) (bs : List UInt8) (cb : CbArg := {}) : String :=
  let (m0, f, vs) := entrySetup kind opt bs (.ptr errBlockId 0) cb
  let h0 : Mem := fun b => if b = errBlockId then some (List.replicate 32 0)
    else if b = fmtBlockId then some (List.replicate 1024 0x11)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000) else none
  let ω : Nat → Fmt := fun k => ⟨List.replicate 1024 0x78, 7 + k % 2000, List.length_replicate .., by omega⟩
  let ix := List.range vs.length
  match execP Gen.prog ω 5000000 ⟨frameLocals ix vs, m0, false⟩ ⟨h0, 0, []⟩ (.call (some 0) f (ix.map .var)) with
  | .ok (_, s, E) =>
    let r := match s.locals 0 with | some (.int _ r) => toString r | _ => "?"
    let sb := (E.mem errBlockId).getD []
    let u32 := fun (b : List UInt8) o => decodeLE ((b.drop o).take 4)
    let ptr := fun (b : List UInt8) o => ptrUnpack (decodeLE ((b.drop o).take 8))
    let str := fun v => match v with
      | .null => "N"
      | .ptr b o => if b = 4096 then hexOf ((Gen.literals.drop o).takeWhile (· ≠ 0)) else "F"
      | _ => "?"
    let ents := match ptr sb 0 with | .ptr b _ => (E.mem b).getD [] | _ => []
    let show1 := fun i =>
      let e := (ents.drop (32 * i)).take 32
      s!" {u32 e 0},{u32 e 4},{IntTy.i64.toInt (decodeLE ((e.drop 24).take 8))},{str (ptr e 8)},{str (ptr e 16)}"
    let keys := (List.range (u32 sb 8)).map fun i => (u32 ents (32 * i), u32 ents (32 * i + 4))
    s!"{r} {u32 sb 16} {u32 sb 20} {u32 sb 8}{String.join ((List.range (u32 sb 8)).map show1)}{if keys = E.log then "" else " LOGBAD"}"
  | .ub => "UB"
  | _ => "ERR"

/-- What the T6 theorems say about `TG3_OK`: `0` and the model, or `E`. -/
def entrySpec (kind : String) (opt : Option (List Nat)) (bs : List UInt8) (files : FromJson.Files := fun _ _ => none) : String :=
  let o := (opt.getD [1, 0, 1, 1, 0, 0]).toArray
  let vo : Validate.Options := ⟨o[2]! != 0, o[3]! != 0, if o[1]! == 1 then .strict else .permissive⟩
  let text := fun (bin : FromJson.Bin) (src : List UInt8) =>
    match Json.parseDocument (o[4]! = 1) src with
    | none => "E"
    | some doc => match FromJson.fromJson bin files (o[0]! % 2 = 1) doc with
      | none => "E"
      | some mo => if Validate.validate vo mo = .ok then "0 " ++ showModel mo else "E"
  let glb := kind == "g" || (kind == "a" && bs.take 4 == [0x67, 0x6C, 0x54, 0x46])
  if glb then
    match Glb.parseFrame bs with
    | .error _ => "E"
    | .ok f => text (some (if f.hasBin then some { bytes := (bs.drop f.binOff).take f.binLen, loan := if o.getD 7 0 = 0 then none else some (0, f.binOff) } else none)) ((bs.drop f.jsonOff).take f.jsonLen)
  else text none bs

/-- `tg3__parse_string`, the array parsers and `tg3__parse_number_to_fixed` on
    member "k" of a document, with model memory from an arena of `bud` bytes
    (one block per allocation). Prints the result, the two context flags, the
    element count and the stored elements. -/
def arenaField (kind : String) (req : Bool) (bud : Nat) (bs : List UInt8) : String :=
  let m0 : Mem := fun b =>
    if b = 0 then some bs
    else if b = 1 then some (List.replicate 80 0)
    else if b = 2 then some (List.replicate 24 0)
    else if b = 3 then some (List.replicate 8 0)
    else if b = 4 then some (encodeLE 8 (ptrPack (.ptr 1 0)) ++ List.replicate 288 0)
    else if b = 5 then some (encodeLE 8 0 ++ List.replicate 24 0x11)
    else if b = 6 then some [107, 0]
    else if b = 7 then some (List.replicate 4 0x11)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
    else if b = 4096 then some Gen.literals else none
  let i32 := fun n => Val.int IntTy.i32 n
  let sentinel := 0x11111111
  let ptrAt := fun (m : Mem) b o => ptrUnpack (decodeLE (docRead m b o 8))
  let strAt := fun (m : Mem) b o =>
    let n := decodeLE (docRead m b (o + 8) 4)
    match ptrAt m b o with
    | .ptr sb so => "s" ++ hexOf (docRead m sb so (n + 1))
    | _ => s!"N{n}"
  let minic := match callFunc Gen.prog 5000000 Gen.fid_tg3json__parse_impl
      [.ptr 0 0, .int IntTy.u64 bs.length, .int IntTy.u64 100000,
       .int IntTy.u64 0, .int IntTy.u64 0, .int IntTy.u64 0, i32 0, .ptr 2 0, .ptr 3 0] m0 with
    | .ok (some (.int _ 1), m1) =>
      match callFunc Gen.prog fuel Gen.fid_tg3__arena_init
          [.ptr 1 0, .int IntTy.u64 bud, .int IntTy.u64 0, .int IntTy.u32 1] m1 with
      | .ok (_, m2) =>
        let flags := fun (m : Mem) => s!"{decodeLE (docRead m 4 284 4)} {decodeLE (docRead m 4 288 4)}"
        let r := i32 (if req then 1 else 0)
        if kind == "f" then
          match callFunc Gen.prog fuel Gen.fid_tg3__parse_number_to_fixed
              [.ptr 2 0, .ptr 6 0, .ptr 5 0, .int IntTy.u32 3] m2 with
          | .ok (_, m) => s!"{flags m} {decodeLE (docRead m 5 0 8)} {decodeLE (docRead m 5 8 8)} {decodeLE (docRead m 5 16 8)} {decodeLE (docRead m 5 24 8)}"
          | .ub => "UB"
          | _ => "ERR"
        else if kind == "s" then
          match callFunc Gen.prog fuel Gen.fid_tg3__parse_string
              [.ptr 4 0, .ptr 2 0, .ptr 6 0, .ptr 5 0, r, .ptr 6 0] m2 with
          | .ok (some (.int _ v), m) =>
            if decodeLE (docRead m 5 8 4) = sentinel then s!"{v} {flags m} U"
            else s!"{v} {flags m} {strAt m 5 0}"
          | .ub => "UB"
          | _ => "ERR"
        else
          let fid := match kind with
            | "n" => Gen.fid_tg3__parse_number_array
            | "i" => Gen.fid_tg3__parse_int_array
            | _ => Gen.fid_tg3__parse_string_array
          match callFunc Gen.prog fuel fid
              [.ptr 4 0, .ptr 2 0, .ptr 6 0, .ptr 5 0, .ptr 7 0, r, .ptr 6 0] m2 with
          | .ok (some (.int _ v), m) =>
            let n := decodeLE (docRead m 7 0 4)
            if n = sentinel then s!"{v} {flags m} U" else
            let es := match ptrAt m 5 0 with
              | .ptr ab ao => (List.range n).map fun i => " " ++ match kind with
                | "n" => toString (decodeLE (docRead m ab (ao + 8 * i) 8))
                | "i" => toString (decodeLE (docRead m ab (ao + 4 * i) 4))
                | _ => strAt m ab (ao + 16 * i)
              | _ => [" N"]
            s!"{v} {flags m} {n}{String.join es}"
          | .ub => "UB"
          | _ => "ERR"
      | _ => "INITERR"
    | _ => "NODOC"
  let A := Arena.init bud 0 1 100 100000000
  let str := fun (A : Arena) (s : Bytes) =>
    -- the JSON parser stores "" as a null pointer, which is not copied
    if s = [] then ("N0", false, A) else
    let (p, A') := A.alloc (s.length + 1)
    (if p.isSome then "s" ++ hexOf (s ++ [0]) else "N0", p.isNone, A')
  let spec := match Json.parseDocument false bs with
    | none => "NODOC"
    | some o =>
      if kind == "f" then
        let xs := (FromJson.toFixed o [107] 3).map Json.Binary64.toBits
        let old := [0, 0x1111111111111111, 0x1111111111111111, 0x1111111111111111]
        "0 0 " ++ " ".intercalate ((xs ++ old.drop xs.length).map toString)
      else if kind == "s" then
        match FromJson.field FromJson.toString? o [107] req with
        | .error => "0 1 0 U"
        | .absent => "1 0 0 N0"
        | .value s =>
          let (t, bad, _) := str A s
          if bad then "0 1 1 N0" else s!"1 0 0 {t}"
      else
        let arr := fun (w : Nat) (xs : List String) =>
          if xs = [] then "1 0 0 0 N"
          else if (A.alloc (w * xs.length)).1.isNone then "0 1 1 U"
          else s!"1 0 0 {xs.length} {" ".intercalate xs}"
        -- the element block is allocated before the elements are checked
        let bad := fun (w : Nat) => match FromJson.get? o [107] with
          | some (.array vs) => if (A.alloc (w * vs.length)).1.isNone then "0 1 1 U" else "0 1 0 U"
          | _ => "0 1 0 U"
        match kind with
        | "n" => match FromJson.field FromJson.toDoubles? o [107] req with
          | .error => bad 8
          | .absent => "1 0 0 0 N"
          | .value xs => arr 8 (xs.map fun (x : Json.Binary64) => toString x.toBits)
        | "i" => match FromJson.field FromJson.toInt32s? o [107] req with
          | .error => bad 4
          | .absent => "1 0 0 0 N"
          | .value xs => arr 4 (xs.map fun (x : Int) => toString (IntTy.i32.wrap x))
        | _ => match FromJson.field FromJson.toStrings? o [107] req with
          -- a member that is not an array is ignored without an error
          | .error => if (FromJson.get? o [107]).isNone then "0 1 0 U" else "0 0 0 U"
          | .absent => "1 0 0 0 N"
          | .value xs =>
            if xs = [] then "1 0 0 0 N" else
            let (p, A1) := A.alloc (16 * xs.length)
            if p.isNone then "0 1 1 U" else
            let vs := match FromJson.get? o [107] with | some (.array vs) => vs | _ => []
            let (out, oom, _) := vs.foldl (fun (acc : String × Bool × Arena) v =>
              match FromJson.toString? v with
              | none => (acc.1 ++ " N0", acc.2)
              | some s =>
                let (t, b, A') := str acc.2.2 s
                (acc.1 ++ " " ++ t, acc.2.1 || b, A')) ("", false, A1)
            let f := if oom then "1 1" else "0 0"
            s!"1 {f} {xs.length}{out}"
  s!"{minic} | {spec}"

/-! ### The writer -/

/-- The number lexemes of a JSON text, in order. -/
partial def lexemes (bs : List UInt8) (acc : Array (List UInt8)) : Array (List UInt8) :=
  match bs with
  | [] => acc
  | c :: r =>
    if c = 0x22 then
      let rec skip : List UInt8 → List UInt8
        | 0x5c :: _ :: r => skip r
        | 0x22 :: r => r
        | _ :: r => skip r
        | [] => []
      lexemes (skip r) acc
    else if c = 0x2d ∨ Json.isDigit c then
      let p := fun (b : UInt8) => Json.isDigit b || b == 0x2d || b == 0x2b || b == 0x2e || b == 0x45 || b == 0x65
      lexemes (r.dropWhile p) (acc.push (c :: r.takeWhile p))
    else lexemes r acc

partial def numbersOf (v : Json.Value) (acc : Array (Option Json.Binary64)) : Array (Option Json.Binary64) :=
  match v with
  | .int _ => acc.push none
  | .real x => acc.push (some x)
  | .array vs => vs.foldl (fun a v => numbersOf v a) acc
  | .object es => es.foldl (fun a e => numbersOf e.2 a) acc
  | _ => acc

/-- The JSON text in a file and its BIN chunk. -/
def docOf (bs : List UInt8) : Option (FromJson.Bin × List UInt8) :=
  if bs.take 4 == [0x67, 0x6C, 0x54, 0x46] then
    match Glb.parseFrame bs with
    | .error _ => none
    | .ok f => some (some (if f.hasBin then some { bytes := (bs.drop f.binOff).take f.binLen } else none),
        (bs.drop f.jsonOff).take f.jsonLen)
  else some (none, bs)

def readFull (bs : List UInt8) : Option Write.WModel := do
  let (bin, src) ← docOf bs
  Write.readDoc bin (fun _ _ => none) true (← Json.parseDocument false src)

/-- Without the extensions as they were read, like a model made by hand. -/
def stripExts (m : Write.WModel) : Write.WModel :=
  let s := fun (e : Write.Ext) => { e with exts := [] }
  { m with ext := s m.ext, nodes := m.nodes.map fun x => { x with ext := s x.ext }
           materials := m.materials.map fun x => { x with ext := s x.ext }
           scenes := m.scenes.map fun x => { x with ext := s x.ext } }

/-- What the writer makes of `m`. The texts of doubles are taken from `out`, the
    file that C wrote, if they are correct (`fmtOk`); all else is specified. -/
def writeSpec (o : Write.Options) (m : Write.WModel) (out : List UInt8) : String × List UInt8 :=
  let xs := numbersOf (Write.toJson o.defaults o.embed m) #[]
  let ls := match docOf out with | some (_, t) => lexemes t #[] | none => #[]
  let tbl := (xs.zip ls).foldl (fun (t : Std.HashMap Nat (List UInt8)) (x, l) =>
    match x with | some x => t.insertIfNew x.toBits l | none => t) {}
  let fmt := fun (x : Json.Binary64) => (tbl.get? x.toBits).getD (str "?")
  let ok := xs.all fun x => match x with
    | none => true
    | some x => match Json.parseNumber (fmt x) with
      | some (n, []) => match (Json.numberValue false n).bind FromJson.toDouble? with
        | some y => y.toBits == x.toBits
        | none => false
      | _ => false
  match Write.write fmt o m with
  | none => ("W", [])
  | some bs => ((if ok then "" else "BADFMT ") ++ hexOf bs, bs)

def writerLine (flags : Nat) (bs out : List UInt8) : String :=
  let bit := fun k => flags / 2 ^ k % 2 = 1
  let o : Write.Options := ⟨bit 0, bit 1, bit 2, bit 3, bit 4⟩
  match readFull bs with
  | none => "P"
  | some m =>
    let (s, b1) := writeSpec o (if bit 5 then stripExts m else m) out
    if s = "W" then s else
    match readFull b1 with
    | none => s ++ " P"
    | some m2 => let (s2, b2) := writeSpec o m2 out
      s ++ (if s2 = "W" then " W" else if b2 = b1 then " =" else " ~")

/-- Append, putc, append. Continue on allocation failure to test reuse.
    The harness uses short inputs, so power-of-two growth cannot overflow. -/
def bufferSpec (budget : Nat) (xs ys : Block) (byte : UInt8) : String := Id.run do
  let mut rem := budget
  let mut cap := 0
  let mut data : Block := []
  let mut status := ""
  for chunk in [xs, [byte], ys] do
    let needed := data.length + chunk.length + 1
    if !chunk.isEmpty && needed > cap then
      let nc := max 8 (2 ^ (Nat.log2 (needed - 1) + 1))
      if nc > rem then
        status := status ++ "0"
        continue
      rem := rem - nc
      cap := nc
    data := data ++ chunk
    status := status ++ "1"
  return s!"{status} {cap} {rem} " ++ (if cap = 0 then "-" else hexOf (data ++ [0]))

def bufferRun (budget : Nat) (xs ys : Block) (byte : UInt8) : String := Id.run do
  let mut m : Mem := fun b => if b = 0 then some xs else if b = 1 then some ys
    else if b = 2 then some (List.replicate 32 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 budget) else none
  let append (src n : Nat) := (Gen.fid_tg3json__buf_append,
    [Val.ptr 2 0, .ptr src 0, .int IntTy.u64 n])
  let mut status := ""
  for (fid,args) in [append 0 xs.length, (Gen.fid_tg3json__buf_putc,
      [.ptr 2 0, .int IntTy.i8 byte.toNat]), append 1 ys.length] do
    match callFunc Gen.prog fuel fid args m with
    | .ok (some (.int _ r), m') =>
      m := m'
      status := status ++ toString r
    | _ => return "ERR"
  let some blk := m 2 | return "DEAD"
  let some (_,rem) := readAllocMeta m | return "META"
  let ptr := decodeLE ((blk.drop 8).take 8)
  let n := decodeLE ((blk.drop 16).take 8)
  let cap := decodeLE ((blk.drop 24).take 8)
  let live := [100,101,102].filter fun b => (m b).isSome
  let pre := s!"{status} {cap} {rem} "
  if ptr = 0 then return if n = 0 && cap = 0 && live.isEmpty then pre ++ "-" else "LEAK"
  let b := (ptr - 1) / 4294967296
  if live != [b] || ptr != ptrPack (.ptr b 0) then return "BADPTR"
  let some data := m b | return "DEAD"
  if data.length != cap || n >= cap then return "BOUNDS"
  return pre ++ hexOf (data.take (n+1))

/-- Oracle block for `.dtoa` built from the REAL bit patterns in `xs` and the
    number lexemes `ls` of the reference output. Records are
    `bits (8 LE bytes) ++ len (1 byte) ++ token`. -/
def serOracle (xs : Array (Option Json.Binary64)) (ls : Array (List UInt8)) : Block :=
  (List.range xs.size).foldl (fun acc i =>
    match xs[i]?, ls[i]? with
    | some (some x), some l =>
      if l.length < 64 then acc ++ encodeLE 8 x.toBits ++ [l.length.toUInt8] ++ l else acc
    | _, _ => acc) []

/-- Match the optional extension removal in run_writer. The arrays are
    arena slices, so update each entry in its original block. -/
private def stripWriterExts (m : Mem) : Mem := Id.run do
  let clear (mem : Mem) (b off : Nat) : Mem :=
    let buf := (mem b).getD []
    mem.upd b (buf.take (off+8) ++ List.replicate 12 0 ++ buf.drop (off+20))
  let mut mem := clear m 5 464
  for (field,stride,ext) in [(104,376,304),(72,696,624),(200,120,48)] do
    if let .ptr b off := ptrUnpack (decodeLE (docRead m 5 field 8)) then
      for i in [:decodeLE (docRead m 5 (field+8) 4)] do
        mem := clear mem b (off+stride*i+ext)
  return mem

/-- Independently parse and write through the translated public entry.
    Only the decimal token table comes from the reference output. -/
private def writerPass (o : Write.Options) (strip : Bool) (bs ref : Block) :
    String × Block := Id.run do
  let (m0,parse,args) := entrySetup "a" (some [1,0,0,0,0,1073741824]) bs .null
  let .ok (some (.int _ code),parsed) := callFunc Gen.prog 5000000 parse args m0
    | return ("PARSE_EXECFAIL",[])
  if code != 0 then return ("P",[])
  let model := if strip then stripWriterExts parsed else parsed
  let some (first,_) := readAllocMeta model | return ("META",[])
  let sentinel := List.replicate 8 (0xa5 : UInt8)
  let m := ((model.upd 12 (WriteOptions.bytes o)).upd 13 sentinel).upd 14 sentinel
  let .ok (some (.int _ r),out) := callFunc Gen.prog 200000000 Gen.fid_tg3_write_to_memory
      [.ptr 5 0,.null,.ptr 13 0,.ptr 14 0,.ptr 12 0] m | return ("WRITE_EXECFAIL",[])
  let some (last,_) := readAllocMeta out | return ("META",[])
  let live := (List.range (last-first)).map (first+·) |>.filter (fun x => (out x).isSome)
  let ptr := ptrUnpack (decodeLE (docRead out 13 0 8))
  let len := decodeLE (docRead out 14 0 8)
  if r != 0 then
    if ptr != .null || len != 0 || live != [] then return ("DIRTY",[])
    return ("W",[])
  let .ptr b 0 := ptr | return ("BADPTR",[])
  let some data := out b | return ("DEAD",[])
  if live != [b] || data.length != len then return ("OWNERSHIP",[])
  return (hexOf data,data)

def writerMiniC (flags : Nat) (bs ref : Block) : String := Id.run do
  let bit := fun k => flags / 2 ^ k % 2 = 1
  let o : Write.Options := ⟨bit 0,bit 1,bit 2,bit 3,bit 4⟩
  let (s,first) := writerPass o (bit 5) bs ref
  if first == [] then return s
  let (t,second) := writerPass o false first ref
  if second == [] then return s ++ " " ++ t
  return s ++ (if first == second then " =" else " ~")

def serRun (budget : Nat) (mode : Nat) (indRaw : Nat) (bs oblk : Block) : String := Id.run do
  let m0 : Mem := fun b =>
    if b = 0 then some bs
    else if b = 2 then some (List.replicate 24 0)
    else if b = 3 then some (List.replicate 8 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
    else if b = 4096 then some Gen.literals else none
  let r1 := callFunc Gen.prog 5000000 Gen.fid_tg3json__parse_impl
      [.ptr 0 0, .int IntTy.u64 bs.length, .int IntTy.u64 100000,
       .int IntTy.u64 0, .int IntTy.u64 0, .int IntTy.u64 0,
       .int IntTy.i32 0, .ptr 2 0, .ptr 3 0] m0
  let some (v, m1) := (match r1 with
    | .ok (some vv, mm) => some (vv, mm)
    | _ => none) | return "P"
  if v != .int IntTy.i32 1 then return "P"
  let some (next, _) := readAllocMeta m1 | return "META"
  let next0 := next
  let outB := 3000000000
  let m1' := (m1.upd allocMetaBlockId (encodeLE 8 next0 ++ encodeLE 8 budget)).upd 4
    (List.replicate 8 0) |>.upd outB (List.replicate 8 0)
  let (fid, args) := if mode = 0 then (Gen.fid_tg3json_stringify, [Val.ptr 2 0, .ptr outB 0])
    else (Gen.fid_tg3json_stringify_pretty, [Val.ptr 2 0, .int IntTy.i32 indRaw, .ptr outB 0])
  match callFunc Gen.prog 200000000 fid args m1' with
  | .ok (some rv, m2) =>
    let some mb := m2 allocMetaBlockId | return "META"
    let next1 := decodeLE (mb.take 8)
    let liveIds := (List.range (next1 - next0)).map (fun i => next0 + i) |>.filter (fun id => (m2 id).isSome)
    let some olb := m2 outB | return "OLB"
    let olen := decodeLE olb
    if let .ptr d 0 := rv then
      let some data := m2 d | return "DEAD"
      let tok := if olen = 0 then "." else hexOf (data.take olen)
      let nul := if data[olen]? = some (0 : UInt8) then "" else " NULBAD"
      let leak := if liveIds = [d] then "" else " LEAK"
      s!"1 {olen} {tok}" ++ nul ++ leak
    else
      let lenbad := if olen = 0 then "" else " LENBAD"
      let leak := if liveIds = [] then "" else " LEAK"
      ("0 0 -" ++ lenbad) ++ leak
  | .ub => "UB"
  | .timeout => "TIMEOUT"
  | _ => "ERR"

def serSpec (budget : Nat) (mode : Nat) (indRaw : Nat) (oblk : Block) (v : Json.Value)
    (minic : String) : String :=
  if budget ≥ 1000000 then
    let wInd := if mode = 0 then 0 else if IntTy.i32.toInt indRaw ≤ 0 then 0 else (IntTy.i32.toInt indRaw).toNat
    let txt := Write.dump (fun x => (dtoaFind oblk x.toBits).getD []) wInd 0 v
    s!"1 {txt.length} {if txt.isEmpty then "." else hexOf txt}"
  else
    (if minic.contains "LEAK" || minic.contains "BAD" then "FLAGBAD" else minic)

/-- The caller owns the output cell. Each translated append must release
    its own temporary, including when the allocator fails mid-loop. -/
def stackArrayLine (budget count : Nat) : String :=
  let xs := (List.range count).map (fun i => Int.ofNat i - 7)
  let src := xs.flatMap (fun x => encodeLE 4 (IntTy.i32.wrap x))
  let mem : Mem := fun b =>
    if b = 1 then some src
    else if b = stackBlockBase then some (List.replicate 24 0)
    else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 budget)
    else none
  let args := [Val.ptr 1 0, .int IntTy.u32 count, .ptr stackBlockBase 0]
  let cost := if count = 0 then 0 else 192 + 24 * count * (count - 1)
  let spec := if budget < cost then "0" else "1 " ++ docShow (.array (xs.map Json.Value.int))
  -- Observe the raw outer frame so its own cleanup cannot hide a leak
  -- in one of the nested callS statements.
  let actual := match callFunc Gen.prog fuel Gen.fid_tg3__json_from_int_array args mem with
    | .ok (ret, out) =>
      let live := ((List.range count).filter fun i => (out (100+i)).isSome).length
      if (out stackBlockBase).isNone || (out (stackBlockBase+1)).isSome ||
          out 1 != some src then "FRAME"
      else match ret with
        | some (.int _ 0) => if live = 0 then "0" else "LEAK"
        | some (.int _ 1) =>
          if live = min 1 count then "1 " ++ docWalk 3 out stackBlockBase 0 else "LEAK"
        | _ => "BADRETURN"
    | _ => "EXECFAIL"
  s!"{actual} | {spec}"

namespace MemberTest
open Json

private def word (x : Nat) := encodeLE 8 x
private def ptr (b : Nat) := word (ptrPack (.ptr b 0))
private def zeros (n : Nat) : Block := List.replicate n 0
private def stringField (b : Nat) := ptr b ++ word 1
private def leaf (tag bits : Nat) := word tag ++ word bits ++ zeros 64
private def halfBits := 4602678819172646912
private def oneBits := 4607182418800017408

private def dataSize (mode : Nat) := if mode = 0 then 0 else if mode ≥ 4 then mode-4 else 4
private def typeCode (mode : Nat) : Int32 := [65,3,2,4,-1,34,35,36].getD (mode%8) 0
private def record (id mode : Nat) : Block := Id.run do
  let u := encodeLE 4
  let name := stringField 1
  let ex := zeros 56 ++ stringField 2
  let noneExt := zeros 72
  let active := if mode = 1 then name else zeros 16
  let uri := if mode = 0 then zeros 16 else stringField 2
  let ext := if mode = 1 then ex else noneExt
  let idx (n : Nat) := u (if mode = 1 then n else 4294967295)
  if id = 340 then
    return active ++ zeros 40 ++ idx 3 ++ zeros 4 ++ active ++ uri ++ zeros 8 ++ ext
  if id = 341 then
    return active ++ idx 9729 ++ idx 9728 ++
      (if mode = 1 then u 33071 ++ u 33648 else u 10497 ++ u 10497) ++ ext
  if id = 342 then
    return active ++ idx 0 ++ u (if mode = 0 then 4294967295 else 2) ++ ext
  if id = 343 then return active ++ uri ++ idx 0 ++ zeros 4 ++ active ++ ext
  if id = 344 then return uri ++ active ++ ext
  if id = 331 then
    return (if mode = 1 then name else zeros 16) ++ word (if mode = 2 ∨ mode = 3 then 17 else 0) ++
      (if mode = 0 then zeros 8 else ptr 13) ++ word (dataSize mode) ++
      (if mode = 2 then stringField 2 else zeros 16) ++ noneExt
  if id = 332 then
    return (if mode = 1 then name else zeros 16) ++ word 2 ++ word (if mode = 1 then 8 else 0) ++
      word (if mode = 3 then 2^64-1 else 12) ++
      (if mode = 1 then u 4 ++ u 34962 ++ zeros 8 ++ ex else zeros 16 ++ noneExt)
  let sparse := if mode = 1 ∨ mode = 2 then
      u 1 ++ u 1 ++ word 0 ++ u 2 ++ u 5123 ++ (if mode = 2 then ex else noneExt) ++
      word 3 ++ word 0 ++ noneExt ++ noneExt
    else zeros 256
  return (if mode = 3 then name ++ word 4 ++ word 8 ++ u 1 else
      zeros 16 ++ word 4294967295 ++ zeros 12) ++ u 5126 ++ word 3 ++ word (wrap32 (typeCode mode)) ++
    (if mode = 3 then ptr 14 ++ word 1 ++ ptr 14 ++ word 2 else zeros 32) ++ sparse ++ noneExt

private def memory (id mode budget : Nat) : Mem :=
  let values := leaf 0 0 ++ leaf 1 4294967294 ++ leaf 2 (IntTy.i64.wrap (-9)) ++
    leaf 3 halfBits ++ word 4 ++ zeros 8 ++ stringField 1 ++ zeros 48 ++
    leaf 5 0 ++ leaf 6 0 ++ leaf 7 0
  let kv := stringField 1 ++ leaf 1 4294967294 ++ stringField 1 ++
    word 5 ++ zeros 24 ++ ptr 3 ++ word 8 ++ zeros 32 ++
    (if mode = 4 then zeros 16 else stringField 2) ++ leaf 4 0
  let root := if id >= 326 then leaf 2 (IntTy.i64.wrap (-9)) else
    word (if mode = 5 then 8 else 7) ++ zeros 40 ++ ptr 4 ++ word 3 ++ zeros 16
  let ex := stringField 2 ++ word 4 ++ zeros 8 ++ stringField 1 ++ zeros 48 ++
    stringField 2 ++ leaf 2 (IntTy.i64.wrap (-9))
  let ee := ptr 5 ++ ptr 6 ++ word 2 ++ zeros 32 ++ stringField 1
  let asset := (if mode = 1 || mode = 2 then
      stringField 1 ++ (if mode = 1 then ptr 11 else zeros 8) ++ word 3 ++
      ptr 2 ++ word (if mode = 1 then 1 else 0) ++ stringField 1 else zeros 64) ++
    (if mode = 1 || mode = 3 then ee else zeros 72)
  let ti := word (if mode = 0 then 4294967295 else 3) ++
    (if id = 326 then [] else word (if mode = 3 then halfBits else oneBits)) ++ ee
  fun b => match b with
    | 1 => some [107,0]
    | 2 => some [88,0]
    | 3 => some values
    | 4 => some kv
    | 5 => some root
    | 6 => some ex
    | 7 => some ee
    | 8 => some ti
    | 9 => some (encodeLE 4 4 ++ encodeLE 4 (IntTy.i32.wrap (-7)))
    | 10 => some asset
    | 11 => some [65,0,66,0]
    | 12 => some (record id mode)
    | 13 => some [0,255,1,2]
    | 14 => some (word halfBits ++ word oneBits)
    | 4096 => some Gen.literals
    | _ => if b = stackBlockBase then some (word (if id = 330 then 0 else 6) ++ zeros 16)
           else if b = allocMetaBlockId then some (word 100 ++ word budget) else none

private def arguments (id mode : Nat) : List Val :=
  let root := Val.ptr stackBlockBase 0
  let input (b : Nat) : Val := if mode = 0 then .null else .ptr b 0
  match id with
  | 315 => [root,.ptr 2 0,.ptr 1 0,.int IntTy.i32 (if mode = 0 then 4294967295 else 3)]
  | 322 => [root,.ptr 2 0,.ptr 1 0,input 9,.int IntTy.u32 (if mode = 2 then 0 else 2)]
  | 324 => [input 5,root]
  | 325 => [root,input 7]
  | 331 => [.ptr 12 0,.int IntTy.i32 (if mode = 2 then 1 else 0),
      .int IntTy.i32 (if mode = 3 then 0 else 1),root]
  | 340 => [.ptr 12 0,.int IntTy.i32 (if mode = 2 then 1 else 0),
      .int IntTy.i32 (if mode = 2 then 1 else 0),root]
  | 332 | 333 | 341 | 342 | 343 | 344 => [.ptr 12 0,.int IntTy.i32 (if mode = 2 then 1 else 0),root]
  | 330 => [.ptr 10 0,.int IntTy.i32 (if mode = 2 then 1 else 0),root]
  | _ => [root,.ptr 1 0,.ptr 8 0,.int IntTy.i32 (if mode = 2 then 1 else 0)]

-- Cumulative allocation budget, without refunds. Each new member grows
-- storage, copies a terminated key and allocates a 24-byte value cell.
private def grow (n : Nat) := if n = 0 then 192 else 48*n
private def cost (es : List (Json.Bytes × Value)) : Nat :=
  (es.zipIdx.map fun ((k,_),i) => grow i + k.length + 1 + 24).sum

-- These fixtures have no duplicate keys, so sum the allocation sizes
-- directly from the output tree, including nested arrays and objects.
private def treeCost : Nat → Value → Nat
  | 0, _ => 0
  | f+1, .object es => cost es + (es.map fun e => treeCost f e.2).sum
  | f+1, .array vs => ((List.range vs.length).map grow).sum + (vs.map (treeCost f)).sum
  | _+1, .string bs => bs.length + 1
  | _, _ => 0

private def expectedRecord (id mode : Nat) : Value × Nat := Id.run do
  let key := str "k"
  let ext : Write.Ext := {id := str "X"}
  let wd := mode == 2
  let active := if mode = 1 then key else []
  let uri := if mode = 0 then [] else str "X"
  let extra : Write.Ext := if mode = 1 then ext else {}
  let idx (n : Int32) := if mode = 1 then n else -1
  if id = 340 then
    let doc := Write.wImage {name := active, uri, mimeType := active, bufferView := idx 3, ext := extra}
    return (doc,treeCost 8 doc)
  if id = 341 then
    let doc := Write.wSampler wd {name := active, ext := extra, core := {
      minFilter := idx 9729, magFilter := idx 9728,
      wrapS := if mode = 1 then 33071 else 10497, wrapT := if mode = 1 then 33648 else 10497}}
    return (doc,treeCost 8 doc)
  if id = 342 then
    let doc := Write.wTexture {name := active, ext := extra, core := {
      sampler := idx 0, source := if mode = 0 then -1 else 2}}
    return (doc,treeCost 8 doc)
  if id = 343 then
    let doc := Write.wAudioSource {name := active, uri, mimeType := active, bufferView := idx 0, ext := extra}
    return (doc,treeCost 8 doc)
  if id = 344 then
    let doc := Write.wFile {uri, mimeType := active, ext := extra}
    return (doc,treeCost 8 doc)
  if id = 331 then
    let n := dataSize mode
    let buf : Write.WBuffer := {name := if mode = 1 then key else []
                                uri := if mode = 2 then str "X" else []
                                core := {byteLength := if mode = 2 ∨ mode = 3 then 17 else 0
                                         dataCount := n.toUInt64
                                         data := .bytes ([0,255,1,2].take n)}}
    let doc := Write.wBuffer (mode != 3) buf
    let tmp := if mode ≠ 2 ∧ mode ≠ 3 ∧ n > 0 then 37 + 2*(4*((n+2)/3)+1) else 0
    return (doc,treeCost 8 doc + tmp)
  if id = 332 then
    let bv : Write.WBufferView := {
      name := if mode = 1 then key else []
      core := {buffer := 2, byteLength := if mode = 3 then UInt64.ofNat (2^64-1) else 12
               byteOffset := if mode = 1 then 8 else 0
               byteStride := if mode = 1 then 4 else 0
               target := if mode = 1 then 34962 else 0}
      ext := if mode = 1 then ext else {} }
    let doc := Write.wBufferView wd bv
    return (doc,treeCost 8 doc)
  let acc : Write.WAccessor := {
    name := if mode = 3 then key else []
    core := {componentType := 5126, count := 3, type := typeCode mode
             bufferView := if mode = 3 then 4 else -1
             byteOffset := if mode = 3 then 8 else 0
             normalized := if mode = 3 then 1 else 0
             minValues := if mode = 3 then [F64.half] else []
             maxValues := if mode = 3 then [F64.half,F64.one] else []
             sparse := if mode = 1 ∨ mode = 2 then
               {isSparse := 1, count := 1, indices := {bufferView := 2, componentType := 5123},
                values := {bufferView := 3}} else {}}
    indicesExt := if mode = 2 then ext else {} }
  let doc := Write.wAccessor wd acc
  return (doc,treeCost 8 doc)

private def expected (id mode : Nat) : Value × Nat := Id.run do
  if id ≥ 331 then return expectedRecord id mode
  let key := str "k"
  let name := str "X"
  if mode = 0 || (id = 322 && mode = 2) then
    return (if id = 324 then .null else .object [],0)
  if id = 315 || id = 322 then
    let value := if id = 315 then Value.int 3 else .array [.int 4,.int (-7)]
    let field := [(key,value)]
    let ex := [(name,Value.object field)]
    let root := [(str "extensions",Value.object ex)]
    return (.object root,cost root + cost ex + cost field + (if id = 322 then grow 0 + grow 1 else 0))
  let arr := Value.array [.null,.bool true,.int (-9),.real (Binary64.ofBits halfBits),
      .string key,.array [],.null,.object []]
  let fields := [(key,Value.bool true),(key,arr),(if mode = 4 then [] else name,Value.string [])]
  let root := if id >= 326 then Value.int (-9) else Write.dedup (.object fields)
  let treeCost := if id >= 326 then 0 else cost [(key,arr),(if mode = 4 then [] else name,Value.string [])] +
    ((List.range 8).map grow).sum + 2 + 1
  if id = 324 then return (root,treeCost)
  let ext := [(name,Value.int (-9))]
  let ee := [(str "extras",root),(str "extensions",Value.object ext),(str "id",Value.string key)]
  let payload := treeCost + cost ext + 2 + 2
  if id = 325 then return (.object ee,cost ee + payload)
  if id = 330 then
    let base := mode == 1 || mode == 2
    let extras := mode == 1 || mode == 3
    let a : Write.WAsset := {
      version := if base then key else []
      generator := if mode == 1 then [65,0,66] else []
      minVersion := if mode == 1 then name else []
      copyright := if base then key else []
      ext := if extras then {extras := some root, exts := ext, id := key} else {} }
    let doc := Write.wAsset a
    let fields := match doc with | .object es => es | _ => []
    let strings := (if base then 4 else 0) + (if mode == 1 then 6 else 0)
    return (doc,cost fields + strings + (if extras then payload else 0))
  let inner := [(str "index",Value.int 3)] ++
    (if mode = 2 then [(str "texCoord",Value.int 0)] else []) ++
    (if id != 326 && (mode = 2 || mode = 3) then
      [(str (if id = 327 then "scale" else "strength"),Value.real (Binary64.ofBits
        (if mode = 3 then halfBits else oneBits)))] else []) ++ ee
  let outer := [(key,Value.object inner)]
  return (.object outer,cost outer + cost inner + payload)

def line (id mode budget : Nat) : String :=
  let m := memory id mode budget
  let (value,needed) := expected id mode
  let spec := if (id = 324 && mode = 5) || budget < needed then "0" else "1 " ++ docShow value
  let actual := match callFunc Gen.prog fuel id (arguments id mode) m with
    | .ok (some (.int _ r),raw) =>
      let out := restoreStack m raw
      let text := if r = 0 then
          if id >= 330 && docWalk 1 out stackBlockBase 0 != "N" then "DIRTY" else "0"
        else if r = 1 then "1 " ++ docWalk 16 out stackBlockBase 0 else "BAD"
      match callFunc Gen.prog fuel 110 [.ptr stackBlockBase 0] out with
      | .ok (_,last) =>
        if ((List.range 14).any fun i => last (i+1) != m (i+1)) || last 4096 != m 4096 then "FRAME"
        else if (List.range 80).any (fun i => (last (100+i)).isSome) then "LEAK"
        else text
      | _ => "FREEFAIL"
    | _ => "EXECFAIL"
  s!"{actual} | {spec}"
end MemberTest

/-- Compare the entire options struct, including padding and both guards. -/
def writeOptionsLine (present fill : Nat) : String :=
  let buf := List.replicate 176 fill.toUInt8
  let m : Mem := fun b => if b = 1 then some buf else none
  let ptr := if present = 0 then Val.null else .ptr 1 8
  let spec := if present = 0 then buf else buf.take 8 ++ WriteOptions.bytes {} ++ buf.drop 168
  let actual := match callFunc Gen.prog fuel Gen.fid_tg3_write_options_init [ptr] m with
    | .ok (none,out) => hexOf ((out 1).getD [])
    | _ => "EXECFAIL"
  s!"{actual} | {hexOf spec}"

def runLine (line : String) : String :=
  match line.trimAscii.toString.splitOn " " with
  | ["wopts", present, fill] => writeOptionsLine present.toNat! fill.toNat!
  | ["member", id, mode, budget] => MemberTest.line id.toNat! mode.toNat! budget.toNat!
  | ["stackarr", budget, count] => stackArrayLine budget.toNat! count.toNat!
  | ["frame", hex] =>
    let d := parseHex hex
    let mem : Mem := fun b => if b = 0 then some d else if b = 1 then some (List.replicate 48 0) else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__glb_frame_parse
      [.ptr 0 0, .int IntTy.u64 d.length, .ptr 1 0] mem
    let c := showRes r 1
    -- On error the C frame contents are unspecified by the spec; print code only.
    let c := if c.startsWith "0 " then c else (c.splitOn " ").head!
    s!"{c} | {specFrame d}"
  | ["frame"] =>
    let d : List UInt8 := []
    let mem : Mem := fun b => if b = 0 then some d else if b = 1 then some (List.replicate 48 0) else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__glb_frame_parse
      [.ptr 0 0, .int IntTy.u64 0, .ptr 1 0] mem
    s!"{(showRes r 1).splitOn " " |>.head!} | {specFrame d}"
  | ["layout", jl, bl, is64] =>
    let jl := jl.toNat!
    let bl := bl.toNat!
    let is64 := is64.toNat!
    let mem : Mem := fun b => if b = 1 then some (List.replicate 48 0)
      else if b = 2 then some (List.replicate 8 0) else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__glb_layout
      [.int IntTy.u64 jl, .int IntTy.u64 bl, .int IntTy.i32 is64, .ptr 1 0, .ptr 2 0] mem
    let c := match r with
      | .ok (some (.int _ n), m) =>
        match m 1, m 2 with
        | some blk, some tot =>
          s!"{n} {decodeLE tot} " ++ " ".intercalate ((frameFields blk).map toString)
        | _, _ => "ERR"
      | .ub => "UB"
      | .timeout => "TIMEOUT"
      | _ => "ERR"
    let spec := match Glb.layout jl bl (is64 != 0) with
      | some (f, total) =>
        s!"1 {total} {f.jsonOff} {f.jsonLen} {f.binOff} {f.binLen} {if f.hasJson then 1 else 0} " ++
        s!"{if f.hasBin then 1 else 0} {if f.is64 then 1 else 0}"
      | none => "0"
    let c := if c.startsWith "1 " then c else (c.splitOn " ").head!
    s!"{c} | {spec}"
  | ["comp", v] =>
    let ct := parseInt32 v
    let r := callFunc Gen.prog fuel Gen.fid_tg3_component_size
      [.int IntTy.i32 (GlTF.wrap32 ct)] (fun _ => none)
    s!"{showInt r} | {GlTF.wrap32 (GlTF.componentSize ct)}"
  | ["ncomp", v] =>
    let t := parseInt32 v
    let r := callFunc Gen.prog fuel Gen.fid_tg3_num_components
      [.int IntTy.i32 (GlTF.wrap32 t)] (fun _ => none)
    s!"{showInt r} | {GlTF.wrap32 (GlTF.numComponents t)}"
  | ["b64len", v] =>
    let n := (v.toNat!)
    let r := callFunc Gen.prog fuel Gen.fid_tg3__b64_decoded_len
      [.int IntTy.u64 n] (fun _ => none)
    s!"{showInt r} | {B64.decodedLen n}"
  | ["b64char", v] =>
    let c := (v.toNat!)
    let r := callFunc Gen.prog fuel Gen.fid_tg3__b64_decode_char
      [.int IntTy.u8 c] (fun _ => none)
    s!"{showInt r} | {B64.charValueU (UInt8.ofNat c)}"
  | ["dur", hex] =>
    let d := parseHex hex
    let mem : Mem := fun b => if b = 0 then some d else if b = 4096 then some Gen.literals else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3_is_data_uri
      [.ptr 0 0, .int IntTy.u32 d.length] mem
    s!"{showInt r} | {specDataUri d}"
  | ["b64trim", hex] =>
    let d := if hex = "." then [] else parseHex hex
    let mem : Mem := fun b => if b = 0 then some d else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__b64_trim_len
      [.ptr 0 0, .int IntTy.u64 d.length] mem
    s!"{showInt r} | {B64.trimLenFrom d d.length}"
  | ["idx", i, n] =>
    let ix := parseInt32 i
    let cnt := n.toNat!
    let r := callFunc Gen.prog fuel Gen.fid_tg3__idx_ok
      [.int IntTy.i32 (GlTF.wrap32 ix), .int IntTy.u32 cnt] (fun _ => none)
    s!"{showInt r} | {if GlTF.validIdx ix cnt then 1 else 0}"
  | ["optidx", i, n] =>
    let ix := parseInt32 i
    let cnt := n.toNat!
    let r := callFunc Gen.prog fuel Gen.fid_tg3__opt_idx_ok
      [.int IntTy.i32 (GlTF.wrap32 ix), .int IntTy.u32 cnt] (fun _ => none)
    s!"{showInt r} | {if GlTF.validOptIdx ix cnt then 1 else 0}"
  | ["fits", o, l, c] =>
    let off := o.toNat!
    let len := l.toNat!
    let cap := c.toNat!
    let r := callFunc Gen.prog fuel Gen.fid_tg3__range_fits
      [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap] (fun _ => none)
    s!"{showInt r} | {if Validate.fits off len cap then 1 else 0}"
  | ["ct", v] =>
    let ct := parseInt32 v
    let r := callFunc Gen.prog fuel Gen.fid_tg3__ct_ok_for_accessor
      [.int IntTy.i32 (GlTF.wrap32 ct)] (fun _ => none)
    s!"{showInt r} | {if Validate.validAccessorCT ct then 1 else 0}"
  | ["sct", v] =>
    let ct := parseInt32 v
    let r := callFunc Gen.prog fuel Gen.fid_tg3__ct_ok_for_sparse_index
      [.int IntTy.i32 (GlTF.wrap32 ct)] (fun _ => none)
    s!"{showInt r} | {if Validate.validSparseIndexCT ct then 1 else 0}"
  | ["streq", ha, hb] =>
    let a := if ha = "." then [] else parseHex ha
    let b := if hb = "." then [] else parseHex hb
    let strBlk (ln ptr : Nat) : List UInt8 :=
      encodeLE 8 (ptrPack (.ptr ptr 0)) ++ encodeLE 4 ln ++ List.replicate 4 0
    let mem : Mem := fun blk =>
      match blk with
      | 0 => some (strBlk a.length 2)
      | 1 => some (strBlk b.length 3)
      | 2 => some (a ++ List.replicate 8 0)
      | 3 => some (b ++ List.replicate 8 0)
      | _ => none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__str_eq [.ptr 0 0, .ptr 1 0] mem
    s!"{showInt r} | {if a = b then 1 else 0}"
  | ["streqc", ha, hc] =>
    let a := if ha = "." then [] else parseHex ha
    let cs := if hc = "." then [] else parseHex hc
    let strBlk (ln ptr : Nat) : List UInt8 :=
      encodeLE 8 (ptrPack (.ptr ptr 0)) ++ encodeLE 4 ln ++ List.replicate 4 0
    let mem : Mem := fun blk =>
      match blk with
      | 0 => some (strBlk a.length 2)
      | 1 => some (cs ++ [0] ++ List.replicate 8 0)
      | 2 => some (a ++ List.replicate 8 0)
      | _ => none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__str_eq_cstr [.ptr 0 0, .ptr 1 0] mem
    s!"{showInt r} | {if a = cs then 1 else 0}"
  | ["streqcnull", ha] =>
    let a := if ha = "." then [] else parseHex ha
    let strBlk (ln ptr : Nat) : List UInt8 :=
      encodeLE 8 (ptrPack (.ptr ptr 0)) ++ encodeLE 4 ln ++ List.replicate 4 0
    let mem : Mem := fun blk =>
      match blk with
      | 0 => some (strBlk a.length 2)
      | 2 => some (a ++ List.replicate 8 0)
      | _ => none
    let r := callFunc Gen.prog fuel Gen.fid_tg3__str_eq_cstr [.ptr 0 0, .null] mem
    s!"{showInt r} | {if a = ([] : List UInt8) then 1 else 0}"
  | ["num", kind, hex] =>
    -- number narrowing on a `tg3json_value` holding the given 64-bit payload
    let bits := (parseHex hex).foldl (fun acc b => acc * 256 + b.toNat) 0
    let isInt := kind = "i"
    let blk := encodeLE 8 (if isInt then 2 else 3) ++ encodeLE 8 bits ++ List.replicate 8 0
    let mem : Mem := fun b => if b = 0 then some blk
      else if b = 1 then some (List.replicate 8 0) else none
    let narrow (fid n : Nat) : String :=
      match callFunc Gen.prog fuel fid [.ptr 0 0, .ptr 1 0] mem with
      | .ok (some (.int _ 1), m') => s!"{(m' 1).map fun b => decodeLE (b.take n)}"
      | .ok (some (.int _ 0), m') =>
        if m' 1 = some (List.replicate 8 0) then "none" else "MODIFIED"
      | .ok _ => "ERR"
      | .ub => "UB"
      | .timeout => "TIMEOUT"
    let dbl := match callFunc Gen.prog fuel Gen.fid_tg3__json_number_to_double [.ptr 0 0] mem with
      | .ok (some (.f64 d), _) => s!"{d}"
      | _ => "UB"
    let v : Json.Value := if isInt then .int (IntTy.i64.toInt bits)
      else .real (Json.Binary64.ofBits bits)
    let si := (FromJson.toInt32? v).map IntTy.i32.wrap
    let su := FromJson.toUInt64? v
    s!"{narrow Gen.fid_tg3__json_number_to_int32 4} {narrow Gen.fid_tg3__json_number_to_uint64 8} {dbl} | {si} {su} {(FromJson.toDouble v).toBits}"
  | ["field", kind, req, hex] =>
    -- parse the document, then read member "k" of it with a scalar field parser
    let bs := parseHex hex
    let m0 : Mem := fun b =>
      if b = 0 then some bs
      else if b = 2 then some (List.replicate 24 0)
      else if b = 3 then some (List.replicate 8 0)
      else if b = 4 then some (List.replicate 288 0)
      else if b = 5 then some (List.replicate 8 0x11)
      else if b = 6 then some [107, 0]
      else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 100000000)
      else if b = 4096 then some Gen.literals else none
    let req := req == "1"
    let (fid, w) := match kind with
      | "i" => (Gen.fid_tg3__parse_int, 4)
      | "u" => (Gen.fid_tg3__parse_uint64, 8)
      | "d" => (Gen.fid_tg3__parse_double, 8)
      | _ => (Gen.fid_tg3__parse_bool, 4)
    let sentinel := decodeLE (List.replicate w 0x11)
    let minic := match callFunc Gen.prog 5000000 Gen.fid_tg3json__parse_impl
        [.ptr 0 0, .int IntTy.u64 bs.length, .int IntTy.u64 100000,
         .int IntTy.u64 0, .int IntTy.u64 0, .int IntTy.u64 0,
         .int IntTy.i32 0, .ptr 2 0, .ptr 3 0] m0 with
      | .ok (some (.int _ 1), m1) =>
        match callFunc Gen.prog fuel fid [.ptr 4 0, .ptr 2 0, .ptr 6 0, .ptr 5 0,
            .int IntTy.i32 (if req then 1 else 0), .ptr 6 0] m1 with
        | .ok (some (.int _ r), m2) =>
          s!"{r} {decodeLE (docRead m2 4 284 4)} {decodeLE (docRead m2 5 0 w)}"
        | .ub => "UB"
        | _ => "ERR"
      | _ => "NODOC"
    let conv : Json.Value → Option Nat := match kind with
      | "i" => fun v => (FromJson.toInt32? v).map IntTy.i32.wrap
      | "u" => FromJson.toUInt64?
      | "d" => fun v => (FromJson.toDouble? v).map Json.Binary64.toBits
      | _ => fun v => (FromJson.toBool? v).map fun b => if b then 1 else 0
    let spec := match Json.parseDocument false bs with
      | none => "NODOC"
      | some v => match FromJson.field conv v [107] req with
        | .error => s!"0 1 {sentinel}"
        | .absent => s!"1 0 {sentinel}"
        | .value n => s!"1 0 {n}"
    s!"{minic} | {spec}"
  | ["afield", kind, req, bud, hex] => arenaField kind (req == "1") bud.toNat! (parseHex hex)
  | ["mdl", bin, req, bud, hex] =>
    -- an error or a lack of memory is compared between C and MiniC in full;
    -- the specification only says whether the input is at fault
    let bs := parseHex hex
    let minic := modelMiniC bin req.toNat! bud.toNat! bs
    let spec := modelSpec bin req.toNat! bs
    let oom := minic.endsWith "E11"
    let same := (spec == "E" && minic.endsWith "E10") || oom
    s!"{minic} | {if same then minic else spec}"
  | ["mdlspec", bin, req, hex] =>
    -- real C against the specification only (documents too large for MiniC)
    let spec := modelSpec bin req.toNat! (parseHex hex)
    s!"{spec} | {spec}"
  | ["entry", kind, opt, hex] =>
    -- a failure is compared between C and MiniC with its code; the
    -- specification says that the input is at fault, or the budget was small
    let bs := if hex = "." then [] else parseHex hex
    let opt := entryOpts opt
    let minic := entryMiniC kind opt bs
    let spec := entrySpec kind opt bs
    let small := match opt with | some o => o.toArray[5]! < 1000000 | none => false
    let same := minic.startsWith "E" && minic != "ERR" && (spec == "E" || small)
    s!"{minic} | {if same then minic else spec}"
  | ["entryerr", kind, opt, hex] =>
    -- the errors the run reported, C against MiniC
    let r := entryPush kind (entryOpts opt) (if hex = "." then [] else parseHex hex)
    s!"{r} | {r}"
  | ["cbf", kind, flags, opt, dir, script, hex] =>
    -- a parse with callbacks that do what the script says. The model must be
    -- the one of the specification for files that the script delivers.
    let h := fun s => if s = "." then [] else parseHex s
    let cb : CbArg := ⟨flags.toNat!, if dir = "-" then none else some (h dir), h script⟩
    let opt := entryOpts opt
    let (res, out) := entryRun kind opt (h hex) cb
    let bad := match res with
      | some (0, m) =>
        let mo := readModel m 5
        -- the files of the buffers: answers to a call for the path of the URI
        let name := cb.dir.getD []
        let dir := if kind == "f" then FromJson.dirOf name else name
        let calls := (List.range 64).map (scriptAt cb.script)
        let files : FromJson.Files := fun i u => if flags.toNat! % 2 = 1 then match (mo.buffers[i]?).map GlTF.Buffer.data with
          | some (.bytes d) => if calls.any (fun s => fileOf s (FromJson.uriPath dir u) == some d) then some d else none
          | _ => none
          else none
        let src := if kind == "f" then (fileOf cb.script name).getD [] else h hex
        -- `tg3_parse_file` never borrows
        let opt := if kind == "f" then opt.map (fun (l : List Nat) => l.take 7) else opt
        let spec := entrySpec (if kind == "f" then "a" else kind) opt src files
        if spec == out then "" else " SPEC " ++ spec
      | _ => ""
    let st := match res with | some (_, m) => extState m | none => "?"
    s!"{out} {st} | {out} {st}{bad}"
  | ["cbferr", kind, flags, opt, dir, script, hex] =>
    let h := fun s => if s = "." then [] else parseHex s
    let r := entryPush kind (entryOpts opt) (h hex) ⟨flags.toNat!, if dir = "-" then none else some (h dir), h script⟩
    s!"{r} | {r}"
  | ["entryspec", kind, opt, hex] =>
    let spec := entrySpec kind (entryOpts opt) (if hex = "." then [] else parseHex hex)
    s!"{spec} | {spec}"
  | ["dtoaref", hex] =>
    let bits := (parseHex hex).foldl (fun acc b => acc * 256 + b.toNat) 0
    let x := Json.Binary64.ofBits bits
    if x.exp = 2047 then "special" else
      String.ofList ((Proofs.DtoaDigits.reference x).map (fun b => Char.ofNat b.toNat))
  | ["dtoatable", hex] =>
    if Proofs.Dtoa.tableOK Proofs.Dtoa.renderToken fuel (parseHex hex) then "1" else "0"
  | ["dtoa", hex] =>
    let bits := (parseHex hex).foldl (fun acc b => acc * 256 + b.toNat) 0
    match Proofs.Dtoa.run fuel bits with
    | some token =>
      let x := Json.Binary64.ofBits bits
      if x.exp < 2047 && !Write.checkToken token x then "INVALID_ROUNDTRIP"
      else String.ofList (token.map (fun b => Char.ofNat b.toNat))
    | none => "UB"
  | ["unit", hex] =>
    let bits := (parseHex hex).foldl (fun acc b => acc * 256 + b.toNat) 0
    let r := callFunc Gen.prog fuel Gen.fid_tg3__unit_interval
      [.f64 bits] (fun _ => none)
    s!"{showInt r} | {if F64.unitInterval ⟨bits.toUInt64⟩ then 1 else 0}"
  | ["specrep", r, mk, k] =>
    let r := r.toNat!
    let mk := mk.toNat!
    let k := k.toNat!
    let mem : Mem := fun b => if b = 0 then some (List.replicate 128 0)
      else if b = 4096 then some Gen.literals else none
    let res := callFunc Gen.prog fuel Gen.fid_tg3__spec_report
      [.ptr 0 0, .int IntTy.i32 1, .int IntTy.u32 r, .int IntTy.u32 mk, .int IntTy.u32 k,
       .ptr 4096 0, .ptr 4096 0, .int IntTy.u32 7] mem
    s!"{showInt res} | {Report.specReport r mk k}"
  | "errs" :: rem :: ops =>
    let ops := ops.map parseErrOp
    s!"{errsMiniC rem.toNat! ops} | {errsSpec rem.toNat! ops}"
  | "arena" :: bud :: maxs :: bsz :: rem :: sizes =>
    let sizes := sizes.map String.toNat!
    s!"{arenaMiniC bud.toNat! maxs.toNat! bsz.toNat! rem.toNat! sizes} | {arenaSpec bud.toNat! maxs.toNat! bsz.toNat! rem.toNat! sizes}"
  | "astr" :: bud :: maxs :: bsz :: rem :: strs =>
    let strs := strs.map (fun h => if h = "-" then [] else parseHex h)
    s!"{strdupMiniC bud.toNat! maxs.toNat! bsz.toNat! rem.toNat! strs} | {strdupSpec bud.toNat! maxs.toNat! bsz.toNat! rem.toNat! strs}"
  | ["reprange", o, l, c] =>
    let off := o.toNat!
    let len := l.toNat!
    let cap := c.toNat!
    let mem : Mem := fun b => if b = 0 then some (List.replicate 128 0)
      else if b = 4096 then some Gen.literals else none
    let res := callFunc Gen.prog fuel Gen.fid_tg3__rep_range
      [.ptr 0 0, .int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap, .ptr 4096 0] mem
    s!"{showInt res} | {if Validate.fits off len cap then 1 else 0}"
  | ["idxrep", e, ok] =>
    let e := e.toNat!
    let ok := ok.toNat!
    let mem : Mem := fun b => if b = 0 then some (List.replicate 128 0)
      else if b = 4096 then some Gen.literals else none
    let res := callFunc Gen.prog fuel Gen.fid_tg3__idx_rep0
      [.ptr 0 0, .int IntTy.i32 e, .int IntTy.i32 ok, .ptr 4096 0, .ptr 4096 0,
       .int IntTy.i32 1, .int IntTy.u32 2] mem
    s!"{showInt res} | {if ok ≠ 0 then e else if e < 64 then e + 1 else e}"
  | ["i64span", hex] =>
    let bs := if hex = "." then [] else parseHex hex
    let mem : Mem := fun b => if b = 0 then some bs
      else if b = 1 then some (List.replicate 8 0) else none
    let r := callFunc Gen.prog fuel Gen.fid_tg3json__parse_int64_span
      [.ptr 0 0, .ptr 0 bs.length, .ptr 1 0] mem
    let minic := match r with
      | .ok (some (.int _ 1), m') =>
        match m' 1 with
        | some blk => s!"1 {IntTy.i64.toInt (decodeLE blk)}"
        | none => "DEAD"
      | .ok (some (.int _ 0), m') => if m' 1 = some (List.replicate 8 0) then "0" else "0 WROTE"
      | .ok _ => "ERR"
      | .ub => "UB"
      | .timeout => "TIMEOUT"
    let spec := match Json.parseInt64Span bs with
      | none => "0"
      | some n => s!"1 {n}"
    s!"{minic} | {spec}"
  | ["f64", hex] =>
    -- tg3json__parse_f64_c: input block 0, scratch block 1 (3064 bytes),
    -- out block 2 initialized to a sentinel bits value.
    let bs := if hex = "." then [] else parseHex hex
    let sentinel : Nat := 0x1122334455667788
    let mem : Mem := fun b =>
      if b = 0 then some bs
      else if b = 1 then some (List.replicate 3064 0)
      else if b = 2 then some (encodeLE 8 sentinel)
      else if b = 4096 then some Gen.literals else none
    let b64Bits (x : Json.Binary64) : Nat :=
      (if x.sign then 2 ^ 63 else 0) + x.exp * 2 ^ 52 + x.mant
    let spec := match Json.parseF64Spec bs with
      | none => "0"
      | some x => s!"R " ++ hexOf (encodeLE 8 (b64Bits x)).reverse
    match callFunc Gen.prog 1000000 Gen.fid_tg3json__parse_f64_c
        [.ptr 0 0, .ptr 0 bs.length, .ptr 2 0, .ptr 1 0] mem with
    | .ok (some (.int _ 1), m') =>
      match m' 2 with
      | some oblk =>
        let bits := decodeLE (oblk.take 8)
        s!"R " ++ hexOf (encodeLE 8 bits).reverse ++ s!" | {spec}"
      | none => s!"R DEAD | {spec}"
    | .ok (some (.int _ 0), m') =>
      let unchanged := match m' 2 with
        | some oblk => oblk.take 8 == encodeLE 8 sentinel
        | none => false
      (if unchanged then "0" else "0 MODIFIED") ++ s!" | {spec}"
    | .ok _ => s!"ERR | {spec}"
    | .ub => s!"UB | {spec}"
    | .timeout => s!"TIMEOUT | {spec}"
  | ["wbuf", budget, a, c, b] =>
    let rem := budget.toNat!
    let xs := parseHex a
    let ys := parseHex b
    let byte := c.toNat!.toUInt8
    s!"{bufferRun rem xs ys byte} | {bufferSpec rem xs ys byte}"
  | ["ser", budget, mode, indent, hex, refHex] =>
    let bs := if hex = "." then [] else parseHex hex
    let budgetN := budget.toNat!
    let modeN := mode.toNat!
    let indRaw := IntTy.i32.wrap (indent.toInt?.getD 0)
    let outBytes := if refHex = "." then [] else parseHex refHex
    match Json.parseDocument false bs with
    | none => "P | P"
    | some v =>
      let xs := numbersOf v #[]
      let ls := lexemes outBytes #[]
      -- (reference text tokens)
      let oblk := serOracle xs ls
      let minic := serRun budgetN modeN indRaw bs oblk
      let spec := serSpec budgetN modeN indRaw oblk v minic
      s!"{minic} | {spec}"
  | ["jstr", hex] =>
    -- tg3json__parse_string_raw on a fresh parser over the bytes (no limits).
    -- Parser block 1 (LP64): cur@0 end@8 error@16 ... sbuf@72 slen@80
    -- scap@88 ucp@96, 104 bytes; *out_str in block 2, *out_len in block 3.
    let bs := if hex = "." then [] else parseHex hex
    let pblk := encodeLE 8 (ptrPack (.ptr 0 0)) ++ encodeLE 8 (ptrPack (.ptr 0 bs.length)) ++
      List.replicate 88 0
    let mem : Mem := fun b => if b = 0 then some bs
      else if b = 1 then some pblk
      else if b = 2 then some (List.replicate 8 0)
      else if b = 3 then some (List.replicate 8 0)
      else if b = allocMetaBlockId then some (encodeLE 8 100 ++ encodeLE 8 1000000)
      else if b = 4096 then some Gen.literals else none
    let ptrAt (blk : Block) (o : Nat) : Option (Nat × Nat) :=
      let v := decodeLE ((blk.drop o).take 8)
      if v = 0 then none else some ((v - 1) / 4294967296, (v - 1) % 4294967296)
    let live (m : Mem) : Nat := (List.range 3996).filter (fun i => (m (100 + i)).isSome) |>.length
    let r := callFunc Gen.prog fuel Gen.fid_tg3json__parse_string_raw
      [.ptr 1 0, .ptr 2 0, .ptr 3 0] mem
    let (minic, epos) := match r with
      | .ok (some (.int _ 1), m') =>
        match m' 1, m' 2, m' 3 with
        | some pb, some sb, some lb =>
          let n := decodeLE lb
          let cur := match ptrAt pb 0 with | some (_, o) => o | none => 0
          let bytes := match ptrAt sb 0 with
            | some (b, o) => ((m' b).getD []).drop o |>.take n
            | none => []
          let leak := if live m' = (if n = 0 then 0 else 1) then "" else " LEAK"
          (s!"1 {if bytes = [] then "-" else hexOf bytes} {cur}{leak}", "")
        | _, _, _ => ("DEAD", "")
      | .ok (some (.int _ 0), m') =>
        let e := match m' 1 with
          | some pb => match ptrAt pb 16 with
            | some (_, o) => s!"@{o}"
            | none => "@-1"
          | none => "@?"
        (s!"0 {e}{if live m' = 0 then "" else " LEAK"}", e)
      | .ok _ => ("ERR", "")
      | .ub => ("UB", "")
      | .timeout => ("TIMEOUT", "")
    -- the spec has no error position: on a reject the position column is
    -- compared between C and MiniC only
    let spec := match Json.parseStringRaw bs with
      | none => s!"0 {epos}"
      | some (dec, rest) => s!"1 {if dec = [] then "-" else hexOf dec} {bs.length - rest.length}"
    s!"{minic} | {spec}"
  | ["wrspec", flags, hex, out] =>
    writerLine flags.toNat! (parseHex hex) (if out = "." then [] else parseHex out)
  | ["wr", flags, hex, out] =>
    let bs := parseHex hex
    let ref := if out = "." then [] else parseHex out
    s!"{writerMiniC flags.toNat! bs ref} | {writerLine flags.toNat! bs ref}"
  | ["doc", fstr, hex] =>
    let bs := if hex = "." then [] else parseHex hex
    let f32 := fstr == "1"
    let minic := docMiniC f32 bs
    let spec := docSpec f32 bs
    s!"{minic} | {spec}"
  | _ => "BADLINE"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while line != "" do
    IO.println (runLine line)
    line ← stdin.getLine
