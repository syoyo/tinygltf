/-
  Specification of `tg3__decode_data_uri` (tiny_gltf_v3.c) over the arena.

  The C function allocates an 80-byte parse result from the arena, parses
  the `data:` prefix (`B64.parseDataUri`), optionally copies the media type
  into a caller buffer, and decodes the base64 payload into a second arena
  allocation of `decodedLen + 1` bytes.
-/
import GlTF.Arena
import GlTF.B64

namespace GlTF
namespace DataUri

/-- Index of the first zero byte (the C `strlen` of a NUL-terminated copy). -/
def firstZero : List UInt8 → Nat
  | [] => 0
  | b :: rest => if b = 0 then 0 else 1 + firstZero rest

/-- Bytes of the media type copied into a buffer of `cap > 0` bytes
    (truncated to `cap - 1`, then NUL). -/
def mimeCopy (mime : List UInt8) (cap : Nat) : List UInt8 :=
  let n := if firstZero mime ≥ cap then cap - 1 else firstZero mime
  mime.take n ++ [0]

/-- The base64 payload of a parsed URI (`d` is the URI, `ds`/`dl` from the parse). -/
def payload (d : List UInt8) (ds dl : Nat) : List UInt8 := (d.drop ds).take dl

/-- `tg3__decode_data_uri A uri len`: the result (block, offset) or `none`,
    the decoded bytes (what `*out_len` reports), and the arena after. -/
def decode (A : Arena) (d : List UInt8) (len : Nat) :
    Option (Nat × Nat) × List UInt8 × Arena :=
  match (A.alloc 80).1 with
  | none => (none, [], A)
  | some _ =>
    let A1 := (A.alloc 80).2
    match B64.parseDataUri d len with
    | .ok _ ds dl =>
      let input := payload d ds dl
      if input.length = 0 then (none, [], A1)
      else
        let n := B64.decodedLen (B64.trimLenFrom input input.length) + 1
        match (A1.alloc n).1 with
        | none => (none, [], (A1.alloc n).2)
        | some p => (some p, B64.decode (B64.trimPad input), (A1.alloc n).2)
    | _ => (none, [], A1)

/-- What `tg3__decode_data_uri` writes into the media-type buffer of `cap`
    bytes, if anything. -/
def mimeOut (A : Arena) (d : List UInt8) (len cap : Nat) : Option (List UInt8) :=
  match (A.alloc 80).1 with
  | none => none
  | some _ =>
    match B64.parseDataUri d len with
    | .ok mime _ _ => if 0 < cap then some (mimeCopy mime cap) else none
    | _ => none

end DataUri
end GlTF
