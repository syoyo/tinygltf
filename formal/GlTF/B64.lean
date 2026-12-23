import GlTF.Basic

/-
  Base64 decoding, as specified (no C involved).

  The C runtime decodes in two stages: `tg3__b64_decode_char` maps one
  character to its 6-bit value (or `-1`), and `tg3__b64_decode_into` streams
  characters through a 32-bit accumulator emitting one byte whenever at least
  8 bits are available. `B64.charValue` and `B64.step` specify those two
  stages; `decode` is the composition.
-/
namespace GlTF.B64

open GlTF

/-- Value of one base64 character; `-1` for characters outside the alphabet. -/
def charValue (c : UInt8) : Int32 :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then (n - 65).toInt32
  else if 97 ≤ n ∧ n ≤ 122 then (n - 97 + 26).toInt32
  else if 48 ≤ n ∧ n ≤ 57 then (n - 48 + 52).toInt32
  else if n = 43 then 62
  else if n = 47 then 63
  else -1

/-- The value the C runtime actually returns, as a `u32` representation:
    `4294967295` is the encoding of `-1`. -/
def charValueU (c : UInt8) : Nat :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then n - 65
  else if 97 ≤ n ∧ n ≤ 122 then n - 97 + 26
  else if 48 ≤ n ∧ n ≤ 57 then n - 48 + 52
  else if n = 43 then 62
  else if n = 47 then 63
  else 4294967295

/-- Stream state: `(accumulator, bit count, output so far)`, with the
    accumulator reduced modulo `2^32` as in the C code. -/
structure St where
  accum : Nat := 0
  bits : Nat := 0
  out : List UInt8 := []
  deriving DecidableEq, Repr

/-- One character, folded into the state. -/
def step (st : St) (c : UInt8) : St :=
  if charValue c < 0 then st
  else
    let accum := (st.accum * 64 + GlTF.wrap32 (charValue c)) % 4294967296
    let bits := st.bits + 6
    if 8 ≤ bits then
      { accum := accum, bits := bits - 8,
        out := st.out ++ [(((accum / 2 ^ (bits - 8)) % 256)).toUInt8] }
    else { accum := accum, bits := bits, out := st.out }

/-- Decode a whole base64 character string. -/
def decode (cs : List UInt8) : List UInt8 :=
  (cs.foldl step {}).out

/-- Length of the decoded output: `n * 3 / 4` evaluated in `uint64_t`, i.e.
    the product wraps modulo `2^64` exactly as the C code does.  (The
    refinement theorem additionally assumes `n * 3 < 2^64`, where wrapping
    cannot happen.) -/
def decodedLen (n : Nat) : Nat := (n * 3 % 18446744073709551616) / 4

/-- Specification for `tg3_is_data_uri`: the byte sequence is at least five
    bytes long and starts with `"data:"`. -/
def isDataUri (d : List UInt8) : Nat :=
  if 5 ≤ d.length ∧ d.take 5 = [0x64, 0x61, 0x74, 0x61, 0x3a] then 1 else 0

/-- The `"data:"` prefix required by a data URI. -/
def dataUriPrefix : List UInt8 := [0x64, 0x61, 0x74, 0x61, 0x3a]

/-- The `"base64,"` marker required after the media type. -/
def base64Marker : List UInt8 := [0x62, 0x61, 0x73, 0x65, 0x36, 0x34, 0x2c]

/-- First occurrence of `';'` at or after index `k`. -/
def firstSemiFrom : Nat → List UInt8 → Option Nat
  | _, [] => none
  | k, b :: bs => if b = 0x3b then some k else firstSemiFrom (k + 1) bs

/-- Result of parsing a `data:` URI prefix: either an early failure, a
    base64-marker failure after the media type was copied, or success with
    the copied media type (`mime`, at most 63 bytes), the data start offset
    relative to the URI, and the payload length. -/
inductive DataUriOutcome where
  | failStart
  | failNoSemi
  | failBase64 (mime : List UInt8)
  | ok (mime : List UInt8) (dataStart dataLen : Nat)
  deriving DecidableEq, Repr

namespace DataUriOutcome

def code : DataUriOutcome → Nat
  | .ok _ _ _ => 1
  | _ => 0

def wroteMime : DataUriOutcome → Bool
  | .failStart => false
  | .failNoSemi => false
  | .failBase64 _ => true
  | .ok _ _ _ => true

def mimeBytes : DataUriOutcome → List UInt8
  | .failStart => []
  | .failNoSemi => []
  | .failBase64 mime => mime ++ [0]
  | .ok mime _ _ => mime ++ [0]

end DataUriOutcome

/-- Parse a data URI prefix (length `len`, bytes from `d`). -/
def parseDataUri (d : List UInt8) (len : Nat) : DataUriOutcome :=
  let bytes := List.take len d
  if 5 ≤ len ∧ bytes.take 5 = dataUriPrefix then
    let rest := bytes.drop 5
    match firstSemiFrom 0 rest with
    | none => .failNoSemi
    | some rel =>
      let mime := List.take (min rel 63) rest
      let p := 5 + rel + 1
      if 7 ≤ len - p ∧ (bytes.drop p).take 7 = base64Marker then
        .ok mime (p + 7) (len - (p + 7))
      else .failBase64 mime
  else .failStart

/-- Length of `cs[0:n]` after removing trailing `'='` (0x3d) padding, as
    computed by `tg3__b64_trim_len`. -/
def trimLenFrom (cs : List UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => if cs[n]? = some 0x3d then trimLenFrom cs n else n + 1

/-- `cs` without its trailing `'='` padding. -/
def trimPad (cs : List UInt8) : List UInt8 := cs.take (trimLenFrom cs cs.length)

end GlTF.B64
