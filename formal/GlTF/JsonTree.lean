/-
  JSON tree specification: the byte-level grammar for values, arrays and
  objects, the number-to-value rule (including the `parse_float32` option),
  and the public document parser relation.
-/
import GlTF.Json

namespace GlTF.Json

/-! ## binary32 rounding (for the `parse_float32` option) -/

/-- Widening a binary32 bit pattern to binary64 bits: normals map by shifting
    the mantissa, subnormals are normalised, infinities stay infinity. -/
def normSubF32Aux : Nat → Nat → Nat → Nat × Nat
  | 0, e, m => (e, m)
  | n + 1, e, m =>
    if 2 ^ 23 ≤ m then (e, m) else normSubF32Aux n (e - 1) (m * 2)

def f32WidenBits (b : Nat) : Nat :=
  let sign := (b / 2 ^ 31) % 2
  let exp := (b / 2 ^ 23) % 256
  let mant := b % 2 ^ 23
  if exp = 255 then
    sign * 2 ^ 63 + 2047 * 2 ^ 52
  else if exp = 0 then
    if mant = 0 then sign * 2 ^ 63
    else
      let r := normSubF32Aux 23 897 mant
      sign * 2 ^ 63 + r.1 * 2 ^ 52 + ((r.2 % 2 ^ 23) * 2 ^ 29)
  else
    sign * 2 ^ 63 + (exp + 896) * 2 ^ 52 + mant * 2 ^ 29

def Binary64.toBits (x : Binary64) : Nat :=
  (if x.sign then 2 ^ 63 else 0) + x.exp * 2 ^ 52 + x.mant

def Binary64.ofBits (bits : Nat) : Binary64 :=
  ⟨bits / 2 ^ 63 % 2 = 1, (bits / 2 ^ 52) % 2048, bits % 2 ^ 52⟩

/-- Rounding threshold for binary32: `(2^25 - 1) * 2^103`, halfway between
    the largest finite binary32 and the next binade. -/
def f32RoundThreshold : Rat :=
  ((2 ^ 25 - 1 : Nat) : Rat) * pow2 (103 : Int)

/-- Nearest-even binary32 bits for a nonnegative rational. Overflow produces
    infinity (`0x7f800000`). -/
def roundAbsBinary32Bits (q : Rat) : Nat :=
  if q ≤ 0 then 0
  else if f32RoundThreshold ≤ q then 0x7f800000
  else if pow2 (-126 : Int) ≤ q then
    let e := binadeIndex q
    let s := q * pow2 (23 - e)
    let p := ratFloorParts s
    let m0 := roundQuotRem p.1 p.2.1 p.2.2
    if m0 = 2 ^ 24 then
      if 127 < e + 1 then 0x7f800000
      else ((e + 1 + 127).toNat * 2 ^ 23)
    else
      ((e + 127).toNat * 2 ^ 23) + (m0 % 2 ^ 23)
  else
    let s := q * pow2 (149 : Int)
    let p := ratFloorParts s
    let m := roundQuotRem p.1 p.2.1 p.2.2
    if m = 0 then 0
    else if 2 ^ 23 ≤ m then 0x00800000
    else m

/-- C `(double)(float)x` for a finite binary64 (nearest-even binary32). -/
def castF64ToF32 (x : Binary64) : Binary64 :=
  let mag := roundAbsBinary32Bits (absRat x.toRat)
  let b32 := mag + (if x.sign then 2 ^ 31 else 0)
  Binary64.ofBits (f32WidenBits b32)

/-! ## Numbers as values -/

/-- Value of a number lexeme: integer when it fits int64, otherwise nearest
    binary64 (or binary32-widened when `f32` is set). -/
def numberValue (f32 : Bool) (n : NumberLexeme) : Option Value :=
  match n.intValue with
  | some i => some (.int i)
  | none =>
    if n.mantissa = 0 then some (.real ⟨n.neg, 0, 0⟩)
    else
      match roundToBinary64 n.exactValue with
      | none => none
      | some x => some (.real (if f32 then castF64ToF32 x else x))

/-! ## Executable fuel-bounded tree parser -/

/-- Match a fixed prefix; `none` if it does not match. -/
def matchPrefix : Bytes → Bytes → Option Bytes
  | [], rest => some rest
  | _ :: _, [] => none
  | l :: ls, b :: bs =>
    if l = b then matchPrefix ls bs else none

mutual

def parseValue (fuel : Nat) (f32 : Bool) (input : Bytes) : Option (Value × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipWs input with
    | [] => none
    | b :: bs =>
      if b = 0x5B then
        match parseArray fuel f32 bs with
        | none => none
        | some (vs, rest) => some (.array vs, rest)
      else if b = 0x7B then
        match parseObject fuel f32 bs with
        | none => none
        | some (es, rest) => some (.object es, rest)
      else if b = 0x22 then
        match parseStringRaw (b :: bs) with
        | none => none
        | some (s, rest) => some (.string s, rest)
      else if b = 0x6E then
        match matchPrefix [0x6E, 0x75, 0x6C, 0x6C] (b :: bs) with
        | none => none
        | some rest => some (.null, rest)
      else if b = 0x74 then
        match matchPrefix [0x74, 0x72, 0x75, 0x65] (b :: bs) with
        | none => none
        | some rest => some (.bool true, rest)
      else if b = 0x66 then
        match matchPrefix [0x66, 0x61, 0x6C, 0x73, 0x65] (b :: bs) with
        | none => none
        | some rest => some (.bool false, rest)
      else
        match parseNumber (b :: bs) with
        | none => none
        | some (n, rest) =>
          match numberValue f32 n with
          | none => none
          | some v => some (v, rest)

def parseArray (fuel : Nat) (f32 : Bool) (input : Bytes) : Option (List Value × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipWs input with
    | [] => none
    | b :: bs =>
      if b = 0x5D then some ([], bs)
      else parseArrayTail fuel f32 (b :: bs)

def parseArrayTail (fuel : Nat) (f32 : Bool) (input : Bytes) :
    Option (List Value × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match parseValue fuel f32 input with
    | none => none
    | some (v, rest) =>
      match skipWs rest with
      | [] => none
      | b :: bs =>
        if b = 0x2C then
          match parseArrayTail fuel f32 (skipWs bs) with
          | none => none
          | some (vs, rest2) => some (v :: vs, rest2)
        else if b = 0x5D then some ([v], bs)
        else none

def parseObject (fuel : Nat) (f32 : Bool) (input : Bytes) :
    Option (List (Bytes × Value) × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipWs input with
    | [] => none
    | b :: bs =>
      if b = 0x7D then some ([], bs)
      else parseObjectTail fuel f32 (b :: bs)

def parseObjectTail (fuel : Nat) (f32 : Bool) (input : Bytes) :
    Option (List (Bytes × Value) × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match parseStringRaw input with
    | none => none
    | some (k, rest) =>
      match skipWs rest with
      | 0x3A :: bs =>
        match parseValue fuel f32 (skipWs bs) with
        | none => none
        | some (v, rest2) =>
          match skipWs rest2 with
          | [] => none
          | b :: bs2 =>
            if b = 0x2C then
              match parseObjectTail fuel f32 (skipWs bs2) with
              | none => none
              | some (es, rest3) => some ((k, v) :: es, rest3)
            else if b = 0x7D then some ([(k, v)], bs2)
            else none
      | _ => none

end

/-- Complete JSON document, with leading/trailing whitespace and the
    `parse_float32` option. -/
def parseDocument (f32 : Bool) (input : Bytes) : Option Value :=
  match skipWs input with
  | [] => none
  | _ =>
    match parseValue (3 * input.length + 1) f32 (skipWs input) with
    | none => none
    | some (v, rest) => if skipWs rest = [] then some v else none

end GlTF.Json
