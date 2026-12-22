/-
  Specification of the conversion from a JSON tree to a glTF model
  (`tg3__parse_from_json`): value queries and number narrowing, the object
  parsers, and `fromJson` for a whole document.
-/
import GlTF.JsonTree

namespace GlTF.FromJson
open GlTF.Json

/-- The integer a finite binary64 denotes, if it denotes one. -/
def realInt? (x : Binary64) : Option Int :=
  if x.exp = 2047 then none
  else if x.toRat.den = 1 then some x.toRat.num else none

/-- The integer a JSON number denotes: `3` and `3.0` do, `3.5` does not. -/
def intValue? : Value → Option Int
  | .int n => some n
  | .real x => realInt? x
  | _ => none

/-- Integer-valued numbers in the `int32_t` range. -/
def toInt32? (v : Value) : Option Int :=
  (intValue? v).filter fun n => decide (-2147483648 ≤ n ∧ n ≤ 2147483647)

/-- Integer-valued numbers in the `uint64_t` range. -/
def toUInt64? (v : Value) : Option Nat :=
  ((intValue? v).filter fun n => decide (0 ≤ n ∧ n < 18446744073709551616)).map Int.toNat

/-- The double a value converts to: integers round to nearest even, and
    anything that is not a number gives `+0`. -/
def toDouble : Value → Binary64
  | .int n => (roundToBinary64 n).getD ⟨false, 0, 0⟩
  | .real x => x
  | _ => ⟨false, 0, 0⟩

/-- Value of the first member named `key`; `none` for non-objects. -/
def get? : Value → Bytes → Option Value
  | .object es, key => (es.find? fun e => e.1 == key).map (·.2)
  | _, _ => none

/-- Doubles are taken from numbers only. -/
def toDouble? : Value → Option Binary64
  | .int n => some (toDouble (.int n))
  | .real x => some x
  | _ => none

def toBool? : Value → Option Bool
  | .bool b => some b
  | _ => none

/-- Result of reading one member of an object. -/
inductive FieldRes (α : Type) where
  /-- Required but missing, or present with an unacceptable value. -/
  | error
  /-- Optional and missing: the default stays. -/
  | absent
  | value (a : α)
  deriving Repr

def FieldRes.map {α β : Type} (f : α → β) : FieldRes α → FieldRes β
  | .error => .error
  | .absent => .absent
  | .value a => .value (f a)

/-- Reads member `key` of `o` with the conversion `conv`. A present value that
    `conv` rejects is an error even for an optional member. -/
def field {α : Type} (conv : Value → Option α) (o : Value) (key : Bytes) (required : Bool) :
    FieldRes α :=
  match get? o key with
  | none => if required then .error else .absent
  | some v =>
    match conv v with
    | none => .error
    | some a => .value a

/-! ### Strings and arrays -/

def toString? : Value → Option Bytes
  | .string s => some s
  | _ => none

/-- Arrays of numbers: one element of another kind rejects the whole array. -/
def toDoubles? : Value → Option (List Binary64)
  | .array vs => vs.mapM toDouble?
  | _ => none

def toInt32s? : Value → Option (List Int)
  | .array vs => vs.mapM toInt32?
  | _ => none

/-- Arrays of strings: an element that is not a string becomes the empty string. -/
def toStrings? : Value → Option (List Bytes)
  | .array vs => some (vs.map fun v => (toString? v).getD [])
  | _ => none

/-- The leading elements (at most `n`) of an array member read into a fixed-size
    field; an element that is not a number reads as `+0`. Members that are
    missing or not arrays give no elements. -/
def toFixed (o : Value) (key : Bytes) (n : Nat) : List Binary64 :=
  match get? o key with
  | some (.array vs) => (vs.take n).map toDouble
  | _ => []

end GlTF.FromJson
