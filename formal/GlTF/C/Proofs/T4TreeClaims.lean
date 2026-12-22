/-
  T4 JSON tree parser: the three mutual postconditions and length-indexed
  claims used by the induction over remaining input bytes.
-/
import GlTF.C.Proofs.T4TreeCtx
import GlTF.JsonTreeLemmas

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Bytes after the opening delimiter at `k0`, up to `e`. -/
def afterOpen (inp : Bytes) (k0 e : Nat) : Bytes :=
  List.take (e - (k0 + 1)) (List.drop (k0 + 1) inp)

def valueSlice (inp : Bytes) (k0 e : Nat) : Bytes :=
  List.take (e - k0) (List.drop k0 inp)

/-- Body postcondition for `tg3json__parse_value`. -/
def ValueBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  let slice := valueSlice inp k0 e
  match parseValue fuel f32 slice with
  | none =>
    ∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_value.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V'
  | some (v, rest) =>
    (∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_value.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V') ∨
    (∃ lc' m' V' ids,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_value.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      TreeOutFrame m m' pp pb sp ob inp V V' oo v ids ∧
      CurAt V' pb (e - rest.length))

/-- Body postcondition for `tg3json__parse_array` entered at `[`. -/
def ArrayBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  let input := afterOpen inp k0 e
  match parseArray fuel f32 input with
  | none =>
    ∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_array.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V'
  | some (vs, rest) =>
    (∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_array.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V') ∨
    (∃ lc' m' V' ids,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_array.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      TreeOutFrame m m' pp pb sp ob inp V V' oo (.array vs) ids ∧
      CurAt V' pb (e - rest.length))

/-- Body postcondition for `tg3json__parse_object` entered at `{`. -/
def ObjectBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  let input := afterOpen inp k0 e
  match parseObject fuel f32 input with
  | none =>
    ∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_object.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V'
  | some (es, rest) =>
    (∃ lc' m' V',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_object.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
      TreeFailFrame m m' pp pb sp ob inp V V') ∨
    (∃ lc' m' V' ids,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_object.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      TreeOutFrame m m' pp pb sp ob inp V V' oo (.object es) ids ∧
      CurAt V' pb (e - rest.length))

/-- Claim at exact remaining length `L = e - k0`. -/
def ValueClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (valueSlice inp k0 e).length + 1 ≤ fuel →
    ValueBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

def ArrayClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 →
    k0 < e → inp[k0]? = some 0x5B →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (afterOpen inp k0 e).length + 3 ≤ fuel →
    ArrayBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

def ObjectClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 →
    k0 < e → inp[k0]? = some 0x7B →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (afterOpen inp k0 e).length + 3 ≤ fuel →
    ObjectBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

end GlTF.C.Proofs
