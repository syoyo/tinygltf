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

/-- Why a call that parses `res` at nesting `depth` may return 0: the text is
    invalid, a resource is used up, or the value nests deeper than the limit. -/
def Refused (m' : Mem) (V : PV) (N depth : Nat) (res : Option (Value × Bytes)) : Prop :=
  res = none ∨ Low m' V N ∨ ∃ v rest, res = some (v, rest) ∧ V.dl ≠ 0 ∧ V.dl < depth + v.height

theorem Refused.of_fixed {m m' : Mem} {V V' : PV} {N d : Nat} {res : Option (Value × Bytes)}
    (h : Refused m V' N d res) (hf : ParserFixed V V')
    (hm : readAllocMeta m' = readAllocMeta m := by rfl) : Refused m' V N d res := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.of_fixed hf hm))
  · rw [hf.2.1] at h; exact Or.inr (Or.inr h)

/-- Postcondition of a tree-parsing call: running `body` either returns 0 with
    everything released, or returns 1 with the value the specification `res`
    prescribes stored in the output cell and the cursor behind it.  In
    particular an input the specification rejects always returns 0; and 0 is
    only returned for one of the reasons in `Refused`. -/
def TreePost (depth : Nat) (body : Stmt) (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (e oo : Nat) (res : Option (Value × Bytes)) : Prop :=
  (∃ lc' m' V',
    ExS Gen.prog ⟨lc, m, false⟩ body (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
    TreeFailFrame m m' pp pb sp ob inp V V' ∧ Refused m' V inp.length depth res) ∨
  (∃ lc' m' V' v rest ids, res = some (v, rest) ∧
    ExS Gen.prog ⟨lc, m, false⟩ body (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
    TreeOutFrame m m' pp pb sp ob inp V V' oo v ids ∧
    CurAt V' pb (e - rest.length))

/-- Body postcondition for `tg3json__parse_value`. -/
def ValueBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  TreePost depth Gen.tg3json__parse_value.body lc m pp pb sp ob inp V e oo
    (parseValue fuel f32 (valueSlice inp k0 e))

/-- Body postcondition for `tg3json__parse_array` entered at `[`. -/
def ArrayBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  TreePost depth Gen.tg3json__parse_array.body lc m pp pb sp ob inp V e oo
    ((parseArray fuel f32 (afterOpen inp k0 e)).map fun r => (.array r.1, r.2))

/-- Body postcondition for `tg3json__parse_object` entered at `{`. -/
def ObjectBodyPost (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes)
    (V : PV) (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat) : Prop :=
  TreePost depth Gen.tg3json__parse_object.body lc m pp pb sp ob inp V e oo
    ((parseObject fuel f32 (afterOpen inp k0 e)).map fun r => (.object r.1, r.2))

/-- Claim at exact remaining length `L = e - k0`. -/
def ValueClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 → depth < 18446744073709551616 →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (valueSlice inp k0 e).length + 1 ≤ fuel →
    ValueBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

def ArrayClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 → depth < 18446744073709551616 →
    k0 < e → inp[k0]? = some 0x5B →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (afterOpen inp k0 e).length + 3 ≤ fuel →
    ArrayBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

def ObjectClaim (L : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) (fuel depth : Nat),
    e - k0 = L →
    TreeCtx m pp pb sp ob inp V k0 e oo f32 → depth < 18446744073709551616 →
    k0 < e → inp[k0]? = some 0x7B →
    lc 0 = some (.ptr pp 0) → lc 1 = some (.int IntTy.u64 depth) →
    lc 2 = some (.ptr ob oo) → lc 3 = some (.ptr sp 0) →
    3 * (afterOpen inp k0 e).length + 3 ≤ fuel →
    ObjectBodyPost lc m pp pb sp ob inp V k0 e oo f32 fuel depth

end GlTF.C.Proofs
