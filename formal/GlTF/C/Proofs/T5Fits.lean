/-
  T5: every number in a parsed JSON tree is representable in the C type that
  stores it. This discharges the `NumFits` assumption of the query and field
  parser theorems for trees produced by the verified JSON parser.
-/
import GlTF.C.Proofs.T5Field
import GlTF.C.Proofs.T4ParseImpl

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson

/-- All numbers in the tree, at any depth, satisfy `NumFits`. -/
inductive TreeFits : Value → Prop
  | null : TreeFits .null
  | bool (b : Bool) : TreeFits (.bool b)
  | int {n : Int} : NumFits (.int n) → TreeFits (.int n)
  | real {x : Binary64} : NumFits (.real x) → TreeFits (.real x)
  | string (s : Bytes) : TreeFits (.string s)
  | array {vs : List Value} : (∀ v ∈ vs, TreeFits v) → TreeFits (.array vs)
  | object {es : List (Bytes × Value)} : (∀ e ∈ es, TreeFits e.2) → TreeFits (.object es)

theorem TreeFits.numFits {v : Value} (h : TreeFits v) : NumFits v := by
  cases h with
  | int h => exact h
  | real h => exact h
  | _ => trivial

theorem TreeFits.elem {vs : List Value} (h : TreeFits (.array vs)) {i : Nat} {v : Value}
    (hv : vs[i]? = some v) : TreeFits v := by
  cases h with
  | array h => exact h v (List.mem_of_getElem? hv)

theorem TreeFits.get? {v w : Value} {key : Bytes} (h : TreeFits v)
    (hw : FromJson.get? v key = some w) : TreeFits w := by
  cases h with
  | object h =>
    simp only [FromJson.get?, Option.map_eq_some_iff] at hw
    obtain ⟨e, he, rfl⟩ := hw
    exact h e (List.mem_of_find?_eq_some he)
  | _ => simp [FromJson.get?] at hw

/-- The `fits` field of `FieldPre`. -/
theorem TreeFits.field {v : Value} (h : TreeFits v) (key : Bytes) :
    ∀ w ∈ FromJson.get? v key, NumFits w :=
  fun _ hw => (h.get? hw).numFits

theorem fits_castF64ToF32 (x : Binary64) : FitsF64 (castF64ToF32 x) := by
  unfold castF64ToF32 Binary64.ofBits FitsF64
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem numberValue_fits {f32 : Bool} {n : NumberLexeme} {v : Value}
    (h : numberValue f32 n = some v) : TreeFits v := by
  unfold numberValue at h
  split at h
  · rename_i i hi
    cases h
    refine .int ?_
    unfold NumberLexeme.intValue at hi
    split at hi
    · have hb := int64Span_bounds hi
      simp only [NumFits]
      omega
    · cases hi
  · split at h
    · cases h; exact .real ⟨Nat.zero_lt_succ _, Nat.two_pow_pos _⟩
    · split at h
      · cases h
      · rename_i x hx
        cases h
        refine .real ?_
        cases f32
        · have hf := (roundToBinary64_some hx).1.1
          exact ⟨Nat.lt_succ_of_lt hf.1, hf.2⟩
        · exact fits_castF64ToF32 x

private theorem fits_fuel (f32 : Bool) (fuel : Nat) :
    (∀ i v r, parseValue fuel f32 i = some (v, r) → TreeFits v) ∧
    (∀ i vs r, parseArray fuel f32 i = some (vs, r) → ∀ v ∈ vs, TreeFits v) ∧
    (∀ i vs r, parseArrayTail fuel f32 i = some (vs, r) → ∀ v ∈ vs, TreeFits v) ∧
    (∀ i es r, parseObject fuel f32 i = some (es, r) → ∀ e ∈ es, TreeFits e.2) ∧
    (∀ i es r, parseObjectTail fuel f32 i = some (es, r) → ∀ e ∈ es, TreeFits e.2) := by
  induction fuel with
  | zero => simp [parseValue, parseArray, parseArrayTail, parseObject, parseObjectTail]
  | succ fuel ih =>
    obtain ⟨hV, hA, hAT, hO, hOT⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i v r h
      unfold parseValue at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; first
            | exact .array (hA _ _ _ (by assumption))
            | exact .object (hO _ _ _ (by assumption))
            | exact .string _
            | exact .null
            | exact .bool _
            | exact numberValue_fits (by assumption))
    · intro i vs r h
      unfold parseArray at h
      repeat' split at h
      · cases h
      · cases h; simp
      · exact hAT _ _ _ h
    · intro i vs r h
      unfold parseArrayTail at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
           first
             | exact hV _ _ _ (by assumption)
             | exact ⟨hV _ _ _ (by assumption), hAT _ _ _ (by assumption)⟩)
    · intro i es r h
      unfold parseObject at h
      repeat' split at h
      · cases h
      · cases h; simp
      · exact hOT _ _ _ h
    · intro i es r h
      unfold parseObjectTail at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
           first
             | exact hV _ _ _ (by assumption)
             | exact ⟨hV _ _ _ (by assumption), hOT _ _ _ (by assumption)⟩)

/-- Every number in a parsed document fits its C type. -/
theorem parseDocument_fits {f32 : Bool} {input : Bytes} {v : Value}
    (h : parseDocument f32 input = some v) : TreeFits v := by
  unfold parseDocument at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact (fits_fuel f32 _).1 _ _ _ (by assumption))

/-- A successful document parse leaves a value tree that meets the
    representation and range assumptions of the T5 query and field theorems. -/
theorem DocPost.fits {m m' : Mem} {pb ob oo : Nat} {ev : Val} {src : Bytes} {f32 : Bool}
    (h : DocPost m m' pb ob oo ev src f32 1) :
    ∃ v ids, parseDocument f32 src = some v ∧ ValAt m' ob oo v ids ∧ TreeFits v := by
  obtain ⟨_, _, _, h | h⟩ := h
  · obtain ⟨_, v, ids, hp, hv, _⟩ := h
    exact ⟨v, ids, hp, hv, parseDocument_fits hp⟩
  · exact absurd h.1 (by decide)

end GlTF.C.Proofs
