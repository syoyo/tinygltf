/-
  T6: strings and keys of a parsed document are no longer than its text. This
  discharges the `Small` assumption of T5 for texts below 4 GiB.
-/
import GlTF.JsonTreeLemmas
import GlTF.C.Proofs.T5Frame

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson

theorem hex4_len {bs : Bytes} {n : Nat} (h : hex4 bs = some n) : 4 ≤ bs.length := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] => simp [hex4] at h
  | _ :: _ :: _ :: _ :: _ => simp

theorem stringLoop_len (acc input dec rest : Bytes) (h : stringLoop acc input = some (dec, rest)) :
    dec.length + rest.length < acc.length + input.length := by
  fun_induction stringLoop acc input generalizing dec rest
  all_goals simp_all
  all_goals first
    | omega
    | grind [utf8Encode_length_le, hex4_len]

theorem parseStringRaw_len {input dec rest : Bytes} (h : parseStringRaw input = some (dec, rest)) :
    dec.length < input.length := by
  unfold parseStringRaw at h
  split at h
  · have := stringLoop_len _ _ _ _ h; simp at this ⊢; omega
  · cases h

theorem numberValue_small {f32 : Bool} {n : NumberLexeme} {v : Value} (h : numberValue f32 n = some v) : Small v := by
  unfold numberValue at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; first | exact .int _ | exact .real _)

private theorem small_fuel (f32 : Bool) (N : Nat) (hN : N ≤ 4294967296) (fuel : Nat) :
    (∀ i v r, i.length < N → parseValue fuel f32 i = some (v, r) → Small v) ∧
    (∀ i vs r, i.length < N → parseArray fuel f32 i = some (vs, r) → ∀ v ∈ vs, Small v) ∧
    (∀ i vs r, i.length < N → parseArrayTail fuel f32 i = some (vs, r) → ∀ v ∈ vs, Small v) ∧
    (∀ i es r, i.length < N → parseObject fuel f32 i = some (es, r) → ∀ e ∈ es, e.1.length < 4294967296 ∧ Small e.2) ∧
    (∀ i es r, i.length < N → parseObjectTail fuel f32 i = some (es, r) → ∀ e ∈ es, e.1.length < 4294967296 ∧ Small e.2) := by
  have ws := skipWs_length_le
  induction fuel with
  | zero => simp [parseValue, parseArray, parseArrayTail, parseObject, parseObjectTail]
  | succ fuel ih =>
    obtain ⟨hV, hA, hAT, hO, hOT⟩ := ih
    have cut : ∀ {b : UInt8} {bs i : Bytes}, i.length < N → skipWs i = b :: bs → (b :: bs).length < N ∧ bs.length < N := fun {b bs i} h1 h2 => by
      have := ws i; rw [h2] at this; simp at this ⊢; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i v r hi h
      unfold parseValue at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           have hc := cut hi (by assumption)
           first
            | exact .array (hA _ _ _ hc.2 (by assumption))
            | exact .object (fun e he => (hO _ _ _ hc.2 (by assumption) e he).1) (fun e he => (hO _ _ _ hc.2 (by assumption) e he).2)
            | exact .null
            | exact .bool _
            | exact numberValue_small (by assumption)
            | exact .string (Nat.lt_of_lt_of_le (Nat.lt_trans (parseStringRaw_len (by assumption)) hc.1) hN))
    · intro i vs r hi h
      unfold parseArray at h
      repeat' split at h
      · cases h
      · cases h; simp
      · exact hAT _ _ _ (cut hi (by assumption)).1 h
    · intro i vs r hi h
      unfold parseArrayTail at h
      split at h
      · cases h
      · rename_i v rest hv
        have h1 := parseValue_rest_lt hv
        have h2 := hV _ _ _ hi hv
        split at h
        · cases h
        · rename_i b bs hb
          have hc := cut (Nat.lt_trans h1 hi) hb
          repeat' split at h
          · cases h
          · cases h
            simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨h2, hAT _ _ _ (Nat.lt_of_le_of_lt (ws _) hc.2) (by assumption)⟩
          · cases h; simpa using h2
          · cases h
    · intro i es r hi h
      unfold parseObject at h
      repeat' split at h
      · cases h
      · cases h; simp
      · exact hOT _ _ _ (cut hi (by assumption)).1 h
    · intro i es r hi h
      unfold parseObjectTail at h
      split at h
      · cases h
      · rename_i k rest hk
        have h1 := parseStringRaw_rest_lt hk
        have h2 : k.length < 4294967296 := Nat.lt_of_lt_of_le (Nat.lt_trans (parseStringRaw_len hk) hi) hN
        split at h
        · rename_i bs hb
          have hc := cut (Nat.lt_trans h1 hi) hb
          split at h
          · cases h
          · rename_i v rest2 hv
            have g1 := parseValue_rest_lt hv
            have g0 := Nat.lt_of_le_of_lt (ws bs) hc.2
            have g2 := hV _ _ _ g0 hv
            split at h
            · cases h
            · rename_i b bs2 hb2
              have hc2 := cut (Nat.lt_trans g1 g0) hb2
              repeat' split at h
              · cases h
              · cases h
                simp only [List.mem_cons, forall_eq_or_imp]
                exact ⟨⟨h2, g2⟩, hOT _ _ _ (Nat.lt_of_le_of_lt (ws _) hc2.2) (by assumption)⟩
              · cases h; simpa using ⟨h2, g2⟩
              · cases h
        · cases h

/-- Strings of a document whose text is below 4 GiB fit `uint32_t` lengths. -/
theorem parseDocument_small {f32 : Bool} {input : Bytes} {v : Value} (hl : input.length < 4294967296)
    (h : parseDocument f32 input = some v) : Small v := by
  obtain ⟨_, rest, h1, _⟩ := (parseDocument_spec f32 input v).1 h
  exact (small_fuel f32 _ (Nat.le_refl _) _).1 _ _ _ (Nat.lt_of_le_of_lt (skipWs_length_le _) hl) h1

end GlTF.C.Proofs
