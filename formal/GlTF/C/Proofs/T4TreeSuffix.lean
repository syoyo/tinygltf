/-
  T4 JSON tree parser: whatever the specification parsers leave over is a
  suffix of their input.
-/
import GlTF.C.Proofs.T4NumberSpan
import GlTF.JsonTreeLemmas

namespace GlTF.C.Proofs
open GlTF GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

theorem skipWs_isSuffix : ∀ l : Bytes, skipWs l <:+ l
  | [] => List.suffix_refl _
  | b :: bs => by
    unfold skipWs
    split
    · exact (skipWs_isSuffix bs).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

theorem stringLoop_isSuffix (acc input dec rest : Bytes)
    (h : stringLoop acc input = some (dec, rest)) : rest <:+ input := by
  fun_induction stringLoop acc input generalizing dec rest
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact List.suffix_cons _ _)
    | skip
  all_goals
    rename_i ih
    refine (ih _ _ h).trans ?_
    first
      | exact List.suffix_cons _ _
      | exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
      | exact ((List.drop_suffix _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
      | exact ⟨[_, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

theorem parseStringRaw_isSuffix {input dec rest : Bytes}
    (h : parseStringRaw input = some (dec, rest)) : rest <:+ input := by
  unfold parseStringRaw at h
  split at h
  · exact (stringLoop_isSuffix _ _ _ _ h).trans (List.suffix_cons _ _)
  · cases h

theorem hex4_length_le {l : Bytes} {v : Nat} (h : hex4 l = some v) : 4 ≤ l.length := by
  unfold hex4 at h
  split at h
  · simp only [List.length_cons]; omega
  · cases h

/-- Decoding never lengthens a string. -/
theorem stringLoop_len_le (acc input dec rest : Bytes)
    (h : stringLoop acc input = some (dec, rest)) :
    dec.length + rest.length ≤ acc.length + input.length := by
  fun_induction stringLoop acc input generalizing dec rest
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       rw [← h.1, ← h.2]; simp only [List.length_cons]; omega)
    | skip
  all_goals
    rename_i ih
    have h1 := ih _ _ h
    have h2 := fun cp => utf8Encode_length_le cp
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop] at h1 ⊢
    first
      | omega
      | (refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right
          (Nat.add_le_add_left (h2 _) _) _) ?_)
         first
           | omega
           | (have h4 := hex4_length_le (by assumption); omega))

theorem parseStringRaw_len_le {input dec rest : Bytes}
    (h : parseStringRaw input = some (dec, rest)) : dec.length + rest.length ≤ input.length := by
  unfold parseStringRaw at h
  split at h
  · have := stringLoop_len_le _ _ _ _ h
    simp only [List.length_cons, List.length_nil] at *; omega
  · cases h

theorem matchPrefix_isSuffix {lit input rest : Bytes} (h : matchPrefix lit input = some rest) :
    rest <:+ input := ⟨lit, ((matchPrefix_some_iff _ _ _).mp h).symm⟩

theorem parseNumber_isSuffix {input rest : Bytes} {n : NumberLexeme}
    (h : parseNumber input = some (n, rest)) : rest <:+ input := by
  obtain ⟨P, hP, _⟩ := parseNumber_prefix h
  exact ⟨P, hP.symm⟩

theorem parse_fuel_suffix : ∀ (fuel : Nat) (f32 : Bool) (input rest : Bytes),
    (∀ v, parseValue fuel f32 input = some (v, rest) → rest <:+ input) ∧
    (∀ vs, parseArray fuel f32 input = some (vs, rest) → rest <:+ input) ∧
    (∀ vs, parseArrayTail fuel f32 input = some (vs, rest) → rest <:+ input) ∧
    (∀ es, parseObject fuel f32 input = some (es, rest) → rest <:+ input) ∧
    (∀ es, parseObjectTail fuel f32 input = some (es, rest) → rest <:+ input) := by
  intro fuel f32
  induction fuel with
  | zero =>
    intro input rest
    simp [parseValue, parseArray, parseArrayTail, parseObject, parseObjectTail]
  | succ fuel ih =>
    intro input rest
    have ws : ∀ {l b bs}, skipWs l = b :: bs → bs <:+ l := fun {l b bs} h =>
      (List.suffix_cons b bs).trans (h ▸ skipWs_isSuffix l)
    have ws' : ∀ {l b bs}, skipWs l = b :: bs → (b :: bs) <:+ l := fun {l b bs} h =>
      h ▸ skipWs_isSuffix l
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v h
      rw [parseValue.eq_def] at h; dsimp only at h
      split at h
      · cases h
      rename_i b bs hs
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact ((ih _ _).2.1 _ h1).trans (ws hs)
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact ((ih _ _).2.2.2.1 _ h1).trans (ws hs)
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact (parseStringRaw_isSuffix h1).trans (ws' hs)
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact (matchPrefix_isSuffix h1).trans (ws' hs)
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact (matchPrefix_isSuffix h1).trans (ws' hs)
      split at h
      · split at h
        · cases h
        · rename_i h1; cases h; exact (matchPrefix_isSuffix h1).trans (ws' hs)
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · cases h; exact (parseNumber_isSuffix h1).trans (ws' hs)
    · intro vs h
      rw [parseArray.eq_def] at h; dsimp only at h
      split at h
      · cases h
      rename_i b bs hs
      split at h
      · cases h; exact ws hs
      · exact ((ih _ _).2.2.1 _ h).trans (ws' hs)
    · intro vs h
      rw [parseArrayTail.eq_def] at h; dsimp only at h
      split at h
      · cases h
      rename_i v r1 h1
      have s1 := (ih _ _).1 _ h1
      split at h
      · cases h
      rename_i b bs hs
      split at h
      · split at h
        · cases h
        · rename_i h2; cases h
          exact (((ih _ _).2.2.1 _ h2).trans (skipWs_isSuffix _)).trans ((ws hs).trans s1)
      split at h
      · cases h; exact (ws hs).trans s1
      · cases h
    · intro es h
      rw [parseObject.eq_def] at h; dsimp only at h
      split at h
      · cases h
      rename_i b bs hs
      split at h
      · cases h; exact ws hs
      · exact ((ih _ _).2.2.2.2 _ h).trans (ws' hs)
    · intro es h
      rw [parseObjectTail.eq_def] at h; dsimp only at h
      split at h
      · cases h
      rename_i k r1 h1
      have s1 := parseStringRaw_isSuffix h1
      split at h
      · rename_i bs hs
        split at h
        · cases h
        rename_i v r2 h2
        have s2 := (((ih _ _).1 _ h2).trans (skipWs_isSuffix _)).trans ((ws hs).trans s1)
        split at h
        · cases h
        rename_i b2 bs2 hs2
        split at h
        · split at h
          · cases h
          · rename_i h3; cases h
            exact (((ih _ _).2.2.2.2 _ h3).trans (skipWs_isSuffix _)).trans ((ws hs2).trans s2)
        split at h
        · cases h; exact (ws hs2).trans s2
        · cases h
      · cases h

theorem parseValue_isSuffix {fuel : Nat} {f32 : Bool} {input rest : Bytes} {v : Value}
    (h : parseValue fuel f32 input = some (v, rest)) : rest <:+ input :=
  (parse_fuel_suffix fuel f32 input rest).1 v h

end GlTF.C.Proofs
