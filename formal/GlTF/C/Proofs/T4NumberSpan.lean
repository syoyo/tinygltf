/-
  T4: pure facts about JSON number spans.  `tg3json__parse_number` first scans
  the literal and then re-parses the scanned span; these lemmas show that the
  consumed prefix parses to the same lexeme with nothing left over.
-/
import GlTF.C.Proofs.T4F64Round
import GlTF.JsonTree
import GlTF.JsonTreeLemmas

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

theorem takeDigits_app {d q : Bytes} (hd : ∀ b ∈ d, isDigit b = true)
    (hq : (takeDigits q).1 = []) : takeDigits (d ++ q) = (d, q) := by
  induction d with
  | nil =>
    have h := takeDigits_append q
    rw [hq, List.nil_append] at h
    exact Prod.ext hq h.symm
  | cons b bs ih =>
    have hb : isDigit b = true := hd b (by simp)
    have h := ih (fun x hx => hd x (by simp [hx]))
    simp [takeDigits, hb, h]

theorem takeDigits_rest (S : Bytes) : (takeDigits (takeDigits S).2).1 = [] := by
  induction S with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : isDigit b = true
    · simpa [takeDigits, hb] using ih
    · simp [takeDigits, hb]

theorem takeDigits_nil_prefix {P r : Bytes} (h : (takeDigits (P ++ r)).1 = []) :
    (takeDigits P).1 = [] := by
  cases P with
  | nil => rfl
  | cons b bs =>
    by_cases hb : isDigit b = true
    · simp [takeDigits, hb] at h
    · simp [takeDigits, hb]

theorem expAfterSign_prefix {sg a : Option Bool} {ed : Option Bytes} {S rest : Bytes}
    (h : expAfterSign sg S = some (a, ed, rest)) :
    ∃ P, S = P ++ rest ∧ expAfterSign sg P = some (a, ed, []) := by
  unfold expAfterSign at h
  split at h
  · cases h
  · rename_i hne
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨(takeDigits S).1, takeDigits_append S, ?_⟩
    have ht := takeDigits_app (d := (takeDigits S).1) (q := []) (takeDigits_digits S) rfl
    rw [List.append_nil] at ht
    unfold expAfterSign
    rw [ht]; simp [hne]

theorem parseExp_prefix {sg : Option Bool} {ed : Option Bytes} {S rest : Bytes}
    (h : parseExp S = some (sg, ed, rest)) :
    ∃ P, S = P ++ rest ∧ parseExp P = some (sg, ed, []) := by
  cases S with
  | nil => simp [parseExp] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨[], rfl, rfl⟩
  | cons c cs =>
    by_cases hc : c = 0x65 ∨ c = 0x45
    · cases cs with
      | nil => rw [parseExp_exp_nil hc] at h; cases h
      | cons d ds =>
        by_cases h1 : d = 0x2B
        · subst h1; rw [parseExp_exp_plus hc] at h
          obtain ⟨P, rfl, hP⟩ := expAfterSign_prefix h
          exact ⟨c :: 0x2B :: P, rfl, by rw [parseExp_exp_plus hc, hP]⟩
        by_cases h2 : d = 0x2D
        · subst h2; rw [parseExp_exp_minus hc] at h
          obtain ⟨P, rfl, hP⟩ := expAfterSign_prefix h
          exact ⟨c :: 0x2D :: P, rfl, by rw [parseExp_exp_minus hc, hP]⟩
        rw [parseExp_exp_other hc h1 h2] at h
        obtain ⟨P, hS, hP⟩ := expAfterSign_prefix h
        cases P with
        | nil => simp [expAfterSign, takeDigits] at hP
        | cons d' t =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          exact ⟨c :: d :: t, rfl, by rw [parseExp_exp_other hc h1 h2, hP]⟩
    · rw [parseExp_nonexp (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl⟩

theorem parseFracExp_prefix {fr : Option Bytes} {sg : Option Bool} {ed : Option Bytes}
    {S rest : Bytes} (h : parseFracExp S = some (fr, sg, ed, rest)) :
    ∃ P, S = P ++ rest ∧ parseFracExp P = some (fr, sg, ed, []) := by
  cases S with
  | nil =>
    simp [parseFracExp, parseExp] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨[], rfl, rfl⟩
  | cons c cs =>
    by_cases hc : c = 0x2E
    · subst hc
      change fracAfter cs = _ at h
      unfold fracAfter at h
      split at h
      · cases h
      · rename_i hne
        cases hp : parseExp (takeDigits cs).2 with
        | none => rw [hp] at h; cases h
        | some t =>
          obtain ⟨s', e', r'⟩ := t
          rw [hp] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨P, hS, hP⟩ := parseExp_prefix hp
          have hnil : (takeDigits P).1 = [] :=
            takeDigits_nil_prefix (r := r') (by rw [← hS]; exact takeDigits_rest cs)
          have ht := takeDigits_app (takeDigits_digits cs) hnil
          refine ⟨0x2E :: ((takeDigits cs).1 ++ P), ?_, ?_⟩
          · simp only [List.cons_append, List.append_assoc, ← hS, ← takeDigits_append cs]
          · change fracAfter ((takeDigits cs).1 ++ P) = _
            unfold fracAfter
            rw [ht]; simp [hne, hP]
    · rw [parseFracExp_nondot hc] at h
      cases hp : parseExp (c :: cs) with
      | none => rw [hp] at h; cases h
      | some t =>
        obtain ⟨s', e', r'⟩ := t
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨P, hS, hP⟩ := parseExp_prefix hp
        refine ⟨P, hS, ?_⟩
        cases P with
        | nil =>
          simp [parseExp] at hP; obtain ⟨rfl, rfl⟩ := hP; rfl
        | cons c' t =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          rw [parseFracExp_nondot hc, hP]

theorem numAfter_prefix {neg : Bool} {n : NumberLexeme} {S rest : Bytes}
    (h : numAfter neg S = some (n, rest)) :
    ∃ P, S = P ++ rest ∧ numAfter neg P = some (n, []) := by
  cases S with
  | nil => simp [numAfter] at h
  | cons b bs =>
    simp only [numAfter] at h
    by_cases hb : b = 0x30
    · subst hb
      simp only [if_true] at h
      cases hp : parseFracExp bs with
      | none => rw [hp] at h; cases h
      | some t =>
        obtain ⟨f, s, e, r⟩ := t
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨P, rfl, hP⟩ := parseFracExp_prefix hp
        exact ⟨0x30 :: P, rfl, by simp [numAfter, hP]⟩
    · simp only [if_neg hb] at h
      by_cases hd : isDigit b = true
      · simp only [hd, if_true] at h
        cases hp : parseFracExp (takeDigits bs).2 with
        | none => rw [hp] at h; cases h
        | some t =>
          obtain ⟨f, s, e, r⟩ := t
          rw [hp] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨P, hS, hP⟩ := parseFracExp_prefix hp
          have hnil : (takeDigits P).1 = [] :=
            takeDigits_nil_prefix (r := r) (by rw [← hS]; exact takeDigits_rest bs)
          have ht := takeDigits_app (takeDigits_digits bs) hnil
          refine ⟨b :: ((takeDigits bs).1 ++ P), ?_, ?_⟩
          · simp only [List.cons_append, List.append_assoc, ← hS, ← takeDigits_append bs]
          · simp [numAfter, hb, hd, ht, hP]
      · simp [hd] at h

theorem parseNumber_minus (r : Bytes) : parseNumber (0x2D :: r) = numAfter true r := rfl

theorem parseNumber_nonminus {S : Bytes} (h : S.head? ≠ some 0x2D) :
    parseNumber S = numAfter false S := by
  unfold parseNumber
  split
  · simp at h
  · rfl

/-- The consumed prefix parses to the same lexeme with nothing left. -/
theorem parseNumber_prefix {n : NumberLexeme} {S rest : Bytes}
    (h : parseNumber S = some (n, rest)) :
    ∃ P, S = P ++ rest ∧ parseNumber P = some (n, []) := by
  by_cases hm : S.head? = some 0x2D
  · cases S with
    | nil => simp at hm
    | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      rw [parseNumber_minus] at h
      obtain ⟨P, rfl, hP⟩ := numAfter_prefix h
      exact ⟨0x2D :: P, rfl, by rw [parseNumber_minus, hP]⟩
  · rw [parseNumber_nonminus hm] at h
    obtain ⟨P, hS, hP⟩ := numAfter_prefix h
    refine ⟨P, hS, ?_⟩
    rw [parseNumber_nonminus, hP]
    cases P with
    | nil => simp
    | cons c t => rw [hS] at hm; simpa using hm

theorem parseExp_none_rest {sg : Option Bool} {S r : Bytes}
    (h : parseExp S = some (sg, none, r)) : r = S := by
  cases S with
  | nil => simp [parseExp] at h; exact h.2
  | cons c cs =>
    by_cases hc : c = 0x65 ∨ c = 0x45
    · exfalso
      have key : ∀ (g : Option Bool) (T : Bytes), expAfterSign g T ≠ some (sg, none, r) := by
        intro g T; unfold expAfterSign; split <;> simp
      cases cs with
      | nil => rw [parseExp_exp_nil hc] at h; cases h
      | cons d ds =>
        by_cases h1 : d = 0x2B
        · subst h1; rw [parseExp_exp_plus hc] at h; exact key _ _ h
        by_cases h2 : d = 0x2D
        · subst h2; rw [parseExp_exp_minus hc] at h; exact key _ _ h
        rw [parseExp_exp_other hc h1 h2] at h; exact key _ _ h
    · rw [parseExp_nonexp (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.2.symm

theorem parseFracExp_none_rest {sg : Option Bool} {S r : Bytes}
    (h : parseFracExp S = some (none, sg, none, r)) : r = S := by
  cases S with
  | nil => simp [parseFracExp, parseExp] at h; exact h.2
  | cons c cs =>
    by_cases hc : c = 0x2E
    · subst hc
      change fracAfter cs = _ at h
      unfold fracAfter at h
      split at h
      · cases h
      · split at h <;> simp at h
    · rw [parseFracExp_nondot hc] at h
      cases hp : parseExp (c :: cs) with
      | none => rw [hp] at h; cases h
      | some t =>
        obtain ⟨s', e', r'⟩ := t
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, rfl⟩ := h
        exact parseExp_none_rest hp

private theorem numAfter_int {neg : Bool} {n : NumberLexeme} {P : Bytes}
    (h : numAfter neg P = some (n, [])) (hi : n.isIntLexeme = true) :
    P = n.intDigits ∧ n.neg = neg ∧ P ≠ [] ∧ P.head? ≠ some 0x2D := by
  cases P with
  | nil => simp [numAfter] at h
  | cons b bs =>
    simp only [numAfter] at h
    by_cases hb : b = 0x30
    · subst hb
      simp only [if_true] at h
      cases hp : parseFracExp bs with
      | none => rw [hp] at h; cases h
      | some t =>
        obtain ⟨f, s, e, r⟩ := t
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [NumberLexeme.isIntLexeme, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have := parseFracExp_none_rest hp
        subst this; simp
    · simp only [if_neg hb] at h
      by_cases hd : isDigit b = true
      · simp only [hd, if_true] at h
        cases hp : parseFracExp (takeDigits bs).2 with
        | none => rw [hp] at h; cases h
        | some t =>
          obtain ⟨f, s, e, r⟩ := t
          rw [hp] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [NumberLexeme.isIntLexeme, Bool.and_eq_true, Option.isNone_iff_eq_none] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have h2 := parseFracExp_none_rest hp
          have h3 := takeDigits_append bs
          rw [← h2, List.append_nil] at h3
          refine ⟨by simp [← h3], rfl, by simp, ?_⟩
          intro hm
          simp only [List.head?_cons, Option.some.injEq] at hm
          subst hm; revert hd; decide
      · simp [hd] at h

/-- For an integer lexeme the `int64` span parser sees exactly its digits. -/
theorem parseInt64Span_of_int {n : NumberLexeme} {P : Bytes}
    (h : parseNumber P = some (n, [])) (hi : n.isIntLexeme = true) :
    parseInt64Span P = n.intValue := by
  simp only [NumberLexeme.intValue, hi, if_true]
  by_cases hm : P.head? = some 0x2D
  · cases P with
    | nil => simp at hm
    | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      rw [parseNumber_minus] at h
      obtain ⟨h1, h2, h3, -⟩ := numAfter_int h hi
      simp only [parseInt64Span, if_true, if_neg h3, h2, ← h1]
  · rw [parseNumber_nonminus hm] at h
    obtain ⟨h1, h2, h3, h4⟩ := numAfter_int h hi
    cases P with
    | nil => exact absurd rfl h3
    | cons c cs =>
      have hc : c ≠ 0x2D := by simpa using h4
      simp only [parseInt64Span, if_neg hc, h2, ← h1]

/-- Value of a number that is not taken by the `int64` path. -/
theorem numberValue_real {f32 : Bool} {n : NumberLexeme} {P : Bytes}
    (h : parseNumber P = some (n, [])) (hi : n.intValue = none) :
    numberValue f32 n = match parseF64Spec P with
      | none => none
      | some x => some (.real (if f32 && decide (n.mantissa ≠ 0) then castF64ToF32 x else x)) := by
  unfold numberValue parseF64Spec
  simp only [hi, h, if_true]
  by_cases hm : n.mantissa = 0
  · simp [hm]
  · simp only [if_neg hm]
    cases roundToBinary64 n.exactValue <;> simp [hm]

end GlTF.C.Proofs
