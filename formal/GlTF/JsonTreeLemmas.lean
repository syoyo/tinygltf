import GlTF.JsonTree

/-!
  Lemmas for the fuel-bounded JSON tree parser in `GlTF.JsonTree`.
-/

namespace GlTF.Json

/-! ## Whitespace skipping -/

theorem skipWs_length_le (l : Bytes) : (skipWs l).length ≤ l.length := by
  rw [skipWs_length]
  exact Nat.sub_le _ _

theorem skipWs_some_tail_lt {b : UInt8} {bs l : Bytes}
    (h : skipWs l = b :: bs) : bs.length < l.length := by
  have hlen := congrArg List.length h
  simp only [List.length_cons] at hlen
  rw [skipWs_length] at hlen
  omega

/-! ## Fixed-prefix matching -/

theorem matchPrefix_some_iff (lit input rest : Bytes) :
    matchPrefix lit input = some rest ↔ input = lit ++ rest := by
  induction lit generalizing input with
  | nil =>
    cases input <;> simp [matchPrefix]
  | cons l ls ih =>
    cases input with
    | nil => simp [matchPrefix]
    | cons b bs =>
      by_cases h : l = b
      · subst h
        simp [matchPrefix, ih]
      · have h' : b ≠ l := fun hb => h hb.symm
        simp [matchPrefix, h, h']

theorem matchPrefix_spec {lit input rest : Bytes}
    (h : matchPrefix lit input = some rest) :
    ∃ pre, input = pre ++ rest ∧ pre = lit :=
  ⟨lit, (matchPrefix_some_iff lit input rest).mp h, rfl⟩

theorem matchPrefix_length {lit input rest : Bytes}
    (h : matchPrefix lit input = some rest) :
    rest.length + lit.length = input.length := by
  have hi := (matchPrefix_some_iff lit input rest).mp h
  rw [hi, List.length_append, Nat.add_comm]

theorem matchPrefix_length_le {lit input rest : Bytes}
    (h : matchPrefix lit input = some rest) :
    lit.length ≤ input.length := by
  have hlen := matchPrefix_length h
  omega

theorem matchPrefix_rest_lt {lit input rest : Bytes}
    (h : matchPrefix lit input = some rest) (hlit : lit ≠ []) :
    rest.length < input.length := by
  have hlen := matchPrefix_length h
  have hpos : 0 < lit.length := by
    cases lit with
    | nil => exact absurd rfl hlit
    | cons _ _ => simp
  omega

theorem matchPrefix_none (lit input : Bytes) :
    matchPrefix lit input = none ↔ ¬ ∃ rest, input = lit ++ rest := by
  constructor
  · intro h ⟨rest, hr⟩
    have hs : matchPrefix lit input = some rest :=
      (matchPrefix_some_iff lit input rest).mpr hr
    rw [h] at hs
    cases hs
  · intro hne
    cases hm : matchPrefix lit input with
    | none => rfl
    | some rest =>
      exact absurd ⟨rest, (matchPrefix_some_iff lit input rest).mp hm⟩ hne

/-! ## String parsing -/

theorem stringLoop_rest_lt (acc input dec rest : Bytes)
    (h : stringLoop acc input = some (dec, rest)) : rest.length < input.length := by
  fun_induction stringLoop acc input generalizing dec rest
  all_goals simp_all
  all_goals omega

theorem parseStringRaw_rest_lt {input dec rest : Bytes}
    (h : parseStringRaw input = some (dec, rest)) : rest.length < input.length := by
  cases input with
  | nil => simp [parseStringRaw] at h
  | cons b bs =>
    simp only [parseStringRaw] at h
    split at h
    · rename_i rest' heq
      have h1 := stringLoop_rest_lt [] rest' dec rest h
      have hlen := congrArg List.length heq
      simp only [List.length_cons] at *
      omega
    · cases h

/-! ## Number parsing -/

theorem takeDigits_snd_length_le : ∀ (input : Bytes),
    (takeDigits input).2.length ≤ input.length
  | [] => by simp [takeDigits]
  | b :: bs => by
      unfold takeDigits
      split
      · rename_i hb
        have ih := takeDigits_snd_length_le bs
        simp only [List.length_cons]
        omega
      · simp

theorem expAfterSign_rest_le {sgn : Option Bool} {rest : Bytes}
    {so : Option Bool} {ed : Option Bytes} {r : Bytes}
    (h : expAfterSign sgn rest = some (so, ed, r)) : r.length ≤ rest.length := by
  unfold expAfterSign at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, hr⟩ := h
    rw [← hr]
    exact takeDigits_snd_length_le rest

theorem parseExp_rest_le {input : Bytes} {sgn : Option Bool} {ed : Option Bytes}
    {r : Bytes} (h : parseExp input = some (sgn, ed, r)) : r.length ≤ input.length := by
  cases input with
  | nil =>
    simp [parseExp] at h
    obtain ⟨-, -, rfl⟩ := h
    simp
  | cons e rest =>
    simp only [parseExp] at h
    by_cases hc : e = 0x65 ∨ e = 0x45
    · rw [if_pos hc] at h
      cases rest with
      | nil =>
        split at h
        · rename_i rr heq
          cases heq
        · rename_i rr heq
          cases heq
        · have h1 := expAfterSign_rest_le h
          simp only [List.length_cons, List.length_nil] at *
          omega
      | cons c r =>
        split at h
        · rename_i rr heq
          have h1 := expAfterSign_rest_le h
          have hlen := congrArg List.length heq
          simp only [List.length_cons] at *
          omega
        · rename_i rr heq
          have h1 := expAfterSign_rest_le h
          have hlen := congrArg List.length heq
          simp only [List.length_cons] at *
          omega
        · have h1 := expAfterSign_rest_le h
          simp only [List.length_cons] at *
          omega
    · rw [if_neg hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, hr⟩ := h
      rw [← hr]
      exact Nat.le_refl _

theorem fracAfter_rest_le {rest : Bytes} {frac : Option Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes}
    (h : fracAfter rest = some (frac, sgn, ed, r)) : r.length ≤ rest.length := by
  unfold fracAfter at h
  split at h
  · cases h
  · rename_i hne
    cases he : parseExp (takeDigits rest).2 with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨s2, e2, r2⟩
      rw [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, -, hr⟩ := h
      rw [← hr]
      have h1 := parseExp_rest_le he
      have h2 := takeDigits_snd_length_le rest
      omega

theorem parseFracExp_rest_le {input : Bytes} {frac : Option Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes}
    (h : parseFracExp input = some (frac, sgn, ed, r)) : r.length ≤ input.length := by
  cases input with
  | nil =>
    simp [parseFracExp, parseExp] at h
    obtain ⟨-, -, -, rfl⟩ := h
    simp
  | cons b bs =>
    simp only [parseFracExp] at h
    split at h
    · rename_i rest heq
      have h1 := fracAfter_rest_le h
      rw [heq]
      simp only [List.length_cons]
      omega
    · cases he : parseExp (b :: bs) with
      | none => rw [he] at h; cases h
      | some p =>
        rcases p with ⟨s2,e2,r2⟩
        rw [he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, -, hr⟩ := h
        rw [← hr]
        exact parseExp_rest_le he

theorem numAfter_rest_lt {neg : Bool} {r : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : numAfter neg r = some (n, rest)) : rest.length < r.length := by
  cases r with
  | nil => simp [numAfter] at h
  | cons b bs =>
    simp only [numAfter] at h
    by_cases hb : b = 0x30
    · rw [if_pos hb] at h
      cases hf : parseFracExp bs with
      | none => rw [hf] at h; cases h
      | some p =>
        rcases p with ⟨frac, sgn, ed, r'⟩
        rw [hf] at h
        simp only at h
        injection h with hp
        injection hp with hlex hrest
        subst hrest
        have h1 := parseFracExp_rest_le hf
        simp only [List.length_cons]
        omega
    · rw [if_neg hb] at h
      by_cases hd : isDigit b = true
      · rw [if_pos hd] at h
        cases hf : parseFracExp (takeDigits bs).2 with
        | none => rw [hf] at h; cases h
        | some p =>
          rcases p with ⟨frac, sgn, ed, r'⟩
          rw [hf] at h
          simp only at h
          injection h with hp
          injection hp with hlex hrest
          subst hrest
          have h1 := parseFracExp_rest_le hf
          have h2 := takeDigits_snd_length_le bs
          simp only [List.length_cons]
          omega
      · rw [if_neg hd] at h
        cases h

theorem parseNumber_rest_lt {input : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : parseNumber input = some (n, rest)) : rest.length < input.length := by
  cases input with
  | nil => simp [parseNumber, numAfter] at h
  | cons b bs =>
    simp only [parseNumber] at h
    split at h
    · rename_i r heq
      have h1 := numAfter_rest_lt h
      have hlen := congrArg List.length heq
      simp only [List.length_cons] at *
      omega
    · have h1 := numAfter_rest_lt h
      simp only [List.length_cons] at *
      omega

/-! ## Fuel-bounded parsers consume input -/

theorem parse_fuel_rest_lt_aux : ∀ (fuel : Nat),
    (∀ (f32 : Bool) (input : Bytes) (v : Value) (rest : Bytes),
      parseValue fuel f32 input = some (v, rest) → rest.length < input.length) ∧
    (∀ (f32 : Bool) (input : Bytes) (vs : List Value) (rest : Bytes),
      parseArray fuel f32 input = some (vs, rest) → rest.length < input.length) ∧
    (∀ (f32 : Bool) (input : Bytes) (vs : List Value) (rest : Bytes),
      parseArrayTail fuel f32 input = some (vs, rest) → rest.length < input.length) ∧
    (∀ (f32 : Bool) (input : Bytes) (es : List (Bytes × Value)) (rest : Bytes),
      parseObject fuel f32 input = some (es, rest) → rest.length < input.length) ∧
    (∀ (f32 : Bool) (input : Bytes) (es : List (Bytes × Value)) (rest : Bytes),
      parseObjectTail fuel f32 input = some (es, rest) → rest.length < input.length) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f32 input v rest h; simp [parseValue] at h
    · intro f32 input vs rest h; simp [parseArray] at h
    · intro f32 input vs rest h; simp [parseArrayTail] at h
    · intro f32 input es rest h; simp [parseObject] at h
    · intro f32 input es rest h; simp [parseObjectTail] at h
  | succ fuel ih =>
    rcases ih with ⟨ihV, ihA, ihAT, ihO, ihOT⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- parseValue
      intro f32 input v rest h
      rw [parseValue.eq_def] at h
      dsimp only at h
      cases hs : skipWs input with
      | nil => rw [hs] at h; cases h
      | cons b bs =>
        rw [hs] at h
        dsimp only at h
        have htail := skipWs_some_tail_lt hs
        by_cases hb1 : b = 0x5B
        · rw [if_pos hb1] at h
          cases ha : parseArray fuel f32 bs with
          | none => rw [ha] at h; cases h
          | some p =>
            rcases p with ⟨vs, rest1⟩
            rw [ha] at h
            dsimp only at h
            injection h with hp
            injection hp with hv hrest
            subst hrest
            have hlt := ihA f32 bs vs rest1 ha
            omega
        · rw [if_neg hb1] at h
          by_cases hb2 : b = 0x7B
          · rw [if_pos hb2] at h
            cases ho : parseObject fuel f32 bs with
            | none => rw [ho] at h; cases h
            | some p =>
              rcases p with ⟨es, rest1⟩
              rw [ho] at h
              dsimp only at h
              injection h with hp
              injection hp with hv hrest
              subst hrest
              have hlt := ihO f32 bs es rest1 ho
              omega
          · rw [if_neg hb2] at h
            by_cases hb3 : b = 0x22
            · rw [if_pos hb3] at h
              cases hrs : parseStringRaw (b :: bs) with
              | none => rw [hrs] at h; cases h
              | some p =>
                rcases p with ⟨s, rest1⟩
                rw [hrs] at h
                dsimp only at h
                injection h with hp
                injection hp with hv hrest
                subst hrest
                have hlt := parseStringRaw_rest_lt hrs
                simp only [List.length_cons] at hlt
                omega
            · rw [if_neg hb3] at h
              by_cases hb4 : b = 0x6E
              · rw [if_pos hb4] at h
                cases hm : matchPrefix [0x6E, 0x75, 0x6C, 0x6C] (b :: bs) with
                | none => rw [hm] at h; cases h
                | some rest1 =>
                  rw [hm] at h
                  dsimp only at h
                  injection h with hp
                  injection hp with hv hrest
                  subst hrest
                  have hlt := matchPrefix_rest_lt hm (by simp)
                  simp only [List.length_cons] at hlt
                  omega
              · rw [if_neg hb4] at h
                by_cases hb5 : b = 0x74
                · rw [if_pos hb5] at h
                  cases hm : matchPrefix [0x74, 0x72, 0x75, 0x65] (b :: bs) with
                  | none => rw [hm] at h; cases h
                  | some rest1 =>
                    rw [hm] at h
                    dsimp only at h
                    injection h with hp
                    injection hp with hv hrest
                    subst hrest
                    have hlt := matchPrefix_rest_lt hm (by simp)
                    simp only [List.length_cons] at hlt
                    omega
                · rw [if_neg hb5] at h
                  by_cases hb6 : b = 0x66
                  · rw [if_pos hb6] at h
                    cases hm : matchPrefix [0x66, 0x61, 0x6C, 0x73, 0x65] (b :: bs) with
                    | none => rw [hm] at h; cases h
                    | some rest1 =>
                      rw [hm] at h
                      dsimp only at h
                      injection h with hp
                      injection hp with hv hrest
                      subst hrest
                      have hlt := matchPrefix_rest_lt hm (by simp)
                      simp only [List.length_cons] at hlt
                      omega
                  · rw [if_neg hb6] at h
                    cases hn : parseNumber (b :: bs) with
                    | none => rw [hn] at h; cases h
                    | some p =>
                      rcases p with ⟨n, rest1⟩
                      rw [hn] at h
                      dsimp only at h
                      cases hv : numberValue f32 n with
                      | none => rw [hv] at h; cases h
                      | some val =>
                        rw [hv] at h
                        dsimp only at h
                        injection h with hp
                        injection hp with hv' hrest
                        subst hrest
                        have hlt := parseNumber_rest_lt hn
                        simp only [List.length_cons] at hlt
                        omega
    · -- parseArray
      intro f32 input vs rest h
      rw [parseArray.eq_def] at h
      dsimp only at h
      cases hs : skipWs input with
      | nil => rw [hs] at h; cases h
      | cons b bs =>
        rw [hs] at h
        dsimp only at h
        have htail := skipWs_some_tail_lt hs
        by_cases hb : b = 0x5D
        · rw [if_pos hb] at h
          injection h with hp
          injection hp with hvs hrest
          subst hrest
          omega
        · rw [if_neg hb] at h
          have hlt := ihAT f32 (b :: bs) vs rest h
          simp only [List.length_cons] at hlt
          omega
    · -- parseArrayTail
      intro f32 input vs rest h
      rw [parseArrayTail.eq_def] at h
      dsimp only at h
      cases hv : parseValue fuel f32 input with
      | none => rw [hv] at h; cases h
      | some p =>
        rcases p with ⟨v, rest1⟩
        rw [hv] at h
        dsimp only at h
        have hlt1 := ihV f32 input v rest1 hv
        cases hs : skipWs rest1 with
        | nil => rw [hs] at h; cases h
        | cons b bs =>
          rw [hs] at h
          dsimp only at h
          have hbs := skipWs_some_tail_lt hs
          by_cases hb : b = 0x2C
          · rw [if_pos hb] at h
            cases hr : parseArrayTail fuel f32 (skipWs bs) with
            | none => rw [hr] at h; cases h
            | some p2 =>
              rcases p2 with ⟨vs2, rest2⟩
              rw [hr] at h
              dsimp only at h
              injection h with hp
              injection hp with hvs hrest
              subst hrest
              have hlt2 := ihAT f32 (skipWs bs) vs2 rest2 hr
              have hskip := skipWs_length_le bs
              omega
          · rw [if_neg hb] at h
            by_cases hc : b = 0x5D
            · rw [if_pos hc] at h
              injection h with hp
              injection hp with hvs hrest
              subst hrest
              omega
            · rw [if_neg hc] at h
              cases h
    · -- parseObject
      intro f32 input es rest h
      rw [parseObject.eq_def] at h
      dsimp only at h
      cases hs : skipWs input with
      | nil => rw [hs] at h; cases h
      | cons b bs =>
        rw [hs] at h
        dsimp only at h
        have htail := skipWs_some_tail_lt hs
        by_cases hb : b = 0x7D
        · rw [if_pos hb] at h
          injection h with hp
          injection hp with hes hrest
          subst hrest
          omega
        · rw [if_neg hb] at h
          have hlt := ihOT f32 (b :: bs) es rest h
          simp only [List.length_cons] at hlt
          omega
    · -- parseObjectTail
      intro f32 input es rest h
      rw [parseObjectTail.eq_def] at h
      dsimp only at h
      cases hk : parseStringRaw input with
      | none => rw [hk] at h; cases h
      | some p =>
        rcases p with ⟨k, rest1⟩
        rw [hk] at h
        dsimp only at h
        have hlt1 := parseStringRaw_rest_lt hk
        cases hs : skipWs rest1 with
        | nil => rw [hs] at h; cases h
        | cons b bs =>
          rw [hs] at h
          have hbs := skipWs_some_tail_lt hs
          split at h
          · rename_i bs' heq
            have hlen := congrArg List.length heq
            simp only [List.length_cons] at hlen
            cases hv : parseValue fuel f32 (skipWs bs') with
            | none => rw [hv] at h; cases h
            | some p2 =>
              rcases p2 with ⟨v, rest2⟩
              rw [hv] at h
              dsimp only at h
              have hlt2 := ihV f32 (skipWs bs') v rest2 hv
              have hskip := skipWs_length_le bs'
              cases hs2 : skipWs rest2 with
              | nil => rw [hs2] at h; cases h
              | cons b2 bs2 =>
                rw [hs2] at h
                dsimp only at h
                have hbs2 := skipWs_some_tail_lt hs2
                by_cases hc : b2 = 0x2C
                · rw [if_pos hc] at h
                  cases hr : parseObjectTail fuel f32 (skipWs bs2) with
                  | none => rw [hr] at h; cases h
                  | some p3 =>
                    rcases p3 with ⟨es3, rest3⟩
                    rw [hr] at h
                    dsimp only at h
                    injection h with hp
                    injection hp with hes hrest
                    subst hrest
                    have hlt3 := ihOT f32 (skipWs bs2) es3 rest3 hr
                    have hskip2 := skipWs_length_le bs2
                    omega
                · rw [if_neg hc] at h
                  by_cases hc2 : b2 = 0x7D
                  · rw [if_pos hc2] at h
                    injection h with hp
                    injection hp with hes hrest
                    subst hrest
                    omega
                  · rw [if_neg hc2] at h
                    cases h
          · cases h

theorem parseValue_rest_lt {fuel : Nat} {f32 : Bool} {input : Bytes}
    {v : Value} {rest : Bytes}
    (h : parseValue fuel f32 input = some (v, rest)) :
    rest.length < input.length :=
  (parse_fuel_rest_lt_aux fuel).1 f32 input v rest h

theorem parseArray_rest_lt {fuel : Nat} {f32 : Bool} {input : Bytes}
    {vs : List Value} {rest : Bytes}
    (h : parseArray fuel f32 input = some (vs, rest)) :
    rest.length < input.length :=
  (parse_fuel_rest_lt_aux fuel).2.1 f32 input vs rest h

theorem parseArrayTail_rest_lt {fuel : Nat} {f32 : Bool} {input : Bytes}
    {vs : List Value} {rest : Bytes}
    (h : parseArrayTail fuel f32 input = some (vs, rest)) :
    rest.length < input.length :=
  (parse_fuel_rest_lt_aux fuel).2.2.1 f32 input vs rest h

theorem parseObject_rest_lt {fuel : Nat} {f32 : Bool} {input : Bytes}
    {es : List (Bytes × Value)} {rest : Bytes}
    (h : parseObject fuel f32 input = some (es, rest)) :
    rest.length < input.length :=
  (parse_fuel_rest_lt_aux fuel).2.2.2.1 f32 input es rest h

theorem parseObjectTail_rest_lt {fuel : Nat} {f32 : Bool} {input : Bytes}
    {es : List (Bytes × Value)} {rest : Bytes}
    (h : parseObjectTail fuel f32 input = some (es, rest)) :
    rest.length < input.length :=
  (parse_fuel_rest_lt_aux fuel).2.2.2.2 f32 input es rest h

/-! ## Fuel unfolding -/

theorem parseValue_eq_of_fuel {fuel : Nat} {f32 : Bool} {input : Bytes}
    (h : 3 * input.length + 1 ≤ fuel) :
    parseValue fuel f32 input =
      match skipWs input with
      | [] => none
      | b :: bs =>
        if b = 0x5B then
          match parseArray (fuel - 1) f32 bs with
          | none => none
          | some (vs, rest) => some (.array vs, rest)
        else if b = 0x7B then
          match parseObject (fuel - 1) f32 bs with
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
            | some v => some (v, rest) := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [parseValue.eq_def]
    dsimp only
    rfl

theorem parseArray_eq_of_fuel {fuel : Nat} {f32 : Bool} {input : Bytes}
    (h : 3 * input.length + 3 ≤ fuel) :
    parseArray fuel f32 input =
      match skipWs input with
      | [] => none
      | b :: bs =>
        if b = 0x5D then some ([], bs)
        else parseArrayTail (fuel - 1) f32 (b :: bs) := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [parseArray.eq_def]
    dsimp only
    rfl

theorem parseArrayTail_eq_of_fuel {fuel : Nat} {f32 : Bool} {input : Bytes}
    (h : 3 * input.length + 2 ≤ fuel) :
    parseArrayTail fuel f32 input =
      match parseValue (fuel - 1) f32 input with
      | none => none
      | some (v, rest) =>
        match skipWs rest with
        | [] => none
        | b :: bs =>
          if b = 0x2C then
            match parseArrayTail (fuel - 1) f32 (skipWs bs) with
            | none => none
            | some (vs, rest2) => some (v :: vs, rest2)
          else if b = 0x5D then some ([v], bs)
          else none := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [parseArrayTail.eq_def]
    dsimp only
    rfl

theorem parseObject_eq_of_fuel {fuel : Nat} {f32 : Bool} {input : Bytes}
    (h : 3 * input.length + 3 ≤ fuel) :
    parseObject fuel f32 input =
      match skipWs input with
      | [] => none
      | b :: bs =>
        if b = 0x7D then some ([], bs)
        else parseObjectTail (fuel - 1) f32 (b :: bs) := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [parseObject.eq_def]
    dsimp only
    rfl

theorem parseObjectTail_eq_of_fuel {fuel : Nat} {f32 : Bool} {input : Bytes}
    (h : 3 * input.length + 2 ≤ fuel) :
    parseObjectTail fuel f32 input =
      match parseStringRaw input with
      | none => none
      | some (k, rest) =>
        match skipWs rest with
        | 0x3A :: bs =>
          match parseValue (fuel - 1) f32 (skipWs bs) with
          | none => none
          | some (v, rest2) =>
            match skipWs rest2 with
            | [] => none
            | b :: bs2 =>
              if b = 0x2C then
                match parseObjectTail (fuel - 1) f32 (skipWs bs2) with
                | none => none
                | some (es, rest3) => some ((k, v) :: es, rest3)
              else if b = 0x7D then some ([(k, v)], bs2)
              else none
        | _ => none := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    rw [parseObjectTail.eq_def]
    dsimp only
    rfl

/-! ## Public document parser -/

theorem parseDocument_spec (f32 : Bool) (input : Bytes) (v : Value) :
    parseDocument f32 input = some v ↔
      skipWs input ≠ [] ∧
      ∃ rest : Bytes,
        parseValue (3 * input.length + 1) f32 (skipWs input) = some (v, rest) ∧
        skipWs rest = [] := by
  unfold parseDocument
  cases hs : skipWs input with
  | nil => simp
  | cons b bs =>
    dsimp only
    simp only [List.cons_ne_nil, ne_eq, not_false_eq_true, true_and]
    cases hp : parseValue (3 * input.length + 1) f32 (b :: bs) with
    | none => simp
    | some p =>
      rcases p with ⟨v', rest⟩
      dsimp only
      by_cases ht : skipWs rest = []
      · rw [if_pos ht]
        simp only [Option.some.injEq]
        constructor
        · intro h
          subst h
          exact ⟨rest, rfl, ht⟩
        · rintro ⟨rest1, hpair, _⟩
          injection hpair with hvv _
      · rw [if_neg ht]
        constructor
        · intro h
          cases h
        · rintro ⟨rest1, hpair, hws⟩
          simp only [Option.some.injEq] at hpair
          injection hpair with _ hrest
          subst hrest
          exact False.elim (ht hws)

/-! ## Nesting height -/

mutual
/-- Container levels below a value: how much deeper than the value itself its
    recursive descent goes (0 for scalars and empty containers). -/
def Value.height : Value → Nat
  | .array vs => heightVals vs
  | .object es => heightEntries es
  | _ => 0
def heightVals : List Value → Nat
  | [] => 0
  | v :: vs => max (v.height + 1) (heightVals vs)
def heightEntries : List (Bytes × Value) → Nat
  | [] => 0
  | (_, v) :: es => max (v.height + 1) (heightEntries es)
end

theorem height_array {vs : List Value} {v : Value} (h : v ∈ vs) :
    v.height + 1 ≤ (Value.array vs).height := by
  rw [Value.height]
  induction vs with
  | nil => simp at h
  | cons w vs ih =>
    rw [heightVals]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem height_object {es : List (Bytes × Value)} {x : Bytes × Value} (h : x ∈ es) :
    x.2.height + 1 ≤ (Value.object es).height := by
  rw [Value.height]
  induction es with
  | nil => simp at h
  | cons w es ih =>
    obtain ⟨k, v⟩ := w
    rw [heightEntries]
    rcases List.mem_cons.mp h with rfl | h
    · dsimp only; omega
    · have := ih h; omega

end GlTF.Json
