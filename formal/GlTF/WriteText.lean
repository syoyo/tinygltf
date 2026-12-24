/-
  Parsing the text that the writer makes (`Write.dump`) gives the tree it was
  made from, except that a number becomes what its text reads as: the double
  2.0 is written as `2`, which reads as an integer.

  The text of a double is not specified digit by digit: `FmtOk` says that it
  is a number literal that reads as the same double. That `tg3json__dtoa_c`
  has this property is an assumption (it checks its digits by parsing them),
  which cdiff tests.
-/
import GlTF.Write
import GlTF.JsonTreeLemmas

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

/-- What may follow a value in a JSON text of the writer. -/
def Delim (rest : GlTF.Bytes) : Prop :=
  rest = [] ∨ ∃ b r, rest = b :: r ∧ (b = 0x2c ∨ b = 0x5d ∨ b = 0x7d ∨ b = 0x0a ∨ b = 0x20)

/-- `t` is a number literal with the value `x`. -/
def FmtOk (t : GlTF.Bytes) (x : Binary64) : Prop :=
  ∃ n v, (∀ rest, Delim rest → parseNumber (t ++ rest) = some (n, rest)) ∧
    numberValue false n = some v ∧ toDouble? v = some x

/-- What the text of a double reads as. -/
def reread (fmt : Binary64 → GlTF.Bytes) (x : Binary64) : Value :=
  match parseNumber (fmt x) with
  | some (n, _) => (numberValue false n).getD (.real x)
  | none => .real x

mutual
def canon (fmt : Binary64 → GlTF.Bytes) : Value → Value
  | .real x => reread fmt x
  | .array vs => .array (canonList fmt vs)
  | .object es => .object (canonEntries fmt es)
  | v => v
def canonList (fmt : Binary64 → GlTF.Bytes) : List Value → List Value
  | [] => []
  | v :: vs => canon fmt v :: canonList fmt vs
def canonEntries (fmt : Binary64 → GlTF.Bytes) : Entries → Entries
  | [] => []
  | (k, v) :: es => (k, canon fmt v) :: canonEntries fmt es
end

mutual
/-- Numbers that a C tree can hold: integers are `int64_t`. -/
def fits : Value → Bool
  | .int n => decide (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807)
  | .real x => decide (x.mant < 2 ^ 52)
  | .array vs => fitsList vs
  | .object es => fitsEntries es
  | _ => true
def fitsList : List Value → Bool
  | [] => true
  | v :: vs => fits v && fitsList vs
def fitsEntries : Entries → Bool
  | [] => true
  | (_, v) :: es => fits v && fitsEntries es
end

/-! ### White space -/

theorem nl_ws (ind d : Nat) : ∀ b ∈ nl ind d, isWs b = true := by
  intro b hb
  unfold nl at hb
  split at hb
  · simp at hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rw [(List.mem_replicate.mp hb).2]; decide

theorem skip_nl (ind d : Nat) (t : GlTF.Bytes) : skipWs (nl ind d ++ t) = skipWs t :=
  skipWs_append_ws _ _ (nl_ws ind d)

theorem delim_nl (ind d : Nat) (b : UInt8) (t : GlTF.Bytes) (hb : b = 0x2c ∨ b = 0x5d ∨ b = 0x7d) :
    Delim (nl ind d ++ b :: t) := by
  right
  unfold nl
  split
  · exact ⟨b, t, rfl, by rcases hb with h | h | h <;> simp [h]⟩
  · exact ⟨0x0a, _, rfl, by simp⟩

/-! ### Numbers -/

theorem isDigit_natDigit (k : Nat) (h : k < 10) :
    isDigit (48 + k).toUInt8 = true ∧ digitVal (48 + k).toUInt8 = k := by
  have : ∀ k : Fin 10, isDigit (48 + k.1).toUInt8 = true ∧ digitVal (48 + k.1).toUInt8 = k.1 := by decide
  exact this ⟨k, h⟩

theorem natDigits_spec (n : Nat) :
    (natDigits n).all isDigit = true ∧ digitsToNat (natDigits n) = n ∧ natDigits n ≠ [] ∧
    (n = 0 ∧ natDigits n = [0x30] ∨ 0 < n ∧ (natDigits n).head? ≠ some 0x30) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natDigits]
    split
    · rename_i h
      have hk := isDigit_natDigit n h
      refine ⟨by simp only [List.all_cons, List.all_nil, hk.1, Bool.and_self], by simp only [digitsToNat, hk.2, List.length_nil]; omega, by simp, ?_⟩
      by_cases h0 : n = 0
      · subst h0; left; exact ⟨rfl, by decide⟩
      · right
        refine ⟨by omega, ?_⟩
        have : ∀ k : Fin 10, k.1 ≠ 0 → (48 + k.1).toUInt8 ≠ 0x30 := by decide
        simpa using this ⟨n, h⟩ h0
    · rename_i h
      have hk := isDigit_natDigit (n % 10) (Nat.mod_lt _ (by decide))
      obtain ⟨i1, i2, i3, i4⟩ := ih (n / 10) (by omega)
      refine ⟨by simp only [List.all_append, i1, List.all_cons, List.all_nil, hk.1, Bool.and_self], ?_, by simp, Or.inr ⟨by omega, ?_⟩⟩
      · rw [digitsToNat_append, i2]; simp only [digitsToNat, hk.2, List.length_nil, List.length_cons]; omega
      · rcases i4 with ⟨h0, _⟩ | ⟨_, h0⟩
        · omega
        · cases hc : natDigits (n / 10) with
          | nil => exact absurd hc i3
          | cons a l => rw [hc] at h0; simpa using h0

theorem delim_head {rest : GlTF.Bytes} (h : Delim rest) :
    takeDigits rest = ([], rest) ∧ parseFracExp rest = some (none, none, none, rest) := by
  rcases h with rfl | ⟨b, r, rfl, h⟩
  · exact ⟨rfl, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [takeDigits, isDigit], by simp [parseFracExp, parseExp]⟩

theorem takeDigits_run {ds rest : GlTF.Bytes} (h : ds.all isDigit = true) (hr : Delim rest) :
    takeDigits (ds ++ rest) = (ds, rest) := by
  induction ds with
  | nil => exact (delim_head hr).1
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [takeDigits, h.1, ih h.2]

theorem numAfter_digits {neg : Bool} {ds rest : GlTF.Bytes} (h : ds.all isDigit = true) (hne : ds ≠ [])
    (h0 : ds = [0x30] ∨ ds.head? ≠ some 0x30) (hr : Delim rest) :
    numAfter neg (ds ++ rest) = some (⟨neg, ds, none, none, none⟩, rest) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h0 with h0 | h0
    · injection h0 with h1 h2
      subst h1; subst h2
      simp [numAfter, (delim_head hr).2]
    · have hd : d ≠ 0x30 := by simpa using h0
      simp [numAfter, hd, h.1, takeDigits_run h.2 hr, (delim_head hr).2]

theorem spanLoop_eq (limit : Nat) : ∀ (ds : GlTF.Bytes) (acc : Nat), ds.all isDigit = true →
    acc * 10 ^ ds.length + digitsToNat ds ≤ limit →
    spanLoop limit acc ds = some (acc * 10 ^ ds.length + digitsToNat ds)
  | [], acc, _, _ => by simp [spanLoop, digitsToNat]
  | d :: ds, acc, h, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e : acc * 10 ^ (d :: ds).length + digitsToNat (d :: ds) =
        (acc * 10 + digitVal d) * 10 ^ ds.length + digitsToNat ds := by
      simp only [List.length_cons, digitsToNat, Nat.pow_succ, Nat.add_mul]
      rw [Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc]; omega
    rw [e] at hl ⊢
    have hp : 0 < 10 ^ ds.length := Nat.pow_pos (by decide)
    have h1 : acc * 10 + digitVal d ≤ limit :=
      Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_add_right _ _)) hl
    have h2 : acc ≤ (limit - digitVal d) / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    rw [spanLoop, if_pos h.1, if_pos h2]
    exact spanLoop_eq limit ds _ h.2 hl

/-- The text of an integer reads as that integer. -/
theorem intText_parse (n : Int) (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    ∃ l, (∀ rest, Delim rest → parseNumber (intText n ++ rest) = some (l, rest)) ∧
      numberValue false l = some (.int n) := by
  cases n with
  | ofNat n =>
    obtain ⟨h1, h2, h3, h4⟩ := natDigits_spec n
    have h4' : natDigits n = [0x30] ∨ (natDigits n).head? ≠ some 0x30 := h4.imp And.right And.right
    refine ⟨⟨false, natDigits n, none, none, none⟩, fun rest hr => ?_, ?_⟩
    · have := numAfter_digits (neg := false) h1 h3 h4' hr
      cases hc : natDigits n with
      | nil => exact absurd hc h3
      | cons a l =>
        rw [hc] at this h1
        have ha : a ≠ 0x2d := by
          rintro rfl; simp [isDigit] at h1
        show parseNumber (natDigits n ++ rest) = _
        rw [hc]
        unfold parseNumber
        split
        · rename_i heq; injection heq with h5 _; exact absurd h5 ha
        · exact this
    · have hs := spanLoop_eq 9223372036854775807 (natDigits n) 0 h1 (by rw [h2]; have := h.2; simp at this ⊢; omega)
      simp only [numberValue, NumberLexeme.intValue, NumberLexeme.isIntLexeme, int64Span, hs, h2]
      simp
  | negSucc n =>
    obtain ⟨h1, h2, h3, h4⟩ := natDigits_spec (n + 1)
    have h4' : natDigits (n + 1) = [0x30] ∨ (natDigits (n + 1)).head? ≠ some 0x30 := h4.imp And.right And.right
    refine ⟨⟨true, natDigits (n + 1), none, none, none⟩, fun rest hr => numAfter_digits h1 h3 h4' hr, ?_⟩
    have hs := spanLoop_eq 9223372036854775808 (natDigits (n + 1)) 0 h1 (by rw [h2]; have := h.1; simp; omega)
    simp only [numberValue, NumberLexeme.intValue, NumberLexeme.isIntLexeme, int64Span, hs, h2]
    simp only [Nat.zero_mul, Nat.zero_add, Option.isNone_none, Bool.and_self, ite_true]
    by_cases hb : n + 1 = 9223372036854775808
    · rw [if_pos hb]; simp; omega
    · rw [if_neg hb]; simp; omega

/-- A number literal starts with a digit or a minus sign. -/
theorem parseNumber_head {b : UInt8} {bs : GlTF.Bytes} {r : NumberLexeme × GlTF.Bytes}
    (h : parseNumber (b :: bs) = some r) : b = 0x2d ∨ isDigit b = true := by
  by_cases hb : b = 0x2d
  · exact Or.inl hb
  · right
    have h' : numAfter false (b :: bs) = some r := by
      unfold parseNumber at h
      split at h
      · rename_i heq; injection heq with h5 _; exact absurd h5 hb
      · exact h
    unfold numAfter at h'
    by_cases h0 : b = 0x30
    · subst h0; decide
    · by_cases hd : isDigit b = true
      · exact hd
      · simp [h0, hd] at h'

set_option maxRecDepth 100000 in
theorem number_head_ne {b : UInt8} (h : b = 0x2d ∨ isDigit b = true) :
    isWs b = false ∧ b ≠ 0x5b ∧ b ≠ 0x7b ∧ b ≠ 0x22 ∧ b ≠ 0x6e ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x5d ∧ b ≠ 0x7d := by
  have : ∀ k : Fin 256, (UInt8.ofNat k.1 = 0x2d ∨ isDigit (UInt8.ofNat k.1) = true) →
      isWs (UInt8.ofNat k.1) = false ∧ UInt8.ofNat k.1 ≠ 0x5b ∧ UInt8.ofNat k.1 ≠ 0x7b ∧ UInt8.ofNat k.1 ≠ 0x22 ∧
      UInt8.ofNat k.1 ≠ 0x6e ∧ UInt8.ofNat k.1 ≠ 0x74 ∧ UInt8.ofNat k.1 ≠ 0x66 ∧ UInt8.ofNat k.1 ≠ 0x5d ∧
      UInt8.ofNat k.1 ≠ 0x7d := by decide
  have e : UInt8.ofNat b.toNat = b := by simp
  have := this ⟨b.toNat, b.toNat_lt⟩
  simp only [e] at this
  exact this h

/-- A text that is a number literal, as a value. -/
theorem parseValue_number {t rest : GlTF.Bytes} {n : NumberLexeme} {v : Value} {fuel : Nat}
    (h : ∀ rest, Delim rest → parseNumber (t ++ rest) = some (n, rest)) (hv : numberValue false n = some v)
    (hr : Delim rest) (hf : 0 < fuel) :
    parseValue fuel false (t ++ rest) = some (v, rest) ∧
      ∃ b t', t = b :: t' ∧ isWs b = false ∧ b ≠ 0x5d := by
  cases t with
  | nil => have := h [] (Or.inl rfl); simp [parseNumber, numAfter] at this
  | cons b t =>
    have hn := h rest hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := number_head_ne (parseNumber_head hn)
    refine ⟨?_, b, t, rfl, h1, h8⟩
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hf)
    rw [List.cons_append] at hn ⊢
    simp only [Nat.succ_eq_add_one, parseValue, skipWs_cons_nows h1, h2, h3, h4, h5, h6, h7, ite_false, hn, hv]

/-! ### Strings -/

theorem stringLoop_esc (c : UInt8) (acc rest : GlTF.Bytes) :
    stringLoop acc (escByte c ++ rest) = stringLoop (acc ++ [c]) rest := by
  by_cases h : c.toNat < 0x20
  · have key : ∀ k : Fin 32, ∀ acc rest : GlTF.Bytes,
        stringLoop acc (escByte (UInt8.ofNat k.1) ++ rest) = stringLoop (acc ++ [UInt8.ofNat k.1]) rest := by
      intro k acc rest
      have hx : hex4 ([0x30, 0x30, hexDigit (k.1 / 16), hexDigit (k.1 % 16)] ++ rest) = some k.1 ∧
          utf8Encode k.1 = [UInt8.ofNat k.1] := by
        have : ∀ k : Fin 32, hexVal (hexDigit (k.1 / 16)) = some (k.1 / 16) ∧
          hexVal (hexDigit (k.1 % 16)) = some (k.1 % 16) ∧ utf8Encode k.1 = [UInt8.ofNat k.1] := by decide
        obtain ⟨a, b, c⟩ := this k
        refine ⟨?_, c⟩
        have z : hexVal 0x30 = some 0 := by decide
        simp only [List.cons_append, List.nil_append, hex4, z, a, b]
        congr 1; omega
      have hesc : escByte (UInt8.ofNat k.1) = [0x5c, 0x75, 0x30, 0x30, hexDigit (k.1 / 16), hexDigit (k.1 % 16)] ∨
          k.1 = 8 ∨ k.1 = 9 ∨ k.1 = 10 ∨ k.1 = 12 ∨ k.1 = 13 := by
        have : ∀ k : Fin 32, escByte (UInt8.ofNat k.1) = [0x5c, 0x75, 0x30, 0x30, hexDigit (k.1 / 16), hexDigit (k.1 % 16)] ∨
          k.1 = 8 ∨ k.1 = 9 ∨ k.1 = 10 ∨ k.1 = 12 ∨ k.1 = 13 := by decide
        exact this k
      rcases hesc with he | he
      · rw [he]
        have hk := k.2
        simp only [List.cons_append, List.nil_append] at hx ⊢
        rw [stringLoop]
        simp only [hx.1, hx.2]
        have a1 : ¬ (0xD800 ≤ k.1 ∧ k.1 ≤ 0xDBFF) := by omega
        have a2 : ¬ (0xDC00 ≤ k.1 ∧ k.1 ≤ 0xDFFF) := by omega
        have a3 : k.1 ≤ 0x10FFFF := by omega
        simp [a1, a2, a3]
      · obtain ⟨k, hk⟩ := k
        simp only at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
          (conv => lhs; rw [stringLoop.eq_def]
           simp [escByte])
    have := key ⟨c.toNat, h⟩ acc rest
    simpa using this
  · have h1 : c ≠ 0x08 ∧ c ≠ 0x0c ∧ c ≠ 0x0a ∧ c ≠ 0x0d ∧ c ≠ 0x09 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h (by decide))
    by_cases hq : c = 0x22
    · subst hq; conv => lhs; rw [stringLoop.eq_def]
      simp [escByte]
    · by_cases hb : c = 0x5c
      · subst hb; conv => lhs; rw [stringLoop.eq_def]
        simp [escByte]
      · simp only [escByte, hq, hb, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h, ite_false, List.cons_append,
          List.nil_append]
        conv => lhs; rw [stringLoop.eq_def]
        simp [hq, hb, h]

theorem stringLoop_text : ∀ (s acc rest : GlTF.Bytes),
    stringLoop acc (s.flatMap escByte ++ 0x22 :: rest) = some (acc ++ s, rest)
  | [], acc, rest => by rw [stringLoop.eq_def]; simp
  | c :: s, acc, rest => by
    rw [List.flatMap_cons, List.append_assoc, stringLoop_esc, stringLoop_text s]; simp

theorem parse_strText (s rest : GlTF.Bytes) : parseStringRaw (strText s ++ rest) = some (s, rest) := by
  have : strText s ++ rest = 0x22 :: (s.flatMap escByte ++ 0x22 :: rest) := by simp [strText]
  rw [this]
  simpa [parseStringRaw] using stringLoop_text s [] rest

/-! ### Values -/

/-- The text of a value starts with a character that is not white space and
    does not end an array. -/
def Starts (t : GlTF.Bytes) : Prop := ∃ b t', t = b :: t' ∧ isWs b = false ∧ b ≠ 0x5d

section
variable {fmt : Binary64 → GlTF.Bytes} (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)

theorem reread_eq {x : Binary64} {n : NumberLexeme} {v : Value}
    (h : ∀ rest, Delim rest → parseNumber (fmt x ++ rest) = some (n, rest))
    (hv : numberValue false n = some v) : reread fmt x = v := by
  have := h [] (Or.inl rfl)
  rw [List.append_nil] at this
  simp [reread, this, hv]

theorem skip_start {t rest : GlTF.Bytes} (h : Starts t) (ws : GlTF.Bytes) (hws : ∀ b ∈ ws, isWs b = true) :
    ∃ b t', t = b :: t' ∧ b ≠ 0x5d ∧ skipWs (ws ++ t ++ rest) = b :: (t' ++ rest) := by
  obtain ⟨b, t', rfl, h1, h2⟩ := h
  exact ⟨b, t', rfl, h2, by rw [List.append_assoc, skipWs_append_ws _ _ hws]; exact skipWs_cons_nows h1⟩

theorem colon_skip (ind : Nat) {t rest : GlTF.Bytes} (h : Starts t) :
    ∃ bs, skipWs (colon ind ++ t ++ rest) = 0x3a :: bs ∧ skipWs bs = t ++ rest := by
  obtain ⟨b, t', rfl, h1, h2⟩ := h
  unfold colon
  split
  · exact ⟨_, skipWs_cons_nows (by decide), skipWs_cons_nows h1⟩
  · refine ⟨0x20 :: (b :: t' ++ rest), skipWs_cons_nows (by decide), ?_⟩
    rw [skipWs_cons_ws (by decide)]; exact skipWs_cons_nows h1

include hfmt
mutual
theorem parse_dump (ind d : Nat) : ∀ (v : Value) (rest : GlTF.Bytes) (fuel : Nat),
    finite v = true → fits v = true → Delim rest → 3 * (dump fmt ind d v).length + 1 ≤ fuel →
    parseValue fuel false (dump fmt ind d v ++ rest) = some (canon fmt v, rest) ∧ Starts (dump fmt ind d v)
  | .null, rest, fuel + 1, _, _, _, _ => ⟨by simp [dump, canon, parseValue, str, skipWs, isWs, matchPrefix], _, _, rfl, by decide, by decide⟩
  | .bool true, rest, fuel + 1, _, _, _, _ => ⟨by simp [dump, canon, parseValue, str, skipWs, isWs, matchPrefix], _, _, rfl, by decide, by decide⟩
  | .bool false, rest, fuel + 1, _, _, _, _ => ⟨by simp [dump, canon, parseValue, str, skipWs, isWs, matchPrefix], _, _, rfl, by decide, by decide⟩
  | .int n, rest, fuel, _, h, hr, hf => by
    obtain ⟨l, h1, h2⟩ := intText_parse n (by simpa [fits] using h)
    simp only [dump, canon]
    exact parseValue_number h1 h2 hr (by omega)
  | .real x, rest, fuel, h, h', hr, hf => by
    obtain ⟨l, v, h1, h2, _⟩ := hfmt x ⟨by simpa [finite] using h, by simpa [fits] using h'⟩
    simp only [dump, canon, reread_eq h1 h2]
    exact parseValue_number h1 h2 hr (by omega)
  | .string s, rest, fuel + 1, _, _, _, _ => by
    refine ⟨?_, _, _, rfl, by decide, by decide⟩
    have := parse_strText s rest
    simp only [dump, canon]
    rw [show strText s ++ rest = 0x22 :: (s.flatMap escByte ++ [0x22] ++ rest) by simp [strText]] at this ⊢
    simp only [parseValue, skipWs_cons_nows (show isWs 0x22 = false by decide), this]
    simp
  | .array [], rest, fuel, _, _, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp [dump] at hf; omega⟩
    exact ⟨by simp [dump, canon, canonList, parseValue, parseArray, skipWs, isWs], _, _, rfl, by decide, by decide⟩
  | .object [], rest, fuel, _, _, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp [dump] at hf; omega⟩
    exact ⟨by simp [dump, canon, canonEntries, parseValue, parseObject, skipWs, isWs], _, _, rfl, by decide, by decide⟩
  | .array (v :: vs), rest, fuel, h, h', _, hf => by
    simp only [finite, finiteList, Bool.and_eq_true] at h
    simp only [fits, fitsList, Bool.and_eq_true] at h'
    simp only [dump, List.length_cons, List.length_append] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    refine ⟨?_, _, _, rfl, by decide, by decide⟩
    obtain ⟨h1, hs⟩ := parse_items ind d vs v rest f h.1 h.2 h'.1 h'.2 (by omega)
    obtain ⟨b, t', e, hb, sk⟩ := skip_start (rest := dumpItems fmt ind d vs ++ rest) hs (nl ind (d + 1)) (nl_ws _ _)
    simp only [dump, canon, canonList, List.cons_append]
    simp only [parseValue, parseArray, skipWs_cons_nows (show isWs 0x5b = false by decide)]
    simp only [List.append_assoc] at sk ⊢
    rw [sk]
    rw [e] at h1
    simp only [List.cons_append, List.append_assoc] at h1
    simp [hb, h1]
  | .object ((k, v) :: es), rest, fuel, h, h', _, hf => by
    simp only [finite, finiteEntries, Bool.and_eq_true] at h
    simp only [fits, fitsEntries, Bool.and_eq_true] at h'
    simp only [dump, List.length_cons, List.length_append] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    refine ⟨?_, _, _, rfl, by decide, by decide⟩
    have h1 := parse_members ind d es k v rest f h.1 h.2 h'.1 h'.2 (by omega)
    simp only [dump, canon, canonEntries, List.cons_append]
    simp only [parseValue, parseObject, skipWs_cons_nows (show isWs 0x7b = false by decide)]
    simp only [List.append_assoc] at h1 ⊢
    rw [skip_nl]
    have e : ∀ t, strText k ++ t = 0x22 :: (k.flatMap escByte ++ [0x22] ++ t) := fun t => by simp [strText]
    rw [e] at h1 ⊢
    rw [skipWs_cons_nows (by decide)]
    simp at h1 ⊢
    simp [h1]
  termination_by _ _ fuel => fuel
theorem parse_items (ind d : Nat) : ∀ (vs : List Value) (v : Value) (rest : GlTF.Bytes) (fuel : Nat),
    finite v = true → finiteList vs = true → fits v = true → fitsList vs = true →
    3 * ((dump fmt ind (d + 1) v).length + (dumpItems fmt ind d vs).length) + 1 ≤ fuel →
    parseArrayTail fuel false (dump fmt ind (d + 1) v ++ dumpItems fmt ind d vs ++ rest) =
      some (canon fmt v :: canonList fmt vs, rest) ∧ Starts (dump fmt ind (d + 1) v)
  | [], v, rest, fuel, h1, _, h3, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [dumpItems, List.length_append, List.length_cons, List.length_nil] at hf
    obtain ⟨p, s⟩ := parse_dump ind (d + 1) v (nl ind d ++ 0x5d :: rest) f h1 h3 (delim_nl _ _ _ _ (by simp)) (by omega)
    refine ⟨?_, s⟩
    have e : dump fmt ind (d + 1) v ++ dumpItems fmt ind d [] ++ rest =
      dump fmt ind (d + 1) v ++ (nl ind d ++ 0x5d :: rest) := by simp [dumpItems]
    rw [e, parseArrayTail, p]
    simp only [skip_nl, skipWs_cons_nows (show isWs 0x5d = false by decide)]
    simp [canonList]
  | w :: vs, v, rest, fuel, h1, h2, h3, h4, hf => by
    simp only [finiteList, Bool.and_eq_true] at h2
    simp only [fitsList, Bool.and_eq_true] at h4
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [dumpItems, List.length_append, List.length_cons] at hf
    obtain ⟨q, s'⟩ := parse_items ind d vs w rest f h2.1 h2.2 h4.1 h4.2 (by omega)
    obtain ⟨b, t', e', hb, sk⟩ := skip_start (rest := dumpItems fmt ind d vs ++ rest) s' (nl ind (d + 1)) (nl_ws _ _)
    obtain ⟨p, s⟩ := parse_dump ind (d + 1) v (0x2c :: (nl ind (d + 1) ++ dump fmt ind (d + 1) w ++ (dumpItems fmt ind d vs ++ rest)))
      f h1 h3 (Or.inr ⟨_, _, rfl, by simp⟩) (by omega)
    refine ⟨?_, s⟩
    have e : dump fmt ind (d + 1) v ++ dumpItems fmt ind d (w :: vs) ++ rest =
      dump fmt ind (d + 1) v ++ (0x2c :: (nl ind (d + 1) ++ dump fmt ind (d + 1) w ++ (dumpItems fmt ind d vs ++ rest))) := by
      simp [dumpItems]
    have e2 : b :: (t' ++ (dumpItems fmt ind d vs ++ rest)) = dump fmt ind (d + 1) w ++ dumpItems fmt ind d vs ++ rest := by
      rw [e']; simp
    rw [e, parseArrayTail, p]
    simp only [skipWs_cons_nows (show isWs 0x2c = false by decide), sk, e2, q]
    simp [canonList]
  termination_by _ _ _ fuel => fuel
theorem parse_members (ind d : Nat) : ∀ (es : Entries) (k : GlTF.Bytes) (v : Value) (rest : GlTF.Bytes) (fuel : Nat),
    finite v = true → finiteEntries es = true → fits v = true → fitsEntries es = true →
    3 * ((strText k).length + (colon ind).length + (dump fmt ind (d + 1) v).length + (dumpMembers fmt ind d es).length) + 1 ≤ fuel →
    parseObjectTail fuel false (strText k ++ colon ind ++ dump fmt ind (d + 1) v ++ dumpMembers fmt ind d es ++ rest) =
      some ((k, canon fmt v) :: canonEntries fmt es, rest)
  | [], k, v, rest, fuel, h1, _, h3, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [dumpMembers, List.length_append, List.length_cons, List.length_nil] at hf
    obtain ⟨p, s⟩ := parse_dump ind (d + 1) v (nl ind d ++ 0x7d :: rest) f h1 h3 (delim_nl _ _ _ _ (by simp)) (by omega)
    obtain ⟨bs, c1, c2⟩ := colon_skip ind (rest := nl ind d ++ 0x7d :: rest) s
    have e : strText k ++ colon ind ++ dump fmt ind (d + 1) v ++ dumpMembers fmt ind d [] ++ rest =
      strText k ++ (colon ind ++ dump fmt ind (d + 1) v ++ (nl ind d ++ 0x7d :: rest)) := by simp [dumpMembers]
    rw [e, parseObjectTail, parse_strText]
    simp only [c1, c2, p]
    simp only [skip_nl, skipWs_cons_nows (show isWs 0x7d = false by decide)]
    simp [canonEntries]
  | (k', w) :: es, k, v, rest, fuel, h1, h2, h3, h4, hf => by
    simp only [finiteEntries, Bool.and_eq_true] at h2
    simp only [fitsEntries, Bool.and_eq_true] at h4
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [dumpMembers, List.length_append, List.length_cons] at hf
    have q := parse_members ind d es k' w rest f h2.1 h2.2 h4.1 h4.2 (by omega)
    let more := strText k' ++ colon ind ++ dump fmt ind (d + 1) w ++ dumpMembers fmt ind d es ++ rest
    obtain ⟨p, s⟩ := parse_dump ind (d + 1) v (0x2c :: (nl ind (d + 1) ++ more)) f h1 h3 (Or.inr ⟨_, _, rfl, by simp⟩) (by omega)
    obtain ⟨bs, c1, c2⟩ := colon_skip ind (rest := 0x2c :: (nl ind (d + 1) ++ more)) s
    have e : strText k ++ colon ind ++ dump fmt ind (d + 1) v ++ dumpMembers fmt ind d ((k', w) :: es) ++ rest =
      strText k ++ (colon ind ++ dump fmt ind (d + 1) v ++ (0x2c :: (nl ind (d + 1) ++ more))) := by simp [dumpMembers, more]
    have sm : skipWs more = more := by
      have : more = 0x22 :: (k'.flatMap escByte ++ [0x22] ++ (colon ind ++ dump fmt ind (d + 1) w ++ dumpMembers fmt ind d es ++ rest)) := by
        simp [more, strText]
      rw [this]; exact skipWs_cons_nows (by decide)
    rw [e, parseObjectTail, parse_strText]
    simp only [c1, c2, p]
    simp only [skipWs_cons_nows (show isWs 0x2c = false by decide), skip_nl, sm, more, q]
    simp [canonEntries]
  termination_by _ _ _ _ fuel => fuel
end

/-- Parsing the text of a tree, with white space after it (the padding of a GLB
    chunk), gives the tree. -/
theorem parse_text (ind : Nat) (v : Value) (pad : Nat) (h1 : finite v = true) (h2 : fits v = true) :
    parseDocument false (dump fmt ind 0 v ++ List.replicate pad 0x20) = some (canon fmt v) := by
  have hd : Delim (List.replicate pad 0x20) := by
    cases pad with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨_, _, rfl, by simp⟩
  obtain ⟨p, b, t', e, hb, _⟩ := parse_dump hfmt ind 0 v (List.replicate pad 0x20)
    (3 * (dump fmt ind 0 v ++ List.replicate pad 0x20).length + 1) h1 h2 hd (by simp; omega)
  have sk : skipWs (dump fmt ind 0 v ++ List.replicate pad 0x20) = dump fmt ind 0 v ++ List.replicate pad 0x20 := by
    rw [e]; exact skipWs_cons_nows hb
  have hw : skipWs (List.replicate pad 0x20) = [] := by
    have := skipWs_append_ws (List.replicate pad 0x20) [] (fun b hb => by rw [(List.mem_replicate.mp hb).2]; decide)
    simpa [skipWs] using this
  unfold parseDocument
  rw [sk, p]
  rw [e]
  simp [hw]
end

end GlTF.Write
