/-
  Sticky-digit specification for the 800-significant-digit truncation used by
  the exact decimal-to-binary64 conversion.
-/
import GlTF.F64Order

namespace GlTF.Json

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

theorem pow10_ofNat (n : Nat) : pow10 (Int.ofNat n) = ((10 ^ n : Nat) : Rat) := by
  simp [pow10]

theorem pow10_negSucc (n : Nat) : pow10 (Int.negSucc n) = ((10 ^ (n + 1) : Nat) : Rat)⁻¹ := by
  unfold pow10
  have h : ¬ 0 ≤ (Int.negSucc n) := by
    simp [Int.negSucc_eq]
  rw [if_neg h]
  have hto : (-(Int.negSucc n)).toNat = n + 1 := by
    simp [Int.negSucc_eq]
  rw [hto]
  rw [Rat.div_def, Rat.one_mul]
  push_cast
  rfl

theorem pow10_pos (e : Int) : 0 < pow10 e := by
  unfold pow10
  by_cases h : 0 ≤ e
  · rw [if_pos h]
    exact rat_natCast_pos (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < (10 : Nat))))
  · rw [if_neg h, Rat.div_def, Rat.one_mul]
    apply Rat.inv_pos.mpr
    exact rat_natCast_pos (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < (10 : Nat))))

theorem one_le_ten_pow (k : Nat) : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) := by
  have hpos : 0 < (10 ^ k : Nat) := Nat.pow_pos (by decide : 0 < (10 : Nat))
  rw [← rat_natCast_one]
  exact rat_natCast_le (by omega)

theorem nat10_ne_zero (n : Nat) : ((10 ^ n : Nat) : Rat) ≠ 0 := by
  have hpos : (0 : Rat) < ((10 ^ n : Nat) : Rat) := by
    have h10 : (0 : Rat) < ((10 : Nat) : Rat) := by decide
    have hpow : (0 : Rat) < ((10 : Rat) ^ n) := Rat.pow_pos h10
    simpa using hpow
  intro h
  rw [h] at hpos
  exact Rat.lt_irrefl hpos

theorem pow10_add_nat (e : Int) (k : Nat) :
    ((10 ^ k : Nat) : Rat) * pow10 e = pow10 (e + (k : Int)) := by
  cases e with
  | ofNat n =>
    rw [show Int.ofNat n + (k : Int) = Int.ofNat (n + k) by rfl]
    rw [pow10_ofNat, pow10_ofNat]
    have hcast : ((10 ^ (n + k) : Nat) : Rat) =
        ((10 ^ n : Nat) : Rat) * ((10 ^ k : Nat) : Rat) := by
      rw [Nat.pow_add]
      push_cast
      rfl
    rw [hcast, Rat.mul_comm]
  | negSucc n =>
    by_cases hk : k ≤ n
    · have heq : Int.negSucc n + (k : Int) = Int.negSucc (n - k) := by
        rw [Int.negSucc_eq]
        simp only [Int.negSucc_eq]
        omega
      rw [heq, pow10_negSucc, pow10_negSucc]
      have hn : n + 1 = k + (n - k + 1) := by omega
      have hpow : ((10 ^ (n + 1) : Nat) : Rat) =
          ((10 ^ k : Nat) : Rat) * ((10 ^ (n - k + 1) : Nat) : Rat) := by
        rw [hn, Nat.pow_add]; push_cast; rfl
      rw [hpow, ← rat_inv_mul _ _ (nat10_ne_zero k) (nat10_ne_zero (n - k + 1))]
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (nat10_ne_zero k), Rat.one_mul]
    · by_cases hk1 : k = n + 1
      · subst hk1
        have heq : Int.negSucc n + ((n + 1 : Nat) : Int) = (0 : Int) := by
          rw [Int.negSucc_eq]
          omega
        rw [heq, pow10_zero, pow10_negSucc]
        exact Rat.mul_inv_cancel _ (nat10_ne_zero (n + 1))
      · have hkgt : n + 1 < k := by omega
        have heq : Int.negSucc n + (k : Int) = Int.ofNat (k - (n + 1)) := by
          rw [Int.negSucc_eq]
          rw [show (Int.ofNat (k - (n + 1)) : Int) = ((k - (n + 1) : Nat) : Int) by rfl]
          omega
        rw [heq, pow10_ofNat, pow10_negSucc]
        have hpow : ((10 ^ k : Nat) : Rat) =
            ((10 ^ (n + 1) : Nat) : Rat) * ((10 ^ (k - (n + 1)) : Nat) : Rat) := by
          have hk_eq : k = (n + 1) + (k - (n + 1)) := by omega
          calc ((10 ^ k : Nat) : Rat)
              = ((10 ^ ((n + 1) + (k - (n + 1))) : Nat) : Rat) :=
                  congrArg (fun t : Nat => ((10 ^ t : Nat) : Rat)) hk_eq
            _ = ((10 ^ (n + 1) * 10 ^ (k - (n + 1)) : Nat) : Rat) := by rw [Nat.pow_add]
            _ = ((10 ^ (n + 1) : Nat) : Rat) * ((10 ^ (k - (n + 1)) : Nat) : Rat) := by
                push_cast; rfl
        rw [hpow, Rat.mul_assoc, Rat.mul_comm ((10 ^ (k - (n + 1)) : Nat) : Rat) ((10 ^ (n + 1) : Nat) : Rat)⁻¹]
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (nat10_ne_zero (n + 1)), Rat.one_mul]

theorem rat_mul_scale10 (S K : Rat) (e : Int) (k : Nat) :
    S * K * pow10 (e + (k : Int)) =
      S * (K * ((10 ^ k : Nat) : Rat)) * pow10 e := by
  rw [← pow10_add_nat e k]
  let T : Rat := ((10 ^ k : Nat) : Rat)
  let P : Rat := pow10 e
  change S * K * (T * P) = S * (K * T) * P
  calc S * K * (T * P) = (S * K * T) * P := (Rat.mul_assoc (S * K) T P).symm
    _ = (S * (K * T)) * P := by rw [Rat.mul_assoc S K T]

/-- Drop leading `'0'` digit bytes. -/
def stripLeadingZeros : Bytes → Bytes
  | [] => []
  | b :: bs => if b = 0x30 then stripLeadingZeros bs else b :: bs

theorem digitsToNat_stripLeadingZeros (bs : Bytes) :
    digitsToNat (stripLeadingZeros bs) = digitsToNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold stripLeadingZeros
    by_cases hb : b = 0x30
    · rw [if_pos hb]
      show digitsToNat (stripLeadingZeros bs) = digitVal b * 10 ^ bs.length + digitsToNat bs
      rw [hb, ih]
      have hz : digitVal (0x30 : UInt8) = 0 := by decide
      rw [hz]
      simp
    · rw [if_neg hb]

/-- Digits of the lexeme after dropping leading zeros. -/
def NumberLexeme.sigDigits (n : NumberLexeme) : Bytes :=
  stripLeadingZeros n.allDigits

/-- First 800 significant digits. -/
def NumberLexeme.keptDigits (n : NumberLexeme) : Bytes :=
  n.sigDigits.take 800

/-- Significant digits after the first 800. -/
def NumberLexeme.tailDigits (n : NumberLexeme) : Bytes :=
  n.sigDigits.drop 800

/-- True iff some discarded significant digit is nonzero. -/
def NumberLexeme.hasSticky (n : NumberLexeme) : Bool :=
  n.tailDigits.any (fun b => b != 0x30)

/-- Exponent of the truncated significand's last digit. -/
def NumberLexeme.truncExp10 (n : NumberLexeme) : Int :=
  n.exp10 + ((n.tailDigits.length : Nat) : Int)

/-- Exact rational value of the 800-digit truncation. -/
def NumberLexeme.truncatedValue (n : NumberLexeme) : Rat :=
  decimalValue n.neg (digitsToNat n.keptDigits) n.truncExp10

theorem digitsToNat_zero_of_no_sticky {bs : Bytes}
    (h : bs.any (fun b => b != 0x30) = false) : digitsToNat bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨hb, hrest⟩ := h
    have hb0 : b = 0x30 := by
      by_cases heq : b = 0x30
      · exact heq
      · have ht : (b != 0x30) = true := by simp [heq]
        rw [ht] at hb
        contradiction
    change digitVal b * 10 ^ bs.length + digitsToNat bs = 0
    have hz : digitVal b = 0 := by rw [hb0]; decide
    rw [hz, ih hrest]
    simp

theorem sticky_false_exact_eq {n : NumberLexeme} (hst : n.hasSticky = false) :
    n.truncatedValue = n.exactValue := by
  have htail0 : digitsToNat n.tailDigits = 0 :=
    digitsToNat_zero_of_no_sticky hst
  have hsig : digitsToNat n.sigDigits = digitsToNat n.allDigits :=
    digitsToNat_stripLeadingZeros n.allDigits
  have hsplit : n.sigDigits = n.keptDigits ++ n.tailDigits :=
    (List.take_append_drop 800 n.sigDigits).symm
  have hmant : n.mantissa =
      digitsToNat n.keptDigits * 10 ^ n.tailDigits.length := by
    unfold NumberLexeme.mantissa
    rw [← hsig, hsplit, digitsToNat_append, htail0, Nat.add_zero]
  unfold NumberLexeme.truncatedValue NumberLexeme.exactValue NumberLexeme.truncExp10
  rw [hmant]
  unfold decimalValue
  rw [rat_natCast_mul]
  exact rat_mul_scale10 (if n.neg then (-1 : Rat) else 1)
    (digitsToNat n.keptDigits : Rat) n.exp10 n.tailDigits.length

theorem five_pow_bound : (5 : Nat) ^ 1075 < 10 ^ 753 := by decide

theorem two_pow_54_bound : (2 : Nat) ^ 54 < 10 ^ 17 := by decide

theorem pow2_neg_eq_five_pow10 (k : Nat) :
    pow2 (-(k : Int)) = ((5 ^ k : Nat) : Rat) * pow10 (-(k : Int)) := by
  cases k with
  | zero =>
    simp [pow2_zero, pow10_zero]
  | succ n =>
    have hp2 : pow2 (-((n + 1 : Nat) : Int)) = ((2 ^ (n + 1) : Nat) : Rat)⁻¹ := by
      change pow2 (Int.negSucc n) = ((2 ^ (n + 1) : Nat) : Rat)⁻¹
      rw [pow2_negSucc]
      rw [twoPow_eq_nat]
    have hp10 : pow10 (-((n + 1 : Nat) : Int)) = ((10 ^ (n + 1) : Nat) : Rat)⁻¹ := by
      change pow10 (Int.negSucc n) = ((10 ^ (n + 1) : Nat) : Rat)⁻¹
      exact pow10_negSucc n
    rw [hp2, hp10]
    have h10 : ((10 ^ (n + 1) : Nat) : Rat) =
        ((2 ^ (n + 1) : Nat) : Rat) * ((5 ^ (n + 1) : Nat) : Rat) := by
      have hnat : (10 : Nat) ^ (n + 1) = 2 ^ (n + 1) * 5 ^ (n + 1) := by
        rw [show (10 : Nat) = 2 * 5 from rfl]
        exact Nat.mul_pow 2 5 (n + 1)
      rw [hnat]
      exact rat_natCast_mul _ _
    rw [h10]
    have h2nz : 0 < (2 : Nat) := by decide
    have h5nz : 0 < (5 : Nat) := by decide
    have hA : ((2 ^ (n + 1) : Nat) : Rat) ≠ 0 := by
      exact rat_natCast_ne_zero (Nat.ne_of_gt (Nat.pow_pos h2nz))
    have hB : ((5 ^ (n + 1) : Nat) : Rat) ≠ 0 := by
      exact rat_natCast_ne_zero (Nat.ne_of_gt (Nat.pow_pos h5nz))
    rw [← rat_inv_mul _ _ hA hB]
    rw [← Rat.mul_assoc, Rat.mul_comm ((5 ^ (n + 1) : Nat) : Rat) ((2 ^ (n + 1) : Nat) : Rat)⁻¹]
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hB, Rat.mul_one]

theorem dyadic_has_short_decimal {M : Nat} (hM : M < 2 ^ 54) {K : Int}
    (hKlo : -1075 ≤ K) (hKhi : K ≤ 970) :
    ∃ D : Nat, D < 10 ^ 800 ∧ ∃ e : Int, (M : Rat) * pow2 K = (D : Rat) * pow10 e := by
  by_cases hK : 0 ≤ K
  · let k : Nat := K.toNat
    have hKint : ((k : Nat) : Int) = K := Int.toNat_of_nonneg hK
    have hkhi : k ≤ 970 := by omega
    refine ⟨M * 2 ^ k, ?_, 0, ?_⟩
    · have hle : 2 ^ k ≤ 2 ^ 970 := Nat.pow_le_pow_right (by decide) hkhi
      have hlt : M * 2 ^ k < 2 ^ 54 * 2 ^ 970 := by
        exact Nat.mul_lt_mul_of_lt_of_le hM hle (by decide : 0 < 2 ^ 970)
      have heq : 2 ^ 54 * 2 ^ 970 = 2 ^ 1024 := by
        rw [← Nat.pow_add]
      have hbig : (2 : Nat) ^ 1024 < 10 ^ 800 := by decide
      exact Nat.lt_trans (by rwa [heq] at hlt) hbig
    · rw [pow10_zero, Rat.mul_one, ← hKint, pow2_natCast_eq, ← rat_natCast_mul]
  · have hKneg : K < 0 := by omega
    let k : Nat := (-K).toNat
    have hKint : ((k : Nat) : Int) = -K := Int.toNat_of_nonneg (by omega)
    have hklo : k ≤ 1075 := by omega
    have hkpos : 0 < k := by omega
    refine ⟨M * 5 ^ k, ?_, -(k : Int), ?_⟩
    · have hM17 : M < 10 ^ 17 := Nat.lt_trans hM two_pow_54_bound
      have h5le : 5 ^ k ≤ 5 ^ 1075 := Nat.pow_le_pow_right (by decide) hklo
      have h5big : 5 ^ k < 10 ^ 753 := Nat.lt_of_le_of_lt h5le five_pow_bound
      have hlt : M * 5 ^ k < 10 ^ 17 * 10 ^ 753 := by
        exact Nat.mul_lt_mul_of_lt_of_lt hM17 h5big
      have heq : 10 ^ 17 * 10 ^ 753 = 10 ^ 770 := by
        rw [← Nat.pow_add]
      have hbig : (10 : Nat) ^ 770 < 10 ^ 800 :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      exact Nat.lt_trans (by rwa [heq] at hlt) hbig
    · have hKrew : K = -(k : Int) := by omega
      rw [hKrew, pow2_neg_eq_five_pow10 k]
      rw [← Rat.mul_assoc, rat_natCast_mul]

theorem adjacent_midpoint_short_decimal {x y : Binary64}
    (hx : x.Finite) (hy : y.Finite) (hsx : x.sign = false) (hsy : y.sign = false)
    (hkey : y.posKey = x.posKey + 1) :
    ∃ D : Nat, D < 10 ^ 800 ∧ ∃ e : Int,
      (x.toRat + y.toRat) / 2 = (D : Rat) * pow10 e := by
  obtain ⟨M, hM, K, hKlo, hKhi, hmid⟩ :=
    adjacent_midpoint_extract hx hy hsx hsy hkey
  obtain ⟨D, hD, e, heq⟩ := dyadic_has_short_decimal hM hKlo hKhi
  exact ⟨D, hD, e, hmid.trans heq⟩

/-- A value with a decimal expansion of at most 800 digits cannot lie strictly
    between `T * 10^e` and `(T+1) * 10^e` when `T` is an 800-digit integer. -/
theorem no_short_decimal_between {T D : Nat}
    (hTlo : 10 ^ 799 ≤ T) (hTlt : T < 10 ^ 800) (hD : D < 10 ^ 800)
    {e' e : Int}
    (hlo : (T : Rat) * pow10 e' < (D : Rat) * pow10 e)
    (hhi : (D : Rat) * pow10 e < ((T + 1 : Nat) : Rat) * pow10 e') :
    False := by
  by_cases hge : e' ≤ e
  · let d : Nat := (e - e').toNat
    have he : ((d : Nat) : Int) = e - e' := Int.toNat_of_nonneg (by omega)
    have hee : e = e' + (d : Int) := by omega
    have hDpow : (D : Rat) * pow10 e = ((D * 10 ^ d : Nat) : Rat) * pow10 e' := by
      rw [hee, ← pow10_add_nat e' d, rat_natCast_mul, Rat.mul_assoc]
    have hPpos : 0 < pow10 e' := pow10_pos e'
    rw [hDpow] at hlo hhi
    have hloN : T < D * 10 ^ d :=
      rat_natCast_lt_iff.mpr ((Rat.mul_lt_mul_right hPpos).mp hlo)
    have hhiN : D * 10 ^ d < T + 1 :=
      rat_natCast_lt_iff.mpr ((Rat.mul_lt_mul_right hPpos).mp hhi)
    omega
  · exfalso
    have hlt : e < e' := by omega
    let d : Nat := (e' - e).toNat
    have he : ((d : Nat) : Int) = e' - e := Int.toNat_of_nonneg (by omega)
    have hee : e' = e + (d : Int) := by omega
    have hdpos : 1 ≤ d := by omega
    have hDlt : (D : Rat) * pow10 e < pow10 (e + 800) := by
      have h1 : (D : Rat) < ((10 ^ 800 : Nat) : Rat) := rat_natCast_lt hD
      have h2 := (Rat.mul_lt_mul_right (pow10_pos e)).mpr h1
      have hp : ((10 ^ 800 : Nat) : Rat) * pow10 e = pow10 (e + 800) := by
        rw [pow10_add_nat e 800]
        rfl
      rwa [hp] at h2
    have hTge : pow10 (e' + 799) ≤ (T : Rat) * pow10 e' := by
      have hT : ((10 ^ 799 : Nat) : Rat) ≤ (T : Rat) := rat_natCast_le hTlo
      have hm := rat_mul_le_mul_right (pow10_pos e') hT
      have hp : ((10 ^ 799 : Nat) : Rat) * pow10 e' = pow10 (e' + 799) := by
        rw [pow10_add_nat e' 799]
        rfl
      rwa [hp] at hm
    have hpowle : pow10 (e + 800) ≤ pow10 (e' + 799) := by
      let k : Nat := (e' + 799 - (e + 800)).toNat
      have hk : ((k : Nat) : Int) = e' + 799 - (e + 800) :=
        Int.toNat_of_nonneg (by omega)
      have hsum : e' + 799 = (e + 800) + (k : Int) := by omega
      have h1 := rat_mul_le_mul_right (pow10_pos (e + 800)) (one_le_ten_pow k)
      rw [Rat.one_mul] at h1
      have hp : ((10 ^ k : Nat) : Rat) * pow10 (e + 800) = pow10 (e' + 799) := by
        rw [pow10_add_nat (e + 800) k, hsum]
      rwa [hp] at h1
    have hchain : (D : Rat) * pow10 e < (T : Rat) * pow10 e' :=
      rat_lt_le_trans hDlt (Rat.le_trans hpowle hTge)
    exact Rat.lt_irrefl (rat_lt_trans hlo hchain)

theorem digitVal_pos_of_isDigit_ne {b : UInt8} (hd : isDigit b = true)
    (hne : b ≠ 0x30) : 0 < digitVal b := by
  have hspec := isDigit_spec hd
  have hneNat : b.toNat ≠ 0x30 := by
    intro h
    exact hne (UInt8.toNat_inj.mp h)
  unfold digitVal
  omega

theorem digitsToNat_lt_ten_pow {bs : Bytes}
    (hd : ∀ b ∈ bs, isDigit b = true) : digitsToNat bs < 10 ^ bs.length := by
  induction bs with
  | nil => simp [digitsToNat]
  | cons b bs ih =>
    have hb := hd b (by simp)
    have hrest : ∀ c ∈ bs, isDigit c = true := fun c hc => hd c (by simp [hc])
    have hlt : digitVal b < 10 := digitVal_lt hb
    have ihb := ih hrest
    show digitVal b * 10 ^ bs.length + digitsToNat bs < 10 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    have hmul : (digitVal b + 1) * 10 ^ bs.length ≤ 10 * 10 ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hsum1 : digitVal b * 10 ^ bs.length + 10 ^ bs.length =
        (digitVal b + 1) * 10 ^ bs.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstrict : digitVal b * 10 ^ bs.length + digitsToNat bs <
        digitVal b * 10 ^ bs.length + 10 ^ bs.length :=
      Nat.add_lt_add_left ihb _
    have hmul' : (digitVal b + 1) * 10 ^ bs.length ≤ 10 ^ bs.length * 10 := by
      have h := hmul
      rwa [Nat.mul_comm 10 (10 ^ bs.length)] at h
    exact Nat.lt_of_lt_of_le (by rwa [hsum1] at hstrict) hmul'

theorem digitsToNat_pos_of_mem_ne {bs : Bytes} {b : UInt8}
    (hd : ∀ c ∈ bs, isDigit c = true) (hb : b ∈ bs) (hne : b ≠ 0x30) :
    0 < digitsToNat bs := by
  induction bs with
  | nil => cases hb
  | cons c cs ih =>
    rw [List.mem_cons] at hb
    rcases hb with hbc | hbc
    · subst b
      have hc := hd c (by simp)
      have hpos := digitVal_pos_of_isDigit_ne hc hne
      show 0 < digitVal c * 10 ^ cs.length + digitsToNat cs
      have h1 : 0 < digitVal c * 10 ^ cs.length :=
        Nat.mul_pos hpos (Nat.pow_pos (by decide : 0 < (10 : Nat)))
      omega
    · have hrest : ∀ d ∈ cs, isDigit d = true := fun d hd' => hd d (by simp [hd'])
      have := ih hrest hbc
      show 0 < digitVal c * 10 ^ cs.length + digitsToNat cs
      omega

theorem digitsToNat_head_lower {b : UInt8} {bs : Bytes}
    (hd : isDigit b = true) (hne : b ≠ 0x30)
    (hrest : ∀ c ∈ bs, isDigit c = true) :
    10 ^ bs.length ≤ digitsToNat (b :: bs) := by
  have hpos := digitVal_pos_of_isDigit_ne hd hne
  have h1 : (1 : Nat) * 10 ^ bs.length ≤ digitVal b * 10 ^ bs.length :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.one_mul] at h1
  show 10 ^ bs.length ≤ digitVal b * 10 ^ bs.length + digitsToNat bs
  omega

theorem stripLeadingZeros_all_digits {bs : Bytes}
    (hd : ∀ b ∈ bs, isDigit b = true) :
    ∀ b ∈ stripLeadingZeros bs, isDigit b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons c cs ih =>
    unfold stripLeadingZeros
    by_cases hc : c = 0x30
    · rw [if_pos hc]
      exact ih (fun b hb => hd b (by simp [hb]))
    · rw [if_neg hc]
      intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hbc
      · exact hd b (by simp)
      · exact hd b (by simp [hbc])

theorem stripLeadingZeros_head_ne {bs : Bytes} {b : UInt8} {rest : Bytes}
    (h : stripLeadingZeros bs = b :: rest) : b ≠ 0x30 := by
  induction bs with
  | nil => cases h
  | cons c cs ih =>
    unfold stripLeadingZeros at h
    by_cases hc : c = 0x30
    · rw [if_pos hc] at h
      exact ih h
    · rw [if_neg hc] at h
      injection h with hcb _
      rw [← hcb]
      exact hc

theorem wellFormed_allDigits_digits {n : NumberLexeme} (hw : n.WellFormed) :
    ∀ b ∈ n.allDigits, isDigit b = true := by
  intro b hb
  unfold NumberLexeme.allDigits at hb
  rw [List.mem_append] at hb
  rcases hb with hb | hb
  · exact List.all_eq_true.mp hw.2.1 b hb
  · exact frac_getD_digits hw.2.2.2.1 b hb

theorem sticky_true_tail_nonempty {n : NumberLexeme} (hst : n.hasSticky = true) :
    n.tailDigits ≠ [] := by
  intro hnil
  unfold NumberLexeme.hasSticky at hst
  rw [hnil] at hst
  simp at hst

theorem sticky_true_tail_digitsToNat_pos {n : NumberLexeme}
    (hw : n.WellFormed) (hst : n.hasSticky = true) :
    0 < digitsToNat n.tailDigits := by
  have hdigs : ∀ b ∈ n.sigDigits, isDigit b = true :=
    stripLeadingZeros_all_digits (wellFormed_allDigits_digits hw)
  have htail_digs : ∀ b ∈ n.tailDigits, isDigit b = true := by
    intro b hb
    unfold NumberLexeme.tailDigits at hb
    exact hdigs b (List.mem_of_mem_drop hb)
  have hany : n.tailDigits.any (fun b => b != 0x30) = true := hst
  have hmem : ∃ b ∈ n.tailDigits, b ≠ 0x30 := by
    rw [List.any_eq_true] at hany
    rcases hany with ⟨b, hb, hbne⟩
    refine ⟨b, hb, ?_⟩
    intro hb0
    rw [hb0] at hbne
    simp at hbne
  rcases hmem with ⟨b, hb, hbne⟩
  exact digitsToNat_pos_of_mem_ne htail_digs hb hbne

theorem sticky_true_kept_lower {n : NumberLexeme}
    (hw : n.WellFormed) (hst : n.hasSticky = true) :
    10 ^ 799 ≤ digitsToNat n.keptDigits := by
  have hne := sticky_true_tail_nonempty hst
  have hsig_all : ∀ b ∈ n.sigDigits, isDigit b = true :=
    stripLeadingZeros_all_digits (wellFormed_allDigits_digits hw)
  have hsig_ne : n.sigDigits ≠ [] := by
    intro h
    unfold NumberLexeme.tailDigits at hne
    rw [h] at hne
    simp at hne
  cases hs : n.sigDigits with
  | nil => exact absurd hs hsig_ne
  | cons b rest =>
    have hbne : b ≠ 0x30 := stripLeadingZeros_head_ne hs
    have hbdig : isDigit b = true := hsig_all b (by rw [hs]; simp)
    have htail_len : n.tailDigits.length = rest.length + 1 - 800 := by
      unfold NumberLexeme.tailDigits
      rw [hs]
      simp [List.length_drop]
    have htail_pos : 0 < n.tailDigits.length := by
      have := hne
      cases h : n.tailDigits with
      | nil => exact absurd h hne
      | cons _ _ => simp
    have hrestlen : 800 ≤ rest.length := by
      rw [htail_len] at htail_pos
      omega
    have hkeep : n.keptDigits = b :: rest.take 799 := by
      unfold NumberLexeme.keptDigits
      rw [hs]
      rfl
    have htake_len : (rest.take 799).length = 799 := by
      rw [List.length_take]
      omega
    have hrest_take_all : ∀ c ∈ rest.take 799, isDigit c = true := by
      intro c hc
      exact hsig_all c (by rw [hs]; exact List.mem_cons_of_mem b (List.mem_of_mem_take hc))
    rw [hkeep]
    simpa [htake_len] using digitsToNat_head_lower hbdig hbne hrest_take_all

theorem sticky_true_kept_upper {n : NumberLexeme}
    (hw : n.WellFormed) (hst : n.hasSticky = true) :
    digitsToNat n.keptDigits < 10 ^ 800 := by
  have hdigs : ∀ b ∈ n.sigDigits, isDigit b = true :=
    stripLeadingZeros_all_digits (wellFormed_allDigits_digits hw)
  have hkept_all : ∀ b ∈ n.keptDigits, isDigit b = true := by
    intro b hb
    unfold NumberLexeme.keptDigits at hb
    exact hdigs b (List.mem_of_mem_take hb)
  have hne := sticky_true_tail_nonempty hst
  have hsig_ne : n.sigDigits ≠ [] := by
    intro h
    unfold NumberLexeme.tailDigits at hne
    rw [h] at hne
    simp at hne
  cases hs : n.sigDigits with
  | nil => exact absurd hs hsig_ne
  | cons b rest =>
    have hrestlen : 800 ≤ rest.length := by
      have htail_len : n.tailDigits.length = rest.length + 1 - 800 := by
        unfold NumberLexeme.tailDigits
        rw [hs]
        simp [List.length_drop]
      have htail_pos : 0 < n.tailDigits.length := by
        cases h : n.tailDigits with
        | nil => exact absurd h hne
        | cons _ _ => simp
      rw [htail_len] at htail_pos
      omega
    have hkeep_len : n.keptDigits.length = 800 := by
      unfold NumberLexeme.keptDigits
      rw [hs]
      simp [List.length_take]
      omega
    have hlt := digitsToNat_lt_ten_pow hkept_all
    rwa [hkeep_len] at hlt

theorem sticky_true_tail_lt_pow {n : NumberLexeme}
    (hw : n.WellFormed) :
    digitsToNat n.tailDigits < 10 ^ n.tailDigits.length := by
  have hdigs : ∀ b ∈ n.sigDigits, isDigit b = true :=
    stripLeadingZeros_all_digits (wellFormed_allDigits_digits hw)
  have htail_digs : ∀ b ∈ n.tailDigits, isDigit b = true := by
    intro b hb
    unfold NumberLexeme.tailDigits at hb
    exact hdigs b (List.mem_of_mem_drop hb)
  exact digitsToNat_lt_ten_pow htail_digs

theorem exactValue_decomp (n : NumberLexeme) :
    n.exactValue = n.truncatedValue +
      (if n.neg then (-1 : Rat) else 1) *
        ((digitsToNat n.tailDigits : Rat) * pow10 n.exp10) := by
  have hsig : digitsToNat n.sigDigits = digitsToNat n.allDigits :=
    digitsToNat_stripLeadingZeros n.allDigits
  have hsplit : n.sigDigits = n.keptDigits ++ n.tailDigits :=
    (List.take_append_drop 800 n.sigDigits).symm
  have hmant : n.mantissa =
      digitsToNat n.keptDigits * 10 ^ n.tailDigits.length + digitsToNat n.tailDigits := by
    unfold NumberLexeme.mantissa
    rw [← hsig, hsplit, digitsToNat_append]
  let S : Rat := if n.neg then (-1 : Rat) else 1
  let K : Rat := (digitsToNat n.keptDigits : Rat)
  let T : Rat := ((10 ^ n.tailDigits.length : Nat) : Rat)
  let R : Rat := (digitsToNat n.tailDigits : Rat)
  let P : Rat := pow10 n.exp10
  have hscale : S * K * pow10 (n.exp10 + (n.tailDigits.length : Int)) =
      S * (K * T) * P := rat_mul_scale10 S K n.exp10 n.tailDigits.length
  unfold NumberLexeme.exactValue NumberLexeme.truncatedValue NumberLexeme.truncExp10
  unfold decimalValue
  rw [hmant]
  change S * ((digitsToNat n.keptDigits * 10 ^ n.tailDigits.length +
      digitsToNat n.tailDigits : Nat) : Rat) * P =
    S * K * pow10 (n.exp10 + (n.tailDigits.length : Int)) + S * (R * P)
  rw [rat_natCast_add, rat_natCast_mul]
  rw [hscale, Rat.mul_add S (K * T) R, Rat.add_mul, Rat.mul_assoc S R P]

theorem sticky_interval_nonneg {n : NumberLexeme} (hneg : n.neg = false)
    (hw : n.WellFormed) (hst : n.hasSticky = true) :
    n.truncatedValue < n.exactValue ∧
      n.exactValue < n.truncatedValue + pow10 n.truncExp10 := by
  have hdec := exactValue_decomp n
  rw [hneg] at hdec
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at hdec
  have htailpos := sticky_true_tail_digitsToNat_pos hw hst
  have htail_lt := sticky_true_tail_lt_pow hw
  have htailRpos : (0 : Rat) < (digitsToNat n.tailDigits : Rat) :=
    rat_natCast_pos (Nat.ne_of_gt htailpos)
  have hdelta_pos : 0 < (digitsToNat n.tailDigits : Rat) * pow10 n.exp10 :=
    Rat.mul_pos htailRpos (pow10_pos n.exp10)
  constructor
  · rw [hdec]
    have h := (Rat.add_lt_add_left (c := n.truncatedValue)).mpr hdelta_pos
    rwa [Rat.add_zero] at h
  · rw [hdec]
    have htailRlt : (digitsToNat n.tailDigits : Rat) <
        ((10 ^ n.tailDigits.length : Nat) : Rat) := rat_natCast_lt htail_lt
    have hmul : (digitsToNat n.tailDigits : Rat) * pow10 n.exp10 <
        ((10 ^ n.tailDigits.length : Nat) : Rat) * pow10 n.exp10 :=
      (Rat.mul_lt_mul_right (pow10_pos n.exp10)).mpr htailRlt
    have hstep : ((10 ^ n.tailDigits.length : Nat) : Rat) * pow10 n.exp10 =
        pow10 n.truncExp10 := by
      unfold NumberLexeme.truncExp10
      rw [pow10_add_nat]
    rw [hstep] at hmul
    exact (Rat.add_lt_add_left (c := n.truncatedValue)).mpr hmul

theorem roundThreshold_eq_form :
    roundThreshold = ((2 ^ 54 - 1 : Nat) : Rat) * pow2 970 := by
  unfold roundThreshold
  have h971 : pow2 (971 : Int) = pow2 (970 : Int) * 2 := by
    rw [show (971 : Int) = (970 : Int) + 1 by omega, pow2_add, pow2_one']
  rw [h971]
  let A : Rat := ((2 ^ 53 - 1 : Nat) : Rat)
  let P : Rat := pow2 970
  change A * (P * 2) + P = ((2 ^ 54 - 1 : Nat) : Rat) * P
  have hnat : ((2 ^ 54 - 1 : Nat) : Rat) = A * 2 + 1 := by
    have h : (2 ^ 54 - 1 : Nat) = (2 ^ 53 - 1) * 2 + 1 := by decide
    rw [h, rat_natCast_add, rat_natCast_mul]
    rfl
  rw [hnat]
  rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_comm P 2, ← Rat.mul_assoc, Rat.one_mul]

/-- A midpoint between two adjacent finite nonnegative binary64 values. -/
def IsFiniteMidpoint (r : Rat) : Prop :=
  ∃ x y : Binary64, x.Finite ∧ y.Finite ∧ x.sign = false ∧ y.sign = false ∧
    y.posKey = x.posKey + 1 ∧ r = (x.toRat + y.toRat) / 2

/-- A value where nearest-even rounding can change: a finite midpoint or the
    overflow boundary `roundThreshold`. -/
def IsRoundingMidpoint (r : Rat) : Prop :=
  IsFiniteMidpoint r ∨ r = roundThreshold

theorem no_rounding_midpoint_sticky {n : NumberLexeme} (hneg : n.neg = false)
    (hw : n.WellFormed) (hst : n.hasSticky = true) {r : Rat}
    (hr : IsRoundingMidpoint r) :
    ¬ (n.truncatedValue < r ∧ r < n.truncatedValue + pow10 n.truncExp10) := by
  intro ⟨hlo, hhi⟩
  have hTlo := sticky_true_kept_lower hw hst
  have hTlt := sticky_true_kept_upper hw hst
  have hV : n.truncatedValue =
      (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 := by
    unfold NumberLexeme.truncatedValue decimalValue
    rw [hneg]
    simp
  rw [hV] at hlo hhi
  have hhi' : r < ((digitsToNat n.keptDigits + 1 : Nat) : Rat) *
      pow10 n.truncExp10 := by
    have hcast : ((digitsToNat n.keptDigits + 1 : Nat) : Rat) =
        (digitsToNat n.keptDigits : Rat) + 1 := by
      rw [rat_natCast_add]
      rfl
    have hfac : (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 +
        pow10 n.truncExp10 = ((digitsToNat n.keptDigits + 1 : Nat) : Rat) *
          pow10 n.truncExp10 := by
      rw [hcast, Rat.add_mul, Rat.one_mul]
    rwa [hfac] at hhi
  rcases hr with hfin | hthr
  · rcases hfin with ⟨x, y, hx, hy, hsx, hsy, hkey, hrmid⟩
    obtain ⟨D, hD, e, heq⟩ :=
      adjacent_midpoint_short_decimal hx hy hsx hsy hkey
    have hrval : r = (D : Rat) * pow10 e := by
      rw [hrmid]
      exact heq
    rw [hrval] at hlo hhi'
    exact no_short_decimal_between hTlo hTlt hD hlo hhi'
  · rw [hthr] at hlo hhi'
    obtain ⟨D, hD, e, heq⟩ :=
      dyadic_has_short_decimal (M := 2 ^ 54 - 1) (K := 970)
        (by decide) (by omega) (by omega)
    have hrval : roundThreshold = (D : Rat) * pow10 e := by
      rw [roundThreshold_eq_form]
      exact heq
    rw [hrval] at hlo hhi'
    exact no_short_decimal_between hTlo hTlt hD hlo hhi'

end GlTF.Json
