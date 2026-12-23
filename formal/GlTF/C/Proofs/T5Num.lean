/-
  T5: arithmetic of the C conversions between doubles and integers
  (`f64OfInt`, `f64Trunc`) against the exact values of the specification.
-/
import GlTF.C.Proofs.T4F32
import GlTF.FromJson

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 6000
set_option maxRecDepth 100000

/-! ### Magnitudes: exponent field `e`, mantissa field `m` -/

/-- Truncated magnitude of a finite double. -/
def magTrunc (e m : Nat) : Nat :=
  if e < 1023 then 0
  else if e < 1075 then (2 ^ 52 + m) / 2 ^ (1075 - e)
  else (2 ^ 52 + m) * 2 ^ (e - 1075)

/-- The magnitude is an integer. -/
def IsIntMag (e m : Nat) : Prop :=
  if e < 1023 then e = 0 ∧ m = 0
  else if e < 1075 then 2 ^ (1075 - e) ∣ 2 ^ 52 + m
  else True

instance (e m : Nat) : Decidable (IsIntMag e m) := by unfold IsIntMag; infer_instance

theorem log2_eq_of {n k : Nat} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : n.log2 = k := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  exact (Nat.log2_eq_iff hn).mpr ⟨h1, h2⟩

theorem magTrunc_bounds {e m : Nat} (hm : m < 2 ^ 52) (he : 1023 ≤ e) :
    2 ^ (e - 1023) ≤ magTrunc e m ∧ magTrunc e m < 2 ^ (e - 1023 + 1) := by
  unfold magTrunc
  rw [if_neg (by omega)]
  split
  · have h1 : 2 ^ (e - 1023) * 2 ^ (1075 - e) = 2 ^ 52 := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (e - 1023 + 1) * 2 ^ (1075 - e) = 2 ^ 53 := by
      rw [← Nat.pow_add]; congr 1; omega
    constructor
    · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), h1]; omega
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), h2]; omega
  · have h1 : 2 ^ (e - 1023) = 2 ^ 52 * 2 ^ (e - 1075) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (e - 1023 + 1) = 2 ^ 53 * 2 ^ (e - 1075) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, h2]
    exact ⟨Nat.mul_le_mul_right _ (by omega),
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)⟩

/-- Converting the truncated magnitude back gives the original magnitude
    exactly when that was an integer. -/
theorem f64OfNat_magTrunc {e m : Nat} (hm : m < 2 ^ 52) :
    f64OfNat (magTrunc e m) = e * 2 ^ 52 + m ↔ IsIntMag e m := by
  by_cases he : e < 1023
  · simp only [magTrunc, IsIntMag, he, if_true, f64OfNat]; omega
  · have hb := magTrunc_bounds hm (by omega : 1023 ≤ e)
    have hlog : (magTrunc e m).log2 = e - 1023 := log2_eq_of hb.1 hb.2
    have hne : magTrunc e m ≠ 0 := by have := Nat.two_pow_pos (e - 1023); omega
    unfold f64OfNat
    rw [if_neg hne]
    simp only [hlog]
    by_cases he2 : e < 1075
    · rw [if_pos (by omega), show 52 - (e - 1023) = 1075 - e by omega,
        show 1023 + (e - 1023) = e by omega]
      simp only [magTrunc, IsIntMag, he, he2, if_true, if_false]
      have h1 : 2 ^ (e - 1023) * 2 ^ (1075 - e) = 2 ^ 52 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hge : 2 ^ 52 ≤ (2 ^ 52 + m) / 2 ^ (1075 - e) * 2 ^ (1075 - e) := by
        have h := Nat.mul_le_mul_right (2 ^ (1075 - e)) hb.1
        simp only [magTrunc, he, he2, if_true, if_false] at h
        rw [h1] at h; exact h
      have hle := Nat.div_mul_le_self (2 ^ 52 + m) (2 ^ (1075 - e))
      rw [Nat.dvd_iff_div_mul_eq]
      generalize (2 ^ 52 + m) / 2 ^ (1075 - e) * 2 ^ (1075 - e) = t at *
      omega
    · simp only [magTrunc, IsIntMag, he, he2, if_false, iff_true]
      by_cases h0 : e = 1075
      · subst h0; simp
      · rw [if_neg (by omega), show e - 1023 - 52 = e - 1075 by omega,
          show 1023 + (e - 1023) = e by omega]
        have hp := Nat.two_pow_pos (e - 1075)
        rw [Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
        rw [if_neg (by omega)]
        omega

theorem f64OfNat_lt {n : Nat} (h : n < 2 ^ 64) : f64OfNat n < 2 ^ 63 := by
  unfold f64OfNat
  split
  · decide
  · rename_i hn
    have hlo := Nat.log2_self_le hn
    have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hk : n.log2 < 64 := by
      rcases Nat.lt_or_ge n.log2 64 with h' | h'
      · exact h'
      · have := Nat.pow_le_pow_right (n := 2) (by omega) h'; omega
    simp only
    split
    · have h1 : 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) = 2 ^ 53 := by
        rw [← Nat.pow_add]; congr 1; omega
      have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (52 - n.log2))
      rw [h1] at this; omega
    · have h1 : 2 ^ (n.log2 + 1) = 2 ^ 53 * 2 ^ (n.log2 - 52) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2 : n / 2 ^ (n.log2 - 52) < 2 ^ 53 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← h1]; exact hhi
      split <;> omega

/-! ### Exact values -/

/-- `z` or `-z`. -/
def signedNat (s : Bool) (a : Nat) : Int := if s then -(a : Int) else a

/-- Both fields are in range (infinities and NaNs included). -/
def FitsF64 (x : Binary64) : Prop := x.exp < 2048 ∧ x.mant < 2 ^ 52

theorem f64Trunc_b64Bits {x : Binary64} (hx : FitsF64 x) :
    f64Trunc (b64Bits x) =
      if x.exp = 2047 then none else some (signedNat x.sign (magTrunc x.exp x.mant)) := by
  obtain ⟨s, e, m⟩ := x
  obtain ⟨he, hm⟩ := hx
  simp only at he hm
  have h1 : b64Bits ⟨s, e, m⟩ / 2 ^ 52 % 2048 = e := by unfold b64Bits; cases s <;> simp <;> omega
  have h2 : b64Bits ⟨s, e, m⟩ % 2 ^ 52 = m := by unfold b64Bits; cases s <;> simp <;> omega
  have h3 : (b64Bits ⟨s, e, m⟩ / 2 ^ 63 % 2 = 1) ↔ s = true := by
    unfold b64Bits; cases s <;> simp <;> omega
  unfold f64Trunc
  simp only [h1, h2, h3, signedNat, magTrunc]

theorem f64Key_b64Bits {x : Binary64} (hx : FitsF64 x) :
    f64Key (b64Bits x) = signedNat x.sign (x.exp * 2 ^ 52 + x.mant) := by
  obtain ⟨s, e, m⟩ := x
  obtain ⟨he, hm⟩ := hx
  simp only at he hm
  unfold f64Key b64Bits signedNat
  cases s
  · simp only [Bool.false_eq_true, if_false]
    rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; simp
  · simp only [if_true]
    rw [if_pos (by omega),
      show (2 ^ 63 + e * 2 ^ 52 + m) % 2 ^ 63 = e * 2 ^ 52 + m by omega]

theorem f64IsNaN_b64Bits {x : Binary64} (hx : FitsF64 x) (hne : x.exp ≠ 2047) :
    f64IsNaN (b64Bits x) = false := by
  obtain ⟨s, e, m⟩ := x
  obtain ⟨he, hm⟩ := hx
  simp only at he hm hne
  have h1 : b64Bits ⟨s, e, m⟩ / 2 ^ 52 % 2 ^ 11 = e := by
    unfold b64Bits; cases s <;> simp <;> omega
  simp [f64IsNaN, h1, hne]

theorem f64Key_f64OfInt (s : Bool) {a : Nat} (ha : a < 2 ^ 64) :
    f64Key (f64OfInt (signedNat s a)) = signedNat s (f64OfNat a) := by
  have h := f64OfNat_lt ha
  unfold f64OfInt signedNat f64Key
  cases s
  · simp only [Bool.false_eq_true, if_false, Int.natAbs_natCast]
    rw [if_neg (show ¬ (a : Int) < 0 by omega), if_neg (by omega), Nat.mod_eq_of_lt h]
  · simp only [if_true, Int.natAbs_neg, Int.natAbs_natCast]
    by_cases h0 : a = 0
    · subst h0; simp [f64OfNat]
    · rw [if_pos (show -(a : Int) < 0 by omega), if_pos (by omega),
        show (2 ^ 63 + f64OfNat a) % 2 ^ 63 = f64OfNat a by omega]

theorem f64IsNaN_f64OfInt (z : Int) (hz : z.natAbs < 2 ^ 64) : f64IsNaN (f64OfInt z) = false := by
  have h := f64OfNat_lt hz
  have h' : f64OfNat z.natAbs / 2 ^ 52 < 2047 := by
    -- the exponent field is at most 1023 + 64
    unfold f64OfNat
    split
    · decide
    · rename_i hn
      have hhi : z.natAbs < 2 ^ (z.natAbs.log2 + 1) := Nat.lt_log2_self
      have hlo := Nat.log2_self_le hn
      have hk : z.natAbs.log2 < 64 := by
        rcases Nat.lt_or_ge z.natAbs.log2 64 with h' | h'
        · exact h'
        · have := Nat.pow_le_pow_right (n := 2) (by omega) h'; omega
      simp only
      split
      · have h1 : 2 ^ (z.natAbs.log2 + 1) * 2 ^ (52 - z.natAbs.log2) = 2 ^ 53 := by
          rw [← Nat.pow_add]; congr 1; omega
        have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (52 - z.natAbs.log2))
        rw [h1] at this; omega
      · have h1 : 2 ^ (z.natAbs.log2 + 1) = 2 ^ 53 * 2 ^ (z.natAbs.log2 - 52) := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2 : z.natAbs / 2 ^ (z.natAbs.log2 - 52) < 2 ^ 53 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← h1]; exact hhi
        split <;> omega
  have h2 : f64OfInt z / 2 ^ 52 % 2 ^ 11 ≠ 2047 := by
    unfold f64OfInt; split <;> omega
  simp [f64IsNaN, h2]

theorem toRat_signed (s : Bool) (e m : Nat) :
    (⟨s, e, m⟩ : Binary64).toRat =
      if s then -(⟨false, e, m⟩ : Binary64).toRat else (⟨false, e, m⟩ : Binary64).toRat := by
  cases s
  · simp
  · simpa using Binary64.toRat_neg ⟨false, e, m⟩

private theorem int_mul_of_scaled {M s : Nat} {n : Int}
    (h : (M : Rat) * pow2 (-(s : Int)) = (n : Rat)) : 2 ^ s ∣ M := by
  have h1 : (M : Rat) = (n : Rat) * ((2 ^ s : Nat) : Rat) := by
    rw [← h, ← pow2_natCast_eq, Rat.mul_assoc, Rat.mul_comm (pow2 (-(s : Int))),
      pow2_mul_neg, Rat.mul_one]
  have h2 : ((M : Int) : Rat) = ((n * ((2 ^ s : Nat) : Int) : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast]; exact h1
  have h3 : (M : Int) = n * ((2 ^ s : Nat) : Int) := Rat.intCast_inj.mp h2
  exact Int.natCast_dvd_natCast.mp ⟨n, by rw [h3, Int.mul_comm]⟩

theorem toRat_pos_int {e m : Nat} (hm : m < 2 ^ 52) (h : IsIntMag e m) :
    (⟨false, e, m⟩ : Binary64).toRat = ((magTrunc e m : Nat) : Rat) := by
  unfold IsIntMag at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    simp [Binary64.toRat, magTrunc]
  · rename_i he
    rw [normal_toRat e m (by omega)]
    split at h
    · rename_i he2
      simp only [magTrunc, he, he2, if_true, if_false]
      obtain ⟨c, hc⟩ := h
      rw [hc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_comm, rat_natCast_mul,
        ← pow2_natCast_eq, Rat.mul_assoc,
        show (e : Int) - 1075 = -((1075 - e : Nat) : Int) by omega, pow2_mul_neg, Rat.mul_one]
    · rename_i he2
      simp only [magTrunc, he, he2, if_false]
      rw [show (e : Int) - 1075 = ((e - 1075 : Nat) : Int) by omega, pow2_natCast_eq,
        rat_natCast_mul]

theorem isIntMag_of_toRat {e m : Nat} (hm : m < 2 ^ 52) {n : Int}
    (h : (⟨false, e, m⟩ : Binary64).toRat = (n : Rat)) : IsIntMag e m := by
  unfold IsIntMag
  by_cases h0 : e = 0
  · subst h0
    rw [subnormal_toRat] at h
    have hd := int_mul_of_scaled (s := 1074) h
    have : m = 0 := Nat.eq_zero_of_dvd_of_lt hd
      (Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)))
    simp [this]
  · rw [normal_toRat e m (by omega)] at h
    by_cases he2 : e < 1075
    · rw [show (e : Int) - 1075 = -((1075 - e : Nat) : Int) by omega] at h
      have hd := int_mul_of_scaled h
      split
      · rename_i he
        have hle := Nat.le_of_dvd (by omega) hd
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 53 ≤ 1075 - e by omega)
        omega
      · simpa [he2] using hd
    · rw [if_neg (by omega), if_neg he2]; trivial

theorem realInt?_eq {x : Binary64} (hx : FitsF64 x) :
    realInt? x = if x.exp ≠ 2047 ∧ IsIntMag x.exp x.mant then
      some (signedNat x.sign (magTrunc x.exp x.mant)) else none := by
  obtain ⟨s, e, m⟩ := x
  obtain ⟨he, hm⟩ := hx
  simp only at he hm
  unfold realInt?
  by_cases h47 : e = 2047
  · simp [h47]
  · simp only [h47, if_false, ne_eq, not_false_eq_true, true_and]
    by_cases hi : IsIntMag e m
    · have h : (⟨s, e, m⟩ : Binary64).toRat = ((signedNat s (magTrunc e m) : Int) : Rat) := by
        rw [toRat_signed, toRat_pos_int hm hi]
        cases s <;> simp [signedNat, Rat.intCast_neg, Rat.intCast_natCast]
      rw [h, if_pos hi]
      simp
    · rw [if_neg hi, if_neg]
      intro hden
      have h : (⟨s, e, m⟩ : Binary64).toRat = (((⟨s, e, m⟩ : Binary64).toRat.num : Int) : Rat) :=
        Rat.ext (by simp) (by simpa using hden)
      cases s
      · exact hi (isIntMag_of_toRat hm h)
      · refine hi (isIntMag_of_toRat hm (n := -(⟨true, e, m⟩ : Binary64).toRat.num) ?_)
        rw [Rat.intCast_neg, ← h, toRat_signed true, if_pos rfl, Rat.neg_neg]

/-! ### Range tests on magnitudes -/

theorem mag_i32_max {e m : Nat} (hm : m < 2 ^ 52) :
    (e * 2 ^ 52 + m ≤ 4746794007244308480 → magTrunc e m ≤ 2147483647) ∧
    (IsIntMag e m → magTrunc e m ≤ 2147483647 → e * 2 ^ 52 + m ≤ 4746794007244308480) := by
  by_cases he : e < 1023
  · simp only [magTrunc, he, if_true]; omega
  have hb := magTrunc_bounds hm (by omega : 1023 ≤ e)
  constructor
  · intro h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show e - 1023 + 1 ≤ 31 by omega)
    omega
  · intro hi h
    have he' : e ≤ 1053 := by
      rcases Nat.lt_or_ge 1053 e with h' | h'
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 31 ≤ e - 1023 by omega)
        omega
      · exact h'
    by_cases h53 : e = 1053
    · subst h53
      simp [IsIntMag, magTrunc] at hi h
      omega
    · omega

theorem mag_i32_min {e m : Nat} (hm : m < 2 ^ 52) :
    (e * 2 ^ 52 + m ≤ 4746794007248502784 → magTrunc e m ≤ 2147483648) ∧
    (IsIntMag e m → magTrunc e m ≤ 2147483648 → e * 2 ^ 52 + m ≤ 4746794007248502784) := by
  by_cases he : e < 1023
  · simp only [magTrunc, he, if_true]; omega
  have hb := magTrunc_bounds hm (by omega : 1023 ≤ e)
  constructor
  · intro h
    by_cases h54 : e = 1054
    · subst h54
      have : m = 0 := by omega
      subst this; simp [magTrunc]
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show e - 1023 + 1 ≤ 31 by omega)
      omega
  · intro hi h
    have he' : e ≤ 1054 := by
      rcases Nat.lt_or_ge 1054 e with h' | h'
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 32 ≤ e - 1023 by omega)
        omega
      · exact h'
    by_cases h54 : e = 1054
    · subst h54
      simp [IsIntMag, magTrunc] at hi h
      omega
    · omega

theorem mag_u64_max {e m : Nat} (hm : m < 2 ^ 52) :
    e * 2 ^ 52 + m ≤ 4895412794951729151 ↔ magTrunc e m < 2 ^ 64 := by
  by_cases he : e < 1023
  · simp only [magTrunc, he, if_true]; omega
  have hb := magTrunc_bounds hm (by omega : 1023 ≤ e)
  constructor
  · intro h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show e - 1023 + 1 ≤ 64 by omega)
    omega
  · intro h
    rcases Nat.lt_or_ge 1086 e with h' | h'
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 64 ≤ e - 1023 by omega)
      omega
    · omega

theorem magTrunc_eq_zero {e m : Nat} (hm : m < 2 ^ 52) (hi : IsIntMag e m)
    (h : magTrunc e m = 0) : e * 2 ^ 52 + m = 0 := by
  by_cases he : e < 1023
  · simp only [IsIntMag, he, if_true] at hi; omega
  · have := (magTrunc_bounds hm (by omega : 1023 ≤ e)).1
    have := Nat.two_pow_pos (e - 1023)
    omega

/-! ### `(double)n` is the nearest-even double -/

private theorem roundQuotRem_scale {q r d r' d' : Nat} (hd : 0 < d) (hd' : 0 < d')
    (h : (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat)) :
    roundQuotRem q r d = roundQuotRem q r' d' := by
  have hx : r * d' = r' * d := by
    have h0 : (d : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have h0' : (d' : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    apply rat_natCast_inj
    rw [rat_natCast_mul, rat_natCast_mul]
    calc (r : Rat) * d' = (r : Rat) / d * d * d' := by rw [Rat.div_mul_cancel h0]
      _ = (r' : Rat) / d' * d' * d := by rw [h, Rat.mul_assoc, Rat.mul_comm (d : Rat), ← Rat.mul_assoc]
      _ = _ := by rw [Rat.div_mul_cancel h0']
  have hlt : 2 * r < d ↔ 2 * r' < d' := by
    rw [← Nat.mul_lt_mul_right hd', ← Nat.mul_lt_mul_right (a := d) (b := 2 * r') hd,
      Nat.mul_assoc, hx, Nat.mul_assoc, Nat.mul_comm d d']
  have hgt : d < 2 * r ↔ d' < 2 * r' := by
    rw [← Nat.mul_lt_mul_right hd', ← Nat.mul_lt_mul_right (a := d) (b := d') hd,
      Nat.mul_assoc, hx, Nat.mul_assoc, Nat.mul_comm d d']
  unfold roundQuotRem
  simp only [hlt, hgt]

theorem roundAbs_natCast {n : Nat} (h0 : n ≠ 0) (hn : n < 2 ^ 64) :
    ∃ x : Binary64, roundAbsBinary64 (n : Rat) = some x ∧ x.sign = false ∧
      b64Bits x = f64OfNat n := by
  have hlo := Nat.log2_self_le h0
  have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hk : n.log2 < 64 := by
    rcases Nat.lt_or_ge n.log2 64 with h' | h'
    · exact h'
    · have := Nat.pow_le_pow_right (n := 2) (by omega) h'; omega
  have hlt : (n : Rat) < roundThreshold := by
    refine rat_lt_trans (rat_natCast_lt hn) ?_
    rw [← pow2_natCast_eq]
    exact rat_le_lt_trans (pow2_mono (by omega)) pow2_1023_lt_roundThreshold
  have hbin : binadeIndex (n : Rat) = (n.log2 : Int) := by
    refine binadeIndex_eq_of_pow_bounds (by omega) (by omega) hlt ?_ ?_
    · rw [pow2_natCast_eq]; exact rat_natCast_le hlo
    · rw [show (n.log2 : Int) + 1 = ((n.log2 + 1 : Nat) : Int) by omega, pow2_natCast_eq]
      exact rat_natCast_lt hhi
  unfold roundAbsBinary64
  rw [if_neg (rat_natCast_ne_zero h0), if_neg (Rat.not_le.mpr hlt)]
  simp only [hbin]
  rw [if_pos (by omega)]
  unfold f64OfNat
  rw [if_neg h0]
  simp only
  by_cases h52 : n.log2 ≤ 52
  · have hs : (n : Rat) * pow2 (52 - (n.log2 : Int)) = ((n * 2 ^ (52 - n.log2) : Nat) : Rat) := by
      rw [show (52 : Int) - (n.log2 : Int) = ((52 - n.log2 : Nat) : Int) by omega,
        pow2_natCast_eq, rat_natCast_mul]
    have hp : ratFloorParts ((n * 2 ^ (52 - n.log2) : Nat) : Rat) =
        (n * 2 ^ (52 - n.log2), 0, 1) := by
      unfold ratFloorParts
      rw [Rat.num_natCast, Rat.den_natCast]
      simp only [Int.toNat_natCast, Nat.div_one, Nat.mod_one]
    rw [hs, hp, if_pos h52]
    have h1 : 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) = 2 ^ 53 := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ n.log2 * 2 ^ (52 - n.log2) = 2 ^ 52 := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (52 - n.log2))
    have h4 := Nat.mul_le_mul_right (2 ^ (52 - n.log2)) hlo
    rw [h1] at h3; rw [h2] at h4
    generalize n * 2 ^ (52 - n.log2) = t at *
    have hr : roundQuotRem t 0 1 = t := by simp [roundQuotRem]
    simp only [hr]
    rw [if_neg (by omega)]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [b64Bits_sign_false_mant]
    omega
  · have hs : (n : Rat) * pow2 (52 - (n.log2 : Int)) =
        (n : Rat) * pow2 (-((n.log2 - 52 : Nat) : Int)) := by
      congr 2; omega
    obtain ⟨hq, hfr, hd, _⟩ := ratFloorParts_pow2_neg n (n.log2 - 52)
    rw [hs, if_neg h52]
    simp only [hq]
    rw [roundQuotRem_scale hd (Nat.two_pow_pos _) hfr]
    have h1 : 2 ^ (n.log2 + 1) = 2 ^ 53 * 2 ^ (n.log2 - 52) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ n.log2 = 2 ^ 52 * 2 ^ (n.log2 - 52) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 : n / 2 ^ (n.log2 - 52) < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← h1]; exact hhi
    have h4 : 2 ^ 52 ≤ n / 2 ^ (n.log2 - 52) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← h2]; exact hlo
    have hr : roundQuotRem (n / 2 ^ (n.log2 - 52)) (n % 2 ^ (n.log2 - 52)) (2 ^ (n.log2 - 52)) =
        if 2 * (n % 2 ^ (n.log2 - 52)) > 2 ^ (n.log2 - 52) ∨
          (2 * (n % 2 ^ (n.log2 - 52)) = 2 ^ (n.log2 - 52) ∧
            n / 2 ^ (n.log2 - 52) % 2 = 1)
        then n / 2 ^ (n.log2 - 52) + 1 else n / 2 ^ (n.log2 - 52) := by
      unfold roundQuotRem
      generalize n % 2 ^ (n.log2 - 52) = r
      generalize 2 ^ (n.log2 - 52) = d
      generalize n / d = q
      repeat' split
      all_goals omega
    rw [hr]
    generalize hm : (if 2 * (n % 2 ^ (n.log2 - 52)) > 2 ^ (n.log2 - 52) ∨
          (2 * (n % 2 ^ (n.log2 - 52)) = 2 ^ (n.log2 - 52) ∧
            n / 2 ^ (n.log2 - 52) % 2 = 1)
        then n / 2 ^ (n.log2 - 52) + 1 else n / 2 ^ (n.log2 - 52)) = q'
    have h5 : 2 ^ 52 ≤ q' ∧ q' ≤ 2 ^ 53 := by rw [← hm]; split <;> omega
    by_cases h53 : q' = 2 ^ 53
    · rw [if_pos h53, if_neg (by omega)]
      refine ⟨_, rfl, rfl, ?_⟩
      rw [b64Bits_sign_false_mant]; omega
    · rw [if_neg h53]
      refine ⟨_, rfl, rfl, ?_⟩
      rw [b64Bits_sign_false_mant]; omega

theorem f64OfInt_spec {z : Int} (hz : z.natAbs < 2 ^ 64) :
    f64OfInt z = b64Bits (toDouble (.int z)) := by
  by_cases h0 : z = 0
  · subst h0
    simp only [toDouble]
    rw [show ((0 : Int) : Rat) = 0 from rfl, roundToBinary64_zero]
    simp [f64OfInt, f64OfNat, b64Bits]
  · obtain ⟨x, hx, hs, hb⟩ := roundAbs_natCast (n := z.natAbs) (by omega) hz
    have habs : absRat (z : Rat) = ((z.natAbs : Nat) : Rat) := by
      unfold absRat
      by_cases hneg : z < 0
      · rw [if_pos (by simpa using (Rat.intCast_lt_intCast (a := z) (b := 0)).mpr hneg),
          ← Rat.intCast_neg, ← Rat.intCast_natCast]
        congr 1; omega
      · rw [if_neg (by
          intro h
          exact hneg ((Rat.intCast_lt_intCast (a := z) (b := 0)).mp (by simpa using h))),
          ← Rat.intCast_natCast]
        congr 1; omega
    unfold toDouble roundToBinary64
    simp only [habs, hx]
    unfold f64OfInt
    rw [← hb]
    by_cases hneg : z < 0
    · rw [if_pos hneg, if_pos (by simpa using (Rat.intCast_lt_intCast (a := z) (b := 0)).mpr hneg)]
      simp [b64Bits, hs, Nat.add_assoc]
    · rw [if_neg hneg, if_neg (by
        intro h
        exact hneg ((Rat.intCast_lt_intCast (a := z) (b := 0)).mp (by simpa using h)))]
      simp

end GlTF.C.Proofs
