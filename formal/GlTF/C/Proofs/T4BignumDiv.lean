/-
  T4: bignum helpers for exact JSON number rounding.

  This file proves the remaining fixed-capacity bignum routines used by
  `tg3json__f64_round` (comparison with a shifted operand, subtraction with a
  shifted operand, bit-length/extraction, chunked and binary long division,
  and nearest-even rounding) together with the numerical capacity bound that
  rules out their failure branches on accepted decimal syntax.
-/
import GlTF.C.Proofs.T4Bignum
import GlTF.F64Sticky

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 3000

/-! ## Numerical capacity bounds -/

/-- `5^1149` is below `2^2668`; this is the largest `5^|e10|` produced
    after the decimal-exponent gate in `tg3json__f64_round`. -/
theorem pow5_1149_lt : (5 : Nat) ^ 1149 < 2 ^ 2668 := by decide

theorem pow10_800_lt : (10 : Nat) ^ 800 < 2 ^ 2658 := by decide

theorem pow5_309_lt : (5 : Nat) ^ 309 < 2 ^ 718 := by decide

theorem pow2_exponent_lt {a b : Nat} (h : (2 : Nat) ^ a < 2 ^ b) : a < b := by
  apply Classical.byContradiction
  intro hh
  have hle : b ≤ a := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hle
  omega

/-- Numerator operand built before the final binary scaling. -/
def bnF64Num (T : Nat) (e10 : Int) : Nat :=
  if 0 ≤ e10 then T * 5 ^ e10.toNat else T

/-- Denominator operand built before the final binary scaling. -/
def bnF64Den (e10 : Int) : Nat :=
  if e10 < 0 then 5 ^ (-e10).toNat else 1

/-- Apply the final `<< shift` to the numerator or denominator, as in
    `tg3json__f64_round`. -/
def bnF64Scale (num den : Nat) (shift : Int) : Nat × Nat :=
  if 0 ≤ shift then (num * 2 ^ shift.toNat, den)
  else (num, den * 2 ^ (-shift).toNat)

theorem bnF64Num_le {T : Nat} {e10 : Int} (he10 : e10 ≤ 309) :
    bnF64Num T e10 ≤ T * 5 ^ 309 := by
  unfold bnF64Num
  by_cases h : 0 ≤ e10
  · rw [if_pos h]
    have hk : e10.toNat ≤ 309 := by omega
    exact Nat.mul_le_mul_left T (Nat.pow_le_pow_right (by decide) hk)
  · rw [if_neg h]
    exact Nat.le_mul_of_pos_right T (Nat.pow_pos (by decide : 0 < 5))

theorem bnF64Den_lt {e10 : Int} (he10 : -1149 ≤ e10) :
    bnF64Den e10 < 2 ^ 2668 := by
  unfold bnF64Den
  by_cases h : e10 < 0
  · rw [if_pos h]
    have hk : (-e10).toNat ≤ 1149 := by omega
    have hle : 5 ^ (-e10).toNat ≤ 5 ^ 1149 := Nat.pow_le_pow_right (by decide) hk
    exact Nat.lt_of_le_of_lt hle pow5_1149_lt
  · rw [if_neg h]
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat))
      (by decide : 0 < 2668)

theorem bnF64Num_lt {T : Nat} {e10 : Int} {ndig : Nat}
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800) (he10 : e10 ≤ 309) :
    bnF64Num T e10 < 2 ^ 3376 := by
  have h1 := bnF64Num_le (T := T) he10
  have hT800 : T < 10 ^ 800 :=
    Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) hndig)
  have h2 : T * 5 ^ 309 < 10 ^ 800 * 5 ^ 309 :=
    Nat.mul_lt_mul_of_pos_right hT800 (Nat.pow_pos (by decide : 0 < 5))
  have h4 : 10 ^ 800 * 5 ^ 309 < 2 ^ 2658 * 2 ^ 718 :=
    Nat.mul_lt_mul_of_lt_of_lt pow10_800_lt pow5_309_lt
  have h5 : (2 : Nat) ^ 2658 * 2 ^ 718 = 2 ^ 3376 := by rw [← Nat.pow_add]
  rw [h5] at h4
  have h2' : T * 5 ^ 309 < 2 ^ 3376 :=
    Nat.lt_of_lt_of_le h2 (Nat.le_of_lt h4)
  exact Nat.lt_of_le_of_lt h1 h2'

theorem bnF64Scale_lt {num den : Nat} {shift : Int}
    (hn : num < 2 ^ 3376) (hd : den < 2 ^ 2668)
    (hlo : -2120 ≤ shift) (hhi : shift ≤ 1383) :
    (bnF64Scale num den shift).1 < 2 ^ 5376 ∧
    (bnF64Scale num den shift).2 < 2 ^ 5376 := by
  unfold bnF64Scale
  by_cases h : 0 ≤ shift
  · rw [if_pos h]
    constructor
    · have hk : shift.toNat ≤ 1383 := by omega
      have hpow : (2 : Nat) ^ shift.toNat ≤ 2 ^ 1383 :=
        Nat.pow_le_pow_right (by decide) hk
      have hlt : num * 2 ^ shift.toNat < 2 ^ 3376 * 2 ^ 1383 :=
        Nat.mul_lt_mul_of_lt_of_le hn hpow (by decide)
      have heq : (2 : Nat) ^ 3376 * 2 ^ 1383 = 2 ^ 4759 := by rw [← Nat.pow_add]
      rw [heq] at hlt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))
    · exact Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by decide))
  · rw [if_neg h]
    constructor
    · exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by decide))
    · have hk : (-shift).toNat ≤ 2120 := by omega
      have hpow : (2 : Nat) ^ (-shift).toNat ≤ 2 ^ 2120 :=
        Nat.pow_le_pow_right (by decide) hk
      have hlt : den * 2 ^ (-shift).toNat < 2 ^ 2668 * 2 ^ 2120 :=
        Nat.mul_lt_mul_of_lt_of_le hd hpow (by decide)
      have heq : (2 : Nat) ^ 2668 * 2 ^ 2120 = 2 ^ 4788 := by rw [← Nat.pow_add]
      rw [heq] at hlt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))

/-- Capacity bound for the operands of `tg3json__f64_round`.

    After the gate `-350 ≤ dec_exp ≤ 309`, with `1 ≤ ndig ≤ 800`, the
    decimal input `T < 10^ndig` and `e10 = dec_exp - (ndig - 1)`, the
    numerator/denominator built by the `5^|e10|` scaling, and either the
    normal scaling `shift = e10 - (E - 52)` (`E ≥ -1022`) or the subnormal
    scaling `shift = e10 + 1074` (`E < -1022`), always both stay below
    `2^5376`.  (In particular they are at most 168 limbs, below the 184-limb
    and 5888-bit capacities.) -/
theorem bn_f64_operand_bound
    (T ndig : Nat) (dec_exp e10 E shift : Int)
    (hT : T < 10 ^ ndig) (hndig1 : 1 ≤ ndig) (hndig800 : ndig ≤ 800)
    (hdec : -350 ≤ dec_exp ∧ dec_exp ≤ 309)
    (he10 : e10 = dec_exp - ((ndig : Int) - 1))
    (hE : E ≤ 1023)
    (hpath : (-1022 ≤ E ∧ shift = e10 - (E - 52)) ∨
             (E < -1022 ∧ shift = e10 + 1074)) :
    (bnF64Scale (bnF64Num T e10) (bnF64Den e10) shift).1 < 2 ^ 5376 ∧
    (bnF64Scale (bnF64Num T e10) (bnF64Den e10) shift).2 < 2 ^ 5376 := by
  have he10lo : -1149 ≤ e10 := by omega
  have he10hi : e10 ≤ 309 := by omega
  have hshiftlo : -2120 ≤ shift := by
    rcases hpath with ⟨hEge, hs⟩ | ⟨hElt, hs⟩ <;> omega
  have hshifthi : shift ≤ 1383 := by
    rcases hpath with ⟨hEge, hs⟩ | ⟨hElt, hs⟩ <;> omega
  exact bnF64Scale_lt (bnF64Num_lt hT hndig800 he10hi) (bnF64Den_lt he10lo)
    hshiftlo hshifthi

/-- A canonical nonzero bignum's value is at least `2^(32*(len-1))`. -/
theorem bnVal_ge_pow_len {ws : List Nat} (hc : BnCanon ws)
    (hne : ws ≠ []) :
    2 ^ (32 * (ws.length - 1)) ≤ bnVal ws := by
  have hlast := List.getLast?_eq_getLast hne
  have hcanon := hc
  unfold BnCanon at hcanon
  rw [hlast] at hcanon
  have htop : ws.getLast hne ≠ 0 := by
    intro h0
    have h0' : ws.getLast hne = 0 := h0
    exact hcanon (by rw [h0'])
  have hval2 : bnVal ws = bnVal ws.dropLast +
      4294967296 ^ ws.dropLast.length * ws.getLast hne := by
    have hcong := congrArg bnVal (List.dropLast_concat_getLast hne).symm
    exact hcong.trans (bnVal_single ws.dropLast (ws.getLast hne))
  have hge1 : 1 ≤ ws.getLast hne := Nat.succ_le_of_lt (Nat.pos_of_ne_zero htop)
  have hmul : 4294967296 ^ ws.dropLast.length ≤
      4294967296 ^ ws.dropLast.length * ws.getLast hne := by
    calc 4294967296 ^ ws.dropLast.length =
        4294967296 ^ ws.dropLast.length * 1 := by rw [Nat.mul_one]
      _ ≤ 4294967296 ^ ws.dropLast.length * ws.getLast hne :=
          Nat.mul_le_mul_left _ hge1
  have hlen' : ws.dropLast.length = ws.length - 1 := List.length_dropLast
  have heq : 4294967296 ^ ws.dropLast.length =
      2 ^ (32 * (ws.length - 1)) := by
    rw [hlen', show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
  rw [heq] at hmul
  rw [heq] at hval2
  rw [hval2]
  exact Nat.le_trans hmul (Nat.le_add_left _ _)

/-- A canonical nonzero bignum has value at least `2^(bnBitLen ws - 1)`. -/
theorem bnVal_ge_pow_bitlen {ws : List Nat} (hc : BnCanon ws)
    (hne : ws ≠ []) : 2 ^ (bnBitLen ws - 1) ≤ bnVal ws := by
  have hlast := List.getLast?_eq_getLast hne
  have hcanon := hc
  unfold BnCanon at hcanon
  rw [hlast] at hcanon
  let w := ws.getLast hne
  have hwpos : w ≠ 0 := by
    intro h0
    have h0' : ws.getLast hne = 0 := h0
    exact hcanon (by rw [h0'])
  have hwd : 2 ^ (wordBitLen w - 1) ≤ w := by
    unfold wordBitLen
    rw [if_neg hwpos]
    rw [show Nat.log2 w + 1 - 1 = Nat.log2 w by omega]
    exact Nat.log2_self_le hwpos
  have hval2 : bnVal ws = bnVal ws.dropLast +
      4294967296 ^ ws.dropLast.length * w := by
    have hcong := congrArg bnVal (List.dropLast_concat_getLast hne).symm
    have hsingle : bnVal (ws.dropLast ++ [w]) =
        bnVal ws.dropLast + 4294967296 ^ ws.dropLast.length * w :=
      bnVal_single ws.dropLast w
    exact hcong.trans hsingle
  have hlow : 4294967296 ^ ws.dropLast.length * 2 ^ (wordBitLen w - 1) ≤
      4294967296 ^ ws.dropLast.length * w :=
    Nat.mul_le_mul_left _ hwd
  have hre : 4294967296 ^ ws.dropLast.length * 2 ^ (wordBitLen w - 1) =
      2 ^ ((ws.length - 1) * 32 + (wordBitLen w - 1)) := by
    have hlen' : ws.dropLast.length = ws.length - 1 := List.length_dropLast
    rw [hlen']
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
    rw [← Nat.pow_add]
    rw [Nat.mul_comm 32 (ws.length - 1)]
  have hge : 2 ^ ((ws.length - 1) * 32 + (wordBitLen w - 1)) ≤ bnVal ws := by
    rw [hre] at hlow
    rw [hval2]
    exact Nat.le_trans hlow (Nat.le_add_left _ _)
  have hcomb : ((ws.length - 1) * 32 + (wordBitLen w - 1)) =
      bnBitLen ws - 1 := by
    have hwb1 : 1 ≤ wordBitLen w := by
      unfold wordBitLen; rw [if_neg hwpos]; omega
    have hlen1 : 1 ≤ ws.length := by
      cases ws with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    unfold bnBitLen
    rw [hlast]; simp only
    change ((ws.length - 1) * 32 + (wordBitLen w - 1)) =
      (ws.length - 1) * 32 + wordBitLen w - 1
    omega
  rw [hcomb] at hge
  exact hge

/-- A canonical bignum value below `2^5376` has at most 168 limbs. -/
theorem bnLen_le_168_of_val_lt {ws : List Nat} (hc : BnCanon ws)
    (hw : ∀ w ∈ ws, w < 4294967296) (hlt : bnVal ws < 2 ^ 5376) :
    ws.length ≤ 168 := by
  apply Classical.byContradiction
  intro h
  have hlen : 169 ≤ ws.length := by omega
  have hne : ws ≠ [] := by intro e; subst e; simp at hlen
  have hge := bnVal_ge_pow_len hc hne
  have hge2 : 2 ^ (32 * 168) ≤ bnVal ws := by
    have hexp : 32 * 168 ≤ 32 * (ws.length - 1) := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) hge
  have hge3 : (2 : Nat) ^ 5376 ≤ bnVal ws := by
    rw [show 32 * 168 = 5376 by decide] at hge2
    exact hge2
  omega

theorem bnBitLen_le_of_val_lt {ws : List Nat} (hc : BnCanon ws)
    (hw : ∀ w ∈ ws, w < 4294967296) (hlt : bnVal ws < 2 ^ 5376)
    (hne : ws ≠ []) : bnBitLen ws ≤ 5376 := by
  have hge := bnVal_ge_pow_bitlen hc hne
  have hpos : ws.length ≤ 168 := bnLen_le_168_of_val_lt hc hw hlt
  have hlast := List.getLast?_eq_getLast hne
  have hcanon := hc
  unfold BnCanon at hcanon
  rw [hlast] at hcanon
  have hwlt : ws.getLast hne < 4294967296 := hw _ (List.getLast_mem hne)
  have hwb := wordBitLen_le_32 hwlt
  unfold bnBitLen
  rw [hlast]; simp only
  omega

/-- If a nonempty canonical bignum value scaled by `2^k` stays below
    `2^5376`, then `tg3json__bn_shl`'s capacity test accepts it. -/
theorem bnShlFits_of_mul_lt {ws : List Nat} (hc : BnCanon ws)
    (hw : ∀ w ∈ ws, w < 4294967296) (k : Nat) (hne : ws ≠ [])
    (hlt : bnVal ws * 2 ^ k < 2 ^ 5376) : bnShlFits ws k := by
  unfold bnShlFits
  have hbl := bnVal_ge_pow_bitlen hc hne
  have h1 : 2 ^ (bnBitLen ws - 1) * 2 ^ k < 2 ^ 5376 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hbl) hlt
  have hpow : 2 ^ (bnBitLen ws - 1 + k) < 2 ^ 5376 := by
    rwa [← Nat.pow_add] at h1
  have hbit : bnBitLen ws - 1 + k < 5376 := pow2_exponent_lt hpow
  have hlen1 : ws.length ≤ 168 := by
    have hpos := bnVal_ge_pow_len hc hne
    have h1' : 2 ^ (32 * (ws.length - 1)) * 2 ^ k < 2 ^ 5376 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hpos) hlt
    have hpow' : 2 ^ (32 * (ws.length - 1) + k) < 2 ^ 5376 := by
      rwa [← Nat.pow_add] at h1'
    have hexp := pow2_exponent_lt hpow'
    omega
  have hlen2 : ws.length + k / 32 ≤ 168 := by
    have hpos := bnVal_ge_pow_len hc hne
    have hpow' : 2 ^ (32 * (ws.length - 1) + k) < 2 ^ 5376 := by
      have h2 : 2 ^ (32 * (ws.length - 1)) * 2 ^ k < 2 ^ 5376 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hpos) hlt
      rwa [← Nat.pow_add] at h2
    have hexp := pow2_exponent_lt hpow'
    have hdiv : k = 32 * (k / 32) + k % 32 := (Nat.div_add_mod k 32).symm
    have hmod : k % 32 < 32 := Nat.mod_lt k (by decide)
    omega
  constructor
  · omega
  · have hmod : (if (k % 32 = 0) then 0 else 1) ≤ 1 := by split <;> omega
    omega

/-! ## Scalar evaluation helpers -/

theorem td_toInt_i32_small (n : Nat) (hn : n < 2147483648) :
    IntTy.toInt IntTy.i32 n = (n : Int) := by
  rw [toInt_i32_eq n (by omega), if_pos hn]

theorem td_toInt_i64_small (n : Nat) (hn : n < 9223372036854775808) :
    IntTy.toInt IntTy.i64 n = (n : Int) := by
  simp [IntTy.toInt, IntTy.i64, IntTy.modulus]
  omega

theorem td_inRange_i32 (z : Int) (h1 : -2147483648 ≤ z) (h2 : z < 2147483648) :
    IntTy.i32.inRange z = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i32 IntTy.width
  simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor <;> omega

theorem td_inRange_i64 (z : Int) (h1 : -9223372036854775808 ≤ z)
    (h2 : z < 9223372036854775808) : IntTy.i64.inRange z = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i64 IntTy.width
  simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor <;> omega

theorem td_wrap_i32_small (z : Int) (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    IntTy.i32.wrap z = z.toNat := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  rw [Int.emod_eq_of_lt h0 h1]

theorem td_wrap_i64_small (z : Int) (h0 : 0 ≤ z) (h1 : z < 18446744073709551616) :
    IntTy.i64.wrap z = z.toNat := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.i64, IntTy.width]
  rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
  rw [Int.emod_eq_of_lt h0 h1]

theorem td_evalBin_add_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hab : a + b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a + b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have hz : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  have hrange : IntTy.i32.inRange ((a : Int) + (b : Int)) = true := by
    rw [hz]
    refine td_inRange_i32 _ (Int.natCast_nonneg _) ?_
    exact Int.ofNat_lt.mpr hab
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) + (b : Int)) = .ok (.int IntTy.i32 (a + b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange, td_wrap_i32_small ((a : Int) + (b : Int)) (by omega) (by omega), hz]
  rw [Int.toNat_natCast]

theorem td_evalBin_sub_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hba : b ≤ a) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a - b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have hz : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  have hrange : IntTy.i32.inRange ((a : Int) - (b : Int)) = true := by
    rw [hz]
    refine td_inRange_i32 _ (Int.natCast_nonneg _) ?_
    change ((a - b : Nat) : Int) < ((2147483648 : Nat) : Int)
    exact Int.ofNat_lt.mpr (by omega)
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) - (b : Int)) = .ok (.int IntTy.i32 (a - b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange, td_wrap_i32_small ((a : Int) - (b : Int)) (by omega) (by omega), hz]
  rw [Int.toNat_natCast]

theorem td_evalBin_mul_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hab : a * b < 2147483648) :
    evalBin .mul (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a * b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have hz : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by omega
  have hrange : IntTy.i32.inRange ((a : Int) * (b : Int)) = true := by
    rw [hz]
    refine td_inRange_i32 _ (Int.natCast_nonneg _) ?_
    exact Int.ofNat_lt.mpr hab
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) * (b : Int)) = .ok (.int IntTy.i32 (a * b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange, td_wrap_i32_small ((a : Int) * (b : Int)) (by omega) (by omega), hz]
  rw [Int.toNat_natCast]

theorem td_evalBin_div_i32 (a b : Nat) (ha : a < 2147483648)
    (hb0 : 0 < b) (hb : b < 2147483648) :
    evalBin .div (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a / b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have htdiv : ((a : Int).tdiv (b : Int)) = ((a / b : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_ediv]
  have hdlt : a / b < 2147483648 := by
    have hle : a / b ≤ a := Nat.div_le_self a b
    omega
  have hrange : IntTy.i32.inRange ((a : Int).tdiv (b : Int)) = true := by
    rw [htdiv]
    refine td_inRange_i32 _ (Int.natCast_nonneg _) ?_
    change ((a / b : Nat) : Int) < ((2147483648 : Nat) : Int)
    exact Int.ofNat_lt.mpr hdlt
  have hbn : ¬ ((b : Int) = 0) := by
    intro h
    have h' : ((b : Nat) : Int) = ((0 : Nat) : Int) := h
    have : b = 0 := Int.ofNat_inj.mp h'
    omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (if (b : Int) = 0 then Res.ub else arith IntTy.i32 ((a : Int).tdiv (b : Int))) =
    Res.ok (Val.int IntTy.i32 (a / b))
  simp only [if_neg hbn]
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange,
    td_wrap_i32_small ((a : Int).tdiv (b : Int))
      (by rw [htdiv]; exact Int.natCast_nonneg _)
      (by omega), htdiv]
  rw [Int.toNat_natCast]

theorem td_evalBin_mod_i32 (a b : Nat) (ha : a < 2147483648)
    (hb0 : 0 < b) (hb : b < 2147483648) :
    evalBin .mod (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a % b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have htdiv : ((a : Int).tdiv (b : Int)) = ((a / b : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_ediv]
  have hdlt : a / b < 2147483648 := by
    have hle : a / b ≤ a := Nat.div_le_self a b
    omega
  have hrange : IntTy.i32.inRange ((a : Int).tdiv (b : Int)) = true := by
    rw [htdiv]
    refine td_inRange_i32 _ (Int.natCast_nonneg _) ?_
    change ((a / b : Nat) : Int) < ((2147483648 : Nat) : Int)
    exact Int.ofNat_lt.mpr hdlt
  have htmod : ((a : Int).tmod (b : Int)) = ((a % b : Nat) : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_emod]
  have hbn : ¬ ((b : Int) = 0) := by
    intro h
    have h' : ((b : Nat) : Int) = ((0 : Nat) : Int) := h
    have : b = 0 := Int.ofNat_inj.mp h'
    omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (if (b : Int) = 0 then Res.ub
    else if IntTy.i32.inRange ((a : Int).tdiv (b : Int)) then
      Res.ok (Val.int IntTy.i32 (IntTy.i32.wrap ((a : Int).tmod (b : Int))))
    else Res.ub) = Res.ok (Val.int IntTy.i32 (a % b))
  simp only [if_neg hbn]
  rw [if_pos hrange]
  have hmlt : a % b < 2147483648 := by
    have := Nat.mod_lt a hb0
    omega
  rw [td_wrap_i32_small ((a : Int).tmod (b : Int)) (by
      rw [htmod]; exact Int.natCast_nonneg _)
    (by
      rw [htmod]
      change ((a % b : Nat) : Int) < ((4294967296 : Nat) : Int)
      exact Int.ofNat_lt.mpr (by omega)), htmod]
  rw [Int.toNat_natCast]

theorem td_evalBin_gt_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a > b)) := by
  rw [evalBin_gt_i32_toInt a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

theorem td_evalBin_lt_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a < b)) := by
  rw [evalBin_lt_i32_toInt a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

theorem td_evalBin_ge_i32' (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a ≥ b)) := by
  rw [evalBin_ge_i32_toInt a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

theorem td_evalBin_le_i32' (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .le (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a ≤ b)) := by
  rw [evalBin_le_i32_toInt a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

theorem td_evalBin_eq_i32' (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a = b)) := by
  rw [evalBin_eq_i32_gen a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

theorem td_evalBin_ne_i32' (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a ≠ b)) := by
  rw [evalBin_ne_i32_gen a b (by omega) (by omega)]
  rw [td_toInt_i32_small a ha, td_toInt_i32_small b hb]
  exact congrArg (fun x => Res.ok (boolVal x)) (decide_eq_decide.mpr (by omega))

/-! ### u64 / u32 shift and bitwise helpers -/

theorem td_evalBin_shl_u64 (a k : Nat) (ha : a < 18446744073709551616) (hk : k < 64) :
    evalBin .shl (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u64 (a * 2 ^ k % 18446744073709551616)) := by
  have hk' : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31 : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hk', hk31, show (k : Int) < 64 from by omega,
    Nat.mod_eq_of_lt ha, C.guard]

theorem td_evalBin_shr_u64 (a k : Nat) (ha : a < 18446744073709551616) (hk : k < 64) :
    evalBin .shr (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u64 (a / 2 ^ k)) := by
  have hk' : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31 : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hk', hk31, show (k : Int) < 64 from by omega,
    Nat.mod_eq_of_lt ha, C.guard]

theorem td_evalBin_bor_u64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .bor (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a ||| b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem td_evalBin_band_u64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .band (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a &&& b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem td_evalBin_add_u64_small (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) (hab : a + b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a + b)) := by
  rw [evalBin_add_u64' a b ha hb]
  rw [Nat.mod_eq_of_lt hab]

theorem td_evalBin_shl_u32' (a k : Nat) (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u32 (a * 2 ^ k % 4294967296)) := by
  have hki : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31 : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hki, hk31, show (k : Int) < 32 from by omega,
    Nat.mod_eq_of_lt ha, C.guard]

/-! ### casts -/

theorem td_evalCast_u32_u32 (v : Nat) :
    evalCast IntTy.u32 (.int IntTy.u32 v) =
      .ok (.int IntTy.u32 (v % 4294967296)) := by
  simp [evalCast, IntTy.u32, IntTy.modulus]

theorem td_evalCast_u32_u32_lt (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u32 v) = .ok (.int IntTy.u32 v) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem td_wrap_u32_nat_mod (v : Nat) :
    IntTy.u32.wrap (v : Int) = v % 4294967296 := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.u32]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  rw [Int.toNat_emod (x := (v : Int)) (y := 4294967296) (by omega) (by decide)]
  rw [Int.toNat_natCast v]
  rfl

theorem td_wrap_i32_nat_mod (v : Nat) :
    IntTy.i32.wrap (v : Int) = v % 4294967296 := by
  change IntTy.u32.wrap (v : Int) = v % 4294967296
  exact td_wrap_u32_nat_mod v

theorem td_evalCast_i32_i32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 v) = .ok (.int IntTy.i32 v) := by
  change Res.ok (Val.int IntTy.i32 (IntTy.i32.wrap (IntTy.i32.toInt v))) =
    Res.ok (Val.int IntTy.i32 v)
  rw [td_toInt_i32_small v hv]
  rw [td_wrap_i32_nat_mod v]
  rw [Nat.mod_eq_of_lt (by omega : v < 4294967296)]

theorem td_evalCast_u64_i32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.u64 (.int IntTy.i32 v) = .ok (.int IntTy.u64 v) := by
  have htv := td_toInt_i32_small v hv
  have hwrap : IntTy.u64.wrap (IntTy.toInt IntTy.i32 v) = v := by
    rw [htv]
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.u64]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  change Res.ok (Val.int IntTy.u64 (IntTy.u64.wrap (IntTy.toInt IntTy.i32 v))) =
    Res.ok (Val.int IntTy.u64 v)
  rw [hwrap]

theorem td_evalCast_u64_u32' (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 v) = .ok (.int IntTy.u64 v) :=
  evalCast_u64_u32_lt v hv

theorem td_evalCast_u64_u64' (v : Nat) (hv : v < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 v) = .ok (.int IntTy.u64 v) :=
  evalCast_u64_u64_lt v hv

theorem td_evalCast_u32_u64 (v : Nat) :
    evalCast IntTy.u32 (.int IntTy.u64 v) =
      .ok (.int IntTy.u32 (v % 4294967296)) := by
  simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus]

theorem td_evalCast_i64_i32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i64 (.int IntTy.i32 v) = .ok (.int IntTy.i64 v) := by
  have htv := td_toInt_i32_small v hv
  have hwrap : IntTy.i64.wrap (IntTy.toInt IntTy.i32 v) = v := by
    rw [htv]
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  change Res.ok (Val.int IntTy.i64 (IntTy.i64.wrap (IntTy.toInt IntTy.i32 v))) =
    Res.ok (Val.int IntTy.i64 v)
  rw [hwrap]

theorem td_evalCast_i64_i64 (v : Nat) (hv : v < 9223372036854775808) :
    evalCast IntTy.i64 (.int IntTy.i64 v) = .ok (.int IntTy.i64 v) := by
  have htv := td_toInt_i64_small v hv
  have hwrap : IntTy.i64.wrap (IntTy.toInt IntTy.i64 v) = v := by
    rw [htv]
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  change Res.ok (Val.int IntTy.i64 (IntTy.i64.wrap (IntTy.toInt IntTy.i64 v))) =
    Res.ok (Val.int IntTy.i64 v)
  rw [hwrap]

theorem td_evalCast_u32_i64 (v : Nat) (hv : v < 9223372036854775808) :
    evalCast IntTy.u32 (.int IntTy.i64 v) =
      .ok (.int IntTy.u32 (v % 4294967296)) := by
  have htv := td_toInt_i64_small v hv
  change Res.ok (Val.int IntTy.u32 (IntTy.u32.wrap (IntTy.toInt IntTy.i64 v))) =
    Res.ok (Val.int IntTy.u32 (v % 4294967296))
  rw [htv]
  rw [td_wrap_u32_nat_mod v]

/-! ### signed i64 helpers -/

theorem td_i64_toInt_wrap (z : Int)
    (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    IntTy.toInt IntTy.i64 (IntTy.i64.wrap z) = z := by
  unfold IntTy.toInt IntTy.wrap
  simp only [IntTy.modulus, IntTy.i64, show 64 - 1 = 63 from rfl]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide,
      show (2 : Nat) ^ 63 = 9223372036854775808 by decide]
  simp only [true_and]
  let B : Int := 18446744073709551616
  change (if (z % B).toNat ≥ 9223372036854775808 then
      ((z % B).toNat : Int) - B else ((z % B).toNat : Int)) = z
  have hBpos : 0 < B := by change (0 : Int) < 18446744073709551616; decide
  by_cases hz : 0 ≤ z
  · have hzltB : z < B := by change z < (18446744073709551616 : Int); omega
    have hem : z % B = z := Int.emod_eq_of_lt hz hzltB
    rw [hem]
    have hzto := Int.toNat_of_nonneg hz
    have hnot : ¬ z.toNat ≥ 9223372036854775808 := by omega
    simp only [hnot, if_false]
    exact hzto
  · have hzneg : z < 0 := by omega
    have hsub : (z - (z + B)) % B = 0 := by
      have hd : (z - (z + B)) = -B := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
    have hem : z % B = (z + B) % B :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
    have hpos2 : 0 ≤ z + B := by omega
    have hlt2 : z + B < B := by omega
    rw [hem, Int.emod_eq_of_lt hpos2 (by omega)]
    have hto : ((z + B).toNat : Int) = z + B := Int.toNat_of_nonneg hpos2
    have hgenat : (z + B).toNat ≥ 9223372036854775808 := by omega
    simp only [hgenat, if_true]
    rw [hto]
    omega

theorem td_evalBin_sub_i64_rep {za zb : Int}
    (ha : -9223372036854775808 ≤ za ∧ za < 9223372036854775808)
    (hb : -9223372036854775808 ≤ zb ∧ zb < 9223372036854775808)
    (hr : -9223372036854775808 ≤ za - zb ∧ za - zb < 9223372036854775808) :
    evalBin .sub (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap za)) (.int IntTy.i64 (IntTy.i64.wrap zb))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))) := by
  have h1 := td_i64_toInt_wrap za ha.1 ha.2
  have h2 := td_i64_toInt_wrap zb hb.1 hb.2
  have hrange : IntTy.i64.inRange (za - zb) = true :=
    td_inRange_i64 _ hr.1 hr.2
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  change (arith IntTy.i64 (za - zb) = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))))
  unfold arith
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem td_evalBin_add_i64_rep {za zb : Int}
    (ha : -9223372036854775808 ≤ za ∧ za < 9223372036854775808)
    (hb : -9223372036854775808 ≤ zb ∧ zb < 9223372036854775808)
    (hr : -9223372036854775808 ≤ za + zb ∧ za + zb < 9223372036854775808) :
    evalBin .add (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap za)) (.int IntTy.i64 (IntTy.i64.wrap zb))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (za + zb))) := by
  have h1 := td_i64_toInt_wrap za ha.1 ha.2
  have h2 := td_i64_toInt_wrap zb hb.1 hb.2
  have hrange : IntTy.i64.inRange (za + zb) = true :=
    td_inRange_i64 _ hr.1 hr.2
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  change (arith IntTy.i64 (za + zb) = .ok (.int IntTy.i64 (IntTy.i64.wrap (za + zb))))
  unfold arith
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem td_evalBin_lt_i64_toInt (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.toInt IntTy.i64 a < IntTy.toInt IntTy.i64 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem td_evalBin_lt_i64_wrap_zero {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 (IntTy.i64.wrap z)) (.int IntTy.i64 0)
      = .ok (boolVal (decide (z < 0))) := by
  have hwlt : IntTy.i64.wrap z < 18446744073709551616 := by
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64, IntTy.width]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    have hnonneg : 0 ≤ z % (18446744073709551616 : Int) :=
      Int.emod_nonneg z (by decide)
    exact (Int.toNat_lt (n := 18446744073709551616)
      (z := z % (18446744073709551616 : Int)) hnonneg).mpr
      (Int.emod_lt_of_pos z (by decide))
  rw [td_evalBin_lt_i64_toInt _ 0 hwlt (by decide)]
  rw [td_i64_toInt_wrap z hz.1 hz.2]
  have h0 : IntTy.toInt IntTy.i64 0 = 0 := by simp [IntTy.toInt, IntTy.i64]
  rw [h0]

theorem td_evalBin_shl_i64_one_32 :
    evalBin .shl (some IntTy.i64) (.int IntTy.i64 1) (.int IntTy.i32 32)
      = .ok (.int IntTy.i64 4294967296) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.i32, IntTy.modulus,
    IntTy.toInt, arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, GlTF.C.guard]

/-! ## `tg3json__bn_bitlen_u64` and `tg3json__bn_bits` -/

theorem td_bitLenNat_div2 {n : Nat} (h : 0 < n) :
    (if n / 2 = 0 then 0 else Nat.log2 (n / 2) + 1) + 1 =
    (if n = 0 then 0 else Nat.log2 n + 1) := by
  by_cases h1 : n = 1
  · subst h1
    have hl : Nat.log2 1 = 0 := by
      rw [Nat.log2_eq_iff (by decide)]
      constructor <;> decide
    simp [hl]
  · have hn0 : n ≠ 0 := by omega
    have hn2 : 2 ≤ n := by omega
    have hdiv0 : n / 2 ≠ 0 := by
      have : 0 < n / 2 := Nat.div_pos hn2 (by decide)
      omega
    have hl := (Nat.log2_eq_iff hn0).mp rfl
    have hk1 : 1 ≤ Nat.log2 n := by
      apply Classical.byContradiction
      intro hc
      have hk0 : Nat.log2 n = 0 := by omega
      have h := hl.2
      rw [hk0] at h
      have hlt : n < 2 := by simpa using h
      omega
    have hlogdiv : Nat.log2 (n / 2) = Nat.log2 n - 1 := by
      rw [Nat.log2_eq_iff hdiv0]
      constructor
      · have hk' : Nat.log2 n = (Nat.log2 n - 1) + 1 := by omega
        rw [hk'] at hl
        rw [Nat.pow_succ] at hl
        omega
      · have hk' : Nat.log2 n + 1 = (Nat.log2 n - 1) + 1 + 1 := by omega
        rw [hk'] at hl
        rw [Nat.pow_succ, Nat.pow_succ] at hl
        omega
    rw [if_neg hn0, if_neg hdiv0, hlogdiv]
    omega

theorem u64BitLen_div2 {v : Nat} (h : 0 < v) :
    u64BitLen (v / 2) + 1 = u64BitLen v := by
  unfold u64BitLen
  exact td_bitLenNat_div2 h

theorem wordBitLen_div2 {v : Nat} (h : 0 < v) :
    wordBitLen (v / 2) + 1 = wordBitLen v := by
  unfold wordBitLen
  exact td_bitLenNat_div2 h

theorem u64BitLen_le_64 {v : Nat} (hv : v < 18446744073709551616) :
    u64BitLen v ≤ 64 := by
  unfold u64BitLen
  by_cases hz : v = 0
  · simp [hz]
  · rw [if_neg hz]
    have hv64 : v < 2 ^ 64 := by simpa using hv
    have := (Nat.log2_lt hz).mpr hv64
    omega

theorem u64BitLen_pos {v : Nat} (h : 0 < v) : 1 ≤ u64BitLen v := by
  unfold u64BitLen
  rw [if_neg (by omega : ¬ (v = 0))]
  omega

theorem td_bitlen_u64_loop (ro : Bool) (m : Mem) :
    ∀ (v b : Nat) (lc : Locals), v < 18446744073709551616 →
      b + u64BitLen v < 2147483648 →
      lc 0 = some (.int IntTy.u64 v) →
      lc 1 = some (.int IntTy.i32 b) →
      ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_u64_loop0 .normal
          ⟨lc', m, ro⟩ ∧
        lc' 0 = some (.int IntTy.u64 0) ∧
        lc' 1 = some (.int IntTy.i32 (b + u64BitLen v)) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro b lc hv hb h0 h1
    let cond : Expr := .bin .ne (some IntTy.u64) (.var 0)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
    let body : Stmt := .seq
      (.set 0 (.cast IntTy.u64 (.bin .shr (some IntTy.u64)
        (.cast IntTy.u64 (.var 0)) (.const (.int IntTy.i32 1)))))
      (.set 1 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
        (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 1)))))
    have hloop : Gen.tg3json__bn_bitlen_u64_loop0 =
        .loop (.ite cond body .brk) .skip := rfl
    by_cases hv0 : v = 0
    · subst v
      have hcast : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (EvE.const (.int IntTy.i32 0)) evalCast_u64_i32_zero
      have hcond : EvE Gen.prog ⟨lc, m, ro⟩ cond (boolVal false) := by
        unfold cond
        have hb0 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 0) h0)
          hcast (bnEvalBin_ne_u64 0 0 (by decide) (by decide))
        simpa using hb0
      have hbrk : ExS Gen.prog ⟨lc, m, ro⟩ (.ite cond body .brk) .brk ⟨lc, m, ro⟩ :=
        ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
      have hloopEx : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_u64_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [hloop]; exact ExS.loop_brk hbrk
      refine ⟨lc, hloopEx, ?_, ?_⟩
      · simpa using h0
      · have : u64BitLen 0 = 0 := by simp [u64BitLen]
        simpa [this] using h1
    · have hvpos : 0 < v := by omega
      have hveq : decide (v ≠ 0) = true := decide_eq_true hv0
      have hcast : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (EvE.const (.int IntTy.i32 0)) evalCast_u64_i32_zero
      have hcondVal : EvE Gen.prog ⟨lc, m, ro⟩ cond
          (boolVal (decide (v ≠ 0))) := by
        unfold cond
        exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 0) h0)
          hcast (bnEvalBin_ne_u64 v 0 hv (by decide))
      have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cond (boolVal true) := by
        simpa [hveq] using hcondVal
      have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.var 0)) (.int IntTy.u64 v) :=
        EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 0) h0)
          (evalCast_u64_u64_lt v hv)
      have hshr : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 0))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.u64 (v / 2)) := by
        have h := EvE.bin hcast0 (EvE.const (.int IntTy.i32 1))
          (td_evalBin_shr_u64 v 1 hv (by decide))
        simpa using h
      have hcast1 : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 0))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.u64 (v / 2)) :=
        EvE.cast hshr (evalCast_u64_u64_lt (v / 2) (by omega))
      have hset0 : ExS Gen.prog ⟨lc, m, ro⟩
          (.set 0 (.cast IntTy.u64 (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 0))
            (.const (.int IntTy.i32 1)))))
          .normal ⟨lc.upd 0 (.int IntTy.u64 (v / 2)), m, ro⟩ :=
        ExS.set hcast1
      let lcA := lc.upd 0 (.int IntTy.u64 (v / 2))
      have h1A : lcA 1 = some (.int IntTy.i32 b) := by
        simp [lcA, Locals.upd, h1]
      have hb31 : b < 2147483648 := by omega
      have hcastB : EvE Gen.prog ⟨lcA, m, ro⟩
          (.cast IntTy.i32 (.var 1)) (.int IntTy.i32 b) :=
        EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) (i := 1) h1A)
          (td_evalCast_i32_i32 b hb31)
      have hadd : EvE Gen.prog ⟨lcA, m, ro⟩
          (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 1))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (b + 1)) := by
        have hpos := u64BitLen_pos hvpos
        exact EvE.bin hcastB (EvE.const (.int IntTy.i32 1))
          (td_evalBin_add_i32 b 1 hb31 (by decide) (by omega))
      have hcastBi : EvE Gen.prog ⟨lcA, m, ro⟩
          (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 1))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (b + 1)) :=
        EvE.cast hadd (td_evalCast_i32_i32 (b + 1) (by
          have hpos := u64BitLen_pos hvpos
          omega))
      have hset1 : ExS Gen.prog ⟨lcA, m, ro⟩
          (.set 1 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 1)))))
          .normal ⟨lcA.upd 1 (.int IntTy.i32 (b + 1)), m, ro⟩ :=
        ExS.set hcastBi
      let lc2 := lcA.upd 1 (.int IntTy.i32 (b + 1))
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ body .normal ⟨lc2, m, ro⟩ := by
        unfold body
        exact ExS.seq hset0 (by simpa [lc2, lcA] using hset1)
      have hlc2_0 : lc2 0 = some (.int IntTy.u64 (v / 2)) := by
        simp [lc2, lcA, Locals.upd]
      have hlc2_1 : lc2 1 = some (.int IntTy.i32 (b + 1)) := by
        simp [lc2, Locals.upd]
      have hvdiv : v / 2 < v := Nat.div_lt_self hvpos (by decide)
      have hvdiv64 : v / 2 < 18446744073709551616 := by omega
      have hbdiv : b + 1 + u64BitLen (v / 2) < 2147483648 := by
        have hbit := u64BitLen_div2 hvpos
        omega
      obtain ⟨lc', hloopR, h0', h1'⟩ :=
        ih (v / 2) hvdiv (b + 1) lc2 hvdiv64 hbdiv hlc2_0 hlc2_1
      have hite : ExS Gen.prog ⟨lc, m, ro⟩ (.ite cond body .brk) .normal ⟨lc2, m, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) (by simpa using hbody)
      have hloopEx : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_u64_loop0 .normal
          ⟨lc', m, ro⟩ := by
        rw [hloop]
        exact ExS.loop_next hite (Or.inl rfl) ExS.skip hloopR
      have hsum : b + 1 + u64BitLen (v / 2) = b + u64BitLen v := by
        have hbit := u64BitLen_div2 hvpos
        omega
      refine ⟨lc', hloopEx, h0', ?_⟩
      rw [hsum] at h1'
      exact h1'

theorem tg3json__bn_bitlen_u64_correct
    (lc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : lc 0 = some (.int IntTy.u64 v)) (hv : v < 18446744073709551616) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_u64.body
        (.ret (some (.int IntTy.i32 (u64BitLen v)))) ⟨lc', m, ro⟩ ∧
      lc' 0 = some (.int IntTy.u64 0) ∧
      lc' 1 = some (.int IntTy.i32 (u64BitLen v)) := by
  let lc1 := lc.upd 1 (.int IntTy.i32 0)
  have hinit : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 1 (.const (.int IntTy.i32 0))) .normal ⟨lc1, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.i32 0))
  have h0_1 : lc1 0 = some (.int IntTy.u64 v) := by
    simp [lc1, Locals.upd, h0]
  have h1_1 : lc1 1 = some (.int IntTy.i32 0) := by
    simp [lc1, Locals.upd]
  have hb : 0 + u64BitLen v < 2147483648 := by
    have := u64BitLen_le_64 hv
    omega
  obtain ⟨lc', hloop, h0', h1'⟩ :=
    td_bitlen_u64_loop ro m v 0 lc1 hv hb h0_1 h1_1
  have hret : ExS Gen.prog ⟨lc', m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.i32 (u64BitLen v))))
      ⟨lc', m, ro⟩ := by
    have h1v : lc' 1 = some (.int IntTy.i32 (u64BitLen v)) := by
      simpa using h1'
    exact ExS.ret (EvE.var h1v)
  refine ⟨lc', ?_, h0', by simpa using h1'⟩
  have hbody : Gen.tg3json__bn_bitlen_u64.body =
      .seq (.set 1 (.const (.int IntTy.i32 0)))
        (.seq Gen.tg3json__bn_bitlen_u64_loop0 (.ret (some (.var 1)))) := rfl
  rw [hbody]
  exact ExS.seq hinit (ExS.seq hloop hret)

/-! ### Arithmetic characterization of `bn_bits` -/

theorem td_div_pow_mod_pow (x lo count : Nat) :
    (x / 2 ^ lo) % 2 ^ count = (x % 2 ^ (lo + count)) / 2 ^ lo := by
  have h := Nat.mod_mul_right_div_self x (2 ^ lo) (2 ^ count)
  rw [← Nat.pow_add] at h
  exact h.symm

theorem td_bnBits_two_limb (pre U Z p off count : Nat)
    (hpre : pre < 2 ^ p) (hpc : off + count ≤ 64) :
    ((pre + 2 ^ p * (U + 2 ^ 64 * Z)) / 2 ^ (p + off)) % 2 ^ count =
    (U / 2 ^ off) % 2 ^ count := by
  let x := pre + 2 ^ p * (U + 2 ^ 64 * Z)
  change (x / 2 ^ (p + off)) % 2 ^ count = _
  rw [td_div_pow_mod_pow x (p + off) count]
  have hexp : p + off + count = p + (off + count) := by omega
  rw [hexp]
  let m := off + count
  let u := U % 2 ^ m
  have hu_lt : u < 2 ^ m := Nat.mod_lt U (Nat.pow_pos (by decide))
  let q := U / 2 ^ m
  have hU : U = 2 ^ m * q + u := (Nat.div_add_mod U (2 ^ m)).symm
  have hpow64 : (2 : Nat) ^ 64 = 2 ^ m * 2 ^ (64 - m) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  let K := q + 2 ^ (64 - m) * Z
  have hx : x = (pre + 2 ^ p * u) + 2 ^ (p + m) * K := by
    change pre + 2 ^ p * (U + 2 ^ 64 * Z) =
      (pre + 2 ^ p * u) + 2 ^ (p + m) * K
    rw [hU, hpow64]
    unfold K
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    have hpowpm : (2 : Nat) ^ p * 2 ^ m = 2 ^ (p + m) := by rw [← Nat.pow_add]
    have hmul : ∀ x : Nat, 2 ^ p * (2 ^ m * x) = 2 ^ (p + m) * x := by
      intro x; rw [← Nat.mul_assoc, hpowpm]
    simp only [hmul, Nat.mul_add, Nat.mul_assoc]
    ac_rfl
  have hlt : pre + 2 ^ p * u < 2 ^ (p + m) := by
    have hpowpm : (2 : Nat) ^ p * 2 ^ m = 2 ^ (p + m) := by rw [← Nat.pow_add]
    have hstep : pre + 2 ^ p * u < 2 ^ p + 2 ^ p * u := by omega
    have hle : 2 ^ p + 2 ^ p * u = 2 ^ p * (u + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hu1 : u + 1 ≤ 2 ^ m := by omega
    have hle2 : 2 ^ p * (u + 1) ≤ 2 ^ p * 2 ^ m := Nat.mul_le_mul_left _ hu1
    rw [hpowpm] at hle2
    omega
  have hmod : x % 2 ^ (p + m) = pre + 2 ^ p * u := by
    rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  have hpow2 : (2 : Nat) ^ (p + off) = 2 ^ p * 2 ^ off := by rw [Nat.pow_add]
  rw [hpow2, ← Nat.div_div_eq_div_mul]
  have hdiv : (pre + 2 ^ p * u) / 2 ^ p = u := by
    rw [Nat.add_mul_div_left pre u (Nat.two_pow_pos p)]
    simp [Nat.div_eq_of_lt hpre]
  rw [hdiv]
  exact (td_div_pow_mod_pow U off count).symm

theorem td_getD_eq (ws : List Nat) (i : Nat) :
    ws.getD i 0 = if h : i < ws.length then ws[i] else 0 := by
  by_cases h : i < ws.length
  · rw [dif_pos h]
    have hsome : ws[i]? = some ws[i] := List.getElem?_eq_getElem h
    rw [List.getD_eq_getElem?_getD, hsome]
    rfl
  · rw [dif_neg h]
    have hnone : ws[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    rw [List.getD_eq_getElem?_getD, hnone]
    rfl

theorem td_bnVal_split_two {ws : List Nat} {L : Nat}
    (hw : ∀ w ∈ ws, w < 4294967296) :
    ∃ pre Z : Nat, pre < 2 ^ (32 * L) ∧
      bnVal ws = pre + 2 ^ (32 * L) *
        ((ws.getD L 0 + ws.getD (L + 1) 0 * 2 ^ 32) + 2 ^ 64 * Z) := by
  by_cases hL : L < ws.length
  · let preL := ws.take L
    let restL := ws.drop L
    have hsplit : preL ++ restL = ws := List.take_append_drop L ws
    have hpreLen : preL.length = L := by
      simp [preL, List.length_take, Nat.min_eq_left (Nat.le_of_lt hL)]
    have hpreW : ∀ w ∈ preL, w < 4294967296 := by
      intro w hwmem
      exact hw w (by rw [← hsplit]; exact List.mem_append_left _ hwmem)
    have hpreLt : bnVal preL < 2 ^ (32 * L) := by
      have h := bnVal_lt_pow hpreW
      rw [hpreLen] at h
      rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul] at h
      exact h
    have hv0 : ws.getD L 0 = ws[L] := by
      rw [td_getD_eq]
      rw [dif_pos hL]
    have hdropL : restL = ws[L] :: ws.drop (L + 1) := by
      simpa [restL] using List.drop_eq_getElem_cons (i := L) hL
    have hvalRest : bnVal restL = ws[L] + 4294967296 * bnVal (ws.drop (L + 1)) := by
      rw [hdropL]
      rfl
    have hvalWs : bnVal ws = bnVal preL + 4294967296 ^ L * bnVal restL := by
      have h := bnVal_append preL restL
      rw [hsplit, hpreLen] at h
      exact h
    have hbase : (4294967296 : Nat) ^ L = 2 ^ (32 * L) := by
      rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
    by_cases hL1 : L + 1 < ws.length
    · have hv1 : ws.getD (L + 1) 0 = ws[L + 1] := by
        rw [td_getD_eq]
        rw [dif_pos hL1]
      have hdrop1 : ws.drop (L + 1) =
          ws[L + 1] :: ws.drop (L + 2) :=
        List.drop_eq_getElem_cons (i := L + 1) hL1
      have hvalRest2 : bnVal (ws.drop (L + 1)) =
          ws[L + 1] + 4294967296 * bnVal (ws.drop (L + 2)) := by
        rw [hdrop1]; rfl
      refine ⟨bnVal preL, bnVal (ws.drop (L + 2)), hpreLt, ?_⟩
      rw [hv0, hv1, hvalWs, hbase, hvalRest, hvalRest2]
      have h32 : (4294967296 : Nat) = 2 ^ 32 := by decide
      rw [h32]
      rw [Nat.mul_add, Nat.mul_add]
      have hpow64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
      have hmul : (2 : Nat) ^ 32 * (2 ^ 32 * bnVal (ws.drop (L + 2))) =
          2 ^ 64 * bnVal (ws.drop (L + 2)) := by
        rw [← Nat.mul_assoc, hpow64]
      simp only [hmul, Nat.mul_assoc, Nat.mul_add, Nat.add_mul]
      ac_rfl
    · have hv1 : ws.getD (L + 1) 0 = 0 := by
        rw [td_getD_eq]
        rw [dif_neg hL1]
      refine ⟨bnVal preL, 0, hpreLt, ?_⟩
      rw [hv0, hv1, hvalWs, hbase, hvalRest]
      have hlen : L + 1 = ws.length := by omega
      have hdropEmpty : ws.drop (L + 1) = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [List.length_drop, hlen]
      rw [hdropEmpty]
      have h32 : (4294967296 : Nat) = 2 ^ 32 := by decide
      rw [h32]
      simp [Nat.mul_add, Nat.mul_zero]
  · have hge : ws.length ≤ L := by omega
    refine ⟨bnVal ws, 0, ?_, ?_⟩
    · have hbl := bnVal_lt_pow hw
      rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul] at hbl
      have hpowle : (2 : Nat) ^ (32 * ws.length) ≤ 2 ^ (32 * L) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le hbl hpowle
    have hv0 : ws.getD L 0 = 0 := by
      rw [td_getD_eq]; simp [hL]
    have hv1 : ws.getD (L + 1) 0 = 0 := by
      rw [td_getD_eq]
      have hnot : ¬ (L + 1 < ws.length) := by omega
      rw [dif_neg hnot]
    rw [hv0, hv1]
    simp

def bnBitsComb (ws : List Nat) (L off count : Nat) : Nat :=
  if off + count > 32 ∧ L + 1 < ws.length then
    ws.getD L 0 + ws.getD (L + 1) 0 * 2 ^ 32
  else
    ws.getD L 0

theorem td_drop_high_limb (v0 v1 off count : Nat) (hoc : off + count ≤ 32) :
    ((v0 + v1 * 2 ^ 32) / 2 ^ off) % 2 ^ count =
    (v0 / 2 ^ off) % 2 ^ count := by
  rw [td_div_pow_mod_pow (v0 + v1 * 2 ^ 32) off count,
    td_div_pow_mod_pow v0 off count]
  have hmod : (v0 + v1 * 2 ^ 32) % 2 ^ (off + count) =
      v0 % 2 ^ (off + count) := by
    have hpow : (2 : Nat) ^ 32 =
        2 ^ (off + count) * 2 ^ (32 - (off + count)) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hterm : v1 * 2 ^ 32 =
        2 ^ (off + count) * (v1 * 2 ^ (32 - (off + count))) := by
      rw [hpow]
      ac_rfl
    rw [hterm]
    exact Nat.add_mul_mod_self_left v0 (2 ^ (off + count))
      (v1 * 2 ^ (32 - (off + count)))
  rw [hmod]

theorem td_bnBits_arith {ws : List Nat} {L off count : Nat}
    (hoff : off < 32) (hcount : count ≤ 32)
    (hw : ∀ w ∈ ws, w < 4294967296) :
    (bnBitsComb ws L off count / 2 ^ off) % 2 ^ count =
    (bnVal ws / 2 ^ (32 * L + off)) % 2 ^ count := by
  obtain ⟨pre, Z, hpre, hval⟩ := td_bnVal_split_two (L := L) hw
  have hpc : off + count ≤ 64 := by omega
  rw [hval, td_bnBits_two_limb pre
    (ws.getD L 0 + ws.getD (L + 1) 0 * 2 ^ 32) Z (32 * L) off count hpre hpc]
  unfold bnBitsComb
  by_cases hcond : off + count > 32 ∧ L + 1 < ws.length
  · rw [if_pos hcond]
  · rw [if_neg hcond]
    by_cases hL1 : L + 1 < ws.length
    · have hoc : off + count ≤ 32 := by omega
      exact (td_drop_high_limb (ws.getD L 0) (ws.getD (L + 1) 0) off count hoc).symm
    · have hv1 : ws.getD (L + 1) 0 = 0 := by
        rw [td_getD_eq]
        rw [dif_neg hL1]
      rw [hv1]
      simp

/-- `bnVal ws` bits `[lo, lo+count)`, for `count ≤ 32`. -/
def bnBitsVal (ws : List Nat) (lo count : Nat) : Nat :=
  (bnVal ws / 2 ^ lo) % 2 ^ count

def td_bitsSet3 : Stmt :=
  .set 3 (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))

def td_bitsSet4 : Stmt :=
  .set 4 (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))

def td_bitsInitCond : Expr :=
  .bin .lt (some IntTy.i32) (.var 3) (.load (.int IntTy.i32) (.field (.var 0) 736))

def td_bitsSet5Init : Stmt :=
  .set 5 (.cond td_bitsInitCond
    (.cast IntTy.u64 (.load (.int IntTy.u32)
      (.index (.field (.var 0) 0) (.var 3) 4)))
    (.cast IntTy.u64 (.const (.int IntTy.u32 0))))

def td_bitsCond1 : Expr :=
  .land
    (.bin .gt (some IntTy.i32)
      (.bin .add (some IntTy.i32) (.var 4) (.var 2))
      (.const (.int IntTy.i32 32)))
    (.bin .lt (some IntTy.i32)
      (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
      (.load (.int IntTy.i32) (.field (.var 0) 736)))

def td_bitsSet5Or : Stmt :=
  .set 5 (.cast IntTy.u64 (.bin .bor (some IntTy.u64)
    (.cast IntTy.u64 (.var 5))
    (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
      (.cast IntTy.u64 (.load (.int IntTy.u32)
        (.index (.field (.var 0) 0)
          (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
      (.const (.int IntTy.i32 32))))))

def td_bitsIte1 : Stmt := .ite td_bitsCond1 td_bitsSet5Or .skip

def td_bitsSet5Shr : Stmt :=
  .set 5 (.cast IntTy.u64 (.bin .shr (some IntTy.u64)
    (.cast IntTy.u64 (.var 5)) (.var 4)))

def td_bitsSet5Mask : Stmt :=
  .set 5 (.cast IntTy.u64 (.bin .band (some IntTy.u64)
    (.cast IntTy.u64 (.var 5))
    (.cast IntTy.u64 (.bin .sub (some IntTy.u64)
      (.bin .shl (some IntTy.u64)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
        (.var 2))
      (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))))

def td_bitsIte2 : Stmt :=
  .ite (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 64)))
    td_bitsSet5Mask .skip

theorem td_bn_bits_body_eq :
    Gen.tg3json__bn_bits.body =
      .seq td_bitsSet3 (.seq td_bitsSet4 (.seq td_bitsSet5Init
        (.seq td_bitsIte1 (.seq td_bitsSet5Shr (.seq td_bitsIte2
          (.ret (some (.var 5)))))))) := rfl

theorem td_or_shift32 (a b : Nat) (ha : a < 2 ^ 32) :
    a ||| (b * 2 ^ 32) = a + b * 2 ^ 32 := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := 32) (b := a) (a := b) ha
  rw [Nat.or_comm, Nat.mul_comm b (2 ^ 32), Nat.add_comm a (2 ^ 32 * b)]
  exact h.symm

theorem tg3json__bn_bits_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (lo count : Nat)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i32 lo))
    (h2 : lc 2 = some (.int IntTy.i32 count)) (hAt : BnAt m b o ws)
    (hlo : lo < 2147483648) (hcount : count ≤ 32) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bits.body
        (.ret (some (.int IntTy.u64 (bnBitsVal ws lo count)))) ⟨lc', m, ro⟩ := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hlen_le := hf.1.2.1
  have hlen31 : ws.length < 2147483648 := by
    simp only [bnCapLimbs] at hlen_le; omega
  have hw : ∀ w ∈ ws, w < 4294967296 := by
    intro w hwmem
    obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hwmem
    rw [← hwi]
    exact hf.1.2.2.1 i hi
  let limb := lo / 32
  let off := lo % 32
  have hoff_lt : off < 32 := Nat.mod_lt lo (by decide)
  have hlimb31 : limb < 2147483648 := by
    have := Nat.div_le_self lo 32
    omega
  let v0 := if h : limb < ws.length then ws[limb] else 0
  let v1 := if h : limb + 1 < ws.length then ws[limb + 1] else 0
  have hv0_get : v0 = ws.getD limb 0 := by
    rw [td_getD_eq]
  have hv1_get : v1 = ws.getD (limb + 1) 0 := by
    rw [td_getD_eq]
  have hv0_lt : v0 < 2 ^ 32 := by
    by_cases hL : limb < ws.length
    · have hm : ws[limb] ∈ ws := List.getElem_mem hL
      have := hw _ hm
      simpa [v0, hL] using this
    · have : v0 = 0 := by simp [v0, hL]
      rw [this]; decide
  have hv1_lt : v1 < 2 ^ 32 := by
    by_cases hL : limb + 1 < ws.length
    · have hm : ws[limb + 1] ∈ ws := List.getElem_mem hL
      have := hw _ hm
      simpa [v1, hL] using this
    · have : v1 = 0 := by simp [v1, hL]
      rw [this]; decide
  have hv0_lt64 : v0 < 18446744073709551616 := by
    have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← h2_64]
    exact Nat.lt_of_lt_of_le hv0_lt
      (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 64))
  have hv1_lt64 : v1 < 18446744073709551616 := by
    have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← h2_64]
    exact Nat.lt_of_lt_of_le hv1_lt
      (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 64))
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide

  -- `limb = lo / 32`, `off = lo % 32`
  have hdivE : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 limb) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 1) h1)
      (EvE.const (.int IntTy.i32 32))
      (td_evalBin_div_i32 lo 32 hlo (by decide) (by decide))
    simpa [limb] using h
  let lcA := lc.upd 3 (.int IntTy.i32 limb)
  have hset3 : ExS Gen.prog ⟨lc, m, ro⟩ td_bitsSet3 .normal ⟨lcA, m, ro⟩ := by
    unfold td_bitsSet3
    exact ExS.set hdivE
  have hA0 : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have hA1 : lcA 1 = some (.int IntTy.i32 lo) := by simp [lcA, Locals.upd, h1]
  have hA2 : lcA 2 = some (.int IntTy.i32 count) := by simp [lcA, Locals.upd, h2]
  have hmodeE : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 off) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) (i := 1) hA1)
      (EvE.const (.int IntTy.i32 32))
      (td_evalBin_mod_i32 lo 32 hlo (by decide) (by decide))
    simpa [off] using h
  let lcB := lcA.upd 4 (.int IntTy.i32 off)
  have hset4 : ExS Gen.prog ⟨lcA, m, ro⟩ td_bitsSet4 .normal ⟨lcB, m, ro⟩ := by
    unfold td_bitsSet4
    exact ExS.set hmodeE
  have hB0 : lcB 0 = some (.ptr b o) := by simp [lcB, lcA, Locals.upd, h0]
  have hB1 : lcB 1 = some (.int IntTy.i32 lo) := by simp [lcB, lcA, Locals.upd, h1]
  have hB2 : lcB 2 = some (.int IntTy.i32 count) := by simp [lcB, lcA, Locals.upd, h2]
  have hB3 : lcB 3 = some (.int IntTy.i32 limb) := by simp [lcB, lcA, Locals.upd]
  have hB4 : lcB 4 = some (.int IntTy.i32 off) := by simp [lcB, Locals.upd]

  -- initial limb load with bounds check
  have hlenB : EvE Gen.prog ⟨lcB, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) :=
    evBnLen736 (ro := ro) hB0 hm hf
  have hlimbLtE : EvE Gen.prog ⟨lcB, m, ro⟩ td_bitsInitCond
      (boolVal (limb < ws.length)) := by
    unfold td_bitsInitCond
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcB, m, ro⟩) (i := 3) hB3)
      hlenB (td_evalBin_lt_i32 limb ws.length hlimb31 hlen31)
  have hbase0B : EvE Gen.prog ⟨lcB, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase (ro := ro) hB0 hm hf.1.1
  have hfalseExpr : EvE Gen.prog ⟨lcB, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const (.int IntTy.u32 0)) (td_evalCast_u64_u32' 0 (by decide))
  have hinitCondE : EvE Gen.prog ⟨lcB, m, ro⟩
      (.cond td_bitsInitCond
        (.cast IntTy.u64 (.load (.int IntTy.u32)
          (.index (.field (.var 0) 0) (.var 3) 4)))
        (.cast IntTy.u64 (.const (.int IntTy.u32 0))))
      (.int IntTy.u64 v0) := by
    refine EvE.cond hlimbLtE (truthy_boolVal (decide (limb < ws.length))) ?_
    by_cases hL : limb < ws.length
    · have hbc : decide (limb < ws.length) = true := decide_eq_true hL
      have hload := evBnLimb (ro := ro) hm hf hbase0B
        (EvE.var (p := Gen.prog) (s := ⟨lcB, m, ro⟩) (i := 3) hB3) hL
      have hcast := EvE.cast hload (td_evalCast_u64_u32' (ws[limb]) (by
        have hmw : ws[limb] < 4294967296 := hw _ (List.getElem_mem hL)
        simpa using hmw))
      have hv0pos : v0 = ws[limb] := by simp [v0, hL]
      simpa [hbc, hv0pos] using hcast
    · have hbc : decide (limb < ws.length) = false := decide_eq_false hL
      have hv0zero : v0 = 0 := by simp [v0, hL]
      simpa [hbc, hv0zero] using hfalseExpr
  let lcC := lcB.upd 5 (.int IntTy.u64 v0)
  have hset5Init : ExS Gen.prog ⟨lcB, m, ro⟩ td_bitsSet5Init .normal ⟨lcC, m, ro⟩ := by
    unfold td_bitsSet5Init
    exact ExS.set hinitCondE
  have hC0 : lcC 0 = some (.ptr b o) := by simp [lcC, lcB, lcA, Locals.upd, h0]
  have hC2 : lcC 2 = some (.int IntTy.i32 count) := by simp [lcC, lcB, lcA, Locals.upd, h2]
  have hC3 : lcC 3 = some (.int IntTy.i32 limb) := by simp [lcC, lcB, lcA, Locals.upd]
  have hC4 : lcC 4 = some (.int IntTy.i32 off) := by simp [lcC, lcB, Locals.upd]
  have hC5 : lcC 5 = some (.int IntTy.u64 v0) := by simp [lcC, Locals.upd]

  -- first `if`: combine limb `limb+1`
  have hsumE : EvE Gen.prog ⟨lcC, m, ro⟩
      (.bin .add (some IntTy.i32) (.var 4) (.var 2)) (.int IntTy.i32 (off + count)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 4) hC4)
      (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 2) hC2)
      (td_evalBin_add_i32 off count (by omega) (by omega) (by omega))
  have hsum31 : off + count < 2147483648 := by omega
  have hgtE : EvE Gen.prog ⟨lcC, m, ro⟩
      (.bin .gt (some IntTy.i32)
        (.bin .add (some IntTy.i32) (.var 4) (.var 2))
        (.const (.int IntTy.i32 32)))
      (boolVal (off + count > 32)) :=
    EvE.bin hsumE (EvE.const (.int IntTy.i32 32))
      (td_evalBin_gt_i32 (off + count) 32 hsum31 (by decide))
  have hlimbOneE : EvE Gen.prog ⟨lcC, m, ro⟩
      (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (limb + 1)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 3) hC3)
      (EvE.const (.int IntTy.i32 1))
      (td_evalBin_add_i32 limb 1 hlimb31 (by decide) (by omega))
  have hlenC : EvE Gen.prog ⟨lcC, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) :=
    evBnLen736 (ro := ro) hC0 hm hf
  have hnextE : EvE Gen.prog ⟨lcC, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
        (.load (.int IntTy.i32) (.field (.var 0) 736)))
      (boolVal (limb + 1 < ws.length)) :=
    EvE.bin hlimbOneE hlenC
      (td_evalBin_lt_i32 (limb + 1) ws.length (by omega) hlen31)
  have hcond1E : EvE Gen.prog ⟨lcC, m, ro⟩ td_bitsCond1
      (boolVal (off + count > 32 ∧ limb + 1 < ws.length)) := by
    unfold td_bitsCond1
    by_cases hgt : off + count > 32
    · have hgtT : EvE Gen.prog ⟨lcC, m, ro⟩
          (.bin .gt (some IntTy.i32)
            (.bin .add (some IntTy.i32) (.var 4) (.var 2))
            (.const (.int IntTy.i32 32))) (boolVal true) := by
        simpa [hgt] using hgtE
      by_cases hnext : limb + 1 < ws.length
      · have hnextT : EvE Gen.prog ⟨lcC, m, ro⟩
            (.bin .lt (some IntTy.i32)
              (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
              (.load (.int IntTy.i32) (.field (.var 0) 736))) (boolVal true) := by
          simpa [hnext] using hnextE
        have h := EvE.land_true hgtT (truthy_boolVal true) hnextT (truthy_boolVal true)
        simpa [hgt, hnext] using h
      · have hnextF : EvE Gen.prog ⟨lcC, m, ro⟩
            (.bin .lt (some IntTy.i32)
              (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
              (.load (.int IntTy.i32) (.field (.var 0) 736))) (boolVal false) := by
          simpa [hnext] using hnextE
        have h := EvE.land_true hgtT (truthy_boolVal true) hnextF (truthy_boolVal false)
        simpa [hgt, hnext] using h
    · have hgtF : EvE Gen.prog ⟨lcC, m, ro⟩
          (.bin .gt (some IntTy.i32)
            (.bin .add (some IntTy.i32) (.var 4) (.var 2))
            (.const (.int IntTy.i32 32))) (boolVal false) := by
        simpa [hgt] using hgtE
      have h := EvE.land_false (b := .bin .lt (some IntTy.i32)
        (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
        (.load (.int IntTy.i32) (.field (.var 0) 736)))
        hgtF (truthy_boolVal false)
      simpa [hgt] using h

  let vComb := if off + count > 32 ∧ limb + 1 < ws.length then
      v0 + v1 * 2 ^ 32 else v0
  have hv1mul_lt : v1 * 2 ^ 32 < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hv1_lt (by decide : 0 < (2 : Nat) ^ 32)
    have hpow : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
    rw [hpow] at this
    exact this
  have hvComb_lt : vComb < 18446744073709551616 := by
    have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← h2_64]
    unfold vComb
    split
    · have h0_32 : v0 < 2 ^ 32 := hv0_lt
      omega
    · have h0_64 : v0 < 2 ^ 64 := by
        have := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (by decide : 32 < 64)
        omega
      exact h0_64

  -- set `v` to the combined value if requested
  have hset5Or_under : off + count > 32 → limb + 1 < ws.length →
      ExS Gen.prog ⟨lcC, m, ro⟩ td_bitsSet5Or .normal
        ⟨lcC.upd 5 (.int IntTy.u64 (v0 + v1 * 2 ^ 32)), m, ro⟩ := by
    intro hgt hnext
    have hv1pos : v1 = ws[limb + 1] := by simp [v1, hnext]
    have hbaseC : EvE Gen.prog ⟨lcC, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
      evBnBase (ro := ro) hC0 hm hf.1.1
    have hload1 := evBnLimb (ro := ro) hm hf hbaseC hlimbOneE hnext
    have hv1lt32 : ws[limb + 1] < 4294967296 := hw _ (List.getElem_mem hnext)
    have hcast1 : EvE Gen.prog ⟨lcC, m, ro⟩
        (.cast IntTy.u64 (.load (.int IntTy.u32)
          (.index (.field (.var 0) 0)
            (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
        (.int IntTy.u64 v1) := by
      have h := EvE.cast hload1
        (td_evalCast_u64_u32' (ws[limb + 1]) (by simpa using hv1lt32))
      simpa [hv1pos] using h
    have hshlBase : EvE Gen.prog ⟨lcC, m, ro⟩
        (.cast IntTy.u64 (.var 5)) (.int IntTy.u64 v0) :=
      EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 5) hC5)
        (td_evalCast_u64_u64' v0 hv0_lt64)
    have hshlBin : EvE Gen.prog ⟨lcC, m, ro⟩
        (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.load (.int IntTy.u32)
            (.index (.field (.var 0) 0)
              (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
          (.const (.int IntTy.i32 32)))
        (.int IntTy.u64 (v1 * 2 ^ 32)) := by
      have hbin := EvE.bin hcast1 (EvE.const (.int IntTy.i32 32))
        (td_evalBin_shl_u64 v1 32 hv1_lt64 (by decide))
      have hmod : v1 * 2 ^ 32 % 18446744073709551616 = v1 * 2 ^ 32 :=
        Nat.mod_eq_of_lt hv1mul_lt
      simpa [hmod] using hbin
    have hshlCast : EvE Gen.prog ⟨lcC, m, ro⟩
        (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.load (.int IntTy.u32)
            (.index (.field (.var 0) 0)
              (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
          (.const (.int IntTy.i32 32))))
        (.int IntTy.u64 (v1 * 2 ^ 32)) :=
      EvE.cast hshlBin (td_evalCast_u64_u64' (v1 * 2 ^ 32) (by
        have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        rw [← h2_64]; exact hv1mul_lt))
    have hborBin : EvE Gen.prog ⟨lcC, m, ro⟩
        (.bin .bor (some IntTy.u64)
          (.cast IntTy.u64 (.var 5))
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.load (.int IntTy.u32)
              (.index (.field (.var 0) 0)
                (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
            (.const (.int IntTy.i32 32)))))
        (.int IntTy.u64 (v0 ||| (v1 * 2 ^ 32))) :=
      EvE.bin hshlBase hshlCast
        (td_evalBin_bor_u64 v0 (v1 * 2 ^ 32) hv0_lt64
          (by have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
              rw [← h2_64]; exact hv1mul_lt))
    have horEq := td_or_shift32 v0 v1 (by simpa using hv0_lt)
    have hborCast : EvE Gen.prog ⟨lcC, m, ro⟩
        (.cast IntTy.u64 (.bin .bor (some IntTy.u64)
          (.cast IntTy.u64 (.var 5))
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.load (.int IntTy.u32)
              (.index (.field (.var 0) 0)
                (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))) 4)))
            (.const (.int IntTy.i32 32))))))
        (.int IntTy.u64 (v0 + v1 * 2 ^ 32)) := by
      have hc := EvE.cast hborBin (td_evalCast_u64_u64' (v0 ||| (v1 * 2 ^ 32)) (by
        have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        rw [← h2_64]
        have h0_64 : v0 < 2 ^ 64 := by
          have := Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (by decide : 32 < 64)
          omega
        exact Nat.or_lt_two_pow h0_64 (by simpa using hv1mul_lt)))
      rw [horEq] at hc
      exact hc
    unfold td_bitsSet5Or
    exact ExS.set hborCast

  let lcD := lcC.upd 5 (.int IntTy.u64 vComb)
  have hite1 : ExS Gen.prog ⟨lcC, m, ro⟩ td_bitsIte1 .normal ⟨lcD, m, ro⟩ := by
    unfold td_bitsIte1
    by_cases hcond : off + count > 32 ∧ limb + 1 < ws.length
    · have hcondT : EvE Gen.prog ⟨lcC, m, ro⟩ td_bitsCond1 (boolVal true) := by
        simpa [hcond] using hcond1E
      have hvCombEq : vComb = v0 + v1 * 2 ^ 32 := by simp [vComb, hcond]
      have hsetOr := hset5Or_under hcond.1 hcond.2
      have hsetOrD : ExS Gen.prog ⟨lcC, m, ro⟩ td_bitsSet5Or .normal
          ⟨lcD, m, ro⟩ := by
        simpa [← hvCombEq, lcD] using hsetOr
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
        (by simpa using hsetOrD)
    · have hcondF : EvE Gen.prog ⟨lcC, m, ro⟩ td_bitsCond1 (boolVal false) := by
        simpa [hcond] using hcond1E
      have hvCombEq : vComb = v0 := by simp [vComb, hcond]
      have hlcEq : lcD = lcC := by
        funext j
        by_cases hj : j = 5
        · subst j; simp [lcD, hvCombEq, hC5]
        · simp [lcD, Locals.upd, hj]
      have hskip : ExS Gen.prog ⟨lcC, m, ro⟩ .skip .normal ⟨lcC, m, ro⟩ := ExS.skip
      have hskip' : ExS Gen.prog ⟨lcC, m, ro⟩ .skip .normal ⟨lcD, m, ro⟩ := by
        simpa [hlcEq] using hskip
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false)
        (by simpa using hskip')

  have hD0 : lcD 0 = some (.ptr b o) := by
    simp [lcD, lcC, lcB, lcA, Locals.upd, h0]
  have hD2 : lcD 2 = some (.int IntTy.i32 count) := by
    simp [lcD, lcC, lcB, lcA, Locals.upd, h2]
  have hD4 : lcD 4 = some (.int IntTy.i32 off) := by
    simp [lcD, lcC, lcB, Locals.upd]
  have hD5 : lcD 5 = some (.int IntTy.u64 vComb) := by simp [lcD, Locals.upd]

  -- shift right by `off`
  have hshrCast : EvE Gen.prog ⟨lcD, m, ro⟩
      (.cast IntTy.u64 (.var 5)) (.int IntTy.u64 vComb) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 5) hD5)
      (td_evalCast_u64_u64' vComb hvComb_lt)
  have hshrBin : EvE Gen.prog ⟨lcD, m, ro⟩
      (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 5)) (.var 4))
      (.int IntTy.u64 (vComb / 2 ^ off)) :=
    EvE.bin hshrCast (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 4) hD4)
      (td_evalBin_shr_u64 vComb off hvComb_lt (by omega))
  have hshrDivLt : vComb / 2 ^ off < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self vComb _) hvComb_lt
  have hshrCastOut : EvE Gen.prog ⟨lcD, m, ro⟩
      (.cast IntTy.u64 (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 5)) (.var 4)))
      (.int IntTy.u64 (vComb / 2 ^ off)) :=
    EvE.cast hshrBin (td_evalCast_u64_u64' (vComb / 2 ^ off) hshrDivLt)
  let lcE := lcD.upd 5 (.int IntTy.u64 (vComb / 2 ^ off))
  have hset5Shr : ExS Gen.prog ⟨lcD, m, ro⟩ td_bitsSet5Shr .normal ⟨lcE, m, ro⟩ := by
    unfold td_bitsSet5Shr
    exact ExS.set hshrCastOut
  have hE0 : lcE 0 = some (.ptr b o) := by
    simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
  have hE2 : lcE 2 = some (.int IntTy.i32 count) := by
    simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h2]
  have hE5 : lcE 5 = some (.int IntTy.u64 (vComb / 2 ^ off)) := by
    simp [lcE, Locals.upd]

  -- mask to `count` bits
  have hcount31 : count < 2147483648 := by omega
  have hcount64 : count < 64 := by omega
  have hc2E : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 64)))
      (boolVal (count < 64)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 2) hE2)
      (EvE.const (.int IntTy.i32 64))
      (td_evalBin_lt_i32 count 64 hcount31 (by decide))
  have hc2T : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 64)))
      (boolVal true) := by simpa [hcount64] using hc2E
  have hpowLt64 : (2 : Nat) ^ count < 18446744073709551616 := by
    have h2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← h2_64]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) hcount64
  have hconstOne : EvE Gen.prog ⟨lcE, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const (.int IntTy.i32 1)) (td_evalCast_u64_i32 1 (by decide))
  have hshlMask : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .shl (some IntTy.u64)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 2))
      (.int IntTy.u64 (2 ^ count)) := by
    have hb := EvE.bin hconstOne (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 2) hE2)
      (td_evalBin_shl_u64 1 count (by decide) hcount64)
    rw [Nat.one_mul, Nat.mod_eq_of_lt hpowLt64] at hb
    exact hb
  have hconstU32One : EvE Gen.prog ⟨lcE, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const (.int IntTy.u32 1)) (td_evalCast_u64_u32' 1 (by decide))
  have hsubMask : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .sub (some IntTy.u64)
        (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 2))
        (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (.int IntTy.u64 (2 ^ count - 1)) := by
    have hb := EvE.bin hshlMask hconstU32One
      (evalBin_sub_u64 (2 ^ count) 1 hpowLt64 (by decide))
    have h1le : 1 ≤ 2 ^ count := Nat.one_le_pow count 2 (by decide)
    simpa [h1le] using hb
  have hsubMaskLt : 2 ^ count - 1 < 18446744073709551616 := by omega
  have hsubMaskCast : EvE Gen.prog ⟨lcE, m, ro⟩
      (.cast IntTy.u64 (.bin .sub (some IntTy.u64)
        (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 2))
        (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))
      (.int IntTy.u64 (2 ^ count - 1)) :=
    EvE.cast hsubMask (td_evalCast_u64_u64' (2 ^ count - 1) hsubMaskLt)
  have hE5cast : EvE Gen.prog ⟨lcE, m, ro⟩
      (.cast IntTy.u64 (.var 5)) (.int IntTy.u64 (vComb / 2 ^ off)) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 5) hE5)
      (td_evalCast_u64_u64' (vComb / 2 ^ off) hshrDivLt)
  have hbandMask : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .band (some IntTy.u64)
        (.cast IntTy.u64 (.var 5))
        (.cast IntTy.u64 (.bin .sub (some IntTy.u64)
          (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 2))
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))))))
      (.int IntTy.u64 ((vComb / 2 ^ off) % 2 ^ count)) := by
    have hb := EvE.bin hE5cast hsubMaskCast
      (td_evalBin_band_u64 (vComb / 2 ^ off) (2 ^ count - 1)
        hshrDivLt hsubMaskLt)
    have hmod := Nat.and_two_pow_sub_one_eq_mod (vComb / 2 ^ off) count
    simpa [hmod] using hb
  have hbandLt : (vComb / 2 ^ off) % 2 ^ count < 18446744073709551616 := by
    have hlt : (vComb / 2 ^ off) % 2 ^ count < 2 ^ count :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    omega
  have hbandCast : EvE Gen.prog ⟨lcE, m, ro⟩
      (.cast IntTy.u64 (.bin .band (some IntTy.u64)
        (.cast IntTy.u64 (.var 5))
        (.cast IntTy.u64 (.bin .sub (some IntTy.u64)
          (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 2))
          (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))))
      (.int IntTy.u64 ((vComb / 2 ^ off) % 2 ^ count)) :=
    EvE.cast hbandMask
      (td_evalCast_u64_u64' ((vComb / 2 ^ off) % 2 ^ count) hbandLt)
  let lcF := lcE.upd 5 (.int IntTy.u64 ((vComb / 2 ^ off) % 2 ^ count))
  have hset5Mask : ExS Gen.prog ⟨lcE, m, ro⟩ td_bitsSet5Mask .normal ⟨lcF, m, ro⟩ := by
    unfold td_bitsSet5Mask
    exact ExS.set hbandCast
  have hite2 : ExS Gen.prog ⟨lcE, m, ro⟩ td_bitsIte2 .normal ⟨lcF, m, ro⟩ := by
    unfold td_bitsIte2
    exact ExS.ite (bc := true) hc2T (truthy_boolVal true) (by
      simpa using hset5Mask)
  have hF5 : lcF 5 = some (.int IntTy.u64 ((vComb / 2 ^ off) % 2 ^ count)) := by
    simp [lcF, Locals.upd]

  -- relate the computed value to `bnVal ws`
  have hLoff : 32 * limb + off = lo := by
    have := Nat.div_add_mod lo 32
    simpa [limb, off] using this
  have hvComb_bits : vComb = bnBitsComb ws limb off count := by
    simp [vComb, bnBitsComb, hv0_get, hv1_get]
  have hbitsEq : (vComb / 2 ^ off) % 2 ^ count = bnBitsVal ws lo count := by
    unfold bnBitsVal
    rw [hvComb_bits, td_bnBits_arith (L := limb) (off := off) (count := count)
      hoff_lt hcount hw, hLoff]
  have hF5' : lcF 5 = some (.int IntTy.u64 (bnBitsVal ws lo count)) := by
    rw [hbitsEq] at hF5
    exact hF5
  have hret : ExS Gen.prog ⟨lcF, m, ro⟩ (.ret (some (.var 5)))
      (.ret (some (.int IntTy.u64 (bnBitsVal ws lo count)))) ⟨lcF, m, ro⟩ :=
    ExS.ret (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 5) hF5')
  have hchain : ExS Gen.prog ⟨lc, m, ro⟩
      (.seq td_bitsSet3 (.seq td_bitsSet4 (.seq td_bitsSet5Init
        (.seq td_bitsIte1 (.seq td_bitsSet5Shr (.seq td_bitsIte2
          (.ret (some (.var 5)))))))))
      (.ret (some (.int IntTy.u64 (bnBitsVal ws lo count)))) ⟨lcF, m, ro⟩ :=
    ExS.seq hset3 (ExS.seq hset4 (ExS.seq hset5Init
      (ExS.seq hite1 (ExS.seq hset5Shr (ExS.seq hite2 hret)))))
  exact ⟨lcF, by rw [td_bn_bits_body_eq]; exact hchain⟩

theorem bnVal_lt_pow_bitlen {ws : List Nat}
    (hw : ∀ w ∈ ws, w < 4294967296) :
    bnVal ws < 2 ^ bnBitLen ws := by
  by_cases hne : ws = []
  · subst hne; simp [bnVal, bnBitLen]
  · let w := ws.getLast hne
    let init := ws.dropLast
    have hconcat : init ++ [w] = ws := List.dropLast_concat_getLast hne
    have hval : bnVal ws = bnVal init + 4294967296 ^ init.length * w := by
      have h := congrArg bnVal hconcat.symm
      rw [bnVal_single] at h
      exact h
    have hinitW : ∀ x ∈ init, x < 4294967296 := by
      intro x hx
      exact hw x (by rw [← hconcat]; exact List.mem_append_left _ hx)
    have hinitLt : bnVal init < 4294967296 ^ init.length := bnVal_lt_pow hinitW
    have hB : 4294967296 = 2 ^ 32 := by decide
    have hpowB : 4294967296 ^ init.length = 2 ^ (32 * init.length) := by
      rw [hB, ← Nat.pow_mul]
    have hwle : w + 1 ≤ 2 ^ wordBitLen w := by
      unfold wordBitLen
      by_cases hw0 : w = 0
      · simp [hw0]
      · rw [if_neg hw0]
        exact Nat.succ_le_of_lt ((Nat.log2_eq_iff hw0).mp rfl).2
    have h1 : bnVal init + 4294967296 ^ init.length * w <
        4294967296 ^ init.length + 4294967296 ^ init.length * w :=
      Nat.add_lt_add_right hinitLt _
    have h2 : 4294967296 ^ init.length + 4294967296 ^ init.length * w =
        4294967296 ^ init.length * (w + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : 4294967296 ^ init.length * (w + 1) ≤
        4294967296 ^ init.length * 2 ^ wordBitLen w :=
      Nat.mul_le_mul_left _ hwle
    have h4 : 4294967296 ^ init.length * 2 ^ wordBitLen w =
        2 ^ (32 * init.length + wordBitLen w) := by
      rw [hpowB, ← Nat.pow_add]
    have hbl : bnBitLen ws = 32 * init.length + wordBitLen w := by
      unfold bnBitLen
      rw [List.getLast?_eq_getLast hne]
      simp only
      have hlen : init.length = ws.length - 1 := List.length_dropLast
      rw [← hlen]
      rw [Nat.mul_comm (init.length) 32]
    rw [hbl]
    have hlt : bnVal init + 4294967296 ^ init.length * w <
        2 ^ (32 * init.length + wordBitLen w) := by
      rw [h2] at h1
      have h := Nat.lt_of_lt_of_le h1 h3
      rw [h4] at h
      exact h
    rw [hval]
    exact hlt

theorem td_u64BitLen_pow_le {d : Nat} (hd : 0 < d) :
    2 ^ (u64BitLen d - 1) ≤ d := by
  have hne : d ≠ 0 := Nat.ne_of_gt hd
  unfold u64BitLen
  rw [if_neg hne]
  have hl := (Nat.log2_eq_iff hne).mp rfl
  have heq : Nat.log2 d + 1 - 1 = Nat.log2 d := by omega
  rw [heq]; exact hl.1

theorem td_u64BitLen_lt_pow {d : Nat} (hd : 0 < d) :
    d < 2 ^ u64BitLen d := by
  have hne : d ≠ 0 := Nat.ne_of_gt hd
  unfold u64BitLen
  rw [if_neg hne]
  exact ((Nat.log2_eq_iff hne).mp rfl).2

theorem td_u64BitLen_le_63 {d : Nat} (hd : 0 < d)
    (hlt : d < 9223372036854775808) :
    u64BitLen d ≤ 63 := by
  have hne : d ≠ 0 := Nat.ne_of_gt hd
  have h2_63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  have hlt63 : d < 2 ^ 63 := by rw [h2_63]; exact hlt
  have hlog := (Nat.log2_lt hne).mpr hlt63
  unfold u64BitLen
  rw [if_neg hne]; omega

theorem td_evalBin_mod_u64_small (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) (hb0 : b ≠ 0) :
    evalBin .mod (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a % b)) := by
  have hmodlt : a % b < 18446744073709551616 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) (Nat.le_of_lt hb)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, hb0,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hmodlt]

end GlTF.C.Proofs
