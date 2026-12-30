/-
  T4: fixed-width decimal-to-binary64 rounding (`tg3json__f64_round`, fid 99).

  This file proves the rounding stage of `tg3json__parse_f64_c`: given a
  scratch state satisfying `ScanOf`, it builds the truncated 800-digit
  significand in bignum form, computes its binary exponent, divides and
  rounds with the sticky flag, and writes the IEEE-754 binary64 bits at
  `bits_out` (the scratch `exp_mag` field in the wrapper contract).
-/
import GlTF.C.Proofs.T4F64Scan
import GlTF.C.Proofs.T4Bignum
import GlTF.C.Proofs.T4BignumShlCore
import GlTF.C.Proofs.T4BignumShl
import GlTF.C.Proofs.T4BignumDivRem
import GlTF.C.Proofs.T4BignumRound

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 6000

/-! ## IEEE-754 bit encoding -/

/-- The 64-bit IEEE-754 binary64 pattern of a finite `Binary64`. -/
def b64Bits (x : Binary64) : Nat :=
  (if x.sign then 2 ^ 63 else 0) + x.exp * 2 ^ 52 + x.mant

theorem b64Bits_of_zero (sign : Bool) :
    b64Bits ⟨sign, 0, 0⟩ = if sign then 2 ^ 63 else 0 := by
  simp [b64Bits]

theorem b64Bits_sign_false_mant (E mant : Nat) :
    b64Bits ⟨false, E, mant⟩ = E * 2 ^ 52 + mant := by
  simp [b64Bits]

theorem b64Bits_sign_true_mant (E mant : Nat) :
    b64Bits ⟨true, E, mant⟩ = 2 ^ 63 + E * 2 ^ 52 + mant := by
  simp [b64Bits]

theorem b64Bits_lt {x : Binary64} (hx : x.Finite) : b64Bits x < 2 ^ 64 := by
  unfold Binary64.Finite at hx
  unfold b64Bits
  have h1 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  have h2 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have h3 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  split <;> omega

/-! ## Small rational order helpers -/

theorem rat_sub_neg_iff_lt (a b : Rat) : a - b < 0 ↔ a < b := by
  constructor
  · intro h
    have h' := (Rat.add_lt_add_right (a := a - b) (b := 0) (c := b)).mpr h
    rw [Rat.sub_add_cancel, Rat.zero_add] at h'
    exact h'
  · intro h
    have h' := (Rat.add_lt_add_right (a := a) (b := b) (c := -b)).mpr h
    rw [Rat.sub_eq_add_neg]
    rwa [Rat.add_neg_cancel] at h'

theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by
  have hneg : a - b < 0 := (rat_sub_neg_iff_lt a b).mpr h
  have hpos : 0 < -(a - b) := neg_pos_of_neg hneg
  rwa [Rat.neg_sub] at hpos

theorem rat_sub_lt_sub_left {a b q : Rat} (hab : a < b) (hbq : b < q) :
    q - b < q - a := by
  have hba : 0 < b - a := rat_sub_pos_of_lt hab
  have hsum : (q - b) + (b - a) = q - a := rat_sub_add_sub q b a
  have hlt : q - b < (q - b) + (b - a) := by
    have := (Rat.add_lt_add_left (c := q - b) (a := 0) (b := b - a)).mpr hba
    rwa [Rat.add_zero] at this
  rwa [hsum] at hlt

theorem rat_sub_lt_sub_left_le {a b q : Rat} (hab : a < b) (hbq : b ≤ q) :
    q - b < q - a := by
  by_cases heq : b = q
  · rw [heq] at hab ⊢
    have h0 : q - q = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    have hpos : 0 < q - a := rat_sub_pos_of_lt hab
    rw [h0]
    exact hpos
  · have hlt : b < q := Rat.lt_of_le_of_ne hbq heq
    exact rat_sub_lt_sub_left hab hlt

theorem rat_eq_of_sub_eq_sub {a b q : Rat} (h : a - q = b - q) : a = b := by
  have h' := congrArg (fun z => z + q) h
  rwa [Rat.sub_add_cancel, Rat.sub_add_cancel] at h'

theorem rat_eq_of_sub_eq_sub_left {a b q : Rat} (h : q - a = q - b) : a = b := by
  have h' : -(q - a) = -(q - b) := congrArg Neg.neg h
  rw [Rat.neg_sub, Rat.neg_sub] at h'
  exact rat_eq_of_sub_eq_sub h'

theorem absRat_sub_eq_between {a q b : Rat} (hab : a < b)
    (heq : absRat (q - a) = absRat (q - b)) :
    a < q ∧ q < b ∧ q - a = b - q := by
  have hqa : ¬ q < a := by
    intro hlt
    have h1 : q - a < 0 := (rat_sub_neg_iff_lt q a).mpr hlt
    have h2 : q - b < 0 := (rat_sub_neg_iff_lt q b).mpr (rat_lt_trans hlt hab)
    have hA : absRat (q - a) = a - q := by
      unfold absRat; rw [if_pos h1, Rat.neg_sub]
    have hB : absRat (q - b) = b - q := by
      unfold absRat; rw [if_pos h2, Rat.neg_sub]
    rw [hA, hB] at heq
    have hab' := rat_eq_of_sub_eq_sub heq
    exact (Rat.ne_of_lt hab) hab'
  have hqb : ¬ b < q := by
    intro hlt
    have h1 : 0 < q - a := rat_sub_pos_of_lt (rat_lt_trans hab hlt)
    have h2 : 0 < q - b := rat_sub_pos_of_lt hlt
    have hA : absRat (q - a) = q - a := absRat_of_nonneg (Rat.le_of_lt h1)
    have hB : absRat (q - b) = q - b := absRat_of_nonneg (Rat.le_of_lt h2)
    rw [hA, hB] at heq
    have hab' := rat_eq_of_sub_eq_sub_left heq
    exact (Rat.ne_of_lt hab) hab'
  have hqa_le : a ≤ q := Rat.not_lt.mp hqa
  have hqb_le : q ≤ b := Rat.not_lt.mp hqb
  have haq : a < q := by
    by_cases h : a = q
    · have hqa0 : q - a = 0 := by
        rw [← h, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
      have hA : absRat (q - a) = 0 := by rw [hqa0, absRat_zero]
      have hnb : q < b := by rw [← h]; exact hab
      have hneg : q - b < 0 := (rat_sub_neg_iff_lt q b).mpr hnb
      have hB : absRat (q - b) = b - q := by
        unfold absRat; rw [if_pos hneg, Rat.neg_sub]
      have hpos : 0 < b - q := rat_sub_pos_of_lt hnb
      rw [hA, hB] at heq
      exact False.elim ((Rat.ne_of_lt hpos) heq)
    · exact Rat.lt_of_le_of_ne hqa_le h
  have hqb' : q < b := by
    by_cases h : q = b
    · have hqb0 : q - b = 0 := by
        rw [h, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
      have hB : absRat (q - b) = 0 := by rw [hqb0, absRat_zero]
      have hqa_lt : a < q := by rw [h]; exact hab
      have hpos : 0 < q - a := rat_sub_pos_of_lt hqa_lt
      have hA : absRat (q - a) = q - a := absRat_of_nonneg (Rat.le_of_lt hpos)
      rw [hA, hB] at heq
      exact False.elim ((Rat.ne_of_lt hpos) heq.symm)
    · exact Rat.lt_of_le_of_ne hqb_le h
  have hA : absRat (q - a) = q - a :=
    absRat_of_nonneg (Rat.le_of_lt (rat_sub_pos_of_lt haq))
  have hneg : q - b < 0 := (rat_sub_neg_iff_lt q b).mpr hqb'
  have hB : absRat (q - b) = b - q := by
    unfold absRat; rw [if_pos hneg, Rat.neg_sub]
  rw [hA, hB] at heq
  exact ⟨haq, hqb', heq⟩

theorem absRat_sub_lt_of_between {a c b q : Rat}
    (hac : a < c) (hcb : c < b)
    (hmid : q - a = b - q)
    (hqa : a < q) :
    absRat (q - c) < absRat (q - a) := by
  have hA : absRat (q - a) = q - a :=
    absRat_of_nonneg (Rat.le_of_lt (rat_sub_pos_of_lt hqa))
  by_cases hcq : q < c
  · have hneg : q - c < 0 := (rat_sub_neg_iff_lt q c).mpr hcq
    have hC : absRat (q - c) = c - q := by
      unfold absRat; rw [if_pos hneg, Rat.neg_sub]
    rw [hC, hA]
    have hlt : c - q < b - q := rat_sub_lt_sub_right hcb
    rw [← hmid] at hlt
    exact hlt
  · have hle : c ≤ q := Rat.not_lt.mp hcq
    have hC : absRat (q - c) = q - c := by
      apply absRat_of_nonneg
      by_cases heq : c = q
      · rw [heq]; rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]; exact Rat.le_refl
      · exact Rat.le_of_lt (rat_sub_pos_of_lt (Rat.lt_of_le_of_ne hle heq))
    rw [hC, hA]
    exact rat_sub_lt_sub_left_le hac hle

/-! ## Uniqueness of nearest-even finite values (nonnegative) -/

theorem not_posKey_lt_of_isRNE {q : Rat} (hq : 0 < q) {u v : Binary64}
    (hu : IsRNE q u) (hv : IsRNE q v)
    (hsu : u.sign = false) (hsv : v.sign = false)
    (hlt : u.posKey < v.posKey) : False := by
  have hfu : u.Finite := hu.1
  have hfv : v.Finite := hv.1
  have huv : u.toRat < v.toRat :=
    (posKey_val_lt_iff hfu hfv hsu hsv).mp hlt
  have hnearu := hu.2.1 v hfv
  have hnearv := hv.2.1 u hfu
  have hdist : absRat (q - u.toRat) = absRat (q - v.toRat) :=
    Rat.le_antisymm hnearu hnearv
  obtain ⟨haq, hqb, hmid⟩ := absRat_sub_eq_between huv hdist
  by_cases hadj : v.posKey = u.posKey + 1
  · have hparu : u.mant % 2 = 0 := by
      have hne : v.toRat ≠ u.toRat := by
        intro heq
        exact (Rat.ne_of_lt huv) heq.symm
      rcases hu.2.2 v hfv hdist.symm with hval | heven
      · exact absurd hval hne
      · exact heven
    have hparv : v.mant % 2 = 0 := by
      have hne : u.toRat ≠ v.toRat := Rat.ne_of_lt huv
      rcases hv.2.2 u hfu hdist with hval | heven
      · exact absurd hval hne
      · exact heven
    rcases adjacent_cases hfu hfv hsu hsv hadj with ⟨_, hmant, _⟩ | ⟨_, hmant, hmx⟩
    · rw [hmant] at hparv
      omega
    · rw [hmx] at hparu
      have hodd : (2 ^ 52 - 1) % 2 = 1 := by decide
      omega
  · have hgt : u.posKey + 1 < v.posKey := by omega
    let zk := u.posKey + 1
    let z : Binary64 := Binary64.posOfKey zk
    have hzfin : z.Finite := by
      apply posOfKey_finite
      have hb := posKey_lt_bound hfv
      omega
    have hzsign : z.sign = false := rfl
    have hzkey : z.posKey = zk := posKey_posOfKey zk
    have huz : u.toRat < z.toRat :=
      (posKey_val_lt_iff hfu hzfin hsu hzsign).mp (by omega)
    have hzv : z.toRat < v.toRat := by
      apply (posKey_val_lt_iff hzfin hfv hzsign hsv).mp
      rw [hzkey]
      exact hgt
    have hcloser := absRat_sub_lt_of_between huz hzv hmid haq
    have hge := hu.2.1 z hzfin
    exact (Rat.not_lt.mpr hge) hcloser

theorem isRNE_unique_nonneg {q : Rat} (hq : 0 < q) {x y : Binary64}
    (hx : IsRNE q x) (hy : IsRNE q y)
    (hsx : x.sign = false) (hsy : y.sign = false) : x = y := by
  have hfx : x.Finite := hx.1
  have hfy : y.Finite := hy.1
  by_cases hk : x.posKey = y.posKey
  · have hxeq := posOfKey_posKey hfx hsx
    have hyeq := posOfKey_posKey hfy hsy
    have h := congrArg Binary64.posOfKey hk
    rw [hxeq, hyeq] at h
    exact h
  · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · exact False.elim (not_posKey_lt_of_isRNE hq hx hy hsx hsy hlt)
    · exact False.elim (not_posKey_lt_of_isRNE hq hy hx hsy hsx hgt)

theorem isRNE_unique_neg {q : Rat} (hq : q < 0) {x y : Binary64}
    (hx : IsRNE q x) (hy : IsRNE q y)
    (hsx : x.sign = true) (hsy : y.sign = true) : x = y := by
  have hpos : 0 < -q := neg_pos_of_neg hq
  have hx' : IsRNE (-q) ⟨!x.sign, x.exp, x.mant⟩ := IsRNE_neg hx
  have hy' : IsRNE (-q) ⟨!y.sign, y.exp, y.mant⟩ := IsRNE_neg hy
  have hsx' : (!x.sign) = false := by rw [hsx]; rfl
  have hsy' : (!y.sign) = false := by rw [hsy]; rfl
  have h := isRNE_unique_nonneg hpos hx' hy' hsx' hsy'
  cases x with | mk sx ex mx =>
  cases y with | mk sy ey my =>
  simp only at hsx hsy
  rw [hsx] at h ⊢
  rw [hsy] at h ⊢
  simp only [Bool.not_true] at h
  injection h with _ hex hm
  subst hex; subst hm; rfl

theorem roundsTo_unique_pos {q : Rat} (hq : 0 < q) {x y : Binary64}
    (hx : RoundsTo q (some x)) (hy : RoundsTo q (some y))
    (hsx : x.sign = false) (hsy : y.sign = false) : x = y :=
  isRNE_unique_nonneg hq hx.1 hy.1 hsx hsy

theorem roundsTo_unique_neg {q : Rat} (hq : q < 0) {x y : Binary64}
    (hx : RoundsTo q (some x)) (hy : RoundsTo q (some y))
    (hsx : x.sign = true) (hsy : y.sign = true) : x = y :=
  isRNE_unique_neg hq hx.1 hy.1 hsx hsy

theorem roundToBinary64_sign_pos {q : Rat} (hq : 0 < q) {x : Binary64}
    (h : roundToBinary64 q = some x) : x.sign = false := by
  unfold roundToBinary64 at h
  dsimp only at h
  have hq0 : ¬ q < 0 := Rat.not_lt.mpr (Rat.le_of_lt hq)
  cases ha : roundAbsBinary64 (absRat q) with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    dsimp only at h
    rw [if_neg hq0] at h
    injection h with hx
    subst hx
    have hqabs : absRat q = q := absRat_of_nonneg (Rat.le_of_lt hq)
    have ha' : roundAbsBinary64 q = some a := by simpa [hqabs] using ha
    exact roundToBinary64_sign_false ha'

theorem roundToBinary64_sign_neg {q : Rat} (hq : q < 0) {x : Binary64}
    (h : roundToBinary64 q = some x) : x.sign = true := by
  unfold roundToBinary64 at h
  dsimp only at h
  cases ha : roundAbsBinary64 (absRat q) with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    dsimp only at h
    rw [if_pos hq] at h
    injection h with hx
    subst hx
    rfl

theorem roundToBinary64_zero : roundToBinary64 0 = some ⟨false, 0, 0⟩ := by
  unfold roundToBinary64
  rw [absRat_zero]
  unfold roundAbsBinary64
  simp

theorem pow2_neg1075_lt_roundThreshold : pow2 (-1075 : Int) < roundThreshold := by
  have h1 : pow2 (-1075 : Int) ≤ pow2 (970 : Int) := pow2_mono (by decide)
  have hlt : pow2 (970 : Int) < roundThreshold := by
    unfold roundThreshold
    have hcoef : 0 < ((2 ^ 53 - 1 : Nat) : Rat) :=
      rat_natCast_pos (by decide)
    have hP : 0 < pow2 (971 : Int) := pow2_pos _
    have hmul : 0 < ((2 ^ 53 - 1 : Nat) : Rat) * pow2 (971 : Int) :=
      Rat.mul_pos hcoef hP
    have hstep := (Rat.add_lt_add_left (c := pow2 (970 : Int))).mpr hmul
    rw [Rat.add_zero, Rat.add_comm] at hstep
    exact hstep
  exact rat_le_lt_trans h1 hlt

theorem rat_ne_zero_of_pos {q : Rat} (h : 0 < q) : q ≠ 0 := by
  intro hq
  rw [hq] at h
  exact Rat.lt_irrefl h

theorem roundAbs_tiny_zero {q : Rat} (hq : 0 < q) (hqlt : q < pow2 (-1075 : Int)) :
    roundAbsBinary64 q = some ⟨false, 0, 0⟩ := by
  have hltThr : q < roundThreshold := rat_lt_trans hqlt pow2_neg1075_lt_roundThreshold
  have hq0 : q ≠ 0 := rat_ne_zero_of_pos hq
  have hnotThr : ¬ roundThreshold ≤ q := Rat.not_le.mpr hltThr
  have hbin : binadeIndex q = -1075 := by
    unfold binadeIndex
    have hnot : ¬ pow2 (-1075 : Int) ≤ q := Rat.not_le.mpr hqlt
    simp [hnot]
  unfold roundAbsBinary64
  rw [if_neg hq0, if_neg hnotThr]
  dsimp only
  rw [hbin]
  have hnotge : ¬ (-1022 : Int) ≤ -1075 := by decide
  rw [if_neg hnotge]
  let s : Rat := q * pow2 (1074 : Int)
  let p : Nat × Nat × Nat := ratFloorParts s
  let m : Nat := roundQuotRem p.1 p.2.1 p.2.2
  have hs_pos : 0 < s := Rat.mul_pos hq (pow2_pos _)
  have hs_lt_half : s < pow2 (-1 : Int) := by
    have hm := (Rat.mul_lt_mul_right (pow2_pos (1074 : Int))).mpr hqlt
    have hpow : pow2 (-1075 : Int) * pow2 (1074 : Int) = pow2 (-1 : Int) := by
      rw [← pow2_add]
      congr 1
    rwa [hpow] at hm
  have hs_lt_one : s < 1 := by
    have h1 : pow2 (-1 : Int) < 1 := by
      have h := pow2_lt_succ (-1 : Int)
      have h0 : (-1 : Int) + 1 = 0 := by decide
      rw [h0, pow2_zero] at h
      exact h
    exact rat_lt_trans hs_lt_half h1
  have hs_nonneg : 0 ≤ s := Rat.le_of_lt hs_pos
  have hdec := rat_floor_decomp hs_nonneg
  have hp1 : p.1 = s.num.toNat / s.den := rfl
  have hr : p.2.1 = s.num.toNat % s.den := rfl
  have hden : p.2.2 = s.den := rfl
  have hdecomp : s = (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) := by
    rw [hp1, hr, hden]; exact hdec.1
  have hfrac_nonneg : 0 ≤ (p.2.1 : Rat) / (p.2.2 : Rat) := by
    have hden0 : (0 : Rat) < (p.2.2 : Rat) := by
      rw [hden]; exact rat_natCast_pos (Nat.pos_iff_ne_zero.mp s.den_pos)
    exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt (Rat.inv_pos.mpr hden0))
  have hple : (p.1 : Rat) ≤ s := by
    rw [hdecomp]
    have h := (Rat.add_le_add_left (c := (p.1 : Rat))).mpr hfrac_nonneg
    rwa [Rat.add_zero] at h
  have hp_lt1 : (p.1 : Rat) < 1 := rat_le_lt_trans hple hs_lt_one
  have hp_zero : p.1 = 0 := by
    have hp_lt1N : p.1 < 1 := by
      apply rat_natCast_lt_iff.mpr
      simpa using hp_lt1
    omega
  have hfrac_eq : (p.2.1 : Rat) / (p.2.2 : Rat) = s := by
    rw [hp_zero] at hdecomp
    have h0cast : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0cast, Rat.zero_add] at hdecomp
    exact hdecomp.symm
  have hfrac_lt_half : (p.2.1 : Rat) / (p.2.2 : Rat) < pow2 (-1 : Int) := by
    rwa [hfrac_eq]
  have htwo_pos : (0 : Rat) < 2 := by decide
  have hmul := (Rat.mul_lt_mul_right htwo_pos).mpr hfrac_lt_half
  have hhalf2 : pow2 (-1 : Int) * 2 = 1 := by
    show halfP * 2 = 1
    exact halfP_mul_two
  rw [Rat.mul_comm ((p.2.1 : Rat) / (p.2.2 : Rat)) 2, hhalf2] at hmul
  have hnum := rat_two_mul_div p.2.1 p.2.2
  rw [← hnum] at hmul
  have hdenposNat : 0 < p.2.2 := by
    rw [hden]; exact s.den_pos
  have hdenne : p.2.2 ≠ 0 := Nat.pos_iff_ne_zero.mp hdenposNat
  have hdenposRat : (0 : Rat) < (p.2.2 : Rat) := rat_natCast_pos hdenne
  have h2r_lt_den : 2 * p.2.1 < p.2.2 := by
    have hlt := (Rat.div_lt_iff hdenposRat).mp hmul
    rw [Rat.one_mul] at hlt
    exact rat_natCast_lt_iff.mpr hlt
  have hm0 : m = 0 := by
    show roundQuotRem p.1 p.2.1 p.2.2 = 0
    unfold roundQuotRem
    rw [if_pos h2r_lt_den, hp_zero]
  change (let s := q * pow2 (1074 : Int)
    let p := ratFloorParts s
    let m := roundQuotRem p.1 p.2.1 p.2.2
    if m = 0 then (some (⟨false, 0, 0⟩ : Binary64))
    else if m = 2 ^ 52 then (some (⟨false, 1, 0⟩ : Binary64))
    else some (⟨false, 0, m⟩ : Binary64)) = some (⟨false, 0, 0⟩ : Binary64)
  dsimp only
  rw [show roundQuotRem (ratFloorParts (q * pow2 (1074 : Int))).1
      (ratFloorParts (q * pow2 (1074 : Int))).2.1
      (ratFloorParts (q * pow2 (1074 : Int))).2.2 = 0 from hm0]
  simp

theorem roundToBinary64_of_abs_lt_half_min {q : Rat} (hq : q ≠ 0)
    (habs : absRat q < pow2 (-1075 : Int)) :
    roundToBinary64 q = some ⟨decide (q < 0), 0, 0⟩ := by
  have hapos : 0 < absRat q := by
    have h0 := absRat_nonneg q
    have hne : absRat q ≠ 0 := by
      intro h; exact hq (absRat_eq_zero.mp h)
    exact Rat.lt_of_le_of_ne h0 (Ne.symm hne)
  have hr := roundAbs_tiny_zero hapos habs
  unfold roundToBinary64
  dsimp only
  rw [hr]
  dsimp only
  by_cases hneg : q < 0
  · rw [if_pos hneg]
    simp [hneg]
  · rw [if_neg hneg]
    simp [hneg]

/-! ## Scan-state math -/

theorem stripLeadingZeros_eq_drop (bs : Bytes) :
    stripLeadingZeros bs = bs.drop (leadingZerosBytes bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold stripLeadingZeros leadingZerosBytes
    by_cases hb : b = 0x30
    · rw [if_pos hb, if_pos hb]
      rw [show 1 + leadingZerosBytes rest = leadingZerosBytes rest + 1 from Nat.add_comm _ _]
      rw [List.drop_succ_cons, ih]
    · rw [if_neg hb, if_neg hb, List.drop_zero]

theorem leadingZerosBytes_le (bs : Bytes) : leadingZerosBytes bs ≤ bs.length := by
  induction bs with
  | nil => simp [leadingZerosBytes]
  | cons b rest ih =>
    unfold leadingZerosBytes
    split <;> simp <;> omega

theorem leadZerosOf_eq_leadingZerosBytes {n : NumberLexeme} (hwf : n.WellFormed) :
    n.leadZerosOf = leadingZerosBytes n.allDigits := by
  rcases hwf with ⟨hne, hall, hhead, hfrac, hexp⟩
  unfold NumberLexeme.leadZerosOf NumberLexeme.allDigits
  by_cases h0 : n.intDigits = [0x30]
  · rw [if_pos h0, h0]
    show leadingZerosBytes ([0x30] ++ n.fracDigits.getD []) = leadingZerosBytes ([0x30] ++ n.fracDigits.getD [])
    rfl
  · rw [if_neg h0]
    cases hintDs : n.intDigits with
    | nil => exact absurd hintDs hne
    | cons b bs =>
      have hbneq : b ≠ 0x30 := by
        intro hb
        have hh := hhead
        rw [hintDs] at hh
        rcases hh with h | h
        · exact h0 (by rw [hintDs, h])
        · simp [hb] at h
      show 0 = leadingZerosBytes (b :: (bs ++ n.fracDigits.getD []))
      simp [leadingZerosBytes, hbneq]

theorem sigDigits_length_eq {n : NumberLexeme} (hwf : n.WellFormed) :
    n.sigDigits.length = n.allDigits.length - n.leadZerosOf := by
  unfold NumberLexeme.sigDigits
  rw [stripLeadingZeros_eq_drop, List.length_drop, leadZerosOf_eq_leadingZerosBytes hwf]

theorem allDigits_length (n : NumberLexeme) :
    n.allDigits.length = n.intDigits.length + (n.fracDigits.getD []).length := by
  simp [NumberLexeme.allDigits]

theorem sigDigits_length_add {n : NumberLexeme} (hwf : n.WellFormed) :
    n.sigDigits.length + n.leadZerosOf =
      n.intDigits.length + (n.fracDigits.getD []).length := by
  have hlen := sigDigits_length_eq hwf
  have hle := leadingZerosBytes_le n.allDigits
  rw [leadZerosOf_eq_leadingZerosBytes hwf] at hlen ⊢
  have htot := allDigits_length n
  omega

def lexExpDigitsNat (n : NumberLexeme) : Nat :=
  digitsToNat (n.expDigits.getD [])

def lexExpSigned (n : NumberLexeme) : Int :=
  if n.expSign = some false then -((lexExpDigitsNat n : Nat) : Int)
  else ((lexExpDigitsNat n : Nat) : Int)

def leadingExp (n : NumberLexeme) : Int :=
  (n.sigDigits.length : Int) - 1 + n.exp10

theorem exp10_eq_signed_sub_frac (n : NumberLexeme) :
    n.exp10 = lexExpSigned n - ((n.fracDigits.getD []).length : Int) := by
  unfold NumberLexeme.exp10 lexExpSigned lexExpDigitsNat
  cases hv : n.expDigits with
  | none =>
    simp [NumberLexeme.exp10, lexExpSigned, lexExpDigitsNat, digitsToNat]
  | some ds =>
    simp [hv]

theorem leadingExp_eq_frac {n : NumberLexeme} :
    leadingExp n =
      (n.sigDigits.length : Int) - 1 +
        (lexExpSigned n - ((n.fracDigits.getD []).length : Int)) := by
  unfold leadingExp
  rw [exp10_eq_signed_sub_frac n]

theorem f64DecExpRaw_eq_leadingExp_of_unsat {S : F64Sc} {n : NumberLexeme}
    (hS : ScanOf S n) (hwf : n.WellFormed) (hunsat : S.expMag < f64SAT) :
    f64DecExpRaw S = leadingExp n := by
  rcases hS with ⟨hneg, hint, hlead, hdigs, hndig, hsticky, hseen, hexpsign,
    hexpmag, hnumLen, hdenLen, htmpLen⟩
  have hdlt : digitsToNat (n.expDigits.getD []) < f64SAT := by
    have h := hunsat
    rw [hexpmag] at h
    have hle : min (digitsToNat (n.expDigits.getD [])) f64SAT ≤
        digitsToNat (n.expDigits.getD []) := Nat.min_le_left _ _
    omega
  have hmin : S.expMag = digitsToNat (n.expDigits.getD []) := by
    rw [hexpmag, Nat.min_eq_left (Nat.le_of_lt hdlt)]
  have hsig : (n.sigDigits.length : Int) + (n.leadZerosOf : Int) =
      (n.intDigits.length : Int) + ((n.fracDigits.getD []).length : Int) := by
    have hnat := sigDigits_length_add hwf
    have h := congrArg (fun k : Nat => (k : Int)) hnat
    rw [Int.natCast_add, Int.natCast_add] at h
    exact h
  have hexp10 := exp10_eq_signed_sub_frac n
  have hcond : (if (if n.expSign = some false then 4294967295 else 1) = 4294967295
      then -((digitsToNat (n.expDigits.getD []) : Nat) : Int)
      else ((digitsToNat (n.expDigits.getD []) : Nat) : Int)) = lexExpSigned n := by
    unfold lexExpSigned lexExpDigitsNat
    by_cases h : n.expSign = some false
    · simp [h]
    · simp [h]
  have hexpsign' : S.expSign = (if n.expSign = some false then 4294967295 else 1) := by
    rw [hexpsign]; rfl
  unfold f64DecExpRaw leadingExp
  rw [hint, hlead, hexpsign', hmin, hcond, hexp10]
  omega

theorem keptDigits_length_le (n : NumberLexeme) :
    n.keptDigits.length ≤ n.sigDigits.length := by
  unfold NumberLexeme.keptDigits
  rw [List.length_take]
  exact Nat.min_le_right _ _

theorem leadingExp_sub_kept_eq_truncExp10 (n : NumberLexeme) :
    leadingExp n - (((n.keptDigits.length : Nat) : Int) - 1) = n.truncExp10 := by
  unfold leadingExp NumberLexeme.truncExp10 NumberLexeme.keptDigits NumberLexeme.tailDigits
  have hlen : n.sigDigits.length =
      (n.sigDigits.take 800).length + (n.sigDigits.drop 800).length := by
    have h := congrArg List.length (List.take_append_drop 800 n.sigDigits)
    rw [List.length_append] at h
    exact h.symm
  omega

theorem f64DecExp_gate_eq_raw {S : F64Sc}
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309) :
    f64DecExp S = f64DecExpRaw S := by
  unfold f64DecExp at hgate ⊢
  dsimp only at hgate ⊢
  by_cases h1 : f64DecExpRaw S > 1000
  · exfalso
    rw [if_pos h1] at hgate
    omega
  · by_cases h2 : f64DecExpRaw S < -1000
    · exfalso
      rw [if_neg h1, if_pos h2] at hgate
      omega
    · rw [if_neg h1, if_neg h2]

theorem leadingExp_eq_base_add_signed {n : NumberLexeme} (hwf : n.WellFormed) :
    leadingExp n =
      ((n.intDigits.length : Int) - 1 - (n.leadZerosOf : Int)) + lexExpSigned n := by
  unfold leadingExp
  rw [exp10_eq_signed_sub_frac]
  have hnat := sigDigits_length_add hwf
  have hcast : (n.sigDigits.length : Int) + (n.leadZerosOf : Int) =
      (n.intDigits.length : Int) + ((n.fracDigits.getD []).length : Int) := by
    have h := congrArg (fun k : Nat => (k : Int)) hnat
    rw [Int.natCast_add, Int.natCast_add] at h
    exact h
  omega

theorem f64DecExp_gt_imp_raw_gt {S : F64Sc} (h : 309 < f64DecExp S) :
    309 < f64DecExpRaw S := by
  by_cases h1 : 1000 < f64DecExpRaw S
  · omega
  · by_cases h2 : f64DecExpRaw S < -1000
    · exfalso
      have hv := h
      unfold f64DecExp at hv
      dsimp only at hv
      rw [if_neg h1, if_pos h2] at hv
      omega
    · have hv := h
      unfold f64DecExp at hv
      dsimp only at hv
      rw [if_neg h1, if_neg h2] at hv
      omega

theorem f64DecExp_lt_imp_raw_lt {S : F64Sc} (h : f64DecExp S < -350) :
    f64DecExpRaw S < -350 := by
  by_cases h1 : 1000 < f64DecExpRaw S
  · exfalso
    have hv := h
    unfold f64DecExp at hv
    dsimp only at hv
    rw [if_pos h1] at hv
    omega
  · by_cases h2 : f64DecExpRaw S < -1000
    · omega
    · have hv := h
      unfold f64DecExp at hv
      dsimp only at hv
      rw [if_neg h1, if_neg h2] at hv
      omega

theorem f64DecExp_gate_expMag_unsat {S : F64Sc} {n : NumberLexeme}
    (hS : ScanOf S n)
    (hint_lo : 1 ≤ S.intCount) (hint_hi : S.intCount ≤ 9223372036854775807)
    (hlead : S.leadZeros ≤ 9223372036854775807)
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309) :
    S.expMag < f64SAT := by
  rcases hS with ⟨hneg, hint, hleadS, hdigs, hndig, hsticky, hseen, hexpsign,
    hexpmag, hnumLen, hdenLen, htmpLen⟩
  by_cases hlt : S.expMag < f64SAT
  · exact hlt
  · exfalso
    have hle : S.expMag ≤ f64SAT := by
      rw [hexpmag]
      exact Nat.min_le_right _ _
    have heq : S.expMag = f64SAT := by omega
    have hword : S.expSign = 4294967295 ∨ S.expSign = 1 := by
      rw [hexpsign]
      unfold NumberLexeme.expSignWord
      by_cases h : n.expSign = some false
      · left; simp [h]
      · right; simp [h]
    have hraw := f64DecExp_gate_eq_raw hgate
    rw [hraw] at hgate
    unfold f64DecExpRaw at hgate
    rw [hint, hleadS, heq] at hgate
    have hsat : f64SAT = 9223372036854776808 := rfl
    rcases hword with hw | hw
    · rw [hw] at hgate
      simp at hgate
      omega
    · rw [hw] at hgate
      simp at hgate
      omega

theorem f64DecExp_of_gate_eq_leadingExp {S : F64Sc} {n : NumberLexeme}
    (hS : ScanOf S n) (hwf : n.WellFormed)
    (hint_lo : 1 ≤ S.intCount) (hint_hi : S.intCount ≤ 9223372036854775807)
    (hlead : S.leadZeros ≤ 9223372036854775807)
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309) :
    f64DecExp S = leadingExp n := by
  have hunsat := f64DecExp_gate_expMag_unsat hS hint_lo hint_hi hlead hgate
  rw [f64DecExp_gate_eq_raw hgate]
  exact f64DecExpRaw_eq_leadingExp_of_unsat hS hwf hunsat

theorem f64DecExp_gt_imp_leadingExp_gt {S : F64Sc} {n : NumberLexeme}
    (hS : ScanOf S n) (hwf : n.WellFormed)
    (hint_lo : 1 ≤ S.intCount) (hint_hi : S.intCount ≤ 9223372036854775807)
    (hlead : S.leadZeros ≤ 9223372036854775807)
    (hgt : 309 < f64DecExp S) :
    309 < leadingExp n := by
  rcases hS with ⟨hneg, hint, hleadS, hdigs, hndig, hsticky, hseen, hexpsign,
    hexpmag, hnumLen, hdenLen, htmpLen⟩
  have hrawgt := f64DecExp_gt_imp_raw_gt hgt
  have hbase := leadingExp_eq_base_add_signed hwf
  by_cases hunsat : S.expMag < f64SAT
  · have hreq := f64DecExpRaw_eq_leadingExp_of_unsat
      ⟨hneg, hint, hleadS, hdigs, hndig, hsticky, hseen, hexpsign, hexpmag,
       hnumLen, hdenLen, htmpLen⟩ hwf hunsat
    omega
  · have hle : S.expMag ≤ f64SAT := by
      rw [hexpmag]; exact Nat.min_le_right _ _
    have heq : S.expMag = f64SAT := by omega
    have hminEq : min (digitsToNat (n.expDigits.getD [])) f64SAT = f64SAT := by
      have := heq; rw [hexpmag] at this; exact this
    have hdge : f64SAT ≤ digitsToNat (n.expDigits.getD []) := by
      by_cases hle' : digitsToNat (n.expDigits.getD []) ≤ f64SAT
      · have hmin : min (digitsToNat (n.expDigits.getD [])) f64SAT =
            digitsToNat (n.expDigits.getD []) := Nat.min_eq_left hle'
        omega
      · omega
    have hlen1 : (1 : Int) ≤ (n.intDigits.length : Int) := by
      have := hint_lo; rw [hint] at this; omega
    have hlenhi : (n.intDigits.length : Int) ≤ 9223372036854775807 := by
      have := hint_hi; rw [hint] at this; omega
    have hleadi : (n.leadZerosOf : Int) ≤ 9223372036854775807 := by
      have := hlead; rw [hleadS] at this; omega
    have hleadi0 : 0 ≤ (n.leadZerosOf : Int) := by omega
    by_cases hsign : n.expSign = some false
    · exfalso
      have hrawEq : f64DecExpRaw S =
          (n.intDigits.length : Int) - 1 - (n.leadZerosOf : Int) + -(f64SAT : Int) := by
        unfold f64DecExpRaw
        rw [hint, hleadS, hexpsign, heq]
        unfold NumberLexeme.expSignWord
        simp [hsign]
      have hsat : (f64SAT : Int) = 9223372036854776808 := by decide
      rw [hrawEq] at hrawgt
      omega
    · have hexp : lexExpSigned n = ((digitsToNat (n.expDigits.getD []) : Nat) : Int) := by
        unfold lexExpSigned lexExpDigitsNat
        simp [hsign]
      have hsat : (f64SAT : Int) = 9223372036854776808 := by decide
      rw [hbase, hexp]
      omega

theorem f64DecExp_lt_imp_leadingExp_lt {S : F64Sc} {n : NumberLexeme}
    (hS : ScanOf S n) (hwf : n.WellFormed)
    (hint_lo : 1 ≤ S.intCount) (hint_hi : S.intCount ≤ 9223372036854775807)
    (hlead : S.leadZeros ≤ 9223372036854775807)
    (hlt : f64DecExp S < -350) :
    leadingExp n < -350 := by
  rcases hS with ⟨hneg, hint, hleadS, hdigs, hndig, hsticky, hseen, hexpsign,
    hexpmag, hnumLen, hdenLen, htmpLen⟩
  have hrawlt := f64DecExp_lt_imp_raw_lt hlt
  have hbase := leadingExp_eq_base_add_signed hwf
  by_cases hunsat : S.expMag < f64SAT
  · have hreq := f64DecExpRaw_eq_leadingExp_of_unsat
      ⟨hneg, hint, hleadS, hdigs, hndig, hsticky, hseen, hexpsign, hexpmag,
       hnumLen, hdenLen, htmpLen⟩ hwf hunsat
    omega
  · have hle : S.expMag ≤ f64SAT := by
      rw [hexpmag]; exact Nat.min_le_right _ _
    have heq : S.expMag = f64SAT := by omega
    have hminEq : min (digitsToNat (n.expDigits.getD [])) f64SAT = f64SAT := by
      have := heq; rw [hexpmag] at this; exact this
    have hdge : f64SAT ≤ digitsToNat (n.expDigits.getD []) := by
      by_cases hle' : digitsToNat (n.expDigits.getD []) ≤ f64SAT
      · have hmin : min (digitsToNat (n.expDigits.getD [])) f64SAT =
            digitsToNat (n.expDigits.getD []) := Nat.min_eq_left hle'
        omega
      · omega
    have hlen1 : (1 : Int) ≤ (n.intDigits.length : Int) := by
      have := hint_lo; rw [hint] at this; omega
    have hlenhi : (n.intDigits.length : Int) ≤ 9223372036854775807 := by
      have := hint_hi; rw [hint] at this; omega
    have hleadi : (n.leadZerosOf : Int) ≤ 9223372036854775807 := by
      have := hlead; rw [hleadS] at this; omega
    have hleadi0 : 0 ≤ (n.leadZerosOf : Int) := by omega
    by_cases hsign : n.expSign = some false
    · have hexp : lexExpSigned n =
          -(((digitsToNat (n.expDigits.getD []) : Nat)) : Int) := by
        unfold lexExpSigned lexExpDigitsNat
        simp [hsign]
      have hrawEq : f64DecExpRaw S =
          (n.intDigits.length : Int) - 1 - (n.leadZerosOf : Int) + -(f64SAT : Int) := by
        unfold f64DecExpRaw
        rw [hint, hleadS, hexpsign, heq]
        unfold NumberLexeme.expSignWord
        simp [hsign]
      have hsat : (f64SAT : Int) = 9223372036854776808 := by decide
      rw [hbase, hexp]
      omega
    · exfalso
      have hrawEq : f64DecExpRaw S =
          (n.intDigits.length : Int) - 1 - (n.leadZerosOf : Int) + (f64SAT : Int) := by
        unfold f64DecExpRaw
        rw [hint, hleadS, hexpsign, heq]
        unfold NumberLexeme.expSignWord
        simp [hsign]
      have hsat : (f64SAT : Int) = 9223372036854776808 := by decide
      rw [hrawEq] at hrawlt
      omega

/-! ## Values of parsed literals -/

theorem rat_inv_lt_inv {x y : Rat} (hx : 0 < x) (hxy : x < y) : y⁻¹ < x⁻¹ := by
  have hy : 0 < y := rat_lt_trans hx hxy
  have hxypos : 0 < x * y := Rat.mul_pos hx hy
  have hL : y⁻¹ * (x * y) = x := by
    rw [Rat.mul_comm x y, ← Rat.mul_assoc]
    have hc : y⁻¹ * y = 1 := Rat.inv_mul_cancel y (rat_ne_zero_of_pos hy)
    rw [hc, Rat.one_mul]
  have hR : x⁻¹ * (x * y) = y := by
    rw [← Rat.mul_assoc]
    have hc : x⁻¹ * x = 1 := Rat.inv_mul_cancel x (rat_ne_zero_of_pos hx)
    rw [hc, Rat.one_mul]
  apply (Rat.mul_lt_mul_right hxypos).mp
  rwa [hL, hR]

theorem pow10_mono {e f : Int} (h : e ≤ f) : pow10 e ≤ pow10 f := by
  have hf : f = e + ((f - e).toNat : Int) := by omega
  rw [hf, ← pow10_add_nat e (f - e).toNat]
  have hge1 : (1 : Rat) ≤ ((10 ^ (f - e).toNat : Nat) : Rat) := one_le_ten_pow _
  have hpos := pow10_pos e
  have hmul := rat_mul_le_mul_right hpos hge1
  rw [Rat.one_mul] at hmul
  exact hmul

theorem abs_exactValue_eq (n : NumberLexeme) :
    absRat n.exactValue = (digitsToNat n.sigDigits : Rat) * pow10 n.exp10 := by
  have hPpos : 0 < pow10 n.exp10 := pow10_pos n.exp10
  have hmant : n.mantissa = digitsToNat n.sigDigits := by
    unfold NumberLexeme.mantissa NumberLexeme.sigDigits
    exact (digitsToNat_stripLeadingZeros n.allDigits).symm
  have hnonneg : 0 ≤ (digitsToNat n.sigDigits : Rat) * pow10 n.exp10 :=
    Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt hPpos)
  rw [NumberLexeme.exactValue, decimalValue, hmant]
  cases n.neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    exact absRat_of_nonneg hnonneg
  | true =>
    simp only [↓reduceIte]
    have hneg : (-1 : Rat) * (digitsToNat n.sigDigits : Rat) * pow10 n.exp10 =
        -((digitsToNat n.sigDigits : Rat) * pow10 n.exp10) := by
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
    rw [hneg, absRat_neg, absRat_of_nonneg hnonneg]

theorem exactValue_bounds {n : NumberLexeme} (hwf : n.WellFormed)
    (hm : n.mantissa ≠ 0) :
    pow10 (leadingExp n) ≤ absRat n.exactValue ∧
      absRat n.exactValue < pow10 (leadingExp n + 1) := by
  have hne : n.sigDigits ≠ [] := by
    intro h
    exact hm ((NumberLexeme.sigDigits_nil_iff_mantissa_zero hwf).mp h)
  cases hs : n.sigDigits with
  | nil => exact absurd hs hne
  | cons b rest =>
    have hsigEq : stripLeadingZeros n.allDigits = b :: rest := hs
    have hdAll := wellFormed_allDigits_digits hwf
    have hdSig : ∀ c ∈ n.sigDigits, isDigit c = true :=
      stripLeadingZeros_all_digits hdAll
    have hdb : isDigit b = true := by
      apply hdSig b
      rw [hs]; simp
    have hdRest : ∀ c ∈ rest, isDigit c = true := by
      intro c hc
      apply hdSig c
      rw [hs]; simp [hc]
    have hbne : b ≠ 0x30 := stripLeadingZeros_head_ne hsigEq
    have hlow := digitsToNat_head_lower hdb hbne hdRest
    have hup := digitsToNat_lt_ten_pow hdSig
    have hsiglen : n.sigDigits.length = rest.length + 1 := by rw [hs]; simp
    have hexp : leadingExp n = n.exp10 + (rest.length : Int) := by
      unfold leadingExp
      rw [hsiglen]
      have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by
        rw [Int.natCast_add]
        rfl
      rw [hcast]
      omega
    have hexp1 : leadingExp n + 1 = n.exp10 + ((rest.length + 1 : Nat) : Int) := by
      rw [hexp]
      have : ((rest.length : Int) + 1) = ((rest.length + 1 : Nat) : Int) := by omega
      omega
    have hPpos : 0 < pow10 n.exp10 := pow10_pos n.exp10
    have hlowR : ((10 ^ rest.length : Nat) : Rat) ≤ (digitsToNat n.sigDigits : Rat) := by
      rw [hs]; exact rat_natCast_le hlow
    have hupR : (digitsToNat n.sigDigits : Rat) <
        ((10 ^ n.sigDigits.length : Nat) : Rat) := by
      exact rat_natCast_lt hup
    have hmulLow := rat_mul_le_mul_right hPpos hlowR
    have hmulUp := (Rat.mul_lt_mul_right hPpos).mpr hupR
    rw [abs_exactValue_eq n]
    constructor
    · rw [hexp, ← pow10_add_nat n.exp10 rest.length]
      exact hmulLow
    · rw [hexp1, ← pow10_add_nat n.exp10 (rest.length + 1)]
      rw [hsiglen] at hmulUp
      exact hmulUp

theorem pow2_1024_lt_pow10_310 : pow2 (1024 : Int) < pow10 (310 : Int) := by
  have h2 : pow2 (1024 : Int) = ((2 ^ 1024 : Nat) : Rat) := by
    exact pow2_eq_nat 1024
  have h10 : pow10 (310 : Int) = ((10 ^ 310 : Nat) : Rat) := pow10_ofNat 310
  rw [h2, h10]
  exact rat_natCast_lt (by decide)

theorem roundThreshold_lt_pow10_310 : roundThreshold < pow10 (310 : Int) :=
  rat_lt_trans roundThreshold_lt_pow1024 pow2_1024_lt_pow10_310

theorem pow10_neg350_lt_pow2_neg1075 :
    pow10 (-350 : Int) < pow2 (-1075 : Int) := by
  have h10 : pow10 (-350 : Int) = ((10 ^ 350 : Nat) : Rat)⁻¹ := by
    change pow10 (Int.negSucc 349) = ((10 ^ 350 : Nat) : Rat)⁻¹
    exact pow10_negSucc 349
  have h2 : pow2 (-1075 : Int) = ((2 ^ 1075 : Nat) : Rat)⁻¹ := by
    change pow2 (Int.negSucc 1074) = ((2 ^ 1075 : Nat) : Rat)⁻¹
    rw [pow2_negSucc 1074]
    rw [show 1074 + 1 = 1075 from rfl, twoPow_eq_nat 1075]
  rw [h10, h2]
  apply rat_inv_lt_inv
  · exact rat_natCast_pos (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < (2 : Nat))))
  · exact rat_natCast_lt (by decide : (2 : Nat) ^ 1075 < 10 ^ 350)

theorem exactValue_overflow_of_leadingExp {n : NumberLexeme}
    (hwf : n.WellFormed) (hm : n.mantissa ≠ 0)
    (hgt : 309 < leadingExp n) :
    roundThreshold ≤ absRat n.exactValue := by
  have hb := exactValue_bounds hwf hm
  have hge310 : (310 : Int) ≤ leadingExp n := by omega
  have hp := pow10_mono hge310
  have h1 : roundThreshold < pow10 (leadingExp n) :=
    rat_lt_le_trans roundThreshold_lt_pow10_310 hp
  exact Rat.le_of_lt (rat_lt_le_trans h1 hb.1)

theorem exactValue_underflow_of_leadingExp {n : NumberLexeme}
    (hwf : n.WellFormed) (hm : n.mantissa ≠ 0)
    (hlt : leadingExp n < -350) :
    absRat n.exactValue < pow2 (-1075 : Int) := by
  have hb := exactValue_bounds hwf hm
  have hle351 : leadingExp n + 1 ≤ (-350 : Int) := by omega
  have hp := pow10_mono hle351
  have h1 : absRat n.exactValue < pow10 (-350 : Int) :=
    rat_lt_le_trans hb.2 hp
  exact rat_lt_trans h1 pow10_neg350_lt_pow2_neg1075

/-! ## Bit lengths and exponent of a positive ratio -/

def bitLenNat (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

theorem bitLenNat_pos {x : Nat} (hx : 0 < x) : 1 ≤ bitLenNat x := by
  unfold bitLenNat
  simp [Nat.ne_of_gt hx]

theorem pow2_bitLen_lower {x : Nat} (hx : 0 < x) :
    pow2 ((bitLenNat x : Int) - 1) ≤ (x : Rat) := by
  have hxne : x ≠ 0 := Nat.ne_of_gt hx
  have hb : bitLenNat x = Nat.log2 x + 1 := by simp [bitLenNat, hxne]
  have h1 : (bitLenNat x : Int) - 1 = ((Nat.log2 x : Nat) : Int) := by
    rw [hb]
    omega
  rw [h1, pow2_natCast_eq]
  exact rat_natCast_le (Nat.log2_self_le hxne)

theorem pow2_bitLen_upper {x : Nat} (hx : 0 < x) :
    (x : Rat) < pow2 (bitLenNat x : Int) := by
  have hxne : x ≠ 0 := Nat.ne_of_gt hx
  have hb : bitLenNat x = Nat.log2 x + 1 := by simp [bitLenNat, hxne]
  have hcast : ((bitLenNat x : Nat) : Int) = ((Nat.log2 x : Int) + 1) := by
    rw [hb]
    rw [Int.natCast_add]
    rfl
  rw [hcast]
  have hsum : (Nat.log2 x : Int) + 1 = ((Nat.log2 x : Nat) : Int) + (1 : Int) := by omega
  have hpow1 : pow2 (1 : Int) = 2 := by simpa using pow2_one
  rw [hsum, pow2_add, hpow1, pow2_natCast_eq]
  have hlt : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hltNat : x < (2 ^ Nat.log2 x) * 2 := by
    rwa [Nat.pow_succ] at hlt
  have hltR : (x : Rat) < (((2 ^ Nat.log2 x) * 2 : Nat) : Rat) := rat_natCast_lt hltNat
  rw [rat_natCast_mul] at hltR
  simpa using hltR

theorem rat_le_div_iff_mul_le {a : Rat} {N D : Nat} (hD : 0 < D) :
    a ≤ (N : Rat) / (D : Rat) ↔ a * (D : Rat) ≤ (N : Rat) := by
  have hDpos : (0 : Rat) < (D : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hD)
  constructor
  · intro h
    by_cases hle : a * (D : Rat) ≤ (N : Rat)
    · exact hle
    · exfalso
      have hlt : (N : Rat) < a * (D : Rat) := Rat.not_le.mp hle
      have hdiv : (N : Rat) / (D : Rat) < a := (Rat.div_lt_iff hDpos).mpr hlt
      exact (Rat.not_lt.mpr h) hdiv
  · intro h
    by_cases hle : a ≤ (N : Rat) / (D : Rat)
    · exact hle
    · exfalso
      have hlt : (N : Rat) / (D : Rat) < a := Rat.not_le.mp hle
      have hN : (N : Rat) < a * (D : Rat) := (Rat.div_lt_iff hDpos).mp hlt
      exact (Rat.not_lt.mpr h) hN

theorem pow2_nat_add (a b : Nat) :
    pow2 (((a + b : Nat) : Int)) = pow2 (a : Int) * pow2 (b : Int) := by
  rw [← pow2_add]
  congr 1

theorem pow2_nat_succ (a : Nat) : pow2 ((a : Int) + 1) = pow2 (a : Int) * 2 := by
  rw [pow2_add]
  have h : pow2 (1 : Int) = 2 := by simpa using pow2_one
  rw [h]

theorem ratio_bounds_ge {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (hle : bitLenNat D ≤ bitLenNat N) :
    let d := bitLenNat N - bitLenNat D
    (D * 2 ^ d ≤ N →
      pow2 (d : Int) ≤ (N : Rat) / (D : Rat) ∧
        (N : Rat) / (D : Rat) < pow2 ((d : Int) + 1)) ∧
    (N < D * 2 ^ d →
      pow2 ((d : Int) - 1) ≤ (N : Rat) / (D : Rat) ∧
        (N : Rat) / (D : Rat) < pow2 (d : Int)) := by
  intro d
  have hdDef : d = bitLenNat N - bitLenNat D := rfl
  have hdEq : d + bitLenNat D = bitLenNat N := by
    rw [hdDef]; omega
  have hDpos : (0 : Rat) < (D : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hD)
  have hNup := pow2_bitLen_upper hN
  have hNlow := pow2_bitLen_lower hN
  have hDup := pow2_bitLen_upper hD
  have hDlow := pow2_bitLen_lower hD
  constructor
  · intro hcmp
    constructor
    · rw [rat_le_div_iff_mul_le hD]
      rw [pow2_natCast_eq, ← rat_natCast_mul, Nat.mul_comm]
      exact rat_natCast_le hcmp
    · rw [Rat.div_lt_iff hDpos]
      have hpowEq : pow2 (bitLenNat N : Int) =
          pow2 ((d : Int) + 1) * pow2 ((bitLenNat D : Int) - 1) := by
        rw [← pow2_add]
        congr 1
        omega
      have hDlow' : pow2 ((bitLenNat D : Int) - 1) ≤ (D : Rat) := hDlow
      have hpos : 0 < pow2 ((d : Int) + 1) := pow2_pos _
      have hmul := rat_mul_le_mul_right hpos hDlow'
      have hmul' : pow2 ((d : Int) + 1) * pow2 ((bitLenNat D : Int) - 1) ≤
          pow2 ((d : Int) + 1) * (D : Rat) := by
        rwa [Rat.mul_comm (pow2 ((bitLenNat D : Int) - 1)) (pow2 ((d : Int) + 1)),
          Rat.mul_comm (D : Rat) (pow2 ((d : Int) + 1))] at hmul
      exact rat_lt_le_trans hNup (by rw [hpowEq]; exact hmul')
  · intro hcmp
    constructor
    · rw [rat_le_div_iff_mul_le hD]
      have hpos : 0 < pow2 ((d : Int) - 1) := pow2_pos _
      have hstep : (D : Rat) * pow2 ((d : Int) - 1) <
          pow2 (bitLenNat D : Int) * pow2 ((d : Int) - 1) :=
        (Rat.mul_lt_mul_right hpos).mpr hDup
      have hcomb : pow2 (bitLenNat D : Int) * pow2 ((d : Int) - 1) =
          pow2 ((bitLenNat N : Int) - 1) := by
        rw [← pow2_add]
        congr 1
        omega
      rw [hcomb] at hstep
      rw [Rat.mul_comm]
      exact Rat.le_of_lt (rat_lt_le_trans hstep hNlow)
    · rw [Rat.div_lt_iff hDpos]
      rw [pow2_natCast_eq, ← rat_natCast_mul, Nat.mul_comm]
      exact rat_natCast_lt hcmp

theorem ratio_bounds_lt {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (hlt : bitLenNat N < bitLenNat D) :
    let k := bitLenNat D - bitLenNat N
    (N * 2 ^ k < D →
      pow2 (-(k : Int) - 1) ≤ (N : Rat) / (D : Rat) ∧
        (N : Rat) / (D : Rat) < pow2 (-(k : Int))) ∧
    (D ≤ N * 2 ^ k →
      pow2 (-(k : Int)) ≤ (N : Rat) / (D : Rat) ∧
        (N : Rat) / (D : Rat) < pow2 (-(k : Int) + 1)) := by
  intro k
  -- use k equation via dsimp? introduce equality manually
  have hkDef : k = bitLenNat D - bitLenNat N := rfl
  have hkEq : k + bitLenNat N = bitLenNat D := by
    rw [hkDef]; omega
  have hDpos : (0 : Rat) < (D : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hD)
  have hNup := pow2_bitLen_upper hN
  have hNlow := pow2_bitLen_lower hN
  have hDup := pow2_bitLen_upper hD
  have hDlow := pow2_bitLen_lower hD
  constructor
  · intro hcmp
    have hcmpR : (N : Rat) * pow2 (k : Int) < (D : Rat) := by
      rw [pow2_natCast_eq]
      have : (N : Rat) * ((2 ^ k : Nat) : Rat) = ((N * 2 ^ k : Nat) : Rat) := by
        rw [rat_natCast_mul]
      rw [this]
      exact rat_natCast_lt hcmp
    constructor
    · rw [rat_le_div_iff_mul_le hD]
      have hpos : 0 < pow2 (-(k : Int) - 1) := pow2_pos _
      have hstep : (D : Rat) * pow2 (-(k : Int) - 1) <
          pow2 (bitLenNat D : Int) * pow2 (-(k : Int) - 1) :=
        (Rat.mul_lt_mul_right hpos).mpr hDup
      have hcomb : pow2 (bitLenNat D : Int) * pow2 (-(k : Int) - 1) =
          pow2 ((bitLenNat N : Int) - 1) := by
        rw [← pow2_add]
        congr 1
        omega
      rw [hcomb] at hstep
      rw [Rat.mul_comm]
      exact Rat.le_of_lt (rat_lt_le_trans hstep hNlow)
    · rw [Rat.div_lt_iff hDpos]
      have hpos : 0 < pow2 (-(k : Int)) := pow2_pos _
      have hmul := (Rat.mul_lt_mul_right hpos).mpr hcmpR
      -- hmul : (N * pow2 k) * pow2 (-k) < D * pow2 (-k)
      have hsimp : (N : Rat) * pow2 (k : Int) * pow2 (-(k : Int)) =
          (N : Rat) := by
        rw [Rat.mul_assoc]
        have h1 : pow2 (k : Int) * pow2 (-(k : Int)) = 1 := by
          have := pow2_mul_neg (k : Int)
          simpa using this
        rw [h1, Rat.mul_one]
      have hmul2 : (N : Rat) < (D : Rat) * pow2 (-(k : Int)) := by
        rwa [hsimp] at hmul
      rwa [Rat.mul_comm (pow2 (-(k : Int))) (D : Rat)]
  · intro hcmp
    have hcmpR : (D : Rat) ≤ (N : Rat) * pow2 (k : Int) := by
      rw [pow2_natCast_eq]
      have : (N : Rat) * ((2 ^ k : Nat) : Rat) = ((N * 2 ^ k : Nat) : Rat) := by
        rw [rat_natCast_mul]
      rw [this]
      exact rat_natCast_le hcmp
    constructor
    · rw [rat_le_div_iff_mul_le hD]
      have hpos : 0 < pow2 (-(k : Int)) := pow2_pos _
      have hmul := rat_mul_le_mul_right hpos hcmpR
      -- hmul : D * pow2(-k) ≤ (N*pow2 k)*pow2(-k)
      have hsimp : (N : Rat) * pow2 (k : Int) * pow2 (-(k : Int)) =
          (N : Rat) := by
        rw [Rat.mul_assoc]
        have h1 : pow2 (k : Int) * pow2 (-(k : Int)) = 1 := by
          have := pow2_mul_neg (k : Int)
          simpa using this
        rw [h1, Rat.mul_one]
      rw [hsimp] at hmul
      rw [Rat.mul_comm (pow2 (-(k : Int))) (D : Rat)]
      exact hmul
    · rw [Rat.div_lt_iff hDpos]
      have hpos : 0 < pow2 (-(k : Int) + 1) := pow2_pos _
      have hDlow' : pow2 ((bitLenNat D : Int) - 1) ≤ (D : Rat) := hDlow
      have hmul := rat_mul_le_mul_right hpos hDlow'
      have hmul' : pow2 (-(k : Int) + 1) * pow2 ((bitLenNat D : Int) - 1) ≤
          pow2 (-(k : Int) + 1) * (D : Rat) := by
        rwa [Rat.mul_comm (pow2 ((bitLenNat D : Int) - 1)) (pow2 (-(k : Int) + 1)),
          Rat.mul_comm (D : Rat) (pow2 (-(k : Int) + 1))] at hmul
      have hcomb : pow2 (-(k : Int) + 1) * pow2 ((bitLenNat D : Int) - 1) =
          pow2 (bitLenNat N : Int) := by
        rw [← pow2_add]
        congr 1
        omega
      rw [hcomb] at hmul'
      exact rat_lt_le_trans hNup hmul'

theorem binadeIndex_eq_of_pow_bounds {q : Rat} {e : Int}
    (hlo : -1075 ≤ e) (hhi : e ≤ 1023)
    (hlt : q < roundThreshold)
    (h1 : pow2 e ≤ q) (h2 : q < pow2 (e + 1)) : binadeIndex q = e := by
  have hA : pow2 (-1075 : Int) ≤ q :=
    Rat.le_trans (pow2_mono hlo) h1
  have hlow := binadeIndex_lower hA
  have hup := binadeIndex_upper hlt
  by_cases hlt1 : e < binadeIndex q
  · have hle : e + 1 ≤ binadeIndex q := by omega
    have hm := pow2_mono hle
    exact False.elim ((Rat.not_le.mpr h2) (Rat.le_trans hm hlow))
  · by_cases hgt1 : binadeIndex q < e
    · have hle : binadeIndex q + 1 ≤ e := by omega
      have hm := pow2_mono hle
      exact False.elim ((Rat.not_le.mpr hup) (Rat.le_trans hm h1))
    · omega

theorem floor_ratio_shift_bounds {q : Rat} {e0 k : Int}
    (h1 : pow2 e0 ≤ q) (h2 : q < pow2 (e0 + 1)) :
    pow2 (e0 + k) ≤ q * pow2 k ∧ q * pow2 k < pow2 (e0 + k + 1) := by
  have hpos : 0 < pow2 k := pow2_pos k
  constructor
  · have hm := rat_mul_le_mul_right hpos h1
    have hl : pow2 e0 * pow2 k = pow2 (e0 + k) := (pow2_add e0 k).symm
    have hr : q * pow2 k = q * pow2 k := rfl
    -- hm: pow2 e0 * pow2 k ≤ q * pow2 k
    rw [hl] at hm
    exact hm
  · have hm := (Rat.mul_lt_mul_right hpos).mpr h2
    have hl : pow2 (e0 + 1) * pow2 k = pow2 (e0 + k + 1) := by
      rw [← pow2_add]
      congr 1
      omega
    rw [hl] at hm
    exact hm

theorem rat_frac_lt_one {r d : Nat} (hd : 0 < d) (hr : r < d) :
    (r : Rat) / (d : Rat) < 1 := by
  have hdpos : (0 : Rat) < (d : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hd)
  have hr' : (r : Rat) < (d : Rat) := rat_natCast_lt hr
  refine (Rat.div_lt_iff hdpos).mpr ?_
  rw [Rat.one_mul]
  exact hr'

theorem frac_two_cmp {r d r' d' : Nat} (hd : 0 < d) (hd' : 0 < d')
    (hfrac : (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat)) :
    (2 * r < d ↔ 2 * r' < d') ∧ (d < 2 * r ↔ d' < 2 * r') := by
  have hdpos : (0 : Rat) < (d : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hd)
  have hdpos' : (0 : Rat) < (d' : Rat) :=
    rat_natCast_pos (Nat.pos_iff_ne_zero.mp hd')
  have hL : ((2 * r : Nat) : Rat) / (d : Rat) =
      (2 : Rat) * ((r : Rat) / (d : Rat)) := by
    have h2 : ((2 * r : Nat) : Rat) = (2 : Rat) * (r : Rat) := by
      rw [rat_natCast_mul]; rfl
    rw [h2, Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have hR : ((2 * r' : Nat) : Rat) / (d' : Rat) =
      (2 : Rat) * ((r' : Rat) / (d' : Rat)) := by
    have h2 : ((2 * r' : Nat) : Rat) = (2 : Rat) * (r' : Rat) := by
      rw [rat_natCast_mul]; rfl
    rw [h2, Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have h2 : ((2 * r : Nat) : Rat) / (d : Rat) =
      ((2 * r' : Nat) : Rat) / (d' : Rat) := by
    rw [hL, hR, hfrac]
  have hltL : (2 * r < d) ↔ ((2 * r : Nat) : Rat) / (d : Rat) < 1 := by
    constructor
    · intro h
      refine (Rat.div_lt_iff hdpos).mpr ?_
      have h' : ((2 * r : Nat) : Rat) < (d : Rat) := rat_natCast_lt h
      rwa [Rat.one_mul]
    · intro h
      have h' := (Rat.div_lt_iff hdpos).mp h
      rw [Rat.one_mul] at h'
      exact rat_natCast_lt_iff.mpr h'
  have hltR : (2 * r' < d') ↔ ((2 * r' : Nat) : Rat) / (d' : Rat) < 1 := by
    constructor
    · intro h
      refine (Rat.div_lt_iff hdpos').mpr ?_
      have h' : ((2 * r' : Nat) : Rat) < (d' : Rat) := rat_natCast_lt h
      rwa [Rat.one_mul]
    · intro h
      have h' := (Rat.div_lt_iff hdpos').mp h
      rw [Rat.one_mul] at h'
      exact rat_natCast_lt_iff.mpr h'
  have hgtL : (d < 2 * r) ↔ 1 < ((2 * r : Nat) : Rat) / (d : Rat) := by
    constructor
    · intro h
      refine (Rat.lt_div_iff hdpos).mpr ?_
      have h' : (d : Rat) < ((2 * r : Nat) : Rat) := rat_natCast_lt h
      rwa [Rat.one_mul]
    · intro h
      have h' := (Rat.lt_div_iff hdpos).mp h
      rw [Rat.one_mul] at h'
      exact rat_natCast_lt_iff.mpr h'
  have hgtR : (d' < 2 * r') ↔ 1 < ((2 * r' : Nat) : Rat) / (d' : Rat) := by
    constructor
    · intro h
      refine (Rat.lt_div_iff hdpos').mpr ?_
      have h' : (d' : Rat) < ((2 * r' : Nat) : Rat) := rat_natCast_lt h
      rwa [Rat.one_mul]
    · intro h
      have h' := (Rat.lt_div_iff hdpos').mp h
      rw [Rat.one_mul] at h'
      exact rat_natCast_lt_iff.mpr h'
  constructor
  · rw [hltL, h2, ← hltR]
  · rw [hgtL, h2, ← hgtR]

theorem roundQuotRem_eq_of_frac_eq {q r d r' d' : Nat}
    (hd : 0 < d) (hd' : 0 < d') (hr : r < d) (hr' : r' < d')
    (hfrac : (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat)) :
    roundQuotRem q r d = roundQuotRem q r' d' := by
  obtain ⟨hlt, hgt⟩ := frac_two_cmp hd hd' hfrac
  unfold roundQuotRem
  by_cases h1 : 2 * r < d
  · have h1' : 2 * r' < d' := hlt.mp h1
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ 2 * r' < d' := fun hh => h1 (hlt.mpr hh)
    by_cases h2 : d < 2 * r
    · have h2' : d' < 2 * r' := hgt.mp h2
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
    · have h2' : ¬ d' < 2 * r' := fun hh => h2 (hgt.mpr hh)
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']

theorem rat_floor_decomp_unique {s : Rat} {q r d q' r' d' : Nat}
    (hd : 0 < d) (hd' : 0 < d') (hr : r < d) (hr' : r' < d')
    (h1 : s = (q : Rat) + (r : Rat) / (d : Rat))
    (h2 : s = (q' : Rat) + (r' : Rat) / (d' : Rat)) :
    q = q' ∧ (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat) := by
  have hfnonneg : 0 ≤ (r : Rat) / (d : Rat) := by
    rw [Rat.div_def]
    apply Rat.mul_nonneg (rat_natCast_nonneg r)
    exact Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (Nat.pos_iff_ne_zero.mp hd)))
  have hfnonneg' : 0 ≤ (r' : Rat) / (d' : Rat) := by
    rw [Rat.div_def]
    apply Rat.mul_nonneg (rat_natCast_nonneg r')
    exact Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (Nat.pos_iff_ne_zero.mp hd')))
  have hflt1 : (r : Rat) / (d : Rat) < 1 := rat_frac_lt_one hd hr
  have hflt1' : (r' : Rat) / (d' : Rat) < 1 := rat_frac_lt_one hd' hr'
  have hqle : (q : Rat) ≤ s := by
    rw [h1]
    have hh := (Rat.add_le_add_left (c := (q : Rat))).mpr hfnonneg
    rwa [Rat.add_zero] at hh
  have hsltq : s < (q : Rat) + 1 := by
    rw [h1]
    exact (Rat.add_lt_add_left (c := (q : Rat))).mpr hflt1
  have hqle' : (q' : Rat) ≤ s := by
    rw [h2]
    have hh := (Rat.add_le_add_left (c := (q' : Rat))).mpr hfnonneg'
    rwa [Rat.add_zero] at hh
  have hsltq' : s < (q' : Rat) + 1 := by
    rw [h2]
    exact (Rat.add_lt_add_left (c := (q' : Rat))).mpr hflt1'
  have hcast_succ : ∀ n : Nat, ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
    intro n
    rw [rat_natCast_add]
    rfl
  have hqq : q = q' := by
    by_cases hlt : q < q'
    · have hle : q + 1 ≤ q' := by omega
      have hleR : ((q + 1 : Nat) : Rat) ≤ (q' : Rat) := rat_natCast_le hle
      rw [hcast_succ] at hleR
      have hchain : (q : Rat) + 1 ≤ s := Rat.le_trans hleR hqle'
      exact False.elim ((Rat.not_le.mpr hsltq) hchain)
    · by_cases hgt : q' < q
      · have hle : q' + 1 ≤ q := by omega
        have hleR : ((q' + 1 : Nat) : Rat) ≤ (q : Rat) := rat_natCast_le hle
        rw [hcast_succ] at hleR
        have hchain : (q' : Rat) + 1 ≤ s := Rat.le_trans hleR hqle
        exact False.elim ((Rat.not_le.mpr hsltq') hchain)
      · omega
  have hfrac : (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat) := by
    have hh : (q : Rat) + (r : Rat) / (d : Rat) =
        (q : Rat) + (r' : Rat) / (d' : Rat) := by
      rw [← h1, h2, hqq]
    exact Rat.add_left_cancel (q : Rat) hh
  exact ⟨hqq, hfrac⟩

/-! ## Ordering and midpoint distance helpers -/

theorem rat_sub_neg_of_lt {a b : Rat} (h : a < b) : a - b < 0 := by
  have hh := (Rat.add_lt_add_right (a := a) (b := b) (c := -b)).mpr h
  rw [Rat.add_neg_cancel] at hh
  rwa [Rat.sub_eq_add_neg]

theorem absRat_of_nonpos {a : Rat} (h : a ≤ 0) : absRat a = -a := by
  have h1 := (Rat.add_le_add_right (a := a) (b := 0) (c := -a)).mpr h
  rw [Rat.add_neg_cancel, Rat.zero_add] at h1
  rw [← absRat_neg a, absRat_of_nonneg h1]

theorem rat_neg_lt_neg_of_lt {a b : Rat} (h : a < b) : -b < -a := by
  refine (Rat.lt_iff_sub_pos (-b) (-a)).mpr ?_
  have ident : -a - -b = b - a := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_neg]
    ac_rfl
  rw [ident]
  exact rat_sub_pos_of_lt h

theorem rat_two_mul_of_lt_mid {a b V : Rat} (hab : a < b) (hV : V < (a + b) / 2) :
    V + V < a + b := by
  have h2 : (0 : Rat) < 2 := by decide
  have h := (Rat.lt_div_iff h2).mp hV
  rwa [mul_two_eq_add] at h

theorem rat_two_mul_of_gt_mid {a b V : Rat} (hab : a < b) (hV : (a + b) / 2 < V) :
    a + b < V + V := by
  have h2 : (0 : Rat) < 2 := by decide
  have h := (Rat.div_lt_iff h2).mp hV
  rwa [mul_two_eq_add] at h

theorem rat_mid_lt_right {a b : Rat} (hab : a < b) : (a + b) / 2 < b := by
  have h2 : (0 : Rat) < 2 := by decide
  refine (Rat.div_lt_iff h2).mpr ?_
  have h2b : a + b < b + b := (Rat.add_lt_add_right (c := b)).mpr hab
  rwa [← mul_two_eq_add] at h2b

theorem rat_left_lt_mid {a b : Rat} (hab : a < b) : a < (a + b) / 2 := by
  have h2 : (0 : Rat) < 2 := by decide
  refine (Rat.lt_div_iff h2).mpr ?_
  have h2a : a + a < a + b := by
    have h := (Rat.add_lt_add_right (a := a) (b := b) (c := a)).mpr hab
    rwa [Rat.add_comm b a] at h
  rwa [← mul_two_eq_add] at h2a

theorem absRat_sub_lt_of_lt_mid {a b V : Rat} (hab : a < b)
    (hV : V < (a + b) / 2) : absRat (V - a) < absRat (V - b) := by
  have hlt2 : V + V < a + b := rat_two_mul_of_lt_mid hab hV
  have hVb : V < b := rat_lt_trans hV (rat_mid_lt_right hab)
  have habsR : absRat (V - b) = b - V := by
    rw [absRat_of_nonpos (Rat.le_of_lt (rat_sub_neg_of_lt hVb)), Rat.neg_sub]
  rw [habsR]
  by_cases hVa : V < a
  · have habsL : absRat (V - a) = a - V := by
      rw [absRat_of_nonpos (Rat.le_of_lt (rat_sub_neg_of_lt hVa)), Rat.neg_sub]
    rw [habsL]
    have hh := (Rat.add_lt_add_right (a := a) (b := b) (c := -V)).mpr hab
    simpa [Rat.sub_eq_add_neg] using hh
  · have hVa' : a ≤ V := Rat.not_lt.mp hVa
    have hnonneg : 0 ≤ V - a := by
      have hh := (Rat.add_le_add_right (a := a) (b := V) (c := -a)).mpr hVa'
      rw [Rat.add_neg_cancel] at hh
      simpa [Rat.sub_eq_add_neg] using hh
    rw [absRat_of_nonneg hnonneg]
    rw [Rat.lt_iff_sub_pos]
    have ident : (b - V) - (V - a) = (a + b) - (V + V) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      ac_rfl
    rw [ident, ← Rat.lt_iff_sub_pos]
    exact hlt2

theorem absRat_sub_lt_of_gt_mid {a b V : Rat} (hab : a < b)
    (hV : (a + b) / 2 < V) : absRat (V - b) < absRat (V - a) := by
  have hlt2 : a + b < V + V := rat_two_mul_of_gt_mid hab hV
  have haV : a < V := rat_lt_trans (rat_left_lt_mid hab) hV
  have habsR : absRat (V - a) = V - a := by
    have hnonneg : 0 ≤ V - a :=
      Rat.le_of_lt (rat_sub_pos_of_lt haV)
    rw [absRat_of_nonneg hnonneg]
  rw [habsR]
  by_cases hbV : b < V
  · have hnonneg : 0 ≤ V - b := Rat.le_of_lt (rat_sub_pos_of_lt hbV)
    rw [absRat_of_nonneg hnonneg]
    have hneg := rat_neg_lt_neg_of_lt hab -- -b < -a
    have hh := (Rat.add_lt_add_right (a := -b) (b := -a) (c := V)).mpr hneg
    -- V + -b < V + -a
    simpa [Rat.sub_eq_add_neg, Rat.add_comm] using hh
  · have hbV' : V ≤ b := Rat.not_lt.mp hbV
    have hnonpos : V - b ≤ 0 := by
      have hh := (Rat.add_le_add_right (a := V) (b := b) (c := -b)).mpr hbV'
      rw [Rat.add_neg_cancel] at hh
      simpa [Rat.sub_eq_add_neg] using hh
    rw [absRat_of_nonpos hnonpos, Rat.neg_sub]
    -- b - V < V - a
    rw [Rat.lt_iff_sub_pos]
    have ident : (V - a) - (b - V) = (V + V) - (a + b) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      ac_rfl
    rw [ident, ← Rat.lt_iff_sub_pos]
    exact hlt2

theorem absRat_sub_lt_of_mid_lt {a b V : Rat} (hab : a < b)
    (hV : V < (a + b) / 2) : absRat (V - a) < absRat (V - b) :=
  absRat_sub_lt_of_lt_mid hab hV

theorem absRat_sub_lt_of_lt_mid' {a b V : Rat} (hab : a < b)
    (hV : (a + b) / 2 < V) : absRat (V - b) < absRat (V - a) :=
  absRat_sub_lt_of_gt_mid hab hV

theorem rat_mid_le_mid_right {a b c : Rat} (hbc : b ≤ c) :
    (a + b) / 2 ≤ (a + c) / 2 := by
  have h2pos : (0 : Rat) < 2 := by decide
  have hsum : a + b ≤ a + c := (Rat.add_le_add_left (c := a)).mpr hbc
  by_cases hle : (a + b) / 2 ≤ (a + c) / 2
  · exact hle
  · exfalso
    have hlt : (a + c) / 2 < (a + b) / 2 := Rat.not_le.mp hle
    have hm := (Rat.mul_lt_mul_right h2pos).mpr hlt
    rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0),
        Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)] at hm
    exact (Rat.not_lt.mpr hsum) hm

theorem rat_mid_le_of_abs_sub_le {a b T : Rat} (hab : a < b)
    (h : absRat (T - b) ≤ absRat (T - a)) : (a + b) / 2 ≤ T := by
  by_cases hm : (a + b) / 2 ≤ T
  · exact hm
  · exfalso
    have hlt : T < (a + b) / 2 := Rat.not_le.mp hm
    have hstrict := absRat_sub_lt_of_lt_mid hab hlt
    exact (Rat.not_lt.mpr h) hstrict

theorem Binary64.toRat_sign_true_eq_neg (ex mx : Nat) :
    (Binary64.toRat ⟨true, ex, mx⟩) = -(Binary64.toRat ⟨false, ex, mx⟩) := by
  unfold Binary64.toRat
  dsimp only
  simp only [Bool.false_eq_true, ite_false, ite_true, Rat.neg_mul, Rat.one_mul]

theorem Binary64.toRat_nonneg_of_sign_false (x : Binary64) (hs : x.sign = false) :
    0 ≤ x.toRat := by
  cases x with | mk sx ex mx =>
  cases sx with
  | true => simp at hs
  | false =>
    by_cases hex : ex = 0
    · subst ex
      rw [subnormal_toRat mx]
      exact Rat.mul_nonneg (rat_natCast_nonneg mx) (Rat.le_of_lt (pow2_pos _))
    · have hex1 : 1 ≤ ex := by omega
      rw [normal_toRat ex mx hex1]
      exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt (pow2_pos _))

theorem Binary64.toRat_nonpos_of_sign_true (x : Binary64) (hs : x.sign = true) :
    x.toRat ≤ 0 := by
  cases x with | mk sx ex mx =>
  cases sx with
  | false => simp at hs
  | true =>
    rw [Binary64.toRat_sign_true_eq_neg ex mx]
    have hnn := Binary64.toRat_nonneg_of_sign_false ⟨false, ex, mx⟩ rfl
    have hh := (Rat.add_le_add_right (a := 0) (b := Binary64.toRat ⟨false, ex, mx⟩)
      (c := -(Binary64.toRat ⟨false, ex, mx⟩))).mpr hnn
    rw [Rat.add_neg_cancel, Rat.zero_add] at hh
    exact hh

theorem toRat_lt_of_posKey_lt {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false) (hk : x.posKey < y.posKey) :
    x.toRat < y.toRat :=
  (posKey_val_lt_iff hx hy hsx hsy).mp hk

theorem toRat_le_of_posKey_le {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false) (hk : x.posKey ≤ y.posKey) :
    x.toRat ≤ y.toRat := by
  rcases Nat.lt_or_eq_of_le hk with hlt | heq
  · exact Rat.le_of_lt (toRat_lt_of_posKey_lt hx hy hsx hsy hlt)
  · have xy : x = y := by
      have h1 := posOfKey_posKey hx hsx
      have h2 := posOfKey_posKey hy hsy
      have hk2 : Binary64.posKey x = Binary64.posKey y := heq
      have hh := congrArg Binary64.posOfKey hk2
      rw [h1, h2] at hh
      exact hh
    rw [xy]
    exact Rat.le_refl

theorem toRat_eq_of_posKey_eq {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false) (hk : x.posKey = y.posKey) :
    x = y := by
  have h1 := posOfKey_posKey hx hsx
  have h2 := posOfKey_posKey hy hsy
  have hh := congrArg Binary64.posOfKey hk
  rw [h1, h2] at hh
  exact hh

theorem finite_has_short_decimal {x : Binary64} (hx : x.Finite) (hs : x.sign = false) :
    ∃ D : Nat, D < 10 ^ 800 ∧ ∃ e : Int,
      (x.toRat) = (D : Rat) * pow10 e := by
  cases x with | mk sx ex mx =>
  cases sx with
  | true => simp at hs
  | false =>
    unfold Binary64.Finite at hx
    dsimp only at hx
    obtain ⟨hEx, hmx⟩ := hx
    by_cases hex : ex = 0
    · subst ex
      rw [subnormal_toRat mx]
      have hM : mx < 2 ^ 54 := by omega
      obtain ⟨D, hD, e, he⟩ := dyadic_has_short_decimal (M := mx) hM
        (K := -1074) (by decide) (by decide)
      exact ⟨D, hD, e, he⟩
    · have hex1 : 1 ≤ ex := by omega
      rw [normal_toRat ex mx hex1]
      have hM : 2 ^ 52 + mx < 2 ^ 54 := by
        have hm53 : 2 ^ 52 + mx < 2 ^ 53 := by omega
        have h54 : (2 : Nat) ^ 53 < 2 ^ 54 := by decide
        omega
      by_cases h2046 : ex = 2046
      · subst ex
        -- express with K = 970 and M' = 2 * (2^52 + mx)
        have hp : pow2 (((2046 : Nat) : Int) - 1075) =
            pow2 (970 : Int) * 2 := by
          have hsum : (((2046 : Nat) : Int) - 1075) = (970 : Int) + 1 := by omega
          rw [hsum, pow2_add]
          have h1 : pow2 (1 : Int) = 2 := by simpa using pow2_one
          rw [h1]
        have hcast2 : (((2 ^ 52 + mx) * 2 : Nat) : Rat) =
            ((2 ^ 52 + mx : Nat) : Rat) * 2 := by
          rw [rat_natCast_mul]
          rfl
        have hval : ((2 ^ 52 + mx : Nat) : Rat) *
            pow2 (((2046 : Nat) : Int) - 1075) =
            (((2 ^ 52 + mx) * 2 : Nat) : Rat) * pow2 (970 : Int) := by
          rw [hp, hcast2]
          rw [Rat.mul_comm (pow2 (970 : Int)) 2, ← Rat.mul_assoc]
        have hM2 : (2 ^ 52 + mx) * 2 < 2 ^ 54 := by
          have hm53 : 2 ^ 52 + mx < 2 ^ 53 := by omega
          have h54 : (2 : Nat) ^ 53 < 2 ^ 54 := by decide
          omega
        obtain ⟨D, hD, e, he⟩ := dyadic_has_short_decimal (M := (2^52+mx)*2) hM2
          (K := 970) (by decide) (by decide)
        exact ⟨D, hD, e, hval.trans he⟩
      · have hle : ex ≤ 2045 := by omega
        have hMok : 2 ^ 52 + mx < 2 ^ 54 := hM
        have hKlo : -1075 ≤ ((ex : Int) - 1075) := by omega
        have hKhi : ((ex : Int) - 1075) ≤ 970 := by omega
        obtain ⟨D, hD, e, he⟩ := dyadic_has_short_decimal (M := 2^52+mx)
          hMok (K := ((ex : Int) - 1075)) hKlo hKhi
        exact ⟨D, hD, e, he⟩

theorem no_finite_between_of_sticky {n : NumberLexeme} {y : Binary64}
    (hneg : n.neg = false) (hw : n.WellFormed) (hst : n.hasSticky = true)
    (hy : y.Finite) (hsy : y.sign = false) :
    ¬ (n.truncatedValue < y.toRat ∧
       y.toRat < n.truncatedValue + pow10 n.truncExp10) := by
  obtain ⟨D, hD, e, he⟩ := finite_has_short_decimal hy hsy
  have hshort : ∃ D : Nat, D < 10 ^ 800 ∧ ∃ e : Int,
      y.toRat = (D : Rat) * pow10 e := ⟨D, hD, e, he⟩
  have hV : n.truncatedValue =
      (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 := by
    unfold NumberLexeme.truncatedValue decimalValue
    rw [hneg]
    simp
  have hstep : ((digitsToNat n.keptDigits + 1 : Nat) : Rat) * pow10 n.truncExp10 =
      (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 +
        pow10 n.truncExp10 := by
    rw [rat_natCast_add, Rat.add_mul]
    have h1 : ((1 : Nat) : Rat) = (1 : Rat) := rfl
    rw [h1, Rat.one_mul]
  intro hbet
  rcases hshort with ⟨D', hD', e', hval⟩
  have hlo : (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 <
      (D' : Rat) * pow10 e' := by
    rw [← hV, ← hval]
    exact hbet.1
  have hhi : (D' : Rat) * pow10 e' <
      ((digitsToNat n.keptDigits + 1 : Nat) : Rat) * pow10 n.truncExp10 := by
    rw [← hval]
    have h2 := hbet.2
    rw [hV, ← hstep] at h2
    exact h2
  exact no_short_decimal_between (sticky_true_kept_lower hw hst)
    (sticky_true_kept_upper hw hst) hD' hlo hhi

theorem no_midpoint_between_of_sticky {n : NumberLexeme} {r : Rat}
    (hneg : n.neg = false) (hw : n.WellFormed) (hst : n.hasSticky = true)
    (hm : IsFiniteMidpoint r) :
    ¬ (n.truncatedValue < r ∧ r < n.truncatedValue + pow10 n.truncExp10) :=
  no_rounding_midpoint_sticky hneg hw hst (Or.inl hm)

theorem no_threshold_between_of_sticky {n : NumberLexeme}
    (hneg : n.neg = false) (hw : n.WellFormed) (hst : n.hasSticky = true) :
    ¬ (n.truncatedValue < roundThreshold ∧
       roundThreshold < n.truncatedValue + pow10 n.truncExp10) :=
  no_rounding_midpoint_sticky hneg hw hst (Or.inr rfl)

theorem truncatedValue_pos_of_neg_false {n : NumberLexeme}
    (hneg : n.neg = false) (hwf : n.WellFormed) (hm : n.mantissa ≠ 0) :
    0 < n.truncatedValue := by
  have hneSig : n.sigDigits ≠ [] := by
    intro h
    exact hm ((NumberLexeme.sigDigits_nil_iff_mantissa_zero hwf).mp h)
  cases hs : n.sigDigits with
  | nil => exact absurd hs hneSig
  | cons b rest =>
    have hbne : b ≠ 0x30 := stripLeadingZeros_head_ne hs
    have hdSig : ∀ c ∈ n.sigDigits, isDigit c = true :=
      stripLeadingZeros_all_digits (wellFormed_allDigits_digits hwf)
    have hdb : isDigit b = true := hdSig b (by rw [hs]; simp)
    have hbkept : b ∈ n.keptDigits := by
      unfold NumberLexeme.keptDigits
      rw [hs]
      simp
    have hdKept : ∀ c ∈ n.keptDigits, isDigit c = true := by
      intro c hc
      unfold NumberLexeme.keptDigits at hc
      exact hdSig c (List.mem_of_mem_take hc)
    have hposNat : 0 < digitsToNat n.keptDigits :=
      digitsToNat_pos_of_mem_ne hdKept hbkept hbne
    have hV : n.truncatedValue =
        (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 := by
      unfold NumberLexeme.truncatedValue decimalValue
      rw [hneg]
      simp
    rw [hV]
    exact Rat.mul_pos (rat_natCast_pos (Nat.ne_of_gt hposNat))
      (pow10_pos n.truncExp10)

theorem absRat_sub_lt_of_neg_sign {T V xv yv : Rat}
    (hTpos : 0 < T) (hTV : T < V) (hxnn : 0 ≤ xv) (hynp : yv ≤ 0)
    (hne : yv ≠ xv) (h : absRat (T - xv) ≤ absRat (T - yv)) :
    absRat (V - xv) < absRat (V - yv) := by
  have hyV : yv < V := by
    exact rat_lt_trans (rat_le_lt_trans hynp hTpos) hTV
  have hVyabs : absRat (V - yv) = V - yv := by
    rw [absRat_of_nonneg (Rat.le_of_lt (rat_sub_pos_of_lt hyV))]
  by_cases hVx : V ≤ xv
  · have hTx : T < xv := rat_lt_le_trans hTV hVx
    have h1 : absRat (T - xv) = xv - T := by
      rw [absRat_of_nonpos (Rat.le_of_lt (rat_sub_neg_of_lt hTx)), Rat.neg_sub]
    have hyT : yv < T := rat_le_lt_trans hynp hTpos
    have h2 : absRat (T - yv) = T - yv := by
      rw [absRat_of_nonneg (Rat.le_of_lt (rat_sub_pos_of_lt hyT))]
    have hle : xv - T ≤ T - yv := by
      have h' := h; rw [h1, h2] at h'; exact h'
    have hVxle : V - xv ≤ 0 := by
      have hh := (Rat.add_le_add_right (a := V) (b := xv) (c := -xv)).mpr hVx
      rw [Rat.add_neg_cancel] at hh
      simpa [Rat.sub_eq_add_neg] using hh
    have hVxabs : absRat (V - xv) = xv - V := by
      rw [absRat_of_nonpos hVxle, Rat.neg_sub]
    rw [hVxabs, hVyabs]
    have hstep1 : xv - V < xv - T := by
      have hneg := rat_neg_lt_neg_of_lt hTV -- -V < -T
      have hadd := (Rat.add_lt_add_left (a := -V) (b := -T) (c := xv)).mpr hneg
      simpa [Rat.sub_eq_add_neg] using hadd
    have hstep2 : xv - T ≤ T - yv := hle
    have hstep3 : T - yv < V - yv := by
      have hadd := (Rat.add_lt_add_right (a := T) (b := V) (c := -yv)).mpr hTV
      simpa [Rat.sub_eq_add_neg] using hadd
    exact rat_lt_trans (rat_lt_le_trans hstep1 hstep2) hstep3
  · have hxvV : xv < V := Rat.not_le.mp hVx
    have hVxabs : absRat (V - xv) = V - xv := by
      rw [absRat_of_nonneg (Rat.le_of_lt (rat_sub_pos_of_lt hxvV))]
    have hyvxv : yv < xv := by
      by_cases hlt : yv < xv
      · exact hlt
      · exfalso
        have hle : xv ≤ yv := Rat.not_lt.mp hlt
        have hle2 : yv ≤ xv := Rat.le_trans hynp hxnn
        have heq : xv = yv := Rat.le_antisymm hle hle2
        exact hne heq.symm
    rw [hVxabs, hVyabs]
    have hneg := rat_neg_lt_neg_of_lt hyvxv
    have hadd := (Rat.add_lt_add_left (a := -xv) (b := -yv) (c := V)).mpr hneg
    simpa [Rat.sub_eq_add_neg] using hadd

theorem isRNE_of_sticky_move {T V step : Rat} {x : Binary64}
    (hxfin : x.Finite) (hsx : x.sign = false)
    (hTpos : 0 < T) (hTV : T < V) (hVhi : V < T + step)
    (hnearest : ∀ y : Binary64, y.Finite →
      absRat (T - x.toRat) ≤ absRat (T - y.toRat))
    (hup : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x.posKey + 1 →
      T < (x.toRat + y.toRat) / 2)
    (hnoMid : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x.posKey + 1 →
      ¬ (T < (x.toRat + y.toRat) / 2 ∧
         (x.toRat + y.toRat) / 2 < T + step)) :
    IsRNE V x := by
  have hxnn : 0 ≤ x.toRat := Binary64.toRat_nonneg_of_sign_false x hsx
  have hstrict : ∀ y : Binary64, y.Finite → y.toRat ≠ x.toRat →
      absRat (V - x.toRat) < absRat (V - y.toRat) := by
    intro y hyfin hyne
    cases hys : y.sign with
    | true =>
      exact absRat_sub_lt_of_neg_sign hTpos hTV hxnn
        (Binary64.toRat_nonpos_of_sign_true y hys) hyne (hnearest y hyfin)
    | false =>
      by_cases hkl : y.posKey < x.posKey
      · have hyx : y.toRat < x.toRat :=
          toRat_lt_of_posKey_lt hyfin hxfin hys hsx hkl
        have hmidle : (y.toRat + x.toRat) / 2 ≤ T := by
          apply rat_mid_le_of_abs_sub_le hyx
          -- need abs(T - x) ≤ abs(T - y)
          exact hnearest y hyfin
        have hmidV : (y.toRat + x.toRat) / 2 < V := rat_le_lt_trans hmidle hTV
        exact absRat_sub_lt_of_gt_mid hyx hmidV
      · by_cases hkg : y.posKey = x.posKey
        · have hyeq : y = x := toRat_eq_of_posKey_eq hyfin hxfin hys hsx hkg
          subst hyeq
          exact False.elim (hyne rfl)
        · have hkgt : x.posKey < y.posKey := by omega
          have hxbound := posKey_lt_bound hxfin
          have hybound := posKey_lt_bound hyfin
          have hzbound : x.posKey + 1 < 2047 * 2 ^ 52 := by omega
          let z : Binary64 := Binary64.posOfKey (x.posKey + 1)
          have hzfin : z.Finite := posOfKey_finite (x.posKey + 1) hzbound
          have hzsign : z.sign = false := rfl
          have hzkey : z.posKey = x.posKey + 1 := posKey_posOfKey (x.posKey + 1)
          have hxzkey : x.posKey < z.posKey := by omega
          have hxy : x.toRat < y.toRat :=
            toRat_lt_of_posKey_lt hxfin hyfin hsx hys hkgt
          have hxz : x.toRat < z.toRat :=
            toRat_lt_of_posKey_lt hxfin hzfin hsx hzsign hxzkey
          have hzy : z.posKey ≤ y.posKey := by omega
          have hzyval : z.toRat ≤ y.toRat :=
            toRat_le_of_posKey_le hzfin hyfin hzsign hys hzy
          have hupz := hup z hzfin hzsign hzkey
          have hnoz := hnoMid z hzfin hzsign hzkey
          have hmidge : T + step ≤ (x.toRat + z.toRat) / 2 := by
            by_cases hlt : (x.toRat + z.toRat) / 2 < T + step
            · exfalso; exact hnoz ⟨hupz, hlt⟩
            · exact Rat.not_lt.mp hlt
          have hmidle2 : (x.toRat + z.toRat) / 2 ≤ (x.toRat + y.toRat) / 2 :=
            rat_mid_le_mid_right hzyval
          have hVmid : V < (x.toRat + y.toRat) / 2 :=
            rat_lt_le_trans hVhi (Rat.le_trans hmidge hmidle2)
          exact absRat_sub_lt_of_lt_mid hxy hVmid
  refine ⟨hxfin, ?_, ?_⟩
  · intro y hyfin
    by_cases hyx : y.toRat = x.toRat
    · rw [hyx]
      exact Rat.le_refl
    · exact Rat.le_of_lt (hstrict y hyfin hyx)
  · intro y hyfin hdist
    left
    by_cases hyx : y.toRat = x.toRat
    · exact hyx
    · exfalso
      have hs := hstrict y hyfin hyx
      rw [hdist] at hs
      exact Rat.lt_irrefl hs


/-! ## The C rounding decision (`bn_round` with sticky) -/

def roundValC (q r d : Nat) (sticky : Nat) : Nat :=
  if 2 * r > d then q + 1
  else if 2 * r < d then q
  else if sticky ≠ 0 then q + 1
  else if q % 2 = 1 then q + 1
  else q

theorem roundValC_sticky_zero_eq_roundQuotRem (q r d : Nat) :
    roundValC q r d 0 = roundQuotRem q r d := by
  unfold roundValC roundQuotRem
  by_cases hlt : 2 * r < d
  · have hgt : ¬ 2 * r > d := by omega
    simp [hlt, hgt]
  · by_cases hgt : d < 2 * r
    · have hgt' : 2 * r > d := by omega
      simp [hlt, hgt, hgt']
    · have hnotlt : ¬ 2 * r < d := hlt
      have hnotgt : ¬ d < 2 * r := hgt
      have h0 : ¬ ((0 : Nat) ≠ 0) := by intro h; exact h rfl
      by_cases hp : q % 2 = 0
      · have hodd : ¬ q % 2 = 1 := by omega
        simp [hnotlt, hnotgt, h0, hp, hodd]
      · have hodd : q % 2 = 1 := by omega
        simp [hnotlt, hnotgt, h0, hp, hodd]

theorem roundValC_sticky_one (q r d : Nat) :
    roundValC q r d 1 = if 2 * r < d then q else q + 1 := by
  unfold roundValC
  by_cases hlt : 2 * r < d
  · have hgt : ¬ 2 * r > d := by omega
    simp [hlt, hgt]
  · by_cases hgt : 2 * r > d
    · simp [hlt, hgt]
    · have h1 : (1 : Nat) ≠ 0 := by decide
      simp [hlt, hgt, h1]

theorem roundValC_one_eq_roundQuotRem_or {q r d : Nat} :
    (roundValC q r d 1 = roundQuotRem q r d) ∨
    (roundQuotRem q r d = q ∧ roundValC q r d 1 = q + 1 ∧ 2 * r = d ∧ q % 2 = 0) := by
  unfold roundValC roundQuotRem
  by_cases hlt : 2 * r < d
  · have hgt : ¬ 2 * r > d := by omega
    left
    simp [hlt, hgt]
  · by_cases hgt : d < 2 * r
    · have hgt' : 2 * r > d := by omega
      left
      simp [hlt, hgt, hgt']
    · have heq : 2 * r = d := by omega
      have hgt' : ¬ 2 * r > d := by omega
      have hnotlt : ¬ 2 * r < d := hlt
      have hnotgt : ¬ d < 2 * r := hgt
      have h1 : (1 : Nat) ≠ 0 := by decide
      by_cases hp : q % 2 = 0
      · right
        have hodd : ¬ q % 2 = 1 := by omega
        simp [hgt', hnotlt, h1, hnotgt, hp, hodd, heq]
      · left
        have hodd : q % 2 = 1 := by omega
        simp [hgt', hnotlt, h1, hnotgt, hp, hodd]

theorem normBitsC_eq_b64 (E mant : Nat) :
    (((E + 1023) <<< 52) ||| (mant &&& (2 ^ 52 - 1))) =
      b64Bits ⟨false, E + 1023, mant % 2 ^ 52⟩ := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hlow : mant % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hsum := Nat.two_pow_add_eq_or_of_lt (i := 52) (b := mant % 2 ^ 52)
    (a := E + 1023) hlow
  rw [Nat.shiftLeft_eq, Nat.mul_comm (E + 1023) (2 ^ 52)]
  rw [← hsum]
  rw [b64Bits_sign_false_mant, Nat.mul_comm (E + 1023) (2 ^ 52)]

theorem subnormalBitsC_eq_b64 (m : Nat) (hm : m ≤ 2 ^ 52) :
    (if m = 0 then 0 else if m ≥ 2 ^ 52 then 2 ^ 52 else m) =
      b64Bits (subnormalResult m) := by
  unfold subnormalResult
  by_cases h0 : m = 0
  · subst m
    simp [b64Bits]
  · by_cases h52 : m = 2 ^ 52
    · subst m
      simp [b64Bits, b64Bits_sign_false_mant]
    · have hm' : m < 2 ^ 52 := by omega
      have hnot : ¬ m ≥ 2 ^ 52 := by omega
      simp [h0, h52, hnot, b64Bits]

theorem or_sign63_eq_b64 {bits : Nat} (hb : bits < 2 ^ 63) :
    (bits ||| 2 ^ 63) = 2 ^ 63 + bits := by
  rw [Nat.or_two_pow_eq_add_of_lt hb, Nat.add_comm]

theorem b64Bits_false_lt_two63 {E mant : Nat} (hE : E ≤ 2046) (hm : mant < 2 ^ 52) :
    b64Bits ⟨false, E, mant⟩ < 2 ^ 63 := by
  rw [b64Bits_sign_false_mant]
  have h1 : E * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ hE
  have h2 : 2046 * 2 ^ 52 + mant < 2047 * 2 ^ 52 := by
    have h52 : (0 : Nat) < 2 ^ 52 := by decide
    have := Nat.add_lt_add_left hm (2046 * 2 ^ 52)
    rw [show 2046 * 2 ^ 52 + 2 ^ 52 = 2047 * 2 ^ 52 from by
      rw [← Nat.one_mul (2 ^ 52), ← Nat.add_mul]] at this
    exact this
  have h3 : 2047 * 2 ^ 52 < 2 ^ 63 := by decide
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 mant)
    (Nat.lt_of_lt_of_le h2 (Nat.le_of_lt h3))

theorem b64Bits_false_lt_two63_general {x : Binary64} (hx : x.Finite)
    (hs : x.sign = false) : b64Bits x < 2 ^ 63 := by
  cases x with | mk sx ex mx =>
  cases sx with
  | true => simp at hs
  | false =>
    unfold Binary64.Finite at hx
    dsimp only at hx
    obtain ⟨hE, hm⟩ := hx
    exact b64Bits_false_lt_two63 (E := ex) (mant := mx) (by omega) hm

/-- The value the rounding stage must return for a scanned lexeme: signed
    zero for a zero mantissa, otherwise nearest-even finite binary64. -/
def roundLexemeSpec (n : NumberLexeme) : Option Binary64 :=
  if n.mantissa = 0 then some ⟨n.neg, 0, 0⟩ else roundToBinary64 n.exactValue

/-- The binary64 bit pattern corresponding to `roundLexemeSpec`. -/
def roundLexemeBits (n : NumberLexeme) : Option Nat :=
  (roundLexemeSpec n).map b64Bits

/-! ## Scratch/bignum bridge and invariant -/

theorem F64ScratchAt.bnEmptyAt {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc} {o : Nat}
    (hm : m sp = some blk) (hscr : F64ScratchAt blk S)
    (hoSize : o + bnStructSize ≤ blk.length)
    (hfield : IntAt 4 blk (o + bnLenOff) 0) :
    BnAt m sp o [] := by
  have hfld : Fld32 blk (o + bnLenOff) 0 := by
    refine ⟨?_, ?_, by decide⟩
    · have := hfield.1; omega
    · exact hfield.2
  have hbody : BnBody blk o [] := by
    refine ⟨hoSize, by simp [bnCapLimbs], ?_, ?_⟩
    · intro i hi; simp at hi
    · intro i hi; simp at hi
  have hfields : BnFields blk o [] := ⟨hbody, by simpa [bnCapLimbs] using hfld⟩
  have hcanon : BnCanon [] := by simp [BnCanon]
  exact ⟨blk, hm, hfields, hcanon⟩

theorem F64ScratchAt.bnNumEmpty {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {n : NumberLexeme} (hm : m sp = some blk) (hscr : F64ScratchAt blk S)
    (hscan : ScanOf S n) : BnAt m sp 800 [] := by
  rcases hscan with ⟨_, _, _, _, _, _, _, _, _, hnum, hden, htmp⟩
  have hsz : (800 : Nat) + bnStructSize ≤ blk.length := by
    have h := hscr.hlen; simp only [F64ScratchSize, bnStructSize] at h ⊢; omega
  have hfield : IntAt 4 blk (800 + bnLenOff) 0 := by
    have hf := hscr.hfields .numLen
    simpa [F64Sc.get, F64Field.off, F64Field.width, bnLenOff, hnum] using hf
  exact F64ScratchAt.bnEmptyAt hm hscr hsz (by simpa [bnLenOff] using hfield)

theorem F64ScratchAt.bnDenEmpty {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {n : NumberLexeme} (hm : m sp = some blk) (hscr : F64ScratchAt blk S)
    (hscan : ScanOf S n) : BnAt m sp 1540 [] := by
  rcases hscan with ⟨_, _, _, _, _, _, _, _, _, hnum, hden, htmp⟩
  have hsz : (1540 : Nat) + bnStructSize ≤ blk.length := by
    have h := hscr.hlen; simp only [F64ScratchSize, bnStructSize] at h ⊢; omega
  have hfield : IntAt 4 blk (1540 + bnLenOff) 0 := by
    have hf := hscr.hfields .denLen
    have heq : (1540 : Nat) + bnLenOff = 2276 := by decide
    rw [heq]
    simpa [F64Sc.get, F64Field.off, F64Field.width, bnLenOff, hden] using hf
  exact F64ScratchAt.bnEmptyAt hm hscr hsz hfield

theorem F64ScratchAt.bnTmpEmpty {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {n : NumberLexeme} (hm : m sp = some blk) (hscr : F64ScratchAt blk S)
    (hscan : ScanOf S n) : BnAt m sp 2280 [] := by
  rcases hscan with ⟨_, _, _, _, _, _, _, _, _, hnum, hden, htmp⟩
  have hsz : (2280 : Nat) + bnStructSize ≤ blk.length := by
    have h := hscr.hlen; simp only [F64ScratchSize, bnStructSize] at h ⊢; omega
  have hfield : IntAt 4 blk (2280 + bnLenOff) 0 := by
    have hf := hscr.hfields .tmpLen
    have heq : (2280 : Nat) + bnLenOff = 3016 := by decide
    rw [heq]
    simpa [F64Sc.get, F64Field.off, F64Field.width, bnLenOff, htmp] using hf
  exact F64ScratchAt.bnEmptyAt hm hscr hsz hfield

theorem bnDisj_num_den (sp : Nat) : BnDisj sp 800 sp 1540 := by
  unfold BnDisj bnStructSize; omega

theorem bnDisj_num_tmp (sp : Nat) : BnDisj sp 800 sp 2280 := by
  unfold BnDisj bnStructSize; omega

theorem bnDisj_den_tmp (sp : Nat) : BnDisj sp 1540 sp 2280 := by
  unfold BnDisj bnStructSize; omega

/-- Memory outside the scratch block is unchanged, and the kept byte ranges
    `[0, 800)` (digits) and `[3020, block length)` (scalars) still match the
    original scratch block. -/
structure ScratchKeep (m0 m : Mem) (sp : Nat) (origBlk : Block) : Prop where
  memOnly : F64MemOnly m0 m sp
  keepBlk : ∃ blk : Block,
    m sp = some blk ∧ blk.length = origBlk.length ∧
    ∀ a n, (a + n ≤ 800 ∨ 3020 ≤ a) → a + n ≤ origBlk.length →
      List.take n (List.drop a blk) = List.take n (List.drop a origBlk)

theorem ScratchKeep.refl (m : Mem) (sp : Nat) (blk : Block) (hm : m sp = some blk) :
    ScratchKeep m m sp blk := by
  refine ⟨F64MemOnly.refl m sp, blk, hm, rfl, ?_⟩
  intro a n _ _; rfl

theorem ScratchKeep.step {m0 m m' : Mem} {sp : Nat} {origBlk : Block} {o : Nat}
    (hK : ScratchKeep m0 m sp origBlk) (hf : MemFrame m m' sp o)
    (ho1 : 800 ≤ o) (ho2 : o + bnStructSize ≤ 3020) :
    ScratchKeep m0 m' sp origBlk := by
  obtain ⟨hmo, blk, hm, hlen, hkeep⟩ := hK
  obtain ⟨hoth, hframe⟩ := hf
  obtain ⟨blk', hm', hsame⟩ := hframe blk hm
  refine ⟨?_, blk', hm', ?_, ?_⟩
  · intro x hx
    rw [hoth x hx]
    exact hmo x hx
  · rw [hsame.1, hlen]
  · intro a n hdisj hle
    have hstep : List.take n (List.drop a blk') = List.take n (List.drop a blk) := by
      apply hsame.take_drop
      rcases hdisj with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hstep]
    exact hkeep a n hdisj hle

theorem ScratchKeep.spliceBlock {m0 m : Mem} {sp : Nat} {origBlk blk : Block} {o : Nat} {bs : Block}
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (ho1 : 800 ≤ o) (ho2 : o + bs.length ≤ 3020) (hlen : o + bs.length ≤ blk.length) :
    ScratchKeep m0 (m.upd sp (splice blk o bs)) sp origBlk := by
  obtain ⟨hmo, blk0, hm0, hlen0, hkeep⟩ := hK
  have hblkeq : blk0 = blk := Option.some.inj (hm0.symm.trans hm)
  subst blk0
  have hsame : BlockSameOutside blk (splice blk o bs) o (o + bs.length) := by
    have hbase := BlockSameOutside.refl blk o (o + bs.length)
    have hsp := hbase.splice (blk := blk) (blk' := blk) (q := o) (bs := bs)
      (by omega) (by omega) hlen
    exact hsp
  refine ⟨?_, splice blk o bs, Mem.upd_same m sp _, ?_, ?_⟩
  · intro x hx
    rw [Mem.upd_ne _ _ hx]
    exact hmo x hx
  · rw [splice_length blk o bs hlen, hlen0]
  · intro a n hdisj hle
    have hstep : List.take n (List.drop a (splice blk o bs)) =
        List.take n (List.drop a blk) := by
      apply hsame.take_drop
      rcases hdisj with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hstep]
    exact hkeep a n hdisj hle

theorem F64MemOnly.trans {m0 m1 m2 : Mem} {sp : Nat}
    (h1 : F64MemOnly m0 m1 sp) (h2 : F64MemOnly m1 m2 sp) :
    F64MemOnly m0 m2 sp :=
  fun x hx => (h2 x hx).trans (h1 x hx)

/-! ## Local-0 scratch access helpers -/

theorem evField0Ptr {lc : Locals} {m : Mem} {ro : Bool} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o : Nat}
    (ho : o ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o) :=
  by simpa using evFieldPtr lc m ro 0 sp 0 blk h0 hm o (by simpa using ho)

theorem evLoad0I32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o v : Nat}
    (hq : o + 4 ≤ blk.length) (hv : v < 4294967296)
    (he : List.take 4 (List.drop o blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) o))
      (.int IntTy.i32 v) :=
  EvE.load (evField0Ptr (ro := false) h0 hm (o := o) (by omega))
    (loadIntAt m sp o blk IntTy.i32 4 v rfl hm hq hv he)

theorem evLoad0U64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o v : Nat}
    (hq : o + 8 ≤ blk.length) (hv : v < 18446744073709551616)
    (he : List.take 8 (List.drop o blk) = encodeLE 8 v) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) o))
      (.int IntTy.u64 v) :=
  EvE.load (evField0Ptr (ro := false) h0 hm (o := o) (by omega))
    (loadIntAt m sp o blk IntTy.u64 8 v rfl hm hq hv he)

theorem exsStore0I32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o v : Nat}
    (ho : o + 4 ≤ blk.length) {e : Expr}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i32) (.field (.var 0) o) e) .normal
      ⟨lc, m.upd sp (splice blk o (encodeLE 4 v)), false⟩ :=
  ExS.store (evField0Ptr (ro := false) h0 hm (o := o) (by omega)) he rfl
    (store_int m sp o blk hm IntTy.i32 v ho)

theorem exsStore0U64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o v : Nat}
    (ho : o + 8 ≤ blk.length) {e : Expr}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.u64) (.field (.var 0) o) e) .normal
      ⟨lc, m.upd sp (splice blk o (encodeLE 8 v)), false⟩ :=
  ExS.store (evField0Ptr (ro := false) h0 hm (o := o) (by omega)) he rfl
    (store_int m sp o blk hm IntTy.u64 v ho)

theorem exsStore0NestedI32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) {o1 o2 v : Nat}
    (ho : o1 + o2 + 4 ≤ blk.length) {e : Expr}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i32) (.field (.field (.var 0) o1) o2) e) .normal
      ⟨lc, m.upd sp (splice blk (o1 + o2) (encodeLE 4 v)), false⟩ := by
  have hf1 := evField0Ptr (ro := false) h0 hm (o := o1) (by omega)
  have haddr : EvE Gen.prog ⟨lc, m, false⟩
      (.field (.field (.var 0) o1) o2) (.ptr sp (o1 + o2)) := by
    refine EvE.field hf1 ?_
    simp [ptrAddN, hm, show o1 + o2 ≤ blk.length by omega]
  exact ExS.store haddr he rfl (store_int m sp (o1 + o2) blk hm IntTy.i32 v ho)

/-! ## Statement-level calls to the bignum helpers -/

theorem evField0Bn {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat} {ws : List Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (hAt : BnAt m sp o ws) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o) := by
  rcases hAt with ⟨blk, hm, hf, _⟩
  exact evField0Ptr (ro := ro) h0 hm (o := o) (by have := hf.1.1; omega)

theorem exsCall_bn_zero {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat} {ws : List Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (hAt : BnAt m sp o ws) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩ (.call none 82 [(.field (.var 0) o)]) .normal
        ⟨lc, m', ro⟩ ∧ BnAt m' sp o [] ∧ MemFrame m m' sp o := by
  have harg := evField0Bn (ro := ro) h0 hAt
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [(.field (.var 0) o)] [.ptr sp o] :=
    EvArgs.cons harg EvArgs.nil
  obtain ⟨m', hbody, hAt', hfrm⟩ :=
    tg3json__bn_zero_correct (frameLocals [0] [.ptr sp o]) m ro sp o ws
      rfl hAt hro
  refine ⟨m', ExS.call (f := 82) (fn := Gen.tg3json__bn_zero) hargs rfl rfl hbody
    (Or.inl rfl), hAt', hfrm⟩

theorem exsCall_bn_copy {lc : Locals} {m : Mem} {ro : Bool} {sp od os : Nat}
    {wd ws : List Nat}
    (hdst : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) od) (.ptr sp od))
    (hsrc : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) os) (.ptr sp os))
    (hD : BnAt m sp od wd) (hS : BnAt m sp os ws)
    (hdisj : BnDisj sp od sp os) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call none 84 [(.field (.var 0) od), (.field (.var 0) os)]) .normal
        ⟨lc, m', ro⟩ ∧ BnAt m' sp od ws ∧ BnAt m' sp os ws ∧
      MemFrame m m' sp od := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) od), (.field (.var 0) os)] [.ptr sp od, .ptr sp os] :=
    EvArgs.cons hdst (EvArgs.cons hsrc EvArgs.nil)
  obtain ⟨lc', m', hbody, hD', hS', hfrm⟩ :=
    tg3json__bn_copy_correct (frameLocals [0, 1] [.ptr sp od, .ptr sp os]) m ro
      sp od sp os wd ws rfl rfl
      hD hS hdisj hro
  refine ⟨m', ExS.call (f := 84) (fn := Gen.tg3json__bn_copy) hargs rfl rfl hbody
    (Or.inl rfl), hD', hS', hfrm⟩

theorem exsCall_bn_mul {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {small d : Nat} {arg1 : Expr}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ arg1 (.int IntTy.u32 small))
    (hAt : BnAt m sp o ws) (hsmall : small < 4294967296) (hsmallnz : small ≠ 0)
    (hfit : mulFits ws small) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 85 [(.field (.var 0) o), arg1]) .normal
        ⟨lc.upd d (.int IntTy.i32 1), m', ro⟩ ∧
      BnAt m' sp o (mulResult ws small) ∧
      bnVal (mulResult ws small) = bnVal ws * small ∧ MemFrame m m' sp o := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o), arg1] [.ptr sp o, .int IntTy.u32 small] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', hbody, hAt', hval, hfrm⟩ :=
    tg3json__bn_mul_small_correct (frameLocals [0, 1] [.ptr sp o, .int IntTy.u32 small])
      m ro sp o ws small rfl rfl
      hAt hsmall hsmallnz hfit hro
  refine ⟨m', ExS.call_dst (d := d) (f := 85) (fn := Gen.tg3json__bn_mul_small)
    hargs rfl rfl hbody, hAt', hval, hfrm⟩

theorem exsCall_bn_add {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {v d : Nat} {arg1 : Expr}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ arg1 (.int IntTy.u32 v))
    (hAt : BnAt m sp o ws) (hv : v < 4294967296)
    (hfit : addFits ws v) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 86 [(.field (.var 0) o), arg1]) .normal
        ⟨lc.upd d (.int IntTy.i32 1), m', ro⟩ ∧
      BnAt m' sp o (addResult ws v) ∧
      bnVal (addResult ws v) = bnVal ws + v ∧ MemFrame m m' sp o := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o), arg1] [.ptr sp o, .int IntTy.u32 v] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', hbody, hAt', hval, hfrm⟩ :=
    tg3json__bn_add_small_correct (frameLocals [0, 1] [.ptr sp o, .int IntTy.u32 v])
      m ro sp o ws v rfl rfl
      hAt hv hfit hro
  refine ⟨m', ExS.call_dst (d := d) (f := 86) (fn := Gen.tg3json__bn_add_small)
    hargs rfl rfl hbody, hAt', hval, hfrm⟩

theorem exsCall_bn_mul_fail {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {small d : Nat} {arg1 : Expr}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ arg1 (.int IntTy.u32 small))
    (hAt : BnAt m sp o ws) (hsmall : small < 4294967296)
    (hnotfit : ¬ mulFits ws small) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 85 [(.field (.var 0) o), arg1]) .normal
        ⟨lc.upd d (.int IntTy.i32 0), m', ro⟩ ∧ MemFrame m m' sp o := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o), arg1] [.ptr sp o, .int IntTy.u32 small] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', hbody, blk', hm', hf', hfrm⟩ :=
    tg3json__bn_mul_small_fail (frameLocals [0, 1] [.ptr sp o, .int IntTy.u32 small])
      m ro sp o ws small rfl rfl
      hAt hsmall hnotfit hro
  refine ⟨m', ExS.call_dst (d := d) (f := 85) (fn := Gen.tg3json__bn_mul_small)
    hargs rfl rfl hbody, hfrm⟩

theorem exsCall_bn_add_fail {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {v d : Nat} {arg1 : Expr}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ arg1 (.int IntTy.u32 v))
    (hAt : BnAt m sp o ws) (hv : v < 4294967296)
    (hnotfit : ¬ addFits ws v) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 86 [(.field (.var 0) o), arg1]) .normal
        ⟨lc.upd d (.int IntTy.i32 0), m', ro⟩ ∧ MemFrame m m' sp o := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o), arg1] [.ptr sp o, .int IntTy.u32 v] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', hbody, blk', hm', hf', hfrm⟩ :=
    tg3json__bn_add_small_fail (frameLocals [0, 1] [.ptr sp o, .int IntTy.u32 v])
      m ro sp o ws v rfl rfl
      hAt hv hnotfit hro
  refine ⟨m', ExS.call_dst (d := d) (f := 86) (fn := Gen.tg3json__bn_add_small)
    hargs rfl rfl hbody, hfrm⟩

theorem exsCall_bn_bitlen {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {d : Nat}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (hAt : BnAt m sp o ws) (hro : ro = false) :
    ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 87 [(.field (.var 0) o)]) .normal
        ⟨lc.upd d (.int IntTy.i32 (bnBitLen ws)), m, ro⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o)] [.ptr sp o] :=
    EvArgs.cons harg0 EvArgs.nil
  obtain ⟨lc', hbody⟩ :=
    tg3json__bn_bitlen_correct (frameLocals [0] [.ptr sp o]) m ro sp o ws
      rfl hAt hro
  exact ExS.call_dst (d := d) (f := 87) (fn := Gen.tg3json__bn_bitlen)
    hargs rfl rfl hbody

/-! ## Rounding loop syntax and small arithmetic helpers -/

def rL0Cond : Expr :=
  .land (.bin .lt (some ⟨32, true⟩) (.var 15)
      (.const (.int ⟨32, true⟩ 9)))
    (.bin .lt (some ⟨32, true⟩)
      (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15))
      (.load (.int ⟨32, true⟩) (.field (.var 0) 3024)))

def rL0Body : Stmt :=
  .seq
    (.set 13 (.bin .add (some ⟨32, false⟩)
      (.bin .mul (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 10)))
      (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩)
          (.index (.field (.var 0) 0)
            (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15)) 1)))
        (.const (.int ⟨32, true⟩ 48))))))
    (.seq
      (.set 14 (.cast ⟨32, false⟩ (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 10))))))
      (.set 15 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 15))
        (.const (.int ⟨32, true⟩ 1))))))

def rL0Stmt : Stmt := .loop (.ite rL0Cond rL0Body .brk) .skip

theorem rLoop0_eq : Gen.tg3json__f64_round_loop0 = rL0Stmt := rfl

def rL1Cond : Expr :=
  .bin .lt (some ⟨32, true⟩) (.var 9)
    (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))

def rL2Cond : Expr :=
  .bin .lt (some ⟨32, true⟩) (.var 9) (.var 3)

def rL3Cond : Expr :=
  .bin .lt (some ⟨32, true⟩) (.var 9)
    (.un .neg ⟨32, true⟩ (.var 3))

def rLoopStep : Stmt :=
  .set 9 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 9)) (.const (.int ⟨32, true⟩ 1))))

def rL1Init : Stmt :=
  .seq
    (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
    (.seq
      (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.set 15 (.const (.int ⟨32, true⟩ 0))))

def rL1Mul : Stmt :=
  .call (some 10) 85 [(.field (.var 0) 800), (.var 14)]

def rL1Ite1 : Stmt :=
  .ite (.un .lnot ⟨32, true⟩ (.var 10))
    (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip

def rL1Add : Stmt :=
  .call (some 10) 86 [(.field (.var 0) 800), (.var 13)]

def rL1Ite2 : Stmt :=
  .ite (.un .lnot ⟨32, true⟩ (.var 10))
    (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip

def rL1Set9 : Stmt :=
  .set 9 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 9))
    (.cast ⟨32, true⟩ (.var 15))))

def rL1Body : Stmt :=
  .seq
    (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
    (.seq
      (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.seq
        (.set 15 (.const (.int ⟨32, true⟩ 0)))
        (.seq Gen.tg3json__f64_round_loop0
          (.seq rL1Mul
            (.seq rL1Ite1
              (.seq rL1Add
                (.seq rL1Ite2 rL1Set9)))))))

def rL1Stmt : Stmt := .loop (.ite rL1Cond rL1Body .brk) .skip

theorem rLoop1_eq : Gen.tg3json__f64_round_loop1 = rL1Stmt := rfl

def rL2Body : Stmt :=
  .seq
    (.call (some 10) 85 [(.field (.var 0) 800), (.const (.int ⟨32, false⟩ 5))])
    (.ite (.un .lnot ⟨32, true⟩ (.var 10))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)

def rL2Stmt : Stmt := .loop (.ite rL2Cond rL2Body .brk) rLoopStep

theorem rLoop2_eq : Gen.tg3json__f64_round_loop2 = rL2Stmt := rfl

def rL3Body : Stmt :=
  .seq
    (.call (some 10) 85 [(.field (.var 0) 1540), (.const (.int ⟨32, false⟩ 5))])
    (.ite (.un .lnot ⟨32, true⟩ (.var 10))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)

def rL3Stmt : Stmt := .loop (.ite rL3Cond rL3Body .brk) rLoopStep

theorem rLoop3_eq : Gen.tg3json__f64_round_loop3 = rL3Stmt := rfl

theorem byteI32_digit_eq {c : UInt8} (hlo : 48 ≤ c.toNat) (hhi : c.toNat ≤ 57) :
    byteI32 c = c.toNat := by
  unfold byteI32
  have hlt128 : c.toNat < 128 := by omega
  have ht : IntTy.i8.toInt c.toNat = (c.toNat : Int) := by
    rw [i8_toInt_eq c.toNat (UInt8.toNat_lt c)]
    simp [hlt128]
  have hc32 : (c.toNat : Int) < 4294967296 := by omega
  have hm : (IntTy.i32.modulus : Int) = 4294967296 := by decide
  have hz : ((c.toNat : Int) % (4294967296 : Int)) = (c.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) hc32
  unfold IntTy.wrap
  rw [ht, hm, hz]
  exact Int.toNat_natCast c.toNat

theorem digitsToNat_append_single (bs : Bytes) (c : UInt8) :
    digitsToNat (bs ++ [c]) = digitsToNat bs * 10 + digitVal c := by
  rw [digitsToNat_append]
  simp [digitsToNat, digitVal]

theorem digitsToNat_drop_take_digit {ds : Bytes} {i k : Nat} {c : UInt8}
    (hk : i + k < ds.length) (hc : ds[i + k]? = some c) :
    digitsToNat ((ds.drop i).take (k + 1)) =
      digitsToNat ((ds.drop i).take k) * 10 + digitVal c := by
  have hget : (ds.drop i)[k]? = some c := by
    rw [List.getElem?_drop]
    exact hc
  rw [List.take_succ, hget]
  simp [digitsToNat_append_single]

theorem digitVal_eq_nat_sub {c : UInt8} (hlo : 48 ≤ c.toNat) :
    digitVal c = c.toNat - 48 := by
  unfold digitVal; rfl

theorem evLoad0ScratchI32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) f.off))
      (.int IntTy.i32 (F64Sc.get S f)) := by
  have hbound : f.off + 4 ≤ blk.length := by
    have := (h.hfields f).1; omega
  exact EvE.load (evField0Ptr (ro := false) h0 hm (o := f.off) (by omega))
    (loadIntAt m sp f.off blk IntTy.i32 4 (F64Sc.get S f) rfl hm
      hbound (by simpa [hf] using h.hwf.2 f)
      (by simpa [hf] using (h.hfields f).2))

theorem evLoad0ScratchU64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) f.off))
      (.int IntTy.u64 (F64Sc.get S f)) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (h.hfields f).1; omega
  exact EvE.load (evField0Ptr (ro := false) h0 hm (o := f.off) (by omega))
    (loadIntAt m sp f.off blk IntTy.u64 8 (F64Sc.get S f) rfl hm
      hbound (by simpa [hf] using h.hwf.2 f)
      (by simpa [hf] using (h.hfields f).2))

theorem ev_rL0Cond {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {i k : Nat}
    (h0 : lc 0 = some (.ptr sp 0))
    (h9 : lc 9 = some (.int IntTy.i32 i))
    (h15 : lc 15 = some (.int IntTy.i32 k))
    (hm : m sp = some blk) (hblkLen : blk.length = F64ScratchSize)
    (hndBytes : List.take 4 (List.drop 3024 blk) = encodeLE 4 S.ndig)
    (hi31 : i < 2147483648) (hk31 : k < 2147483648)
    (hik31 : i + k < 2147483648) (hnd31 : S.ndig < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ rL0Cond
      (boolVal (decide (k < 9) && decide (i + k < S.ndig))) := by
  let s0 : State := ⟨lc, m, false⟩
  have hlt1 := EvE.bin (EvE.var (p := Gen.prog) (s := s0) h15)
    (EvE.const (.int IntTy.i32 9))
    (evalBin_lt_i32_small k 9 hk31 (by decide))
  have hsum := EvE.bin (EvE.var (p := Gen.prog) (s := s0) h9)
    (EvE.var (p := Gen.prog) (s := s0) h15)
    (bnEvalBin_add_i32 i k hi31 hk31 hik31)
  have hbound : 3024 + 4 ≤ blk.length := by
    have h := hblkLen
    simp [F64ScratchSize] at h
    omega
  have hvnd : S.ndig < 4294967296 := by omega
  have hnd0 := evLoad0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (o := 3024) (v := S.ndig) h0 hm hbound hvnd hndBytes
  have hnd' : EvE Gen.prog s0
      (.load (.int IntTy.i32) (.field (.var 0) 3024))
      (.int IntTy.i32 S.ndig) := by
    simpa [s0] using hnd0
  have hlt2 := EvE.bin hsum hnd'
    (evalBin_lt_i32_small (i + k) S.ndig hik31 hnd31)
  exact evLandBool lc m false
    (.bin .lt (some ⟨32, true⟩) (.var 15) (.const (.int ⟨32, true⟩ 9)))
    (.bin .lt (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15))
      (.load (.int ⟨32, true⟩) (.field (.var 0) 3024)))
    (decide (k < 9)) (decide (i + k < S.ndig)) hlt1 hlt2

theorem ev_rL0DigitByte {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {i k : Nat} {c : UInt8}
    (h0 : lc 0 = some (.ptr sp 0))
    (h9 : lc 9 = some (.int IntTy.i32 i))
    (h15 : lc 15 = some (.int IntTy.i32 k))
    (hm : m sp = some blk)
    (hi31 : i < 2147483648) (hk31 : k < 2147483648)
    (hik31 : i + k < 2147483648) (hblen : i + k < blk.length)
    (hc : blk[i + k]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩)
        (.index (.field (.var 0) 0)
          (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15)) 1)))
      (.int IntTy.i32 (byteI32 c)) := by
  let s0 : State := ⟨lc, m, false⟩
  have hsum := EvE.bin (EvE.var (p := Gen.prog) (s := s0) h9)
    (EvE.var (p := Gen.prog) (s := s0) h15)
    (bnEvalBin_add_i32 i k hi31 hk31 hik31)
  have hbase : EvE Gen.prog s0 (.field (.var 0) 0) (.ptr sp 0) :=
    evField0Ptr (ro := false) h0 hm (o := 0) (by omega)
  have hik32 : i + k < 4294967296 := by omega
  have hsign : IntTy.toInt IntTy.i32 (i + k) = ((i + k : Nat) : Int) :=
    toInt_i32_lit (i + k) hik31
  have hidx := evIndexPtrSignedExpr lc m false sp 0 blk
    (.field (.var 0) 0)
    (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15))
    (i + k) (i + k) 1 hbase hsum hik32 hsign (by omega) hm
  have hldEq : load m (Ty.int IntTy.i8) (.ptr sp (0 + (i + k) * 1)) =
      Res.ok (.int IntTy.i8 c.toNat) := by
    simpa using load_i8_byte m sp blk (i + k) c hm (by omega) hc
  have hload := EvE.load (p := Gen.prog) (s := s0) hidx hldEq
  exact EvE.cast (p := Gen.prog) (s := s0) hload
    (evalCast_i32_i8 c.toNat (UInt8.toNat_lt c))

theorem exs_rL0OneStep {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {i k chunk scale : Nat} {c : UInt8}
    (h0 : lc 0 = some (.ptr sp 0))
    (h9 : lc 9 = some (.int IntTy.i32 i))
    (h13 : lc 13 = some (.int IntTy.u32 chunk))
    (h14 : lc 14 = some (.int IntTy.u32 scale))
    (h15 : lc 15 = some (.int IntTy.i32 k))
    (hm : m sp = some blk)
    (hi31 : i < 2147483648) (hk8 : k < 9)
    (hik31 : i + k < 2147483648)
    (hblen : i + k < blk.length)
    (hc : blk[i + k]? = some c)
    (hc48 : 48 ≤ c.toNat) (hc57 : c.toNat ≤ 57)
    (hchunk32 : chunk < 4294967296) (hscale32 : scale < 4294967296)
    (hchunk10 : chunk * 10 + (c.toNat - 48) < 4294967296)
    (hscale10 : scale * 10 < 4294967296)
    (hk1 : k + 1 < 2147483648) :
    ExS Gen.prog ⟨lc, m, false⟩ rL0Body .normal
      ⟨((lc.upd 13 (.int IntTy.u32 (chunk * 10 + (c.toNat - 48)))).upd 14
          (.int IntTy.u32 (scale * 10))).upd 15 (.int IntTy.i32 (k + 1)), m, false⟩ := by
  let s0 : State := ⟨lc, m, false⟩
  have hbyte := ev_rL0DigitByte (lc := lc) (m := m) (sp := sp) (blk := blk)
    h0 h9 h15 hm hi31 (by omega) hik31 hblen hc
  have hbd := byteI32_digit_eq hc48 hc57
  have hsub0 := EvE.bin hbyte (EvE.const (.int IntTy.i32 48))
    (bnEvalBin_sub_i32 (byteI32 c) 48 (by rw [hbd]; omega) (by decide)
      (by rw [hbd]; omega))
  have hsub : EvE Gen.prog s0
      (.bin .sub (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩)
          (.index (.field (.var 0) 0)
            (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15)) 1)))
        (.const (.int ⟨32, true⟩ 48)))
      (.int IntTy.i32 (c.toNat - 48)) := by
    rw [hbd] at hsub0
    exact hsub0
  have hcast := EvE.cast (p := Gen.prog) (s := s0) hsub
    (bnCast_u32_i32 (c.toNat - 48) (by omega))
  have h13s : s0.locals 13 = some (.int IntTy.u32 chunk) := by simpa [s0] using h13
  have hmul := EvE.bin (p := Gen.prog) (s := s0)
    (EvE.var (p := Gen.prog) (s := s0) h13s) (EvE.const (.int IntTy.u32 10))
    (bnEvalBin_mul_u32 chunk 10 hchunk32 (by decide) (by omega))
  have hadd := EvE.bin (p := Gen.prog) (s := s0) hmul hcast
    (bnEvalBin_add_u32 (chunk * 10) (c.toNat - 48) (by omega) (by omega) hchunk10)
  have hset13 := ExS.set (p := Gen.prog) (s := s0) (i := 13) hadd
  let lcA : Locals := lc.upd 13 (.int IntTy.u32 (chunk * 10 + (c.toNat - 48)))
  have hset13' : ExS Gen.prog s0
      (.set 13 (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 10)))
        (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩)
            (.index (.field (.var 0) 0)
              (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15)) 1)))
          (.const (.int ⟨32, true⟩ 48))))))
      .normal ⟨lcA, m, false⟩ := by
    simpa [s0, lcA, IntTy.u32] using hset13
  let sA : State := ⟨lcA, m, false⟩
  have h14A : sA.locals 14 = some (.int IntTy.u32 scale) := by
    simpa [sA, lcA] using h14
  have hvar14 := EvE.var (p := Gen.prog) (s := sA) h14A
  have hcast14 := EvE.cast (p := Gen.prog) (s := sA) hvar14
    (bnCast_u32_u32 scale hscale32)
  have hconst10 := EvE.cast (p := Gen.prog) (s := sA)
    (EvE.const (.int IntTy.u32 10)) (bnCast_u32_u32 10 (by decide))
  have hmul14 := EvE.bin (p := Gen.prog) (s := sA) hcast14 hconst10
    (bnEvalBin_mul_u32 scale 10 hscale32 (by decide) hscale10)
  have hcast14o := EvE.cast (p := Gen.prog) (s := sA) hmul14
    (bnCast_u32_u32 (scale * 10) (by omega))
  have hset14 := ExS.set (p := Gen.prog) (s := sA) (i := 14) hcast14o
  let lcB : Locals := lcA.upd 14 (.int IntTy.u32 (scale * 10))
  have hset14' : ExS Gen.prog sA
      (.set 14 (.cast ⟨32, false⟩ (.bin .mul (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 10))))))
      .normal ⟨lcB, m, false⟩ := by
    simpa [sA, lcB, IntTy.u32] using hset14
  let sB : State := ⟨lcB, m, false⟩
  have h15B : sB.locals 15 = some (.int IntTy.i32 k) := by
    simpa [sB, lcB, lcA] using h15
  have hvar15 := EvE.var (p := Gen.prog) (s := sB) h15B
  have hcast15 := EvE.cast (p := Gen.prog) (s := sB) hvar15
    (evalCast_i32_i32_lt k (by omega))
  have hadd15 := EvE.bin (p := Gen.prog) (s := sB) hcast15
    (EvE.const (.int IntTy.i32 1))
    (bnEvalBin_add_i32 k 1 (by omega) (by decide) hk1)
  have hcast15o := EvE.cast (p := Gen.prog) (s := sB) hadd15
    (evalCast_i32_i32_lt (k + 1) hk1)
  have hset15 := ExS.set (p := Gen.prog) (s := sB) (i := 15) hcast15o
  let lcC : Locals := lcB.upd 15 (.int IntTy.i32 (k + 1))
  have hset15' : ExS Gen.prog sB
      (.set 15 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 15)) (.const (.int ⟨32, true⟩ 1)))))
      .normal ⟨lcC, m, false⟩ := by
    simpa [sB, lcC, IntTy.i32] using hset15
  have hseq1 : ExS Gen.prog s0
      (.seq (.set 13 (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 10)))
        (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩)
            (.index (.field (.var 0) 0)
              (.bin .add (some ⟨32, true⟩) (.var 9) (.var 15)) 1)))
          (.const (.int ⟨32, true⟩ 48))))))
        (.seq
          (.set 14 (.cast ⟨32, false⟩ (.bin .mul (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 14))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 10))))))
          (.set 15 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.var 15)) (.const (.int ⟨32, true⟩ 1)))))))
      .normal ⟨lcC, m, false⟩ :=
    ExS.seq (s1 := ⟨lcA, m, false⟩) hset13'
      (ExS.seq (s1 := ⟨lcB, m, false⟩) hset14' hset15')
  simpa [rL0Body, s0, lcC, lcB, lcA] using hseq1

theorem Locals.upd_eq_self {l : Locals} {i : Nat} {v : Val} (h : l i = some v) :
    l.upd i v = l := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Locals.upd, h]
  · simp [Locals.upd, hj]

theorem localsOverwrite3' (lc : Locals) (a b c x y z : Val) :
    (((((((lc.upd 13 a).upd 14 b).upd 15 c).upd 13 x).upd 14 y).upd 15 z)) =
      ((lc.upd 13 x).upd 14 y).upd 15 z := by
  funext j
  by_cases h13 : j = 15
  · subst h13; simp [Locals.upd]
  · by_cases h14 : j = 14
    · subst h14; simp [Locals.upd]
    · by_cases h15 : j = 13
      · subst h15; simp [Locals.upd]
      · simp [Locals.upd, h13, h14, h15]

theorem exs_rLoop0_fuel : ∀ (fuel : Nat) (lc : Locals) (m : Mem) (sp : Nat)
    (blk : Block) (S : F64Sc) (i k chunk scale : Nat),
    lc 0 = some (.ptr sp 0) →
    lc 9 = some (.int IntTy.i32 i) →
    lc 13 = some (.int IntTy.u32 chunk) →
    lc 14 = some (.int IntTy.u32 scale) →
    lc 15 = some (.int IntTy.i32 k) →
    m sp = some blk →
    blk.length = F64ScratchSize →
    List.take 4 (List.drop 3024 blk) = encodeLE 4 S.ndig →
    S.ndig < 2147483648 →
    S.ndig ≤ 800 →
    (∀ j (hj : j < S.ndig), ∃ c : UInt8,
      blk[j]? = some c ∧ S.digs[j]? = some c ∧
        48 ≤ c.toNat ∧ c.toNat ≤ 57) →
    S.ndig ≤ S.digs.length →
    S.digs.length ≤ 800 →
    i < 2147483648 →
    i + k ≤ S.ndig →
    k + fuel = 9 →
    chunk = digitsToNat ((S.digs.drop i).take k) →
    scale = 10 ^ k →
    chunk < 10 ^ k →
    ExS Gen.prog ⟨lc, m, false⟩ rL0Stmt .normal
      ⟨((lc.upd 13 (.int IntTy.u32
          (digitsToNat ((S.digs.drop i).take (min 9 (S.ndig - i)))))).upd 14
          (.int IntTy.u32 (10 ^ min 9 (S.ndig - i)))).upd 15
          (.int IntTy.i32 (min 9 (S.ndig - i))), m, false⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro lc m sp blk S i k chunk scale h0 h9 h13 h14 h15 hm hblkLen hndBytes hnd31
      hndle800 hdigit hndlen hnd800 hi31 hik hkfuel hchunk hscale hchunklt
    have hk9 : k = 9 := by omega
    have hk' : min 9 (S.ndig - i) = k := by
      rw [hk9]
      have hle : 9 ≤ S.ndig - i := by omega
      rw [Nat.min_eq_left hle]
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL0Cond (boolVal false) := by
      have hc := ev_rL0Cond (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
        h0 h9 h15 hm hblkLen hndBytes hi31 (by omega) (by omega) (by omega)
      have hbf : (decide (k < 9) && decide (i + k < S.ndig)) = false := by
        rw [hk9]; simp
      rw [hbf] at hc
      exact hc
    have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite rL0Cond rL0Body .brk) .brk
        ⟨lc, m, false⟩ :=
      ExS.ite hcondF (truthy_boolVal false) (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := .ite rL0Cond rL0Body .brk) (step := .skip) hite
    have hchunk' : digitsToNat ((S.digs.drop i).take (min 9 (S.ndig - i))) = chunk := by
      rw [hk']; exact hchunk.symm
    have hscale' : 10 ^ min 9 (S.ndig - i) = scale := by
      rw [hk']; exact hscale.symm
    have hlc0 : lc 0 = some (.ptr sp 0) := h0
    -- show final updated locals equals lc
    have hfin : ((lc.upd 13 (.int IntTy.u32
          (digitsToNat ((S.digs.drop i).take (min 9 (S.ndig - i)))))).upd 14
          (.int IntTy.u32 (10 ^ min 9 (S.ndig - i)))).upd 15
          (.int IntTy.i32 (min 9 (S.ndig - i))) = lc := by
      rw [hchunk', hscale', hk']
      rw [Locals.upd_eq_self h13]
      rw [Locals.upd_eq_self h14]
      rw [Locals.upd_eq_self h15]
    simpa [rL0Stmt, hfin] using hloop
  | succ fuel ih =>
    intro lc m sp blk S i k chunk scale h0 h9 h13 h14 h15 hm hblkLen hndBytes hnd31
      hndle800 hdigit hndlen hnd800 hi31 hik hkfuel hchunk hscale hchunklt
    have hk9 : k < 9 := by omega
    have hk31 : k < 2147483648 := by omega
    have hkile : i + k ≤ S.ndig := hik
    by_cases hcond : k < 9 ∧ i + k < S.ndig
    · -- true branch
      have hiknd : i + k < S.ndig := hcond.2
      have hik31 : i + k < 2147483648 := by omega
      have hblen : i + k < blk.length := by
        have hlen := hblkLen
        simp [F64ScratchSize] at hlen
        omega
      rcases hdigit (i + k) hiknd with ⟨c, hcBlk, hcDs, hc48, hc57⟩
      have hc := hcBlk
      have hdval : digitVal c = c.toNat - 48 := digitVal_eq_nat_sub hc48
      have hdt : digitsToNat ((S.digs.drop i).take (k + 1)) =
          digitsToNat ((S.digs.drop i).take k) * 10 + digitVal c :=
        digitsToNat_drop_take_digit (ds := S.digs) (i := i) (k := k) (c := c)
          (by omega) hcDs
      have hchunk1eq : chunk * 10 + (c.toNat - 48) =
          digitsToNat ((S.digs.drop i).take (k + 1)) := by
        rw [← hdval, hchunk, hdt]
      have hpk : 0 < 10 ^ k := Nat.pow_pos (by decide)
      have hpow : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
      have hdv_le : c.toNat - 48 ≤ 9 := by omega
      have hchunk1lt : chunk * 10 + (c.toNat - 48) < 10 ^ (k + 1) := by
        omega
      have hchunk10 : chunk * 10 + (c.toNat - 48) < 4294967296 := by
        have hk1le : k + 1 ≤ 9 := by omega
        have hle : 10 ^ (k + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) hk1le
        have hbig : (10 : Nat) ^ 9 < 4294967296 := by decide
        omega
      have hscale10eq : scale * 10 = 10 ^ (k + 1) := by
        rw [hscale, ← hpow]
      have hscale10 : scale * 10 < 4294967296 := by
        rw [hscale10eq]
        have hk1le : k + 1 ≤ 9 := by omega
        have hle : 10 ^ (k + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) hk1le
        have hbig : (10 : Nat) ^ 9 < 4294967296 := by decide
        omega
      have hchunk32 : chunk < 4294967296 := by
        have hle : 10 ^ k ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        have hbig : (10 : Nat) ^ 9 < 4294967296 := by decide
        omega
      have hscale32 : scale < 4294967296 := by
        have hle : 10 ^ k ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        have hbig : (10 : Nat) ^ 9 < 4294967296 := by decide
        omega
      have hbody := exs_rL0OneStep (lc := lc) (m := m) (sp := sp) (blk := blk)
        (S := S) (i := i) (k := k) (chunk := chunk) (scale := scale) (c := c)
        h0 h9 h13 h14 h15 hm hi31 hk9 hik31 hblen hc hc48 hc57 hchunk32 hscale32
        hchunk10 hscale10 (by omega)
      let lc1 : Locals := ((lc.upd 13 (.int IntTy.u32 (chunk * 10 + (c.toNat - 48)))).upd 14
        (.int IntTy.u32 (scale * 10))).upd 15 (.int IntTy.i32 (k + 1))
      have hbody' : ExS Gen.prog ⟨lc, m, false⟩ rL0Body .normal
          ⟨lc1, m, false⟩ := by simpa [lc1] using hbody
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ rL0Cond (boolVal true) := by
        have hc := ev_rL0Cond (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
          h0 h9 h15 hm hblkLen hndBytes hi31 hk31 hik31 (by omega)
        have hbt : (decide (k < 9) && decide (i + k < S.ndig)) = true := by
          simp [hcond.1, hcond.2]
        rw [hbt] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite rL0Cond rL0Body .brk) .normal
          ⟨lc1, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩) hcondT (truthy_boolVal true)
          (by simpa using hbody')
      have h0_1 : lc1 0 = some (.ptr sp 0) := by
        simp [lc1, Locals.upd]
        exact h0
      have h9_1 : lc1 9 = some (.int IntTy.i32 i) := by
        simp [lc1, Locals.upd]
        exact h9
      have h13_1 : lc1 13 = some (.int IntTy.u32 (chunk * 10 + (c.toNat - 48))) := by
        simp [lc1, Locals.upd]
      have h14_1 : lc1 14 = some (.int IntTy.u32 (scale * 10)) := by
        simp [lc1, Locals.upd]
      have h15_1 : lc1 15 = some (.int IntTy.i32 (k + 1)) := by
        simp [lc1, Locals.upd]
      have hchunk1 : chunk * 10 + (c.toNat - 48) =
          digitsToNat ((S.digs.drop i).take (k + 1)) := hchunk1eq
      have hscale1 : scale * 10 = 10 ^ (k + 1) := hscale10eq
      have hchunk1lt' : chunk * 10 + (c.toNat - 48) < 10 ^ (k + 1) := hchunk1lt
      have hrec := ih lc1 m sp blk S i (k + 1)
        (chunk * 10 + (c.toNat - 48)) (scale * 10)
        h0_1 h9_1 h13_1 h14_1 h15_1 hm hblkLen hndBytes hnd31 hndle800 hdigit
        hndlen hnd800 hi31 (by omega) (by omega) hchunk1 hscale1 hchunk1lt'
      have hstep := ExS.skip (p := Gen.prog) (s := ⟨lc1, m, false⟩)
      have hnext := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL0Cond rL0Body .brk) (step := .skip)
        (s1 := ⟨lc1, m, false⟩) hite (Or.inl rfl) hstep hrec
      let k' := min 9 (S.ndig - i)
      let chunk' := digitsToNat ((S.digs.drop i).take k')
      let scale' := 10 ^ k'
      have hlcfin : ((lc1.upd 13 (.int IntTy.u32 chunk')).upd 14
            (.int IntTy.u32 scale')).upd 15 (.int IntTy.i32 k') =
          ((lc.upd 13 (.int IntTy.u32 chunk')).upd 14
            (.int IntTy.u32 scale')).upd 15 (.int IntTy.i32 k') := by
        apply localsOverwrite3'
      simpa [rL0Stmt, k', chunk', scale', hlcfin] using hnext
    · -- false branch
      have hkmin : min 9 (S.ndig - i) = k := by
        have hnotk : ¬ (k < 9 ∧ i + k < S.ndig) := hcond
        by_cases hk9' : k = 9
        · subst hk9'
          have hle : 9 ≤ S.ndig - i := by omega
          rw [Nat.min_eq_left hle]
        · have hkl : k < 9 := by omega
          have hndle : S.ndig ≤ i + k := by omega
          have heq : S.ndig - i = k := by omega
          rw [heq]
          exact Nat.min_eq_right (by omega)
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL0Cond (boolVal false) := by
        have hc := ev_rL0Cond (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
          h0 h9 h15 hm hblkLen hndBytes hi31 hk31 (by omega) (by omega)
        have hbf : (decide (k < 9) && decide (i + k < S.ndig)) = false := by
          by_cases hk9' : k < 9
          · have : ¬ (i + k < S.ndig) := by
              intro h; exact hcond ⟨hk9', h⟩
            simp [hk9', this]
          · simp [hk9']
        rw [hbf] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite rL0Cond rL0Body .brk) .brk
          ⟨lc, m, false⟩ :=
        ExS.ite hcondF (truthy_boolVal false)
          (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL0Cond rL0Body .brk) (step := .skip) hite
      have hchunk' : digitsToNat ((S.digs.drop i).take (min 9 (S.ndig - i))) = chunk := by
        rw [hkmin]; exact hchunk.symm
      have hscale' : 10 ^ min 9 (S.ndig - i) = scale := by
        rw [hkmin]; exact hscale.symm
      have hfin : ((lc.upd 13 (.int IntTy.u32
            (digitsToNat ((S.digs.drop i).take (min 9 (S.ndig - i)))))).upd 14
            (.int IntTy.u32 (10 ^ min 9 (S.ndig - i)))).upd 15
            (.int IntTy.i32 (min 9 (S.ndig - i))) = lc := by
        rw [hchunk', hscale', hkmin]
        rw [Locals.upd_eq_self h13]
        rw [Locals.upd_eq_self h14]
        rw [Locals.upd_eq_self h15]
      simpa [rL0Stmt, hfin] using hloop

theorem pow10_800_lt_two2658 : (10 : Nat) ^ 800 < 2 ^ 2658 := by decide

theorem pow10_le_800_lt_two5856 {i : Nat} (hi : i ≤ 800) :
    (10 : Nat) ^ i < 2 ^ 5856 := by
  have h1 : (10 : Nat) ^ i ≤ 10 ^ 800 := Nat.pow_le_pow_right (by decide) hi
  have h2 : (2 : Nat) ^ 2658 < 2 ^ 5856 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem mulFits_of_BnAt {m : Mem} {sp o : Nat} {ws : List Nat} {small : Nat}
    (hAt : BnAt m sp o ws) (hsmallpos : 0 < small)
    (hval : bnVal ws * small < 2 ^ 5856) : mulFits ws small := by
  have hcanon := BnAt.canon hAt
  unfold mulFits
  by_cases hc : (mulScan ws small 0).2 = 0
  · exact Or.inl hc
  · right
    by_cases hlen : ws.length < 184
    · exact hlen
    · exfalso
      have hlen' : 184 ≤ ws.length := by omega
      have hne : ws ≠ [] := by intro h; subst h; simp at hlen'
      have hge := bnVal_ge_pow_pred_of_canon (ws := ws) hcanon hne
      have hexp : 5856 ≤ 32 * (ws.length - 1) := by omega
      have hpow : (2 : Nat) ^ 5856 ≤ 2 ^ (32 * (ws.length - 1)) :=
        Nat.pow_le_pow_right (by decide) hexp
      have hbase : (2 : Nat) ^ (32 * (ws.length - 1)) =
          4294967296 ^ (ws.length - 1) := by
        rw [show (4294967296 : Nat) = 2 ^ 32 by decide, Nat.pow_mul]
      have hvalge : bnVal ws ≤ bnVal ws * small := by
        have := Nat.mul_le_mul_left (bnVal ws) (by omega : 1 ≤ small)
        simpa using this
      omega

theorem addFits_of_BnAt {m : Mem} {sp o : Nat} {ws : List Nat} {v : Nat}
    (hAt : BnAt m sp o ws)
    (hval : bnVal ws + v < 2 ^ 5856) : addFits ws v := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hwords : ∀ i (hi : i < ws.length), ws[i] < 4294967296 := hf.1.2.2.1
  unfold addFits
  by_cases hc : (addScan ws v).2 = 0
  · exact Or.inl hc
  · right
    by_cases hlen : ws.length < 184
    · exact hlen
    · exfalso
      have hlen' : 184 ≤ ws.length := by omega
      have hres := addResult_canon (ws := ws) (v := v) hcanon hwords
      have hvalEq := addResult_val ws v
      have hlenRes : (addResult ws v).length = ws.length + 1 := by
        rw [addResult_eq_append hc, List.length_append, List.length_singleton]
        have h := addScan_fst_length ws v
        omega
      have hne : addResult ws v ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [hlenRes] at this
        simp at this
      have hge := bnVal_ge_pow_pred_of_canon (ws := addResult ws v) hres hne
      have hexp : 5856 ≤ 32 * ((addResult ws v).length - 1) := by omega
      have hpow : (2 : Nat) ^ 5856 ≤ 2 ^ (32 * ((addResult ws v).length - 1)) :=
        Nat.pow_le_pow_right (by decide) hexp
      have hbase : (2 : Nat) ^ (32 * ((addResult ws v).length - 1)) =
          4294967296 ^ ((addResult ws v).length - 1) := by
        rw [show (4294967296 : Nat) = 2 ^ 32 by decide, Nat.pow_mul]
      have hbound : bnVal (addResult ws v) < 2 ^ 5856 := by
        rw [hvalEq]; exact hval
      omega

theorem NumberLexeme.keptDigits_all_digit {n : NumberLexeme}
    (h : n.WellFormed) : ∀ b ∈ n.keptDigits, isDigit b = true := by
  have hsig := stripLeadingZeros_all_digits (wellFormed_allDigits_digits h)
  intro b hb
  have hb' : b ∈ n.sigDigits := by
    have htake : n.keptDigits = n.sigDigits.take 800 := rfl
    rw [htake] at hb
    exact List.mem_of_mem_take hb
  exact hsig b hb'

theorem ScratchKeep.length_eq {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk) :
    blk.length = origBlk.length := by
  rcases hK with ⟨_, blk0, hm0, hlen0, _⟩
  have hblkeq : blk0 = blk := Option.some.inj (hm0.symm.trans hm)
  subst hblkeq
  exact hlen0

theorem ScratchKeep.fieldBytes {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {f : F64Field}
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hoff : 3020 ≤ f.off) :
    List.take f.width (List.drop f.off blk) = encodeLE f.width (F64Sc.get S f) := by
  rcases hK with ⟨_, blk0, hm0, _, hkeep⟩
  have hblkeq : blk0 = blk := Option.some.inj (hm0.symm.trans hm)
  subst hblkeq
  have hf := hscr.hfields f
  have hle : f.off + f.width ≤ origBlk.length := hf.1
  have h := hkeep f.off f.width (Or.inr hoff) hle
  exact h.trans hf.2

theorem ScratchKeep.digsBytes {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc}
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) :
    List.take S.digs.length blk = S.digs := by
  rcases hK with ⟨_, blk0, hm0, _, hkeep⟩
  have hblkeq : blk0 = blk := Option.some.inj (hm0.symm.trans hm)
  subst hblkeq
  have hlen := hscr.hlen
  simp [F64ScratchSize] at hlen
  have hdigslen := hscr.hwf.1
  have h := hkeep 0 S.digs.length
    (Or.inl (by omega)) (by omega)
  simpa using h.trans hscr.hdigs

theorem ScratchKeep.digitData {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hscan : ScanOf S n)
    (hwf : n.WellFormed) :
    ∀ j (hj : j < S.ndig), ∃ c : UInt8,
      blk[j]? = some c ∧ S.digs[j]? = some c ∧
        48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  intro j hj
  rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
  have hlenEq : S.digs.length = n.keptDigits.length := by rw [hdigsEq]
  have hjlen : j < S.digs.length := by omega
  let c : UInt8 := S.digs[j]'hjlen
  have hdsGet : S.digs[j]? = some c := by
    simp [c]
  have htake := ScratchKeep.digsBytes (m0 := m0) (m := m) (sp := sp)
    hK hm hscr
  have hgetBlk : blk[j]? = some c := by
    have h1 : (List.take S.digs.length blk)[j]? = blk[j]? := by
      rw [List.getElem?_take]; simp [hjlen]
    rw [← h1, htake, hdsGet]
  have hdigit : isDigit c = true := by
    have hcMem : c ∈ S.digs := List.getElem_mem hjlen
    rw [hdigsEq] at hcMem
    exact NumberLexeme.keptDigits_all_digit hwf c hcMem
  have hspec := isDigit_spec hdigit
  refine ⟨c, hgetBlk, hdsGet, ?_, ?_⟩
  · have := hspec.1; omega
  · have := hspec.2; omega

theorem ScratchKeep.evLoadFieldI32 {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {lc : Locals} {f : F64Field}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (hm : m sp = some blk) (hscr : F64ScratchAt origBlk S)
    (hoff : 3020 ≤ f.off) (hf : f.width = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) f.off))
      (.int IntTy.i32 (F64Sc.get S f)) := by
  have hbytes := ScratchKeep.fieldBytes hK hm hscr hoff
  have hlen := ScratchKeep.length_eq hK hm
  have horig := hscr.hlen
  have hbound : f.off + 4 ≤ blk.length := by
    have hfld := (hscr.hfields f).1
    omega
  have hv : F64Sc.get S f < 4294967296 := by
    have := hscr.hwf.2 f
    simpa [hf] using this
  have hload := evLoad0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    h0 hm (o := f.off) (v := F64Sc.get S f) hbound hv (by simpa [hf] using hbytes)
  simpa [F64Sc.get] using hload

theorem ScratchKeep.evLoadFieldU64 {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {lc : Locals} {f : F64Field}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (hm : m sp = some blk) (hscr : F64ScratchAt origBlk S)
    (hoff : 3020 ≤ f.off) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) f.off))
      (.int IntTy.u64 (F64Sc.get S f)) := by
  have hbytes := ScratchKeep.fieldBytes hK hm hscr hoff
  have hlen := ScratchKeep.length_eq hK hm
  have horig := hscr.hlen
  have hbound : f.off + 8 ≤ blk.length := by
    have hfld := (hscr.hfields f).1
    omega
  have hv : F64Sc.get S f < 18446744073709551616 := by
    have := hscr.hwf.2 f
    simpa [hf] using this
  have hload := evLoad0U64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    h0 hm (o := f.off) (v := F64Sc.get S f) hbound hv (by simpa [hf] using hbytes)
  simpa [F64Sc.get] using hload

theorem ev_rL1Cond {lc : Locals} {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {i : Nat}
    (h0 : lc 0 = some (.ptr sp 0))
    (h9 : lc 9 = some (.int IntTy.i32 i))
    (hm : m sp = some blk) (hK : ScratchKeep m0 m sp origBlk)
    (hscr : F64ScratchAt origBlk S)
    (hi31 : i < 2147483648) (hnd31 : S.ndig < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ rL1Cond (boolVal (decide (i < S.ndig))) := by
  let s0 : State := ⟨lc, m, false⟩
  have hnd0 := ScratchKeep.evLoadFieldI32 (lc := lc) (f := .ndig)
    hK h0 hm hscr (by decide) (by decide)
  have hnd' : EvE Gen.prog s0
      (.load (.int IntTy.i32) (.field (.var 0) 3024))
      (.int IntTy.i32 S.ndig) := by
    simpa [s0, F64Sc.get, F64Field.off] using hnd0
  exact EvE.bin (EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h9)) hnd'
    (evalBin_lt_i32_small i S.ndig hi31 hnd31)

theorem exs_rL1Init (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.seq
        (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.seq
          (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
          (.set 15 (.const (.int ⟨32, true⟩ 0)))))
      .normal
      ⟨(((lc.upd 13 (.int IntTy.u32 0)).upd 14 (.int IntTy.u32 1)).upd 15
          (.int IntTy.i32 0)), m, false⟩ := by
  let s0 : State := ⟨lc, m, false⟩
  have h13ev := EvE.cast (p := Gen.prog) (s := s0) (EvE.const (.int IntTy.i32 0))
    bnCast_i32_u32_zero
  have h13 := ExS.set (p := Gen.prog) (s := s0) (i := 13) h13ev
  let lcA : Locals := lc.upd 13 (.int IntTy.u32 0)
  let sA : State := ⟨lcA, m, false⟩
  have h14ev := EvE.cast (p := Gen.prog) (s := sA) (EvE.const (.int IntTy.i32 1))
    (bnCast_u32_i32 1 (by decide))
  have h14 := ExS.set (p := Gen.prog) (s := sA) (i := 14) h14ev
  let lcB : Locals := lcA.upd 14 (.int IntTy.u32 1)
  let sB : State := ⟨lcB, m, false⟩
  have h15 := ExS.set (p := Gen.prog) (s := sB) (i := 15)
    (EvE.const (.int IntTy.i32 0))
  let lcC : Locals := lcB.upd 15 (.int IntTy.i32 0)
  have h13' : ExS Gen.prog s0
      (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal ⟨lcA, m, false⟩ := by
    simpa [s0, lcA, IntTy.u32, IntTy.i32] using h13
  have h14' : ExS Gen.prog sA
      (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .normal ⟨lcB, m, false⟩ := by
    simpa [sA, lcB, IntTy.u32, IntTy.i32] using h14
  have h15' : ExS Gen.prog sB
      (.set 15 (.const (.int ⟨32, true⟩ 0))) .normal ⟨lcC, m, false⟩ := by
    simpa [sB, lcC, IntTy.i32] using h15
  have hseq := ExS.seq (s1 := ⟨lcB, m, false⟩) h14' h15'
  have hseq2 := ExS.seq (s1 := ⟨lcA, m, false⟩) h13' hseq
  simpa [s0, lcA, lcB, lcC] using hseq2

theorem digitsToNat_take_lt {ds : Bytes} (hd : ∀ b ∈ ds, isDigit b = true)
    {i : Nat} (hi : i ≤ ds.length) :
    digitsToNat (ds.take i) < 10 ^ i := by
  have htake : ∀ b ∈ ds.take i, isDigit b = true := by
    intro b hb; exact hd b (List.mem_of_mem_take hb)
  have hlt := digitsToNat_lt_ten_pow htake
  have hlen : (ds.take i).length = i := by rw [List.length_take]; omega
  simpa [hlen] using hlt

theorem prefix_append_bound {old scale chunk p q : Nat}
    (hscale : scale = 10 ^ q) (hold : old < 10 ^ p) (hchunk : chunk < 10 ^ q) :
    old * scale + chunk < 10 ^ (p + q) := by
  have h1 : old + 1 ≤ 10 ^ p := by omega
  have h2 : (old + 1) * scale ≤ 10 ^ p * scale := Nat.mul_le_mul_right scale h1
  have h3 : 10 ^ p * scale = 10 ^ (p + q) := by
    rw [hscale, ← Nat.pow_add]
  have h4 : (old + 1) * scale = old * scale + scale := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem exs_rL1_set13 (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lc.upd 13 (.int IntTy.u32 0), m, false⟩ := by
  have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 13)
    (EvE.cast (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (EvE.const (.int IntTy.i32 0)) bnCast_i32_u32_zero)
  simpa [IntTy.u32, IntTy.i32] using h

theorem exs_rL1_set14 (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      .normal ⟨lc.upd 14 (.int IntTy.u32 1), m, false⟩ := by
  have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 14)
    (EvE.cast (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (EvE.const (.int IntTy.i32 1)) (bnCast_u32_i32 1 (by decide)))
  simpa [IntTy.u32, IntTy.i32] using h

theorem exs_rL1_set15 (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set 15 (.const (.int ⟨32, true⟩ 0)))
      .normal ⟨lc.upd 15 (.int IntTy.i32 0), m, false⟩ := by
  have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 15)
    (EvE.const (.int IntTy.i32 0))
  simpa [IntTy.i32] using h

theorem ev_rL1LnotFalse {lc : Locals} {m : Mem}
    (hv : lc 10 = some (.int IntTy.i32 1)) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.un .lnot ⟨32, true⟩ (.var 10)) (boolVal false) := by
  have h := evLnotI32ZeroOne lc m (.var 10) 1 (Or.inr rfl)
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) hv)
  simpa [IntTy.i32] using h

theorem exs_rL1IteSkip {lc : Locals} {m : Mem}
    (hv : lc 10 = some (.int IntTy.i32 1)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
      .normal ⟨lc, m, false⟩ := by
  refine ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
    (ev_rL1LnotFalse (lc := lc) (m := m) hv) (truthy_boolVal false) ?_
  simpa using ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩)

theorem exs_rL1Body_one {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {n : NumberLexeme} {lc : Locals} {i : Nat} {ws wDen wTmp : List Nat}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0))
    (h9 : lc 9 = some (.int IntTy.i32 i))
    (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S)
    (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hAt : BnAt m sp 800 ws) (hvalWs : bnVal ws = digitsToNat (S.digs.take i))
    (hDen : BnAt m sp 1540 wDen) (hTmp : BnAt m sp 2280 wTmp)
    (hi : i < S.ndig) (hi31 : i < 2147483648) :
    ∃ lc' m' ws',
      ExS Gen.prog ⟨lc, m, false⟩ rL1Body .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 9 = some (.int IntTy.i32 (i + min 9 (S.ndig - i))) ∧
      BnAt m' sp 800 ws' ∧
      bnVal ws' = digitsToNat (S.digs.take (i + min 9 (S.ndig - i))) ∧
      BnAt m' sp 1540 wDen ∧ BnAt m' sp 2280 wTmp ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      ScratchKeep m0 m' sp origBlk := by
  rcases hscan with ⟨hnegS, hintS, hleadS, hdigsEq, hndEq, hstickyS,
    hseenS, hexpsignS, hexpmagS, hnumLen, hdenLen, htmpLen⟩
  have hscan0 : ScanOf S n :=
    ⟨hnegS, hintS, hleadS, hdigsEq, hndEq, hstickyS,
      hseenS, hexpsignS, hexpmagS, hnumLen, hdenLen, htmpLen⟩
  have hdigsLen : S.digs.length = S.ndig := by rw [hdigsEq, hndEq]
  have hndle800 : S.ndig ≤ 800 := by
    have h := hscr.hwf.1
    omega
  have hnd31 : S.ndig < 2147483648 := by omega
  have hd_digs : ∀ b ∈ S.digs, isDigit b = true := by
    intro b hb
    rw [hdigsEq] at hb
    exact NumberLexeme.keptDigits_all_digit hwf b hb
  let k : Nat := min 9 (S.ndig - i)
  let chunk : Nat := digitsToNat ((S.digs.drop i).take k)
  let scale : Nat := 10 ^ k
  have hkpos : 0 < k := by
    by_cases h9le : 9 ≤ S.ndig - i
    · have hk9 : k = 9 := by
        unfold k; exact Nat.min_eq_left h9le
      omega
    · have hkEq : k = S.ndig - i := by
        unfold k; exact Nat.min_eq_right (by omega)
      omega
  have hkle9 : k ≤ 9 := Nat.min_le_left _ _
  have hik_le : i + k ≤ S.ndig := by
    have hkrem : k ≤ S.ndig - i := Nat.min_le_right _ _
    omega
  have hik_le800 : i + k ≤ 800 := by omega
  have hik31 : i + k < 2147483648 := by omega
  have hk31 : k < 2147483648 := by omega
  have hscalePos : 0 < scale := by
    simp [scale]; exact Nat.pow_pos (by decide)
  have hscale32 : scale < 4294967296 := by
    have h1 : scale ≤ 10 ^ 9 := by
      simp [scale]
      exact Nat.pow_le_pow_right (by decide) hkle9
    have h2 : (10 : Nat) ^ 9 < 4294967296 := by decide
    omega
  have hsegLen : ((S.digs.drop i).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  have hkElems : ∀ b ∈ (S.digs.drop i).take k, isDigit b = true := by
    intro b hb
    exact hd_digs b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  have hchunklt : chunk < 10 ^ k := by
    have hlt := digitsToNat_lt_ten_pow hkElems
    rw [hsegLen] at hlt
    simpa [chunk] using hlt
  have hchunk32 : chunk < 4294967296 := by
    have h1 : 10 ^ k ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) hkle9
    have h2 : (10 : Nat) ^ 9 < 4294967296 := by decide
    omega
  have hOldLt : digitsToNat (S.digs.take i) < 10 ^ i :=
    digitsToNat_take_lt hd_digs (by omega)
  have hvalOldLt : bnVal ws < 10 ^ i := by rw [hvalWs]; exact hOldLt
  have hvalMulLt10 : bnVal ws * scale < 10 ^ (i + k) := by
    have hmul := Nat.mul_lt_mul_of_pos_right hvalOldLt hscalePos
    have hpow : 10 ^ i * scale = 10 ^ (i + k) := by
      simp [scale, Nat.pow_add]
    rwa [hpow] at hmul
  have hvalMulBound : bnVal ws * scale < 2 ^ 5856 :=
    Nat.lt_trans hvalMulLt10 (pow10_le_800_lt_two5856 hik_le800)
  have hfitMul : mulFits ws scale := mulFits_of_BnAt hAt hscalePos hvalMulBound
  let lcA : Locals := lc.upd 13 (.int IntTy.u32 0)
  let lcB : Locals := lcA.upd 14 (.int IntTy.u32 1)
  let lcC : Locals := lcB.upd 15 (.int IntTy.i32 0)
  -- initial three stores
  have hset13 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 13 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lcA, m, false⟩ := by
    have h := exs_rL1_set13 lc m
    simpa [lcA, IntTy.u32, IntTy.i32] using h
  have hset14 : ExS Gen.prog ⟨lcA, m, false⟩
      (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      .normal ⟨lcB, m, false⟩ := by
    have h := exs_rL1_set14 lcA m
    simpa [lcB, IntTy.u32, IntTy.i32] using h
  have hset15 : ExS Gen.prog ⟨lcB, m, false⟩
      (.set 15 (.const (.int ⟨32, true⟩ 0)))
      .normal ⟨lcC, m, false⟩ := by
    have h := exs_rL1_set15 lcB m
    simpa [lcC, IntTy.i32] using h
  -- locals for loop0
  have h0C : lcC 0 = some (.ptr sp 0) := by
    simp [lcC, lcB, lcA, Locals.upd]; exact h0
  have h9C : lcC 9 = some (.int IntTy.i32 i) := by
    simp [lcC, lcB, lcA, Locals.upd]; exact h9
  have h13C : lcC 13 = some (.int IntTy.u32 0) := by simp [lcC, lcB, lcA, Locals.upd]
  have h14C : lcC 14 = some (.int IntTy.u32 1) := by simp [lcC, lcB, lcA, Locals.upd]
  have h15C : lcC 15 = some (.int IntTy.i32 0) := by simp [lcC, lcB, lcA, Locals.upd]
  have hdigit : ∀ j (hj : j < S.ndig), ∃ c : UInt8,
      blk[j]? = some c ∧ S.digs[j]? = some c ∧
        48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    ScratchKeep.digitData hK hm hscr hscan0 hwf
  let lcD : Locals := (((lcC.upd 13 (.int IntTy.u32 chunk)).upd 14
      (.int IntTy.u32 scale)).upd 15 (.int IntTy.i32 k))
  have hblkLen : blk.length = F64ScratchSize := by
    rw [ScratchKeep.length_eq hK hm]; exact hscr.hlen
  have hndBytes : List.take 4 (List.drop 3024 blk) = encodeLE 4 S.ndig := by
    have h := ScratchKeep.fieldBytes (f := .ndig) hK hm hscr (by decide)
    simpa [F64Sc.get, F64Field.off, F64Field.width] using h
  have hloop0R := exs_rLoop0_fuel 9 lcC m sp blk S i 0 0 1
    h0C h9C h13C h14C h15C hm hblkLen hndBytes hnd31 hndle800 hdigit
    (by omega) hscr.hwf.1 hi31 (by omega) rfl (by rfl) (by rfl) (by decide)
  have hloop0R' : ExS Gen.prog ⟨lcC, m, false⟩ rL0Stmt .normal ⟨lcD, m, false⟩ := by
    simpa [lcD, k, chunk, scale] using hloop0R
  have hloop0 : ExS Gen.prog ⟨lcC, m, false⟩ Gen.tg3json__f64_round_loop0 .normal
      ⟨lcD, m, false⟩ := by
    simpa [rLoop0_eq] using hloop0R'
  have h0D : lcD 0 = some (.ptr sp 0) := by
    simp [lcD, Locals.upd]; exact h0C
  have h9D : lcD 9 = some (.int IntTy.i32 i) := by
    simp [lcD, Locals.upd]; exact h9C
  have h13D : lcD 13 = some (.int IntTy.u32 chunk) := by simp [lcD, Locals.upd]
  have h14D : lcD 14 = some (.int IntTy.u32 scale) := by simp [lcD, Locals.upd]
  have h15D : lcD 15 = some (.int IntTy.i32 k) := by simp [lcD, Locals.upd]
  -- multiply by scale
  let sD : State := ⟨lcD, m, false⟩
  have harg0Mul : EvE Gen.prog sD (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn (ro := false) h0D hAt
  have harg1Mul : EvE Gen.prog sD (.var 14) (.int IntTy.u32 scale) :=
    EvE.var (p := Gen.prog) (s := sD) h14D
  have hMulRaw := exsCall_bn_mul (lc := lcD) (m := m) (ro := false) (sp := sp)
    (o := 800) (ws := ws) (small := scale) (d := 10) (arg1 := .var 14)
    harg0Mul harg1Mul hAt hscale32 (by omega) hfitMul rfl
  obtain ⟨m1, hMul, hAtMul, hvalMulEq, hfrmMul⟩ := hMulRaw
  let lcCall1 : Locals := lcD.upd 10 (.int IntTy.i32 1)
  have hMul' : ExS Gen.prog sD rL1Mul .normal ⟨lcCall1, m1, false⟩ := by
    simpa [rL1Mul, lcCall1, sD] using hMul
  have hDen1 : BnAt m1 sp 1540 wDen :=
    BnAt.preserve (b := sp) (o := 800) hDen hfrmMul (bnDisj_num_den sp)
  have hTmp1 : BnAt m1 sp 2280 wTmp :=
    BnAt.preserve (b := sp) (o := 800) hTmp hfrmMul (bnDisj_num_tmp sp)
  have hK1 : ScratchKeep m0 m1 sp origBlk :=
    hK.step hfrmMul (by decide) (by decide)
  -- first failure check (expected false)
  let sCall1 : State := ⟨lcCall1, m1, false⟩
  have h10Call1 : sCall1.locals 10 = some (.int IntTy.i32 1) := by
    simp [sCall1, lcCall1, Locals.upd]
  have hIte1Raw := exs_rL1IteSkip (lc := lcCall1) (m := m1) h10Call1
  have hIte1 : ExS Gen.prog sCall1 rL1Ite1 .normal sCall1 := by
    simpa [rL1Ite1, sCall1] using hIte1Raw
  -- add the chunk
  have hsumLt10 : bnVal (mulResult ws scale) + chunk < 10 ^ (i + k) := by
    rw [hvalMulEq]
    exact prefix_append_bound (hscale := rfl) hvalOldLt hchunklt
  have hAddBound : bnVal (mulResult ws scale) + chunk < 2 ^ 5856 :=
    Nat.lt_trans hsumLt10 (pow10_le_800_lt_two5856 hik_le800)
  have hfitAdd : addFits (mulResult ws scale) chunk :=
    addFits_of_BnAt hAtMul hAddBound
  have h0Call1 : lcCall1 0 = some (.ptr sp 0) := by
    simp [lcCall1, Locals.upd]; exact h0D
  have h13Call1 : lcCall1 13 = some (.int IntTy.u32 chunk) := by
    simp [lcCall1, Locals.upd]; exact h13D
  have harg0Add : EvE Gen.prog sCall1 (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn (ro := false) h0Call1 hAtMul
  have harg1Add : EvE Gen.prog sCall1 (.var 13) (.int IntTy.u32 chunk) :=
    EvE.var (p := Gen.prog) (s := sCall1) h13Call1
  have hAddRaw := exsCall_bn_add (lc := lcCall1) (m := m1) (ro := false) (sp := sp)
    (o := 800) (ws := mulResult ws scale) (v := chunk) (d := 10) (arg1 := .var 13)
    harg0Add harg1Add hAtMul hchunk32 hfitAdd rfl
  obtain ⟨m2, hAdd, hAtAdd, hvalAddEq, hfrmAdd⟩ := hAddRaw
  let lcAdd : Locals := lcCall1.upd 10 (.int IntTy.i32 1)
  have hAdd' : ExS Gen.prog sCall1 rL1Add .normal ⟨lcAdd, m2, false⟩ := by
    simpa [rL1Add, lcAdd, sCall1] using hAdd
  have hDen2 : BnAt m2 sp 1540 wDen :=
    BnAt.preserve (b := sp) (o := 800) hDen1 hfrmAdd (bnDisj_num_den sp)
  have hTmp2 : BnAt m2 sp 2280 wTmp :=
    BnAt.preserve (b := sp) (o := 800) hTmp1 hfrmAdd (bnDisj_num_tmp sp)
  have hK2 : ScratchKeep m0 m2 sp origBlk :=
    hK1.step hfrmAdd (by decide) (by decide)
  -- second failure check
  let sAdd : State := ⟨lcAdd, m2, false⟩
  have h10Add : sAdd.locals 10 = some (.int IntTy.i32 1) := by
    simp [sAdd, lcAdd, lcCall1, Locals.upd]
  have hIte2Raw := exs_rL1IteSkip (lc := lcAdd) (m := m2) h10Add
  have hIte2 : ExS Gen.prog sAdd rL1Ite2 .normal sAdd := by
    simpa [rL1Ite2, sAdd] using hIte2Raw
  -- advance digit index
  have h9Add : sAdd.locals 9 = some (.int IntTy.i32 i) := by
    simp [sAdd, lcAdd, lcCall1, Locals.upd]; exact h9D
  have h15Add : sAdd.locals 15 = some (.int IntTy.i32 k) := by
    simp [sAdd, lcAdd, lcCall1, Locals.upd]; exact h15D
  have hvar9 := EvE.var (p := Gen.prog) (s := sAdd) h9Add
  have hcast9 := EvE.cast (p := Gen.prog) (s := sAdd) hvar9
    (evalCast_i32_i32_lt i hi31)
  have hvar15 := EvE.var (p := Gen.prog) (s := sAdd) h15Add
  have hcast15 := EvE.cast (p := Gen.prog) (s := sAdd) hvar15
    (evalCast_i32_i32_lt k hk31)
  have hadd9 := EvE.bin (p := Gen.prog) (s := sAdd) hcast9 hcast15
    (bnEvalBin_add_i32 i k hi31 hk31 hik31)
  have hcast9o := EvE.cast (p := Gen.prog) (s := sAdd) hadd9
    (evalCast_i32_i32_lt (i + k) hik31)
  have hSet9Raw := ExS.set (p := Gen.prog) (s := sAdd) (i := 9) hcast9o
  let lcF : Locals := lcAdd.upd 9 (.int IntTy.i32 (i + k))
  have hSet9 : ExS Gen.prog sAdd rL1Set9 .normal ⟨lcF, m2, false⟩ := by
    simpa [rL1Set9, lcF, sAdd, IntTy.i32] using hSet9Raw
  -- compose tail
  have hSeqAdd : ExS Gen.prog sCall1 rL1Add .normal ⟨lcAdd, m2, false⟩ := hAdd'
  have hIte2' : ExS Gen.prog ⟨lcAdd, m2, false⟩ rL1Ite2 .normal ⟨lcAdd, m2, false⟩ := by
    simpa [sAdd] using hIte2
  have hSet9' : ExS Gen.prog ⟨lcAdd, m2, false⟩ rL1Set9 .normal ⟨lcF, m2, false⟩ := hSet9
  have hTailAdd : ExS Gen.prog ⟨lcAdd, m2, false⟩
      (.seq rL1Ite2 rL1Set9) .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcAdd, m2, false⟩) hIte2' hSet9'
  have hTailMul : ExS Gen.prog sCall1
      (.seq rL1Add (.seq rL1Ite2 rL1Set9)) .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcAdd, m2, false⟩) hSeqAdd hTailAdd
  have hTailIte : ExS Gen.prog sCall1
      (.seq rL1Ite1 (.seq rL1Add (.seq rL1Ite2 rL1Set9))) .normal
      ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := sCall1) hIte1 hTailMul
  have hTailMulIte : ExS Gen.prog sD
      (.seq rL1Mul (.seq rL1Ite1 (.seq rL1Add (.seq rL1Ite2 rL1Set9))))
      .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcCall1, m1, false⟩) hMul' hTailIte
  have hTailLoop : ExS Gen.prog ⟨lcC, m, false⟩
      (.seq Gen.tg3json__f64_round_loop0
        (.seq rL1Mul (.seq rL1Ite1 (.seq rL1Add (.seq rL1Ite2 rL1Set9)))))
      .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcD, m, false⟩) hloop0 hTailMulIte
  have hTail15 : ExS Gen.prog ⟨lcB, m, false⟩
      (.seq (.set 15 (.const (.int ⟨32, true⟩ 0)))
        (.seq Gen.tg3json__f64_round_loop0
          (.seq rL1Mul (.seq rL1Ite1 (.seq rL1Add (.seq rL1Ite2 rL1Set9))))))
      .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcC, m, false⟩) hset15 hTailLoop
  have hTail14 : ExS Gen.prog ⟨lcA, m, false⟩
      (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        (.seq (.set 15 (.const (.int ⟨32, true⟩ 0)))
          (.seq Gen.tg3json__f64_round_loop0
            (.seq rL1Mul (.seq rL1Ite1 (.seq rL1Add (.seq rL1Ite2 rL1Set9)))))))
      .normal ⟨lcF, m2, false⟩ :=
    ExS.seq (s1 := ⟨lcB, m, false⟩) hset14 hTail15
  have hBodyEx : ExS Gen.prog ⟨lc, m, false⟩ rL1Body .normal
      ⟨lcF, m2, false⟩ := by
    have h := ExS.seq (s1 := ⟨lcA, m, false⟩) hset13 hTail14
    simpa [rL1Body] using h
  -- postcondition properties
  have h0F : lcF 0 = some (.ptr sp 0) := by
    have : lcAdd 0 = some (.ptr sp 0) := by
      simp [lcAdd, lcCall1, Locals.upd]; exact h0D
    simpa [lcF, Locals.upd] using this
  have h9F : lcF 9 = some (.int IntTy.i32 (i + k)) := by
    simp [lcF, Locals.upd]
  have hvalFinal : bnVal (addResult (mulResult ws scale) chunk) =
      digitsToNat (S.digs.take (i + k)) := by
    rw [hvalAddEq, hvalMulEq, hvalWs]
    have hdigAppend : digitsToNat (S.digs.take (i + k)) =
        digitsToNat (S.digs.take i) * 10 ^ k +
          digitsToNat ((S.digs.drop i).take k) := by
      rw [List.take_add, digitsToNat_append, hsegLen]
    simpa [scale, chunk] using hdigAppend.symm
  have h13F : lcF 1 = lc 1 ∧ lcF 3 = lc 3 := by
    simp [lcF, lcAdd, lcCall1, lcD, lcC, lcB, lcA, Locals.upd]
  refine ⟨lcF, m2, addResult (mulResult ws scale) chunk, ?_, h0F, ?_, hAtAdd,
    hvalFinal, hDen2, hTmp2, h13F.1, h13F.2, hK2⟩
  · exact hBodyEx
  · simpa [k] using h9F

theorem exs_rL1_fuel : ∀ (fuel : Nat) (m0 m : Mem) (sp : Nat) (origBlk blk : Block)
    (S : F64Sc) (n : NumberLexeme) (lc : Locals) (i : Nat) (ws wDen wTmp : List Nat),
    ScratchKeep m0 m sp origBlk →
    lc 0 = some (.ptr sp 0) →
    lc 9 = some (.int IntTy.i32 i) →
    m sp = some blk →
    F64ScratchAt origBlk S →
    ScanOf S n →
    n.WellFormed →
    BnAt m sp 800 ws →
    bnVal ws = digitsToNat (S.digs.take i) →
    BnAt m sp 1540 wDen →
    BnAt m sp 2280 wTmp →
    i ≤ S.ndig →
    S.ndig - i ≤ fuel →
    i < 2147483648 →
    ∃ lc' m' ws',
      ExS Gen.prog ⟨lc, m, false⟩ rL1Stmt .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 9 = some (.int IntTy.i32 S.ndig) ∧
      BnAt m' sp 800 ws' ∧
      bnVal ws' = digitsToNat S.digs ∧
      BnAt m' sp 1540 wDen ∧ BnAt m' sp 2280 wTmp ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      ScratchKeep m0 m' sp origBlk := by
  intro fuel
  induction fuel with
  | zero =>
    intro m0 m sp origBlk blk S n lc i ws wDen wTmp hK h0 h9 hm hscr hscan hwf hAt hvalWs
      hDen hTmp hile hfuel hi31
    have hndEqle : S.ndig ≤ i := by omega
    have hieq : i = S.ndig := by omega
    have hlenEq0 : S.digs.length = S.ndig := by
      rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
      simp [hdigsEq, hndEq]
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL1Cond (boolVal false) := by
      have hlenEq : S.digs.length = S.ndig := by
        rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
        simp [hdigsEq, hndEq]
      have hndlen : S.ndig ≤ S.digs.length := by omega
      have hnd31 : S.ndig < 2147483648 := by
        have h := hscr.hwf.1
        omega
      have hc := ev_rL1Cond (lc := lc) (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (blk := blk) (S := S) (i := i)
        h0 h9 hm hK hscr hi31 hnd31
      have hbf : decide (i < S.ndig) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hbf] at hc
      exact hc
    have hite : ExS Gen.prog ⟨lc, m, false⟩
        (.ite rL1Cond rL1Body .brk) .brk ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := rL1Body) (b := .brk) hcondF (truthy_boolVal false)
        (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := .ite rL1Cond rL1Body .brk) (step := .skip) hite
    have hvalFinal : bnVal ws = digitsToNat S.digs := by
      rw [hvalWs, hieq]
      exact congrArg digitsToNat (List.take_of_length_le (by omega))
    have h9eq : lc 9 = some (.int IntTy.i32 S.ndig) := by
      simpa [hieq] using h9
    refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hDen, hTmp, rfl, rfl, hK⟩
    simpa [rL1Stmt] using hloop
  | succ fuel ih =>
    intro m0 m sp origBlk blk S n lc i ws wDen wTmp hK h0 h9 hm hscr hscan hwf hAt hvalWs
      hDen hTmp hile hfuel hi31
    by_cases hilt : i < S.ndig
    · -- one iteration
      have hi' : i < S.ndig := hilt
      have hbody := exs_rL1Body_one (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (blk := blk) (S := S) (n := n) (lc := lc)
        (i := i) (ws := ws) hK h0 h9 hm hscr hscan hwf hAt hvalWs hDen hTmp hilt hi31
      obtain ⟨lc1, m1, ws1, hBodyEx, h0_1, h9_1, hAt1, hval1, hDen1, hTmp1,
        h11, h31, hK1⟩ := hbody
      rcases hAt1.blk_some with ⟨blk1, hm1⟩
      have hlenEq : S.digs.length = S.ndig := by
        rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
        simp [hdigsEq, hndEq]
      have hndlen : S.ndig ≤ S.digs.length := by omega
      have hnd31 : S.ndig < 2147483648 := by
        have h := hscr.hwf.1
        omega
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ rL1Cond (boolVal true) := by
        have hc := ev_rL1Cond (lc := lc) (m0 := m0) (m := m) (sp := sp)
          (origBlk := origBlk) (blk := blk) (S := S) (i := i)
          h0 h9 hm hK hscr hi31 hnd31
        have hbt : decide (i < S.ndig) = true := by
          rw [decide_eq_true_eq]; exact hilt
        rw [hbt] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite rL1Cond rL1Body .brk) .normal
          ⟨lc1, m1, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL1Body) (b := .brk) hcondT (truthy_boolVal true)
          (by simpa using hBodyEx)
      have hstep : ExS Gen.prog ⟨lc1, m1, false⟩ .skip .normal ⟨lc1, m1, false⟩ :=
        ExS.skip (p := Gen.prog) (s := ⟨lc1, m1, false⟩)
      have hkpos : 0 < min 9 (S.ndig - i) := by
        by_cases h9le : 9 ≤ S.ndig - i
        · rw [Nat.min_eq_left h9le]; omega
        · rw [Nat.min_eq_right (by omega)]; omega
      have hile1 : i + min 9 (S.ndig - i) ≤ S.ndig := by
        have hkrem : min 9 (S.ndig - i) ≤ S.ndig - i := Nat.min_le_right _ _
        omega
      have hremaining : S.ndig - (i + min 9 (S.ndig - i)) ≤ fuel := by
        have hkrem : min 9 (S.ndig - i) ≤ S.ndig - i := Nat.min_le_right _ _
        omega
      have h9eq1 : lc1 9 = some (.int IntTy.i32 (i + min 9 (S.ndig - i))) := h9_1
      have hval1' : bnVal ws1 = digitsToNat (S.digs.take (i + min 9 (S.ndig - i))) := hval1
      have hi31' : i + min 9 (S.ndig - i) < 2147483648 := by omega
      have hrec := ih m0 m1 sp origBlk blk1 S n lc1 (i + min 9 (S.ndig - i)) ws1 wDen wTmp
        hK1 h0_1 h9eq1 hm1 hscr hscan hwf hAt1 hval1' hDen1 hTmp1 hile1 hremaining hi31'
      obtain ⟨lc2, m2, ws2, hLoopEx, h0_2, h9_2, hAt2, hval2, hDen2, hTmp2,
        h12, h32, hK2⟩ := hrec
      have h1fin : lc2 1 = lc 1 := by rw [h12, h11]
      have h3fin : lc2 3 = lc 3 := by rw [h32, h31]
      have hnext := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL1Cond rL1Body .brk) (step := .skip)
        (s1 := ⟨lc1, m1, false⟩) hite (Or.inl rfl) hstep hLoopEx
      refine ⟨lc2, m2, ws2, ?_, h0_2, h9_2, hAt2, hval2, hDen2, hTmp2, h1fin, h3fin, hK2⟩
      simpa [rL1Stmt] using hnext
    · -- loop already finished
      have hieq : i = S.ndig := by omega
      have hlenEq0 : S.digs.length = S.ndig := by
        rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
        simp [hdigsEq, hndEq]
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL1Cond (boolVal false) := by
        have hlenEq : S.digs.length = S.ndig := by
          rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, _, _, _, _, _, _⟩
          simp [hdigsEq, hndEq]
        have hnd31 : S.ndig < 2147483648 := by
          have h := hscr.hwf.1
          omega
        have hc := ev_rL1Cond (lc := lc) (m0 := m0) (m := m) (sp := sp)
          (origBlk := origBlk) (blk := blk) (S := S) (i := i)
          h0 h9 hm hK hscr hi31 hnd31
        have hbf : decide (i < S.ndig) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hbf] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩
          (.ite rL1Cond rL1Body .brk) .brk ⟨lc, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL1Body) (b := .brk) hcondF (truthy_boolVal false)
          (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL1Cond rL1Body .brk) (step := .skip) hite
      have hvalFinal : bnVal ws = digitsToNat S.digs := by
        rw [hvalWs, hieq]
        exact congrArg digitsToNat (List.take_of_length_le (by omega))
      have h9eq : lc 9 = some (.int IntTy.i32 S.ndig) := by
        simpa [hieq] using h9
      refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hDen, hTmp, rfl, rfl, hK⟩
      simpa [rL1Stmt] using hloop

theorem bnDisj_den_num (sp : Nat) : BnDisj sp 1540 sp 800 := by
  unfold BnDisj bnStructSize; omega

theorem bnDisj_tmp_num (sp : Nat) : BnDisj sp 2280 sp 800 := by
  unfold BnDisj bnStructSize; omega

theorem bnDisj_tmp_den (sp : Nat) : BnDisj sp 2280 sp 1540 := by
  unfold BnDisj bnStructSize; omega


theorem pow2_2668_lt_5856 : (2 : Nat) ^ 2668 < 2 ^ 5856 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem exs_mul5Once {lc : Locals} {m0 m : Mem} {sp : Nat} {origBlk : Block}
    {o : Nat} {ws : List Nat}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0))
    (hAt : BnAt m sp o ws)
    (hfit : mulFits ws 5)
    (ho1 : 800 ≤ o) (ho2 : o + bnStructSize ≤ 3020) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 10) 85 [(.field (.var 0) o), (.const (.int ⟨32, false⟩ 5))])
          (.ite (.un .lnot ⟨32, true⟩ (.var 10))
            (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip))
        .normal
        ⟨(lc.upd 10 (.int IntTy.i32 1)), m', false⟩ ∧
      BnAt m' sp o (mulResult ws 5) ∧
      bnVal (mulResult ws 5) = bnVal ws * 5 ∧
      MemFrame m m' sp o ∧
      ScratchKeep m0 m' sp origBlk := by
  let s0 : State := ⟨lc, m, false⟩
  have harg0 : EvE Gen.prog s0 (.field (.var 0) o) (.ptr sp o) :=
    evField0Bn (ro := false) h0 hAt
  have harg1 : EvE Gen.prog s0 (.const (.int IntTy.u32 5)) (.int IntTy.u32 5) :=
    EvE.const (p := Gen.prog) (s := s0) (.int IntTy.u32 5)
  have hRaw := exsCall_bn_mul (lc := lc) (m := m) (ro := false) (sp := sp)
    (o := o) (ws := ws) (small := 5) (d := 10) (arg1 := .const (.int IntTy.u32 5))
    harg0 harg1 hAt (by decide) (by decide) hfit rfl
  obtain ⟨m1, hCall, hAt1, hval1, hfrm1⟩ := hRaw
  let lc1 : Locals := lc.upd 10 (.int IntTy.i32 1)
  let s1 : State := ⟨lc1, m1, false⟩
  have hCall' : ExS Gen.prog s0
      (.call (some 10) 85 [(.field (.var 0) o), (.const (.int ⟨32, false⟩ 5))])
      .normal s1 := by
    simpa [s0, s1, lc1, IntTy.u32] using hCall
  have h10 : lc1 10 = some (.int IntTy.i32 1) := by
    simp [lc1, Locals.upd]
  have hIte := exs_rL1IteSkip (lc := lc1) (m := m1) h10
  have hIte' : ExS Gen.prog s1
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
      .normal s1 := by
    simpa [s1, IntTy.i32] using hIte
  have hSeq := ExS.seq (s1 := s1) hCall' hIte'
  have hK1 : ScratchKeep m0 m1 sp origBlk := hK.step hfrm1 ho1 ho2
  refine ⟨m1, ?_, hAt1, hval1, hfrm1, hK1⟩
  simpa [s0, lc1] using hSeq

theorem evalUn_neg_i32_negRep {cnt : Nat} (hc1 : 1 ≤ cnt)
    (hc32 : cnt < 2147483648) :
    evalUn .neg IntTy.i32 (.int IntTy.i32 (4294967296 - cnt)) =
      .ok (.int IntTy.i32 cnt) := by
  have htoInt : IntTy.i32.toInt (4294967296 - cnt) = -((cnt : Int)) := by
    unfold IntTy.toInt IntTy.i32 IntTy.modulus
    rw [show 2 ^ 32 = 4294967296 by decide]
    have hge : 4294967296 - cnt ≥ 2 ^ 31 := by omega
    simp [hge]
    omega
  have hr : IntTy.i32.inRange (-IntTy.i32.toInt (4294967296 - cnt)) = true := by
    rw [htoInt]
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.i32
    simp
    omega
  have hwrap : IntTy.i32.wrap (-IntTy.i32.toInt (4294967296 - cnt)) = cnt := by
    rw [htoInt]
    unfold IntTy.i32 IntTy.wrap IntTy.modulus
    rw [show 2 ^ 32 = 4294967296 by decide]
    have hh : -(-((cnt : Int))) = (cnt : Int) := by omega
    rw [hh, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast cnt
  simp only [evalUn, intOf, if_true, Res.bind_eq, Res.bind_ok, arith]
  rw [hr]
  simp [hwrap]

theorem ev_rL2Cond {lc : Locals} {m : Mem} {j cnt : Nat}
    (h9 : lc 9 = some (.int IntTy.i32 j))
    (h3 : lc 3 = some (.int IntTy.i32 cnt))
    (hj31 : j < 2147483648) (hc31 : cnt < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ rL2Cond (boolVal (decide (j < cnt))) := by
  let s0 : State := ⟨lc, m, false⟩
  exact EvE.bin (EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h9))
    (EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h3))
    (evalBin_lt_i32_small j cnt hj31 hc31)

theorem ev_rL3Cond {lc : Locals} {m : Mem} {j cnt : Nat}
    (h9 : lc 9 = some (.int IntTy.i32 j))
    (h3 : lc 3 = some (.int IntTy.i32 (4294967296 - cnt)))
    (hj31 : j < 2147483648) (hc1 : 1 ≤ cnt) (hc31 : cnt < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ rL3Cond (boolVal (decide (j < cnt))) := by
  let s0 : State := ⟨lc, m, false⟩
  have hvar3 := EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h3)
  have hneg := EvE.un (p := Gen.prog) (s := s0) (op := .neg) (t := IntTy.i32)
    hvar3 (evalUn_neg_i32_negRep hc1 hc31)
  exact EvE.bin (EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h9))
    hneg (evalBin_lt_i32_small j cnt hj31 hc31)

theorem exs_rLoopStep (lc : Locals) (m : Mem) {j : Nat}
    (h9 : lc 9 = some (.int IntTy.i32 j)) (hj31 : j < 2147483647) :
    ExS Gen.prog ⟨lc, m, false⟩ rLoopStep .normal
      ⟨lc.upd 9 (.int IntTy.i32 (j + 1)), m, false⟩ := by
  let s0 : State := ⟨lc, m, false⟩
  have hj32 : j < 2147483648 := Nat.lt_trans hj31 (by decide)
  have hj1 : j + 1 < 2147483648 := Nat.succ_lt_succ hj31
  have hvar9 := EvE.var (p := Gen.prog) (s := s0) (by simpa [s0] using h9)
  have hcast := EvE.cast (p := Gen.prog) (s := s0) hvar9
    (evalCast_i32_i32_lt j hj32)
  have hadd := EvE.bin (p := Gen.prog) (s := s0) hcast
    (EvE.const (.int IntTy.i32 1))
    (bnEvalBin_add_i32 j 1 hj32 (by decide) hj1)
  have hcast2 := EvE.cast (p := Gen.prog) (s := s0) hadd
    (evalCast_i32_i32_lt (j + 1) hj1)
  have hset := ExS.set (p := Gen.prog) (s := s0) (i := 9) hcast2
  simpa [rLoopStep, s0, IntTy.i32] using hset

theorem exs_rL2_fuel : ∀ (fuel : Nat) (m0 m : Mem) (sp : Nat) (origBlk : Block)
    (lc : Locals) (j cnt initVal : Nat) (ws wDen wTmp : List Nat),
    ScratchKeep m0 m sp origBlk →
    lc 0 = some (.ptr sp 0) →
    lc 9 = some (.int IntTy.i32 j) →
    lc 3 = some (.int IntTy.i32 cnt) →
    BnAt m sp 800 ws →
    bnVal ws = initVal * 5 ^ j →
    initVal * 5 ^ cnt < 2 ^ 5856 →
    BnAt m sp 1540 wDen →
    BnAt m sp 2280 wTmp →
    j ≤ cnt →
    cnt - j ≤ fuel →
    cnt < 2147483647 →
    ∃ lc' m' ws',
      ExS Gen.prog ⟨lc, m, false⟩ rL2Stmt .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 9 = some (.int IntTy.i32 cnt) ∧
      BnAt m' sp 800 ws' ∧
      bnVal ws' = initVal * 5 ^ cnt ∧
      BnAt m' sp 1540 wDen ∧ BnAt m' sp 2280 wTmp ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      ScratchKeep m0 m' sp origBlk := by
  intro fuel
  induction fuel with
  | zero =>
    intro m0 m sp origBlk lc j cnt initVal ws wDen wTmp hK h0 h9 h3 hAt hvalWs hbound
      hDen hTmp hjl hfuel hc31
    have hjeq : j = cnt := by omega
    have hj32 : j < 2147483648 := by omega
    have hc32 : cnt < 2147483648 := by omega
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL2Cond (boolVal false) := by
      have hc := ev_rL2Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
        hj32 hc32
      have hbf : decide (j < cnt) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hbf] at hc
      exact hc
    have hite : ExS Gen.prog ⟨lc, m, false⟩
        (.ite rL2Cond rL2Body .brk) .brk ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := rL2Body) (b := .brk) hcondF (truthy_boolVal false)
        (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := .ite rL2Cond rL2Body .brk) (step := rLoopStep) hite
    have h9eq : lc 9 = some (.int IntTy.i32 cnt) := by simpa [hjeq] using h9
    have hvalFinal : bnVal ws = initVal * 5 ^ cnt := by simpa [hjeq] using hvalWs
    refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hDen, hTmp, rfl, rfl, hK⟩
    simpa [rL2Stmt] using hloop
  | succ fuel ih =>
    intro m0 m sp origBlk lc j cnt initVal ws wDen wTmp hK h0 h9 h3 hAt hvalWs hbound
      hDen hTmp hjl hfuel hc31
    by_cases hlt : j < cnt
    · have hj32 : j < 2147483648 := by omega
      have hc32 : cnt < 2147483648 := by omega
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ rL2Cond (boolVal true) := by
        have hc := ev_rL2Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
          hj32 hc32
        have hbt : decide (j < cnt) = true := by
          rw [decide_eq_true_eq]; exact hlt
        rw [hbt] at hc
        exact hc
      have hpowle : 5 ^ (j + 1) ≤ 5 ^ cnt :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hvalMul : bnVal ws * 5 < 2 ^ 5856 := by
        rw [hvalWs, Nat.mul_assoc, ← Nat.pow_succ]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left initVal hpowle) hbound
      have hfit : mulFits ws 5 := mulFits_of_BnAt hAt (by decide) hvalMul
      have hOnce := exs_mul5Once (lc := lc) (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (o := 800) (ws := ws)
        hK h0 hAt hfit (by decide) (by decide)
      obtain ⟨m1, hBodyEx, hAt1, hval1, hfrm1, hK1⟩ := hOnce
      have hDen1 : BnAt m1 sp 1540 wDen :=
        BnAt.preserve (b := sp) (o := 800) hDen hfrm1 (bnDisj_num_den sp)
      have hTmp1 : BnAt m1 sp 2280 wTmp :=
        BnAt.preserve (b := sp) (o := 800) hTmp hfrm1 (bnDisj_num_tmp sp)
      let lcCall : Locals := lc.upd 10 (.int IntTy.i32 1)
      have hBodyEx' : ExS Gen.prog ⟨lc, m, false⟩ rL2Body .normal
          ⟨lcCall, m1, false⟩ := by
        simpa [rL2Body, lcCall] using hBodyEx
      have hite : ExS Gen.prog ⟨lc, m, false⟩
          (.ite rL2Cond rL2Body .brk) .normal ⟨lcCall, m1, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL2Body) (b := .brk) hcondT (truthy_boolVal true)
          (by simpa using hBodyEx')
      have h9Call : lcCall 9 = some (.int IntTy.i32 j) := by
        simp [lcCall, Locals.upd]; exact h9
      have hjnext : j < 2147483647 := by omega
      have hstepEx := exs_rLoopStep lcCall m1 h9Call hjnext
      let lcStep : Locals := lcCall.upd 9 (.int IntTy.i32 (j + 1))
      have hstepEx' : ExS Gen.prog ⟨lcCall, m1, false⟩ rLoopStep .normal
          ⟨lcStep, m1, false⟩ := by
        simpa [lcStep] using hstepEx
      have h0Step : lcStep 0 = some (.ptr sp 0) := by
        simp [lcStep, lcCall, Locals.upd]; exact h0
      have h9Step : lcStep 9 = some (.int IntTy.i32 (j + 1)) := by
        simp [lcStep, Locals.upd]
      have h3Step : lcStep 3 = some (.int IntTy.i32 cnt) := by
        simp [lcStep, lcCall, Locals.upd]; exact h3
      have hvalNext : bnVal (mulResult ws 5) = initVal * 5 ^ (j + 1) := by
        rw [hval1, hvalWs, Nat.mul_assoc, ← Nat.pow_succ]
      have hrec := ih m0 m1 sp origBlk lcStep (j + 1) cnt initVal (mulResult ws 5) wDen wTmp
        hK1 h0Step h9Step h3Step hAt1 hvalNext hbound hDen1 hTmp1
        (by omega) (by omega) hc31
      obtain ⟨lc2, m2, ws2, hLoopEx, h0_2, h9_2, hAt2, hval2, hDen2, hTmp2,
        h12, h32, hK2⟩ := hrec
      have h1fin : lc2 1 = lc 1 := by
        rw [h12]; simp [lcStep, lcCall, Locals.upd]
      have h3fin : lc2 3 = lc 3 := by
        rw [h32]; simp [lcStep, lcCall, Locals.upd]
      have hnext := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL2Cond rL2Body .brk) (step := rLoopStep)
        (s1 := ⟨lcCall, m1, false⟩) hite (Or.inl rfl) hstepEx' hLoopEx
      refine ⟨lc2, m2, ws2, ?_, h0_2, h9_2, hAt2, hval2, hDen2, hTmp2, h1fin, h3fin, hK2⟩
      simpa [rL2Stmt] using hnext
    · have hjeq : j = cnt := by omega
      have hj32 : j < 2147483648 := by omega
      have hc32 : cnt < 2147483648 := by omega
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL2Cond (boolVal false) := by
        have hc := ev_rL2Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
          hj32 hc32
        have hbf : decide (j < cnt) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hbf] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩
          (.ite rL2Cond rL2Body .brk) .brk ⟨lc, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL2Body) (b := .brk) hcondF (truthy_boolVal false)
          (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL2Cond rL2Body .brk) (step := rLoopStep) hite
      have h9eq : lc 9 = some (.int IntTy.i32 cnt) := by simpa [hjeq] using h9
      have hvalFinal : bnVal ws = initVal * 5 ^ cnt := by simpa [hjeq] using hvalWs
      refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hDen, hTmp, rfl, rfl, hK⟩
      simpa [rL2Stmt] using hloop

theorem exs_rL3_fuel : ∀ (fuel : Nat) (m0 m : Mem) (sp : Nat) (origBlk : Block)
    (lc : Locals) (j cnt initVal : Nat) (ws wNum wTmp : List Nat),
    ScratchKeep m0 m sp origBlk →
    lc 0 = some (.ptr sp 0) →
    lc 9 = some (.int IntTy.i32 j) →
    lc 3 = some (.int IntTy.i32 (4294967296 - cnt)) →
    BnAt m sp 1540 ws →
    bnVal ws = initVal * 5 ^ j →
    initVal * 5 ^ cnt < 2 ^ 5856 →
    BnAt m sp 800 wNum →
    BnAt m sp 2280 wTmp →
    j ≤ cnt →
    cnt - j ≤ fuel →
    1 ≤ cnt →
    cnt < 2147483647 →
    ∃ lc' m' ws',
      ExS Gen.prog ⟨lc, m, false⟩ rL3Stmt .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 9 = some (.int IntTy.i32 cnt) ∧
      BnAt m' sp 1540 ws' ∧
      bnVal ws' = initVal * 5 ^ cnt ∧
      BnAt m' sp 800 wNum ∧ BnAt m' sp 2280 wTmp ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      ScratchKeep m0 m' sp origBlk := by
  intro fuel
  induction fuel with
  | zero =>
    intro m0 m sp origBlk lc j cnt initVal ws wNum wTmp hK h0 h9 h3 hAt hvalWs hbound
      hNum hTmp hjl hfuel hc1 hc31
    have hjeq : j = cnt := by omega
    have hj32 : j < 2147483648 := by omega
    have hc32 : cnt < 2147483648 := by omega
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL3Cond (boolVal false) := by
      have hc := ev_rL3Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
        hj32 hc1 hc32
      have hbf : decide (j < cnt) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hbf] at hc
      exact hc
    have hite : ExS Gen.prog ⟨lc, m, false⟩
        (.ite rL3Cond rL3Body .brk) .brk ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := rL3Body) (b := .brk) hcondF (truthy_boolVal false)
        (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := .ite rL3Cond rL3Body .brk) (step := rLoopStep) hite
    have h9eq : lc 9 = some (.int IntTy.i32 cnt) := by simpa [hjeq] using h9
    have hvalFinal : bnVal ws = initVal * 5 ^ cnt := by simpa [hjeq] using hvalWs
    refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hNum, hTmp, rfl, rfl, hK⟩
    simpa [rL3Stmt] using hloop
  | succ fuel ih =>
    intro m0 m sp origBlk lc j cnt initVal ws wNum wTmp hK h0 h9 h3 hAt hvalWs hbound
      hNum hTmp hjl hfuel hc1 hc31
    by_cases hlt : j < cnt
    · have hj32 : j < 2147483648 := by omega
      have hc32 : cnt < 2147483648 := by omega
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ rL3Cond (boolVal true) := by
        have hc := ev_rL3Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
          hj32 hc1 hc32
        have hbt : decide (j < cnt) = true := by
          rw [decide_eq_true_eq]; exact hlt
        rw [hbt] at hc
        exact hc
      have hpowle : 5 ^ (j + 1) ≤ 5 ^ cnt :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hvalMul : bnVal ws * 5 < 2 ^ 5856 := by
        rw [hvalWs, Nat.mul_assoc, ← Nat.pow_succ]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left initVal hpowle) hbound
      have hfit : mulFits ws 5 := mulFits_of_BnAt hAt (by decide) hvalMul
      have hOnce := exs_mul5Once (lc := lc) (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (o := 1540) (ws := ws)
        hK h0 hAt hfit (by decide) (by decide)
      obtain ⟨m1, hBodyEx, hAt1, hval1, hfrm1, hK1⟩ := hOnce
      have hNum1 : BnAt m1 sp 800 wNum :=
        BnAt.preserve (b := sp) (o := 1540) hNum hfrm1 (bnDisj_den_num sp)
      have hTmp1 : BnAt m1 sp 2280 wTmp :=
        BnAt.preserve (b := sp) (o := 1540) hTmp hfrm1 (bnDisj_den_tmp sp)
      let lcCall : Locals := lc.upd 10 (.int IntTy.i32 1)
      have hBodyEx' : ExS Gen.prog ⟨lc, m, false⟩ rL3Body .normal
          ⟨lcCall, m1, false⟩ := by
        simpa [rL3Body, lcCall] using hBodyEx
      have hite : ExS Gen.prog ⟨lc, m, false⟩
          (.ite rL3Cond rL3Body .brk) .normal ⟨lcCall, m1, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL3Body) (b := .brk) hcondT (truthy_boolVal true)
          (by simpa using hBodyEx')
      have h9Call : lcCall 9 = some (.int IntTy.i32 j) := by
        simp [lcCall, Locals.upd]; exact h9
      have hjnext : j < 2147483647 := by omega
      have hstepEx := exs_rLoopStep lcCall m1 h9Call hjnext
      let lcStep : Locals := lcCall.upd 9 (.int IntTy.i32 (j + 1))
      have hstepEx' : ExS Gen.prog ⟨lcCall, m1, false⟩ rLoopStep .normal
          ⟨lcStep, m1, false⟩ := by
        simpa [lcStep] using hstepEx
      have h0Step : lcStep 0 = some (.ptr sp 0) := by
        simp [lcStep, lcCall, Locals.upd]; exact h0
      have h9Step : lcStep 9 = some (.int IntTy.i32 (j + 1)) := by
        simp [lcStep, Locals.upd]
      have h3Step : lcStep 3 = some (.int IntTy.i32 (4294967296 - cnt)) := by
        simp [lcStep, lcCall, Locals.upd]; exact h3
      have hvalNext : bnVal (mulResult ws 5) = initVal * 5 ^ (j + 1) := by
        rw [hval1, hvalWs, Nat.mul_assoc, ← Nat.pow_succ]
      have hrec := ih m0 m1 sp origBlk lcStep (j + 1) cnt initVal (mulResult ws 5) wNum wTmp
        hK1 h0Step h9Step h3Step hAt1 hvalNext hbound hNum1 hTmp1
        (by omega) (by omega) hc1 hc31
      obtain ⟨lc2, m2, ws2, hLoopEx, h0_2, h9_2, hAt2, hval2, hNum2, hTmp2,
        h12, h32, hK2⟩ := hrec
      have h1fin : lc2 1 = lc 1 := by
        rw [h12]; simp [lcStep, lcCall, Locals.upd]
      have h3fin : lc2 3 = lc 3 := by
        rw [h32]; simp [lcStep, lcCall, Locals.upd]
      have hnext := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL3Cond rL3Body .brk) (step := rLoopStep)
        (s1 := ⟨lcCall, m1, false⟩) hite (Or.inl rfl) hstepEx' hLoopEx
      refine ⟨lc2, m2, ws2, ?_, h0_2, h9_2, hAt2, hval2, hNum2, hTmp2, h1fin, h3fin, hK2⟩
      simpa [rL3Stmt] using hnext
    · have hjeq : j = cnt := by omega
      have hj32 : j < 2147483648 := by omega
      have hc32 : cnt < 2147483648 := by omega
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ rL3Cond (boolVal false) := by
        have hc := ev_rL3Cond (lc := lc) (m := m) (j := j) (cnt := cnt) h9 h3
          hj32 hc1 hc32
        have hbf : decide (j < cnt) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hbf] at hc
        exact hc
      have hite : ExS Gen.prog ⟨lc, m, false⟩
          (.ite rL3Cond rL3Body .brk) .brk ⟨lc, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rL3Body) (b := .brk) hcondF (truthy_boolVal false)
          (by simpa using ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := .ite rL3Cond rL3Body .brk) (step := rLoopStep) hite
      have h9eq : lc 9 = some (.int IntTy.i32 cnt) := by simpa [hjeq] using h9
      have hvalFinal : bnVal ws = initVal * 5 ^ cnt := by simpa [hjeq] using hvalWs
      refine ⟨lc, m, ws, ?_, h0, h9eq, hAt, hvalFinal, hNum, hTmp, rfl, rfl, hK⟩
      simpa [rL3Stmt] using hloop

theorem bnBitLen_eq_bitLenNat {ws : List Nat} (hcanon : BnCanon ws)
    (hwords : ∀ w ∈ ws, w < 4294967296) :
    bnBitLen ws = bitLenNat (bnVal ws) := by
  cases hlast : ws.getLast? with
  | none =>
    have hnil : ws = [] := List.getLast?_eq_none_iff.mp hlast
    subst hnil
    simp [bnBitLen, bitLenNat, bnVal]
  | some w =>
    have hwne : w ≠ 0 := by
      intro hw0; apply hcanon; rw [hlast, hw0]
    obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.mp hlast
    have hwlt : w < 4294967296 := hwords w (by rw [hps]; simp)
    have hpswords : ∀ x ∈ ps, x < 4294967296 := by
      intro x hx; exact hwords x (by rw [hps]; exact List.mem_append_left _ hx)
    have hAeq : (4294967296 : Nat) ^ ps.length = 2 ^ (32 * ps.length) := by
      rw [show (4294967296 : Nat) = 2 ^ 32 by decide, Nat.pow_mul]
    have hval : bnVal ws = bnVal ps + 4294967296 ^ ps.length * w := by
      rw [hps, bnVal_single]
    have hlen : ws.length = ps.length + 1 := by rw [hps]; simp
    have hlogw32 : Nat.log2 w < 32 := (Nat.log2_lt hwne).mpr (by omega)
    have hwlow : 2 ^ Nat.log2 w ≤ w := Nat.log2_self_le hwne
    have hwup : w < 2 ^ (Nat.log2 w + 1) := Nat.lt_log2_self
    have hbnBit : bnBitLen ws = 32 * ps.length + (Nat.log2 w + 1) := by
      rw [bnBitLen]
      rw [hlast]
      simp only [wordBitLen, hwne, if_false]
      rw [hlen]
      omega
    have hxpos : bnVal ws ≠ 0 := by
      rw [hval]
      have hge1 : 1 ≤ w := Nat.pos_iff_ne_zero.mpr hwne
      have hpos : 0 < 4294967296 ^ ps.length * w :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hge1
      omega
    have hlog : Nat.log2 (bnVal ws) = 32 * ps.length + Nat.log2 w := by
      rw [Nat.log2_eq_iff hxpos]
      constructor
      · have hlow : 2 ^ (32 * ps.length + Nat.log2 w) ≤ bnVal ws := by
          rw [hval, hAeq]
          rw [Nat.pow_add]
          have hmul : 2 ^ (32 * ps.length) * 2 ^ Nat.log2 w ≤
              2 ^ (32 * ps.length) * w :=
            Nat.mul_le_mul_left _ hwlow
          omega
        exact hlow
      · have hpsup : bnVal ps < 2 ^ (32 * ps.length) := by
          rw [← hAeq]; exact bnVal_lt_pow hpswords
        have hwle : w ≤ 2 ^ (Nat.log2 w + 1) - 1 := by omega
        let A := 2 ^ (32 * ps.length)
        let B := 2 ^ (Nat.log2 w + 1)
        have hAeq' : (4294967296 : Nat) ^ ps.length = A := hAeq
        have hBpos : 1 ≤ B := Nat.pow_pos (by decide)
        have hmul : A * w ≤ A * (B - 1) := Nat.mul_le_mul_left A hwle
        have hadd : A * (B - 1) + A = A * B := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have hle : A ≤ A * B := by
            have := Nat.mul_le_mul_left A hBpos
            simpa using this
          omega
        have hpsupA : bnVal ps < A := hpsup
        have ht : bnVal ps + A * w < A * B := by omega
        have hAB : 2 ^ (32 * ps.length) * 2 ^ Nat.log2 w * 2 = A * B := by
          change 2 ^ (32 * ps.length) * 2 ^ Nat.log2 w * 2 =
            2 ^ (32 * ps.length) * 2 ^ (Nat.log2 w + 1)
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [hval, Nat.pow_add, Nat.pow_add, hAeq']
        change bnVal ps + A * w < A * 2 ^ Nat.log2 w * 2
        rw [hAB]
        exact ht
    unfold bitLenNat
    rw [if_neg hxpos, hlog]
    omega

theorem exsCall_dec_exp {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hscr : F64ScratchAt blk S) (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hintLt : n.intDigits.length < 2 ^ 63) (hleadLt : n.leadZerosOf < 2 ^ 63)
    (hro : false = false) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some 2) 98 [(.var 0)]) .normal
      ⟨lc.upd 2 (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))), m, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0)] [.ptr sp 0] :=
    EvArgs.cons (EvE.var h0) EvArgs.nil
  have hsign : S.expSign = 1 ∨ S.expSign = 4294967295 := by
    rcases hscan with ⟨_, _, _, _, _, _, _, hexpsign, _, _, _, _⟩
    rw [hexpsign]
    unfold NumberLexeme.expSignWord
    by_cases h : n.expSign = some false
    · right; simp [h]
    · left; simp [h]
  have hcnt : 1 ≤ S.intCount := by
    rcases hscan with ⟨_, hintS, _, _, _, _, _, _, _, _, _, _⟩
    rw [hintS]
    have hne : n.intDigits ≠ [] := hwf.1
    cases hd : n.intDigits with
    | nil => exact absurd hd hne
    | cons _ _ => simp
  have hcntMax : S.intCount ≤ 9223372036854775807 := by
    rcases hscan with ⟨_, hintS, _, _, _, _, _, _, _, _, _, _⟩
    rw [hintS]
    have hlt : n.intDigits.length < 2 ^ 63 := hintLt
    have h2 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
    omega
  have hlz : S.leadZeros ≤ 9223372036854775807 := by
    rcases hscan with ⟨_, _, hleadS, _, _, _, _, _, _, _, _, _⟩
    rw [hleadS]
    have hlt : n.leadZerosOf < 2 ^ 63 := hleadLt
    have h2 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
    omega
  obtain ⟨l', hbody⟩ := f64_dec_exp_correct (lc := frameLocals [0] [.ptr sp 0])
    (m := m) (sp := sp) (blk := blk) (S := S) rfl hm hscr hsign hcnt hcntMax hlz
  have hbody' : ExS Gen.prog
      ⟨frameLocals Gen.tg3json__f64_dec_exp.params [.ptr sp 0], m, false⟩
      Gen.tg3json__f64_dec_exp.body
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))) ⟨l', m, false⟩ := by
    rw [show Gen.tg3json__f64_dec_exp.params = [0] from rfl]
    exact hbody
  exact ExS.call_dst (d := 2) (f := 98) (fn := Gen.tg3json__f64_dec_exp)
    hargs rfl rfl hbody'

theorem exsCall_bn_shl {lc : Locals} {m : Mem} {ro : Bool} {sp o : Nat}
    {ws : List Nat} {k d : Nat} {arg1 : Expr}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr sp o))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ arg1 (.int IntTy.i32 k))
    (hAt : BnAt m sp o ws) (hklt : k < bnCapBits) (hkpos : 0 < k)
    (hfit : bnShlFits ws k) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some d) 89 [(.field (.var 0) o), arg1]) .normal
        ⟨lc.upd d (.int IntTy.i32 1), m', ro⟩ ∧
      BnAt m' sp o (bnShlLimbs ws k) ∧
      bnVal (bnShlLimbs ws k) = bnVal ws * 2 ^ k ∧
      MemFrame m m' sp o := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o), arg1] [.ptr sp o, .int IntTy.i32 k] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', hbody, hAt', hval, hfrm⟩ :=
    tg3json__bn_shl_correct (frameLocals [0, 1] [.ptr sp o, .int IntTy.i32 k])
      m ro sp o ws k rfl rfl hAt hklt hkpos hfit hro
  exact ⟨m', ExS.call_dst (d := d) (f := 89) (fn := Gen.tg3json__bn_shl)
    hargs rfl rfl hbody, hAt', hval, hfrm⟩

theorem exsCall_bn_div_rem {lc : Locals} {m : Mem} {ro : Bool} {sp : Nat}
    {wN wD : List Nat}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 800) (.ptr sp 800))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 1540) (.ptr sp 1540))
    (hN : BnAt m sp 800 wN) (hD : BnAt m sp 1540 wD)
    (hdpos : 0 < bnVal wD) (hq : bnVal wN / bnVal wD < 2 ^ 54)
    (hro : ro = false) :
    ∃ m' wR, ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)]) .normal
        ⟨lc.upd 11 (.int IntTy.u64 (bnVal wN / bnVal wD)), m', ro⟩ ∧
      BnAt m' sp 800 wR ∧ bnVal wR = bnVal wN % bnVal wD ∧
      BnAt m' sp 1540 wD ∧ MemFrame m m' sp 800 := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) 800), (.field (.var 0) 1540)]
      [.ptr sp 800, .ptr sp 1540] :=
    EvArgs.cons harg0 (EvArgs.cons harg1 EvArgs.nil)
  obtain ⟨lc', m', wR, hbody, hAt', hval, hD', hfrm⟩ :=
    tg3json__bn_div_rem_correct (frameLocals [0, 1] [.ptr sp 800, .ptr sp 1540])
      m ro sp 800 sp 1540 wN wD rfl rfl hN hD (bnDisj_num_den sp) hdpos hq hro
  exact ⟨m', wR, ExS.call_dst (d := 11) (f := 95) (fn := Gen.tg3json__bn_div_rem)
    hargs rfl rfl hbody, hAt', hval, hD', hfrm⟩

theorem exsCall_bn_round {lc : Locals} {m : Mem} {ro : Bool} {sp : Nat}
    {wR wD wT : List Nat} {q sticky : Nat}
    (harg0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 800) (.ptr sp 800))
    (harg1 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 1540) (.ptr sp 1540))
    (harg2 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 11) (.int IntTy.u64 q))
    (harg3 : EvE Gen.prog ⟨lc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 3028)) (.int IntTy.i32 sticky))
    (harg4 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 2280) (.ptr sp 2280))
    (hR : BnAt m sp 800 wR) (hD : BnAt m sp 1540 wD) (hT : BnAt m sp 2280 wT)
    (hq : q < 18446744073709551616) (hfit : bnShlFits wR 1)
    (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩
        (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
          (.var 11), (.load (.int IntTy.i32) (.field (.var 0) 3028)),
          (.field (.var 0) 2280)]) .normal
        ⟨lc.upd 11 (.int IntTy.u64
          (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)), m', ro⟩ ∧
      BnAt m' sp 2280 (bnShlLimbs wR 1) ∧
      BnAt m' sp 800 wR ∧ BnAt m' sp 1540 wD ∧
      bnVal (bnShlLimbs wR 1) = 2 * bnVal wR ∧ MemFrame m m' sp 2280 := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) 800), (.field (.var 0) 1540), (.var 11),
        (.load (.int IntTy.i32) (.field (.var 0) 3028)), (.field (.var 0) 2280)]
      [.ptr sp 800, .ptr sp 1540, .int IntTy.u64 q, .int IntTy.i32 sticky, .ptr sp 2280] :=
    EvArgs.cons harg0 (EvArgs.cons harg1
      (EvArgs.cons harg2 (EvArgs.cons harg3
        (EvArgs.cons harg4 EvArgs.nil))))
  obtain ⟨lc', m', hbody, hT', hR', hD', hval, hfrm⟩ :=
    tg3json__bn_round_correct (frameLocals [0,1,2,3,4]
      [.ptr sp 800, .ptr sp 1540, .int IntTy.u64 q, .int IntTy.i32 sticky, .ptr sp 2280])
      m ro sp 800 sp 1540 sp 2280 wR wD wT q sticky rfl rfl rfl rfl rfl
      hR hD hT (bnDisj_tmp_num sp) (bnDisj_tmp_den sp) hq hfit hro
  exact ⟨m', ExS.call_dst (d := 11) (f := 96) (fn := Gen.tg3json__bn_round)
    hargs rfl rfl hbody, hT', hR', hD', hval, hfrm⟩

theorem evLoadKeepI32 {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {lc : Locals} {f : F64Field}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (hm : m sp = some blk) (hscr : F64ScratchAt origBlk S)
    (hoff : 3020 ≤ f.off) (hf : f.width = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) f.off))
      (.int IntTy.i32 (F64Sc.get S f)) :=
  ScratchKeep.evLoadFieldI32 hK h0 hm hscr hoff hf

theorem evRoundSignBits {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {lc : Locals}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (hm : m sp = some blk) (hscr : F64ScratchAt origBlk S) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)) := by
  let s : State := ⟨lc, m, false⟩
  have hneg0 := evLoadKeepI32 (lc := lc) (f := .neg) hK h0 hm hscr (by decide) rfl
  have hneg : EvE Gen.prog s
      (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.int IntTy.i32 S.neg) := by
    simpa [s, F64Sc.get, F64Field.off] using hneg0
  have hbc : truthy (.int IntTy.i32 S.neg) = .ok (decide (S.neg ≠ 0)) := by
    by_cases hz : S.neg = 0 <;> simp [truthy, hz]
  by_cases hn : S.neg ≠ 0
  · have htrue : decide (S.neg ≠ 0) = true := by simp [hn]
    have hc1 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.int IntTy.u64 1) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, true⟩ 1))
        (evalCast_u64_i32_small 1 (by decide))
    have hshl := EvE.bin (p := Gen.prog) (s := s) (op := .shl)
      (t := some ⟨64, false⟩) hc1
      (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, true⟩ 63))
      (td_evalBin_shl_u64 1 63 (by decide) (by decide))
    have hmod : (1 * 2 ^ 63 % 18446744073709551616 : Nat) = 2 ^ 63 := by decide
    rw [hmod] at hshl
    have hv : EvE Gen.prog s
        (if decide (S.neg ≠ 0) = true
          then (.bin .shl (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 63)))
          else (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.int IntTy.u64 (2 ^ 63)) := by
      simp [htrue, hshl]
    have hcond := EvE.cond (p := Gen.prog) (s := s)
      (c := .load (.int IntTy.i32) (.field (.var 0) 3020))
      (a := .bin .shl (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.const (.int ⟨32, true⟩ 63)))
      (b := .cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      hneg hbc hv
    simpa [s, hn] using hcond
  · have hfalse : decide (S.neg ≠ 0) = false := by simp [hn]
    have hc0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
        (.int IntTy.u64 0) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 0))
        (evalCast_u64_i32_small 0 (by decide))
    have hv : EvE Gen.prog s
        (if decide (S.neg ≠ 0) = true
          then (.bin .shl (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 63)))
          else (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.int IntTy.u64 0) := by
      simp [hfalse, hc0]
    have hcond := EvE.cond (p := Gen.prog) (s := s)
      (c := .load (.int IntTy.i32) (.field (.var 0) 3020))
      (a := .bin .shl (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.const (.int ⟨32, true⟩ 63)))
      (b := .cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      hneg hbc hv
    simpa [s, hn] using hcond

theorem exsStoreVar1U64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {v : Nat} {e : Expr}
    (h1 : lc 1 = some (.ptr sp 3056)) (hm : m sp = some blk)
    (hlen : blk.length = F64ScratchSize)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.u64) (.var 1) e) .normal
      ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 v)), false⟩ :=
  ExS.store (EvE.var h1) he rfl
    (store_int m sp 3056 blk hm IntTy.u64 v (by rw [hlen]; decide))

theorem ExS.retI32 {lc : Locals} {m : Mem} {ro : Bool} (v : Nat) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.ret (some (.const (.int IntTy.i32 v))))
      (.ret (some (.int IntTy.i32 v))) ⟨lc, m, ro⟩ :=
  ExS.ret (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 v))


theorem evalUn_lnot_i32_eq (v : Nat) :
    evalUn .lnot IntTy.i32 (.int IntTy.i32 v) =
      .ok (boolVal (!(show Bool from decide (v ≠ 0)))) := by
  unfold evalUn truthy
  rfl

theorem evalUn_lnot_zero_true :
    evalUn .lnot IntTy.i32 (.int IntTy.i32 0) = .ok (boolVal true) := by
  simpa using evalUn_lnot_i32_eq 0

theorem evalUn_lnot_succ_false {v : Nat} (hv : v ≠ 0) :
    evalUn .lnot IntTy.i32 (.int IntTy.i32 v) = .ok (boolVal false) := by
  have h : decide (v ≠ 0) = true := by simp [hv]
  simpa [h] using evalUn_lnot_i32_eq v

theorem evalCast_u64_u32_raw (n : Nat) (hn : n < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 n) = .ok (.int IntTy.u64 n) := by
  have hn64 : n < 18446744073709551616 := by omega
  simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn64]

theorem evalBin_add_i32_toIntWrap (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296)
    (hlo : -2147483648 ≤ IntTy.i32.toInt a + IntTy.i32.toInt b)
    (hhi : IntTy.i32.toInt a + IntTy.i32.toInt b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (IntTy.i32.toInt a + IntTy.i32.toInt b))) := by
  have hrange : IntTy.i32.inRange (IntTy.i32.toInt a + IntTy.i32.toInt b) = true :=
    sx_inRange_i32 _ hlo hhi
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  change (arith IntTy.i32 (IntTy.i32.toInt a + IntTy.i32.toInt b) =
    .ok (.int IntTy.i32 (IntTy.i32.wrap (IntTy.i32.toInt a + IntTy.i32.toInt b))))
  have hrange' : ({ width := 32, signed := true } : IntTy).inRange
      (({ width := 32, signed := true } : IntTy).toInt a +
        ({ width := 32, signed := true } : IntTy).toInt b) = true := by
    simpa [IntTy.i32] using hrange
  unfold arith
  simp [IntTy.i32, hrange']

theorem evalBin_sub_i32_toIntWrap (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296)
    (hlo : -2147483648 ≤ IntTy.i32.toInt a - IntTy.i32.toInt b)
    (hhi : IntTy.i32.toInt a - IntTy.i32.toInt b < 2147483648) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (IntTy.i32.toInt a - IntTy.i32.toInt b))) := by
  have hrange : IntTy.i32.inRange (IntTy.i32.toInt a - IntTy.i32.toInt b) = true :=
    sx_inRange_i32 _ hlo hhi
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  change (arith IntTy.i32 (IntTy.i32.toInt a - IntTy.i32.toInt b) =
    .ok (.int IntTy.i32 (IntTy.i32.wrap (IntTy.i32.toInt a - IntTy.i32.toInt b))))
  have hrange' : ({ width := 32, signed := true } : IntTy).inRange
      (({ width := 32, signed := true } : IntTy).toInt a -
        ({ width := 32, signed := true } : IntTy).toInt b) = true := by
    simpa [IntTy.i32] using hrange
  unfold arith
  simp [IntTy.i32, hrange']

theorem evVarGtConst {lc : Locals} {m : Mem} {ro : Bool} {i : Nat} {d : Int} {c : Nat}
    (hi : lc i = some (.int IntTy.i32 (IntTy.i32.wrap d)))
    (hd : -2147483648 ≤ d ∧ d < 2147483648)
    (hc : c < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .gt (some ⟨32, true⟩) (.var i) (.const (.int ⟨32, true⟩ c)))
      (boolVal (decide (d > (c : Int)))) := by
  have hraw : IntTy.i32.wrap d < 4294967296 := sx_i32_wrap_lt d
  have hbin := evalBin_gt_i32_toInt (IntTy.i32.wrap d) c hraw (by omega)
  have hto : IntTy.i32.toInt (IntTy.i32.wrap d) = d :=
    sx_i32_toInt_wrap d hd.1 hd.2
  rw [hto, td_toInt_i32_small c hc] at hbin
  exact EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hi)
    (EvE.const (.int ⟨32, true⟩ c)) hbin

theorem evVarLtNegConst {lc : Locals} {m : Mem} {ro : Bool} {i : Nat} {d : Int} {c : Nat}
    (hi : lc i = some (.int IntTy.i32 (IntTy.i32.wrap d)))
    (hd : -2147483648 ≤ d ∧ d < 2147483648)
    (hc1 : 1 ≤ c) (hc : c < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some ⟨32, true⟩) (.var i)
        (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ c))))
      (boolVal (decide (d < -((c : Int))))) := by
  have hraw : IntTy.i32.wrap d < 4294967296 := sx_i32_wrap_lt d
  have hneg : EvE Gen.prog ⟨lc, m, ro⟩
      (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ c)))
      (.int IntTy.i32 (IntTy.i32.wrap (-(c : Int)))) :=
    EvE.un (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 c))
      (d64_evalUnNegI32Small c (by omega))
  have hcraw : IntTy.i32.wrap (-(c : Int)) < 4294967296 := sx_i32_wrap_lt (-(c : Int))
  have hbin := evalBin_lt_i32_toInt (IntTy.i32.wrap d)
    (IntTy.i32.wrap (-(c : Int))) hraw hcraw
  have htoD : IntTy.i32.toInt (IntTy.i32.wrap d) = d :=
    sx_i32_toInt_wrap d hd.1 hd.2
  have htoC : IntTy.i32.toInt (IntTy.i32.wrap (-(c : Int))) = -((c : Int)) :=
    sx_i32_toInt_wrap (-(c : Int)) (by omega) (by omega)
  rw [htoD, htoC] at hbin
  exact EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hi) hneg hbin

theorem i32_wrap_neg_small {cnt : Nat} (hc1 : 1 ≤ cnt) (hc31 : cnt < 2147483648) :
    IntTy.i32.wrap (-(cnt : Int)) = 4294967296 - cnt := by
  unfold IntTy.wrap IntTy.i32 IntTy.modulus
  rw [show (2 : Nat) ^ 32 = 4294967296 by decide]
  change (((-(cnt : Int)) % (4294967296 : Int)).toNat) = 4294967296 - cnt
  have hpos : 0 ≤ (-(cnt : Int)) + (4294967296 : Int) := by omega
  have hlt : (-(cnt : Int)) + (4294967296 : Int) < (4294967296 : Int) := by omega
  have hsub : (-(cnt : Int)) - ((-(cnt : Int)) + (4294967296 : Int)) = -(4294967296 : Int) := by
    omega
  have hem : (-(cnt : Int)) % (4294967296 : Int) =
      ((-(cnt : Int)) + (4294967296 : Int)) % (4294967296 : Int) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (by
      rw [hsub]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩)
  rw [hem]
  have hcast : (-(cnt : Int)) + (4294967296 : Int) = ((4294967296 - cnt : Nat) : Int) := by omega
  rw [hcast, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast _

theorem evVarLtZero {lc : Locals} {m : Mem} {ro : Bool} {i : Nat} {d : Int}
    (hi : lc i = some (.int IntTy.i32 (IntTy.i32.wrap d)))
    (hd : -2147483648 ≤ d ∧ d < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some ⟨32, true⟩) (.var i) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (decide (d < 0))) := by
  have hraw : IntTy.i32.wrap d < 4294967296 := sx_i32_wrap_lt d
  have hbin := evalBin_lt_i32_toInt (IntTy.i32.wrap d) 0 hraw (by decide)
  have hto : IntTy.i32.toInt (IntTy.i32.wrap d) = d := sx_i32_toInt_wrap d hd.1 hd.2
  rw [hto, td_toInt_i32_small 0 (by decide)] at hbin
  exact EvE.bin (EvE.var hi) (EvE.const (.int ⟨32, true⟩ 0)) hbin

theorem evVarGeZero {lc : Locals} {m : Mem} {ro : Bool} {i : Nat} {d : Int}
    (hi : lc i = some (.int IntTy.i32 (IntTy.i32.wrap d)))
    (hd : -2147483648 ≤ d ∧ d < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .ge (some ⟨32, true⟩) (.var i) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (decide (d ≥ 0))) := by
  have hraw : IntTy.i32.wrap d < 4294967296 := sx_i32_wrap_lt d
  have hbin := evalBin_ge_i32_toInt (IntTy.i32.wrap d) 0 hraw (by decide)
  have hto : IntTy.i32.toInt (IntTy.i32.wrap d) = d := sx_i32_toInt_wrap d hd.1 hd.2
  rw [hto, td_toInt_i32_small 0 (by decide)] at hbin
  exact EvE.bin (EvE.var hi) (EvE.const (.int ⟨32, true⟩ 0)) hbin

theorem exs_round_loop1 {lc : Locals} {m0 m : Mem} {sp : Nat}
    {origBlk blk : Block} {S : F64Sc} {n : NumberLexeme}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hNum : BnAt m sp 800 []) (hDen : BnAt m sp 1540 [1])
    (hTmp : BnAt m sp 2280 []) (hndle : S.ndig ≤ 800) :
    ∃ lc' m' wsN,
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.set 9 (.const (.int IntTy.i32 0))) rL1Stmt) .normal
        ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 9 = some (.int IntTy.i32 S.ndig) ∧
      BnAt m' sp 800 wsN ∧ bnVal wsN = digitsToNat S.digs ∧
      BnAt m' sp 1540 [1] ∧ BnAt m' sp 2280 [] ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      ScratchKeep m0 m' sp origBlk := by
  let lc0 := lc.upd 9 (.int IntTy.i32 0)
  have hset9 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 9 (.const (.int IntTy.i32 0))) .normal ⟨lc0, m, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 9)
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
    simpa [lc0] using h
  have h0c : lc0 0 = some (.ptr sp 0) := by simp [lc0, Locals.upd, h0]
  have h9c : lc0 9 = some (.int IntTy.i32 0) := by simp [lc0, Locals.upd]
  have hval0 : bnVal ([] : List Nat) = digitsToNat (S.digs.take 0) := by simp [digitsToNat]
  obtain ⟨lc', m', wsN, hloop, h0', h9', hAt', hval', hDen', hTmp',
    h1c0, h3c0, hK'⟩ :=
    exs_rL1_fuel S.ndig m0 m sp origBlk blk S n lc0 0 [] [1] []
      hK h0c h9c hm hscr hscan hwf hNum hval0 hDen hTmp (Nat.zero_le _) (by omega) (by decide)
  have h1' : lc' 1 = lc 1 := by rw [h1c0]; simp [lc0, Locals.upd]
  have h3' : lc' 3 = lc 3 := by rw [h3c0]; simp [lc0, Locals.upd]
  refine ⟨lc', m', wsN, ?_, h0', h9', hAt', hval', hDen', hTmp', h1', h3', hK'⟩
  exact ExS.seq hset9 (by simpa [rL1Stmt] using hloop)

theorem exs_round_loops_nonneg {lc : Locals} {m0 m : Mem} {sp : Nat}
    {origBlk blk : Block} {S : F64Sc} {n : NumberLexeme} {e10 : Nat}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 e10))
    (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hNum : BnAt m sp 800 []) (hDen : BnAt m sp 1540 [1])
    (hTmp : BnAt m sp 2280 []) (hndle : S.ndig ≤ 800)
    (he10 : e10 ≤ 309) :
    ∃ lc' m' wsN wsD,
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.seq (.set 9 (.const (.int IntTy.i32 0))) rL1Stmt)
          (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
            (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt)))
        .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      lc' 3 = some (.int IntTy.i32 e10) ∧
      BnAt m' sp 800 wsN ∧ bnVal wsN = digitsToNat S.digs * 5 ^ e10 ∧
      BnAt m' sp 1540 wsD ∧ bnVal wsD = 1 ∧ BnAt m' sp 2280 [] ∧
      ScratchKeep m0 m' sp origBlk := by
  obtain ⟨lc1, m1, ws1, hLoop1, h0_1, h9_1, hNum1, hval1, hDen1, hTmp1,
    h1_1, h3_1, hK1⟩ :=
    exs_round_loop1 (lc := lc) (m0 := m0) (m := m) (sp := sp)
      (origBlk := origBlk) (blk := blk) (S := S) (n := n)
      hK h0 hm hscr hscan hwf hNum hDen hTmp hndle
  let lc2 : Locals := lc1.upd 9 (.int IntTy.i32 0)
  have hset9 : ExS Gen.prog ⟨lc1, m1, false⟩
      (.set 9 (.const (.int IntTy.i32 0))) .normal ⟨lc2, m1, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc1, m1, false⟩) (i := 9)
      (EvE.const (p := Gen.prog) (s := ⟨lc1, m1, false⟩) (.int IntTy.i32 0))
    simpa [lc2] using h
  have h9_2 : lc2 9 = some (.int IntTy.i32 0) := by simp [lc2, Locals.upd]
  have h0_2 : lc2 0 = some (.ptr sp 0) := by simp [lc2, Locals.upd, h0_1]
  have h1_2 : lc2 1 = some (.ptr sp 3056) := by
    simp [lc2, Locals.upd, h1_1, h1p]
  have h3_2 : lc2 3 = some (.int IntTy.i32 e10) := by
    simp [lc2, Locals.upd, h3_1, h3]
  have h3_1v : lc1 3 = some (.int IntTy.i32 e10) := by
    rw [h3_1]; exact h3
  have hwrapE : IntTy.i32.wrap (e10 : Int) = e10 := by
    rw [td_wrap_i32_small (e10 : Int) (by omega) (by omega)]
    simp
  have h3w : lc1 3 = some (.int IntTy.i32 (IntTy.i32.wrap (e10 : Int))) := by
    simpa [hwrapE] using h3_1v
  have hcond0 := evVarGeZero (lc := lc1) (m := m1) (ro := false) (i := 3)
    (d := (e10 : Int)) h3w (by omega)
  have hdec : decide ((e10 : Int) ≥ 0) = true := by simp
  rw [hdec] at hcond0
  -- capacity bound for loop2
  have hdigitsLt : digitsToNat S.digs < 2 ^ 5856 := by
    have hall : ∀ b ∈ S.digs, isDigit b = true := by
      rcases hscan with ⟨_, _, _, hdigsEq, _, _, _, _, _, _, _, _⟩
      rw [hdigsEq]
      exact NumberLexeme.keptDigits_all_digit hwf
    have hlt := digitsToNat_lt_ten_pow hall
    have hlen : S.digs.length ≤ 800 := hscr.hwf.1
    exact Nat.lt_trans hlt (pow10_le_800_lt_two5856 hlen)
  have hdigitsLow : digitsToNat S.digs < 2 ^ 2658 := by
    have hall : ∀ b ∈ S.digs, isDigit b = true := by
      rcases hscan with ⟨_, _, _, hdigsEq, _, _, _, _, _, _, _, _⟩
      rw [hdigsEq]
      exact NumberLexeme.keptDigits_all_digit hwf
    have hlt := digitsToNat_lt_ten_pow hall
    have hlen : S.digs.length ≤ 800 := hscr.hwf.1
    have hpow : (10 : Nat) ^ S.digs.length ≤ 10 ^ 800 :=
      Nat.pow_le_pow_right (by decide) hlen
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_refl _) hlt)
      (Nat.le_trans hpow (Nat.le_of_lt pow10_800_lt_two2658))
  have hpow5 : 5 ^ e10 < 2 ^ 718 := by
    have hmono := Nat.pow_le_pow_right (by decide : 0 < (5 : Nat)) he10
    exact Nat.lt_of_le_of_lt hmono pow5_309_lt
  have hbound : digitsToNat S.digs * 5 ^ e10 < 2 ^ 5856 := by
    have hmul : digitsToNat S.digs * 5 ^ e10 < 2 ^ 2658 * 2 ^ 718 :=
      Nat.mul_lt_mul_of_lt_of_lt hdigitsLow hpow5
    have hpowadd : (2 : Nat) ^ 2658 * 2 ^ 718 = 2 ^ 3376 := by
      rw [← Nat.pow_add]
    have hlt : (2 : Nat) ^ 3376 < 2 ^ 5856 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨lc3, m2, wsN, hLoop2, h0_3, h9_3, hNum2, hval2, hDen2, hTmp2,
    h1_3, h3_3, hK2⟩ :=
    exs_rL2_fuel e10 m0 m1 sp origBlk lc2 0 e10 (digitsToNat S.digs) ws1 [1] []
      hK1 h0_2 h9_2 h3_2 hNum1 (by rw [hval1]; simp) hbound hDen1 hTmp1
      (Nat.zero_le _) (by omega) (by omega)
  have h2branch : ExS Gen.prog ⟨lc1, m1, false⟩
      (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt) .normal ⟨lc3, m2, false⟩ :=
    ExS.seq hset9 (by simpa [rL2Stmt] using hLoop2)
  have hite : ExS Gen.prog ⟨lc1, m1, false⟩
      (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
        (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt))
      .normal ⟨lc3, m2, false⟩ :=
    ExS.ite (bc := true) hcond0 (truthy_boolVal true) (by exact h2branch)
  have hall := ExS.seq hLoop1 hite
  have h1fin : lc3 1 = some (.ptr sp 3056) := by rw [h1_3, h1_2]
  have h3fin : lc3 3 = some (.int IntTy.i32 e10) := by rw [h3_3, h3_2]
  refine ⟨lc3, m2, wsN, [1], ?_, h0_3, h1fin, h3fin, hNum2, hval2, hDen2, by simp, hTmp2, hK2⟩
  simpa [rL1Stmt] using hall

theorem exs_round_loops_neg {lc : Locals} {m0 m : Mem} {sp : Nat}
    {origBlk blk : Block} {S : F64Sc} {n : NumberLexeme} {cnt : Nat}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 (4294967296 - cnt)))
    (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hNum : BnAt m sp 800 []) (hDen : BnAt m sp 1540 [1])
    (hTmp : BnAt m sp 2280 []) (hndle : S.ndig ≤ 800)
    (hc1 : 1 ≤ cnt) (hcntle : cnt ≤ 1149) :
    ∃ lc' m' wsN wsD,
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.seq (.set 9 (.const (.int IntTy.i32 0))) rL1Stmt)
          (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
            (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt)))
        .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      lc' 3 = some (.int IntTy.i32 (4294967296 - cnt)) ∧
      BnAt m' sp 800 wsN ∧ bnVal wsN = digitsToNat S.digs ∧
      BnAt m' sp 1540 wsD ∧ bnVal wsD = 5 ^ cnt ∧ BnAt m' sp 2280 [] ∧
      ScratchKeep m0 m' sp origBlk := by
  obtain ⟨lc1, m1, ws1, hLoop1, h0_1, h9_1, hNum1, hval1, hDen1, hTmp1,
    h1_1, h3_1, hK1⟩ :=
    exs_round_loop1 (lc := lc) (m0 := m0) (m := m) (sp := sp)
      (origBlk := origBlk) (blk := blk) (S := S) (n := n)
      hK h0 hm hscr hscan hwf hNum hDen hTmp hndle
  let lc2 : Locals := lc1.upd 9 (.int IntTy.i32 0)
  have hset9 : ExS Gen.prog ⟨lc1, m1, false⟩
      (.set 9 (.const (.int IntTy.i32 0))) .normal ⟨lc2, m1, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc1, m1, false⟩) (i := 9)
      (EvE.const (p := Gen.prog) (s := ⟨lc1, m1, false⟩) (.int IntTy.i32 0))
    simpa [lc2] using h
  have h9_2 : lc2 9 = some (.int IntTy.i32 0) := by simp [lc2, Locals.upd]
  have h0_2 : lc2 0 = some (.ptr sp 0) := by simp [lc2, Locals.upd, h0_1]
  have h1_2 : lc2 1 = some (.ptr sp 3056) := by
    simp [lc2, Locals.upd, h1_1, h1p]
  have h3_1v : lc1 3 = some (.int IntTy.i32 (4294967296 - cnt)) := by
    rw [h3_1]; exact h3
  have h3_2 : lc2 3 = some (.int IntTy.i32 (4294967296 - cnt)) := by
    simp [lc2, Locals.upd, h3_1v]
  have hcnt31 : cnt < 2147483648 := by omega
  have hwrapNeg : IntTy.i32.wrap (-(cnt : Int)) = 4294967296 - cnt :=
    i32_wrap_neg_small hc1 hcnt31
  have h3w1 : lc1 3 = some (.int IntTy.i32 (IntTy.i32.wrap (-(cnt : Int)))) := by
    rw [hwrapNeg]; exact h3_1v
  have hcond0 := evVarGeZero (lc := lc1) (m := m1) (ro := false) (i := 3)
    (d := -(cnt : Int)) h3w1 (by omega)
  have hdec : decide (-(cnt : Int) ≥ 0) = false := by
    rw [decide_eq_false_iff_not]; omega
  rw [hdec] at hcond0
  -- capacity for loop3
  have hpow5 : 5 ^ cnt < 2 ^ 2668 := by
    have hmono := Nat.pow_le_pow_right (by decide : 0 < (5 : Nat)) hcntle
    have hlt := pow5_1149_lt
    have hle : (5 : Nat) ^ 1149 ≤ 2 ^ 2668 := Nat.le_of_lt hlt
    exact Nat.lt_of_le_of_lt hmono hlt
  have hbound0 : (1 : Nat) * 5 ^ cnt < 2 ^ 5856 := by
    have h2 : (2 : Nat) ^ 2668 < 2 ^ 5856 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    simpa using Nat.lt_trans hpow5 h2
  have hvalDen0 : bnVal ([1] : List Nat) = 1 * 5 ^ 0 := by simp [bnVal]
  obtain ⟨lc3o, m2, wsD, hLoop3, h0_3, h9_3, hDen2, hvalDen2, hNum2, hTmp2,
    h1_3, h3_3, hK2⟩ :=
    exs_rL3_fuel cnt m0 m1 sp origBlk lc2 0 cnt 1 [1] ws1 []
      hK1 h0_2 h9_2 h3_2 hDen1 hvalDen0 hbound0 hNum1 hTmp1
      (Nat.zero_le _) (by omega) hc1 (by omega)
  have h3branch : ExS Gen.prog ⟨lc1, m1, false⟩
      (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt) .normal ⟨lc3o, m2, false⟩ :=
    ExS.seq hset9 (by simpa [rL3Stmt] using hLoop3)
  have hite : ExS Gen.prog ⟨lc1, m1, false⟩
      (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
        (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt))
      .normal ⟨lc3o, m2, false⟩ :=
    ExS.ite (bc := false) hcond0 (truthy_boolVal false) (by exact h3branch)
  have hall := ExS.seq hLoop1 hite
  have h1fin : lc3o 1 = some (.ptr sp 3056) := by rw [h1_3, h1_2]
  have h3fin : lc3o 3 = some (.int IntTy.i32 (4294967296 - cnt)) := by
    rw [h3_3, h3_2]
  refine ⟨lc3o, m2, ws1, wsD, ?_, h0_3, h1fin, h3fin,
    hNum2, hval1, hDen2, by simpa using hvalDen2, hTmp2, hK2⟩
  simpa [rL1Stmt] using hall

theorem bn_cmp_any_ro
    (lc : Locals) (m : Mem) (ro : Bool)
    (bd od bs os : Nat) (wd ws : List Nat)
    (h0 : lc 0 = some (.ptr bd od))
    (h1 : lc 1 = some (.ptr bs os))
    (hD : BnAt m bd od wd) (hS : BnAt m bs os ws) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
        (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc', m, ro⟩ := by
  rcases hD with ⟨blkD, hmD, hfD, hcanonD⟩
  rcases hS with ⟨blkS, hmS, hfS, hcanonS⟩
  have hlenA0 := evBnLenVar (ro := ro) (j := 0) h0 hmD hfD
  have hlenA : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenAExpr (.int IntTy.i32 wd.length) := by
    simpa [cmpLenAExpr] using hlenA0
  have hlenB0 := evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
  have hlenB : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenBExpr (.int IntTy.i32 ws.length) := by
    simpa [cmpLenBExpr] using hlenB0
  have hlenSA : wd.length < 2147483648 := by
    have h := hfD.1.2.1; simp only [bnCapLimbs] at h; omega
  have hlenSB : ws.length < 2147483648 := by
    have h := hfS.1.2.1; simp only [bnCapLimbs] at h; omega
  have hneRaw := EvE.bin hlenA hlenB
    (bnEvalBin_ne_i32_small wd.length ws.length hlenSA hlenSB)
  have hgtRaw := EvE.bin hlenA hlenB
    (bnEvalBin_gt_i32_small wd.length ws.length hlenSA hlenSB)
  by_cases hlenNe : wd.length ≠ ws.length
  · -- unequal lengths: early return
    have hneT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenNeExpr (boolVal true) := by
      have hdec : decide (wd.length ≠ ws.length) = true := by simp [hlenNe]
      simpa [cmpLenNeExpr, hdec] using hneRaw
    have hneB : wd.length ≠ ws.length := hlenNe
    by_cases hgt : wd.length > ws.length
    · have hgtT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenGtExpr (boolVal true) := by
        have hdec : decide (wd.length > ws.length) = true := by simp [hgt]
        simpa [cmpLenGtExpr, hdec] using hgtRaw
      have hretExpr : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenRetExpr (.int IntTy.i32 1) := by
        unfold cmpLenRetExpr
        exact EvE.cond hgtT (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
      have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip)
          (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
        exact ExS.ite (bc := true) hneT (truthy_boolVal true) (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq_ret hEarly
      have hval : bnCmpVal wd ws = 1 := by
        unfold bnCmpVal
        have hnotlt : ¬ wd.length < ws.length := by omega
        simp [hnotlt, hgt]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc, m, ro⟩ := by
        simpa [hval] using hbody
      exact ⟨lc, hbody'⟩
    · have hlt : wd.length < ws.length := by omega
      have hgtF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenGtExpr (boolVal false) := by
        have hdec : ¬ (wd.length > ws.length) := by omega
        simpa [cmpLenGtExpr, hdec] using hgtRaw
      have hneg : EvE Gen.prog ⟨lc, m, ro⟩
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
      have hretExpr : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenRetExpr
          (.int IntTy.i32 4294967295) := by
        unfold cmpLenRetExpr
        exact EvE.cond hgtF (truthy_boolVal false) hneg
      have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip)
          (.ret (some (.int IntTy.i32 4294967295))) ⟨lc, m, ro⟩ := by
        exact ExS.ite (bc := true) hneT (truthy_boolVal true) (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 4294967295))) ⟨lc, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq_ret hEarly
      have hval : bnCmpVal wd ws = 4294967295 := by
        unfold bnCmpVal
        simp [hlt]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc, m, ro⟩ := by
        simpa [hval] using hbody
      exact ⟨lc, hbody'⟩
  · have hlenEq : wd.length = ws.length := by omega
    have hneF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenNeExpr (boolVal false) := by
      have hdec : ¬ (wd.length ≠ ws.length) := by omega
      simpa [cmpLenNeExpr, hdec] using hneRaw
    have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
        (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip) .normal
        ⟨lc, m, ro⟩ := by
      exact ExS.ite (bc := false) hneF (truthy_boolVal false) ExS.skip
    have hcmpEq : bnCmpVal wd ws = cmpLimbsDown wd.reverse ws.reverse := by
      unfold bnCmpVal
      have hnotlt : ¬ wd.length < ws.length := by omega
      have hnotgt : ¬ wd.length > ws.length := by omega
      simp [hnotlt, hnotgt]
    by_cases hlen0 : wd.length = 0
    · -- empty both: set i=-1, loop exits, return 0
      have hlenA0ev : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenAExpr (.int IntTy.i32 0) := by
        simpa [hlen0] using hlenA
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin hlenA0ev (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      let lcA := lc.upd 2 (.int IntTy.i32 4294967295)
      have hsetI : ExS Gen.prog ⟨lc, m, ro⟩ cmpSetI .normal ⟨lcA, m, ro⟩ := by
        unfold cmpSetI lcA
        exact ExS.set hsub
      have hneg := bn_cmp_loop_neg_exit ro lcA m (by simp [lcA, Locals.upd])
      have hret0 : ExS Gen.prog ⟨lcA, m, ro⟩
          (.ret (some (.const (.int IntTy.i32 0)))) (.ret (some (.int IntTy.i32 0)))
          ⟨lcA, m, ro⟩ := ExS.ret (EvE.const (.int IntTy.i32 0))
      have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 0))) ⟨lcA, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq hEarly
          (ExS.seq (ExS.seq hsetI hneg) hret0)
      have hwsnil : ws = [] := by
        have : ws.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      have hwdnil : wd = [] := List.eq_nil_of_length_eq_zero hlen0
      have hval0 : bnCmpVal wd ws = 0 := by
        simp [bnCmpVal, hwdnil, hwsnil, cmpLimbsDown]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lcA, m, ro⟩ := by
        simpa [hval0] using hbody0
      exact ⟨lcA, hbody'⟩
    · -- common nonempty length: set i = len-1 and run loop
      have hlenPos : 1 ≤ wd.length := by omega
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (wd.length - 1)) :=
        EvE.bin hlenA (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 wd.length 1 hlenSA (by decide) hlenPos)
      let lcA := lc.upd 2 (.int IntTy.i32 (wd.length - 1))
      have hsetI : ExS Gen.prog ⟨lc, m, ro⟩ cmpSetI .normal ⟨lcA, m, ro⟩ := by
        unfold cmpSetI lcA
        exact ExS.set hsub
      have lcA0 : lcA 0 = some (.ptr bd od) := by simp [lcA, Locals.upd, h0]
      have lcA1 : lcA 1 = some (.ptr bs os) := by simp [lcA, Locals.upd, h1]
      have lcA2 : lcA 2 = some (.int IntTy.i32 (wd.length - 1)) := by
        simp [lcA, Locals.upd]
      have hk : wd.length - 1 < wd.length := by omega
      have htakeEq : wd.take (wd.length - 1 + 1) = wd := by
        have h : wd.length - 1 + 1 = wd.length := by omega
        rw [h]; simp
      have htakeEqS : ws.take (wd.length - 1 + 1) = ws := by
        have h : wd.length - 1 + 1 = ws.length := by omega
        rw [h]; simp
      have hcmpInv : cmpLimbsDown wd.reverse ws.reverse =
          cmpLimbsDown (wd.take (wd.length - 1 + 1)).reverse
            (ws.take (wd.length - 1 + 1)).reverse := by
        rw [htakeEq, htakeEqS]
      obtain hloop := cmp_loop_correct ro m bd od bs os blkD blkS wd ws
        hmD hmS hfD hfS hlenEq (wd.length - 1) lcA hk lcA0 lcA1 lcA2 hcmpInv
      rcases hloop with hret | hnorm
      · obtain ⟨lf, hEx⟩ := hret
        have hleft0 : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq cmpSetI Gen.tg3json__bn_cmp_loop0)
            (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
            ⟨lf, m, ro⟩ :=
          ExS.seq hsetI hEx
        have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
            ⟨lf, m, ro⟩ := by
          rw [cmp_body_eq]
          unfold cmpBodyStmt
          exact ExS.seq hEarly (ExS.seq_ret hleft0)
        have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lf, m, ro⟩ := by
          simpa [hcmpEq] using hbody0
        exact ⟨lf, hbody'⟩
      · obtain ⟨lf, hEx, hzero⟩ := hnorm
        have hleft : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq cmpSetI Gen.tg3json__bn_cmp_loop0) .normal ⟨lf, m, ro⟩ :=
          ExS.seq hsetI hEx
        have hret0 : ExS Gen.prog ⟨lf, m, ro⟩
            (.ret (some (.const (.int IntTy.i32 0))))
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ :=
          ExS.ret (EvE.const (.int IntTy.i32 0))
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq (.seq cmpSetI Gen.tg3json__bn_cmp_loop0)
              (.ret (some (.const (.int IntTy.i32 0)))))
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ :=
          ExS.seq hleft hret0
        have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ := by
          rw [cmp_body_eq]
          unfold cmpBodyStmt
          exact ExS.seq hEarly hinner
        have hval0 : bnCmpVal wd ws = 0 := by
          rw [hcmpEq, hzero]
        have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lf, m, ro⟩ := by
          simpa [hval0] using hbody0
        exact ⟨lf, hbody'⟩





theorem evCall_bn_cmp {lc : Locals} {m : Mem} {ro : Bool} {sp o1 o2 : Nat}
    {w1 w2 : List Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o1) (.ptr sp o1))
    (hb : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o2) (.ptr sp o2))
    (hA : BnAt m sp o1 w1) (hB : BnAt m sp o2 w2) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.call 88 [(.field (.var 0) o1), (.field (.var 0) o2)])
      (.int IntTy.i32 (bnCmpVal w1 w2)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.field (.var 0) o1), (.field (.var 0) o2)] [.ptr sp o1, .ptr sp o2] :=
    EvArgs.cons ha (EvArgs.cons hb EvArgs.nil)
  obtain ⟨lc', hbody⟩ := bn_cmp_any_ro (frameLocals [0, 1] [.ptr sp o1, .ptr sp o2])
    m true sp o1 sp o2 w1 w2 rfl rfl hA hB
  have hbody' : ExS Gen.prog
      ⟨frameLocals Gen.tg3json__bn_cmp.params [.ptr sp o1, .ptr sp o2], m, true⟩
      Gen.tg3json__bn_cmp.body (.ret (some (.int IntTy.i32 (bnCmpVal w1 w2))))
      ⟨lc', m, true⟩ := by
    rw [show Gen.tg3json__bn_cmp.params = [0, 1] from rfl]
    exact hbody
  exact EvE.call hargs rfl rfl hbody'

theorem evCmpLtZero {lc : Locals} {m : Mem} {ro : Bool} {sp o1 o2 : Nat}
    {w1 w2 : List Nat}
    (hA : BnAt m sp o1 w1) (hB : BnAt m sp o2 w2)
    (hcall : EvE Gen.prog ⟨lc, m, ro⟩
      (.call 88 [(.field (.var 0) o1), (.field (.var 0) o2)])
      (.int IntTy.i32 (bnCmpVal w1 w2))) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.call 88 [(.field (.var 0) o1), (.field (.var 0) o2)])
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (bnVal w1 < bnVal w2))) := by
  by_cases hlt : bnVal w1 < bnVal w2
  · have hv : bnCmpVal w1 w2 = 4294967295 := bnCmpVal_eq_neg_one_of_lt hA.canon hB.canon hA.words_lt hB.words_lt hlt
    have hc := hcall
    rw [hv] at hc
    have hbin := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩) hc
      (EvE.const (.int IntTy.i32 0)) bnEvalBin_lt_i32_neg1_zero_true
    have hdec : decide (bnVal w1 < bnVal w2) = true := by simp [hlt]
    rw [hdec]; exact hbin
  · have hcase : bnVal w1 = bnVal w2 ∨ bnVal w1 > bnVal w2 := by omega
    rcases hcase with heq | hgt
    · have hv : bnCmpVal w1 w2 = 0 := bnCmpVal_eq_zero_of_eq hA.canon hB.canon hA.words_lt hB.words_lt heq
      have hc := hcall; rw [hv] at hc
      have hbin := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩) hc
        (EvE.const (.int IntTy.i32 0)) bnEvalBin_lt_i32_zero_zero_false
      have hdec : decide (bnVal w1 < bnVal w2) = false := by simp [hlt]
      rw [hdec]; exact hbin
    · have hv : bnCmpVal w1 w2 = 1 := bnCmpVal_eq_one_of_gt hA.canon hB.canon hA.words_lt hB.words_lt hgt
      have hc := hcall; rw [hv] at hc
      have hbin := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩) hc
        (EvE.const (.int IntTy.i32 0)) bnEvalBin_lt_i32_one_zero_false
      have hdec : decide (bnVal w1 < bnVal w2) = false := by simp [hlt]
      rw [hdec]; exact hbin

theorem bitLenNat_le_of_lt_pow2 {x M : Nat} (hx : 0 < x) (h : x < 2 ^ M) :
    bitLenNat x ≤ M := by
  have hlog : Nat.log2 x < M := (Nat.log2_lt (Nat.ne_of_gt hx)).mpr h
  unfold bitLenNat
  split
  · omega
  · omega

theorem exs_round_init {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (h1 : lc 1 = some (.ptr sp 3056))
    (h2 : lc 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))
    (hm : m sp = some blk) (hscr : F64ScratchAt blk S)
    (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hintLt : n.intDigits.length < 2 ^ 63) (hleadLt : n.leadZerosOf < 2 ^ 63)
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309)
    (hseen : S.seen = 1) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
            (.bin .sub (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
              (.const (.int ⟨32, true⟩ 1)))))
          (.seq (.call none 82 [(.field (.var 0) 800)])
            (.seq (.call none 82 [(.field (.var 0) 1540)])
              (.seq (.store (.int ⟨32, false⟩)
                  (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
                  (.const (.int ⟨32, false⟩ 1)))
                (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
                  (.const (.int ⟨32, true⟩ 1)))))))
        .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 1 = lc 1 ∧ lc' 2 = lc 2 ∧
      lc' 3 = some (.int IntTy.i32 (IntTy.i32.wrap
        (f64DecExp S - ((S.ndig : Int) - 1)))) ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      BnAt m' sp 800 [] ∧ BnAt m' sp 1540 [1] ∧ BnAt m' sp 2280 [] ∧
      ScratchKeep m m' sp blk := by
  have hndbounds : S.ndig ≤ 800 ∧ 1 ≤ S.ndig := by
    rcases hscan with ⟨_, _, _, hdigsEq, hndEq, _, hseenS, _, _, _, _, _⟩
    have hndsig : S.ndig = n.keptDigits.length := by rw [hndEq]
    constructor
    · rw [hndsig]; unfold NumberLexeme.keptDigits; rw [List.length_take]; exact Nat.min_le_left _ _
    · rw [hseenS] at hseen
      by_cases hz : n.mantissa = 0
      · simp [hz] at hseen
      · have hs : n.sigDigits ≠ [] := by
          intro he; exact hz ((NumberLexeme.sigDigits_nil_iff_mantissa_zero hwf).mp he)
        have hlenpos : 0 < n.sigDigits.length := by
          cases hsg : n.sigDigits with
          | nil => exact (hs hsg).elim
          | cons _ _ => simp
        rw [hndsig]; unfold NumberLexeme.keptDigits; rw [List.length_take]
        omega
  have hnd31 : S.ndig < 2147483648 := by have := hndbounds.1; omega
  have hbn740 : bnStructSize = 740 := rfl
  have hfsz : F64ScratchSize = 3064 := rfl
  have he10lo : -1149 ≤ f64DecExp S - ((S.ndig : Int) - 1) :=
    (ScanOf.e10_bounds hscan hwf hseen hgate).1
  have he10hi : f64DecExp S - ((S.ndig : Int) - 1) ≤ 309 :=
    (ScanOf.e10_bounds hscan hwf hseen hgate).2
  have hbounds := f64DecExp_bounds S
  have hndEv0 := evLoad0ScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
    (f := .ndig) h0 hm hscr rfl
  have hndEv : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
      (.int IntTy.i32 S.ndig) := by
    simpa [F64Sc.get, F64Field.off, IntTy.i32] using hndEv0
  have hsub1 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .sub (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
        (.const (.int ⟨32, true⟩ 1)))
      (.int IntTy.i32 (S.ndig - 1)) :=
    EvE.bin hndEv (EvE.const (.int ⟨32, true⟩ 1))
      (td_evalBin_sub_i32 S.ndig 1 hnd31 (by decide) hndbounds.2)
  have hvar2 : EvE Gen.prog ⟨lc, m, false⟩ (.var 2)
      (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))) := EvE.var h2
  have hrawD : IntTy.i32.wrap (f64DecExp S) < 4294967296 :=
    sx_i32_wrap_lt (f64DecExp S)
  have htoD : IntTy.i32.toInt (IntTy.i32.wrap (f64DecExp S)) = f64DecExp S :=
    sx_i32_toInt_wrap (f64DecExp S) (by omega) (by omega)
  have htoNd : IntTy.i32.toInt (S.ndig - 1) = ((S.ndig - 1 : Nat) : Int) :=
    td_toInt_i32_small (S.ndig - 1) (by omega)
  have hrangeD : -2147483648 ≤ IntTy.i32.toInt (IntTy.i32.wrap (f64DecExp S)) -
      IntTy.i32.toInt (S.ndig - 1) ∧
      IntTy.i32.toInt (IntTy.i32.wrap (f64DecExp S)) -
      IntTy.i32.toInt (S.ndig - 1) < 2147483648 := by
    rw [htoD, htoNd]; omega
  have hsub2 := EvE.bin hvar2 hsub1
    (evalBin_sub_i32_toIntWrap (IntTy.i32.wrap (f64DecExp S)) (S.ndig - 1)
      hrawD (by omega) hrangeD.1 hrangeD.2)
  have he10eq : IntTy.i32.toInt (IntTy.i32.wrap (f64DecExp S)) -
      IntTy.i32.toInt (S.ndig - 1) = f64DecExp S - ((S.ndig : Int) - 1) := by
    rw [htoD, htoNd]; omega
  have hsub2' : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .sub (some ⟨32, true⟩) (.var 2)
        (.bin .sub (some ⟨32, true⟩)
          (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
          (.const (.int ⟨32, true⟩ 1))))
      (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S - ((S.ndig : Int) - 1)))) := by
    have h := hsub2
    rw [he10eq] at h
    simpa [IntTy.i32] using h
  let lcA : Locals := lc.upd 3 (.int IntTy.i32 (IntTy.i32.wrap
    (f64DecExp S - ((S.ndig : Int) - 1))))
  have hset3 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
        (.bin .sub (some ⟨32, true⟩)
          (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
          (.const (.int ⟨32, true⟩ 1)))))
      .normal ⟨lcA, m, false⟩ := ExS.set hsub2'
  have h0A : lcA 0 = some (.ptr sp 0) := by simp [lcA, Locals.upd, h0]
  have hNum0 := F64ScratchAt.bnNumEmpty hm hscr hscan
  have hDen0 := F64ScratchAt.bnDenEmpty hm hscr hscan
  have hTmp0 := F64ScratchAt.bnTmpEmpty hm hscr hscan
  obtain ⟨m1, hzeroNum, hNum1, hfrm1⟩ :=
    exsCall_bn_zero (lc := lcA) (m := m) (ro := false) (sp := sp) (o := 800) h0A hNum0 rfl
  have hDen1 : BnAt m1 sp 1540 [] :=
    BnAt.preserve (b := sp) (o := 800) hDen0 hfrm1 (bnDisj_num_den sp)
  have hTmp1 : BnAt m1 sp 2280 [] :=
    BnAt.preserve (b := sp) (o := 800) hTmp0 hfrm1 (bnDisj_num_tmp sp)
  have hK1 : ScratchKeep m m1 sp blk :=
    (ScratchKeep.refl m sp blk hm).step hfrm1 (by decide) (by decide)
  obtain ⟨m2, hzeroDen, hDen2, hfrm2⟩ :=
    exsCall_bn_zero (lc := lcA) (m := m1) (ro := false) (sp := sp) (o := 1540) h0A hDen1 rfl
  have hNum2 : BnAt m2 sp 800 [] :=
    BnAt.preserve (b := sp) (o := 1540) hNum1 hfrm2 (bnDisj_den_num sp)
  have hTmp2 : BnAt m2 sp 2280 [] :=
    BnAt.preserve (b := sp) (o := 1540) hTmp1 hfrm2 (bnDisj_den_tmp sp)
  have hK2 : ScratchKeep m m2 sp blk := hK1.step hfrm2 (by decide) (by decide)
  obtain ⟨blk2, hm2⟩ := hDen2.blk_some
  obtain ⟨blk1, hm1⟩ := hNum1.blk_some
  obtain ⟨blk1', hm1', hsame1⟩ := hfrm1.2 blk hm
  have hblk1eq : blk1' = blk1 := Option.some.inj (hm1'.symm.trans hm1)
  have hlen1eq : blk1.length = blk.length := by
    rw [← hblk1eq]; exact hsame1.1
  obtain ⟨blk2', hm2', hsame2⟩ := hfrm2.2 blk1 hm1
  have hblk2eq : blk2' = blk2 := Option.some.inj (hm2'.symm.trans hm2)
  have hblk2lenEq : blk2.length = blk.length := by
    rw [← hblk2eq, hsame2.1]; exact hlen1eq
  have hDenFlds2 : BnFields blk2 1540 [] := hDen2.fields hm2
  have hblk2sz : 1540 + bnStructSize ≤ blk2.length := hDenFlds2.1.1
  have hblk2len : 2280 ≤ blk2.length := by
    have := hblk2sz; rw [hbn740] at this; omega
  have hlen2 : 1540 + 4 ≤ blk2.length := by omega
  let blk3 := splice blk2 1540 (encodeLE 4 1)
  let m3 : Mem := m2.upd sp blk3
  have hm3 : m3 sp = some blk3 := Mem.upd_same m2 sp blk3
  have hbase1540 : EvE Gen.prog ⟨lcA, m2, false⟩
      (.field (.field (.var 0) 1540) 0) (.ptr sp 1540) := by
    have hb1 := evField0Ptr (lc := lcA) (m := m2) (ro := false) (sp := sp) (blk := blk2)
      h0A hm2 (o := 1540) (by omega)
    have hr : ptrAddN m2 (.ptr sp 1540) 0 = .ok (.ptr sp 1540) := by
      simp [ptrAddN, hm2, show 1540 + 0 ≤ blk2.length by omega]
    have hb2 := EvE.field hb1 hr
    simpa using hb2
  have hidx0 : EvE Gen.prog ⟨lcA, m2, false⟩ (.const (.int ⟨32, true⟩ 0))
      (.int IntTy.i32 0) := EvE.const (.int ⟨32, true⟩ 0)
  have hlimbAddr : EvE Gen.prog ⟨lcA, m2, false⟩
      (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
      (.ptr sp 1540) := by
    have h := evIndexI32_4 (lc := lcA) (m := m2) (ro := false)
      (base := .field (.field (.var 0) 1540) 0) (idxE := .const (.int ⟨32, true⟩ 0))
      (b := sp) (p := 1540) (k := 0) (blk := blk2) hbase1540 hidx0 (by decide) hm2
      (by omega)
    simpa using h
  have hlimbStore : ExS Gen.prog ⟨lcA, m2, false⟩
      (.store (.int ⟨32, false⟩)
        (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
        (.const (.int ⟨32, false⟩ 1)))
      .normal ⟨lcA, m3, false⟩ := by
    have hc1 : EvE Gen.prog ⟨lcA, m2, false⟩ (.const (.int ⟨32, false⟩ 1))
        (.int IntTy.u32 1) := EvE.const (.int ⟨32, false⟩ 1)
    have hst := store_int m2 sp 1540 blk2 hm2 IntTy.u32 1 hlen2
    have hst' : store m2 (.int ⟨32, false⟩) (.ptr sp 1540) (.int IntTy.u32 1) =
        .ok m3 := by
      simpa [m3, blk3, IntTy.u32, IntTy.bytes] using hst
    have hEx := ExS.store (p := Gen.prog) (s := ⟨lcA, m2, false⟩)
      hlimbAddr hc1 rfl hst'
    simpa [m3, lcA] using hEx
  have hfrm3 : MemFrame m2 m3 sp 1540 :=
    MemFrame.upd_splice_self (m := m2) (b := sp) (o := 1540) (q := 1540)
      (blk := blk2) (bs := encodeLE 4 1) hm2 (by omega)
      (by rw [encodeLE_length, hbn740]; omega)
      (by rw [encodeLE_length]; omega)
  have hNum3 : BnAt m3 sp 800 [] :=
    BnAt.preserve (b := sp) (o := 1540) hNum2 hfrm3 (bnDisj_den_num sp)
  have hTmp3 : BnAt m3 sp 2280 [] :=
    BnAt.preserve (b := sp) (o := 1540) hTmp2 hfrm3 (bnDisj_den_tmp sp)
  have hK3 : ScratchKeep m m3 sp blk := hK2.spliceBlock hm2 (by decide) (by decide)
    (by rw [encodeLE_length]; omega)
  -- second store: den.len = 1 at 1540 + 736 = 2276
  let blk4 := splice blk3 2276 (encodeLE 4 1)
  let m4 : Mem := m3.upd sp blk4
  have hm4 : m4 sp = some blk4 := Mem.upd_same m3 sp blk4
  have hbase1540_3 : EvE Gen.prog ⟨lcA, m3, false⟩
      (.field (.field (.var 0) 1540) 736) (.ptr sp 2276) := by
    have hlen3 : blk3.length = blk2.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have hb1 := evField0Ptr (lc := lcA) (m := m3) (ro := false) (sp := sp) (blk := blk3)
      h0A hm3 (o := 1540) (by rw [hlen3]; omega)
    have hr : ptrAddN m3 (.ptr sp 1540) 736 = .ok (.ptr sp 2276) := by
      have hcond : 1540 + 736 ≤ blk3.length := by rw [hlen3]; omega
      simp [ptrAddN, hm3, hcond]
    have hb2 := EvE.field hb1 hr
    simpa using hb2
  have hlenStore : ExS Gen.prog ⟨lcA, m3, false⟩
      (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
        (.const (.int ⟨32, true⟩ 1)))
      .normal ⟨lcA, m4, false⟩ := by
    have hc1 : EvE Gen.prog ⟨lcA, m3, false⟩ (.const (.int ⟨32, true⟩ 1))
        (.int IntTy.i32 1) := EvE.const (.int ⟨32, true⟩ 1)
    have hlen3b : blk3.length = blk2.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have hlenStore4 : 2276 + 4 ≤ blk3.length := by
      rw [hlen3b]; omega
    have hst := store_int m3 sp 2276 blk3 hm3 IntTy.i32 1 hlenStore4
    have hst' : store m3 (.int ⟨32, true⟩) (.ptr sp 2276) (.int IntTy.i32 1) =
        .ok m4 := by
      simpa [m4, blk4, IntTy.i32, IntTy.bytes] using hst
    have hEx := ExS.store (p := Gen.prog) (s := ⟨lcA, m3, false⟩)
      hbase1540_3 hc1 rfl hst'
    simpa [m4, lcA] using hEx
  have hfrm4 : MemFrame m3 m4 sp 1540 :=
    MemFrame.upd_splice_self (m := m3) (b := sp) (o := 1540) (q := 2276)
      (blk := blk3) (bs := encodeLE 4 1) hm3 (by omega)
      (by rw [encodeLE_length]; simp only [bnStructSize]; omega)
      (by rw [encodeLE_length]; rw [show blk3.length = blk2.length from splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega)
  have hNum4 : BnAt m4 sp 800 [] :=
    BnAt.preserve (b := sp) (o := 1540) hNum3 hfrm4 (bnDisj_den_num sp)
  have hTmp4 : BnAt m4 sp 2280 [] :=
    BnAt.preserve (b := sp) (o := 1540) hTmp3 hfrm4 (bnDisj_den_tmp sp)
  have hK4 : ScratchKeep m m4 sp blk := hK3.spliceBlock hm3 (by decide) (by decide)
    (by rw [encodeLE_length]; rw [show blk3.length = blk2.length from splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega)
  have hDenFields1raw :=
    BnFields.spliceLimbExtendSetLen (blk := blk2) (o := 1540) (ws := []) hDenFlds2
      (by simp [bnCapLimbs]) 1 (by decide)
  have hDenFields1 : BnFields blk4 1540 [1] := by
    simpa [blk4, blk3, bnLenOff] using hDenFields1raw
  have hDenAt : BnAt m4 sp 1540 [1] := by
    refine ⟨blk4, ?_, hDenFields1, ?_⟩
    · exact hm4
    · simp [BnCanon]
  have hbody : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
          (.bin .sub (some ⟨32, true⟩)
            (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
            (.const (.int ⟨32, true⟩ 1)))))
        (.seq (.call none 82 [(.field (.var 0) 800)])
          (.seq (.call none 82 [(.field (.var 0) 1540)])
            (.seq (.store (.int ⟨32, false⟩)
                (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
                (.const (.int ⟨32, false⟩ 1)))
              (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
                (.const (.int ⟨32, true⟩ 1)))))))
      .normal ⟨lcA, m4, false⟩ :=
    ExS.seq hset3 (ExS.seq hzeroNum (ExS.seq hzeroDen (ExS.seq hlimbStore hlenStore)))
  have hlc3A : lcA 3 = some (.int IntTy.i32 (IntTy.i32.wrap
      (f64DecExp S - ((S.ndig : Int) - 1)))) := by
    simp [lcA, Locals.upd]
  refine ⟨lcA, m4, blk4, ?_, h0A, ?_, ?_, hlc3A, hm4, ?_, hNum4, hDenAt, hTmp4, hK4⟩
  · exact hbody
  · simp [lcA, Locals.upd, h0]
  · simp [lcA, Locals.upd]
  · have hlen3 : blk3.length = blk2.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have hlen4 : blk4.length = blk3.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    rw [hlen4, hlen3, hblk2lenEq]
    exact hscr.hlen

theorem exs_round_overflow_entry {lc : Locals} {m : Mem} {S : F64Sc}
    (h2 : lc 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))
    (hgt : 309 < f64DecExp S) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.bin .gt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 309)))
        (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
      (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
  have hb := f64DecExp_bounds S
  have hcond := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 2)
    (d := f64DecExp S) (c := 309) h2 (by omega) (by decide)
  have htrue : decide (f64DecExp S > (309 : Nat)) = true := by
    have : (309 : Int) < f64DecExp S := hgt
    simp [this]
  rw [htrue] at hcond
  have hret : ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.const (.int ⟨32, true⟩ 0))))
      (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ :=
    ExS.ret (EvE.const (.int ⟨32, true⟩ 0))
  exact ExS.ite (bc := true) hcond (truthy_boolVal true) (by exact hret)

theorem exs_round_underflow_entry {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (h1 : lc 1 = some (.ptr sp 3056))
    (h2 : lc 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))
    (hm : m sp = some blk) (hscr : F64ScratchAt blk S) (hscan : ScanOf S n)
    (hlt : f64DecExp S < -350) :
    ∃ lc' blk', ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 2)
          (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 350))))
          (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
            (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
              (.const (.int ⟨32, true⟩ 63)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
            (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
              (.ret (some (.const (.int ⟨32, true⟩ 1))))))
          .skip) (.ret (some (.int IntTy.i32 1)))
        ⟨lc', m.upd sp blk', false⟩ ∧
      blk' = splice blk 3056 (encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩)) ∧
      blk'.length = F64ScratchSize ∧
      F64MemOnly m (m.upd sp blk') sp ∧
      List.take 8 (List.drop 3056 blk') = encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩) := by
  obtain ⟨hnegS, _, _, _, _, _, _, _, _, _, _, _⟩ := hscan
  have hK := ScratchKeep.refl m sp blk hm
  have hbounds := f64DecExp_bounds S
  have hcond := evVarLtNegConst (lc := lc) (m := m) (ro := false) (i := 2)
    (d := f64DecExp S) (c := 350) h2
    (by omega) (by decide) (by decide)
  have htrue : decide (f64DecExp S < -((350 : Nat) : Int)) = true := by simp [hlt]
  rw [htrue] at hcond
  have hbitsEv := evRoundSignBits (lc := lc) (m0 := m) (origBlk := blk)
    hK h0 hm hscr
  let v : Nat := if S.neg ≠ 0 then 2 ^ 63 else 0
  let lc12 : Locals := lc.upd 12 (.int IntTy.u64 v)
  let st12 : State := ⟨lc12, m, false⟩
  have hset12 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      .normal st12 := by
    simpa [st12, lc12, v] using ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (i := 12) hbitsEv
  let blk' := splice blk 3056 (encodeLE 8 v)
  have h12 : st12.locals 12 = some (.int IntTy.u64 v) := by
    simp [st12, lc12, v, Locals.upd]
  have h1' : st12.locals 1 = some (.ptr sp 3056) := by
    simp [st12, lc12, Locals.upd, h1]
  have hstore : ExS Gen.prog st12
      (.store (.int ⟨64, false⟩) (.var 1) (.var 12)) .normal
      ⟨lc12, m.upd sp blk', false⟩ := by
    simpa [blk', st12, lc12, IntTy.u64, IntTy.bytes] using ExS.store (p := Gen.prog) (s := st12)
      (EvE.var (p := Gen.prog) (s := st12) h1')
      (EvE.var (p := Gen.prog) (s := st12) h12) rfl
      (store_int m sp 3056 blk hm IntTy.u64 v
        (by rw [hscr.hlen]; decide))
  have hret : ExS Gen.prog ⟨lc12, m.upd sp blk', false⟩
      (.ret (some (.const (.int ⟨32, true⟩ 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.ret (EvE.const (.int ⟨32, true⟩ 1))
  have hbody : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
        (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
          (.ret (some (.const (.int ⟨32, true⟩ 1))))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.seq hset12 (ExS.seq hstore hret)
  have hiteT : ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.bin .lt (some ⟨32, true⟩) (.var 2)
        (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 350))))
        (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
          (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 63)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
          (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
            (.ret (some (.const (.int ⟨32, true⟩ 1))))))
        .skip) (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.ite (bc := true) hcond (truthy_boolVal true) (by exact hbody)
  have hvBits : v = b64Bits ⟨n.neg, 0, 0⟩ := by
    rw [b64Bits_of_zero]
    cases hn : n.neg with
    | false =>
      have : S.neg = 0 := by simpa [hn] using hnegS
      simp [v, this, hn]
    | true =>
      have : S.neg = 1 := by simpa [hn] using hnegS
      simp [v, this, hn]
  have hblkEq : blk' = splice blk 3056 (encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩)) := by
    simp [blk', hvBits]
  refine ⟨lc12, blk', hiteT, hblkEq, ?_, ?_, ?_⟩
  · rw [hblkEq, splice_length _ _ _ (by
      simp [encodeLE_length, hscr.hlen, F64ScratchSize]), hscr.hlen]
  · exact F64MemOnly_upd m sp blk'
  · rw [hblkEq]
    have hbound : 3056 + (encodeLE 8 (b64Bits ⟨n.neg,0,0⟩)).length ≤ blk.length := by
      simp [encodeLE_length, hscr.hlen, F64ScratchSize]
    simpa [encodeLE_length] using
      splice_inside blk 3056 (encodeLE 8 (b64Bits ⟨n.neg,0,0⟩)) hbound

theorem exs_round_zero_entry {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (h1 : lc 1 = some (.ptr sp 3056))
    (hm : m sp = some blk) (hscr : F64ScratchAt blk S) (hscan : ScanOf S n)
    (hzero : n.mantissa = 0) :
    ∃ lc' blk', ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.un .lnot ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 3032)))
          (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020))
            (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
              (.const (.int ⟨32, true⟩ 63)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
            (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
              (.ret (some (.const (.int ⟨32, true⟩ 1))))))
          .skip) (.ret (some (.int IntTy.i32 1)))
        ⟨lc', m.upd sp blk', false⟩ ∧
      blk' = splice blk 3056 (encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩)) ∧
      blk'.length = F64ScratchSize ∧
      F64MemOnly m (m.upd sp blk') sp ∧
      List.take 8 (List.drop 3056 blk') = encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩) := by
  obtain ⟨hnegS, _, _, _, _, _, hseenS, _, _, _, _, _⟩ := hscan
  have hK := ScratchKeep.refl m sp blk hm
  have hseen0 : S.seen = 0 := by rw [hseenS, hzero]; rfl
  have hseenI := ScratchKeep.evLoadFieldI32 (lc := lc) (f := .seen)
    hK h0 hm hscr (by decide) rfl
  have hseen : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i32) (.field (.var 0) 3032))
      (.int IntTy.i32 0) := by
    simpa [hseen0, F64Sc.get, F64Field.off] using hseenI
  have hlnot := EvE.un (p := Gen.prog) (s := ⟨lc, m, false⟩) hseen evalUn_lnot_zero_true
  have hbitsEv := evRoundSignBits (lc := lc) (m0 := m) (origBlk := blk)
    hK h0 hm hscr
  let v : Nat := if S.neg ≠ 0 then 2 ^ 63 else 0
  let lc12 : Locals := lc.upd 12 (.int IntTy.u64 v)
  let st12 : State := ⟨lc12, m, false⟩
  have hset12 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      .normal st12 := by
    simpa [st12, lc12, v] using ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (i := 12) hbitsEv
  have h12 : st12.locals 12 = some (.int IntTy.u64 v) := by
    simp [st12, lc12, v, Locals.upd]
  have h1' : st12.locals 1 = some (.ptr sp 3056) := by
    simpa [st12, lc12, Locals.upd, h1] using h1
  let blk' := splice blk 3056 (encodeLE 8 v)
  have hstore : ExS Gen.prog st12
      (.store (.int IntTy.u64) (.var 1) (.var 12)) .normal
      ⟨lc12, m.upd sp blk', false⟩ := by
    simpa [blk', st12, lc12, IntTy.u64, IntTy.bytes] using ExS.store (p := Gen.prog) (s := st12)
      (EvE.var (p := Gen.prog) (s := st12) h1')
      (EvE.var (p := Gen.prog) (s := st12) h12) rfl
      (store_int m sp 3056 blk hm IntTy.u64 v
        (by rw [hscr.hlen]; decide))
  have hret : ExS Gen.prog ⟨lc12, m.upd sp blk', false⟩
      (.ret (some (.const (.int IntTy.i32 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.ret (EvE.const (.int IntTy.i32 1))
  have hzeroBody : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
        (.seq (.store (.int IntTy.u64) (.var 1) (.var 12))
          (.ret (some (.const (.int IntTy.i32 1))))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.seq hset12 (ExS.seq hstore hret)
  have hiteT : ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.un .lnot ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 3032)))
        (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020))
          (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 63)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
          (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
            (.ret (some (.const (.int ⟨32, true⟩ 1))))))
        .skip) (.ret (some (.int IntTy.i32 1))) ⟨lc12, m.upd sp blk', false⟩ :=
    ExS.ite (bc := true) hlnot (truthy_boolVal true) (by
      exact hzeroBody)
  have hvBits : v = b64Bits ⟨n.neg, 0, 0⟩ := by
    rw [b64Bits_of_zero]
    cases hn : n.neg with
    | false =>
      have : S.neg = 0 := by simpa [hn] using hnegS
      simp [v, this, hn]
    | true =>
      have : S.neg = 1 := by simpa [hn] using hnegS
      simp [v, this, hn]
  have hblkEq : blk' = splice blk 3056 (encodeLE 8 (b64Bits ⟨n.neg, 0, 0⟩)) := by
    simp [blk', hvBits]
  refine ⟨lc12, blk', hiteT, hblkEq, ?_, ?_, ?_⟩
  · rw [hblkEq, splice_length _ _ _ (by
      simp [encodeLE_length, hscr.hlen, F64ScratchSize]), hscr.hlen]
  · exact F64MemOnly_upd m sp blk'
  · rw [hblkEq]
    have hlen := hscr.hlen
    have hbound : 3056 + (encodeLE 8 (b64Bits ⟨n.neg,0,0⟩)).length ≤ blk.length := by
      simp [encodeLE_length, hlen, F64ScratchSize]
    simpa [encodeLE_length] using
      splice_inside blk 3056 (encodeLE 8 (b64Bits ⟨n.neg,0,0⟩)) hbound


/-- The early-exit prefix of the rounding body: zero mantissa, decimal
    exponent call, overflow and underflow checks. -/
def rPreExp : Stmt :=
  .seq (.ite (.un .lnot ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 3032)))
      (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020))
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 63)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
        (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
          (.ret (some (.const (.int ⟨32, true⟩ 1))))))
      .skip)
    (.seq (.call (some 2) 98 [(.var 0)])
      (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 309)))
          (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
        (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.var 2)
            (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 350))))
          (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020))
            (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
              (.const (.int ⟨32, true⟩ 63)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
            (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
              (.ret (some (.const (.int ⟨32, true⟩ 1))))))
          .skip)
        (.seq (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
            (.bin .sub (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
              (.const (.int ⟨32, true⟩ 1)))))
          (.seq (.call none 82 [(.field (.var 0) 800)])
            (.seq (.call none 82 [(.field (.var 0) 1540)])
              (.seq (.store (.int ⟨32, false⟩)
                  (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
                  (.const (.int ⟨32, false⟩ 1)))
                (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
                  (.const (.int ⟨32, true⟩ 1))))))))))

def rRoundBodyStmt : Stmt :=
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 3032))) (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020)) (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 63))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))) (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12)) (.ret (some (.const (.int ⟨32, true⟩ 1)))))) .skip) (.seq (.call (some 2) 98 [(.var 0)]) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 309))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 350)))) (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020)) (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 63))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))) (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12)) (.ret (some (.const (.int ⟨32, true⟩ 1)))))) .skip) (.seq (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2) (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3024)) (.const (.int ⟨32, true⟩ 1))))) (.seq (.call none 82 [(.field (.var 0) 800)]) (.seq (.call none 82 [(.field (.var 0) 1540)]) (.seq (.store (.int ⟨32, false⟩) (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4) (.const (.int ⟨32, false⟩ 1))) (.seq (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736) (.const (.int ⟨32, true⟩ 1))) (.seq (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL1Stmt) (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 0))) (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL2Stmt) (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL3Stmt)) (.seq (.call (some 6) 87 [(.field (.var 0) 800)]) (.seq (.call (some 7) 87 [(.field (.var 0) 1540)]) (.seq (.set 8 (.bin .sub (some ⟨32, true⟩) (.var 6) (.var 7))) (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (.seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 1540)]) (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.set 4 (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1)))) (.set 4 (.cond (.bin .lt (some ⟨32, true⟩) (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)]) (.const (.int ⟨32, true⟩ 0))) (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1))) (.var 8)))))) (.seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 800)]) (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.un .neg ⟨32, true⟩ (.var 8))]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.set 4 (.var 8)) (.set 4 (.cond (.bin .lt (some ⟨32, true⟩) (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)]) (.const (.int ⟨32, true⟩ 0))) (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1))) (.var 8))))))) (.seq (.set 4 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.cast ⟨32, true⟩ (.var 3))))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 1023))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.var 4) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1022)))) (.seq (.set 5 (.bin .sub (some ⟨32, true⟩) (.var 3) (.bin .sub (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 52))))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.seq (.call (some 10) 89 [(.field (.var 0) 800), (.var 5)]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)) (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.seq (.call (some 10) 89 [(.field (.var 0) 1540), (.un .neg ⟨32, true⟩ (.var 5))]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)) .skip)) (.seq (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)]) (.seq (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540), (.var 11), (.load (.int ⟨32, true⟩) (.field (.var 0) 3028)), (.field (.var 0) 2280)]) (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 11) (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 53)))) (.seq (.set 11 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 11)) (.const (.int ⟨32, true⟩ 1))))) (.seq (.set 4 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))))) (.ite (.bin .gt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 1023))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip))) .skip) (.set 12 (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.cast ⟨32, false⟩ (.bin .add (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 1023))))) (.const (.int ⟨32, true⟩ 52)))) (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 11)) (.const (.int ⟨64, false⟩ 4503599627370495))))))))))) (.seq (.set 5 (.bin .add (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 1074)))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.seq (.call (some 10) 89 [(.field (.var 0) 800), (.var 5)]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)) (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.seq (.call (some 10) 89 [(.field (.var 0) 1540), (.un .neg ⟨32, true⟩ (.var 5))]) (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)) .skip)) (.seq (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)]) (.seq (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540), (.var 11), (.load (.int ⟨32, true⟩) (.field (.var 0) 3028)), (.field (.var 0) 2280)]) (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 12 (.cond (.load (.int ⟨32, true⟩) (.field (.var 0) 3020)) (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 63))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))) (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12)) (.ret (some (.const (.int ⟨32, true⟩ 1)))))) .skip) (.ite (.bin .ge (some ⟨64, false⟩) (.var 11) (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 52)))) (.set 12 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 52)))) (.set 12 (.var 11))))))))) (.seq (.ite (.load (.int ⟨32, true⟩) (.field (.var 0) 3020)) (.set 12 (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 12)) (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 63))))))) .skip) (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12)) (.ret (some (.const (.int ⟨32, true⟩ 1))))))))))))))))))))))))

theorem rRoundBody_eq : Gen.tg3json__f64_round.body = rRoundBodyStmt := rfl


theorem exs_round_exp_branch_neg {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {k : Nat}
    {wsN wsD : List Nat}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (h8 : lc 8 = some (.int IntTy.i32 (4294967296 - k)))
    (hm : m sp = some blk)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 [])
    (hk1 : 1 ≤ k) (hk31 : k < 2147483648) (hklt : k < bnCapBits)
    (hfitN : bnShlFits wsN k) :
    ∃ lc' m' wsT,
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 800)])
          (.seq (.call (some 10) 89 [(.field (.var 0) 2280),
              (.un .neg ⟨32, true⟩ (.var 8))])
            (.ite (.un .lnot ⟨32, true⟩ (.var 10))
              (.set 4 (.var 8))
              (.set 4 (.cond
                (.bin .lt (some IntTy.i32)
                  (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
                  (.const (.int IntTy.i32 0)))
                (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
                (.var 8)))))) .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      lc' 4 = some (.int IntTy.i32 (IntTy.i32.wrap
        (if bnVal wsN * 2 ^ k < bnVal wsD then -(k : Int) - 1 else -(k : Int)))) ∧
      BnAt m' sp 800 wsN ∧ BnAt m' sp 1540 wsD ∧
      BnAt m' sp 2280 wsT ∧ bnVal wsT = bnVal wsN * 2 ^ k ∧
      ScratchKeep m0 m' sp origBlk := by
  have hargCo0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn h0 hT
  have hargCo1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn h0 hN
  obtain ⟨m1, hcopy, hT1, hN1, hfrmCo⟩ :=
    exsCall_bn_copy (lc := lc) (m := m) (ro := false) (sp := sp) (od := 2280) (os := 800)
      (wd := []) (ws := wsN) hargCo0 hargCo1 hT hN (bnDisj_tmp_num sp) rfl
  have hD1 : BnAt m1 sp 1540 wsD :=
    BnAt.preserve (b := sp) (o := 2280) hD hfrmCo (bnDisj_tmp_den sp)
  have hN1' : BnAt m1 sp 800 wsN := hN1
  have hK1 : ScratchKeep m0 m1 sp origBlk :=
    hK.step hfrmCo (by decide) (by decide)
  have hargSh0 : EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn (lc := lc) h0 hT1
  have h8m1 : EvE Gen.prog ⟨lc, m1, false⟩ (.var 8)
      (.int IntTy.i32 (4294967296 - k)) := EvE.var h8
  have hnegEv : EvE Gen.prog ⟨lc, m1, false⟩
      (.un .neg ⟨32, true⟩ (.var 8)) (.int IntTy.i32 k) := by
    have h := EvE.un (p := Gen.prog) (s := ⟨lc, m1, false⟩) h8m1
      (evalUn_neg_i32_negRep (cnt := k) hk1 hk31)
    simpa [IntTy.i32] using h
  obtain ⟨m2, hshl, hT2, hvalT2, hfrmSh⟩ :=
    exsCall_bn_shl (lc := lc) (m := m1) (ro := false) (sp := sp) (o := 2280)
      (ws := wsN) (k := k) (d := 10) (arg1 := .un .neg ⟨32, true⟩ (.var 8))
      hargSh0 hnegEv hT1 hklt hk1 hfitN rfl
  have hN2 : BnAt m2 sp 800 wsN :=
    BnAt.preserve (b := sp) (o := 2280) hN1' hfrmSh (bnDisj_tmp_num sp)
  have hD2 : BnAt m2 sp 1540 wsD :=
    BnAt.preserve (b := sp) (o := 2280) hD1 hfrmSh (bnDisj_tmp_den sp)
  have hK2 : ScratchKeep m0 m2 sp origBlk :=
    hK1.step hfrmSh (by decide) (by decide)
  let wsT : List Nat := bnShlLimbs wsN k
  let lc10 : Locals := lc.upd 10 (.int IntTy.i32 1)
  have h10 : lc10 10 = some (.int IntTy.i32 1) := by simp [lc10, Locals.upd]
  have h8_10 : lc10 8 = some (.int IntTy.i32 (4294967296 - k)) := by
    simp [lc10, Locals.upd, h8]
  have hlnot : EvE Gen.prog ⟨lc10, m2, false⟩
      (.un .lnot ⟨32, true⟩ (.var 10)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := ⟨lc10, m2, false⟩) h10)
      (evalUn_lnot_succ_false (v := 1) (by decide))
  have hargTm : EvE Gen.prog ⟨lc10, m2, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn (lc := lc10) (m := m2) (ro := false) h0 hT2
  have hargD : EvE Gen.prog ⟨lc10, m2, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
    evField0Bn (lc := lc10) (m := m2) (ro := false) h0 hD2
  have hcallCmp := evCall_bn_cmp (lc := lc10) (m := m2) (ro := false) (sp := sp)
    (o1 := 2280) (o2 := 1540) (w1 := bnShlLimbs wsN k) (w2 := wsD) hargTm hargD hT2 hD2
  have hltCmp := evCmpLtZero (lc := lc10) (m := m2) (ro := false)
    (sp := sp) (o1 := 2280) (o2 := 1540) (w1 := bnShlLimbs wsN k) (w2 := wsD)
    hT2 hD2 hcallCmp
  let E0 : Int := if bnVal wsN * 2 ^ k < bnVal wsD then -(k : Int) - 1 else -(k : Int)
  have hleftRaw : EvE Gen.prog ⟨lc10, m2, false⟩
      (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (IntTy.i32.wrap (-(k : Int) - 1))) := by
    have htoA : IntTy.i32.toInt (4294967296 - k) = -(k : Int) := by
      have hw := i32_wrap_neg_small hk1 hk31
      rw [← hw]; exact sx_i32_toInt_wrap (-(k : Int)) (by omega) (by omega)
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc10, m2, false⟩)
      (i := 8) h8_10) (EvE.const (.int IntTy.i32 1))
      (evalBin_sub_i32_toIntWrap (4294967296 - k) 1 (by omega) (by decide)
        (by rw [htoA, td_toInt_i32_small 1 (by decide)]; omega)
        (by rw [htoA, td_toInt_i32_small 1 (by decide)]; omega))
    rw [htoA, td_toInt_i32_small 1 (by decide)] at hraw
    simpa using hraw
  have hrightRaw : EvE Gen.prog ⟨lc10, m2, false⟩ (.var 8)
      (.int IntTy.i32 (4294967296 - k)) := EvE.var h8_10
  have hcondEv : EvE Gen.prog ⟨lc10, m2, false⟩
      (.cond
        (.bin .lt (some IntTy.i32)
          (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
          (.const (.int IntTy.i32 0)))
        (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
        (.var 8))
      (.int IntTy.i32 (IntTy.i32.wrap E0)) := by
    have hbc : truthy (boolVal (decide (bnVal wsN * 2 ^ k < bnVal wsD))) =
        .ok (decide (bnVal wsN * 2 ^ k < bnVal wsD)) := truthy_boolVal _
    have hv : EvE Gen.prog ⟨lc10, m2, false⟩
        (if decide (bnVal wsN * 2 ^ k < bnVal wsD) = true
          then (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
          else (.var 8))
        (.int IntTy.i32 (IntTy.i32.wrap E0)) := by
      by_cases h : bnVal wsN * 2 ^ k < bnVal wsD
      · have hdt : decide (bnVal wsN * 2 ^ k < bnVal wsD) = true := by simp [h]
        simp [hdt]
        have hE : E0 = -(k : Int) - 1 := by simp [E0, h]
        rw [hE]; exact hleftRaw
      · have hdf : decide (bnVal wsN * 2 ^ k < bnVal wsD) = false := by simp [h]
        simp [hdf]
        have hE : E0 = -(k : Int) := by simp [E0, h]
        have hw := i32_wrap_neg_small hk1 hk31
        rw [hE, hw]
        exact hrightRaw
    have hvalT2' : bnVal (bnShlLimbs wsN k) = bnVal wsN * 2 ^ k := hvalT2
    exact EvE.cond (by simpa [hvalT2'] using hltCmp) hbc hv
  have hset4 : ExS Gen.prog ⟨lc10, m2, false⟩
      (.set 4 (.cond
        (.bin .lt (some IntTy.i32)
          (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
          (.const (.int IntTy.i32 0)))
        (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
        (.var 8))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.set hcondEv
  have hite : ExS Gen.prog ⟨lc10, m2, false⟩
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.set 4 (.var 8))
        (.set 4 (.cond
          (.bin .lt (some IntTy.i32)
            (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
            (.const (.int IntTy.i32 0)))
          (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
          (.var 8)))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.ite (bc := false) hlnot (truthy_boolVal false) (by exact hset4)
  have hshlState : ExS Gen.prog ⟨lc, m1, false⟩
      (.call (some 10) 89 [(.field (.var 0) 2280), (.un .neg ⟨32, true⟩ (.var 8))]) .normal
      ⟨lc10, m2, false⟩ := by
    simpa [lc10] using hshl
  have hbranch : ExS Gen.prog ⟨lc, m1, false⟩
      (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.un .neg ⟨32, true⟩ (.var 8))])
        (.ite (.un .lnot ⟨32, true⟩ (.var 10))
          (.set 4 (.var 8))
          (.set 4 (.cond
            (.bin .lt (some IntTy.i32)
              (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
              (.const (.int IntTy.i32 0)))
            (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
            (.var 8))))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.seq hshlState hite
  have hall := ExS.seq hcopy hbranch
  have h13 : (lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0))) 1 = lc 1 ∧
      (lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0))) 3 = lc 3 := by
    simp [lc10, Locals.upd]
  refine ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, wsT, ?_, ?_, h13.1, h13.2,
    ?_, hN2, hD2, hT2, hvalT2, hK2⟩
  · exact hall
  · simp [lc10, Locals.upd, h0]
  · simp [lc10, Locals.upd, E0]

theorem exs_round_exp_branch_pos {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {d : Nat}
    {wsN wsD : List Nat}
    (hK : ScratchKeep m0 m sp origBlk) (h0 : lc 0 = some (.ptr sp 0))
    (h8 : lc 8 = some (.int IntTy.i32 d))
    (hm : m sp = some blk)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 [])
    (hd31 : d < 2147483648) (hdlt : d < bnCapBits)
    (hfitD : d = 0 ∨ bnShlFits wsD d) :
    ∃ lc' m' wsT,
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
          (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)])
            (.ite (.un .lnot ⟨32, true⟩ (.var 10))
              (.set 4 (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1))))
              (.set 4 (.cond
                (.bin .lt (some IntTy.i32)
                  (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
                  (.const (.int IntTy.i32 0)))
                (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
                (.var 8)))))) .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧
      lc' 1 = lc 1 ∧ lc' 3 = lc 3 ∧
      lc' 4 = some (.int IntTy.i32 (IntTy.i32.wrap
        (if bnVal wsN < bnVal wsD * 2 ^ d then (d : Int) - 1 else (d : Int)))) ∧
      BnAt m' sp 800 wsN ∧ BnAt m' sp 1540 wsD ∧
      BnAt m' sp 2280 wsT ∧ bnVal wsT = bnVal wsD * 2 ^ d ∧
      ScratchKeep m0 m' sp origBlk := by
  -- copy tmp <- den
  have hargCo0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn h0 hT
  have hargCo1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
    evField0Bn h0 hD
  obtain ⟨m1, hcopy, hT1, hD1, hfrmCo⟩ :=
    exsCall_bn_copy (lc := lc) (m := m) (ro := false) (sp := sp) (od := 2280) (os := 1540)
      (wd := []) (ws := wsD) hargCo0 hargCo1 hT hD (bnDisj_tmp_den sp) rfl
  have hN1 : BnAt m1 sp 800 wsN :=
    BnAt.preserve (b := sp) (o := 2280) hN hfrmCo (bnDisj_tmp_num sp)
  have hK1 : ScratchKeep m0 m1 sp origBlk :=
    hK.step hfrmCo (by decide) (by decide)
  have hT1' : BnAt m1 sp 2280 wsD := hT1
  have hargSh0 : EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn h0 hT1'
  have h8m1 : EvE Gen.prog ⟨lc, m1, false⟩ (.var 8) (.int IntTy.i32 d) := EvE.var h8
  -- execute shl tmp by d (split d=0 early vs positive)
  have hShl : ∃ m2 wsT,
      ExS Gen.prog ⟨lc, m1, false⟩
        (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)]) .normal
        ⟨lc.upd 10 (.int IntTy.i32 1), m2, false⟩ ∧
      BnAt m2 sp 2280 wsT ∧ bnVal wsT = bnVal wsD * 2 ^ d ∧
      MemFrame m1 m2 sp 2280 := by
    by_cases hd0 : d = 0
    · subst d
      have hcond : IntTy.toInt IntTy.i32 0 ≤ 0 ∨ wsD.length = 0 := Or.inl (by decide)
      have hargs : EvArgs Gen.prog ⟨lc, m1, false⟩
          [(.field (.var 0) 2280), (.var 8)] [.ptr sp 2280, .int IntTy.i32 0] :=
        EvArgs.cons hargSh0 (EvArgs.cons h8m1 EvArgs.nil)
      obtain ⟨m', hbody, hm'eq, hAt', hfrm'⟩ := tg3json__bn_shl_early_correct
        (frameLocals [0, 1] [.ptr sp 2280, .int IntTy.i32 0]) m1 false sp 2280 wsD 0
        rfl rfl (by decide) hT1' rfl hcond
      subst m'
      have hEx := ExS.call_dst (d := 10) (f := 89) (fn := Gen.tg3json__bn_shl)
        hargs rfl rfl hbody
      refine ⟨m1, wsD, ?_, hT1', by simp, MemFrame.refl m1 sp 2280⟩
      simpa using hEx
    · have hdpos : 0 < d := by omega
      have hfit : bnShlFits wsD d := by
        rcases hfitD with heq | hf
        · exact absurd heq hd0
        · exact hf
      have hargSh1 : EvE Gen.prog ⟨lc, m1, false⟩ (.var 8) (.int IntTy.i32 d) := h8m1
      obtain ⟨m2, hshl, hAtT2, hvalT2, hfrmSh⟩ :=
        exsCall_bn_shl (lc := lc) (m := m1) (ro := false) (sp := sp) (o := 2280)
          (ws := wsD) (k := d) (d := 10) (arg1 := .var 8)
          hargSh0 hargSh1 hT1' hdlt hdpos hfit rfl
      exact ⟨m2, bnShlLimbs wsD d, hshl, hAtT2, hvalT2, hfrmSh⟩
  obtain ⟨m2, wsT, hshl, hT2, hvalT2, hfrmSh⟩ := hShl
  have hN2 : BnAt m2 sp 800 wsN :=
    BnAt.preserve (b := sp) (o := 2280) hN1 hfrmSh (bnDisj_tmp_num sp)
  have hD2 : BnAt m2 sp 1540 wsD :=
    BnAt.preserve (b := sp) (o := 2280) hD1 hfrmSh (bnDisj_tmp_den sp)
  have hK2 : ScratchKeep m0 m2 sp origBlk :=
    hK1.step hfrmSh (by decide) (by decide)
  let lc10 : Locals := lc.upd 10 (.int IntTy.i32 1)
  have h10 : lc10 10 = some (.int IntTy.i32 1) := by simp [lc10, Locals.upd]
  have h8_10 : lc10 8 = some (.int IntTy.i32 d) := by simp [lc10, Locals.upd, h8]
  -- evaluate !ok -> false
  have hlnot : EvE Gen.prog ⟨lc10, m2, false⟩
      (.un .lnot ⟨32, true⟩ (.var 10)) (boolVal false) := by
    have hv : EvE Gen.prog ⟨lc10, m2, false⟩ (.var 10) (.int IntTy.i32 1) := EvE.var h10
    exact EvE.un hv (evalUn_lnot_succ_false (v := 1) (by decide))
  -- evaluate comparison call88 num tmp
  have hargN : EvE Gen.prog ⟨lc10, m2, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn (lc := lc10) (m := m2) (ro := false) h0 hN2
  have hargT : EvE Gen.prog ⟨lc10, m2, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) :=
    evField0Bn (lc := lc10) (m := m2) (ro := false) h0 hT2
  have hcallCmp := evCall_bn_cmp (lc := lc10) (m := m2) (ro := false) (sp := sp)
    (o1 := 800) (o2 := 2280) (w1 := wsN) (w2 := wsT) hargN hargT hN2 hT2
  have hltCmp := evCmpLtZero (lc := lc10) (m := m2) (ro := false)
    (sp := sp) (o1 := 800) (o2 := 2280) (w1 := wsN) (w2 := wsT)
    hN2 hT2 hcallCmp
  have hltCmp' : EvE Gen.prog ⟨lc10, m2, false⟩
      (.bin .lt (some IntTy.i32)
        (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (bnVal wsN < bnVal wsT))) := hltCmp
  have hE0eq : bnVal wsT = bnVal wsD * 2 ^ d := hvalT2
  have hbc : truthy (boolVal (decide (bnVal wsN < bnVal wsT))) =
      .ok (decide (bnVal wsN < bnVal wsT)) := truthy_boolVal _
  have hleft : EvE Gen.prog ⟨lc10, m2, false⟩
      (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (IntTy.i32.wrap ((d : Int) - 1))) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc10, m2, false⟩)
      (i := 8) h8_10) (EvE.const (.int IntTy.i32 1))
      (evalBin_sub_i32_toIntWrap d 1 (by omega) (by decide)
        (by rw [td_toInt_i32_small d hd31, td_toInt_i32_small 1 (by decide)]; omega)
        (by rw [td_toInt_i32_small d hd31, td_toInt_i32_small 1 (by decide)]; omega))
    rw [td_toInt_i32_small d hd31, td_toInt_i32_small 1 (by decide)] at hraw
    simpa using hraw
  have hright : EvE Gen.prog ⟨lc10, m2, false⟩ (.var 8)
      (.int IntTy.i32 d) := EvE.var h8_10
  let E0 : Int := if bnVal wsN < bnVal wsD * 2 ^ d then (d : Int) - 1 else (d : Int)
  have hcondEv : EvE Gen.prog ⟨lc10, m2, false⟩
      (.cond
        (.bin .lt (some IntTy.i32)
          (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
          (.const (.int IntTy.i32 0)))
        (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
        (.var 8))
      (.int IntTy.i32 (IntTy.i32.wrap E0)) := by
    have hv : EvE Gen.prog ⟨lc10, m2, false⟩
        (if decide (bnVal wsN < bnVal wsT) = true
          then (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
          else (.var 8))
        (.int IntTy.i32 (IntTy.i32.wrap E0)) := by
      by_cases h : bnVal wsN < bnVal wsT
      · have hdt : decide (bnVal wsN < bnVal wsT) = true := by simp [h]
        simp [hdt]
        rw [hvalT2] at h
        have hE : E0 = (d : Int) - 1 := by
          have h' : bnVal wsN < bnVal wsD * 2 ^ d := h
          simp [E0, h']
        rw [hE]
        exact hleft
      · have hdf : decide (bnVal wsN < bnVal wsT) = false := by simp [h]
        simp [hdf]
        have hE : E0 = (d : Int) := by
          have h' : ¬ bnVal wsN < bnVal wsD * 2 ^ d := by
            rw [← hvalT2]; exact h
          simp [E0, h']
        have hraw : IntTy.i32.wrap E0 = d := by
          rw [hE]
          rw [td_wrap_i32_small (d : Int) (by omega) (by omega)]
          simp
        rw [hraw]
        exact hright
    exact EvE.cond hltCmp' hbc hv
  have hset4 : ExS Gen.prog ⟨lc10, m2, false⟩
      (.set 4 (.cond
        (.bin .lt (some IntTy.i32)
          (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
          (.const (.int IntTy.i32 0)))
        (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
        (.var 8))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.set hcondEv
  have hite : ExS Gen.prog ⟨lc10, m2, false⟩
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.set 4 (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1))))
        (.set 4 (.cond
          (.bin .lt (some IntTy.i32)
            (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
            (.const (.int IntTy.i32 0)))
          (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
          (.var 8)))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.ite (bc := false) hlnot (truthy_boolVal false) (by exact hset4)
  have hshlState : ExS Gen.prog ⟨lc, m1, false⟩
      (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)]) .normal
      ⟨lc10, m2, false⟩ := by
    -- hshl post locals lc.upd 10 1 = lc10
    simpa [lc10] using hshl
  have hbranch : ExS Gen.prog ⟨lc, m1, false⟩
      (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)])
        (.ite (.un .lnot ⟨32, true⟩ (.var 10))
          (.set 4 (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1))))
          (.set 4 (.cond
            (.bin .lt (some IntTy.i32)
              (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
              (.const (.int IntTy.i32 0)))
            (.bin .sub (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 1)))
            (.var 8))))) .normal
      ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, false⟩ :=
    ExS.seq hshlState hite
  have hall := ExS.seq hcopy hbranch
  have h13 : (lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0))) 1 = lc 1 ∧
      (lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0))) 3 = lc 3 := by
    simp [lc10, Locals.upd]
  refine ⟨lc10.upd 4 (.int IntTy.i32 (IntTy.i32.wrap E0)), m2, wsT, ?_, ?_, h13.1, h13.2,
    ?_, hN2, hD2, hT2, hvalT2, hK2⟩
  · exact hall
  · simp [lc10, Locals.upd, h0]
  · simp [lc10, Locals.upd, E0]


def rExpCond : Expr :=
  .bin .ge (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))

def rExpThen : Stmt :=
  .seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
    (.seq (.call (some 10) 89 [(.field (.var 0) 2280), (.var 8)])
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.set 4 (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1))))
        (.set 4 (.cond
          (.bin .lt (some ⟨32, true⟩)
            (.call 88 [(.field (.var 0) 800), (.field (.var 0) 2280)])
            (.const (.int ⟨32, true⟩ 0)))
          (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1)))
          (.var 8)))))

def rExpElse : Stmt :=
  .seq (.call none 84 [(.field (.var 0) 2280), (.field (.var 0) 800)])
    (.seq (.call (some 10) 89 [(.field (.var 0) 2280),
        (.un .neg ⟨32, true⟩ (.var 8))])
      (.ite (.un .lnot ⟨32, true⟩ (.var 10))
        (.set 4 (.var 8))
        (.set 4 (.cond
          (.bin .lt (some ⟨32, true⟩)
            (.call 88 [(.field (.var 0) 2280), (.field (.var 0) 1540)])
            (.const (.int ⟨32, true⟩ 0)))
          (.bin .sub (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 1)))
          (.var 8)))))

def rExpIte : Stmt := .ite rExpCond rExpThen rExpElse

def rExpSetE : Stmt :=
  .set 4 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 4)) (.cast ⟨32, true⟩ (.var 3))))

def rExpCore : Stmt :=
  .seq (.call (some 6) 87 [(.field (.var 0) 800)])
    (.seq (.call (some 7) 87 [(.field (.var 0) 1540)])
      (.seq (.set 8 (.bin .sub (some ⟨32, true⟩) (.var 6) (.var 7)))
        (.seq rExpIte rExpSetE)))

theorem exs_round_exp {lc : Locals} {m0 m : Mem} {sp : Nat}
    {origBlk blk : Block} {e10 : Int} {wsN wsD : List Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3w : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (hm : m sp = some blk)
    (hK : ScratchKeep m0 m sp origBlk)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 [])
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hNlt : bnVal wsN < 2 ^ 5376) (hDlt : bnVal wsD < 2 ^ 5376)
    (he10lo : -2000 ≤ e10) (he10hi : e10 ≤ 2000) :
    ∃ lc' m' wsT,
      ExS Gen.prog ⟨lc, m, false⟩ rExpCore .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      lc' 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) ∧
      lc' 4 = some (.int IntTy.i32 (IntTy.i32.wrap
        ((let la := bnBitLen wsN
          let lb := bnBitLen wsD
          if lb ≤ la then
            if bnVal wsN < bnVal wsD * 2 ^ (la - lb)
            then (la : Int) - (lb : Int) - 1 else (la : Int) - (lb : Int)
          else
            if bnVal wsN * 2 ^ (lb - la) < bnVal wsD
            then -((lb - la : Nat) : Int) - 1 else -((lb - la : Nat) : Int)) + e10))) ∧
      BnAt m' sp 800 wsN ∧ BnAt m' sp 1540 wsD ∧ BnAt m' sp 2280 wsT ∧
      ScratchKeep m0 m' sp origBlk := by
  have hargN0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn h0 hN
  have hcall6 := exsCall_bn_bitlen (lc := lc) (m := m) (ro := false) (sp := sp)
    (o := 800) (ws := wsN) (d := 6) hargN0 hN rfl
  let lc6 : Locals := lc.upd 6 (.int IntTy.i32 (bnBitLen wsN))
  have h6 : lc6 6 = some (.int IntTy.i32 (bnBitLen wsN)) := by simp [lc6, Locals.upd]
  have h0_6 : lc6 0 = some (.ptr sp 0) := by simp [lc6, Locals.upd, h0]
  have h1_6 : lc6 1 = some (.ptr sp 3056) := by simp [lc6, Locals.upd, h1p]
  have h3_6 : lc6 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
    simp [lc6, Locals.upd, h3w]
  have hargD6 : EvE Gen.prog ⟨lc6, m, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
    evField0Bn h0_6 hD
  have hcall7 := exsCall_bn_bitlen (lc := lc6) (m := m) (ro := false) (sp := sp)
    (o := 1540) (ws := wsD) (d := 7) hargD6 hD rfl
  let lc7 : Locals := lc6.upd 7 (.int IntTy.i32 (bnBitLen wsD))
  have h6_7 : lc7 6 = some (.int IntTy.i32 (bnBitLen wsN)) := by simp [lc7, Locals.upd, h6]
  have h7_7 : lc7 7 = some (.int IntTy.i32 (bnBitLen wsD)) := by simp [lc7, Locals.upd]
  have h0_7 : lc7 0 = some (.ptr sp 0) := by simp [lc7, Locals.upd, h0_6]
  have h1_7 : lc7 1 = some (.ptr sp 3056) := by simp [lc7, Locals.upd, h1_6]
  have h3_7 : lc7 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
    simp [lc7, Locals.upd, h3_6]
  have hNbitEq : bnBitLen wsN = bitLenNat (bnVal wsN) :=
    bnBitLen_eq_bitLenNat hN.canon hN.words_lt
  have hDbitEq : bnBitLen wsD = bitLenNat (bnVal wsD) :=
    bnBitLen_eq_bitLenNat hD.canon hD.words_lt
  have hNbitLe : bnBitLen wsN ≤ 5376 := by
    rw [hNbitEq]; exact bitLenNat_le_of_lt_pow2 hNpos hNlt
  have hDbitLe : bnBitLen wsD ≤ 5376 := by
    rw [hDbitEq]; exact bitLenNat_le_of_lt_pow2 hDpos hDlt
  have hNup : bnVal wsN < 2 ^ bnBitLen wsN := by
    rw [hNbitEq]
    unfold bitLenNat
    rw [if_neg (Nat.ne_of_gt hNpos)]
    exact Nat.lt_log2_self
  have hDup : bnVal wsD < 2 ^ bnBitLen wsD := by
    rw [hDbitEq]
    unfold bitLenNat
    rw [if_neg (Nat.ne_of_gt hDpos)]
    exact Nat.lt_log2_self
  have hsubRaw : EvE Gen.prog ⟨lc7, m, false⟩
      (.bin .sub (some IntTy.i32) (.var 6) (.var 7))
      (.int IntTy.i32 (IntTy.i32.wrap
        (IntTy.i32.toInt (bnBitLen wsN) - IntTy.i32.toInt (bnBitLen wsD)))) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc7, m, false⟩) (i := 6) h6_7)
      (EvE.var (p := Gen.prog) (s := ⟨lc7, m, false⟩) (i := 7) h7_7)
      (evalBin_sub_i32_toIntWrap (bnBitLen wsN) (bnBitLen wsD)
        (by omega) (by omega)
        (by rw [td_toInt_i32_small _ (by omega), td_toInt_i32_small _ (by omega)]; omega)
        (by rw [td_toInt_i32_small _ (by omega), td_toInt_i32_small _ (by omega)]; omega))
    simpa using hraw
  have htoN : IntTy.i32.toInt (bnBitLen wsN) = (bnBitLen wsN : Int) :=
    td_toInt_i32_small _ (by omega)
  have htoD : IntTy.i32.toInt (bnBitLen wsD) = (bnBitLen wsD : Int) :=
    td_toInt_i32_small _ (by omega)
  let w8 : Int := (bnBitLen wsN : Int) - (bnBitLen wsD : Int)
  have hsub : EvE Gen.prog ⟨lc7, m, false⟩
      (.bin .sub (some IntTy.i32) (.var 6) (.var 7))
      (.int IntTy.i32 (IntTy.i32.wrap w8)) := by
    simpa [w8, htoN, htoD] using hsubRaw
  let lc8 : Locals := lc7.upd 8 (.int IntTy.i32 (IntTy.i32.wrap w8))
  have h8_8 : lc8 8 = some (.int IntTy.i32 (IntTy.i32.wrap w8)) := by simp [lc8, Locals.upd]
  have h0_8 : lc8 0 = some (.ptr sp 0) := by simp [lc8, Locals.upd, h0_7]
  have h1_8 : lc8 1 = some (.ptr sp 3056) := by simp [lc8, Locals.upd, h1_7]
  have h3_8 : lc8 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
    simp [lc8, Locals.upd, h3_7]
  have hset8 : ExS Gen.prog ⟨lc7, m, false⟩
      (.set 8 (.bin .sub (some IntTy.i32) (.var 6) (.var 7))) .normal
      ⟨lc8, m, false⟩ := ExS.set hsub
  have hfitOf : ∀ (w : List Nat) (hcanon : BnCanon w)
      (hwords : ∀ x ∈ w, x < 4294967296)
      (hpos : 0 < bnVal w)
      (k : Nat) (hkl : bnVal w * 2 ^ k < 2 ^ 5376), bnShlFits w k := by
    intro w hcanon hwords hpos k hkl
    exact bnShlFits_of_mul_lt hcanon hwords k
      (by intro hnil; subst hnil; simp at hpos) hkl
  let E0 : Int :=
    let la := bnBitLen wsN
    let lb := bnBitLen wsD
    if lb ≤ la then
      if bnVal wsN < bnVal wsD * 2 ^ (la - lb)
      then (la : Int) - (lb : Int) - 1 else (la : Int) - (lb : Int)
    else
      if bnVal wsN * 2 ^ (lb - la) < bnVal wsD
      then -((lb - la : Nat) : Int) - 1 else -((lb - la : Nat) : Int)
  have hbranchEx : ∃ lcB mB wsT,
      ExS Gen.prog ⟨lc8, m, false⟩ rExpIte .normal ⟨lcB, mB, false⟩ ∧
      lcB 0 = some (.ptr sp 0) ∧ lcB 1 = some (.ptr sp 3056) ∧
      lcB 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) ∧
      lcB 4 = some (.int IntTy.i32 (IntTy.i32.wrap E0)) ∧
      BnAt mB sp 800 wsN ∧ BnAt mB sp 1540 wsD ∧ BnAt mB sp 2280 wsT ∧
      ScratchKeep m0 mB sp origBlk := by
    by_cases hle : bnBitLen wsD ≤ bnBitLen wsN
    · let d : Nat := bnBitLen wsN - bnBitLen wsD
      have hw8eq : w8 = (d : Int) := by simp [w8, d]; omega
      have h8_8d : lc8 8 = some (.int IntTy.i32 d) := by
        have hw : IntTy.i32.wrap w8 = d := by
          rw [hw8eq]; exact td_wrap_i32_small (d : Int) (by omega) (by omega)
        simpa [hw] using h8_8
      have hcond : EvE Gen.prog ⟨lc8, m, false⟩ rExpCond (boolVal true) := by
        have h8w : lc8 8 = some (.int IntTy.i32 (IntTy.i32.wrap (d : Int))) := by
          simpa [hw8eq] using h8_8
        have hge := evVarGeZero (lc := lc8) (m := m) (ro := false) (i := 8)
          (d := d) h8w (by omega)
        have hd : decide ((d : Int) ≥ 0) = true := by rw [decide_eq_true_iff]; omega
        rw [hd] at hge
        simpa [rExpCond] using hge
      have hfitD : d = 0 ∨ bnShlFits wsD d := by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · right
          apply hfitOf wsD hD.canon hD.words_lt hDpos d
          have hsum : bnBitLen wsD + d = bnBitLen wsN := by simp [d]; omega
          have hprodlt : bnVal wsD * 2 ^ d < 2 ^ bnBitLen wsN := by
            rw [← hsum, Nat.pow_add]
            have : bnVal wsD * 2 ^ d < 2 ^ bnBitLen wsD * 2 ^ d :=
              Nat.mul_lt_mul_of_pos_right hDup (Nat.two_pow_pos d)
            simpa [Nat.mul_comm] using this
          exact Nat.lt_of_lt_of_le hprodlt (Nat.pow_le_pow_right (by decide) hNbitLe)
      have hd_le : d ≤ 5376 :=
        Nat.le_trans (by simp [d]) hNbitLe
      have hd31 : d < 2147483648 := Nat.lt_of_le_of_lt hd_le (by decide)
      have hdlt : d < bnCapBits := by
        show d < 5888
        exact Nat.lt_of_le_of_lt hd_le (by decide)
      obtain ⟨lc', m', wsT, hbody, h0', h1', h3', h4', hN', hD', hT', hK'⟩ :=
        exs_round_exp_branch_pos (lc := lc8) (m := m) (m0 := m0)
          (sp := sp) (origBlk := origBlk) (blk := blk) (d := d) (wsN := wsN) (wsD := wsD)
          hK h0_8 h8_8d hm hN hD hT hd31 hdlt hfitD
      obtain ⟨hvalT', hK'⟩ := hK'
      refine ⟨lc', m', wsT, ?_, h0', ?_, ?_, ?_, hN', hD', hT', hK'⟩
      · have hite := ExS.ite (p := Gen.prog) (s := ⟨lc8, m, false⟩)
          (s' := ⟨lc', m', false⟩) (r := Outcome.normal)
          (a := rExpThen) (b := rExpElse) hcond (truthy_boolVal true)
          (by simpa [rExpThen, d, IntTy.i32] using hbody)
        simpa [rExpIte] using hite
      · rw [h1', h1_8]
      · rw [h3', h3_8]
      · have h4'eq : lc' 4 = some (.int IntTy.i32 (IntTy.i32.wrap
            (if bnVal wsN < bnVal wsD * 2 ^ d then (d : Int) - 1 else (d : Int)))) := h4'
        have hcast : ((bnBitLen wsN - bnBitLen wsD : Nat) : Int) =
            (bnBitLen wsN : Int) - (bnBitLen wsD : Int) := by omega
        have hE0' : (if bnVal wsN < bnVal wsD * 2 ^ d then (d : Int) - 1 else (d : Int)) = E0 := by
          simp [E0, d, hle, hcast]
        simpa [hE0'] using h4'eq
    · have hltb : bnBitLen wsN < bnBitLen wsD := by omega
      let k : Nat := bnBitLen wsD - bnBitLen wsN
      have hk1 : 1 ≤ k := by simp [k]; omega
      have hk31 : k < 2147483648 := by omega
      have hw8eq : w8 = -(k : Int) := by simp [w8, k]; omega
      have h8raw : lc8 8 = some (.int IntTy.i32 (4294967296 - k)) := by
        have hw := i32_wrap_neg_small hk1 hk31
        have : IntTy.i32.wrap w8 = 4294967296 - k := by
          rw [hw8eq]; exact hw
        simpa [this] using h8_8
      have hcond : EvE Gen.prog ⟨lc8, m, false⟩ rExpCond (boolVal false) := by
        have h8w : lc8 8 = some (.int IntTy.i32 (IntTy.i32.wrap (-(k : Int)))) := by
          have hw := i32_wrap_neg_small hk1 hk31
          rw [hw]; exact h8raw
        have hge := evVarGeZero (lc := lc8) (m := m) (ro := false) (i := 8)
          (d := -(k : Int)) h8w (by omega)
        have hd : decide ((-(k : Int)) ≥ 0) = false := by rw [decide_eq_false_iff_not]; omega
        rw [hd] at hge
        simpa [rExpCond] using hge
      have hfitN : bnShlFits wsN k := by
        apply hfitOf wsN hN.canon hN.words_lt hNpos k
        have hsum : bnBitLen wsN + k = bnBitLen wsD := by simp [k]; omega
        have hprodlt : bnVal wsN * 2 ^ k < 2 ^ bnBitLen wsD := by
          rw [← hsum, Nat.pow_add]
          have : bnVal wsN * 2 ^ k < 2 ^ bnBitLen wsN * 2 ^ k :=
            Nat.mul_lt_mul_of_pos_right hNup (Nat.two_pow_pos k)
          simpa [Nat.mul_comm] using this
        exact Nat.lt_of_lt_of_le hprodlt (Nat.pow_le_pow_right (by decide) hDbitLe)
      have hk_le : k ≤ 5376 :=
        Nat.le_trans (by simp [k]) hDbitLe
      have hklt : k < bnCapBits := by
        show k < 5888
        exact Nat.lt_of_le_of_lt hk_le (by decide)
      obtain ⟨lc', m', wsT, hbody, h0', h1', h3', h4', hN', hD', hT', hK'⟩ :=
        exs_round_exp_branch_neg (lc := lc8) (m := m) (m0 := m0)
          (sp := sp) (origBlk := origBlk) (blk := blk) (k := k) (wsN := wsN) (wsD := wsD)
          hK h0_8 h8raw hm hN hD hT hk1 hk31 hklt hfitN
      obtain ⟨hvalT', hK'⟩ := hK'
      refine ⟨lc', m', wsT, ?_, h0', ?_, ?_, ?_, hN', hD', hT', hK'⟩
      · have hite := ExS.ite (p := Gen.prog) (s := ⟨lc8, m, false⟩)
          (s' := ⟨lc', m', false⟩) (r := Outcome.normal)
          (a := rExpThen) (b := rExpElse) hcond (truthy_boolVal false)
          (by simpa [rExpElse, k, IntTy.i32] using hbody)
        simpa [rExpIte] using hite
      · rw [h1', h1_8]
      · rw [h3', h3_8]
      · have h4'eq : lc' 4 = some (.int IntTy.i32 (IntTy.i32.wrap
            (if bnVal wsN * 2 ^ k < bnVal wsD then -(k : Int) - 1 else -(k : Int)))) := h4'
        have hcast : ((bnBitLen wsD - bnBitLen wsN : Nat) : Int) =
            (bnBitLen wsD : Int) - (bnBitLen wsN : Int) := by omega
        have hE0' : (if bnVal wsN * 2 ^ k < bnVal wsD then -(k : Int) - 1 else -(k : Int)) = E0 := by
          simp [E0, k, hle, hcast]
        simpa [hE0'] using h4'eq
  obtain ⟨lcB, mB, wsT, hiteB, h0B, h1B, h3B, h4B, hNB, hDB, hTB, hKB⟩ := hbranchEx
  have hE0bounds : -5377 ≤ E0 ∧ E0 ≤ 5376 := by
    by_cases hle : bnBitLen wsD ≤ bnBitLen wsN
    · have h : E0 = if bnVal wsN < bnVal wsD * 2 ^ (bnBitLen wsN - bnBitLen wsD)
          then (bnBitLen wsN : Int) - (bnBitLen wsD : Int) - 1
          else (bnBitLen wsN : Int) - (bnBitLen wsD : Int) := by simp [E0, hle]
      rw [h]; split <;> omega
    · have h : E0 = if bnVal wsN * 2 ^ (bnBitLen wsD - bnBitLen wsN) < bnVal wsD
          then -((bnBitLen wsD - bnBitLen wsN : Nat) : Int) - 1
          else -((bnBitLen wsD - bnBitLen wsN : Nat) : Int) := by simp [E0, hle]
      rw [h]; split <;> omega
  have hto4 : IntTy.i32.toInt (IntTy.i32.wrap E0) = E0 :=
    sx_i32_toInt_wrap E0 (by omega) (by omega)
  have hto3 : IntTy.i32.toInt (IntTy.i32.wrap e10) = e10 :=
    sx_i32_toInt_wrap e10 (by omega) (by omega)
  have hcast4 : EvE Gen.prog ⟨lcB, mB, false⟩
      (.cast ⟨32, true⟩ (.var 4)) (.int IntTy.i32 (IntTy.i32.wrap E0)) := by
    have hv := EvE.var (p := Gen.prog) (s := ⟨lcB, mB, false⟩) (i := 4) h4B
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lcB, mB, false⟩) hv
      (evalCast_i32_i32_u32 (IntTy.i32.wrap E0) (sx_i32_wrap_lt E0))
    simpa [IntTy.i32] using hc
  have hcast3 : EvE Gen.prog ⟨lcB, mB, false⟩
      (.cast ⟨32, true⟩ (.var 3)) (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
    have hv := EvE.var (p := Gen.prog) (s := ⟨lcB, mB, false⟩) (i := 3) h3B
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lcB, mB, false⟩) hv
      (evalCast_i32_i32_u32 (IntTy.i32.wrap e10) (sx_i32_wrap_lt e10))
    simpa [IntTy.i32] using hc
  have haddB : EvE Gen.prog ⟨lcB, mB, false⟩
      (.bin .add (some IntTy.i32) (.cast ⟨32, true⟩ (.var 4)) (.cast ⟨32, true⟩ (.var 3)))
      (.int IntTy.i32 (IntTy.i32.wrap (E0 + e10))) := by
    have hraw := EvE.bin hcast4 hcast3
      (evalBin_add_i32_toIntWrap (IntTy.i32.wrap E0) (IntTy.i32.wrap e10)
        (sx_i32_wrap_lt E0) (sx_i32_wrap_lt e10)
        (by rw [hto4, hto3]; omega) (by rw [hto4, hto3]; omega))
    rw [hto4, hto3] at hraw
    simpa [IntTy.i32] using hraw
  have hcastB : EvE Gen.prog ⟨lcB, mB, false⟩
      (.cast ⟨32, true⟩
        (.bin .add (some IntTy.i32) (.cast ⟨32, true⟩ (.var 4)) (.cast ⟨32, true⟩ (.var 3))))
      (.int IntTy.i32 (IntTy.i32.wrap (E0 + e10))) := by
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lcB, mB, false⟩) haddB
      (evalCast_i32_i32_u32 (IntTy.i32.wrap (E0 + e10)) (sx_i32_wrap_lt (E0 + e10)))
    simpa [IntTy.i32] using hc
  have hsetE : ExS Gen.prog ⟨lcB, mB, false⟩ rExpSetE .normal
      ⟨lcB.upd 4 (.int IntTy.i32 (IntTy.i32.wrap (E0 + e10))), mB, false⟩ := by
    simpa [rExpSetE, IntTy.i32] using ExS.set hcastB
  let lc' := lcB.upd 4 (.int IntTy.i32 (IntTy.i32.wrap (E0 + e10)))
  have hseqB : ExS Gen.prog ⟨lc8, m, false⟩ (.seq rExpIte rExpSetE) .normal
      ⟨lc', mB, false⟩ := ExS.seq hiteB hsetE
  have hseq8 : ExS Gen.prog ⟨lc7, m, false⟩
      (.seq (.set 8 (.bin .sub (some IntTy.i32) (.var 6) (.var 7)))
        (.seq rExpIte rExpSetE)) .normal ⟨lc', mB, false⟩ := ExS.seq hset8 hseqB
  have hcall7' : ExS Gen.prog ⟨lc6, m, false⟩
      (.call (some 7) 87 [(.field (.var 0) 1540)]) .normal ⟨lc7, m, false⟩ := hcall7
  have hseq7 : ExS Gen.prog ⟨lc6, m, false⟩
      (.seq (.call (some 7) 87 [(.field (.var 0) 1540)])
        (.seq (.set 8 (.bin .sub (some IntTy.i32) (.var 6) (.var 7)))
          (.seq rExpIte rExpSetE))) .normal ⟨lc', mB, false⟩ := ExS.seq hcall7' hseq8
  have hcall6' : ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 6) 87 [(.field (.var 0) 800)]) .normal ⟨lc6, m, false⟩ := hcall6
  have hseq6 : ExS Gen.prog ⟨lc, m, false⟩ rExpCore .normal ⟨lc', mB, false⟩ := by
    simpa [rExpCore, IntTy.i32] using ExS.seq hcall6' hseq7
  refine ⟨lc', mB, wsT, hseq6, ?_, ?_, ?_, ?_, hNB, hDB, hTB, hKB⟩
  · simp [lc', Locals.upd, h0B]
  · simp [lc', Locals.upd, h1B]
  · simp [lc', Locals.upd, h3B]
  · simp [lc', Locals.upd, E0]



def rShiftCallRet (o : Nat) (arg : Expr) : Stmt :=
  .seq (.call (some 10) 89 [(.field (.var 0) o), arg])
    (.ite (.un .lnot ⟨32, true⟩ (.var 10))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)

def rShiftPos : Stmt := rShiftCallRet 800 (.var 5)

def rShiftNeg : Stmt := rShiftCallRet 1540 (.un .neg ⟨32, true⟩ (.var 5))

def rShiftStmt : Stmt :=
  .ite (.bin .gt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
    rShiftPos
    (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
      rShiftNeg .skip)

def rScaleStmt : Stmt :=
  .seq rShiftStmt
    (.seq (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)])
      (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
        (.var 11), (.load (.int ⟨32, true⟩) (.field (.var 0) 3028)),
        (.field (.var 0) 2280)]))

theorem bnShlFits_one_of_lt {ws : List Nat} (hc : BnCanon ws)
    (hw : ∀ x ∈ ws, x < 4294967296) (hval : bnVal ws < 2 ^ 5375) :
    bnShlFits ws 1 := by
  by_cases hnil : ws = []
  · subst ws
    unfold bnShlFits bnBitLen
    simp
  · have hmul : bnVal ws * 2 ^ 1 < 2 ^ 5376 := by
      have h2 : (2 : Nat) ^ 5376 = 2 ^ 5375 * 2 := by
        rw [show 5376 = 5375 + 1 from rfl, Nat.pow_succ]
      rw [h2]
      simpa using Nat.mul_lt_mul_of_pos_right hval (by decide : 0 < (2 : Nat))
    exact bnShlFits_of_mul_lt hc hw 1 hnil hmul

theorem exs_round_scale {lc : Locals} {m0 m : Mem} {sp : Nat}
    {origBlk blk : Block} {S : F64Sc} {wsN wsD wsT : List Nat}
    {s : Int} {sticky : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S)
    (h5 : lc 5 = some (.int IntTy.i32 (IntTy.i32.wrap s)))
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 wsT)
    (hdlo : -2147483647 ≤ s) (hdhi : s < 2147483648)
    (hDpos : 0 < bnVal wsD) (hNblpos : 0 < bnBitLen wsN)
    (hDblpos : 0 < bnBitLen wsD) (hsticky : sticky = S.sticky)
    (hfitPos : 0 < s → bnShlFits wsN s.toNat)
    (hfitNeg : s < 0 → bnShlFits wsD (-s).toNat)
    (hq : (if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN) /
          (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD) < 2 ^ 54)
    (hfitRound : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
        bnVal wR < (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD) →
      bnShlFits wR 1) :
    ∃ lcS mS lcD mD lc' m' wR wT' wD',
      ExS Gen.prog ⟨lc, m, false⟩ rShiftStmt .normal ⟨lcS, mS, false⟩ ∧
      ExS Gen.prog ⟨lcS, mS, false⟩
        (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)]) .normal
        ⟨lcD, mD, false⟩ ∧
      ExS Gen.prog ⟨lcD, mD, false⟩
        (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
          (.var 11), (.load (.int IntTy.i32) (.field (.var 0) 3028)),
          (.field (.var 0) 2280)]) .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      lc' 3 = lc 3 ∧ lc' 4 = lc 4 ∧
      lc' 11 = some (.int IntTy.u64
        (bnRoundVal
          ((if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN) /
            (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD))
          ((if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN) %
            (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD))
          (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD)
          sticky % 18446744073709551616)) ∧
      BnAt m' sp 800 wR ∧
      BnAt m' sp 1540 wD' ∧
      bnVal wD' = (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD) ∧
      BnAt m' sp 2280 wT' ∧ ScratchKeep m0 m' sp origBlk := by
  have hshiftEx : ∃ lcS mS wsN' wsD' wsT',
      ExS Gen.prog ⟨lc, m, false⟩ rShiftStmt .normal ⟨lcS, mS, false⟩ ∧
      lcS 0 = some (.ptr sp 0) ∧ lcS 1 = some (.ptr sp 3056) ∧
      lcS 3 = lc 3 ∧ lcS 4 = lc 4 ∧
      lcS 5 = some (.int IntTy.i32 (IntTy.i32.wrap s)) ∧
      BnAt mS sp 800 wsN' ∧ bnVal wsN' = (if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN) ∧
      BnAt mS sp 1540 wsD' ∧
      bnVal wsD' = (if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD) ∧
      BnAt mS sp 2280 wsT' ∧ ScratchKeep m0 mS sp origBlk := by
    by_cases hspos : 0 < s
    · let k : Nat := s.toNat
      have hkpos : 0 < k := by omega
      have hkwrap : IntTy.i32.wrap s = k := by
        have hs := td_wrap_i32_small s (by omega) (by omega)
        simpa [k] using hs
      have h5s : lc 5 = some (.int IntTy.i32 k) := by simpa [hkwrap] using h5
      have hcond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .gt (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0)))
          (boolVal true) := by
        have h := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 5)
          (d := s) (c := 0) h5 (by omega) (by decide)
        have hd : decide (s > ((0 : Nat) : Int)) = true := by
          rw [decide_eq_true_iff]; omega
        rw [hd] at h; simpa [IntTy.i32] using h
      have hargSh0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
        evField0Bn h0 hN
      have hargSh1 : EvE Gen.prog ⟨lc, m, false⟩ (.var 5) (.int IntTy.i32 k) :=
        EvE.var h5s
      obtain ⟨m2, hshl, hN2, hval2, hfrm2⟩ :=
        exsCall_bn_shl (lc := lc) (m := m) (ro := false) (sp := sp) (o := 800)
          (ws := wsN) (k := k) (d := 10) (arg1 := .var 5)
          hargSh0 hargSh1 hN (by
            have hf := hfitPos hspos
            unfold bnShlFits at hf
            show k < 5888
            omega) hkpos (hfitPos hspos) rfl
      have hD2 : BnAt m2 sp 1540 wsD :=
        BnAt.preserve (b := sp) (o := 800) hD hfrm2 (bnDisj_num_den sp)
      have hT2 : BnAt m2 sp 2280 wsT :=
        BnAt.preserve (b := sp) (o := 800) hT hfrm2 (bnDisj_num_tmp sp)
      have hK2 : ScratchKeep m0 m2 sp origBlk :=
        hK.step hfrm2 (by decide) (by decide)
      let lc10 : Locals := lc.upd 10 (.int IntTy.i32 1)
      have h10 : lc10 10 = some (.int IntTy.i32 1) := by simp [lc10, Locals.upd]
      have hnot : EvE Gen.prog ⟨lc10, m2, false⟩
          (.un .lnot ⟨32, true⟩ (.var 10)) (boolVal false) :=
        EvE.un (EvE.var (p := Gen.prog) (s := ⟨lc10, m2, false⟩) h10)
          (evalUn_lnot_succ_false (v := 1) (by decide))
      have hitCheck : ExS Gen.prog ⟨lc10, m2, false⟩
          (.ite (.un .lnot ⟨32, true⟩ (.var 10))
            (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) .normal
          ⟨lc10, m2, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc10, m2, false⟩)
          (a := .ret (some (.const (.int ⟨32, true⟩ 0)))) (b := .skip)
          (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 10) 89 [(.field (.var 0) 800), (.var 5)]) .normal
          ⟨lc10, m2, false⟩ := by simpa [lc10] using hshl
      have hposSeq : ExS Gen.prog ⟨lc, m, false⟩ rShiftPos .normal
          ⟨lc10, m2, false⟩ := by
        simpa [rShiftPos, rShiftCallRet] using ExS.seq hcall' hitCheck
      have hltCond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
          (boolVal false) := by
        have h := evVarLtZero (lc := lc) (m := m) (ro := false) (i := 5)
          (d := s) h5 (by omega)
        have hd : decide (s < (0 : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hd] at h; simpa [IntTy.i32] using h
      have hnegSkip : ExS Gen.prog ⟨lc, m, false⟩
          (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            rShiftNeg .skip) .normal ⟨lc, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rShiftNeg) (b := .skip) (bc := false) hltCond (truthy_boolVal false)
          ExS.skip
      have hshift : ExS Gen.prog ⟨lc, m, false⟩ rShiftStmt .normal ⟨lc10, m2, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := rShiftPos)
          (b := .ite (.bin .lt (some ⟨32, true⟩) (.var 5)
            (.const (.int ⟨32, true⟩ 0))) rShiftNeg .skip)
          (bc := true) hcond (truthy_boolVal true) hposSeq
        simpa [rShiftStmt, hnegSkip, IntTy.i32] using h
      refine ⟨lc10, m2, bnShlLimbs wsN k, wsD, wsT, hshift, ?_, ?_, ?_, ?_, h5, hN2, ?_, hD2, ?_, hT2, hK2⟩
      · simp [lc10, Locals.upd, h0]
      · simp [lc10, Locals.upd, h1p]
      · simp [lc10, Locals.upd]
      · simp [lc10, Locals.upd]
      · simp [hspos, k, hval2]
      · simp [hspos, show ¬ s < 0 by omega]
    · by_cases hsneg : s < 0
      · let k : Nat := (-s).toNat
        have hk1 : 1 ≤ k := by omega
        have hkint : (k : Int) = -s := by
          simp [k, Int.toNat_of_nonneg (show 0 ≤ -s by omega)]
        have hk31 : k < 2147483648 := by omega
        have hnegS : s = -(k : Int) := by omega
        have hwrapneg : IntTy.i32.wrap s = 4294967296 - k := by
          rw [hnegS]; exact i32_wrap_neg_small hk1 hk31
        have h5raw : lc 5 = some (.int IntTy.i32 (4294967296 - k)) := by
          simpa [hwrapneg] using h5
        have h5w : lc 5 = some (.int IntTy.i32 (IntTy.i32.wrap (-(k : Int)))) := by
          have hw := i32_wrap_neg_small hk1 hk31
          rw [hw]; exact h5raw
        have hcond : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .gt (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          have h := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 5)
            (d := -(k : Int)) (c := 0) h5w (by omega) (by decide)
          have hd : decide ((-(k : Int)) > ((0 : Nat) : Int)) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [hd] at h; simpa [IntTy.i32] using h
        have hltCond : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (boolVal true) := by
          have h := evVarLtZero (lc := lc) (m := m) (ro := false) (i := 5)
            (d := -(k : Int)) h5w (by omega)
          have hd : decide ((-(k : Int)) < (0 : Int)) = true := by
            rw [decide_eq_true_iff]; omega
          rw [hd] at h; simpa [IntTy.i32] using h
        have hklt : k < bnCapBits := by
          show k < 5888
          have hf := hfitNeg hsneg
          unfold bnShlFits at hf
          omega
        have hnegEv : EvE Gen.prog ⟨lc, m, false⟩
            (.un .neg ⟨32, true⟩ (.var 5)) (.int IntTy.i32 k) := by
          have h := EvE.un (p := Gen.prog) (s := ⟨lc, m, false⟩) (EvE.var h5raw)
            (evalUn_neg_i32_negRep (cnt := k) hk1 hk31)
          simpa [IntTy.i32] using h
        have hargSh0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
          evField0Bn h0 hD
        obtain ⟨m2, hshl, hD2, hval2, hfrm2⟩ :=
          exsCall_bn_shl (lc := lc) (m := m) (ro := false) (sp := sp) (o := 1540)
            (ws := wsD) (k := k) (d := 10) (arg1 := .un .neg ⟨32, true⟩ (.var 5))
            hargSh0 hnegEv hD hklt hk1 (hfitNeg hsneg) rfl
        have hN2 : BnAt m2 sp 800 wsN :=
          BnAt.preserve (b := sp) (o := 1540) hN hfrm2 (bnDisj_den_num sp)
        have hT2 : BnAt m2 sp 2280 wsT :=
          BnAt.preserve (b := sp) (o := 1540) hT hfrm2 (bnDisj_den_tmp sp)
        have hK2 : ScratchKeep m0 m2 sp origBlk :=
          hK.step hfrm2 (by decide) (by decide)
        let lc10 : Locals := lc.upd 10 (.int IntTy.i32 1)
        have h10 : lc10 10 = some (.int IntTy.i32 1) := by simp [lc10, Locals.upd]
        have hnot : EvE Gen.prog ⟨lc10, m2, false⟩
            (.un .lnot ⟨32, true⟩ (.var 10)) (boolVal false) :=
          EvE.un (EvE.var (p := Gen.prog) (s := ⟨lc10, m2, false⟩) h10)
            (evalUn_lnot_succ_false (v := 1) (by decide))
        have hitCheck : ExS Gen.prog ⟨lc10, m2, false⟩
            (.ite (.un .lnot ⟨32, true⟩ (.var 10))
              (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) .normal
            ⟨lc10, m2, false⟩ :=
          ExS.ite (p := Gen.prog) (s := ⟨lc10, m2, false⟩)
            (a := .ret (some (.const (.int ⟨32, true⟩ 0)))) (b := .skip)
            (bc := false) hnot (truthy_boolVal false) ExS.skip
        have hcall' : ExS Gen.prog ⟨lc, m, false⟩
            (.call (some 10) 89 [(.field (.var 0) 1540), (.un .neg ⟨32, true⟩ (.var 5))])
            .normal ⟨lc10, m2, false⟩ := by simpa [lc10] using hshl
        have hnegSeq : ExS Gen.prog ⟨lc, m, false⟩ rShiftNeg .normal
            ⟨lc10, m2, false⟩ := by
          simpa [rShiftNeg, rShiftCallRet] using ExS.seq hcall' hitCheck
        have hiteInner : ExS Gen.prog ⟨lc, m, false⟩
            (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
              rShiftNeg .skip) .normal ⟨lc10, m2, false⟩ :=
          ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (a := rShiftNeg) (b := .skip) (bc := true) hltCond (truthy_boolVal true) hnegSeq
        have hshift : ExS Gen.prog ⟨lc, m, false⟩ rShiftStmt .normal ⟨lc10, m2, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (a := rShiftPos)
            (b := .ite (.bin .lt (some ⟨32, true⟩) (.var 5)
              (.const (.int ⟨32, true⟩ 0))) rShiftNeg .skip)
            (bc := false) hcond (truthy_boolVal false) hiteInner
          simpa [rShiftStmt, IntTy.i32] using h
        refine ⟨lc10, m2, wsN, bnShlLimbs wsD k, wsT, hshift, ?_, ?_, ?_, ?_, h5, hN2, ?_, hD2, ?_, hT2, hK2⟩
        · simp [lc10, Locals.upd, h0]
        · simp [lc10, Locals.upd, h1p]
        · simp [lc10, Locals.upd]
        · simp [lc10, Locals.upd]
        · simp [hspos]
        · simp [hsneg, k, hval2]
      · have hs0 : s = 0 := by omega
        have hwrap0 : IntTy.i32.wrap s = 0 := by
          rw [hs0]
          exact (show IntTy.i32.wrap (0 : Int) = 0 by decide)
        have h50 : lc 5 = some (.int IntTy.i32 0) := by simpa [hwrap0] using h5
        have hcond : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .gt (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          have h := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 5)
            (d := 0) (c := 0) h50 (by decide) (by decide)
          have hd : decide ((0 : Int) > ((0 : Nat) : Int)) = false := by decide
          rw [hd] at h; simpa [IntTy.i32] using h
        have hltCond : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (boolVal false) := by
          have h := evVarLtZero (lc := lc) (m := m) (ro := false) (i := 5)
            (d := 0) h50 (by decide)
          have hd : decide ((0 : Int) < (0 : Int)) = false := by decide
          rw [hd] at h; simpa [IntTy.i32] using h
        have hinner : ExS Gen.prog ⟨lc, m, false⟩
            (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
              rShiftNeg .skip) .normal ⟨lc, m, false⟩ :=
          ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩) (a := rShiftNeg) (b := .skip)
            (bc := false) hltCond (truthy_boolVal false) ExS.skip
        have hshift : ExS Gen.prog ⟨lc, m, false⟩ rShiftStmt .normal ⟨lc, m, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩) (a := rShiftPos)
            (b := .ite (.bin .lt (some ⟨32, true⟩) (.var 5)
              (.const (.int ⟨32, true⟩ 0))) rShiftNeg .skip)
            (bc := false) hcond (truthy_boolVal false) hinner
          simpa [rShiftStmt, IntTy.i32] using h
        refine ⟨lc, m, wsN, wsD, wsT, hshift, h0, h1p, rfl, rfl, h5, hN, ?_, hD, ?_, hT, hK⟩
        · simp [hspos]
        · simp [hsneg]
  obtain ⟨lcS, mS, wsN', wsD', wsT', hshiftEx', h0S, h1S, h3S, h4S, h5S, hNS, hvalNS,
    hDS, hvalDS, hTS, hKS⟩ := hshiftEx
  have hargN : EvE Gen.prog ⟨lcS, mS, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn h0S hNS
  have hargD : EvE Gen.prog ⟨lcS, mS, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
    evField0Bn h0S hDS
  have hq' : bnVal wsN' / bnVal wsD' < 2 ^ 54 := by
    simpa [hvalNS, hvalDS] using hq
  have hDposS : 0 < bnVal wsD' := by
    rw [hvalDS]
    by_cases h : s < 0
    · simp [h]; exact Nat.mul_pos hDpos (Nat.two_pow_pos _)
    · simp [h]; exact hDpos
  obtain ⟨mD, wR, hdiv, hR, hvalR, hDS2, hfrmD⟩ :=
    exsCall_bn_div_rem (lc := lcS) (m := mS) (ro := false) (sp := sp)
      (wN := wsN') (wD := wsD') hargN hargD hNS hDS hDposS hq' rfl
  have hKSD : ScratchKeep m0 mD sp origBlk := hKS.step hfrmD (by decide) (by decide)
  let lcD : Locals := lcS.upd 11 (.int IntTy.u64 (bnVal wsN' / bnVal wsD'))
  have h0D : lcD 0 = some (.ptr sp 0) := by simp [lcD, Locals.upd, h0S]
  have h1D : lcD 1 = some (.ptr sp 3056) := by simp [lcD, Locals.upd, h1S]
  have h11D : lcD 11 = some (.int IntTy.u64 (bnVal wsN' / bnVal wsD')) := by
    simp [lcD, Locals.upd]
  have hDSD : BnAt mD sp 1540 wsD' := hDS2
  have hargN2 : EvE Gen.prog ⟨lcD, mD, false⟩ (.field (.var 0) 800) (.ptr sp 800) :=
    evField0Bn h0D hR
  have hargD2 : EvE Gen.prog ⟨lcD, mD, false⟩ (.field (.var 0) 1540) (.ptr sp 1540) :=
    evField0Bn h0D hDSD
  have hargQ : EvE Gen.prog ⟨lcD, mD, false⟩ (.var 11)
      (.int IntTy.u64 (bnVal wsN' / bnVal wsD')) := EvE.var h11D
  have hargSticky : EvE Gen.prog ⟨lcD, mD, false⟩
      (.load (.int IntTy.i32) (.field (.var 0) 3028)) (.int IntTy.i32 sticky) := by
    obtain ⟨blkD, hmD, _⟩ := hKSD.keepBlk
    have h := evLoadKeepI32 (lc := lcD) (f := .sticky) hKSD h0D hmD hscr (by decide) rfl
    simpa [F64Sc.get, F64Field.off, hsticky] using h
  have hargT2 : EvE Gen.prog ⟨lcD, mD, false⟩ (.field (.var 0) 2280) (.ptr sp 2280) := by
    -- tmp before round is preserved from shift through div frame
    have hT' : BnAt mD sp 2280 wsT' :=
      BnAt.preserve (b := sp) (o := 800) hTS hfrmD (bnDisj_num_tmp sp)
    exact evField0Bn h0D hT'
  have hq64 : bnVal wsN' / bnVal wsD' < 18446744073709551616 := by omega
  have hfitR : bnShlFits wR 1 := by
    apply hfitRound wR hR.canon hR.words_lt
    rw [hvalR, hvalDS]
    have hlt := Nat.mod_lt (bnVal wsN') hDposS
    rw [hvalDS] at hlt
    exact hlt
  have hTround : BnAt mD sp 2280 wsT' :=
    BnAt.preserve (b := sp) (o := 800) hTS hfrmD (bnDisj_num_tmp sp)
  obtain ⟨mR, hround, hTR, hRR, hDDR, hvalTR, hfrmR⟩ :=
    exsCall_bn_round (lc := lcD) (m := mD) (ro := false) (sp := sp)
      (wR := wR) (wD := wsD') (wT := wsT')
      hargN2 hargD2 hargQ hargSticky hargT2 hR hDSD hTround hq64 hfitR rfl
  have hKSR : ScratchKeep m0 mR sp origBlk := hKSD.step hfrmR (by decide) (by decide)
  let lcR : Locals := lcD.upd 11 (.int IntTy.u64
    (bnRoundVal (bnVal wsN' / bnVal wsD') (bnVal wsN' % bnVal wsD')
      (bnVal wsD') sticky % 18446744073709551616))
  have hdiv' : ExS Gen.prog ⟨lcS, mS, false⟩
      (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)]) .normal
      ⟨lcD, mD, false⟩ := by simpa [lcD] using hdiv
  rw [hvalR] at hround
  have hround' : ExS Gen.prog ⟨lcD, mD, false⟩
      (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
        (.var 11), (.load (.int IntTy.i32) (.field (.var 0) 3028)), (.field (.var 0) 2280)])
      .normal ⟨lcR, mR, false⟩ := by simpa [lcR] using hround
  have hscale : ExS Gen.prog ⟨lc, m, false⟩ rScaleStmt .normal ⟨lcR, mR, false⟩ := by
    have hrest := ExS.seq hdiv' hround'
    simpa [rScaleStmt, IntTy.i32] using ExS.seq hshiftEx' hrest
  refine ⟨lcS, mS, lcD, mD, lcR, mR, wR, bnShlLimbs wR 1, wsD',
    hshiftEx', hdiv', hround', ?_, ?_, ?_, ?_, ?_, hRR, hDDR, hvalDS, hTR, hKSR⟩
  · simp [lcR, lcD, Locals.upd, h0S]
  · simp [lcR, lcD, Locals.upd, h1S]
  · simpa [lcR, lcD, Locals.upd] using h3S
  · simpa [lcR, lcD, Locals.upd] using h4S
  · simpa [lcR, lcD, Locals.upd, hvalNS, hvalDS] using hround

def normalBitsNoSign (E : Int) (q : Nat) : Nat :=
  (((E + 1023).toNat) * 2 ^ 52) ||| (q &&& (2 ^ 52 - 1))

def rNormCarryCond : Expr :=
  .bin .eq (some IntTy.u64) (.var 11)
    (.bin .shl (some IntTy.u64)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
      (.const (.int IntTy.i32 53)))

def rNormCarryThen : Stmt :=
  .seq (.set 11 (.cast IntTy.u64
      (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 11))
        (.const (.int IntTy.i32 1)))))
    (.seq (.set 4 (.cast IntTy.i32
        (.bin .add (some IntTy.i32)
          (.cast IntTy.i32 (.var 4))
          (.cast IntTy.i32 (.const (.int IntTy.i32 1))))))
      (.ite (.bin .gt (some IntTy.i32) (.var 4)
          (.const (.int IntTy.i32 1023)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip))

def rNormCarryIte : Stmt := .ite rNormCarryCond rNormCarryThen .skip

def rNormBitsExpr : Expr :=
  .cast IntTy.u64 (.bin .bor (some IntTy.u64)
    (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
      (.cast IntTy.u64 (.cast IntTy.u32
        (.bin .add (some IntTy.i32) (.var 4)
          (.const (.int IntTy.i32 1023)))))
      (.const (.int IntTy.i32 52))))
    (.bin .band (some IntTy.u64)
      (.cast IntTy.u64 (.var 11))
      (.const (.int IntTy.u64 4503599627370495))))

def rNormAfterScale : Stmt :=
  .seq rNormCarryIte (.set 12 rNormBitsExpr)

theorem ev_normBits {lc : Locals} {m : Mem} {ro : Bool}
    {E : Int} {q : Nat}
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (h11 : lc 11 = some (.int IntTy.u64 q))
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hq : q < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩ rNormBitsExpr
      (.int IntTy.u64 (normalBitsNoSign E q)) := by
  have hEwrap_lt : IntTy.i32.wrap E < 4294967296 := sx_i32_wrap_lt E
  have hEaddRaw : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .add (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
      (.int IntTy.i32 (IntTy.i32.wrap (E + 1023))) := by
    have hv4 := EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4
    have hraw := EvE.bin hv4 (EvE.const (.int IntTy.i32 1023))
      (evalBin_add_i32_toIntWrap (IntTy.i32.wrap E) 1023
        hEwrap_lt (by decide)
        (by rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1023 (by decide)]; omega)
        (by rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1023 (by decide)]; omega))
    rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1023 (by decide)] at hraw
    simpa using hraw
  have hEfield : IntTy.i32.wrap (E + 1023) < 2147483648 := by
    have hw := td_wrap_i32_small (E + 1023) (by omega) (by omega)
    rw [hw]; omega
  have hEfieldval : (E + 1023).toNat = IntTy.i32.wrap (E + 1023) :=
    (td_wrap_i32_small (E + 1023) (by omega) (by omega)).symm
  have hcu32 : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u32 (.bin .add (some IntTy.i32) (.var 4)
        (.const (.int IntTy.i32 1023))))
      (.int IntTy.u32 (IntTy.i32.wrap (E + 1023))) := by
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lc, m, ro⟩) hEaddRaw
      (bnCast_u32_i32 (IntTy.i32.wrap (E + 1023)) hEfield)
    simpa [IntTy.i32] using hc
  have hcu64a : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.cast IntTy.u32 (.bin .add (some IntTy.i32) (.var 4)
        (.const (.int IntTy.i32 1023)))))
      (.int IntTy.u64 (IntTy.i32.wrap (E + 1023))) := by
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lc, m, ro⟩) hcu32
      (evalCast_u64_u32_raw (IntTy.i32.wrap (E + 1023)) (by omega))
    simpa using hc
  let F : Nat := IntTy.i32.wrap (E + 1023)
  have hFlt : F < 2 ^ 11 := by
    have hw := td_wrap_i32_small (E + 1023) (by omega) (by omega)
    have : F ≤ 2046 := by omega
    omega
  have hprodlt : F * 2 ^ 52 < 18446744073709551616 := by
    have : F * 2 ^ 52 < 2 ^ 11 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right hFlt (Nat.two_pow_pos 52)
    have hpow : 2 ^ 11 * 2 ^ 52 = 2 ^ 63 := by rw [← Nat.pow_add]
    rw [hpow] at this
    have : (2 ^ 63 : Nat) ≤ 18446744073709551616 := by decide
    omega
  have hshl : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .shl (some IntTy.u64) (.cast IntTy.u64 (.cast IntTy.u32 (.bin .add (some IntTy.i32) (.var 4)
        (.const (.int IntTy.i32 1023)))))
        (.const (.int IntTy.i32 52)))
      (.int IntTy.u64 (F * 2 ^ 52)) := by
    have h := EvE.bin hcu64a (EvE.const (.int IntTy.i32 52))
      (evalBin_shl_u64_lt F 52 (by omega) (by decide) hprodlt)
    simpa using h
  have hcastShl : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
        (.cast IntTy.u64 (.cast IntTy.u32 (.bin .add (some IntTy.i32) (.var 4)
          (.const (.int IntTy.i32 1023)))))
        (.const (.int IntTy.i32 52))))
      (.int IntTy.u64 (F * 2 ^ 52)) := by
    have h := EvE.cast (p := Gen.prog) (s := ⟨lc, m, ro⟩) hshl
      (td_evalCast_u64_u64' (F * 2 ^ 52) hprodlt)
    simpa using h
  have hv11 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 11) (.int IntTy.u64 q) :=
    EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h11
  have hcastq : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.var 11)) (.int IntTy.u64 q) := by
    have h := EvE.cast (p := Gen.prog) (s := ⟨lc, m, ro⟩) hv11
      (td_evalCast_u64_u64' q hq)
    simpa using h
  have hmasklt : (4503599627370495 : Nat) < 18446744073709551616 := by decide
  have hband : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .band (some IntTy.u64) (.cast IntTy.u64 (.var 11))
        (.const (.int IntTy.u64 4503599627370495)))
      (.int IntTy.u64 (q &&& 4503599627370495)) := by
    have h := EvE.bin hcastq (EvE.const (.int IntTy.u64 4503599627370495))
      (td_evalBin_band_u64 q 4503599627370495 hq hmasklt)
    simpa using h
  have hmaskEq : (4503599627370495 : Nat) = 2 ^ 52 - 1 := by decide
  have hbor : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .bor (some IntTy.u64)
        (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.cast IntTy.u32 (.bin .add (some IntTy.i32) (.var 4)
            (.const (.int IntTy.i32 1023)))))
          (.const (.int IntTy.i32 52))))
        (.bin .band (some IntTy.u64) (.cast IntTy.u64 (.var 11))
          (.const (.int IntTy.u64 4503599627370495))))
      (.int IntTy.u64 ((F * 2 ^ 52) ||| (q &&& 4503599627370495))) := by
    have hqbandlt : q &&& 4503599627370495 < 18446744073709551616 := by
      have : q &&& 4503599627370495 ≤ 4503599627370495 := Nat.and_le_right
      omega
    have h := EvE.bin hcastShl hband
      (td_evalBin_bor_u64 (F * 2 ^ 52) (q &&& 4503599627370495) hprodlt hqbandlt)
    simpa using h
  have hcastRes : EvE Gen.prog ⟨lc, m, ro⟩ rNormBitsExpr
      (.int IntTy.u64 ((F * 2 ^ 52) ||| (q &&& 4503599627370495))) := by
    have hreslt : (F * 2 ^ 52) ||| (q &&& 4503599627370495) < 18446744073709551616 := by
      have h1 : F * 2 ^ 52 < 2 ^ 63 := by
        have hlt := Nat.mul_lt_mul_of_pos_right hFlt (Nat.two_pow_pos 52)
        rw [show (2 ^ 11 : Nat) * 2 ^ 52 = 2 ^ 63 by rw [← Nat.pow_add]] at hlt
        exact hlt
      have h2 : q &&& 4503599627370495 < 2 ^ 63 := by
        have hle : q &&& 4503599627370495 ≤ 4503599627370495 := Nat.and_le_right
        have hm : (4503599627370495 : Nat) < 2 ^ 63 := by decide
        omega
      have hor := Nat.or_lt_two_pow h1 h2
      have h64 : (2 ^ 63 : Nat) < 18446744073709551616 := by decide
      omega
    have hc := EvE.cast (p := Gen.prog) (s := ⟨lc, m, ro⟩) hbor
      (td_evalCast_u64_u64' _ hreslt)
    simpa only [rNormBitsExpr] using hc
  have hFval : F = (E + 1023).toNat := hEfieldval.symm
  have hbits : normalBitsNoSign E q = (F * 2 ^ 52) ||| (q &&& 4503599627370495) := by
    unfold normalBitsNoSign
    rw [← hFval, ← hmaskEq]
  rw [hbits]
  exact hcastRes


def normalAfterBits (E : Int) (q : Nat) : Option Nat :=
  if q = 2 ^ 53 then
    (if E + 1 > 1023 then none else some (normalBitsNoSign (E + 1) (q / 2)))
  else some (normalBitsNoSign E q)

theorem exs_round_normAfter {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc}
    {E : Int} {q : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (h11 : lc 11 = some (.int IntTy.u64 q))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hq : q < 18446744073709551616) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, false⟩ rNormAfterScale
        (match normalAfterBits E q with
         | none => Outcome.ret (some (.int IntTy.i32 0))
         | some _ => .normal) ⟨lc', m', false⟩ ∧
      m' = m ∧ lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      ScratchKeep m0 m' sp origBlk ∧
      (match normalAfterBits E q with
       | some bits => lc' 12 = some (.int IntTy.u64 bits)
       | none => True) := by
  -- carry condition RHS 2^53
  have hcast1 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
      (evalCast_u64_i32_small 1 (by decide))
  have hshl53 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .shl (some IntTy.u64) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 53)))
      (.int IntTy.u64 (2 ^ 53)) := by
    have h := EvE.bin hcast1 (EvE.const (.int IntTy.i32 53))
      (td_evalBin_shl_u64 1 53 (by decide) (by decide))
    simpa [show (1 * 2 ^ 53 % 18446744073709551616 : Nat) = 2 ^ 53 by decide] using h
  have h11q : EvE Gen.prog ⟨lc, m, false⟩ (.var 11) (.int IntTy.u64 q) := EvE.var h11
  have hcondRaw := EvE.bin h11q hshl53
    (evalBin_eq_u64_lit q (2 ^ 53) hq (by decide))
  have hbc : truthy (boolVal (q = 2 ^ 53)) = .ok (q = 2 ^ 53) := truthy_boolVal _
  by_cases hc : q = 2 ^ 53
  · -- carry true
    have hcond : EvE Gen.prog ⟨lc, m, false⟩ rNormCarryCond (boolVal true) := by
      have hd : decide (q = 2 ^ 53) = true := by rw [decide_eq_true_iff]; exact hc
      rw [hd] at hcondRaw
      simpa [rNormCarryCond] using hcondRaw
    -- set11 = cast u64 (shr (cast u64 var11) 1)
    have hcastq : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.var 11)) (.int IntTy.u64 q) :=
      EvE.cast h11q (td_evalCast_u64_u64' q hq)
    have hshr : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 11))
          (.const (.int IntTy.i32 1)))
        (.int IntTy.u64 (q / 2)) := by
      have h := EvE.bin hcastq (EvE.const (.int IntTy.i32 1))
        (td_evalBin_shr_u64 q 1 hq (by decide))
      simpa [show (2 ^ 1 : Nat) = 2 by decide] using h
    have hcastShr : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.bin .shr (some IntTy.u64) (.cast IntTy.u64 (.var 11))
          (.const (.int IntTy.i32 1))))
        (.int IntTy.u64 (q / 2)) :=
      EvE.cast hshr (td_evalCast_u64_u64' (q / 2) (by omega))
    have hset11 : ExS Gen.prog ⟨lc, m, false⟩
        (.set 11 (.cast IntTy.u64 (.bin .shr (some IntTy.u64)
          (.cast IntTy.u64 (.var 11)) (.const (.int IntTy.i32 1))))) .normal
        ⟨lc.upd 11 (.int IntTy.u64 (q / 2)), m, false⟩ := ExS.set hcastShr
    let lc11 : Locals := lc.upd 11 (.int IntTy.u64 (q / 2))
    have h11_11 : lc11 11 = some (.int IntTy.u64 (q / 2)) := by simp [lc11, Locals.upd]
    have h4_11 : lc11 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)) := by
      simp [lc11, Locals.upd, h4]
    have h0_11 : lc11 0 = some (.ptr sp 0) := by simp [lc11, Locals.upd, h0]
    have h1_11 : lc11 1 = some (.ptr sp 3056) := by simp [lc11, Locals.upd, h1p]
    -- set4 = cast i32 (add (cast i32 var4) (cast i32 1))
    have hcast4 : EvE Gen.prog ⟨lc11, m, false⟩
        (.cast IntTy.i32 (.var 4)) (.int IntTy.i32 (IntTy.i32.wrap E)) := by
      have hv4 : EvE Gen.prog ⟨lc11, m, false⟩ (.var 4) (.int IntTy.i32 (IntTy.i32.wrap E)) := by
        simpa using EvE.var (p := Gen.prog) (s := ⟨lc11, m, false⟩) h4_11
      have h := EvE.cast hv4
        (evalCast_i32_i32_u32 (IntTy.i32.wrap E) (sx_i32_wrap_lt E))
      simpa [IntTy.i32] using h
    have hcastOne : EvE Gen.prog ⟨lc11, m, false⟩
        (.cast IntTy.i32 (.const (.int IntTy.i32 1))) (.int IntTy.i32 1) := by
      have h := EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc11, m, false⟩) (.int IntTy.i32 1))
        (evalCast_i32_i32_u32 1 (by decide))
      simpa [IntTy.i32] using h
    have haddE : EvE Gen.prog ⟨lc11, m, false⟩
        (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 4))
          (.cast IntTy.i32 (.const (.int IntTy.i32 1))))
        (.int IntTy.i32 (IntTy.i32.wrap (E + 1))) := by
      have hraw := EvE.bin hcast4 hcastOne
        (evalBin_add_i32_toIntWrap (IntTy.i32.wrap E) 1 (sx_i32_wrap_lt E) (by decide)
          (by rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1 (by decide)]; omega)
          (by rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1 (by decide)]; omega))
      rw [sx_i32_toInt_wrap E (by omega) (by omega), td_toInt_i32_small 1 (by decide)] at hraw
      simpa using hraw
    have hcastE1 : EvE Gen.prog ⟨lc11, m, false⟩
        (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 4))
          (.cast IntTy.i32 (.const (.int IntTy.i32 1)))))
        (.int IntTy.i32 (IntTy.i32.wrap (E + 1))) := by
      have h := EvE.cast (p := Gen.prog) (s := ⟨lc11, m, false⟩) haddE
        (evalCast_i32_i32_u32 (IntTy.i32.wrap (E + 1)) (sx_i32_wrap_lt (E + 1)))
      simpa [IntTy.i32] using h
    have hset4 : ExS Gen.prog ⟨lc11, m, false⟩
        (.set 4 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
          (.cast IntTy.i32 (.var 4)) (.cast IntTy.i32 (.const (.int IntTy.i32 1)))))) .normal
        ⟨lc11.upd 4 (.int IntTy.i32 (IntTy.i32.wrap (E + 1))), m, false⟩ := ExS.set hcastE1
    let lc4 : Locals := lc11.upd 4 (.int IntTy.i32 (IntTy.i32.wrap (E + 1)))
    have h4_4 : lc4 4 = some (.int IntTy.i32 (IntTy.i32.wrap (E + 1))) := by simp [lc4, Locals.upd]
    have h11_4 : lc4 11 = some (.int IntTy.u64 (q / 2)) := by simp [lc4, Locals.upd, h11_11]
    have h0_4 : lc4 0 = some (.ptr sp 0) := by simp [lc4, Locals.upd, h0_11]
    have h1_4 : lc4 1 = some (.ptr sp 3056) := by simp [lc4, Locals.upd, h1_11]
    -- overflow check on updated local 4
    have hgtRaw := evVarGtConst (lc := lc4) (m := m) (ro := false) (i := 4)
      (d := E + 1) (c := 1023) h4_4 (by omega) (by decide)
    by_cases hov : E + 1 > 1023
    · have hgt : EvE Gen.prog ⟨lc4, m, false⟩
          (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
          (boolVal true) := by
        have hd : decide (E + 1 > ((1023 : Nat) : Int)) = true := by
          rw [decide_eq_true_iff]; omega
        rw [hd] at hgtRaw; simpa [IntTy.i32] using hgtRaw
      have hret : ExS Gen.prog ⟨lc4, m, false⟩
          (.ret (some (.const (.int IntTy.i32 0))))
          (.ret (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ := ExS.retI32 0
      have hit : ExS Gen.prog ⟨lc4, m, false⟩
          (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip) (Outcome.ret
          (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
          (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
          (bc := true) hgt (truthy_boolVal true) hret
      have hst4 : ExS Gen.prog ⟨lc11, m, false⟩
          (.seq (.set 4 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.var 4)) (.cast IntTy.i32 (.const (.int IntTy.i32 1))))))
            (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)) (Outcome.ret
            (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ :=
        ExS.seq hset4 hit
      have hthen : ExS Gen.prog ⟨lc, m, false⟩ rNormCarryThen (Outcome.ret
          (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ := by
        simpa [rNormCarryThen, lc11] using ExS.seq hset11 hst4
      have hcarry : ExS Gen.prog ⟨lc, m, false⟩ rNormCarryIte (Outcome.ret
          (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (s' := ⟨lc4, m, false⟩) (r := Outcome.ret (some (.int IntTy.i32 0)))
          (a := rNormCarryThen) (b := .skip) (bc := true) hcond (truthy_boolVal true) hthen
        simpa [rNormCarryIte] using h
      have hwhole : ExS Gen.prog ⟨lc, m, false⟩ rNormAfterScale (Outcome.ret
          (some (.int IntTy.i32 0))) ⟨lc4, m, false⟩ := by
        simpa [rNormAfterScale] using ExS.seq_ret hcarry
      have hna : normalAfterBits E q = none := by
        unfold normalAfterBits; simp [hc, hov]
      refine ⟨lc4, m, ?_, rfl, ?_, ?_, hK, ?_⟩
      · simpa [hna] using hwhole
      · simp [lc4, Locals.upd, h0_11]
      · simp [lc4, Locals.upd, h1_11]
      · simp [hna]
    · -- no overflow after carry: skip, then set12 with E+1, q/2
      have hgtFalse : EvE Gen.prog ⟨lc4, m, false⟩
          (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
          (boolVal false) := by
        have hd : decide (E + 1 > ((1023 : Nat) : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hd] at hgtRaw; simpa [IntTy.i32] using hgtRaw
      have hskip : ExS Gen.prog ⟨lc4, m, false⟩ .skip .normal ⟨lc4, m, false⟩ := ExS.skip
      have hit : ExS Gen.prog ⟨lc4, m, false⟩
          (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip) .normal ⟨lc4, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
          (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
          (bc := false) hgtFalse (truthy_boolVal false) hskip
      have hst4 : ExS Gen.prog ⟨lc11, m, false⟩
          (.seq (.set 4 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.var 4)) (.cast IntTy.i32 (.const (.int IntTy.i32 1))))))
            (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)) .normal
          ⟨lc4, m, false⟩ :=
        ExS.seq hset4 hit
      have hthen : ExS Gen.prog ⟨lc, m, false⟩ rNormCarryThen .normal ⟨lc4, m, false⟩ := by
        simpa [rNormCarryThen, lc11] using ExS.seq hset11 hst4
      have hcarry : ExS Gen.prog ⟨lc, m, false⟩ rNormCarryIte .normal ⟨lc4, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (s' := ⟨lc4, m, false⟩) (r := .normal)
          (a := rNormCarryThen) (b := .skip) (bc := true) hcond (truthy_boolVal true) hthen
        simpa [rNormCarryIte] using h
      have hbitsEv := ev_normBits (lc := lc4) (m := m) (ro := false)
        (E := E + 1) (q := q / 2) h4_4 h11_4 (by omega) (by omega) (by omega)
      have hset12 : ExS Gen.prog ⟨lc4, m, false⟩ (.set 12 rNormBitsExpr) .normal
          ⟨lc4.upd 12 (.int IntTy.u64 (normalBitsNoSign (E + 1) (q / 2))), m, false⟩ :=
        ExS.set hbitsEv
      have hscale := ExS.seq hcarry hset12
      refine ⟨lc4.upd 12 (.int IntTy.u64 (normalBitsNoSign (E + 1) (q / 2))), m, ?_, rfl, ?_, ?_, hK, ?_⟩
      · have hna : normalAfterBits E q = some (normalBitsNoSign (E + 1) (q / 2)) := by
          unfold normalAfterBits; simp [hc, hov]
        have hwhole : ExS Gen.prog ⟨lc, m, false⟩ rNormAfterScale .normal
            ⟨lc4.upd 12 (.int IntTy.u64 (normalBitsNoSign (E + 1) (q / 2))), m, false⟩ := by
          simpa [rNormAfterScale] using hscale
        simpa [hna] using hwhole
      · simp [Locals.upd, h0_4]
      · simp [Locals.upd, h1_4]
      · have hna : normalAfterBits E q = some (normalBitsNoSign (E + 1) (q / 2)) := by
          unfold normalAfterBits; simp [hc, hov]
        simp [hna]
  · -- carry false, set12 with E q
    have hcond : EvE Gen.prog ⟨lc, m, false⟩ rNormCarryCond (boolVal false) := by
      have hd : decide (q = 2 ^ 53) = false := by rw [decide_eq_false_iff_not]; exact hc
      rw [hd] at hcondRaw
      simpa [rNormCarryCond] using hcondRaw
    have hskip : ExS Gen.prog ⟨lc, m, false⟩ .skip .normal ⟨lc, m, false⟩ := ExS.skip
    have hcarry : ExS Gen.prog ⟨lc, m, false⟩ rNormCarryIte .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := rNormCarryThen) (b := .skip) (bc := false) hcond (truthy_boolVal false) hskip
      simpa [rNormCarryIte] using h
    have hbitsEv := ev_normBits (lc := lc) (m := m) (ro := false)
      (E := E) (q := q) h4 h11 hElo hEhi hq
    have hset12 : ExS Gen.prog ⟨lc, m, false⟩ (.set 12 rNormBitsExpr) .normal
        ⟨lc.upd 12 (.int IntTy.u64 (normalBitsNoSign E q)), m, false⟩ := ExS.set hbitsEv
    have hwhole := ExS.seq hcarry hset12
    refine ⟨lc.upd 12 (.int IntTy.u64 (normalBitsNoSign E q)), m, ?_, rfl, ?_, ?_, hK, ?_⟩
    · have hna : normalAfterBits E q = some (normalBitsNoSign E q) := by
        unfold normalAfterBits; simp [hc]
      have hscale : ExS Gen.prog ⟨lc, m, false⟩ rNormAfterScale .normal
          ⟨lc.upd 12 (.int IntTy.u64 (normalBitsNoSign E q)), m, false⟩ := by
        simpa [rNormAfterScale] using hwhole
      simpa [hna] using hscale
    · simp [Locals.upd, h0]
    · simp [Locals.upd, h1p]
    · have hna : normalAfterBits E q = some (normalBitsNoSign E q) := by
        unfold normalAfterBits; simp [hc]
      simp [hna]


def rSubZeroCond : Expr :=
  .bin .eq (some IntTy.u64) (.var 11)
    (.cast IntTy.u64 (.const (.int IntTy.i32 0)))

def rSubZeroThen : Stmt :=
  .seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.bin .shl (some IntTy.u64)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 63)))
      (.cast IntTy.u64 (.const (.int IntTy.u32 0)))))
    (.seq (.store (.int IntTy.u64) (.var 1) (.var 12))
      (.ret (some (.const (.int IntTy.i32 1)))))

def rSubGeExpr : Expr :=
  .bin .shl (some IntTy.u64)
    (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
    (.const (.int IntTy.i32 52))

def rSubBitsIte : Stmt :=
  .ite (.bin .ge (some IntTy.u64) (.var 11) rSubGeExpr)
    (.set 12 rSubGeExpr)
    (.set 12 (.var 11))

def rSubAfterScale : Stmt :=
  .seq (.ite rSubZeroCond rSubZeroThen .skip) rSubBitsIte

theorem exs_round_subAfter {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc} {q : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h11 : lc 11 = some (.int IntTy.u64 q))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hlen : blk.length = F64ScratchSize)
    (hscr : F64ScratchAt origBlk S)
    (hq : q < 18446744073709551616) :
    (q = 0 →
      ∃ lc' m' blk',
        ExS Gen.prog ⟨lc, m, false⟩ rSubAfterScale
          (Outcome.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
        m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
        F64MemOnly m m' sp ∧
        List.take 8 (List.drop 3056 blk') =
          encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0)) ∧
    (q ≠ 0 →
      ∃ lc' m',
        ExS Gen.prog ⟨lc, m, false⟩ rSubAfterScale .normal ⟨lc', m', false⟩ ∧
        m' = m ∧ lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
        lc' 12 = some (.int IntTy.u64 (if 2 ^ 52 ≤ q then 2 ^ 52 else q)) ∧
        ScratchKeep m0 m' sp origBlk) := by
  constructor
  · intro hq0
    -- q == 0 branch
    have hcond0 : EvE Gen.prog ⟨lc, m, false⟩ rSubZeroCond (boolVal true) := by
      have hcast0 : EvE Gen.prog ⟨lc, m, false⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
          (evalCast_u64_i32_small 0 (by decide))
      have hb := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h11) hcast0
        (evalBin_eq_u64_lit q 0 hq (by decide))
      have hq0' : q = 0 := hq0
      rw [hq0'] at hb
      simpa [rSubZeroCond] using hb
    have hsign := evRoundSignBits (lc := lc) hK h0 hm hscr
    have hset12 : ExS Gen.prog ⟨lc, m, false⟩
        (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
          (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
            (.const (.int IntTy.i32 63)))
          (.cast IntTy.u64 (.const (.int IntTy.u32 0))))) .normal
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)), m, false⟩ :=
      ExS.set hsign
    have h12 : lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)) 12 =
        some (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)) := by
      simp [Locals.upd]
    have h1_12 : lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)) 1 =
        some (.ptr sp 3056) := by simp [Locals.upd, h1p]
    have hstore : ExS Gen.prog
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)), m, false⟩
        (.store (.int IntTy.u64) (.var 1) (.var 12)) .normal
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩ := by
      apply exsStoreVar1U64 (v := if S.neg ≠ 0 then 2 ^ 63 else 0) (e := .var 12)
        h1_12 hm hlen
      exact EvE.var (p := Gen.prog) (s := ⟨_, m, false⟩) h12
    have hret : ExS Gen.prog
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩
        (.ret (some (.const (.int IntTy.i32 1))))
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩ := by
      simpa using ExS.retI32 1
    have htail : ExS Gen.prog ⟨lc, m, false⟩ rSubZeroThen
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩ := by
      simpa [rSubZeroThen] using ExS.seq hset12 (ExS.seq hstore hret)
    have hskip : ExS Gen.prog ⟨lc, m, false⟩ .skip .normal ⟨lc, m, false⟩ := ExS.skip
    have hzeroIte : ExS Gen.prog ⟨lc, m, false⟩
        (.ite rSubZeroCond rSubZeroThen .skip)
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (s' := ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩)
        (r := Outcome.ret (some (.int IntTy.i32 1)))
        (a := rSubZeroThen) (b := .skip) (bc := true) hcond0 (truthy_boolVal true) htail
      simpa using h
    have hwhole := ExS.seq_ret (b := rSubBitsIte) hzeroIte
    have hwhole' : ExS Gen.prog ⟨lc, m, false⟩ rSubAfterScale
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
          m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))), false⟩ := by
      simpa [rSubAfterScale] using hwhole
    refine ⟨lc.upd 12 (.int IntTy.u64 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
      m.upd sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))),
      splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0)),
      hwhole', by simp [Mem.upd], ?_, ?_, ?_⟩
    · rw [splice8_length (by rw [hlen]; decide), hlen]
    · exact F64MemOnly_upd m sp (splice blk 3056 (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0)))
    · simpa [encodeLE] using splice_inside blk 3056
        (encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0))
        (by rw [hlen]; simp [encodeLE, F64ScratchSize])
  · intro hqne
    -- q != 0 branch
    have hcond0 : EvE Gen.prog ⟨lc, m, false⟩ rSubZeroCond (boolVal false) := by
      have hcast0 : EvE Gen.prog ⟨lc, m, false⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
          (evalCast_u64_i32_small 0 (by decide))
      have hb := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h11) hcast0
        (evalBin_eq_u64_lit q 0 hq (by decide))
      have hdec : decide (q = 0) = false := by rw [decide_eq_false_iff_not]; exact hqne
      rw [hdec] at hb
      simpa [rSubZeroCond] using hb
    have hskip : ExS Gen.prog ⟨lc, m, false⟩ .skip .normal ⟨lc, m, false⟩ := ExS.skip
    have hzeroIte : ExS Gen.prog ⟨lc, m, false⟩
        (.ite rSubZeroCond rSubZeroThen .skip) .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := rSubZeroThen) (b := .skip) (bc := false) hcond0 (truthy_boolVal false) hskip
      simpa using h
    -- subnormal bits ite
    have hcast1 : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
        (evalCast_u64_i32_small 1 (by decide))
    have hshl52 : EvE Gen.prog ⟨lc, m, false⟩ rSubGeExpr (.int IntTy.u64 (2 ^ 52)) := by
      have h := EvE.bin hcast1 (EvE.const (.int IntTy.i32 52))
        (td_evalBin_shl_u64 1 52 (by decide) (by decide))
      simpa [rSubGeExpr, show (1 * 2 ^ 52 % 18446744073709551616 : Nat) = 2 ^ 52 by decide] using h
    have hv11 : EvE Gen.prog ⟨lc, m, false⟩ (.var 11) (.int IntTy.u64 q) :=
      EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h11
    have hgeRaw := EvE.bin hv11 hshl52
      (evalBin_ge_u64 q (2 ^ 52) hq (by decide))
    by_cases hge : 2 ^ 52 ≤ q
    · have hcond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .ge (some IntTy.u64) (.var 11) rSubGeExpr) (boolVal true) := by
        have hb : q ≥ 2 ^ 52 := hge
        simpa [hb] using hgeRaw
      have hset12 : ExS Gen.prog ⟨lc, m, false⟩ (.set 12 rSubGeExpr) .normal
          ⟨lc.upd 12 (.int IntTy.u64 (2 ^ 52)), m, false⟩ := ExS.set hshl52
      have hit : ExS Gen.prog ⟨lc, m, false⟩ rSubBitsIte .normal
          ⟨lc.upd 12 (.int IntTy.u64 (2 ^ 52)), m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (s' := ⟨lc.upd 12 (.int IntTy.u64 (2 ^ 52)), m, false⟩) (r := .normal)
          (a := .set 12 rSubGeExpr) (b := .set 12 (.var 11)) (bc := true) hcond (truthy_boolVal true) hset12
        simpa [rSubBitsIte] using h
      have hwhole := ExS.seq hzeroIte hit
      refine ⟨lc.upd 12 (.int IntTy.u64 (2 ^ 52)), m, ?_, rfl, ?_, ?_, ?_, hK⟩
      · simpa [rSubAfterScale] using hwhole
      · simp [Locals.upd, h0]
      · simp [Locals.upd, h1p]
      · simp [hge]
    · have hcond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .ge (some IntTy.u64) (.var 11) rSubGeExpr) (boolVal false) := by
        have hb : ¬ q ≥ 2 ^ 52 := hge
        simpa [hb] using hgeRaw
      have hset12 : ExS Gen.prog ⟨lc, m, false⟩ (.set 12 (.var 11)) .normal
          ⟨lc.upd 12 (.int IntTy.u64 q), m, false⟩ := ExS.set hv11
      have hit : ExS Gen.prog ⟨lc, m, false⟩ rSubBitsIte .normal
          ⟨lc.upd 12 (.int IntTy.u64 q), m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (s' := ⟨lc.upd 12 (.int IntTy.u64 q), m, false⟩) (r := .normal)
          (a := .set 12 rSubGeExpr) (b := .set 12 (.var 11)) (bc := false) hcond (truthy_boolVal false) hset12
        simpa [rSubBitsIte] using h
      have hwhole := ExS.seq hzeroIte hit
      refine ⟨lc.upd 12 (.int IntTy.u64 q), m, ?_, rfl, ?_, ?_, ?_, hK⟩
      · simpa [rSubAfterScale] using hwhole
      · simp [Locals.upd, h0]
      · simp [Locals.upd, h1p]
      · simp [hge]


def rFinishSet12Expr : Expr :=
  .cast IntTy.u64 (.bin .bor (some IntTy.u64)
    (.cast IntTy.u64 (.var 12))
    (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
      (.const (.int IntTy.i32 63)))))

def rFinishIte : Stmt :=
  .ite (.load (.int IntTy.i32) (.field (.var 0) 3020))
    (.set 12 rFinishSet12Expr) .skip

def rFinishStmt : Stmt :=
  .seq rFinishIte
    (.seq (.store (.int IntTy.u64) (.var 1) (.var 12))
      (.ret (some (.const (.int IntTy.i32 1)))))

def finishBits (S : F64Sc) (bits : Nat) : Nat :=
  bits ||| (if S.neg ≠ 0 then 2 ^ 63 else 0)

theorem exs_round_finish {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc} {bits : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h12 : lc 12 = some (.int IntTy.u64 bits))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hlen : blk.length = F64ScratchSize)
    (hscr : F64ScratchAt origBlk S)
    (hbits : bits < 18446744073709551616) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩ rFinishStmt
        (Outcome.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      F64MemOnly m m' sp ∧
      List.take 8 (List.drop 3056 blk') = encodeLE 8 (finishBits S bits) := by
  have hnegLoad : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i32) (.field (.var 0) 3020)) (.int IntTy.i32 S.neg) := by
    have h := ScratchKeep.evLoadFieldI32 (lc := lc) (f := .neg) hK h0 hm hscr (by decide) rfl
    simpa [F64Sc.get, F64Field.off] using h
  have hbc : truthy (.int IntTy.i32 S.neg) = .ok (decide (S.neg ≠ 0)) := by
    by_cases hz : S.neg = 0 <;> simp [truthy, hz]
  by_cases hneg : S.neg ≠ 0
  · -- sign bit added
    have htrue : truthy (.int IntTy.i32 S.neg) = .ok true := by
      simpa [hneg] using hbc
    have hcast12 : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.var 12)) (.int IntTy.u64 bits) :=
      EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h12)
        (td_evalCast_u64_u64' bits hbits)
    have hcast1 : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
        (evalCast_u64_i32_small 1 (by decide))
    have hshl63 : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
          (.const (.int IntTy.i32 63)))
        (.int IntTy.u64 (2 ^ 63)) := by
      have h := EvE.bin hcast1 (EvE.const (.int IntTy.i32 63))
        (td_evalBin_shl_u64 1 63 (by decide) (by decide))
      simpa [show (1 * 2 ^ 63 % 18446744073709551616 : Nat) = 2 ^ 63 by decide] using h
    have hcastShl : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
          (.const (.int IntTy.i32 63))))
        (.int IntTy.u64 (2 ^ 63)) :=
      EvE.cast hshl63 (td_evalCast_u64_u64' (2 ^ 63) (by decide))
    have horlt : bits ||| 2 ^ 63 < 18446744073709551616 := by
      have h1 : bits < 2 ^ 64 := by simpa using hbits
      have h2 : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
      have := Nat.or_lt_two_pow h1 h2
      simpa using this
    have hbor : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .bor (some IntTy.u64) (.cast IntTy.u64 (.var 12))
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
            (.const (.int IntTy.i32 63)))))
        (.int IntTy.u64 (bits ||| 2 ^ 63)) := by
      have h := EvE.bin hcast12 hcastShl
        (td_evalBin_bor_u64 bits (2 ^ 63) hbits (by decide))
      simpa using h
    have hcastRes : EvE Gen.prog ⟨lc, m, false⟩ rFinishSet12Expr
        (.int IntTy.u64 (bits ||| 2 ^ 63)) := by
      have h := EvE.cast hbor (td_evalCast_u64_u64' _ horlt)
      simpa only [rFinishSet12Expr] using h
    have hset12 : ExS Gen.prog ⟨lc, m, false⟩ (.set 12 rFinishSet12Expr) .normal
        ⟨lc.upd 12 (.int IntTy.u64 (bits ||| 2 ^ 63)), m, false⟩ :=
      ExS.set hcastRes
    -- condition branch selects then
    have hite : ExS Gen.prog ⟨lc, m, false⟩ rFinishIte .normal
        ⟨lc.upd 12 (.int IntTy.u64 (bits ||| 2 ^ 63)), m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (s' := ⟨lc.upd 12 (.int IntTy.u64 (bits ||| 2 ^ 63)), m, false⟩)
        (r := .normal) (a := .set 12 rFinishSet12Expr) (b := .skip)
        (bc := true) hnegLoad htrue hset12
      simpa [rFinishIte] using h
    let lc2 := lc.upd 12 (.int IntTy.u64 (bits ||| 2 ^ 63))
    have h12' : lc2 12 = some (.int IntTy.u64 (bits ||| 2 ^ 63)) := by simp [lc2, Locals.upd]
    have h1' : lc2 1 = some (.ptr sp 3056) := by simp [lc2, Locals.upd, h1p]
    have hstore : ExS Gen.prog ⟨lc2, m, false⟩
        (.store (.int IntTy.u64) (.var 1) (.var 12)) .normal
        ⟨lc2, m.upd sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))), false⟩ := by
      apply exsStoreVar1U64 (v := bits ||| 2 ^ 63) (e := .var 12) h1' hm hlen
      exact EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) h12'
    have hret : ExS Gen.prog
        ⟨lc2, m.upd sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))), false⟩
        (.ret (some (.const (.int IntTy.i32 1))))
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc2, m.upd sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))), false⟩ := by
      simpa using ExS.retI32 1
    have htail : ExS Gen.prog ⟨lc2, m, false⟩
        (.seq (.store (.int IntTy.u64) (.var 1) (.var 12))
          (.ret (some (.const (.int IntTy.i32 1)))))
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc2, m.upd sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))), false⟩ :=
      ExS.seq hstore hret
    have hwhole := ExS.seq hite htail
    have hfin : finishBits S bits = bits ||| 2 ^ 63 := by simp [finishBits, hneg]
    refine ⟨lc2, m.upd sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))),
      splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63)), ?_, by simp [Mem.upd], ?_, ?_, ?_⟩
    · simpa [rFinishStmt, lc2] using hwhole
    · rw [splice8_length (by rw [hlen]; show 3056 + 8 ≤ F64ScratchSize; decide), hlen]
    · exact F64MemOnly_upd m sp (splice blk 3056 (encodeLE 8 (bits ||| 2 ^ 63)))
    · rw [hfin]
      simpa [encodeLE] using splice_inside blk 3056 (encodeLE 8 (bits ||| 2 ^ 63))
        (by rw [hlen]; simp [encodeLE, F64ScratchSize])
  · -- sign bit zero, skip set12
    have hfalse : truthy (.int IntTy.i32 S.neg) = .ok false := by
      have hzero : S.neg = 0 := by omega
      simpa [hzero] using hbc
    have hskip : ExS Gen.prog ⟨lc, m, false⟩ .skip .normal ⟨lc, m, false⟩ := ExS.skip
    have hite : ExS Gen.prog ⟨lc, m, false⟩ rFinishIte .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := .set 12 rFinishSet12Expr) (b := .skip)
        (bc := false) hnegLoad hfalse hskip
      simpa [rFinishIte] using h
    have hstore : ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int IntTy.u64) (.var 1) (.var 12)) .normal
        ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 bits)), false⟩ := by
      apply exsStoreVar1U64 (v := bits) (e := .var 12) h1p hm hlen
      exact EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h12
    have hret : ExS Gen.prog
        ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 bits)), false⟩
        (.ret (some (.const (.int IntTy.i32 1))))
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 bits)), false⟩ := by
      simpa using ExS.retI32 1
    have htail : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.store (.int IntTy.u64) (.var 1) (.var 12))
          (.ret (some (.const (.int IntTy.i32 1)))))
        (Outcome.ret (some (.int IntTy.i32 1)))
        ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 bits)), false⟩ :=
      ExS.seq hstore hret
    have hwhole := ExS.seq hite htail
    have hfin : finishBits S bits = bits := by
      have hz : S.neg = 0 := by omega
      simp [finishBits, hz]
    refine ⟨lc, m.upd sp (splice blk 3056 (encodeLE 8 bits)),
      splice blk 3056 (encodeLE 8 bits), ?_, by simp [Mem.upd], ?_, ?_, ?_⟩
    · simpa [rFinishStmt] using hwhole
    · rw [splice8_length (by rw [hlen]; show 3056 + 8 ≤ F64ScratchSize; decide), hlen]
    · exact F64MemOnly_upd m sp (splice blk 3056 (encodeLE 8 bits))
    · rw [hfin]
      simpa [encodeLE] using splice_inside blk 3056 (encodeLE 8 bits)
        (by rw [hlen]; simp [encodeLE, F64ScratchSize])


def sNorm (E e10 : Int) : Int := e10 - (E - 52)

def sSub (e10 : Int) : Int := e10 + 1074

def scaleQ (N D : Nat) (s : Int) (sticky : Nat) : Nat :=
  let N' := if 0 < s then N * 2 ^ s.toNat else N
  let D' := if s < 0 then D * 2 ^ (-s).toNat else D
  bnRoundVal (N' / D') (N' % D') D' sticky % 18446744073709551616

def normalResult (S : F64Sc) (E e10 : Int) (N D sticky : Nat) : Option Nat :=
  let q := scaleQ N D (sNorm E e10) sticky
  match normalAfterBits E q with
  | none => none
  | some bits => some (finishBits S bits)

def subResult (S : F64Sc) (e10 : Int) (N D sticky : Nat) : Option Nat :=
  let q := scaleQ N D (sSub e10) sticky
  if q = 0 then some (if S.neg ≠ 0 then 2 ^ 63 else 0)
  else some (finishBits S (if 2 ^ 52 ≤ q then 2 ^ 52 else q))

def postExpResult (S : F64Sc) (E e10 : Int) (N D sticky : Nat) : Option Nat :=
  if E > 1023 then none
  else if -1022 ≤ E then normalResult S E e10 N D sticky
  else subResult S e10 N D sticky

def rShiftNormExpr : Expr :=
  .bin .sub (some IntTy.i32) (.var 3)
    (.bin .sub (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 52)))

def rShiftSubExpr : Expr :=
  .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1074))

def rNormPath : Stmt :=
  .seq (.set 5 rShiftNormExpr)
    (.seq rShiftStmt
      (.seq (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)])
        (.seq (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
            (.var 11), (.load (.int IntTy.i32) (.field (.var 0) 3028)),
            (.field (.var 0) 2280)])
          rNormAfterScale)))

def rSubPath : Stmt :=
  .seq (.set 5 rShiftSubExpr)
    (.seq rShiftStmt
      (.seq (.call (some 11) 95 [(.field (.var 0) 800), (.field (.var 0) 1540)])
        (.seq (.call (some 11) 96 [(.field (.var 0) 800), (.field (.var 0) 1540),
            (.var 11), (.load (.int IntTy.i32) (.field (.var 0) 3028)),
            (.field (.var 0) 2280)])
          rSubAfterScale)))

def rOverflowIte : Stmt :=
  .ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip

def rEgeIte : Stmt :=
  .ite (.bin .ge (some IntTy.i32) (.var 4)
    (.un .neg ⟨32, true⟩ (.const (.int IntTy.i32 1022))))
    rNormPath rSubPath

def rPostExp : Stmt :=
  .seq rOverflowIte (.seq rEgeIte rFinishStmt)

theorem ev_shiftNorm {lc : Locals} {m : Mem} {ro : Bool} {E e10 : Int}
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (hElo : -2147483647 ≤ E) (hEhi : E < 2147483648)
    (he10lo : -2147483648 ≤ e10) (he10hi : e10 < 2147483648)
    (hem52lo : -2147483648 ≤ E - 52) (hem52hi : E - 52 < 2147483648)
    (hslo : -2147483648 ≤ e10 - (E - 52)) (hshi : e10 - (E - 52) < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩ rShiftNormExpr
      (.int IntTy.i32 (IntTy.i32.wrap (e10 - (E - 52)))) := by
  have h4v := EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4
  have h3v := EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h3
  have hEto := sx_i32_toInt_wrap E (by omega) (by omega)
  have h52to : IntTy.i32.toInt (52 : Nat) = 52 := by
    rw [td_toInt_i32_small 52 (by decide)]; decide
  have hinner : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 52)))
      (.int IntTy.i32 (IntTy.i32.wrap (E - 52))) := by
    have hraw := EvE.bin h4v (EvE.const (.int IntTy.i32 52))
      (evalBin_sub_i32_toIntWrap (IntTy.i32.wrap E) 52 (sx_i32_wrap_lt E) (by decide)
        (by rw [hEto, h52to]; omega) (by rw [hEto, h52to]; omega))
    rw [hEto, h52to] at hraw
    simpa using hraw
  have hEmto := sx_i32_toInt_wrap (E - 52) (by omega) (by omega)
  have h10to := sx_i32_toInt_wrap e10 (by omega) (by omega)
  have houter : EvE Gen.prog ⟨lc, m, ro⟩ rShiftNormExpr
      (.int IntTy.i32 (IntTy.i32.wrap (e10 - (E - 52)))) := by
    have hraw := EvE.bin h3v hinner
      (evalBin_sub_i32_toIntWrap (IntTy.i32.wrap e10) (IntTy.i32.wrap (E - 52))
        (sx_i32_wrap_lt e10) (sx_i32_wrap_lt (E - 52))
        (by rw [h10to, hEmto]; omega) (by rw [h10to, hEmto]; omega))
    rw [h10to, hEmto] at hraw
    simpa [rShiftNormExpr] using hraw
  exact houter

theorem ev_shiftSub {lc : Locals} {m : Mem} {ro : Bool} {e10 : Int}
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (he10lo : -2147483648 ≤ e10) (he10hi : e10 < 2147483648)
    (hslo : -2147483648 ≤ e10 + 1074) (hshi : e10 + 1074 < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩ rShiftSubExpr
      (.int IntTy.i32 (IntTy.i32.wrap (e10 + 1074))) := by
  have h3v := EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h3
  have h10to := sx_i32_toInt_wrap e10 (by omega) (by omega)
  have h1074to : IntTy.i32.toInt (1074 : Nat) = 1074 := by
    rw [td_toInt_i32_small 1074 (by decide)]; decide
  have hraw := EvE.bin h3v (EvE.const (.int IntTy.i32 1074))
    (evalBin_add_i32_toIntWrap (IntTy.i32.wrap e10) 1074 (sx_i32_wrap_lt e10) (by decide)
      (by rw [h10to, h1074to]; omega) (by rw [h10to, h1074to]; omega))
  rw [h10to, h1074to] at hraw
  simpa [rShiftSubExpr] using hraw


theorem exs_round_normalPath {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc}
    {E e10 : Int} {wsN wsD wsT : List Nat} {sticky : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 wsT)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hNblpos : 0 < bnBitLen wsN) (hDblpos : 0 < bnBitLen wsD)
    (hNlt : bnVal wsN < 2 ^ 5376) (hDlt : bnVal wsD < 2 ^ 5376)
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (he10lo : -2000 ≤ e10) (he10hi : e10 ≤ 2000)
    (hsticky : sticky = S.sticky)
    (hslo : -2147483647 ≤ sNorm E e10) (hshi : sNorm E e10 < 2147483648)
    (hfitPos : 0 < sNorm E e10 → bnShlFits wsN (sNorm E e10).toNat)
    (hfitNeg : sNorm E e10 < 0 → bnShlFits wsD (-(sNorm E e10)).toNat)
    (hq : (if 0 < sNorm E e10 then bnVal wsN * 2 ^ (sNorm E e10).toNat else bnVal wsN) /
          (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) < 2 ^ 54)
    (hfitRound : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
        bnVal wR < (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) →
      bnShlFits wR 1) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩ rNormPath
        (match normalAfterBits E (scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky) with
         | none => Outcome.ret (some (.int IntTy.i32 0))
         | some _ => .normal) ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      F64MemOnly m m' sp ∧ ScratchKeep m0 m' sp origBlk ∧
      (match normalAfterBits E (scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky) with
       | none => List.take 8 (List.drop 3056 blk') = List.take 8 (List.drop 3056 blk)
       | some bits => lc' 12 = some (.int IntTy.u64 bits)) := by
  have hE31 : -2147483648 ≤ E := by omega
  have hE32 : E < 2147483648 := by omega
  have he10a : -2147483648 ≤ e10 := by omega
  have he10b : e10 < 2147483648 := by omega
  have hshiftEv := ev_shiftNorm (lc := lc) (m := m) (ro := false)
    (E := E) (e10 := e10) h3 h4 (by omega) hE32 he10a he10b
    (by omega) (by omega) (by omega) (by omega)
  -- set5
  let lc5 : Locals := lc.upd 5 (.int IntTy.i32 (IntTy.i32.wrap (sNorm E e10)))
  have hset5 : ExS Gen.prog ⟨lc, m, false⟩ (.set 5 rShiftNormExpr) .normal
      ⟨lc5, m, false⟩ := by
    have h := ExS.set (i := 5) hshiftEv
    simpa [lc5, sNorm] using h
  have h0_5 : lc5 0 = some (.ptr sp 0) := by simp [lc5, Locals.upd, h0]
  have h1_5 : lc5 1 = some (.ptr sp 3056) := by simp [lc5, Locals.upd, h1p]
  have h3_5 : lc5 3 = lc 3 := by simp [lc5, Locals.upd]
  have h4_5 : lc5 4 = lc 4 := by simp [lc5, Locals.upd]
  have h5_5 : lc5 5 = some (.int IntTy.i32 (IntTy.i32.wrap (sNorm E e10))) := by
    simp [lc5, Locals.upd]
  -- call scale
  have hscale := exs_round_scale (lc := lc5) (m0 := m0) (m := m) (sp := sp)
    (origBlk := origBlk) (blk := blk) (S := S) (wsN := wsN) (wsD := wsD) (wsT := wsT)
    (s := sNorm E e10) (sticky := sticky)
    h0_5 h1_5 hK hm hscr h5_5 hN hD hT hslo hshi hDpos hNblpos hDblpos hsticky
    hfitPos hfitNeg hq (by simpa [sNorm] using hfitRound)
  obtain ⟨lcS, mS, lcD, mD, lcR, mR, wR, wT', wD',
    hexShift, hexDiv, hexRound, h0R, h1R, h3R, h4R, h11R,
    hRR, hDDR, hvalDS, hTR, hKSR⟩ := hscale
  -- h11R value equals scaleQ
  have h11q : lcR 11 = some (.int IntTy.u64
      (scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky)) := by
    simpa [scaleQ] using h11R
  let qv : Nat := scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky
  have hqv_lt : qv < 18446744073709551616 := by
    simp [qv, scaleQ]
    exact Nat.mod_lt _ (by decide)
  have h4E : lcR 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)) := by
    have := h4R
    simp only [lc5, Locals.upd, h4] at this
    exact this
  have h0R' : lcR 0 = some (.ptr sp 0) := h0R
  have h1R' : lcR 1 = some (.ptr sp 3056) := h1R
  obtain ⟨blkR, hmR, _⟩ := hKSR.keepBlk
  have hnorm := exs_round_normAfter (lc := lcR) (m := mR) (m0 := m0)
    (sp := sp) (origBlk := origBlk) (blk := blkR) (S := S)
    (E := E) (q := qv) h0R' h1R' h4E h11q hKSR hmR
    hElo hEhi hqv_lt
  obtain ⟨lcN, mN, hnormEx, hmN_eq, h0N, h1N, hKN, hbitsN⟩ := hnorm
  -- build raw sequence
  have hseq := ExS.seq hexRound hnormEx
  have hseq2 := ExS.seq hexDiv hseq
  have hseq3 := ExS.seq hexShift hseq2
  have hpath : ExS Gen.prog ⟨lc, m, false⟩ rNormPath
      (match normalAfterBits E qv with
       | none => Outcome.ret (some (.int IntTy.i32 0))
       | some _ => .normal) ⟨lcN, mN, false⟩ := by
    have h := ExS.seq hset5 hseq3
    simpa [rNormPath, qv] using h
  obtain ⟨blkN, hmN, hlenN, _⟩ := hKN.keepBlk
  have hmfull : mN sp = some blkN := hmN
  have hlenN' : blkN.length = F64ScratchSize := by
    rw [hlenN]
    exact hscr.hlen
  have hmem : F64MemOnly m mN sp := by
    intro x hx
    exact (hKN.memOnly x hx).trans (hK.memOnly x hx).symm
  refine ⟨lcN, mN, blkN, hpath, ?_, ?_, hmfull, hlenN', hmem, hKN, ?_⟩
  · exact h0N
  · exact h1N
  by_cases hna : normalAfterBits E qv = none
  · rw [hna]
    have hb1 := ScratchKeep.fieldBytes (m0 := m0) (m := m) (sp := sp)
      (origBlk := origBlk) (blk := blk) (S := S) (f := .expMag)
      hK hm hscr (by decide)
    have hb2 := ScratchKeep.fieldBytes (m0 := m0) (m := mN) (sp := sp)
      (origBlk := origBlk) (blk := blkN) (S := S) (f := .expMag)
      hKN hmN hscr (by decide)
    simpa [F64Field.width, F64Field.off] using hb2.trans hb1.symm
  · obtain ⟨bits, hbitsEq⟩ : ∃ bits, normalAfterBits E qv = some bits := by
      cases h : normalAfterBits E qv with
      | none => contradiction
      | some b => exact ⟨b, rfl⟩
    rw [hbitsEq]
    have hb := hbitsN
    rw [hbitsEq] at hb
    exact hb



theorem exs_round_subPath {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc}
    {e10 : Int} {wsN wsD wsT : List Nat} {sticky : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hlen : blk.length = F64ScratchSize)
    (hscr : F64ScratchAt origBlk S)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 wsT)
    (hDpos : 0 < bnVal wsD)
    (hNblpos : 0 < bnBitLen wsN) (hDblpos : 0 < bnBitLen wsD)
    (he10lo : -2000 ≤ e10) (he10hi : e10 ≤ 2000)
    (hsticky : sticky = S.sticky)
    (hslo : -2147483647 ≤ sSub e10) (hshi : sSub e10 < 2147483648)
    (hfitPos : 0 < sSub e10 → bnShlFits wsN (sSub e10).toNat)
    (hfitNeg : sSub e10 < 0 → bnShlFits wsD (-(sSub e10)).toNat)
    (hq : (if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN) /
          (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 54)
    (hfitRound : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
        bnVal wR < (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) →
      bnShlFits wR 1) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩ rSubPath
        (if scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky = 0
         then Outcome.ret (some (.int IntTy.i32 1)) else .normal) ⟨lc', m', false⟩ ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      F64MemOnly m m' sp ∧
      (if scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky = 0 then
        List.take 8 (List.drop 3056 blk') = encodeLE 8 (if S.neg ≠ 0 then 2 ^ 63 else 0)
       else
        lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
        lc' 12 = some (.int IntTy.u64
          (if 2 ^ 52 ≤ scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky
           then 2 ^ 52 else scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky)) ∧
        ScratchKeep m0 m' sp origBlk) := by
  have he10a : -2147483648 ≤ e10 := by omega
  have he10b : e10 < 2147483648 := by omega
  have hshiftEv := ev_shiftSub (lc := lc) (m := m) (ro := false)
    (e10 := e10) h3 he10a he10b (by omega) (by omega)
  let lc5 : Locals := lc.upd 5 (.int IntTy.i32 (IntTy.i32.wrap (sSub e10)))
  have hset5 : ExS Gen.prog ⟨lc, m, false⟩ (.set 5 rShiftSubExpr) .normal
      ⟨lc5, m, false⟩ := by
    have h := ExS.set (i := 5) hshiftEv
    simpa [lc5, sSub] using h
  have h0_5 : lc5 0 = some (.ptr sp 0) := by simp [lc5, Locals.upd, h0]
  have h1_5 : lc5 1 = some (.ptr sp 3056) := by simp [lc5, Locals.upd, h1p]
  have h5_5 : lc5 5 = some (.int IntTy.i32 (IntTy.i32.wrap (sSub e10))) := by
    simp [lc5, Locals.upd]
  have hscale := exs_round_scale (lc := lc5) (m0 := m0) (m := m) (sp := sp)
    (origBlk := origBlk) (blk := blk) (S := S) (wsN := wsN) (wsD := wsD) (wsT := wsT)
    (s := sSub e10) (sticky := sticky)
    h0_5 h1_5 hK hm hscr h5_5 hN hD hT hslo hshi hDpos hNblpos hDblpos hsticky
    hfitPos hfitNeg hq (by simpa [sSub] using hfitRound)
  obtain ⟨lcS, mS, lcD, mD, lcR, mR, wR, wT', wD',
    hexShift, hexDiv, hexRound, h0R, h1R, h3R, h4R, h11R,
    hRR, hDDR, hvalDS, hTR, hKSR⟩ := hscale
  have h11q : lcR 11 = some (.int IntTy.u64
      (scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky)) := by
    simpa [scaleQ] using h11R
  let qv : Nat := scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky
  have hqv_lt : qv < 18446744073709551616 := by
    simp [qv, scaleQ]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨blkR, hmR, hlenR, _⟩ := hKSR.keepBlk
  have hsub := exs_round_subAfter (lc := lcR) (m := mR) (m0 := m0)
    (sp := sp) (origBlk := origBlk) (blk := blkR) (S := S) (q := qv)
    h0R h1R h11q hKSR hmR (by rw [hlenR]; exact hscr.hlen) hscr hqv_lt
  have hmemMR : F64MemOnly m mR sp := by
    intro x hx
    exact (hKSR.memOnly x hx).trans (hK.memOnly x hx).symm
  by_cases hq0 : qv = 0
  · obtain ⟨hzeroCase, _⟩ := hsub
    obtain ⟨lcZ, mZ, blkZ, hsubEx, hmZ, hlenZ, hmemZ, hbitsZ⟩ := hzeroCase hq0
    have hseq := ExS.seq hexRound hsubEx
    have hseq2 := ExS.seq hexDiv hseq
    have hseq3 := ExS.seq hexShift hseq2
    have hpath : ExS Gen.prog ⟨lc, m, false⟩ rSubPath
        (Outcome.ret (some (.int IntTy.i32 1))) ⟨lcZ, mZ, false⟩ := by
      have h := ExS.seq hset5 hseq3
      simpa [rSubPath, qv, hq0] using h
    have hmem : F64MemOnly m mZ sp := F64MemOnly.trans (m0 := m) hmemMR hmemZ
    refine ⟨lcZ, mZ, blkZ, ?_, hmZ, hlenZ, hmem, ?_⟩
    · simpa [qv, hq0] using hpath
    · simp [qv, hq0]
      rw [show (if S.neg = 0 then 0 else 9223372036854775808) =
          (if S.neg ≠ 0 then 2 ^ 63 else 0) from by by_cases h : S.neg = 0 <;> simp [h]]
      exact hbitsZ
  · obtain ⟨_, hnormCase⟩ := hsub
    obtain ⟨lcN, mN, hsubEx, hmN_eq, h0N, h1N, h12N, hKN⟩ := hnormCase hq0
    have hseq := ExS.seq hexRound hsubEx
    have hseq2 := ExS.seq hexDiv hseq
    have hseq3 := ExS.seq hexShift hseq2
    have hpath : ExS Gen.prog ⟨lc, m, false⟩ rSubPath .normal ⟨lcN, mN, false⟩ := by
      have h := ExS.seq hset5 hseq3
      simpa [rSubPath, qv, hq0] using h
    have hmN : mN = mR := hmN_eq
    subst mN
    have hmem : F64MemOnly m mR sp := hmemMR
    refine ⟨lcN, mR, blkR, ?_, hmR, by rw [hlenR]; exact hscr.hlen, hmem, ?_⟩
    · simpa [qv, hq0] using hpath
    · simp [qv, hq0]
      exact ⟨h0N, h1N, by simpa [qv] using h12N, hKN⟩


theorem normalBitsNoSign_lt {E : Int} {q : Nat}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hq : q < 18446744073709551616) :
    normalBitsNoSign E q < 18446744073709551616 := by
  unfold normalBitsNoSign
  have hnonneg : 0 ≤ E + 1023 := by omega
  have hto : (E + 1023).toNat ≤ 2046 := by
    exact Int.toNat_le.mpr (by omega)
  have hFlt : (E + 1023).toNat < 2 ^ 11 := by omega
  have h1 : (E + 1023).toNat * 2 ^ 52 < 2 ^ 63 := by
    have hlt := Nat.mul_lt_mul_of_pos_right hFlt (Nat.two_pow_pos 52)
    rw [show (2 ^ 11 : Nat) * 2 ^ 52 = 2 ^ 63 by rw [← Nat.pow_add]] at hlt
    exact hlt
  have h2 : q &&& (2 ^ 52 - 1) < 2 ^ 63 := by
    have hle : q &&& (2 ^ 52 - 1) ≤ 2 ^ 52 - 1 := Nat.and_le_right
    have hm : (2 ^ 52 - 1 : Nat) < 2 ^ 63 := by decide
    omega
  have hor := Nat.or_lt_two_pow h1 h2
  have h64 : (2 ^ 63 : Nat) < 18446744073709551616 := by decide
  omega

theorem normalAfterBits_lt {E : Int} {q bits : Nat}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hq : q < 18446744073709551616)
    (hb : normalAfterBits E q = some bits) :
    bits < 18446744073709551616 := by
  unfold normalAfterBits at hb
  by_cases hc : q = 2 ^ 53
  · rw [if_pos hc] at hb
    by_cases hov : E + 1 > 1023
    · simp [hov] at hb
    · simp [hov] at hb
      have hbits : bits = normalBitsNoSign (E + 1) (q / 2) := hb.symm
      rw [hbits]
      exact normalBitsNoSign_lt (by omega) (by omega) (by omega)
  · rw [if_neg hc] at hb
    have hbits : bits = normalBitsNoSign E q := by
      injection hb with h; exact h.symm
    rw [hbits]
    exact normalBitsNoSign_lt hElo hEhi hq

theorem evEgeNeg1022 {lc : Locals} {m : Mem} {ro : Bool} {E : Int}
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (hElo : -2147483648 ≤ E) (hEhi : E < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .ge (some ⟨32, true⟩) (.var 4)
        (.un .neg ⟨32, true⟩ (.const (.int IntTy.i32 1022))))
      (boolVal (decide (E ≥ -1022))) := by
  have h4v := EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4
  have hconst : EvE Gen.prog ⟨lc, m, ro⟩
      (.const (.int IntTy.i32 1022)) (.int IntTy.i32 1022) :=
    EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 1022)
  have hti : IntTy.i32.toInt 1022 = (1022 : Int) := td_toInt_i32_small 1022 (by decide)
  have hrange : IntTy.i32.inRange (-IntTy.i32.toInt 1022) = true := by
    rw [hti]; unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.i32; simp
  have hnegVal : evalUn .neg IntTy.i32 (.int IntTy.i32 1022) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (-(1022 : Int)))) := by
    have hsigned : IntTy.i32.signed = true := by decide
    have hin : IntTy.i32.inRange (-(1022 : Int)) = true := by
      decide
    unfold evalUn intOf arith
    simp [Res.bind_eq, Res.bind_ok, hti, hsigned, hin]
  have hnegR : EvE Gen.prog ⟨lc, m, ro⟩
      (.un .neg ⟨32, true⟩ (.const (.int IntTy.i32 1022)))
      (.int IntTy.i32 (IntTy.i32.wrap (-1022))) := by
    have h := EvE.un hconst hnegVal
    simpa [IntTy.i32] using h
  have hge := EvE.bin h4v hnegR
    (evalBin_ge_i32_toInt (IntTy.i32.wrap E) (IntTy.i32.wrap (-1022))
      (sx_i32_wrap_lt E) (sx_i32_wrap_lt (-1022)))
  rw [sx_i32_toInt_wrap E (by omega) (by omega),
      sx_i32_toInt_wrap (-1022) (by decide) (by decide)] at hge
  simpa [IntTy.i32] using hge


theorem exs_round_postExp {lc : Locals} {m : Mem} {m0 : Mem}
    {sp : Nat} {origBlk blk : Block} {S : F64Sc}
    {E e10 : Int} {wsN wsD wsT : List Nat} {sticky : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (h4 : lc 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)))
    (hK : ScratchKeep m0 m sp origBlk) (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S)
    (hN : BnAt m sp 800 wsN) (hD : BnAt m sp 1540 wsD)
    (hT : BnAt m sp 2280 wsT)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hNblpos : 0 < bnBitLen wsN) (hDblpos : 0 < bnBitLen wsD)
    (hNlt : bnVal wsN < 2 ^ 5376) (hDlt : bnVal wsD < 2 ^ 5376)
    (he10lo : -2000 ≤ e10) (he10hi : e10 ≤ 2000)
    (hsticky : sticky = S.sticky)
    (hE31 : -2147483648 ≤ E) (hE32 : E < 2147483648)
    (hSNlo : -2147483647 ≤ sNorm E e10) (hSNhi : sNorm E e10 < 2147483648)
    (hfitPosN : 0 < sNorm E e10 → bnShlFits wsN (sNorm E e10).toNat)
    (hfitNegN : sNorm E e10 < 0 → bnShlFits wsD (-(sNorm E e10)).toNat)
    (hqN : (if 0 < sNorm E e10 then bnVal wsN * 2 ^ (sNorm E e10).toNat else bnVal wsN) /
          (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) < 2 ^ 54)
    (hfitRoundN : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
        bnVal wR < (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) →
      bnShlFits wR 1)
    (hSSlo : -2147483647 ≤ sSub e10) (hSShi : sSub e10 < 2147483648)
    (hfitPosS : 0 < sSub e10 → bnShlFits wsN (sSub e10).toNat)
    (hfitNegS : sSub e10 < 0 → bnShlFits wsD (-(sSub e10)).toNat)
    (hqS : E < -1022 →
          (if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN) /
          (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 54)
    (hfitRoundS : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
        bnVal wR < (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) →
      bnShlFits wR 1) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩ rPostExp
        (match postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky with
         | none => Outcome.ret (some (.int IntTy.i32 0))
         | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      F64MemOnly m m' sp ∧
      (match postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky with
       | none => List.take 8 (List.drop 3056 blk') = List.take 8 (List.drop 3056 blk)
       | some bits => List.take 8 (List.drop 3056 blk') = encodeLE 8 bits) := by
  have hlen : blk.length = F64ScratchSize := by
    rw [hK.length_eq hm]; exact hscr.hlen
  -- overflow condition
  have hovRaw := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 4)
    (d := E) (c := 1023) h4 (by omega) (by decide)
  by_cases hov : E > 1023
  · have hovCond : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
        (boolVal true) := by
      have hd : decide (E > ((1023 : Nat) : Int)) = true := by
        rw [decide_eq_true_iff]; omega
      rw [hd] at hovRaw; simpa [IntTy.i32] using hovRaw
    have hret : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
        (bc := true) hovCond (truthy_boolVal true)
        (by simpa using ExS.retI32 0)
    have hwhole : ExS Gen.prog ⟨lc, m, false⟩ rPostExp
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.seq_ret (b := .seq rEgeIte rFinishStmt) hret
      simpa [rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using h
    have hres : postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky = none := by
      unfold postExpResult; simp [hov]
    refine ⟨lc, m, blk, ?_, hm, hlen, F64MemOnly.refl m sp, ?_⟩
    · simpa [hres, rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using hwhole
    · simp [hres]
  · have hovFalse : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1023)))
        (boolVal false) := by
      have hd : decide (E > ((1023 : Nat) : Int)) = false := by
        rw [decide_eq_false_iff_not]; omega
      rw [hd] at hovRaw; simpa [IntTy.i32] using hovRaw
    have hovSkip : ExS Gen.prog ⟨lc, m, false⟩ .skip .normal ⟨lc, m, false⟩ := ExS.skip
    have hovIte : ExS Gen.prog ⟨lc, m, false⟩ rOverflowIte .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
        (bc := false) hovFalse (truthy_boolVal false) hovSkip
      simpa [rOverflowIte, IntTy.i32] using h
    have hEgeRaw := evEgeNeg1022 (lc := lc) (m := m) (ro := false) (E := E)
      h4 (by omega) hE32
    by_cases hEge : -1022 ≤ E
    · -- normal branch
      have hEgeCond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .ge (some ⟨32, true⟩) (.var 4)
            (.un .neg ⟨32, true⟩ (.const (.int IntTy.i32 1022))))
          (boolVal true) := by
        have hd : decide (E ≥ -(1022 : Int)) = true := by
          rw [decide_eq_true_iff]; omega
        rw [hd] at hEgeRaw; simpa [IntTy.i32] using hEgeRaw
      have hnp := exs_round_normalPath (lc := lc) (m := m) (m0 := m0)
        (sp := sp) (origBlk := origBlk) (blk := blk) (S := S)
        (E := E) (e10 := e10) (wsN := wsN) (wsD := wsD) (wsT := wsT) (sticky := sticky)
        h0 h1p h3 h4 hK hm hscr hN hD hT hNpos hDpos hNblpos hDblpos hNlt hDlt
        hEge (by omega) he10lo he10hi hsticky hSNlo hSNhi hfitPosN hfitNegN hqN hfitRoundN
      obtain ⟨lcN, mN, blkN, hpathN, h0N, h1N, hmN, hlenN, hmemN, hKN, houtN⟩ := hnp
      let nq := scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky
      have hqLt : nq < 18446744073709551616 := by
        simp [nq, scaleQ]; exact Nat.mod_lt _ (by decide)
      by_cases hna : normalAfterBits E nq = none
      · have hpathRet : ExS Gen.prog ⟨lc, m, false⟩ rNormPath
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcN, mN, false⟩ := by
          simpa [nq, hna] using hpathN
        have hEgeIte : ExS Gen.prog ⟨lc, m, false⟩ rEgeIte
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcN, mN, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (s' := ⟨lcN, mN, false⟩) (r := Outcome.ret (some (.int IntTy.i32 0)))
            (a := rNormPath) (b := rSubPath) (bc := true)
            hEgeCond (truthy_boolVal true) hpathRet
          simpa [rEgeIte, IntTy.i32] using h
        have hEgeFull : ExS Gen.prog ⟨lc, m, false⟩
            (.seq rEgeIte rFinishStmt) (Outcome.ret (some (.int IntTy.i32 0)))
            ⟨lcN, mN, false⟩ := ExS.seq_ret (b := rFinishStmt) hEgeIte
        have hwhole := ExS.seq hovIte hEgeFull
        have hres : postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky = none := by
          unfold postExpResult normalResult
          simp [hov, hEge, nq, hna]
        refine ⟨lcN, mN, blkN, ?_, hmN, hlenN, hmemN, ?_⟩
        · simpa [hres, rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using hwhole
        · have hf := houtN
          simp [nq, hna] at hf
          simpa [hres] using hf
      · obtain ⟨bits, hbitsEq⟩ : ∃ bits, normalAfterBits E nq = some bits := by
          cases h : normalAfterBits E nq with
          | none => contradiction
          | some b => exact ⟨b, rfl⟩
        have hpathNorm : ExS Gen.prog ⟨lc, m, false⟩ rNormPath .normal
            ⟨lcN, mN, false⟩ := by
          simpa [nq, hbitsEq] using hpathN
        have h12N : lcN 12 = some (.int IntTy.u64 bits) := by
          have hf := houtN
          rw [show normalAfterBits E (scaleQ (bnVal wsN) (bnVal wsD) (sNorm E e10) sticky) =
            some bits from hbitsEq] at hf
          -- hf now direct
          exact hf
        have hbitsLt : bits < 18446744073709551616 :=
          normalAfterBits_lt hEge (by omega) hqLt hbitsEq
        have hfin := exs_round_finish (lc := lcN) (m := mN) (m0 := m0)
          (sp := sp) (origBlk := origBlk) (blk := blkN) (S := S) (bits := bits)
          h0N h1N h12N hKN hmN hlenN hscr hbitsLt
        obtain ⟨lcF, mF, blkF, hfinEx, hmF, hlenF, hmemF, hbitsF⟩ := hfin
        have hEgeIte : ExS Gen.prog ⟨lc, m, false⟩ rEgeIte .normal
            ⟨lcN, mN, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (s' := ⟨lcN, mN, false⟩) (r := .normal)
            (a := rNormPath) (b := rSubPath) (bc := true)
            hEgeCond (truthy_boolVal true) hpathNorm
          simpa [rEgeIte, IntTy.i32] using h
        have hwhole := ExS.seq hovIte (ExS.seq hEgeIte hfinEx)
        have hres : postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky =
            some (finishBits S bits) := by
          unfold postExpResult normalResult
          simp [hov, hEge, nq, hbitsEq]
        have hmem := F64MemOnly.trans (m0 := m) hmemN hmemF
        refine ⟨lcF, mF, blkF, ?_, hmF, hlenF, hmem, ?_⟩
        · simpa [hres, rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using hwhole
        · simpa [hres] using hbitsF
    · -- subnormal branch
      have hEgeCond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .ge (some ⟨32, true⟩) (.var 4)
            (.un .neg ⟨32, true⟩ (.const (.int IntTy.i32 1022))))
          (boolVal false) := by
        have hd : decide (E ≥ -(1022 : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hd] at hEgeRaw; simpa [IntTy.i32] using hEgeRaw
      have hsp := exs_round_subPath (lc := lc) (m := m) (m0 := m0)
        (sp := sp) (origBlk := origBlk) (blk := blk) (S := S)
        (e10 := e10) (wsN := wsN) (wsD := wsD) (wsT := wsT) (sticky := sticky)
        h0 h1p h3 hK hm hlen hscr hN hD hT hDpos hNblpos hDblpos he10lo he10hi
        hsticky hSSlo hSShi hfitPosS hfitNegS (hqS (by omega)) hfitRoundS
      obtain ⟨lcS, mS, blkS, hpathS, hmS, hlenS, hmemS, houtS⟩ := hsp
      let sq := scaleQ (bnVal wsN) (bnVal wsD) (sSub e10) sticky
      have hqLt : sq < 18446744073709551616 := by
        simp [sq, scaleQ]; exact Nat.mod_lt _ (by decide)
      by_cases hq0 : sq = 0
      · have hpathRet : ExS Gen.prog ⟨lc, m, false⟩ rSubPath
            (Outcome.ret (some (.int IntTy.i32 1))) ⟨lcS, mS, false⟩ := by
          simpa [sq, hq0] using hpathS
        have hEgeIte : ExS Gen.prog ⟨lc, m, false⟩ rEgeIte
            (Outcome.ret (some (.int IntTy.i32 1))) ⟨lcS, mS, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (s' := ⟨lcS, mS, false⟩) (r := Outcome.ret (some (.int IntTy.i32 1)))
            (a := rNormPath) (b := rSubPath) (bc := false)
            hEgeCond (truthy_boolVal false) hpathRet
          simpa [rEgeIte, IntTy.i32] using h
        have hEgeFull : ExS Gen.prog ⟨lc, m, false⟩
            (.seq rEgeIte rFinishStmt) (Outcome.ret (some (.int IntTy.i32 1)))
            ⟨lcS, mS, false⟩ := ExS.seq_ret (b := rFinishStmt) hEgeIte
        have hwhole := ExS.seq hovIte hEgeFull
        have hres : postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky =
            some (if S.neg ≠ 0 then 2 ^ 63 else 0) := by
          unfold postExpResult subResult
          simp [hov, hEge, sq, hq0]
        refine ⟨lcS, mS, blkS, ?_, hmS, hlenS, hmemS, ?_⟩
        · simpa [hres, rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using hwhole
        · have hf := houtS
          simp [sq, hq0] at hf
          simpa [hres] using hf
      · have hpathNorm : ExS Gen.prog ⟨lc, m, false⟩ rSubPath .normal
            ⟨lcS, mS, false⟩ := by
          simpa [sq, hq0] using hpathS
        have houtNorm := houtS
        simp [sq, hq0] at houtNorm
        obtain ⟨h0S, h1S, h12S, hKS⟩ := houtNorm
        let bitsS : Nat := if 2 ^ 52 ≤ sq then 2 ^ 52 else sq
        have h12S' : lcS 12 = some (.int IntTy.u64 bitsS) := by
          simpa [bitsS, sq] using h12S
        have hbitsLt : bitsS < 18446744073709551616 := by
          unfold bitsS
          by_cases hge : 2 ^ 52 ≤ sq
          · simp [hge]
          · simp [hge]; exact hqLt
        have hfin := exs_round_finish (lc := lcS) (m := mS) (m0 := m0)
          (sp := sp) (origBlk := origBlk) (blk := blkS) (S := S) (bits := bitsS)
          h0S h1S h12S' hKS hmS hlenS hscr hbitsLt
        obtain ⟨lcF, mF, blkF, hfinEx, hmF, hlenF, hmemF, hbitsF⟩ := hfin
        have hEgeIte : ExS Gen.prog ⟨lc, m, false⟩ rEgeIte .normal
            ⟨lcS, mS, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (s' := ⟨lcS, mS, false⟩) (r := .normal)
            (a := rNormPath) (b := rSubPath) (bc := false)
            hEgeCond (truthy_boolVal false) hpathNorm
          simpa [rEgeIte, IntTy.i32] using h
        have hwhole := ExS.seq hovIte (ExS.seq hEgeIte hfinEx)
        have hres : postExpResult S E e10 (bnVal wsN) (bnVal wsD) sticky =
            some (finishBits S bitsS) := by
          unfold postExpResult subResult
          simp [hov, hEge, sq, hq0, bitsS]
        have hmem := F64MemOnly.trans (m0 := m) hmemS hmemF
        refine ⟨lcF, mF, blkF, ?_, hmF, hlenF, hmem, ?_⟩
        · simpa [hres, rPostExp, rOverflowIte, rEgeIte, IntTy.i32] using hwhole
        · simpa [hres] using hbitsF

/-! ## Round body decomposition for the final theorem -/

def rZeroMantIte : Stmt :=
  .ite (.un .lnot IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 3032)))
    (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 63)))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
        (.ret (some (.const (.int IntTy.i32 1))))))
    .skip

def rDecExpCall : Stmt := .call (some 2) 98 [(.var 0)]

def rE309Ite : Stmt :=
  .ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 309)))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip

def rEneg350Ite : Stmt :=
  .ite (.bin .lt (some IntTy.i32) (.var 2)
      (.un .neg IntTy.i32 (.const (.int IntTy.i32 350))))
    (.seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 63)))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
        (.ret (some (.const (.int IntTy.i32 1))))))
    .skip

def rInitSeq : Stmt :=
  .seq (.set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
      (.bin .sub (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
        (.const (.int ⟨32, true⟩ 1)))))
    (.seq (.call none 82 [(.field (.var 0) 800)])
      (.seq (.call none 82 [(.field (.var 0) 1540)])
        (.seq (.store (.int ⟨32, false⟩)
            (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
            (.const (.int ⟨32, false⟩ 1)))
          (.store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
            (.const (.int ⟨32, true⟩ 1))))))

def rLoopsSeq : Stmt :=
  (.seq (.seq (.set 9 (.const (.int IntTy.i32 0))) rL1Stmt)
    (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
      (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
      (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt)))

def rItemSet3 : Stmt :=
  .set 3 (.bin .sub (some ⟨32, true⟩) (.var 2)
    (.bin .sub (some ⟨32, true⟩)
      (.load (.int ⟨32, true⟩) (.field (.var 0) 3024))
      (.const (.int ⟨32, true⟩ 1))))

def rItemCallNum : Stmt := .call none 82 [(.field (.var 0) 800)]
def rItemCallDen : Stmt := .call none 82 [(.field (.var 0) 1540)]

def rItemStore1 : Stmt :=
  .store (.int ⟨32, false⟩)
    (.index (.field (.field (.var 0) 1540) 0) (.const (.int ⟨32, true⟩ 0)) 4)
    (.const (.int ⟨32, false⟩ 1))

def rItemStore2 : Stmt :=
  .store (.int ⟨32, true⟩) (.field (.field (.var 0) 1540) 736)
    (.const (.int ⟨32, true⟩ 1))

def rItemLoop1 : Stmt :=
  .seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL1Stmt

def rItemLoopBranch : Stmt :=
  .ite (.bin .ge (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL2Stmt)
    (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) rL3Stmt)

def rItemCallBitN : Stmt := .call (some 6) 87 [(.field (.var 0) 800)]
def rItemCallBitD : Stmt := .call (some 7) 87 [(.field (.var 0) 1540)]

def rItemSet8 : Stmt :=
  .set 8 (.bin .sub (some ⟨32, true⟩) (.var 6) (.var 7))

def rBodySpine : Stmt :=
  .seq rZeroMantIte (.seq rDecExpCall (.seq rE309Ite (.seq rEneg350Ite (.seq rItemSet3 (.seq rItemCallNum (.seq rItemCallDen (.seq rItemStore1 (.seq rItemStore2 (.seq rItemLoop1 (.seq rItemLoopBranch (.seq rItemCallBitN (.seq rItemCallBitD (.seq rItemSet8 (.seq rExpIte (.seq rExpSetE (rPostExp))))))))))))))))

theorem rRoundBody_eq_spine : rRoundBodyStmt = rBodySpine := rfl

theorem rInitSeq_eq_items :
    rInitSeq = .seq rItemSet3 (.seq rItemCallNum (.seq rItemCallDen
      (.seq rItemStore1 rItemStore2))) := rfl

theorem rLoopsSeq_eq_items :
    rLoopsSeq = .seq rItemLoop1 rItemLoopBranch := rfl

theorem rExpCore_eq_items :
    rExpCore = .seq rItemCallBitN (.seq rItemCallBitD
      (.seq rItemSet8 (.seq rExpIte rExpSetE))) := rfl

open GlTF GlTF.C

theorem res_bind_ok' {α β : Type} {a : Res α} {f : α → Res β} {z : β}
    (h : (a >>= f) = .ok z) : ∃ x, a = .ok x ∧ f x = .ok z := by
  cases a with
  | ok x => exact ⟨x, rfl, h⟩
  | ub => simp [Res.bind] at h
  | timeout => simp [Res.bind] at h

set_option maxHeartbeats 8000000

/-- Bind of a successful result reduces. -/
theorem res_ok_bind (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl

def MonoAt (p : Prog) (n : Nat) : Prop :=
  (∀ m, n ≤ m → ∀ s e v, evalExpr p n s e = .ok v → evalExpr p m s e = .ok v) ∧
  (∀ m, n ≤ m → ∀ s args vs, evalArgs p n s args = .ok vs → evalArgs p m s args = .ok vs) ∧
  (∀ m, n ≤ m → ∀ s st z, execStmt p n s st = .ok z → execStmt p m s st = .ok z)

theorem mono_all (p : Prog) : ∀ n, MonoAt p n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [evalExpr, evalArgs, execStmt] at *
  | succ n ih =>
    obtain ⟨HE, HA, HS⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · -- evalExpr
      intro m hm s e v h
      cases m with
      | zero => omega
      | succ m' =>
        have HE' := HE m' (by omega)
        have HA' := HA m' (by omega)
        have HS' := HS m' (by omega)
        cases e with
        | const x => simpa [evalExpr] using h
        | var i =>
          simp only [evalExpr] at h ⊢
          split at h
          · exact h
          · simp at h
        | load ty a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨pa, hpa, hrest⟩
          rw [HE' s a pa hpa]
          exact hrest
        | index base idx elem =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨pb, hpb, hrest⟩
          rcases res_bind_ok' hrest with ⟨vi, hvi, hrest⟩
          rw [HE' s base pb hpb, HE' s idx vi hvi]
          exact hrest
        | field base off =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨pb, hpb, hrest⟩
          rw [HE' s base pb hpb]
          exact hrest
        | bin op ty a b =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rcases res_bind_ok' hrest with ⟨vb, hvb, hrest⟩
          rw [HE' s a va hva, HE' s b vb hvb]
          exact hrest
        | un op ty a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          exact hrest
        | cast ty a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          exact hrest
        | land a b =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rcases res_bind_ok' hrest with ⟨ba, hba, hrest⟩
          rw [HE' s a va hva]
          simp only [res_ok_bind]
          rw [hba]
          simp only [res_ok_bind]
          cases ba with
          | false => simpa using hrest
          | true =>
            rcases res_bind_ok' hrest with ⟨vb, hvb, hrest2⟩
            rcases res_bind_ok' hrest2 with ⟨bb, hbb, hrest3⟩
            rw [HE' s b vb hvb]
            simp only [res_ok_bind]
            rw [hbb]
            exact hrest3
        | lor a b =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rcases res_bind_ok' hrest with ⟨ba, hba, hrest⟩
          rw [HE' s a va hva]
          simp only [res_ok_bind]
          rw [hba]
          simp only [res_ok_bind]
          cases ba with
          | true => exact hrest
          | false =>
            rcases res_bind_ok' hrest with ⟨vb, hvb, hrest2⟩
            rcases res_bind_ok' hrest2 with ⟨bb, hbb, hrest3⟩
            rw [HE' s b vb hvb]
            simp only [res_ok_bind]
            rw [hbb]
            exact hrest3
        | cond c a b =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨vc, hvc, hrest⟩
          rcases res_bind_ok' hrest with ⟨bc, hbc, hrest⟩
          rw [HE' s c vc hvc]
          simp only [res_ok_bind]
          rw [hbc]
          simp only [res_ok_bind]
          cases bc with
          | true => exact HE' s a v hrest
          | false => exact HE' s b v hrest
        | memcmp pa pb pn =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rcases res_bind_ok' hrest with ⟨vb, hvb, hrest⟩
          rcases res_bind_ok' hrest with ⟨vn, hvn, hrest⟩
          rw [HE' s pa va hva, HE' s pb vb hvb, HE' s pn vn hvn]
          exact hrest
        | strlen pa =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s pa va hva]
          exact hrest
        | f64FromBits a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          simp only [res_ok_bind]
          cases va with
          | int ty nn =>
            by_cases hty : ty = IntTy.u64
            · simp [hty] at hrest ⊢
              exact hrest
            · simp [hty] at hrest
          | ptr _ _ => simp at hrest
          | null => simp at hrest
          | f64 _ => simp at hrest
        | f64ToBits a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          simp only [res_ok_bind]
          cases va with
          | f64 nn =>
            simp at hrest ⊢
            exact hrest
          | int _ _ => simp at hrest
          | ptr _ _ => simp at hrest
          | null => simp at hrest
        | f64OfInt a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          simpa only [res_ok_bind] using hrest
        | f64ToInt t a =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨va, hva, hrest⟩
          rw [HE' s a va hva]
          simpa only [res_ok_bind] using hrest
        | call f args =>
          simp only [evalExpr] at h ⊢
          rcases res_bind_ok' h with ⟨vs, hvs, hrest⟩
          rw [HA' s args vs hvs]
          simp only [res_ok_bind]
          cases hpf : p f with
          | none => simp [hpf] at hrest
          | some fn =>
            simp only [hpf] at hrest ⊢
            by_cases hlen : fn.params.length = vs.length
            · simp only [hlen, if_pos, res_ok_bind] at hrest ⊢
              rcases res_bind_ok' hrest with ⟨pz, hpz, hrest2⟩
              rcases pz with ⟨o, s'⟩
              rw [HS' _ _ _ hpz]
              simp only [res_ok_bind]
              cases o with
              | ret vo =>
                cases vo with
                | none => simp at hrest2
                | some vv => exact hrest2
              | normal => simp at hrest2
              | brk => simp at hrest2
              | cont => simp at hrest2
            · simp [hlen] at hrest
    · -- evalArgs
      intro m hm s args vs h
      cases m with
      | zero => omega
      | succ m' =>
        have HE' := HE m' (by omega)
        have HA' := HA m' (by omega)
        cases args with
        | nil => simpa [evalArgs] using h
        | cons e es =>
          simp only [evalArgs] at h ⊢
          rcases res_bind_ok' h with ⟨v, hv, hrest⟩
          rcases res_bind_ok' hrest with ⟨vss, hvs, hrest2⟩
          rw [HE' s e v hv, HA' s es vss hvs]
          exact hrest2
    · -- execStmt
      intro m hm s st z h
      cases m with
      | zero => omega
      | succ m' =>
        have HE' := HE m' (by omega)
        have HA' := HA m' (by omega)
        have HS' := HS m' (by omega)
        cases st with
        | skip =>
          simp only [execStmt] at h ⊢
          exact h
        | set i e =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨v, hv, hrest⟩
          rw [HE' s e v hv]
          exact hrest
        | store ty a e =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨pa, hpa, hrest⟩
          rcases res_bind_ok' hrest with ⟨v, hv, hrest⟩
          rw [HE' s a pa hpa, HE' s e v hv]
          exact hrest
        | eval e =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨v, hv, hrest⟩
          rw [HE' s e v hv]
          exact hrest
        | call dst f args =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨vs, hvs, hrest⟩
          rw [HA' s args vs hvs]
          simp only [res_ok_bind]
          cases hpf : p f with
          | none => simp [hpf] at hrest
          | some fn =>
            simp only [hpf] at hrest ⊢
            by_cases hlen : fn.params.length = vs.length
            · simp only [hlen, if_pos, res_ok_bind] at hrest ⊢
              rcases res_bind_ok' hrest with ⟨pz, hpz, hrest2⟩
              rcases pz with ⟨o, s'⟩
              rw [HS' _ _ _ hpz]
              simp only [res_ok_bind]
              cases o with
              | ret vo =>
                cases vo with
                | none =>
                  cases dst with
                  | none => simpa using hrest2
                  | some d => simp at hrest2
                | some vv =>
                  cases dst with
                  | none => simpa using hrest2
                  | some d => simpa using hrest2
              | normal =>
                cases dst with
                | none => simpa using hrest2
                | some d => simp at hrest2
              | brk => simp at hrest2
              | cont => simp at hrest2
            · simp [hlen] at hrest
        | callS dst f args =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨vs, hvs, hrest⟩
          rw [HA' s args vs hvs]
          simp only [res_ok_bind]
          cases hpf : p f with
          | none => simp [hpf] at hrest
          | some fn =>
            simp only [hpf] at hrest ⊢
            by_cases hlen : fn.params.length = vs.length
            · simp only [hlen, if_pos, res_ok_bind] at hrest ⊢
              rcases res_bind_ok' hrest with ⟨pz, hpz, hrest2⟩
              rcases pz with ⟨o, s'⟩
              rw [HS' _ _ _ hpz]
              simp only [res_ok_bind]
              cases o with
              | ret vo =>
                cases vo with
                | none =>
                  cases dst with
                  | none => simpa using hrest2
                  | some d => simp at hrest2
                | some vv =>
                  cases dst with
                  | none => simpa using hrest2
                  | some d => simpa using hrest2
              | normal =>
                cases dst with
                | none => simpa using hrest2
                | some d => simp at hrest2
              | brk => simp at hrest2
              | cont => simp at hrest2
            · simp [hlen] at hrest
        | alloc dst e =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨v, hv, hrest⟩
          rw [HE' s e v hv]
          exact hrest
        | ext k dst args =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨v, hv, hrest⟩
          rw [HA' s args v hv]
          exact hrest
        | sink args =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨vs, hvs, hrest⟩
          rw [HA' s args vs hvs]
          exact hrest
        | memcpy de se ne =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨dv, hdv, hrest⟩
          rcases res_bind_ok' hrest with ⟨sv, hsv, hrest⟩
          rcases res_bind_ok' hrest with ⟨nv, hnv, hrest⟩
          rw [HE' s de dv hdv, HE' s se sv hsv, HE' s ne nv hnv]
          exact hrest
        | free pe se =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨pv, hpv, hrest⟩
          rcases res_bind_ok' hrest with ⟨sv, hsv, hrest⟩
          rw [HE' s pe pv hpv, HE' s se sv hsv]
          exact hrest
        | freeAny pe =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨pv, hpv, hrest⟩
          rw [HE' s pe pv hpv]
          exact hrest
        | seq a b =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨p1, hp1, hrest⟩
          rcases p1 with ⟨o, s1⟩
          rw [HS' s a (o, s1) hp1]
          simp only [res_ok_bind]
          cases o with
          | normal =>
            have hb : execStmt p n s1 b = Res.ok z := by simpa using hrest
            exact HS' s1 b z hb
          | ret vo => simpa using hrest
          | brk => simpa using hrest
          | cont => simpa using hrest
        | ite c a b =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨vc, hvc, hrest⟩
          rcases res_bind_ok' hrest with ⟨bc, hbc, hrest⟩
          rw [HE' s c vc hvc]
          simp only [res_ok_bind]
          rw [hbc]
          simp only [res_ok_bind]
          cases bc with
          | true => exact HS' s a z hrest
          | false => exact HS' s b z hrest
        | loop body step =>
          simp only [execStmt] at h ⊢
          rcases res_bind_ok' h with ⟨p1, hp1, hrest⟩
          rcases p1 with ⟨o, s1⟩
          rw [HS' s body (o, s1) hp1]
          simp only [res_ok_bind]
          cases o with
          | brk => simpa using hrest
          | ret vo => simpa using hrest
          | normal | cont =>
            rcases res_bind_ok' hrest with ⟨p2, hp2, hrest2⟩
            rcases p2 with ⟨o2, s2⟩
            rw [HS' s1 step (o2, s2) hp2]
            simp only [res_ok_bind]
            cases o2 with
            | normal =>
              have hloop : execStmt p n s2 (.loop body step) = Res.ok z := by simpa using hrest2
              exact HS' s2 (.loop body step) z hloop
            | ret vo => simp at hrest2
            | brk => simp at hrest2
            | cont => simp at hrest2
        | brk => simp only [execStmt] at h ⊢; exact h
        | cont => simp only [execStmt] at h ⊢; exact h
        | ret vo =>
          cases vo with
          | none => simp only [execStmt] at h ⊢; exact h
          | some e =>
            simp only [execStmt] at h ⊢
            rcases res_bind_ok' h with ⟨v, hv, hrest⟩
            rw [HE' s e v hv]
            exact hrest


theorem ExS.seq_split {p : Prog} {s : State} {a b : Stmt} {r : State}
    (h : ExS p s (.seq a b) .normal r) :
    ∃ s1, ExS p s a .normal s1 ∧ ExS p s1 b .normal r := by
  obtain ⟨K, hK⟩ := h
  let n := K + 1
  have hseq : execStmt p (K + 1) s (.seq a b) = .ok (.normal, r) := hK (K + 1) (by omega)
  simp only [execStmt] at hseq
  rcases res_bind_ok' hseq with ⟨p1, hp1, hrest⟩
  rcases p1 with ⟨o, s1⟩
  cases o with
  | normal =>
    have hb : execStmt p K s1 b = .ok (.normal, r) := by simpa using hrest
    have HSn := (mono_all p K).2.2
    refine ⟨s1, ⟨K, fun m hm => ?_⟩, ⟨K, fun m hm => ?_⟩⟩
    · exact HSn m hm s a (.normal, s1) hp1
    · exact HSn m hm s1 b (.normal, r) hb
  | ret vo => simp at hrest
  | brk => simp at hrest
  | cont => simp at hrest



/-- Append a continuation statement at the rightmost leaf of a statement's
    right spine. -/
def appendRightStmt : Stmt → Stmt → Stmt
  | .seq a b, c => .seq a (appendRightStmt b c)
  | st, c => .seq st c

theorem rRoundBody_eq_prefix :
    rRoundBodyStmt =
      .seq rZeroMantIte (.seq rDecExpCall (.seq rE309Ite
        (.seq rEneg350Ite
          (appendRightStmt rInitSeq
            (appendRightStmt rLoopsSeq (appendRightStmt rExpCore rPostExp)))))) := rfl

theorem ExS.appendRightStmt {p : Prog} {s : State} {st c : Stmt} {s1 : State} {o : Outcome} {s2 : State}
    (h : ExS p s st .normal s1) (hc : ExS p s1 c o s2) :
    ExS p s (appendRightStmt st c) o s2 := by
  induction st generalizing s s1 with
  | seq a b iha ihb =>
    obtain ⟨s0, ha, hb⟩ := ExS.seq_split h
    exact ExS.seq ha (ihb hb hc)
  | _ =>
    exact ExS.seq h hc

theorem exs_round_zeroIte_false {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hscr : F64ScratchAt blk S) (hscan : ScanOf S n) (hseen1 : S.seen = 1) :
    ExS Gen.prog ⟨lc, m, false⟩ rZeroMantIte .normal ⟨lc, m, false⟩ := by
  have hK := ScratchKeep.refl m sp blk hm
  have hseenI := ScratchKeep.evLoadFieldI32 (lc := lc) (f := .seen)
    hK h0 hm hscr (by decide) rfl
  have hseen : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i32) (.field (.var 0) 3032))
      (.int IntTy.i32 1) := by
    simpa [hseen1, F64Sc.get, F64Field.off] using hseenI
  have hlnot := EvE.un (p := Gen.prog) (s := ⟨lc, m, false⟩) hseen
    (evalUn_lnot_succ_false (v := 1) (by decide))
  have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (a := .seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 63)))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
        (.ret (some (.const (.int IntTy.i32 1))))))
    (b := .skip) (bc := false) hlnot (truthy_boolVal false) ExS.skip
  exact hite

theorem exs_round_e309_false {lc : Locals} {m : Mem} {S : F64Sc}
    (h2 : lc 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))
    (hle : ¬ 309 < f64DecExp S) :
    ExS Gen.prog ⟨lc, m, false⟩ rE309Ite .normal ⟨lc, m, false⟩ := by
  have hcond := evVarGtConst (lc := lc) (m := m) (ro := false) (i := 2)
    (d := f64DecExp S) (c := 309) h2 (by have := f64DecExp_bounds S; omega) (by decide)
  have hd : decide (f64DecExp S > ((309 : Nat) : Int)) = false := by
    rw [decide_eq_false_iff_not]; omega
  rw [hd] at hcond
  have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
    (bc := false) hcond (truthy_boolVal false) ExS.skip
  exact hite

theorem exs_round_eneg350_false {lc : Locals} {m : Mem} {S : F64Sc}
    (h2 : lc 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))))
    (hge : ¬ f64DecExp S < -350) :
    ExS Gen.prog ⟨lc, m, false⟩ rEneg350Ite .normal ⟨lc, m, false⟩ := by
  have hcond := evVarLtNegConst (lc := lc) (m := m) (ro := false) (i := 2)
    (d := f64DecExp S) (c := 350) h2 (by have := f64DecExp_bounds S; omega)
    (by decide) (by decide)
  have hd : decide (f64DecExp S < -((350 : Nat) : Int)) = false := by
    rw [decide_eq_false_iff_not]; omega
  rw [hd] at hcond
  have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (a := .seq (.set 12 (.cond (.load (.int IntTy.i32) (.field (.var 0) 3020))
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int IntTy.i32 1)))
        (.const (.int IntTy.i32 63)))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (.seq (.store (.int ⟨64, false⟩) (.var 1) (.var 12))
        (.ret (some (.const (.int IntTy.i32 1))))))
    (b := .skip) (bc := false) hcond (truthy_boolVal false) ExS.skip
  exact hite



theorem abs_truncatedValue_eq (n : NumberLexeme) :
    absRat n.truncatedValue =
      (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 := by
  have hPpos : 0 < pow10 n.truncExp10 := pow10_pos n.truncExp10
  have hnonneg : 0 ≤ (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 :=
    Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt hPpos)
  unfold NumberLexeme.truncatedValue decimalValue
  cases n.neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    exact absRat_of_nonneg hnonneg
  | true =>
    simp only [↓reduceIte]
    have hneg : (-1 : Rat) * (digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10 =
        -((digitsToNat n.keptDigits : Rat) * pow10 n.truncExp10) := by
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
    rw [hneg, absRat_neg, absRat_of_nonneg hnonneg]

theorem abs_truncatedValue_bounds {n : NumberLexeme} (hwf : n.WellFormed)
    (hm : n.mantissa ≠ 0) :
    pow10 (leadingExp n) ≤ absRat n.truncatedValue ∧
      absRat n.truncatedValue < pow10 (leadingExp n + 1) := by
  by_cases hst : n.hasSticky
  · have hTlo := sticky_true_kept_lower hwf hst
    have hTup := sticky_true_kept_upper hwf hst
    have hne := sticky_true_tail_nonempty hst
    have hsiglen : 800 < n.sigDigits.length := by
      have hpos : 0 < n.tailDigits.length := by
        cases h : n.tailDigits with
        | nil => exact absurd h hne
        | cons _ _ => simp
      unfold NumberLexeme.tailDigits at hpos
      rw [List.length_drop] at hpos
      omega
    have hkeptlen : n.keptDigits.length = 800 := by
      unfold NumberLexeme.keptDigits
      rw [List.length_take]
      omega
    have htruncExp : n.truncExp10 + (799 : Nat) = leadingExp n := by
      have h := leadingExp_sub_kept_eq_truncExp10 n
      rw [hkeptlen] at h
      omega
    have htruncExp1 : n.truncExp10 + (800 : Nat) = leadingExp n + 1 := by
      have h := leadingExp_sub_kept_eq_truncExp10 n
      rw [hkeptlen] at h
      omega
    rw [abs_truncatedValue_eq]
    constructor
    · have hR : ((10 ^ 799 : Nat) : Rat) ≤ (digitsToNat n.keptDigits : Rat) :=
        rat_natCast_le hTlo
      have hPpos := pow10_pos n.truncExp10
      have hmul := rat_mul_le_mul_right (a := ((10 ^ 799 : Nat) : Rat))
        (b := (digitsToNat n.keptDigits : Rat)) (c := pow10 n.truncExp10) hPpos hR
      rw [pow10_add_nat n.truncExp10 799, htruncExp] at hmul
      exact hmul
    · have hR : (digitsToNat n.keptDigits : Rat) < ((10 ^ 800 : Nat) : Rat) :=
        rat_natCast_lt hTup
      have hPpos := pow10_pos n.truncExp10
      have hmul := (Rat.mul_lt_mul_right hPpos).mpr hR
      rw [pow10_add_nat n.truncExp10 800, htruncExp1] at hmul
      exact hmul
  · have hstf : n.hasSticky = false := by simp [hst]
    have heq := sticky_false_exact_eq hstf
    rw [heq]
    exact exactValue_bounds hwf hm

theorem keptDigits_digitsToNat_pos {n : NumberLexeme} (hwf : n.WellFormed)
    (hm : n.mantissa ≠ 0) : 0 < digitsToNat n.keptDigits := by
  have hneSig : n.sigDigits ≠ [] := by
    intro h
    exact hm ((NumberLexeme.sigDigits_nil_iff_mantissa_zero hwf).mp h)
  cases hs : n.sigDigits with
  | nil => exact absurd hs hneSig
  | cons b rest =>
    have hbne : b ≠ 0x30 := stripLeadingZeros_head_ne hs
    have hdSig : ∀ c ∈ n.sigDigits, isDigit c = true :=
      stripLeadingZeros_all_digits (wellFormed_allDigits_digits hwf)
    have hdb : isDigit b = true := hdSig b (by rw [hs]; simp)
    have hbkept : b ∈ n.keptDigits := by
      unfold NumberLexeme.keptDigits
      rw [hs]
      simp
    have hdKept : ∀ c ∈ n.keptDigits, isDigit c = true := by
      intro c hc
      unfold NumberLexeme.keptDigits at hc
      exact hdSig c (List.mem_of_mem_take hc)
    exact digitsToNat_pos_of_mem_ne hdKept hbkept hbne

def roundE0 (wsN wsD : List Nat) : Int :=
  let la := bnBitLen wsN
  let lb := bnBitLen wsD
  if lb ≤ la then
    if bnVal wsN < bnVal wsD * 2 ^ (la - lb)
    then (la : Int) - (lb : Int) - 1 else (la : Int) - (lb : Int)
  else
    if bnVal wsN * 2 ^ (lb - la) < bnVal wsD
    then -((lb - la : Nat) : Int) - 1 else -((lb - la : Nat) : Int)

theorem roundE0_pow_bounds {wsN wsD : List Nat}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hN : 0 < bnVal wsN) (hD : 0 < bnVal wsD) :
    pow2 (roundE0 wsN wsD) ≤ (bnVal wsN : Rat) / (bnVal wsD : Rat) ∧
      (bnVal wsN : Rat) / (bnVal wsD : Rat) < pow2 (roundE0 wsN wsD + 1) := by
  have hbitN : bnBitLen wsN = bitLenNat (bnVal wsN) :=
    bnBitLen_eq_bitLenNat hcN hwN
  have hbitD : bnBitLen wsD = bitLenNat (bnVal wsD) :=
    bnBitLen_eq_bitLenNat hcD hwD
  let la : Nat := bnBitLen wsN
  let lb : Nat := bnBitLen wsD
  by_cases hle : lb ≤ la
  · have hleN : bitLenNat (bnVal wsD) ≤ bitLenNat (bnVal wsN) := by omega
    have hrg := ratio_bounds_ge hN hD hleN
    let dd := bitLenNat (bnVal wsN) - bitLenNat (bnVal wsD)
    have hdd : dd = la - lb := by simp [dd, hbitN, hbitD, la, lb] <;> omega
    have hE0 : roundE0 wsN wsD =
        if bnVal wsN < bnVal wsD * 2 ^ (la - lb)
        then (la : Int) - (lb : Int) - 1 else (la : Int) - (lb : Int) := by
      simp [roundE0, hle, la, lb]
    rw [hE0]
    by_cases hcmp : bnVal wsN < bnVal wsD * 2 ^ (la - lb)
    · rw [if_pos hcmp]
      have hsecond := hrg.2
      have hc2 : bnVal wsN < bnVal wsD * 2 ^ dd := by
        simpa [hdd] using hcmp
      have hb := hsecond hc2
      have he1 : (((la : Int) - (lb : Int) - 1) + 1) = ((dd : Int)) := by simp [hbitN, hbitD, dd, la, lb] <;> omega
      have he2 : ((la : Int) - (lb : Int) - 1) = (dd : Int) - 1 := by simp [hbitN, hbitD, dd, la, lb] <;> omega
      constructor
      · rw [show (la : Int) - (lb : Int) - 1 = (dd : Int) - 1 from he2]
        exact hb.1
      · rw [he1]; exact hb.2
    · rw [if_neg hcmp]
      have hleCmp : bnVal wsD * 2 ^ dd ≤ bnVal wsN := by
        have : ¬ bnVal wsN < bnVal wsD * 2 ^ dd := by simpa [hdd] using hcmp
        omega
      have hb := hrg.1 hleCmp
      have heq : ((la : Int) - (lb : Int)) = (dd : Int) := by simp [hbitN, hbitD, dd, la, lb] <;> omega
      have heq1 : ((la : Int) - (lb : Int)) + 1 = (dd : Int) + 1 := by omega
      constructor
      · rw [heq]; exact hb.1
      · rw [heq1]; exact hb.2
  · have hltN : bitLenNat (bnVal wsN) < bitLenNat (bnVal wsD) := by omega
    have hrg := ratio_bounds_lt hN hD hltN
    let kk := bitLenNat (bnVal wsD) - bitLenNat (bnVal wsN)
    have hkk : kk = lb - la := by simp [kk, hbitN, hbitD, la, lb] <;> omega
    have hE0 : roundE0 wsN wsD =
        if bnVal wsN * 2 ^ (lb - la) < bnVal wsD
        then -((lb - la : Nat) : Int) - 1 else -((lb - la : Nat) : Int) := by
      simp [roundE0, hle, la, lb]
    rw [hE0]
    by_cases hcmp : bnVal wsN * 2 ^ (lb - la) < bnVal wsD
    · rw [if_pos hcmp]
      have hc2 : bnVal wsN * 2 ^ kk < bnVal wsD := by simpa [hkk] using hcmp
      have hb := hrg.1 hc2
      have he1 : -((lb - la : Nat) : Int) - 1 = -((kk : Nat) : Int) - 1 := by simp [hkk]
      have he2 : (-((lb - la : Nat) : Int) - 1) + 1 = -((kk : Nat) : Int) := by simp [hkk]
      constructor
      · rw [he1]; exact hb.1
      · rw [he2]; exact hb.2
    · rw [if_neg hcmp]
      have hleCmp : bnVal wsD ≤ bnVal wsN * 2 ^ kk := by
        have : ¬ bnVal wsN * 2 ^ kk < bnVal wsD := by simpa [hkk] using hcmp
        omega
      have hb := hrg.2 hleCmp
      have he1 : -((lb - la : Nat) : Int) = -((kk : Nat) : Int) := by simp [hkk]
      have he2 : (-((lb - la : Nat) : Int)) + 1 = -((kk : Nat) : Int) + 1 := by simp [hkk]
      constructor
      · rw [he1]; exact hb.1
      · rw [he2]; exact hb.2

theorem bnF64Scale_lt_4788 {T : Nat} {e10 : Int} {ndig : Nat} {shift : Int}
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hshiftlo : -2120 ≤ shift) (hshifthi : shift ≤ 1383) :
    (bnF64Scale (bnF64Num T e10) (bnF64Den e10) shift).1 < 2 ^ 4788 ∧
      (bnF64Scale (bnF64Num T e10) (bnF64Den e10) shift).2 < 2 ^ 4788 := by
  have hnum := bnF64Num_lt (T := T) (e10 := e10) (ndig := ndig) hT hndig he10hi
  have hden := bnF64Den_lt (e10 := e10) he10lo
  unfold bnF64Scale
  by_cases h : 0 ≤ shift
  · rw [if_pos h]
    constructor
    · have hk : shift.toNat ≤ 1383 := by omega
      have hpow : (2 : Nat) ^ shift.toNat ≤ 2 ^ 1383 :=
        Nat.pow_le_pow_right (by decide) hk
      have hlt : bnF64Num T e10 * 2 ^ shift.toNat < 2 ^ 3376 * 2 ^ 1383 :=
        Nat.mul_lt_mul_of_lt_of_le hnum hpow (by decide)
      have heq : (2 : Nat) ^ 3376 * 2 ^ 1383 = 2 ^ 4759 := by rw [← Nat.pow_add]
      rw [heq] at hlt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))
    · exact Nat.lt_of_lt_of_le hden (Nat.pow_le_pow_right (by decide) (by decide))
  · rw [if_neg h]
    constructor
    · exact Nat.lt_of_lt_of_le hnum (Nat.pow_le_pow_right (by decide) (by decide))
    · have hk : (-shift).toNat ≤ 2120 := by omega
      have hpow : (2 : Nat) ^ (-shift).toNat ≤ 2 ^ 2120 :=
        Nat.pow_le_pow_right (by decide) hk
      have hlt : bnF64Den e10 * 2 ^ (-shift).toNat < 2 ^ 2668 * 2 ^ 2120 :=
        Nat.mul_lt_mul_of_lt_of_le hden hpow (by decide)
      have heq : (2 : Nat) ^ 2668 * 2 ^ 2120 = 2 ^ 4788 := by rw [← Nat.pow_add]
      rw [heq] at hlt
      exact hlt


theorem pow2_mul_five_pow (n : Nat) :
    pow2 ((n : Nat) : Int) * ((5 ^ n : Nat) : Rat) = ((10 ^ n : Nat) : Rat) := by
  rw [pow2_natCast_eq, ← rat_natCast_mul]
  congr 1
  have h10 : (10 : Nat) = 2 * 5 := rfl
  rw [h10, Nat.mul_pow]

theorem bnF64Ratio_eq (T : Nat) (e10 : Int) :
    ((((bnF64Num T e10 : Nat) : Rat) / ((bnF64Den e10 : Nat) : Rat)) * pow2 e10) =
      (T : Rat) * pow10 e10 := by
  by_cases h : 0 ≤ e10
  · let n := e10.toNat
    have hne : e10 = (n : Int) := by simp [n]; omega
    have hnum : bnF64Num T e10 = T * 5 ^ n := by unfold bnF64Num; simp [h, n]
    have hden : bnF64Den e10 = 1 := by unfold bnF64Den; simp [h]
    have hpow10 : pow10 e10 = ((10 ^ n : Nat) : Rat) := by
      rw [hne]; exact pow10_ofNat n
    have hpow2 : pow2 e10 = pow2 ((n : Nat) : Int) := by rw [hne]
    rw [hnum, hden, hpow10, hpow2]
    have hone : ((1 : Nat) : Rat) = 1 := by decide
    have hinv1 : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (by rw [Rat.one_mul])
    rw [hone, Rat.div_def, hinv1, Rat.mul_one]
    rw [rat_natCast_mul, Rat.mul_assoc]
    rw [Rat.mul_comm (((5 ^ n : Nat) : Rat)) (pow2 ((n : Nat) : Int))]
    rw [pow2_mul_five_pow n]
  · have hlt : e10 < 0 := by omega
    let k := (-e10).toNat
    have hek : e10 = -((k : Nat) : Int) := by simp [k]; omega
    have hnum : bnF64Num T e10 = T := by unfold bnF64Num; simp [show ¬ 0 ≤ e10 by omega]
    have hden : bnF64Den e10 = 5 ^ k := by
      unfold bnF64Den
      simp [hlt, k]
    have hkpos : 0 < k := by simp [k]; omega
    have hk1 : k - 1 + 1 = k := by omega
    have hkneg : -((k : Nat) : Int) = Int.negSucc (k - 1) := by
      rw [Int.negSucc_eq]
      have hkcast : ((k - 1 : Nat) : Int) + 1 = ((k : Nat) : Int) := by omega
      rw [hkcast]
    have hpow10neg : pow10 (-((k : Nat) : Int)) = ((10 ^ k : Nat) : Rat)⁻¹ := by
      rw [hkneg, pow10_negSucc (k - 1), hk1]
    have hpow10 : pow10 e10 = ((10 ^ k : Nat) : Rat)⁻¹ := by
      rw [hek, hpow10neg]
    have hpow2 : pow2 e10 = pow2 (-((k : Nat) : Int)) := by rw [hek]
    rw [hnum, hden, hpow10, hpow2, pow2_neg_eq_five_pow10 k]
    have h5ne : ((5 ^ k : Nat) : Rat) ≠ 0 :=
      rat_ne_zero_of_pos (rat_natCast_pos (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 5))))
    rw [Rat.div_def, Rat.mul_assoc]
    have hcancel : ((5 ^ k : Nat) : Rat)⁻¹ * (((5 ^ k : Nat) : Rat) * pow10 (-(k : Int))) =
        pow10 (-(k : Int)) := by
      rw [← Rat.mul_assoc]
      have hinv : ((5 ^ k : Nat) : Rat)⁻¹ * ((5 ^ k : Nat) : Rat) = 1 :=
        Rat.inv_mul_cancel _ h5ne
      rw [hinv, Rat.one_mul]
    rw [hcancel]
    rw [hpow10neg]

theorem nat_div_lt_of_rat_lt {N D K : Nat} (hD : 0 < D)
    (h : ((N : Rat) / (D : Rat)) < (K : Rat)) : N / D < K := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have hmul := (Rat.div_lt_iff hDpos).mp h
  have hcast : (N : Rat) < ((K * D : Nat) : Rat) := by
    rw [rat_natCast_mul]
    exact hmul
  have hnat : N < K * D := (rat_natCast_lt_iff (a := N) (b := K * D)).mpr hcast
  exact (Nat.div_lt_iff_lt_mul hD).mpr hnat

theorem rat_scale_ratio (N D : Nat) (s : Int) (hD : 0 < D) :
    ((if 0 < s then N * 2 ^ s.toNat else N : Nat) : Rat) /
      ((if s < 0 then D * 2 ^ (-s).toNat else D : Nat) : Rat) =
      ((N : Rat) / (D : Rat)) * pow2 s := by
  have hDposR : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDposR
  by_cases hpos : 0 < s
  · have hnot : ¬ s < 0 := by omega
    let t := s.toNat
    have hs : s = (t : Int) := by simp [t]; omega
    simp only [if_pos hpos, if_neg hnot]
    rw [show s.toNat = t from rfl, hs, pow2_natCast_eq t]
    rw [rat_natCast_mul]
    rw [Rat.div_def, Rat.div_def]
    rw [Rat.mul_assoc (N : Rat) (((2 ^ t : Nat) : Rat)) ((D : Rat)⁻¹)]
    rw [Rat.mul_comm (((2 ^ t : Nat) : Rat)) ((D : Rat)⁻¹)]
    rw [← Rat.mul_assoc (N : Rat) ((D : Rat)⁻¹) (((2 ^ t : Nat) : Rat))]
  · by_cases hneg : s < 0
    · have hnotpos : ¬ 0 < s := by omega
      let t := (-s).toNat
      have hs : s = -((t : Nat) : Int) := by simp [t]; omega
      simp only [if_neg hnotpos, if_pos hneg]
      rw [show (-s).toNat = t from rfl, hs]
      rw [rat_natCast_mul]
      have h2ne : (((2 ^ t : Nat) : Rat)) ≠ 0 :=
        rat_ne_zero_of_pos (rat_natCast_pos (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))))
      have hpinv : (((2 ^ t : Nat) : Rat))⁻¹ = pow2 (-(t : Int)) := by
        rw [← pow2_natCast_eq t]
        exact Rat.inv_eq_of_mul_eq_one (pow2_mul_neg (t : Int))
      rw [Rat.div_def, Rat.div_def]
      rw [← rat_inv_mul (D : Rat) (((2 ^ t : Nat) : Rat)) hDne h2ne]
      rw [hpinv]
      rw [Rat.mul_assoc]
    · have hzero : s = 0 := by omega
      subst hzero
      simp [pow2_zero]



theorem exactValue_ne_zero_of_mantissa {n : NumberLexeme} (hm : n.mantissa ≠ 0) :
    n.exactValue ≠ 0 := by
  unfold NumberLexeme.exactValue decimalValue
  have hMpos : 0 < (n.mantissa : Rat) := rat_natCast_pos hm
  have hPpos : 0 < pow10 n.exp10 := pow10_pos _
  have hprodpos : 0 < (n.mantissa : Rat) * pow10 n.exp10 := Rat.mul_pos hMpos hPpos
  have hprodne : (n.mantissa : Rat) * pow10 n.exp10 ≠ 0 := rat_ne_zero_of_pos hprodpos
  cases n.neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    exact hprodne
  | true =>
    simp only [↓reduceIte]
    have hneg : (-1 : Rat) * (n.mantissa : Rat) * pow10 n.exp10 =
        -((n.mantissa : Rat) * pow10 n.exp10) := by
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
    rw [hneg]
    intro h
    have h2 := congrArg (fun z : Rat => -z) h
    rw [Rat.neg_neg, Rat.neg_zero] at h2
    exact hprodne h2

theorem exactValue_neg_iff {n : NumberLexeme} (hm : n.mantissa ≠ 0) :
    n.exactValue < 0 ↔ n.neg = true := by
  have hMpos : 0 < (n.mantissa : Rat) := rat_natCast_pos hm
  have hPpos : 0 < pow10 n.exp10 := pow10_pos _
  have hprod : 0 < (n.mantissa : Rat) * pow10 n.exp10 := Rat.mul_pos hMpos hPpos
  unfold NumberLexeme.exactValue decimalValue
  cases hn : n.neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    constructor
    · intro h
      exact False.elim (Rat.not_lt.mpr (Rat.le_of_lt hprod) h)
    · intro h; cases h
  | true =>
    simp only [↓reduceIte]
    have hval : (-1 : Rat) * (n.mantissa : Rat) * pow10 n.exp10 =
        -((n.mantissa : Rat) * pow10 n.exp10) := by
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
    rw [hval]
    constructor
    · intro _; trivial
    · intro _; exact rat_neg_lt_neg_of_lt hprod

theorem roundToBinary64_none_of_ge {q : Rat} (h : roundThreshold ≤ absRat q) :
    roundToBinary64 q = none := by
  unfold roundToBinary64
  dsimp only
  have hpos : 0 < roundThreshold := roundThreshold_pos
  have hne : absRat q ≠ 0 := by
    intro h0; rw [h0] at h; exact (Rat.not_le.mpr hpos) h
  unfold roundAbsBinary64
  rw [if_neg hne, if_pos h]

theorem roundLexemeBits_of_zero {n : NumberLexeme} (hm : n.mantissa = 0) :
    roundLexemeBits n = some (b64Bits ⟨n.neg, 0, 0⟩) := by
  simp [roundLexemeBits, roundLexemeSpec, hm]

theorem roundLexemeBits_of_overflow {n : NumberLexeme} (hwf : n.WellFormed)
    (hm : n.mantissa ≠ 0) (hgt : 309 < leadingExp n) :
    roundLexemeBits n = none := by
  have hthr := exactValue_overflow_of_leadingExp hwf hm hgt
  unfold roundLexemeBits roundLexemeSpec
  have hm0 : ¬ n.mantissa = 0 := hm
  rw [if_neg hm0]
  have hnone : roundToBinary64 n.exactValue = none := by
    apply roundToBinary64_none_of_ge
    simpa [absRat_abs] using hthr
  rw [hnone]; rfl

theorem roundLexemeBits_of_underflow {n : NumberLexeme} (hwf : n.WellFormed)
    (hm : n.mantissa ≠ 0) (hlt : leadingExp n < -350) :
    roundLexemeBits n = some (b64Bits ⟨n.neg, 0, 0⟩) := by
  have habs := exactValue_underflow_of_leadingExp hwf hm hlt
  have hne := exactValue_ne_zero_of_mantissa hm
  unfold roundLexemeBits roundLexemeSpec
  rw [if_neg hm]
  have hres := roundToBinary64_of_abs_lt_half_min hne habs
  rw [hres]
  have hsign : decide (n.exactValue < 0) = n.neg := by
    have hiff := exactValue_neg_iff hm
    by_cases h : n.exactValue < 0
    · have ht : n.neg = true := hiff.mp h
      rw [decide_eq_true h, ht]
    · have hfalse : n.neg = false := by
        by_cases ht : n.neg = true
        · exact False.elim (h (hiff.mpr ht))
        · cases hv : n.neg with
          | false => rfl
          | true => exact False.elim (ht hv)
      have hdf : decide (n.exactValue < 0) = false := decide_eq_false_iff_not.mpr h
      rw [hdf, hfalse]
  simp [hsign, b64Bits]

/-! Temporary bridge placeholder (to be replaced by full proof) -/
theorem exs_round_loops
    {lc : Locals} {m0 m : Mem} {sp : Nat} {origBlk blk : Block}
    {S : F64Sc} {n : NumberLexeme} {e10 : Int}
    (hK : ScratchKeep m0 m sp origBlk)
    (h0 : lc 0 = some (.ptr sp 0)) (h1p : lc 1 = some (.ptr sp 3056))
    (h3 : lc 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)))
    (hm : m sp = some blk)
    (hscr : F64ScratchAt origBlk S) (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hNum : BnAt m sp 800 []) (hDen : BnAt m sp 1540 [1])
    (hTmp : BnAt m sp 2280 []) (hndle : S.ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309) :
    ∃ lc' m' wsN wsD,
      ExS Gen.prog ⟨lc, m, false⟩ rLoopsSeq .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr sp 0) ∧ lc' 1 = some (.ptr sp 3056) ∧
      lc' 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) ∧
      BnAt m' sp 800 wsN ∧ BnAt m' sp 1540 wsD ∧ BnAt m' sp 2280 [] ∧
      bnVal wsN = bnF64Num (digitsToNat S.digs) e10 ∧
      bnVal wsD = bnF64Den e10 ∧
      ScratchKeep m0 m' sp origBlk := by
  have hloopsEq : rLoopsSeq =
      .seq (.seq (.set 9 (.const (.int IntTy.i32 0))) rL1Stmt)
        (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
          (.seq (.set 9 (.const (.int IntTy.i32 0))) rL2Stmt)
          (.seq (.set 9 (.const (.int IntTy.i32 0))) rL3Stmt)) := rfl
  by_cases hnn : 0 ≤ e10
  · let k : Nat := e10.toNat
    have hk309 : k ≤ 309 := by simp [k]; omega
    have hwrap : IntTy.i32.wrap e10 = k := td_wrap_i32_small e10 hnn (by omega)
    have h3k : lc 3 = some (.int IntTy.i32 k) := by
      rw [← hwrap]; exact h3
    obtain ⟨lc', m', wsN, wsD, hbody, h0', h1', h3', hN', hvalN, hD', hvalD,
      hT', hK'⟩ :=
      exs_round_loops_nonneg (lc := lc) (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (blk := blk) (S := S) (n := n) (e10 := k)
        hK h0 h1p h3k hm hscr hscan hwf hNum hDen hTmp hndle hk309
    have h3w : lc' 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
      rw [hwrap]; exact h3'
    have hNnum : bnVal wsN = bnF64Num (digitsToNat S.digs) e10 := by
      rw [hvalN]
      unfold bnF64Num
      simp [hnn, k]
    have hDden : bnVal wsD = bnF64Den e10 := by
      rw [hvalD]
      unfold bnF64Den
      simp [show ¬ e10 < 0 by omega]
    refine ⟨lc', m', wsN, wsD, ?_, h0', h1', h3w, hN', hD', hT', hNnum, hDden, hK'⟩
    simpa [rLoopsSeq] using hbody
  · let cnt : Nat := (-e10).toNat
    have hneg : e10 < 0 := by omega
    have hc1 : 1 ≤ cnt := by simp [cnt]; omega
    have hcntle : cnt ≤ 1149 := by simp [cnt]; omega
    have he10eq : e10 = -((cnt : Nat) : Int) := by simp [cnt]; omega
    have hcnt31 : cnt < 2147483648 := by omega
    have hwrap : IntTy.i32.wrap e10 = 4294967296 - cnt := by
      rw [he10eq]; exact i32_wrap_neg_small hc1 hcnt31
    have h3c : lc 3 = some (.int IntTy.i32 (4294967296 - cnt)) := by
      rw [← hwrap]; exact h3
    obtain ⟨lc', m', wsN, wsD, hbody, h0', h1', h3', hN', hvalN, hD', hvalD,
      hT', hK'⟩ :=
      exs_round_loops_neg (lc := lc) (m0 := m0) (m := m) (sp := sp)
        (origBlk := origBlk) (blk := blk) (S := S) (n := n) (cnt := cnt)
        hK h0 h1p h3c hm hscr hscan hwf hNum hDen hTmp hndle hc1 hcntle
    have h3w : lc' 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
      rw [hwrap]; exact h3'
    have hNnum : bnVal wsN = bnF64Num (digitsToNat S.digs) e10 := by
      rw [hvalN]
      unfold bnF64Num
      simp [show ¬ 0 ≤ e10 by omega]
    have hDden : bnVal wsD = bnF64Den e10 := by
      rw [hvalD]
      unfold bnF64Den
      simp [hneg, cnt]
    refine ⟨lc', m', wsN, wsD, ?_, h0', h1', h3w, hN', hD', hT', hNnum, hDden, hK'⟩
    simpa [rLoopsSeq] using hbody



theorem roundE0_bounds {wsN wsD : List Nat}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hNlt : bnVal wsN < 2 ^ 5376) (hDlt : bnVal wsD < 2 ^ 5376) :
    -5377 ≤ roundE0 wsN wsD ∧ roundE0 wsN wsD ≤ 5376 := by
  have hNbit := bnBitLen_eq_bitLenNat hcN hwN
  have hDbit := bnBitLen_eq_bitLenNat hcD hwD
  have hNle : bitLenNat (bnVal wsN) ≤ 5376 := bitLenNat_le_of_lt_pow2 hNpos hNlt
  have hDle : bitLenNat (bnVal wsD) ≤ 5376 := bitLenNat_le_of_lt_pow2 hDpos hDlt
  unfold roundE0
  by_cases hle : bnBitLen wsD ≤ bnBitLen wsN
  · simp only [hle, if_true]
    split <;> omega
  · simp only [hle, if_false]
    split <;> omega

theorem scale_ops_conditions {wsN wsD : List Nat} {T : Nat} {ndig : Nat} {e10 shift : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hshiftlo : -2120 ≤ shift) (hshifthi : shift ≤ 1383)
    (hNval : bnVal wsN = bnF64Num T e10) (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD) :
    (0 < shift → bnShlFits wsN shift.toNat) ∧
    (shift < 0 → bnShlFits wsD (-shift).toNat) ∧
    (∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
      bnVal wR < (if shift < 0 then bnVal wsD * 2 ^ (-shift).toNat else bnVal wsD) →
      bnShlFits wR 1) := by
  have hsc := bnF64Scale_lt_4788 (T := T) (e10 := e10) (ndig := ndig) (shift := shift)
    hT hndig he10lo he10hi hshiftlo hshifthi
  rw [← hNval, ← hDval] at hsc
  have h4788_5376 : (2 : Nat) ^ 4788 < 2 ^ 5376 :=
    Nat.pow_lt_pow_right (by decide) (by decide)
  constructor
  · intro hpos
    have hle : 0 ≤ shift := by omega
    have hnum : (bnF64Scale (bnVal wsN) (bnVal wsD) shift).1 =
        bnVal wsN * 2 ^ shift.toNat := by
      unfold bnF64Scale; simp [hle]
    have hlt : bnVal wsN * 2 ^ shift.toNat < 2 ^ 5376 := by
      rw [← hnum]; exact Nat.lt_trans hsc.1 h4788_5376
    have hne : wsN ≠ [] := by
      intro hnil; subst hnil; simp at hNpos
    exact bnShlFits_of_mul_lt hcN hwN shift.toNat hne hlt
  constructor
  · intro hneg
    have hle : ¬ 0 ≤ shift := by omega
    have hden : (bnF64Scale (bnVal wsN) (bnVal wsD) shift).2 =
        bnVal wsD * 2 ^ (-shift).toNat := by
      unfold bnF64Scale; simp [hle, hneg]
    have hlt : bnVal wsD * 2 ^ (-shift).toNat < 2 ^ 5376 := by
      rw [← hden]; exact Nat.lt_trans hsc.2 h4788_5376
    have hne : wsD ≠ [] := by
      intro hnil; subst hnil; simp at hDpos
    exact bnShlFits_of_mul_lt hcD hwD (-shift).toNat hne hlt
  · intro wR hcW hwW hval
    have hDsc : (if shift < 0 then bnVal wsD * 2 ^ (-shift).toNat else bnVal wsD) =
        (bnF64Scale (bnVal wsN) (bnVal wsD) shift).2 := by
      unfold bnF64Scale
      by_cases h : shift < 0
      · simp [h, show ¬ 0 ≤ shift by omega]
      · simp [h, show 0 ≤ shift by omega]
    have hlt4788 : bnVal wR < 2 ^ 4788 := by
      rw [hDsc] at hval; exact Nat.lt_trans hval hsc.2
    have hlt5375 : bnVal wR < 2 ^ 5375 :=
      Nat.lt_of_lt_of_le hlt4788 (Nat.pow_le_pow_right (by decide) (by decide))
    exact bnShlFits_one_of_lt hcW hwW hlt5375

theorem normal_quotient_lt {wsN wsD : List Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10) :
    (if 0 < sNorm E e10 then bnVal wsN * 2 ^ (sNorm E e10).toNat else bnVal wsN) /
      (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) < 2 ^ 54 := by
  let E0 := roundE0 wsN wsD
  let s := sNorm E e10
  have hE0pow := roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos
  have hs : s = 52 - E0 := by
    simp [s, sNorm, E0, hE]; omega
  have hbounds := floor_ratio_shift_bounds (q := (bnVal wsN : Rat) / (bnVal wsD : Rat))
    (e0 := E0) (k := s) hE0pow.1 hE0pow.2
  have hrat := rat_scale_ratio (bnVal wsN) (bnVal wsD) s hDpos
  have hsRat : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 s =
      ((if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN : Nat) : Rat) /
        ((if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD : Nat) : Rat) := hrat.symm
  have happly := hbounds.2
  rw [hsRat] at happly
  have hup : pow2 (E0 + s + 1) < ((2 ^ 54 : Nat) : Rat) := by
    have hsum : E0 + s + 1 = 53 := by rw [hs]; omega
    rw [hsum]
    have hpow53 : pow2 (53 : Int) = ((2 ^ 53 : Nat) : Rat) := by
      simpa using pow2_natCast_eq 53
    rw [hpow53]
    exact rat_natCast_lt (by decide)
  have hlt := rat_lt_trans happly hup
  have htarget : ((if 0 < sNorm E e10 then bnVal wsN * 2 ^ (sNorm E e10).toNat else bnVal wsN : Nat) : Rat) /
      ((if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD : Nat) : Rat) <
        ((2 ^ 54 : Nat) : Rat) := by
    simpa [s] using hlt
  have hDposS : 0 < (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) := by
    by_cases h : sNorm E e10 < 0
    · simp only [if_pos h]
      exact Nat.mul_pos hDpos (Nat.pow_pos (by decide))
    · simp only [if_neg h]; exact hDpos
  exact nat_div_lt_of_rat_lt hDposS htarget

theorem sub_quotient_lt {wsN wsD : List Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10) (hElt : E < -1022) :
    (if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN) /
      (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 54 := by
  let s := sSub e10
  have hE0pow := roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos
  have hpe : 0 < pow2 e10 := pow2_pos e10
  have hup0 := (Rat.mul_lt_mul_right hpe).mpr hE0pow.2
  have hEadd : roundE0 wsN wsD + e10 = E := hE.symm
  have hup' : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 e10 < pow2 (E + 1) := by
    have h1 : pow2 (roundE0 wsN wsD + 1) * pow2 e10 = pow2 (E + 1) := by
      rw [← pow2_add]
      congr 1
      omega
    rwa [h1] at hup0
  have hltExp : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
  have hstep : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 e10 * pow2 1074 <
      pow2 (-1022 : Int) * pow2 1074 :=
    (Rat.mul_lt_mul_right (pow2_pos 1074)).mpr (rat_lt_le_trans hup' hltExp)
  have hcomb : pow2 (-1022 : Int) * pow2 1074 = pow2 52 := by
    rw [← pow2_add]
    rw [show (-1022 : Int) + 1074 = 52 by decide]
  rw [hcomb] at hstep
  have hscaled : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 s =
      ((if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN : Nat) : Rat) /
        ((if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD : Nat) : Rat) :=
    (rat_scale_ratio (bnVal wsN) (bnVal wsD) s hDpos).symm
  have hratEq : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 s =
      ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 e10 * pow2 1074 := by
    rw [show s = e10 + 1074 from rfl, pow2_add, Rat.mul_assoc]
  have hup54 : pow2 52 < ((2 ^ 54 : Nat) : Rat) := by
    have h52 : pow2 (52 : Int) = ((2 ^ 52 : Nat) : Rat) := by
      simpa using pow2_natCast_eq 52
    rw [h52]
    exact rat_natCast_lt (by decide)
  have hltScaled : ((if 0 < s then bnVal wsN * 2 ^ s.toNat else bnVal wsN : Nat) : Rat) /
      ((if s < 0 then bnVal wsD * 2 ^ (-s).toNat else bnVal wsD : Nat) : Rat) <
        ((2 ^ 54 : Nat) : Rat) := by
    rw [← hscaled, hratEq]
    exact rat_lt_trans hstep hup54
  have htarget : ((if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN : Nat) : Rat) /
      ((if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD : Nat) : Rat) <
        ((2 ^ 54 : Nat) : Rat) := by
    simpa [s] using hltScaled
  have hDposS : 0 < (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) := by
    by_cases h : sSub e10 < 0
    · simp only [if_pos h]
      exact Nat.mul_pos hDpos (Nat.pow_pos (by decide))
    · simp only [if_neg h]; exact hDpos
  exact nat_div_lt_of_rat_lt hDposS htarget

theorem sNorm_eq_52_sub_E0 {wsN wsD : List Nat} {e10 E : Int}
    (hE : E = roundE0 wsN wsD + e10) :
    sNorm E e10 = 52 - roundE0 wsN wsD := by
  unfold sNorm; omega

theorem sSub_range {e10 : Int} (hlo : -1149 ≤ e10) (hhi : e10 ≤ 309) :
    -2120 ≤ sSub e10 ∧ sSub e10 ≤ 1383 := by
  unfold sSub; omega

theorem natCast_pow2_eq {c : Int} {k : Nat} (hc : c = (k : Int)) (x : Nat) :
    (x : Rat) * pow2 c = ((x * 2 ^ k : Nat) : Rat) := by
  rw [hc, pow2_natCast_eq, rat_natCast_mul]

theorem normFit_pos {wsN wsD : List Nat} {T ndig : Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hNval : bnVal wsN = bnF64Num T e10) (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10)
    (hs : 0 < sNorm E e10) :
    bnShlFits wsN (sNorm E e10).toNat := by
  let N := bnVal wsN
  let D := bnVal wsD
  let E0 := roundE0 wsN wsD
  have hsEq : sNorm E e10 = 52 - E0 := sNorm_eq_52_sub_E0 hE
  have hsNat : (sNorm E e10).toNat = (52 - E0).toNat := by rw [hsEq]
  have hs' : 0 < 52 - E0 := by rwa [hsEq] at hs
  have hE0lt : E0 < 52 := by omega
  have hpow := (roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos).2
  have hDposR : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.pos_iff_ne_zero.mp hDpos)
  have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDposR
  have hmul := (Rat.mul_lt_mul_right hDposR).mpr hpow
  -- hmul : (N/D)*D < pow2(E0+1)*D
  have hND : ((N : Rat) / (D : Rat)) * (D : Rat) = (N : Rat) := Rat.div_mul_cancel hDne
  rw [hND] at hmul
  have hsNonneg : 0 ≤ (52 - E0 : Int) := by omega
  have hspowpos : 0 < pow2 (52 - E0 : Int) := pow2_pos _
  have hR : pow2 (E0 + 1) * pow2 (52 - E0 : Int) = pow2 53 := by
    rw [← pow2_add]; congr 1; omega
  let k : Nat := (52 - E0).toNat
  have hk : (52 - E0 : Int) = (k : Int) := by omega
  have hleft : (N : Rat) * pow2 (52 - E0 : Int) = ((N * 2 ^ k : Nat) : Rat) := by
    rw [hk, pow2_natCast_eq k, rat_natCast_mul]
  have hright : (pow2 (E0 + 1) * (D : Rat)) * pow2 (52 - E0 : Int) =
      ((D * 2 ^ 53 : Nat) : Rat) := by
    have hre : (pow2 (E0 + 1) * (D : Rat)) * pow2 (52 - E0 : Int) =
        (D : Rat) * (pow2 (E0 + 1) * pow2 (52 - E0 : Int)) := by
      rw [Rat.mul_comm (pow2 (E0 + 1)) (D : Rat), Rat.mul_assoc]
    rw [hre, hR]
    have hpow53 : pow2 (53 : Int) = ((2 ^ 53 : Nat) : Rat) := by
      simpa using pow2_natCast_eq 53
    rw [hpow53, rat_natCast_mul]
  have hstrict2 := (Rat.mul_lt_mul_right hspowpos).mpr hmul
  rw [hleft, hright] at hstrict2
  have hNatLt : N * 2 ^ k < D * 2 ^ 53 :=
    (rat_natCast_lt_iff (a := N * 2 ^ k) (b := D * 2 ^ 53)).mpr hstrict2
  have hDlt : D < 2 ^ 2668 := by
    change bnVal wsD < 2 ^ 2668
    rw [hDval]; exact bnF64Den_lt he10lo
  have hD53 : D * 2 ^ 53 < 2 ^ 2721 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hDlt (Nat.two_pow_pos 53)
    have heq : (2 : Nat) ^ 2668 * 2 ^ 53 = 2 ^ 2721 := by rw [← Nat.pow_add]
    rwa [heq] at hmul
  have h5376 : (2 : Nat) ^ 2721 < 2 ^ 5376 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hNmul : N * 2 ^ (sNorm E e10).toNat < 2 ^ 5376 := by
    have hsk : (sNorm E e10).toNat = k := by rw [hsNat]
    rw [hsk]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hNatLt (Nat.le_of_lt hD53)) (Nat.le_of_lt h5376)
  have hne : wsN ≠ [] := by
    intro hnil; subst hnil; simp at hNpos
  exact bnShlFits_of_mul_lt hcN hwN (sNorm E e10).toNat hne hNmul

theorem normFit_neg {wsN wsD : List Nat} {T ndig : Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hNval : bnVal wsN = bnF64Num T e10) (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10)
    (hs : sNorm E e10 < 0) :
    bnShlFits wsD (-(sNorm E e10)).toNat := by
  let N := bnVal wsN
  let D := bnVal wsD
  let E0 := roundE0 wsN wsD
  have hsEq : sNorm E e10 = 52 - E0 := sNorm_eq_52_sub_E0 hE
  have hs' : 52 - E0 < 0 := by rwa [hsEq] at hs
  have hE0gt : 52 < E0 := by omega
  have hNlow := (roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos).1
  have hDposR : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.pos_iff_ne_zero.mp hDpos)
  have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDposR
  have hmul := rat_mul_le_mul_right hDposR hNlow
  rw [Rat.mul_comm (pow2 E0) (D : Rat)] at hmul
  have hND : ((N : Rat) / (D : Rat)) * (D : Rat) = (N : Rat) := Rat.div_mul_cancel hDne
  rw [hND] at hmul
  -- hmul : (N:Rat) ≥ (D:Rat)*pow2 E0? check order of mul_le
  -- Need cast to nat: D*2^E0 ≤ N
  have hE0nat : E0 = ((E0.toNat : Nat) : Int) := by
    have : 0 ≤ E0 := by omega
    omega
  have hDpow : (D : Rat) * pow2 E0 = (D * 2 ^ E0.toNat : Nat) := natCast_pow2_eq hE0nat D
  rw [hDpow] at hmul
  have hNat : D * 2 ^ E0.toNat ≤ N := by
    by_cases hle : D * 2 ^ E0.toNat ≤ N
    · exact hle
    · exfalso
      have hgt : N < D * 2 ^ E0.toNat := by omega
      exact absurd hmul (Rat.not_le.mpr (rat_natCast_lt hgt))
  have hnegEq : -(sNorm E e10) = (E0 - 52) := by rw [hsEq]; omega
  have hnegNat : (-(sNorm E e10)).toNat = E0.toNat - 52 := by
    rw [hnegEq]
    have h52le : (52 : Int) ≤ E0 := by omega
    have h1 : E0.toNat = ((E0 - 52).toNat) + 52 := by
      have : E0 = ((E0 - 52) : Int) + 52 := by omega
      have hsubnonneg : 0 ≤ E0 - 52 := by omega
      have hcast : E0.toNat = (E0 - 52).toNat + 52 := by omega
      exact hcast
    omega
  have hDmul : D * 2 ^ (-(sNorm E e10)).toNat ≤ N := by
    rw [hnegNat]
    have hpow : 2 ^ E0.toNat = 2 ^ (E0.toNat - 52) * 2 ^ 52 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, ← Nat.mul_assoc] at hNat
    exact Nat.le_trans (Nat.le_mul_of_pos_right (D * 2 ^ (E0.toNat - 52)) (Nat.two_pow_pos 52)) hNat
  have hNlt : N < 2 ^ 3376 := by
    change bnVal wsN < 2 ^ 3376
    rw [hNval]; exact bnF64Num_lt (T := T) (e10 := e10) (ndig := ndig) hT hndig he10hi
  have h5376 : (2 : Nat) ^ 3376 < 2 ^ 5376 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hDmulLt : D * 2 ^ (-(sNorm E e10)).toNat < 2 ^ 5376 :=
    Nat.lt_of_le_of_lt hDmul (Nat.lt_trans hNlt h5376)
  have hne : wsD ≠ [] := by
    intro hnil; subst hnil; simp at hDpos
  exact bnShlFits_of_mul_lt hcD hwD (-(sNorm E e10)).toNat hne hDmulLt

theorem normDenScaled_lt_3376 {wsN wsD : List Nat} {T ndig : Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hNval : bnVal wsN = bnF64Num T e10) (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10) :
    (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) < 2 ^ 3376 := by
  by_cases hneg : sNorm E e10 < 0
  · simp only [if_pos hneg]
    have hsEq : sNorm E e10 = 52 - roundE0 wsN wsD := sNorm_eq_52_sub_E0 hE
    let N := bnVal wsN; let D := bnVal wsD; let E0 := roundE0 wsN wsD
    have hs' : 52 - E0 < 0 := by rwa [hsEq] at hneg
    have hE0gt : 52 < E0 := by omega
    have hNlow := (roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos).1
    have hDposR : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.pos_iff_ne_zero.mp hDpos)
    have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDposR
    have hmul := rat_mul_le_mul_right hDposR hNlow
    rw [Rat.mul_comm (pow2 E0) (D : Rat)] at hmul
    have hND : ((N : Rat) / (D : Rat)) * (D : Rat) = (N : Rat) := Rat.div_mul_cancel hDne
    rw [hND] at hmul
    have hE0nat : E0 = ((E0.toNat : Nat) : Int) := by
      have : 0 ≤ E0 := by omega
      omega
    have hDpow : (D : Rat) * pow2 E0 = (D * 2 ^ E0.toNat : Nat) := natCast_pow2_eq hE0nat D
    rw [hDpow] at hmul
    have hNat : D * 2 ^ E0.toNat ≤ N := by
      by_cases hle : D * 2 ^ E0.toNat ≤ N
      · exact hle
      · exfalso
        have hgt : N < D * 2 ^ E0.toNat := by omega
        exact absurd hmul (Rat.not_le.mpr (rat_natCast_lt hgt))
    have hnegEq : -(sNorm E e10) = E0 - 52 := by rw [hsEq]; omega
    have hnegNat : (-(sNorm E e10)).toNat = E0.toNat - 52 := by
      rw [hnegEq]
      have h1 : E0.toNat = ((E0 - 52).toNat) + 52 := by omega
      omega
    have hDmul : D * 2 ^ (-(sNorm E e10)).toNat ≤ N := by
      rw [hnegNat]
      have hpow : 2 ^ E0.toNat = 2 ^ (E0.toNat - 52) * 2 ^ 52 := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc] at hNat
      exact Nat.le_trans (Nat.le_mul_of_pos_right (D * 2 ^ (E0.toNat - 52)) (Nat.two_pow_pos 52)) hNat
    have hNlt : N < 2 ^ 3376 := by
      change bnVal wsN < 2 ^ 3376
      rw [hNval]; exact bnF64Num_lt (T := T) (e10 := e10) (ndig := ndig) hT hndig he10hi
    exact Nat.lt_of_le_of_lt hDmul hNlt
  · simp only [if_neg hneg]
    rw [hDval]; exact Nat.lt_of_lt_of_le (bnF64Den_lt he10lo)
      (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 2668 < 3376)))

theorem subDenScaled_lt_3376 {wsD : List Nat} {e10 : Int}
    (hDval : bnVal wsD = bnF64Den e10) (he10lo : -1149 ≤ e10) :
    (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 3376 := by
  by_cases hneg : sSub e10 < 0
  · simp only [if_pos hneg]
    have hDlt : bnVal wsD < 2 ^ 2668 := by rw [hDval]; exact bnF64Den_lt he10lo
    have hleI : -(sSub e10) ≤ (75 : Int) := by unfold sSub at hneg ⊢; omega
    have hpow : 2 ^ (-(sSub e10)).toNat ≤ 2 ^ 75 := by
      apply Nat.pow_le_pow_right (by decide)
      exact Int.toNat_le.mpr hleI
    have hmul := Nat.mul_lt_mul_of_pos_right hDlt (Nat.two_pow_pos (-(sSub e10)).toNat)
    -- hmul: D*2^k < 2^2668*2^k
    have hle : bnVal wsD * 2 ^ (-(sSub e10)).toNat < 2 ^ 2668 * 2 ^ 75 :=
      Nat.lt_of_lt_of_le hmul (Nat.mul_le_mul_left (2 ^ 2668) hpow)
    have heq : (2 : Nat) ^ 2668 * 2 ^ 75 = 2 ^ 2743 := by rw [← Nat.pow_add]
    rw [heq] at hle
    exact Nat.lt_of_lt_of_le hle (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 2743 < 3376)))
  · simp only [if_neg hneg]
    rw [hDval]
    exact Nat.lt_of_lt_of_le (bnF64Den_lt he10lo)
      (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 2668 < 3376)))

theorem postExp_scale_conds {wsN wsD : List Nat} {T ndig : Nat} {e10 E : Int}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hT : T < 10 ^ ndig) (hndig : ndig ≤ 800)
    (he10lo : -1149 ≤ e10) (he10hi : e10 ≤ 309)
    (hNval : bnVal wsN = bnF64Num T e10) (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10) :
    (-2147483647 ≤ sNorm E e10 ∧ sNorm E e10 < 2147483648) ∧
    (0 < sNorm E e10 → bnShlFits wsN (sNorm E e10).toNat) ∧
    (sNorm E e10 < 0 → bnShlFits wsD (-(sNorm E e10)).toNat) ∧
    ((if 0 < sNorm E e10 then bnVal wsN * 2 ^ (sNorm E e10).toNat else bnVal wsN) /
      (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) < 2 ^ 54) ∧
    (∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
      bnVal wR < (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) →
      bnShlFits wR 1) ∧
    (-2147483647 ≤ sSub e10 ∧ sSub e10 < 2147483648) ∧
    (0 < sSub e10 → bnShlFits wsN (sSub e10).toNat) ∧
    (sSub e10 < 0 → bnShlFits wsD (-(sSub e10)).toNat) ∧
    (E < -1022 →
      (if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN) /
        (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 54) ∧
    (∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
      bnVal wR < (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) →
      bnShlFits wR 1) := by
  have hE0b := roundE0_bounds hcN hwN hcD hwD hNpos hDpos
    (by
      rw [hNval]
      exact Nat.lt_of_lt_of_le (bnF64Num_lt (T := T) (e10 := e10) (ndig := ndig) hT hndig he10hi)
        (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 3376 < 5376))))
    (by
      rw [hDval]
      exact Nat.lt_of_lt_of_le (bnF64Den_lt he10lo)
        (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 2668 < 5376))))
  have hsEq : sNorm E e10 = 52 - roundE0 wsN wsD := sNorm_eq_52_sub_E0 hE
  have hSNb : -2147483647 ≤ sNorm E e10 ∧ sNorm E e10 < 2147483648 := by
    rw [hsEq]; omega
  have hSSb : -2147483647 ≤ sSub e10 ∧ sSub e10 < 2147483648 := by
    have := sSub_range he10lo he10hi; omega
  have hfitNpos := fun h : 0 < sNorm E e10 => normFit_pos hcN hwN hcD hwD hT hndig
    he10lo he10hi hNval hDval hNpos hDpos hE h
  have hfitNneg := fun h : sNorm E e10 < 0 => normFit_neg hcN hwN hcD hwD hT hndig
    he10lo he10hi hNval hDval hNpos hDpos hE h
  have hqN := normal_quotient_lt hcN hwN hcD hwD hNpos hDpos hE
  have hfrN : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
      bnVal wR < (if sNorm E e10 < 0 then bnVal wsD * 2 ^ (-(sNorm E e10)).toNat else bnVal wsD) →
      bnShlFits wR 1 := by
    intro wR hcW hwW hval
    apply bnShlFits_one_of_lt hcW hwW
    have hDsc := normDenScaled_lt_3376 hcN hwN hcD hwD hT hndig he10lo he10hi hNval hDval hNpos hDpos hE
    have hlt : bnVal wR < 2 ^ 3376 := Nat.lt_of_lt_of_le hval (Nat.le_of_lt hDsc)
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide : 3376 ≤ 5375))
  have hSfit := scale_ops_conditions hcN hwN hcD hwD hT hndig he10lo he10hi
    (sSub_range he10lo he10hi).1 (sSub_range he10lo he10hi).2 hNval hDval hNpos hDpos
  have hqS : E < -1022 →
      (if 0 < sSub e10 then bnVal wsN * 2 ^ (sSub e10).toNat else bnVal wsN) /
        (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) < 2 ^ 54 := by
    intro hElt
    exact sub_quotient_lt hcN hwN hcD hwD hNpos hDpos hE hElt
  have hfrS : ∀ wR : List Nat, BnCanon wR → (∀ x ∈ wR, x < 4294967296) →
      bnVal wR < (if sSub e10 < 0 then bnVal wsD * 2 ^ (-(sSub e10)).toNat else bnVal wsD) →
      bnShlFits wR 1 := by
    intro wR hcW hwW hval
    apply bnShlFits_one_of_lt hcW hwW
    have hDsc := subDenScaled_lt_3376 (wsD := wsD) hDval he10lo
    have hlt : bnVal wR < 2 ^ 3376 := Nat.lt_of_lt_of_le hval (Nat.le_of_lt hDsc)
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide : 3376 ≤ 5375))
  exact ⟨hSNb, hfitNpos, hfitNneg, hqN, hfrN, hSSb, hSfit.1, hSfit.2.1, hqS, hfrS⟩


theorem floorParts_scale_eq {N D : Nat} {sh : Int} (hD : 0 < D) :
    let X : Nat := if 0 < sh then N * 2 ^ sh.toNat else N
    let Y : Nat := if sh < 0 then D * 2 ^ (-sh).toNat else D
    let p := ratFloorParts ((N : Rat) / (D : Rat) * pow2 sh)
    p.1 = X / Y ∧
      ((p.2.1 : Rat) / (p.2.2 : Rat)) = ((X % Y : Nat) : Rat) / (Y : Rat) ∧
      0 < Y ∧ 0 < p.2.2 ∧ p.2.1 < p.2.2 ∧ X % Y < Y := by
  intro X Y p
  have hXdef : X = (if 0 < sh then N * 2 ^ sh.toNat else N) := rfl
  have hYdef : Y = (if sh < 0 then D * 2 ^ (-sh).toNat else D) := rfl
  have hYpos : 0 < Y := by
    rw [hYdef]
    by_cases h : sh < 0
    · rw [if_pos h]; exact Nat.mul_pos hD (Nat.two_pow_pos _)
    · rw [if_neg h]; exact hD
  have hsEq : ((X : Rat) / (Y : Rat)) = ((N : Rat) / (D : Rat)) * pow2 sh := by
    rw [hXdef, hYdef]
    exact rat_scale_ratio N D sh hD
  let sval : Rat := (N : Rat) / (D : Rat) * pow2 sh
  have hDposR : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have hdivnn : 0 ≤ (N : Rat) / (D : Rat) :=
    Rat.mul_nonneg (rat_natCast_nonneg N) (Rat.le_of_lt (Rat.inv_pos.mpr hDposR))
  have hnonneg : 0 ≤ sval := by
    unfold sval
    exact Rat.mul_nonneg hdivnn (Rat.le_of_lt (pow2_pos sh))
  have hdec := rat_floor_decomp (q := sval) hnonneg
  have hp1 : p.1 = Nat.div sval.num.toNat sval.den := rfl
  have hp2 : p.2.1 = Nat.mod sval.num.toNat sval.den := rfl
  have hp3 : p.2.2 = sval.den := rfl
  have hdecomp : sval = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have := hdec.1; rw [← hp1, ← hp2, ← hp3] at this; exact this
  have hrlt : p.2.1 < p.2.2 := by
    have := hdec.2; rw [← hp2, ← hp3] at this; exact this
  have hp2pos : 0 < p.2.2 := by
    rw [hp3]; exact sval.den_pos
  have hdecomp2 : sval = ((X / Y : Nat) : Rat) + ((X % Y : Nat) : Rat) / (Y : Rat) := by
    calc sval = ((X : Rat) / (Y : Rat)) := hsEq.symm
      _ = ((Nat.div X Y : Nat) : Rat) + ((Nat.mod X Y : Nat) : Rat) / (Y : Rat) :=
        nat_div_mod_rat X Y (Nat.pos_iff_ne_zero.mp hYpos)
  have hrY : X % Y < Y := Nat.mod_lt X hYpos
  have huniq := rat_floor_decomp_unique (s := sval) (q := p.1) (r := p.2.1) (d := p.2.2)
    (q' := X / Y) (r' := X % Y) (d' := Y)
    hp2pos hYpos hrlt hrY hdecomp hdecomp2
  exact ⟨huniq.1, huniq.2, hYpos, hp2pos, hrlt, hrY⟩


theorem bnRoundVal_eq_of_frac_eq {q r d r' d' sticky : Nat}
    (hd : 0 < d) (hd' : 0 < d') (hr : r < d) (hr' : r' < d')
    (hfrac : (r : Rat) / (d : Rat) = (r' : Rat) / (d' : Rat)) :
    bnRoundVal q r d sticky = bnRoundVal q r' d' sticky := by
  have hcmp := frac_two_cmp hd hd' hfrac
  unfold bnRoundVal
  by_cases hgt : 2 * r > d
  · have hgt' : 2 * r' > d' := by
      have hdlt : d < 2 * r := by omega
      have := hcmp.2.mp hdlt
      omega
    simp [hgt, hgt']
  · by_cases hlt : 2 * r < d
    · have hlt' : 2 * r' < d' := hcmp.1.mp hlt
      have hng' : ¬ 2 * r' > d' := by omega
      simp [hgt, hlt, hng', hlt']
    · have hng : ¬ 2 * r > d := hgt
      have heq : 2 * r = d := by omega
      have hge : ¬ 2 * r' < d' := by
        intro hh; exact hlt (hcmp.1.mpr hh)
      have hng' : ¬ 2 * r' > d' := by
        intro hh; exact hgt (hcmp.2.mpr (by omega : d' < 2 * r'))
      have heq' : 2 * r' = d' := by omega
      simp [hng, hlt, heq, heq', hng', hge]

theorem scaleQ_eq_bnRoundVal_parts {N D : Nat} {sh : Int} {sticky : Nat}
    (hD : 0 < D) :
    let X : Nat := if 0 < sh then N * 2 ^ sh.toNat else N
    let Y : Nat := if sh < 0 then D * 2 ^ (-sh).toNat else D
    let p := ratFloorParts ((N : Rat) / (D : Rat) * pow2 sh)
    scaleQ N D sh sticky = bnRoundVal p.1 p.2.1 p.2.2 sticky % 18446744073709551616 := by
  intro X Y p
  have hfp := floorParts_scale_eq (N := N) (D := D) (sh := sh) hD
  obtain ⟨hQ, hFrac, hYpos, hp2pos, hr, hrY⟩ := hfp
  have hbreq : bnRoundVal (X / Y) (X % Y) Y sticky = bnRoundVal p.1 p.2.1 p.2.2 sticky := by
    have h := bnRoundVal_eq_of_frac_eq (q := X / Y) (r := X % Y) (d := Y)
      (r' := p.2.1) (d' := p.2.2) (sticky := sticky) hYpos hp2pos hrY hr hFrac.symm
    rw [hQ]
    exact h
  unfold scaleQ
  exact congrArg (fun v => v % 18446744073709551616) hbreq

theorem ratio_scale_norm_eq {N D : Nat} {e10 E : Int} {qmag : Rat}
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag) :
    ((N : Rat) / (D : Rat)) * pow2 (sNorm E e10) = qmag * pow2 (52 - E) := by
  have hs : sNorm E e10 = e10 + (52 - E) := by unfold sNorm; omega
  rw [hs, pow2_add]
  rw [← Rat.mul_assoc, hq]

theorem ratio_scale_sub_eq {N D : Nat} {e10 : Int} {qmag : Rat}
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag) :
    ((N : Rat) / (D : Rat)) * pow2 (sSub e10) = qmag * pow2 1074 := by
  have hs : sSub e10 = e10 + 1074 := by unfold sSub; omega
  rw [hs, pow2_add]
  rw [← Rat.mul_assoc, hq]


theorem qmag_pow2_bounds {wsN wsD : List Nat} {e10 E : Int} {qmag : Rat}
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hE : E = roundE0 wsN wsD + e10)
    (hq : ((bnVal wsN : Rat) / (bnVal wsD : Rat)) * pow2 e10 = qmag) :
    pow2 E ≤ qmag ∧ qmag < pow2 (E + 1) := by
  have hE0 := roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos
  have hp := pow2_pos e10
  have hEdef : E = roundE0 wsN wsD + e10 := hE
  constructor
  · have h1 := rat_mul_le_mul_right hp hE0.1
    rw [hq] at h1
    have h2 : pow2 (roundE0 wsN wsD) * pow2 e10 =
        pow2 (roundE0 wsN wsD + e10) := (pow2_add _ _).symm
    rwa [h2, ← hEdef] at h1
  · have h1 := (Rat.mul_lt_mul_right hp).mpr hE0.2
    rw [hq] at h1
    have h2 : pow2 (roundE0 wsN wsD + 1) * pow2 e10 =
        pow2 (roundE0 wsN wsD + e10 + 1) := by
      rw [← pow2_add]
      congr 1
      omega
    rw [h2] at h1
    have h3 : roundE0 wsN wsD + e10 + 1 = E + 1 := by omega
    rwa [h3] at h1

theorem bnRoundVal_le_succ (q r d sticky : Nat) :
    bnRoundVal q r d sticky ≤ q + 1 := by
  unfold bnRoundVal
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_succ q
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · exact Nat.le_succ q

theorem ratFloorParts_le_of_le {q : Rat} {k : Nat} (hq0 : 0 ≤ q)
    (hk : (k : Rat) ≤ q) : k ≤ (ratFloorParts q).1 := by
  let p := ratFloorParts q
  have hdec := rat_floor_decomp (q := q) hq0
  have hp1 : p.1 = Nat.div q.num.toNat q.den := rfl
  have hp2 : p.2.1 = Nat.mod q.num.toNat q.den := rfl
  have hp3 : p.2.2 = q.den := rfl
  have hdecomp : q = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have := hdec.1; rw [← hp1, ← hp2, ← hp3] at this; exact this
  have hfrac : (p.2.1 : Rat) / (p.2.2 : Rat) < 1 := by
    apply rat_frac_lt_one
    · rw [hp3]; exact q.den_pos
    · have := hdec.2; rw [← hp2, ← hp3] at this; exact this
  by_cases hlt : p.1 < k
  · exfalso
    have hle1 : p.1 + 1 ≤ k := by omega
    have hleR : ((p.1 : Nat) : Rat) + 1 ≤ (k : Rat) := by
      have hcast : ((p.1 + 1 : Nat) : Rat) = (p.1 : Rat) + 1 := by
        rw [rat_natCast_add]; rfl
      rw [← hcast]; exact rat_natCast_le hle1
    have hqlt : q < ((p.1 : Nat) : Rat) + 1 := by
      rw [hdecomp]
      exact (Rat.add_lt_add_left (c := (p.1 : Rat))).mpr hfrac
    exact (Rat.not_lt.mpr (Rat.le_trans hleR hk)) hqlt
  · change k ≤ p.1
    omega

theorem ratFloorParts_lt_of_lt {q : Rat} {k : Nat} (hq0 : 0 ≤ q)
    (hk : q < (k : Rat)) : (ratFloorParts q).1 < k := by
  let p := ratFloorParts q
  have hdec := rat_floor_decomp (q := q) hq0
  have hp1 : p.1 = Nat.div q.num.toNat q.den := rfl
  have hp2 : p.2.1 = Nat.mod q.num.toNat q.den := rfl
  have hp3 : p.2.2 = q.den := rfl
  have hdecomp : q = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have := hdec.1; rw [← hp1, ← hp2, ← hp3] at this; exact this
  have hfrac_nonneg : 0 ≤ (p.2.1 : Rat) / (p.2.2 : Rat) := by
    apply Rat.mul_nonneg (rat_natCast_nonneg _)
    have hdenpos : (0 : Rat) < (p.2.2 : Rat) := by
      rw [hp3]; exact rat_natCast_pos (Nat.ne_of_gt q.den_pos)
    exact Rat.le_of_lt (Rat.inv_pos.mpr hdenpos)
  have hp_le_q : (p.1 : Rat) ≤ q := by
    rw [hdecomp]
    have hh := (Rat.add_le_add_left (c := (p.1 : Rat))).mpr hfrac_nonneg
    rwa [Rat.add_zero] at hh
  have hp_lt : (p.1 : Rat) < (k : Rat) := rat_le_lt_trans hp_le_q hk
  exact rat_natCast_lt_iff.mpr hp_lt


theorem normalBitsNoSign_eq_b64 {E : Int} {q : Nat}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) :
    normalBitsNoSign E q = b64Bits ⟨false, (E + 1023).toNat, q % 2 ^ 52⟩ := by
  unfold normalBitsNoSign b64Bits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hlow : q % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hsum := Nat.two_pow_add_eq_or_of_lt (i := 52) (b := q % 2 ^ 52)
    (a := (E + 1023).toNat) hlow
  rw [Nat.mul_comm ((E + 1023).toNat) (2 ^ 52)]
  rw [← hsum]
  simp [Bool.false_eq_true]

def normalOut (E : Int) (m : Nat) : Option Binary64 :=
  if m = 2 ^ 53 then
    (if E + 1 > 1023 then none else some ⟨false, (E + 1 + 1023).toNat, 0⟩)
  else
    some ⟨false, (E + 1023).toNat, m % 2 ^ 52⟩

theorem normalAfterBits_eq_map {E : Int} {m : Nat}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) (hm : m ≤ 2 ^ 53) :
    normalAfterBits E m = (normalOut E m).map b64Bits := by
  unfold normalAfterBits normalOut
  by_cases hc : m = 2 ^ 53
  · rw [if_pos hc, if_pos hc]
    by_cases hov : E + 1 > 1023
    · simp [hov]
    · have hov' : ¬ E + 1 > 1023 := hov
      rw [if_neg hov', if_neg hov']
      have hhalf : (2 ^ 53) / 2 = 2 ^ 52 := by decide
      rw [hc, hhalf]
      have hE1lo : -1022 ≤ E + 1 := by omega
      have hE1hi : E + 1 ≤ 1023 := by omega
      have hbits := normalBitsNoSign_eq_b64 (E := E + 1) (q := 2 ^ 52) hE1lo hE1hi
      rw [hbits]
      have hmod : 2 ^ 52 % 2 ^ 52 = 0 := by decide
      rw [hmod]
      have hexp : (E + 1 + 1023).toNat = (E + 1 + 1023).toNat := rfl
      simp
  · rw [if_neg hc, if_neg hc]
    rw [normalBitsNoSign_eq_b64 hElo hEhi]
    rfl

def subOut (m : Nat) : Option Binary64 :=
  some (subnormalResult (if 2 ^ 52 ≤ m then 2 ^ 52 else m))

theorem subResult_eq_map {S : F64Sc} {e10 : Int} {N D sticky q : Nat}
    (hq : q = scaleQ N D (sSub e10) sticky) (hqle : q ≤ 2 ^ 52) :
    subResult S e10 N D sticky =
      (subOut q).map (fun x => finishBits S (b64Bits x)) := by
  subst hq
  unfold subResult subOut
  simp only [Option.map_some]
  by_cases h0 : scaleQ N D (sSub e10) sticky = 0
  · rw [if_pos h0, h0]
    unfold subnormalResult
    simp [finishBits, b64Bits]
  · rw [if_neg h0]
    have hclamp : (if 2 ^ 52 ≤ scaleQ N D (sSub e10) sticky then 2 ^ 52
        else scaleQ N D (sSub e10) sticky) = scaleQ N D (sSub e10) sticky := by
      by_cases hge : 2 ^ 52 ≤ scaleQ N D (sSub e10) sticky
      · have heq : scaleQ N D (sSub e10) sticky = 2 ^ 52 := by omega
        rw [if_pos hge, heq]
      · rw [if_neg hge]
    have hbits := subnormalBitsC_eq_b64 (scaleQ N D (sSub e10) sticky) hqle
    rw [if_neg h0] at hbits
    rw [hclamp] at hbits ⊢
    exact congrArg some (congrArg (finishBits S) hbits)

theorem scaleQ_norm_le {N D : Nat} {e10 E : Int} {qmag : Rat} {sticky : Nat}
    (hD : 0 < D) (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag)
    (hlo : pow2 E ≤ qmag) (hhi : qmag < pow2 (E + 1)) :
    scaleQ N D (sNorm E e10) sticky ≤ 2 ^ 53 := by
  let sh := sNorm E e10
  have hrat : ((N : Rat) / (D : Rat)) * pow2 sh = qmag * pow2 (52 - E) := by
    simpa [sh] using ratio_scale_norm_eq (N := N) (D := D) (e10 := e10) (E := E) hq
  have hpe : 0 < pow2 (52 - E : Int) := pow2_pos _
  have hle := rat_mul_le_mul_right hpe hlo
  have hlt := (Rat.mul_lt_mul_right hpe).mpr hhi
  have hpowEq1 : pow2 E * pow2 (52 - E : Int) = ((2 ^ 52 : Nat) : Rat) := by
    rw [← pow2_add]
    have hsum : E + (52 - E) = (52 : Int) := by omega
    rw [hsum]
    simpa using pow2_natCast_eq 52
  have hpowEq2 : pow2 (E + 1) * pow2 (52 - E : Int) = ((2 ^ 53 : Nat) : Rat) := by
    rw [← pow2_add]
    have hsum : E + 1 + (52 - E) = (53 : Int) := by omega
    rw [hsum]
    simpa using pow2_natCast_eq 53
  rw [hpowEq1] at hle
  rw [hpowEq2] at hlt
  rw [← hrat] at hle hlt
  have hq0 : 0 ≤ ((N : Rat) / (D : Rat)) * pow2 sh :=
    Rat.le_trans (rat_natCast_nonneg (2 ^ 52)) hle
  let p := ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)
  have hfp := floorParts_scale_eq (N := N) (D := D) (sh := sh) hD
  obtain ⟨hQ, hFrac, hYpos, hp2pos, hr, hrY⟩ := hfp
  have hp1ge : 2 ^ 52 ≤ p.1 := ratFloorParts_le_of_le hq0 hle
  have hp1lt : p.1 < 2 ^ 53 := ratFloorParts_lt_of_lt hq0 hlt
  have hb := bnRoundVal_le_succ p.1 p.2.1 p.2.2 sticky
  have hqle : bnRoundVal p.1 p.2.1 p.2.2 sticky ≤ 2 ^ 53 := by omega
  have hqlt64 : bnRoundVal p.1 p.2.1 p.2.2 sticky < 18446744073709551616 := by
    have hlt2 : (2 ^ 53 : Nat) < 18446744073709551616 := by decide
    omega
  have hsq := scaleQ_eq_bnRoundVal_parts (N := N) (D := D) (sh := sh)
    (sticky := sticky) hD
  -- hsq : scaleQ ... = bnRoundVal p... % 2^64
  show scaleQ N D sh sticky ≤ 2 ^ 53
  rw [hsq]
  have hmod : bnRoundVal p.1 p.2.1 p.2.2 sticky % 18446744073709551616 =
      bnRoundVal p.1 p.2.1 p.2.2 sticky := Nat.mod_eq_of_lt hqlt64
  rw [hmod]
  exact hqle

theorem scaleQ_sub_le {N D : Nat} {e10 E : Int} {qmag : Rat} {sticky : Nat}
    (hD : 0 < D) (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag)
    (hlo : pow2 E ≤ qmag) (hhi : qmag < pow2 (E + 1)) (hElt : E < -1022) :
    scaleQ N D (sSub e10) sticky ≤ 2 ^ 52 := by
  let sh := sSub e10
  have hrat : ((N : Rat) / (D : Rat)) * pow2 sh = qmag * pow2 1074 := by
    simpa [sh] using ratio_scale_sub_eq (N := N) (D := D) (e10 := e10) hq
  have hpem : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
  have hhi2 : qmag < pow2 (-1022 : Int) := rat_lt_le_trans hhi hpem
  have hpe : 0 < pow2 (1074 : Int) := pow2_pos _
  have hlt := (Rat.mul_lt_mul_right hpe).mpr hhi2
  have hpowEq : pow2 (-1022 : Int) * pow2 (1074 : Int) = ((2 ^ 52 : Nat) : Rat) := by
    rw [← pow2_add]
    have hsum : (-1022 : Int) + 1074 = (52 : Int) := by omega
    rw [hsum]
    simpa using pow2_natCast_eq 52
  rw [hpowEq] at hlt
  have hle0 : (0 : Rat) ≤ qmag * pow2 (1074 : Int) :=
    Rat.mul_nonneg (Rat.le_of_lt (rat_lt_le_trans (pow2_pos E) hlo)) (Rat.le_of_lt hpe)
  rw [← hrat] at hlt hle0
  let p := ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)
  have hfp := floorParts_scale_eq (N := N) (D := D) (sh := sh) hD
  obtain ⟨hQ, hFrac, hYpos, hp2pos, hr, hrY⟩ := hfp
  have hp1lt : p.1 < 2 ^ 52 := ratFloorParts_lt_of_lt hle0 hlt
  have hb := bnRoundVal_le_succ p.1 p.2.1 p.2.2 sticky
  have hqle : bnRoundVal p.1 p.2.1 p.2.2 sticky ≤ 2 ^ 52 := by omega
  have hqlt64 : bnRoundVal p.1 p.2.1 p.2.2 sticky < 18446744073709551616 := by
    have hlt2 : (2 ^ 52 : Nat) < 18446744073709551616 := by decide
    omega
  have hsq := scaleQ_eq_bnRoundVal_parts (N := N) (D := D) (sh := sh)
    (sticky := sticky) hD
  show scaleQ N D sh sticky ≤ 2 ^ 52
  rw [hsq]
  have hmod : bnRoundVal p.1 p.2.1 p.2.2 sticky % 18446744073709551616 =
      bnRoundVal p.1 p.2.1 p.2.2 sticky := Nat.mod_eq_of_lt hqlt64
  rw [hmod]
  exact hqle


theorem abs_exactValue_eq_decimal_false (n : NumberLexeme) :
    absRat n.exactValue = decimalValue false n.mantissa n.exp10 := by
  have hPpos : 0 < pow10 n.exp10 := pow10_pos n.exp10
  have hnonneg : 0 ≤ (n.mantissa : Rat) * pow10 n.exp10 :=
    Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt hPpos)
  unfold NumberLexeme.exactValue decimalValue
  cases n.neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
    exact absRat_of_nonneg hnonneg
  | true =>
    simp only [↓reduceIte]
    have hneg : (-1 : Rat) * (n.mantissa : Rat) * pow10 n.exp10 =
        -((n.mantissa : Rat) * pow10 n.exp10) := by
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul]
    rw [hneg, absRat_neg, absRat_of_nonneg hnonneg]
    simp [Bool.false_eq_true]

theorem roundLexemeBits_eq_abs_map {n : NumberLexeme} (hm : n.mantissa ≠ 0) :
    roundLexemeBits n =
      (roundAbsBinary64 (decimalValue false n.mantissa n.exp10)).map
        (fun x => b64Bits ⟨n.neg, x.exp, x.mant⟩) := by
  unfold roundLexemeBits roundLexemeSpec
  rw [if_neg hm]
  unfold roundToBinary64
  rw [abs_exactValue_eq_decimal_false]
  dsimp only
  cases h : roundAbsBinary64 (decimalValue false n.mantissa n.exp10) with
  | none => simp
  | some x =>
    dsimp only
    have hxs : x.sign = false := roundToBinary64_sign_false h
    by_cases hneg : n.exactValue < 0
    · have hnegt : n.neg = true := (exactValue_neg_iff hm).mp hneg
      rw [if_pos hneg]
      simp [h, hnegt]
    · have hnegf : n.neg = false := by
        by_cases ht : n.neg = true
        · exact False.elim (hneg ((exactValue_neg_iff hm).mpr ht))
        · cases hv : n.neg with
          | false => rfl
          | true => exact False.elim (ht hv)
      rw [if_neg hneg]
      simp only [Option.map_some]
      have hxeq : x = ⟨false, x.exp, x.mant⟩ := by
        cases x with
        | mk sx ex mx =>
          cases sx with
          | false => rfl
          | true => simp_all
      rw [hxeq]
      simp [hnegf]

theorem finishBits_b64 {S : F64Sc} {x : Binary64}
    (hfin : x.Finite) (hs : x.sign = false) :
    finishBits S (b64Bits x) = b64Bits ⟨S.neg ≠ 0, x.exp, x.mant⟩ := by
  unfold finishBits
  have hlt := b64Bits_false_lt_two63_general hfin hs
  by_cases hn : S.neg ≠ 0
  · rw [if_pos hn]
    have hor := or_sign63_eq_b64 (bits := b64Bits x) hlt
    rw [hor]
    cases x with | mk sx ex mx =>
    simp only at hs
    cases sx with
    | true => simp at hs
    | false =>
      have hn' : S.neg ≠ 0 := hn
      simp [b64Bits, Bool.false_eq_true, hn']
      rw [Nat.add_assoc]
  · rw [if_neg hn]
    have hz : S.neg = 0 := by omega
    rw [hz]
    simp [b64Bits, hs]


theorem pow2_1023_lt_roundThreshold : pow2 (1023 : Int) < roundThreshold := by
  rw [roundThreshold_eq_form]
  have h1 : pow2 (1023 : Int) = ((2 ^ 1023 : Nat) : Rat) := by
    simpa using pow2_natCast_eq 1023
  have h2 : pow2 (970 : Int) = ((2 ^ 970 : Nat) : Rat) := by
    simpa using pow2_natCast_eq 970
  rw [h1, h2, ← rat_natCast_mul]
  exact rat_natCast_lt (by decide : (2 : Nat) ^ 1023 < (2 ^ 54 - 1) * 2 ^ 970)

theorem roundAbsBinary64_none_of_ge {q : Rat} (hpos : 0 < q)
    (hthr : roundThreshold ≤ q) : roundAbsBinary64 q = none := by
  have hq0 : q ≠ 0 := rat_ne_zero_of_pos hpos
  unfold roundAbsBinary64
  rw [if_neg hq0, if_pos hthr]


theorem pow2_970_lt_roundThreshold : pow2 (970 : Int) < roundThreshold := by
  rw [roundThreshold_eq_form]
  have h : pow2 (970 : Int) = ((2 ^ 970 : Nat) : Rat) := by
    simpa using pow2_natCast_eq 970
  rw [h, ← rat_natCast_mul]
  exact rat_natCast_lt (by decide : (2 : Nat) ^ 970 < (2 ^ 54 - 1) * 2 ^ 970)

theorem pow2_neg1022_lt_roundThreshold : pow2 (-1022 : Int) < roundThreshold := by
  have h1 : pow2 (-1022 : Int) ≤ pow2 (970 : Int) := pow2_mono (by decide)
  exact rat_le_lt_trans h1 pow2_970_lt_roundThreshold

theorem binadeIndex_lt_neg1022_of_lt {q : Rat} {E : Int}
    (hlt : q < pow2 (E + 1)) (hE : E < -1022) :
    binadeIndex q < -1022 := by
  by_cases hA : pow2 (-1075 : Int) ≤ q
  · by_cases hle : binadeIndex q ≤ E
    · omega
    · exfalso
      have hltE : E + 1 ≤ binadeIndex q := by omega
      have hmono := pow2_mono (a := E + 1) (b := binadeIndex q) hltE
      have hlow := binadeIndex_lower hA
      exact (Rat.not_le.mpr hlt) (Rat.le_trans hmono hlow)
  · have hnot : ¬ pow2 (-1075 : Int) ≤ q := hA
    unfold binadeIndex
    simp [hnot, hE]


theorem normalOut_eq_roundAbs {qmag : Rat} {E : Int}
    (hlo : pow2 E ≤ qmag) (hhi : qmag < pow2 (E + 1))
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) (hthr : qmag < roundThreshold) :
    let p := ratFloorParts (qmag * pow2 (52 - E))
    normalOut E (roundQuotRem p.1 p.2.1 p.2.2) = roundAbsBinary64 qmag := by
  intro p
  have hqpos : 0 < qmag := rat_lt_le_trans (pow2_pos E) hlo
  have hqne : qmag ≠ 0 := rat_ne_zero_of_pos hqpos
  have hnotthr : ¬ roundThreshold ≤ qmag := Rat.not_le.mpr hthr
  have hbin := binadeIndex_eq_of_pow_bounds (by omega) hEhi hthr hlo hhi
  have hbinEq : binadeIndex qmag = E := hbin
  have hge : -1022 ≤ binadeIndex qmag := by rw [hbinEq]; exact hElo
  unfold normalOut roundAbsBinary64
  dsimp only
  rw [if_neg hqne, if_neg hnotthr, if_pos hge, hbinEq]

theorem subOut_eq_roundAbs {qmag : Rat} {E : Int}
    (hlo : pow2 E ≤ qmag) (hhi : qmag < pow2 (E + 1)) (hElt : E < -1022) :
    let p := ratFloorParts (qmag * pow2 (1074 : Int))
    subOut (roundQuotRem p.1 p.2.1 p.2.2) = roundAbsBinary64 qmag := by
  intro p
  have hqpos : 0 < qmag := rat_lt_le_trans (pow2_pos E) hlo
  have hqne : qmag ≠ 0 := rat_ne_zero_of_pos hqpos
  have hthr : qmag < roundThreshold := by
    have hpe : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
    exact rat_lt_le_trans hhi (Rat.le_trans hpe (Rat.le_of_lt pow2_neg1022_lt_roundThreshold))
  have hnotthr : ¬ roundThreshold ≤ qmag := Rat.not_le.mpr hthr
  have hbinlt := binadeIndex_lt_neg1022_of_lt (q := qmag) (E := E) hhi hElt
  have hnotge : ¬ (-1022 : Int) ≤ binadeIndex qmag := by omega
  have hmle : roundQuotRem p.1 p.2.1 p.2.2 ≤ 2 ^ 52 := by
    have hlt : qmag * pow2 (1074 : Int) < ((2 ^ 52 : Nat) : Rat) := by
      have hpe : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
      have h1 : qmag < pow2 (-1022 : Int) := rat_lt_le_trans hhi hpe
      have hpos := pow2_pos (1074 : Int)
      have h2 := (Rat.mul_lt_mul_right hpos).mpr h1
      have hpow : pow2 (-1022 : Int) * pow2 (1074 : Int) = ((2 ^ 52 : Nat) : Rat) := by
        rw [← pow2_add]
        have hs : (-1022 : Int) + 1074 = (52 : Int) := by omega
        rw [hs]
        simpa using pow2_natCast_eq 52
      rwa [hpow] at h2
    have hq0 : 0 ≤ qmag * pow2 (1074 : Int) :=
      Rat.mul_nonneg (Rat.le_of_lt hqpos) (Rat.le_of_lt (pow2_pos _))
    have hp1lt : p.1 < 2 ^ 52 := ratFloorParts_lt_of_lt hq0 hlt
    have hle := roundQuotRem_le p.1 p.2.1 p.2.2
    omega
  unfold subOut roundAbsBinary64
  dsimp only
  rw [if_neg hqne, if_neg hnotthr, if_neg hnotge]
  have hclamp : (if 2 ^ 52 ≤ roundQuotRem p.1 p.2.1 p.2.2 then 2 ^ 52
      else roundQuotRem p.1 p.2.1 p.2.2) = roundQuotRem p.1 p.2.1 p.2.2 := by
    by_cases hge : 2 ^ 52 ≤ roundQuotRem p.1 p.2.1 p.2.2
    · have heq : roundQuotRem p.1 p.2.1 p.2.2 = 2 ^ 52 := by omega
      rw [if_pos hge, heq]
    · rw [if_neg hge]
  rw [hclamp]
  dsimp only [p] at hclamp ⊢
  unfold subnormalResult
  by_cases h0 : roundQuotRem (ratFloorParts (qmag * pow2 (1074 : Int))).1 (ratFloorParts (qmag * pow2 (1074 : Int))).2.1 (ratFloorParts (qmag * pow2 (1074 : Int))).2.2 = 0
  · simp [h0]
  · by_cases h52 : roundQuotRem (ratFloorParts (qmag * pow2 (1074 : Int))).1 (ratFloorParts (qmag * pow2 (1074 : Int))).2.1 (ratFloorParts (qmag * pow2 (1074 : Int))).2.2 = 2 ^ 52
    · simp [h0, h52]
    · simp [h0, h52]

theorem scaleQ_zero_eq_roundQuotRem {N D : Nat} {sh : Int} (hD : 0 < D)
    (hlt : roundQuotRem (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).1
      (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).2.1
      (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).2.2 < 18446744073709551616) :
    scaleQ N D sh 0 =
      roundQuotRem (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).1
        (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).2.1
        (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)).2.2 := by
  let p := ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh)
  have hsq := scaleQ_eq_bnRoundVal_parts (N := N) (D := D) (sh := sh)
    (sticky := 0) hD
  rw [hsq]
  rw [bnRoundVal_sticky_zero_eq_roundQuotRem]
  exact Nat.mod_eq_of_lt hlt


theorem nat_le_of_rat_le {a b : Nat} (h : (a : Rat) ≤ (b : Rat)) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hgt : b < a := by omega
    exact absurd h (Rat.not_le.mpr (rat_natCast_lt hgt))

theorem frac_ge_half_imp {R D : Nat} (hD : 0 < D)
    (hfrac : halfP ≤ (R : Rat) / (D : Rat)) : D ≤ 2 * R := by
  have hDne : (D : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pos_iff_ne_zero.mp hD)
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have hmul := rat_mul_le_mul_right hDpos hfrac
  rw [Rat.div_mul_cancel hDne] at hmul
  have h2pos : (0 : Rat) < 2 := by decide
  have hmul2 := rat_mul_le_mul_right h2pos hmul
  have hleft : halfP * (D : Rat) * 2 = (D : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_comm (D : Rat) 2, ← Rat.mul_assoc,
      halfP_mul_two, Rat.one_mul]
  rw [hleft] at hmul2
  have hR2 : (R : Rat) * 2 = ((2 * R : Nat) : Rat) := by
    rw [Rat.mul_comm (R : Rat) 2, rat_natCast_mul]
    rfl
  rw [hR2] at hmul2
  exact nat_le_of_rat_le hmul2

theorem threshold_scale_neg971 :
    roundThreshold * pow2 (-971 : Int) =
      ((2 ^ 53 - 1 : Nat) : Rat) + halfP := by
  rw [roundThreshold_eq_form]
  have h970 : pow2 (970 : Int) * pow2 (-971 : Int) = halfP := by
    rw [← pow2_add]
    have hsum : (970 : Int) + (-971 : Int) = (-1 : Int) := by omega
    rw [hsum]
    rfl
  calc (((2 ^ 54 - 1 : Nat) : Rat) * pow2 (970 : Int)) * pow2 (-971 : Int)
      = ((2 ^ 54 - 1 : Nat) : Rat) * (pow2 (970 : Int) * pow2 (-971 : Int)) := by
        rw [Rat.mul_assoc]
    _ = ((2 ^ 54 - 1 : Nat) : Rat) * halfP := by rw [h970]
    _ = ((2 ^ 53 - 1 : Nat) : Rat) + halfP := by
      have hnat : (2 ^ 54 - 1 : Nat) = (2 ^ 53 - 1) * 2 + 1 := by decide
      have h2cast : ((2 : Nat) : Rat) = (2 : Rat) := rfl
      have h1cast : ((1 : Nat) : Rat) = (1 : Rat) := rfl
      rw [hnat, rat_natCast_add, rat_natCast_mul, h2cast, h1cast]
      rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc]
      have h2 : (2 : Rat) * halfP = 1 := two_mul_halfP
      rw [h2, Rat.mul_one]

theorem normalOut_eq_none_of_threshold {qmag : Rat} {E : Int}
    (hlo : pow2 E ≤ qmag) (hhi : qmag < pow2 (E + 1))
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hthr : roundThreshold ≤ qmag) :
    let p := ratFloorParts (qmag * pow2 (52 - E))
    normalOut E (roundQuotRem p.1 p.2.1 p.2.2) = none := by
  intro p
  have hEeq : E = 1023 := by
    have hlt : pow2 (1023 : Int) < qmag :=
      rat_lt_le_trans pow2_1023_lt_roundThreshold hthr
    by_cases hle : E + 1 ≤ 1023
    · exfalso
      have hm := pow2_mono (a := E + 1) (b := (1023 : Int)) hle
      exact (Rat.not_lt.mpr (Rat.le_trans hm (Rat.le_of_lt hlt))) hhi
    · omega
  have hscaled_lt : qmag * pow2 (52 - E) < ((2 ^ 53 : Nat) : Rat) := by
    have hp := pow2_pos (52 - E : Int)
    have h1 := (Rat.mul_lt_mul_right hp).mpr hhi
    have hpow : pow2 (E + 1) * pow2 (52 - E : Int) = ((2 ^ 53 : Nat) : Rat) := by
      rw [← pow2_add]
      have hs : E + 1 + (52 - E) = (53 : Int) := by omega
      rw [hs]
      simpa using pow2_natCast_eq 53
    rwa [hpow] at h1
  have hscaled_ge : ((2 ^ 53 - 1 : Nat) : Rat) + halfP ≤ qmag * pow2 (52 - E) := by
    have h := rat_mul_le_mul_right (pow2_pos (52 - E : Int)) hthr
    have hthrS : roundThreshold * pow2 (52 - E : Int) =
        roundThreshold * pow2 (-971 : Int) := by
      rw [hEeq]
      congr 1
    rw [hthrS, threshold_scale_neg971] at h
    exact h
  have hqpos : 0 < qmag := rat_lt_le_trans (pow2_pos E) hlo
  have hq0 : 0 ≤ qmag * pow2 (52 - E) :=
    Rat.mul_nonneg (Rat.le_of_lt hqpos) (Rat.le_of_lt (pow2_pos _))
  have hp1lt : p.1 < 2 ^ 53 := ratFloorParts_lt_of_lt hq0 hscaled_lt
  have hdec := rat_floor_decomp (q := qmag * pow2 (52 - E)) hq0
  have hp1eq : p.1 = Nat.div (qmag * pow2 (52 - E)).num.toNat (qmag * pow2 (52 - E)).den := rfl
  have hp2eq : p.2.1 = Nat.mod (qmag * pow2 (52 - E)).num.toNat (qmag * pow2 (52 - E)).den := rfl
  have hp3eq : p.2.2 = (qmag * pow2 (52 - E)).den := rfl
  have hdecomp : qmag * pow2 (52 - E) = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have := hdec.1; rw [← hp1eq, ← hp2eq, ← hp3eq] at this; exact this
  have hp2pos : 0 < p.2.2 := by rw [hp3eq]; exact (qmag * pow2 (52 - E)).den_pos
  have hfrac_lt1 : (p.2.1 : Rat) / (p.2.2 : Rat) < 1 := by
    apply rat_frac_lt_one hp2pos
    have := hdec.2; rw [← hp2eq, ← hp3eq] at this; exact this
  have hp1ge : 2 ^ 53 - 1 ≤ p.1 := by
    by_cases h : 2 ^ 53 - 1 ≤ p.1
    · exact h
    · exfalso
      have hle1 : p.1 + 1 ≤ 2 ^ 53 - 1 := by omega
      have hSlt : qmag * pow2 (52 - E) < (p.1 : Rat) + 1 := by
        rw [hdecomp]
        exact (Rat.add_lt_add_left (c := (p.1 : Rat))).mpr hfrac_lt1
      have hleR : (p.1 : Rat) + 1 ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by
        have hcast : ((p.1 + 1 : Nat) : Rat) = (p.1 : Rat) + 1 := by
          rw [rat_natCast_add]; rfl
        rw [← hcast]
        exact rat_natCast_le hle1
      have hltQ : qmag * pow2 (52 - E) < ((2 ^ 53 - 1 : Nat) : Rat) :=
        rat_lt_le_trans hSlt hleR
      have hltge : ((2 ^ 53 - 1 : Nat) : Rat) <
          ((2 ^ 53 - 1 : Nat) : Rat) + halfP := by
        have hhalfpos : 0 < halfP := halfP_pos
        have hh := (Rat.add_lt_add_left (c := ((2 ^ 53 - 1 : Nat) : Rat))).mpr hhalfpos
        rwa [Rat.add_zero] at hh
      exact (Rat.not_lt.mpr hscaled_ge) (rat_lt_trans hltQ hltge)
  have hp1eq53 : p.1 = 2 ^ 53 - 1 := by omega
  have hfrac_ge_half : halfP ≤ (p.2.1 : Rat) / (p.2.2 : Rat) := by
    have h := hscaled_ge
    rw [hdecomp, hp1eq53] at h
    exact (Rat.add_le_add_left (c := ((2 ^ 53 - 1 : Nat) : Rat))).mp h
  have hround : roundQuotRem p.1 p.2.1 p.2.2 = 2 ^ 53 := by
    have hDle := frac_ge_half_imp hp2pos hfrac_ge_half
    have hnotlt : ¬ 2 * p.2.1 < p.2.2 := by omega
    unfold roundQuotRem
    rw [if_neg hnotlt]
    have hodd : p.1 % 2 = 1 := by rw [hp1eq53]
    by_cases hgt : p.2.2 < 2 * p.2.1
    · have hsum : p.1 + 1 = 2 ^ 53 := by omega
      rw [if_pos hgt, hsum]
    · rw [if_neg hgt]
      have hnot0 : ¬ p.1 % 2 = 0 := by omega
      rw [if_neg hnot0, hp1eq53]
  unfold normalOut
  rw [hround]
  have hov : E + 1 > 1023 := by omega
  rw [if_pos rfl, if_pos hov]



theorem normalResult_eq_opt {S : F64Sc} {E e10 : Int} {N D sticky : Nat}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hqle : scaleQ N D (sNorm E e10) sticky ≤ 2 ^ 53) :
    normalResult S E e10 N D sticky =
      (normalOut E (scaleQ N D (sNorm E e10) sticky)).map
        (fun x => finishBits S (b64Bits x)) := by
  unfold normalResult
  have hbits := normalAfterBits_eq_map (E := E)
    (m := scaleQ N D (sNorm E e10) sticky) hElo hEhi hqle
  dsimp only
  rw [hbits]
  cases normalOut E (scaleQ N D (sNorm E e10) sticky) with
  | none => rfl
  | some x => rfl

theorem postExpResult_mag_zero {S : F64Sc} {E e10 : Int} {N D : Nat} {qmag : Rat}
    (hDpos : 0 < D)
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag)
    (hpow : pow2 E ≤ qmag ∧ qmag < pow2 (E + 1)) :
    postExpResult S E e10 N D 0 =
      (match roundAbsBinary64 qmag with
       | none => none
       | some x => some (finishBits S (b64Bits x))) := by
  have hqpos : 0 < qmag := rat_lt_le_trans (pow2_pos E) hpow.1
  unfold postExpResult
  by_cases hovE : E > 1023
  · rw [if_pos hovE]
    have hthr : roundThreshold ≤ qmag := by
      have hmono : pow2 (1024 : Int) ≤ pow2 E := pow2_mono (by omega)
      have hlt : roundThreshold < pow2 (1024 : Int) := roundThreshold_lt_pow1024
      exact Rat.le_of_lt (rat_lt_le_trans hlt (Rat.le_trans hmono hpow.1))
    rw [roundAbsBinary64_none_of_ge hqpos hthr]
  · rw [if_neg hovE]
    by_cases hEge : -1022 ≤ E
    · rw [if_pos hEge]
      have hEhi : E ≤ 1023 := by omega
      have hqleN : scaleQ N D (sNorm E e10) 0 ≤ 2 ^ 53 :=
        scaleQ_norm_le hDpos hq hpow.1 hpow.2
      have hNF := normalResult_eq_opt (S := S) (E := E) (e10 := e10)
        (N := N) (D := D) (sticky := 0) hEge hEhi hqleN
      let pN := ratFloorParts (qmag * pow2 (52 - E))
      let qN := scaleQ N D (sNorm E e10) 0
      have hratN : ((N : Rat) / (D : Rat)) * pow2 (sNorm E e10) = qmag * pow2 (52 - E) :=
        ratio_scale_norm_eq hq
      have hpfEq : ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sNorm E e10)) = pN := by
        unfold pN; rw [hratN]
      have hq0 : 0 ≤ qmag * pow2 (52 - E) :=
        Rat.mul_nonneg (Rat.le_of_lt hqpos) (Rat.le_of_lt (pow2_pos _))
      have hscaledLt : qmag * pow2 (52 - E) < ((2 ^ 53 : Nat) : Rat) := by
        have hp := pow2_pos (52 - E : Int)
        have h1 := (Rat.mul_lt_mul_right hp).mpr hpow.2
        have hpowEq : pow2 (E + 1) * pow2 (52 - E : Int) = ((2 ^ 53 : Nat) : Rat) := by
          rw [← pow2_add]
          have hs : E + 1 + (52 - E) = (53 : Int) := by omega
          rw [hs]
          simpa using pow2_natCast_eq 53
        rwa [hpowEq] at h1
      have hpNlt : pN.1 < 2 ^ 53 := ratFloorParts_lt_of_lt hq0 hscaledLt
      have hroundNlt : roundQuotRem pN.1 pN.2.1 pN.2.2 < 18446744073709551616 := by
        have hle := roundQuotRem_le pN.1 pN.2.1 pN.2.2
        have hbig : (2 ^ 53 : Nat) < 18446744073709551616 := by decide
        omega
      have hqNeq : scaleQ N D (sNorm E e10) 0 = roundQuotRem pN.1 pN.2.1 pN.2.2 := by
        have hlt' : roundQuotRem (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sNorm E e10))).1
            (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sNorm E e10))).2.1
            (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sNorm E e10))).2.2 <
            18446744073709551616 := by
          rw [hpfEq]; exact hroundNlt
        have h := scaleQ_zero_eq_roundQuotRem (N := N) (D := D) (sh := sNorm E e10)
          hDpos hlt'
        simpa [pN, hpfEq] using h
      rw [hNF, hqNeq]
      by_cases hthr : roundThreshold ≤ qmag
      · have hNo := normalOut_eq_none_of_threshold (qmag := qmag) (E := E)
          hpow.1 hpow.2 hEge hEhi hthr
        have hAbsNone := roundAbsBinary64_none_of_ge hqpos hthr
        simp [pN] at hNo
        rw [hNo, hAbsNone]
        rfl
      · have hqlt : qmag < roundThreshold := Rat.not_le.mp hthr
        have hNormEq := normalOut_eq_roundAbs (qmag := qmag) (E := E)
          hpow.1 hpow.2 hEge hEhi hqlt
        simp [pN] at hNormEq
        rw [hNormEq]
        cases roundAbsBinary64 qmag with
        | none => rfl
        | some x => rfl
    · rw [if_neg hEge]
      have hElt : E < -1022 := by omega
      have hqSle : scaleQ N D (sSub e10) 0 ≤ 2 ^ 52 :=
        scaleQ_sub_le hDpos hq hpow.1 hpow.2 hElt
      have hSF := subResult_eq_map (S := S) (e10 := e10) (N := N) (D := D)
        (sticky := 0) (q := scaleQ N D (sSub e10) 0) rfl hqSle
      let pS := ratFloorParts (qmag * pow2 (1074 : Int))
      let qS := scaleQ N D (sSub e10) 0
      have hratS : ((N : Rat) / (D : Rat)) * pow2 (sSub e10) = qmag * pow2 1074 :=
        ratio_scale_sub_eq hq
      have hpfS : ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sSub e10)) = pS := by
        unfold pS; rw [hratS]
      have hscaledLt : qmag * pow2 1074 < ((2 ^ 52 : Nat) : Rat) := by
        have hpe : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
        have h1 : qmag < pow2 (-1022 : Int) := rat_lt_le_trans hpow.2 hpe
        have hp := pow2_pos (1074 : Int)
        have h2 := (Rat.mul_lt_mul_right hp).mpr h1
        have hpowEq : pow2 (-1022 : Int) * pow2 (1074 : Int) = ((2 ^ 52 : Nat) : Rat) := by
          rw [← pow2_add]
          have hs : (-1022 : Int) + 1074 = (52 : Int) := by omega
          rw [hs]
          simpa using pow2_natCast_eq 52
        rwa [hpowEq] at h2
      have hq0S : 0 ≤ qmag * pow2 1074 :=
        Rat.mul_nonneg (Rat.le_of_lt hqpos) (Rat.le_of_lt (pow2_pos _))
      have hpSlt : pS.1 < 2 ^ 52 := ratFloorParts_lt_of_lt hq0S hscaledLt
      have hroundSlt : roundQuotRem pS.1 pS.2.1 pS.2.2 < 18446744073709551616 := by
        have hle := roundQuotRem_le pS.1 pS.2.1 pS.2.2
        have hbig : (2 ^ 52 : Nat) < 18446744073709551616 := by decide
        omega
      have hqSeq : scaleQ N D (sSub e10) 0 = roundQuotRem pS.1 pS.2.1 pS.2.2 := by
        have hlt' : roundQuotRem (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sSub e10))).1
            (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sSub e10))).2.1
            (ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sSub e10))).2.2 <
            18446744073709551616 := by
          rw [hpfS]; exact hroundSlt
        have h := scaleQ_zero_eq_roundQuotRem (N := N) (D := D) (sh := sSub e10)
          hDpos hlt'
        simpa [pS, hpfS] using h
      rw [hSF, hqSeq]
      have hSubEq := subOut_eq_roundAbs (qmag := qmag) (E := E)
        hpow.1 hpow.2 hElt
      simp [pS] at hSubEq
      rw [hSubEq]
      cases roundAbsBinary64 qmag with
      | none => rfl
      | some x => rfl


theorem rat_div_two_eq_mul_half (a : Rat) : a / 2 = a * halfP := by
  rw [halfP_eq, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem rat_two_mul (x : Rat) : (2 : Rat) * x = x + x := by
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl,
    show (2 : Nat) = 1 + 1 from rfl, rat_natCast_add, Rat.add_mul]
  have h1 : ((1 : Nat) : Rat) = (1 : Rat) := rfl
  rw [h1, Rat.one_mul]

theorem rat_two_mul_half (x : Rat) : ((2 : Rat) * x) * halfP = x := by
  calc
    ((2 : Rat) * x) * halfP = 2 * (x * halfP) := Rat.mul_assoc _ _ _
    _ = (x * halfP) * 2 := Rat.mul_comm _ _
    _ = x * (halfP * 2) := Rat.mul_assoc _ _ _
    _ = x := by rw [halfP_mul_two, Rat.mul_one]

theorem rat_add_halfP_grid (P : Rat) : (P + P) * halfP = P := by
  rw [← rat_two_mul P]
  exact rat_two_mul_half P

theorem rat_mid_succ_grid (m : Nat) (P : Rat) :
    ((((m : Nat) : Rat) * P) + (((m + 1 : Nat) : Rat) * P)) / 2 =
      ((m : Nat) : Rat) * P + halfP * P := by
  have hsucc : (((m + 1 : Nat) : Rat) * P) =
      ((m : Nat) : Rat) * P + P := by
    rw [rat_natCast_add, Rat.add_mul]
    have h1 : ((1 : Nat) : Rat) = (1 : Rat) := rfl
    rw [h1, Rat.one_mul]
  rw [rat_div_two_eq_mul_half, hsucc, ← Rat.add_assoc,
    ← rat_two_mul (((m : Nat) : Rat) * P), Rat.add_mul, rat_two_mul_half]
  rw [Rat.mul_comm P halfP]

theorem rat_mid_succ2_grid (m : Nat) (P : Rat) :
    ((((m : Nat) : Rat) * P) + (((m + 2 : Nat) : Rat) * P)) / 2 =
      ((m : Nat) : Rat) * P + P := by
  have hsucc2 : (((m + 2 : Nat) : Rat) * P) =
      ((m : Nat) : Rat) * P + (P + P) := by
    have hm2 : ((m + 2 : Nat) : Rat) =
        (((m : Nat) : Rat) + (1 : Rat)) + (1 : Rat) := by
      have hnat : m + 2 = (m + 1) + 1 := by omega
      rw [hnat, rat_natCast_add, rat_natCast_add]
      have h1 : ((1 : Nat) : Rat) = (1 : Rat) := rfl
      rw [h1]
    rw [hm2, Rat.add_mul, Rat.add_mul]
    have h1 : ((1 : Rat)) * P = P := Rat.one_mul P
    rw [h1, Rat.add_assoc]
  rw [rat_div_two_eq_mul_half, hsucc2, ← Rat.add_assoc,
    ← rat_two_mul (((m : Nat) : Rat) * P), Rat.add_mul, rat_two_mul_half,
    rat_add_halfP_grid]

theorem frac_lt_half_of_two_mul_lt {R D : Nat} (hD : 0 < D)
    (h : 2 * R < D) : (R : Rat) / (D : Rat) < halfP := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have h2Rrat : ((2 * R : Nat) : Rat) < (D : Rat) := rat_natCast_lt h
  have hcast : ((2 * R : Nat) : Rat) = (2 : Rat) * (R : Rat) := by
    rw [rat_natCast_mul]
    rfl
  rw [hcast] at h2Rrat
  have hprod : (R : Rat) * 2 < (D : Rat) := by
    rw [Rat.mul_comm (2 : Rat) (R : Rat)] at h2Rrat
    exact h2Rrat
  have hm := (Rat.mul_lt_mul_right halfP_pos).mpr hprod
  have hL : ((R : Rat) * 2) * halfP = (R : Rat) := by
    calc
      ((R : Rat) * 2) * halfP = (R : Rat) * (2 * halfP) := Rat.mul_assoc _ _ _
      _ = (R : Rat) * (halfP * 2) := by rw [Rat.mul_comm (2 : Rat) halfP]
      _ = (R : Rat) * 1 := by rw [halfP_mul_two]
      _ = (R : Rat) := Rat.mul_one _
  have hR : (D : Rat) * halfP = halfP * (D : Rat) := Rat.mul_comm _ _
  rw [hL, hR] at hm
  exact (Rat.div_lt_iff hDpos).mpr hm

theorem floor_roundSticky_lt_half {S : Rat} (hS : 0 ≤ S) :
    let p := ratFloorParts S
    S < (bnRoundVal p.1 p.2.1 p.2.2 1 : Rat) + halfP := by
  intro p
  have hdec := rat_floor_decomp hS
  obtain ⟨hdecomp, hrlt⟩ := hdec
  have hDpos : 0 < p.2.2 := by
    show 0 < S.den
    exact S.den_pos
  have hne : (1 : Nat) ≠ 0 := by decide
  have hval := bnRoundVal_sticky_ne p.1 p.2.1 p.2.2 1 hne
  by_cases h2 : 2 * p.2.1 < p.2.2
  · have hm : bnRoundVal p.1 p.2.1 p.2.2 1 = p.1 := by
      rw [hval, if_pos h2]
    have hfrac : (p.2.1 : Rat) / (p.2.2 : Rat) < halfP :=
      frac_lt_half_of_two_mul_lt hDpos h2
    rw [hdecomp, hm]
    exact (Rat.add_lt_add_left (c := (p.1 : Rat))).mpr hfrac
  · have hm : bnRoundVal p.1 p.2.1 p.2.2 1 = p.1 + 1 := by
      rw [hval, if_neg h2]
    have hfrac1 : (p.2.1 : Rat) / (p.2.2 : Rat) < 1 := by
      rw [Rat.div_lt_iff (rat_natCast_pos (Nat.ne_of_gt hDpos))]
      have h1 : (1 : Rat) * (p.2.2 : Rat) = (p.2.2 : Rat) := Rat.one_mul _
      rw [h1]
      exact rat_natCast_lt hrlt
    have h1lt : (1 : Rat) < 1 + halfP := by
      have := (Rat.add_lt_add_left (a := (0 : Rat)) (b := halfP) (c := 1)).mpr halfP_pos
      rw [Rat.add_zero] at this
      exact this
    have hfrac2 : (p.2.1 : Rat) / (p.2.2 : Rat) < 1 + halfP :=
      rat_lt_trans hfrac1 h1lt
    rw [hdecomp, hm, rat_natCast_add]
    have h1c : ((1 : Nat) : Rat) = (1 : Rat) := rfl
    rw [h1c, Rat.add_assoc]
    exact (Rat.add_lt_add_left (c := (p.1 : Rat))).mpr hfrac2


theorem two52_add_mod_eq {m : Nat} (hlo : 2 ^ 52 ≤ m) (hhi : m < 2 ^ 53) :
    2 ^ 52 + m % 2 ^ 52 = m := by
  have hlt : m - 2 ^ 52 < 2 ^ 52 := by omega
  have hm : m = 2 ^ 52 + (m - 2 ^ 52) := by omega
  have hmod : (2 ^ 52 + (m - 2 ^ 52)) % 2 ^ 52 = m - 2 ^ 52 := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  rw [hm, hmod]

theorem normalOut_basic {E : Int} {m : Nat} {x : Binary64}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) (hm52 : 2 ^ 52 ≤ m)
    (hmle : m ≤ 2 ^ 53) (hx : normalOut E m = some x) :
    x.Finite ∧ x.sign = false ∧
      (m = 2 ^ 53 → E ≤ 1022 ∧ x.exp = (E + 1 + 1023).toNat ∧ x.mant = 0) ∧
      (m ≠ 2 ^ 53 → x.exp = (E + 1023).toNat ∧ x.mant = m % 2 ^ 52) := by
  unfold normalOut at hx
  by_cases hc : m = 2 ^ 53
  · rw [if_pos hc] at hx
    by_cases hov : E + 1 > 1023
    · rw [if_pos hov] at hx
      exact absurd hx (by simp)
    · rw [if_neg hov] at hx
      cases hx
      have hEle : E ≤ 1022 := by omega
      have hexpN : ((E + 1 + 1023).toNat : Int) = E + 1 + 1023 := by
        exact Int.toNat_of_nonneg (by omega)
      have hexpLt : (E + 1 + 1023).toNat < 2047 := by omega
      have hm0 : (0 : Nat) < 2 ^ 52 := by decide
      have hfin : (⟨false, (E + 1 + 1023).toNat, 0⟩ : Binary64).Finite :=
        ⟨hexpLt, hm0⟩
      refine ⟨hfin, rfl, ?_, ?_⟩
      · intro _; exact ⟨hEle, rfl, rfl⟩
      · intro h; exact absurd hc h
  · rw [if_neg hc] at hx
    cases hx
    have hm_lt : m < 2 ^ 53 := by omega
    have hm_ge : 2 ^ 52 ≤ m := hm52
    have hexpN : ((E + 1023).toNat : Int) = E + 1023 := by
      exact Int.toNat_of_nonneg (by omega)
    have hexpLt : (E + 1023).toNat < 2047 := by omega
    have hexpPos : 0 < (E + 1023).toNat := by omega
    have hmodlt : m % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hfin : (⟨false, (E + 1023).toNat, m % 2 ^ 52⟩ : Binary64).Finite :=
      ⟨hexpLt, hmodlt⟩
    refine ⟨hfin, rfl, ?_, ?_⟩
    · intro h; exact absurd h hc
    · intro _; exact ⟨rfl, rfl⟩


theorem normalOut_toRat {E : Int} {m : Nat} {x : Binary64}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) (hm52 : 2 ^ 52 ≤ m)
    (hmle : m ≤ 2 ^ 53) (hx : normalOut E m = some x) :
    x.toRat = (m : Rat) * pow2 (E - 52) := by
  unfold normalOut at hx
  by_cases hc : m = 2 ^ 53
  · rw [if_pos hc] at hx
    by_cases hov : E + 1 > 1023
    · rw [if_pos hov] at hx
      exact absurd hx (by simp)
    · rw [if_neg hov] at hx
      cases hx
      have hEfieldPos : 1 ≤ (E + 1 + 1023).toNat := by omega
      rw [normal_toRat (E + 1 + 1023).toNat 0 hEfieldPos]
      have hnat0 : (2 ^ 52 + 0 : Nat) = 2 ^ 52 := by omega
      have hexpcast : (((E + 1 + 1023).toNat : Nat) : Int) - 1075 = E - 51 := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      rw [hnat0, hexpcast, hc]
      have hpow : pow2 (E - 51) = 2 * pow2 (E - 52) := by
        have hs : E - 51 = ((E - 52) + 1) := by omega
        rw [hs, pow2_add, pow2_one']
        exact Rat.mul_comm _ _
      rw [hpow]
      have h53 : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
        have hn : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by decide
        rw [hn, rat_natCast_mul]
        have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
        rw [h2]
      rw [h53, Rat.mul_assoc]
  · rw [if_neg hc] at hx
    cases hx
    have hm_lt : m < 2 ^ 53 := by omega
    have hexpPos : 1 ≤ (E + 1023).toNat := by omega
    rw [normal_toRat (E + 1023).toNat (m % 2 ^ 52) hexpPos]
    have hexpcast : (((E + 1023).toNat : Nat) : Int) - 1075 = E - 52 := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hsum : ((2 ^ 52 + m % 2 ^ 52 : Nat) : Rat) = (m : Rat) := by
      have hnat := two52_add_mod_eq hm52 hm_lt
      rw [hnat]
    rw [hexpcast, hsum]

theorem subOut_basic {m : Nat} {x : Binary64} (hmle : m ≤ 2 ^ 52)
    (hx : subOut m = some x) :
    x.Finite ∧ x.sign = false ∧ x = subnormalResult m ∧
      x.toRat = (m : Rat) * pow2 (-1074) := by
  unfold subOut at hx
  cases hx
  have hclamp : (if 2 ^ 52 ≤ m then 2 ^ 52 else m) = m := by
    by_cases hge : 2 ^ 52 ≤ m
    · have heq : m = 2 ^ 52 := by omega
      rw [if_pos hge, heq]
    · rw [if_neg hge]
  rw [hclamp]
  have hsign : (subnormalResult m).sign = false := by
    unfold subnormalResult
    by_cases h0 : m = 0
    · simp [h0]
    · by_cases h52 : m = 2 ^ 52
      · simp [h0, h52]
      · simp [h0, h52]
  exact ⟨subnormalResult_finite hmle, hsign, rfl, subnormalResult_toRat hmle⟩


theorem pow2_shift_E51 (E : Int) :
    pow2 (E - 51) = (2 : Rat) * pow2 (E - 52) := by
  have hs : E - 51 = ((E - 52) + 1) := by omega
  rw [hs, pow2_add, pow2_one']
  exact Rat.mul_comm _ _

theorem two52_shift_mul (E : Int) :
    ((2 ^ 52 : Nat) : Rat) * pow2 (E - 51) =
      ((2 ^ 53 : Nat) : Rat) * pow2 (E - 52) := by
  rw [pow2_shift_E51]
  have h53 : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
    have hn : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by decide
    rw [hn, rat_natCast_mul]
    have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
    rw [h2]
  rw [h53, ← Rat.mul_assoc]

theorem two52_one_shift_mul (E : Int) :
    (((2 ^ 52 + 1 : Nat) : Rat)) * pow2 (E - 51) =
      (((2 ^ 53 + 2 : Nat) : Rat)) * pow2 (E - 52) := by
  rw [pow2_shift_E51]
  have hn : ((2 ^ 53 + 2 : Nat) : Rat) =
      (((2 ^ 52 + 1 : Nat) : Rat)) * 2 := by
    have hnat : (2 ^ 53 + 2 : Nat) = (2 ^ 52 + 1) * 2 := by decide
    rw [hnat, rat_natCast_mul]
    have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
    rw [h2]
  rw [hn, ← Rat.mul_assoc]

theorem mod_two52_eq_sub {m : Nat} (hlo : 2 ^ 52 ≤ m) (hhi : m < 2 ^ 53) :
    m % 2 ^ 52 = m - 2 ^ 52 := by
  have h := two52_add_mod_eq hlo hhi
  omega

theorem normalOut_next_toRat {E : Int} {m : Nat} {x y : Binary64}
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023) (hm52 : 2 ^ 52 ≤ m)
    (hmle : m ≤ 2 ^ 53) (hx : normalOut E m = some x)
    (hyfin : y.Finite) (hys : y.sign = false) (hkey : y.posKey = x.posKey + 1) :
    y.toRat = ((if m = 2 ^ 53 then m + 2 else m + 1 : Nat) : Rat) *
      pow2 (E - 52) := by
  obtain ⟨hxfin, hxs, hcarry, hnon⟩ :=
    normalOut_basic hElo hEhi hm52 hmle hx
  rcases adjacent_cases hxfin hyfin hxs hys hkey with
    ⟨hyexp, hymant, _⟩ | ⟨hyexp, hymant, hmx⟩
  · cases y with
    | mk sy ey my =>
      simp only at hys hyexp hymant
      cases sy with
      | true => simp at hys
      | false =>
        have hpos : 1 ≤ ey := by
          rw [hyexp]
          by_cases hc : m = 2 ^ 53
          · have hxf := hcarry hc
            have hp : 1 ≤ (E + 1 + 1023).toNat := by omega
            rw [hxf.2.1]; exact hp
          · have hxf := hnon hc
            have hp : 1 ≤ (E + 1023).toNat := by omega
            rw [hxf.1]; exact hp
        rw [normal_toRat ey my hpos]
        by_cases hc : m = 2 ^ 53
        · have hxf := hcarry hc
          have hexp : ((ey : Int) - 1075) = (E - 51) := by
            rw [hyexp, hxf.2.1, Int.toNat_of_nonneg (by omega)]
            omega
          have hmy1 : my = 1 := by rw [hymant, hxf.2.2]
          rw [hexp, hmy1, if_pos hc]
          rw [show ((m + 2 : Nat) : Rat) = (((2 ^ 53 + 2 : Nat) : Rat)) by rw [hc]]
          exact two52_one_shift_mul E
        · have hxf := hnon hc
          have hexp : ((ey : Int) - 1075) = (E - 52) := by
            rw [hyexp, hxf.1, Int.toNat_of_nonneg (by omega)]
            omega
          have hm_lt : m < 2 ^ 53 := by omega
          have hmod := mod_two52_eq_sub hm52 hm_lt
          have hmy : my = m % 2 ^ 52 + 1 := by rw [hymant, hxf.2]
          rw [hexp, hmy, if_neg hc]
          have hsum : (2 ^ 52 + (m % 2 ^ 52 + 1) : Nat) = m + 1 := by
            have h := two52_add_mod_eq hm52 hm_lt
            omega
          rw [show ((2 ^ 52 + (m % 2 ^ 52 + 1) : Nat) : Rat) = ((m + 1 : Nat) : Rat) by rw [hsum]]
  · cases y with
    | mk sy ey my =>
      simp only at hys hyexp hymant
      cases sy with
      | true => simp at hys
      | false =>
        have hmy0 : my = 0 := hymant
        have hm_lt : m < 2 ^ 53 := by
          by_cases hmlt : m < 2 ^ 53
          · exact hmlt
          · exfalso
            have hc : m = 2 ^ 53 := by omega
            have hxf := hcarry hc
            have : (0 : Nat) = 2 ^ 52 - 1 := by
              rw [← hxf.2.2]; exact hmx
            omega
        have hmod : m % 2 ^ 52 = m - 2 ^ 52 :=
          mod_two52_eq_sub hm52 hm_lt
        have hm_eq : m = 2 ^ 53 - 1 := by
          have h := hmod
          by_cases hc : m = 2 ^ 53
          · have hxf := hcarry hc
            have h0 : x.mant = 0 := hxf.2.2
            omega
          · have hxf := hnon hc
            have hmv : m % 2 ^ 52 = 2 ^ 52 - 1 := by
              rw [← hxf.2]
              exact hmx
            omega
        have heymy : ey = (E + 1024).toNat := by
          have hxf := hnon (by omega : m ≠ 2 ^ 53)
          rw [hyexp, hxf.1]
          have hcast : (E + 1023).toNat + 1 = (E + 1024).toNat := by omega
          exact hcast
        have hpos : 1 ≤ ey := by omega
        rw [normal_toRat ey my hpos, hmy0, hm_eq]
        rw [if_neg (by omega : (2 ^ 53 - 1 : Nat) ≠ 2 ^ 53)]
        have hsum : (2 ^ 52 + 0 : Nat) = 2 ^ 52 := by omega
        rw [hsum]
        have hsumN : (2 ^ 53 - 1 + 1 : Nat) = 2 ^ 53 := by omega
        rw [hsumN]
        have hexpcast : ((ey : Int) - 1075) = (E - 51) := by
          rw [heymy, Int.toNat_of_nonneg (by omega)]
          omega
        rw [hexpcast]
        exact two52_shift_mul E


theorem posOfKey_toRat_subnormal {K : Nat} (hK1 : 1 ≤ K) (hKmax : K ≤ 2 ^ 52 + 1) :
    (Binary64.posOfKey K).toRat = (K : Rat) * pow2 (-1074) := by
  by_cases hlt : K < 2 ^ 52
  · have hdiv : K / 2 ^ 52 = 0 := Nat.div_eq_of_lt hlt
    have hmod : K % 2 ^ 52 = K := Nat.mod_eq_of_lt hlt
    unfold Binary64.posOfKey
    rw [hdiv, hmod]
    exact subnormal_toRat K
  · by_cases hle : K ≤ 2 ^ 52
    · have heqK : K = 2 ^ 52 := by omega
      subst K
      unfold Binary64.posOfKey
      have hdiv : 2 ^ 52 / 2 ^ 52 = 1 := by decide
      have hmod : 2 ^ 52 % 2 ^ 52 = 0 := by decide
      rw [hdiv, hmod]
      rw [normal_toRat 1 0 (by decide)]
      have hzero : (2 ^ 52 + 0 : Nat) = 2 ^ 52 := by omega
      have hexp : (((1 : Nat) : Int) - 1075) = (-1074 : Int) := by decide
      rw [hzero, hexp]
    · have heqK : K = 2 ^ 52 + 1 := by omega
      subst K
      unfold Binary64.posOfKey
      have hdiv : (2 ^ 52 + 1) / 2 ^ 52 = 1 := by decide
      have hmod : (2 ^ 52 + 1) % 2 ^ 52 = 1 := by decide
      rw [hdiv, hmod]
      rw [normal_toRat 1 1 (by decide)]
      have hexp : (((1 : Nat) : Int) - 1075) = (-1074 : Int) := by decide
      rw [hexp]

theorem subOut_next_toRat {m : Nat} {x y : Binary64} (hmle : m ≤ 2 ^ 52)
    (hx : subOut m = some x) (hyfin : y.Finite) (hys : y.sign = false)
    (hkey : y.posKey = x.posKey + 1) :
    y.toRat = ((m + 1 : Nat) : Rat) * pow2 (-1074) := by
  obtain ⟨hxfin, hxs, hxeq, _⟩ := subOut_basic hmle hx
  subst x
  have hxkey : (subnormalResult m).posKey = m := by
    unfold subnormalResult Binary64.posKey
    by_cases h0 : m = 0
    · rw [if_pos h0]
      simp [h0]
    · rw [if_neg h0]
      by_cases h52 : m = 2 ^ 52
      · rw [if_pos h52]
        simp [h52]
      · rw [if_neg h52]
        simp
  have hkeyy : y.posKey = m + 1 := by
    rw [hkey, hxkey]
  have hyeq := posOfKey_posKey hyfin hys
  rw [hkeyy] at hyeq
  rw [← hyeq]
  apply posOfKey_toRat_subnormal
  · omega
  · omega


theorem bnRoundVal_one_eq_roundQuotRem_or (q r d : Nat) :
    (bnRoundVal q r d 1 = roundQuotRem q r d) ∨
    (roundQuotRem q r d = q ∧ bnRoundVal q r d 1 = q + 1 ∧ 2 * r = d ∧ q % 2 = 0) := by
  have h := roundValC_one_eq_roundQuotRem_or (q := q) (r := r) (d := d)
  simpa [bnRoundVal, roundValC] using h

theorem bnRoundVal_lt_of_succ_lt {q r d sticky : Nat}
    (h : q + 1 < 18446744073709551616) :
    bnRoundVal q r d sticky < 18446744073709551616 := by
  have hle := bnRoundVal_le_succ q r d sticky
  omega

theorem scaleQ_eq_bnRoundVal_parts_exact {N D : Nat} {sh : Int} {sticky : Nat}
    {q r den : Nat} (hD : 0 < D)
    (hp : ratFloorParts (((N : Rat) / (D : Rat)) * pow2 sh) = (q, r, den))
    (hlt : bnRoundVal q r den sticky < 18446744073709551616) :
    scaleQ N D sh sticky = bnRoundVal q r den sticky := by
  have h := scaleQ_eq_bnRoundVal_parts (N := N) (D := D) (sh := sh)
    (sticky := sticky) hD
  dsimp only at h
  rw [hp] at h
  rw [h, Nat.mod_eq_of_lt hlt]

theorem mul_pow2_norm_scale (T : Rat) (E : Int) :
    (T * pow2 (52 - E)) * pow2 (E - 52) = T := by
  rw [Rat.mul_assoc, ← pow2_add]
  have hsum : ((52 : Int) - E) + (E - 52) = 0 := by omega
  rw [hsum, pow2_zero, Rat.mul_one]

theorem mul_pow2_sub_scale (T : Rat) :
    (T * pow2 (1074 : Int)) * pow2 (-1074 : Int) = T := by
  rw [Rat.mul_assoc, ← pow2_add]
  have hsum : (1074 : Int) + (-1074 : Int) = 0 := by omega
  rw [hsum, pow2_zero, Rat.mul_one]

theorem floor_frac_eq_half_of_tie {R D : Nat} (hD : 0 < D) (h2 : 2 * R = D) :
    (R : Rat) / (D : Rat) = halfP := by
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.ne_of_gt hD)
  have hDne : (D : Rat) ≠ 0 := rat_ne_zero_of_pos hDpos
  have hRrt : (D : Rat) = (2 : Rat) * (R : Rat) := by
    have hc : ((D : Nat) : Rat) = ((2 * R : Nat) : Rat) := by rw [h2]
    rw [hc, rat_natCast_mul]
    have h2c : ((2 : Nat) : Rat) = (2 : Rat) := rfl
    rw [h2c]
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have hRne : (R : Rat) ≠ 0 := by
    intro h0
    rw [h0, Rat.mul_zero] at hRrt
    exact hDne hRrt
  rw [Rat.div_def, hRrt]
  have hinv : ((2 : Rat) * (R : Rat))⁻¹ = (R : Rat)⁻¹ * (2 : Rat)⁻¹ := by
    rw [Rat.mul_comm (2 : Rat) (R : Rat)]
    exact (rat_inv_mul (R : Rat) 2 hRne h2ne).symm
  rw [hinv, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hRne, Rat.one_mul]
  rw [halfP_eq, Rat.div_def, Rat.one_mul]


theorem postExpResult_map_mag {S : F64Sc} {E e10 : Int} {N D sticky : Nat} {qmag : Rat}
    (hDpos : 0 < D)
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = qmag)
    (hpow : pow2 E ≤ qmag ∧ qmag < pow2 (E + 1)) :
    postExpResult S E e10 N D sticky =
      (if E > 1023 then none
       else if -1022 ≤ E then
         normalOut E (scaleQ N D (sNorm E e10) sticky)
       else subOut (scaleQ N D (sSub e10) sticky)).map
        (fun x => finishBits S (b64Bits x)) := by
  unfold postExpResult
  by_cases hov : E > 1023
  · rw [if_pos hov]
    simp [hov]
  · rw [if_neg hov]
    have hEhi : E ≤ 1023 := by omega
    by_cases hge : -1022 ≤ E
    · rw [if_pos hge]
      have hqle := scaleQ_norm_le (N := N) (D := D) (e10 := e10)
        (E := E) (qmag := qmag) (sticky := sticky) hDpos hq hpow.1 hpow.2
      rw [normalResult_eq_opt (S := S) (E := E) (e10 := e10)
        (N := N) (D := D) (sticky := sticky) hge hEhi hqle]
      simp only [if_neg hov, if_pos hge]
    · rw [if_neg hge]
      have hElt : E < -1022 := by omega
      have hqle := scaleQ_sub_le (N := N) (D := D) (e10 := e10)
        (E := E) (qmag := qmag) (sticky := sticky) hDpos hq hpow.1 hpow.2 hElt
      have hsub := subResult_eq_map (S := S) (e10 := e10)
        (N := N) (D := D) (sticky := sticky)
        (q := scaleQ N D (sSub e10) sticky) rfl hqle
      rw [hsub]
      simp only [if_neg hov, if_neg hge]


theorem subOut_eq_some_subnormalResult {q : Nat} (hq : q ≤ 2 ^ 52) :
    subOut q = some (subnormalResult q) := by
  unfold subOut
  have hclamp : (if 2 ^ 52 ≤ q then 2 ^ 52 else q) = q := by
    by_cases h : 2 ^ 52 ≤ q
    · have heq : q = 2 ^ 52 := by omega
      rw [if_pos h, heq]
    · rw [if_neg h]
  rw [hclamp]

theorem subOut_sticky1_eq_roundAbs {E e10 : Int} {N D : Nat} {T V step : Rat}
    (hDpos : 0 < D)
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = T)
    (hpow : pow2 E ≤ T ∧ T < pow2 (E + 1))
    (hElt : E < -1022)
    (hTpos : 0 < T) (hTV : T < V) (hVhi : V < T + step)
    (hTltThr : T < roundThreshold)
    (hnoThr : ¬ (T < roundThreshold ∧ roundThreshold < T + step))
    (hnoMid : ∀ r : Rat, IsFiniteMidpoint r → ¬ (T < r ∧ r < T + step)) :
    subOut (scaleQ N D (sSub e10) 1) = roundAbsBinary64 V := by
  have hVthr : V < roundThreshold := by
    by_cases hVt : V < roundThreshold
    · exact hVt
    · exfalso
      have hge : roundThreshold ≤ V := Rat.not_lt.mp hVt
      exact hnoThr ⟨hTltThr, rat_le_lt_trans hge hVhi⟩
  have hVpos : 0 < V := rat_lt_trans hTpos hTV
  let Psub : Rat := pow2 (-1074 : Int)
  let S : Rat := T * pow2 (1074 : Int)
  let d : Rat := halfP * Psub
  have hPsubpos : 0 < Psub := pow2_pos _
  have hdpos : 0 < d := Rat.mul_pos halfP_pos hPsubpos
  have hSnonneg : 0 ≤ S :=
    Rat.mul_nonneg (Rat.le_of_lt hTpos) (Rat.le_of_lt (pow2_pos _))
  have hSlt52 : S < ((2 ^ 52 : Nat) : Rat) := by
    have hE1 : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
    have hTlt := rat_lt_le_trans hpow.2 hE1
    have hpe := pow2_pos (1074 : Int)
    have h := (Rat.mul_lt_mul_right hpe).mpr hTlt
    have hpow52 : pow2 (-1022 : Int) * pow2 (1074 : Int) =
        ((2 ^ 52 : Nat) : Rat) := by
      rw [← pow2_add]
      have hs : (-1022 : Int) + 1074 = 52 := by omega
      rw [hs]
      simpa using pow2_natCast_eq 52
    rwa [hpow52] at h
  let p := ratFloorParts S
  have hp1lt : p.1 < 2 ^ 52 := ratFloorParts_lt_of_lt hSnonneg hSlt52
  have hdec := rat_floor_decomp (q := S) hSnonneg
  obtain ⟨hdecomp, hrlt⟩ := hdec
  have hp1eq : p.1 = Nat.div S.num.toNat S.den := rfl
  have hp2eq : p.2.1 = Nat.mod S.num.toNat S.den := rfl
  have hp3eq : p.2.2 = S.den := rfl
  have hdecompP : S = (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) := by
    rw [hp1eq, hp2eq, hp3eq]
    exact hdecomp
  have hpDpos : 0 < p.2.2 := by
    show 0 < S.den
    exact S.den_pos
  have hratS : ((N : Rat) / (D : Rat)) * pow2 (sSub e10) = S := by
    simpa [S] using ratio_scale_sub_eq (N := N) (D := D) (e10 := e10) hq
  have hpEq : ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sSub e10)) = p := by
    unfold p
    rw [hratS]
  let q0 := roundQuotRem p.1 p.2.1 p.2.2
  let q1 := bnRoundVal p.1 p.2.1 p.2.2 1
  have hq0le : q0 ≤ 2 ^ 52 := by
    have := roundQuotRem_le p.1 p.2.1 p.2.2
    omega
  have hq1le : q1 ≤ 2 ^ 52 := by
    have := bnRoundVal_le_succ p.1 p.2.1 p.2.2 1
    omega
  have hq1scale : scaleQ N D (sSub e10) 1 = q1 := by
    have hsucc : p.1 + 1 < 18446744073709551616 := by
      have hbig : (2 ^ 52 : Nat) < 18446744073709551616 := by decide
      omega
    have hlt := bnRoundVal_lt_of_succ_lt (q := p.1) (r := p.2.1) (d := p.2.2)
      (sticky := 1) hsucc
    have h := scaleQ_eq_bnRoundVal_parts_exact (N := N) (D := D)
      (sh := sSub e10) (sticky := 1) hDpos hpEq hlt
    simpa [q1, p, ratFloorParts] using h
  have hOutEq : subOut q0 = roundAbsBinary64 T := by
    have h := subOut_eq_roundAbs (qmag := T) (E := E) hpow.1 hpow.2 hElt
    simpa [p, q0, S] using h
  have hsub0 : subOut q0 = some (subnormalResult q0) :=
    subOut_eq_some_subnormalResult hq0le
  have hroundT : roundAbsBinary64 T = some (subnormalResult q0) := by
    rw [← hOutEq, hsub0]
  have hspecT := roundAbsBinary64_spec (Rat.le_of_lt hTpos)
  rw [hroundT] at hspecT
  have hsub1 : subOut q1 = some (subnormalResult q1) :=
    subOut_eq_some_subnormalResult hq1le
  let x1 : Binary64 := subnormalResult q1
  have hx1fin : x1.Finite := subnormalResult_finite hq1le
  have hx1rat : x1.toRat = (q1 : Rat) * Psub := subnormalResult_toRat hq1le
  have hx1sign : x1.sign = false := (subOut_basic hq1le hsub1).2.1
  have hrel := bnRoundVal_one_eq_roundQuotRem_or p.1 p.2.1 p.2.2
  have hnear1 : ∀ y : Binary64, y.Finite →
      absRat (T - x1.toRat) ≤ absRat (T - y.toRat) := by
    intro y hyfin
    rcases hrel with heq | hdiff
    · have heq' : q1 = q0 := heq
      have hx1y0 : x1 = subnormalResult q0 := by
        unfold x1
        rw [heq']
      rw [hx1y0]
      exact hspecT.1.2.1 y hyfin
    · rcases hdiff with ⟨hq0Q, hq1Q, htie, _⟩
      have hq0Q' : q0 = p.1 := hq0Q
      have hq1Q' : q1 = p.1 + 1 := hq1Q
      have hfracHalf : (p.2.1 : Rat) / (p.2.2 : Rat) = halfP :=
        floor_frac_eq_half_of_tie hpDpos htie
      have hS_eq : S = (p.1 : Rat) + halfP := by
        rw [hdecompP, hfracHalf]
      have hTexpr : T = (p.1 : Rat) * Psub + d := by
        have hm := congrArg (fun z : Rat => z * Psub) hS_eq
        rw [mul_pow2_sub_scale T, Rat.add_mul] at hm
        simpa [Psub, S, d] using hm
      have hy0rat : (subnormalResult q0).toRat = (p.1 : Rat) * Psub := by
        rw [subnormalResult_toRat hq0le, hq0Q']
      have hx1expr : x1.toRat = (p.1 : Rat) * Psub + Psub := by
        rw [hx1rat, hq1Q', rat_natCast_add, Rat.add_mul]
        have h1 : ((1 : Nat) : Rat) * Psub = Psub := by
          rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
        rw [h1]
      have hhalfsum : halfP + halfP = 1 := by
        rw [← rat_two_mul halfP]
        exact two_mul_halfP
      have hPdd : Psub = d + d := by
        calc
          Psub = 1 * Psub := (Rat.one_mul Psub).symm
          _ = (halfP + halfP) * Psub := by rw [hhalfsum]
          _ = halfP * Psub + halfP * Psub := Rat.add_mul _ _ _
          _ = d + d := rfl
      have hx1Td : x1.toRat = T + d := by
        calc
          x1.toRat = (p.1 : Rat) * Psub + Psub := hx1expr
          _ = (p.1 : Rat) * Psub + (d + d) := by rw [hPdd]
          _ = ((p.1 : Rat) * Psub + d) + d := by rw [Rat.add_assoc]
          _ = T + d := by rw [← hTexpr]
      have hTy : T - (subnormalResult q0).toRat = d := by
        rw [hTexpr, hy0rat, Rat.add_comm ((p.1 : Rat) * Psub) d,
          Rat.add_sub_cancel]
      have hxT : x1.toRat - T = d := by
        calc
          x1.toRat - T = (T + d) - T := by rw [hx1Td]
          _ = (d + T) - T := by rw [Rat.add_comm T d]
          _ = d := Rat.add_sub_cancel
      have hTypos : 0 < T - (subnormalResult q0).toRat := by
        rw [hTy]; exact hdpos
      have habsY : absRat (T - (subnormalResult q0).toRat) = d := by
        rw [absRat_of_nonneg (Rat.le_of_lt hTypos), hTy]
      have habsX : absRat (T - x1.toRat) = d := by
        have hneg : T - x1.toRat = -(x1.toRat - T) := by rw [Rat.neg_sub]
        rw [hneg, absRat_neg, hxT, absRat_of_nonneg (Rat.le_of_lt hdpos)]
      calc
        absRat (T - x1.toRat) = d := habsX
        _ = absRat (T - (subnormalResult q0).toRat) := habsY.symm
        _ ≤ absRat (T - y.toRat) := hspecT.1.2.1 y hyfin
  have hboundT : T < (q1 : Rat) * Psub + d := by
    have hSlt := floor_roundSticky_lt_half (S := S) hSnonneg
    have hSltQ : S < (q1 : Rat) + halfP := by
      simpa [p, q1] using hSlt
    have hm := (Rat.mul_lt_mul_right hPsubpos).mpr hSltQ
    rw [mul_pow2_sub_scale T] at hm
    rw [Rat.add_mul] at hm
    simpa [Psub, d] using hm
  have hup1 : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x1.posKey + 1 → T < (x1.toRat + y.toRat) / 2 := by
    intro y hyfin hys hkey
    have hyrat := subOut_next_toRat hq1le hsub1 hyfin hys hkey
    have hmid : (x1.toRat + y.toRat) / 2 = (q1 : Rat) * Psub + d := by
      rw [hx1rat, hyrat]
      simpa [Psub, d] using rat_mid_succ_grid q1 Psub
    rw [hmid]
    exact hboundT
  have hnomid1 : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x1.posKey + 1 →
      ¬ (T < (x1.toRat + y.toRat) / 2 ∧
         (x1.toRat + y.toRat) / 2 < T + step) := by
    intro y hyfin hys hkey hbet
    refine hnoMid ((x1.toRat + y.toRat) / 2) ?_ hbet
    exact ⟨x1, y, hx1fin, hyfin, hx1sign, hys, hkey, rfl⟩
  have hRNEV : IsRNE V x1 :=
    isRNE_of_sticky_move hx1fin hx1sign hTpos hTV hVhi hnear1 hup1 hnomid1
  have hspecV := roundAbsBinary64_spec (Rat.le_of_lt hVpos)
  cases hAbsV : roundAbsBinary64 V with
  | none =>
    rw [hAbsV] at hspecV
    have hthrV : roundThreshold ≤ V := by
      have h := hspecV
      rw [roundsTo_none_iff, absRat_of_nonneg (Rat.le_of_lt hVpos)] at h
      exact h
    exact absurd hVthr (Rat.not_lt.mpr hthrV)
  | some xV =>
    rw [hAbsV] at hspecV
    have hxVsign : xV.sign = false := roundToBinary64_sign_false hAbsV
    have hxVeq : xV = x1 :=
      isRNE_unique_nonneg hVpos hspecV.1 hRNEV hxVsign hx1sign
    rw [hq1scale]
    rw [hxVeq]
    exact hsub1


theorem halfP_add_halfP : halfP + halfP = 1 := by
  rw [← rat_two_mul halfP]
  exact two_mul_halfP

theorem halfP_lt_one : halfP < 1 := by
  rw [Rat.lt_iff_sub_pos]
  have h : (1 : Rat) - halfP = halfP := by
    rw [Rat.sub_eq_add_neg]
    have hh : (1 : Rat) = halfP + halfP := halfP_add_halfP.symm
    rw [hh, Rat.add_comm halfP halfP, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  rw [h]
  exact halfP_pos

theorem normalOut_sticky1_eq_roundAbs {E e10 : Int} {N D : Nat} {T V step : Rat}
    (hDpos : 0 < D)
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = T)
    (hpow : pow2 E ≤ T ∧ T < pow2 (E + 1))
    (hElo : -1022 ≤ E) (hEhi : E ≤ 1023)
    (hTpos : 0 < T) (hTV : T < V) (hVhi : V < T + step)
    (hTltThr : T < roundThreshold)
    (hnoThr : ¬ (T < roundThreshold ∧ roundThreshold < T + step))
    (hnoMid : ∀ r : Rat, IsFiniteMidpoint r → ¬ (T < r ∧ r < T + step)) :
    normalOut E (scaleQ N D (sNorm E e10) 1) = roundAbsBinary64 V := by
  have hVthr : V < roundThreshold := by
    by_cases hVt : V < roundThreshold
    · exact hVt
    · exfalso
      have hge : roundThreshold ≤ V := Rat.not_lt.mp hVt
      exact hnoThr ⟨hTltThr, rat_le_lt_trans hge hVhi⟩
  have hVpos : 0 < V := rat_lt_trans hTpos hTV
  let P : Rat := pow2 (E - 52 : Int)
  let S : Rat := T * pow2 (52 - E : Int)
  let d : Rat := halfP * P
  have hPpos : 0 < P := pow2_pos _
  have hdpos : 0 < d := Rat.mul_pos halfP_pos hPpos
  have hSnonneg : 0 ≤ S :=
    Rat.mul_nonneg (Rat.le_of_lt hTpos) (Rat.le_of_lt (pow2_pos _))
  have hSge52 : ((2 ^ 52 : Nat) : Rat) ≤ S := by
    have hp := pow2_pos (52 - E : Int)
    have h := rat_mul_le_mul_right hp hpow.1
    have hpow52 : pow2 E * pow2 (52 - E : Int) = ((2 ^ 52 : Nat) : Rat) := by
      rw [← pow2_add]
      have hs : E + (52 - E) = 52 := by omega
      rw [hs]
      simpa using pow2_natCast_eq 52
    rwa [hpow52] at h
  have hSlt53 : S < ((2 ^ 53 : Nat) : Rat) := by
    have hp := pow2_pos (52 - E : Int)
    have h := (Rat.mul_lt_mul_right hp).mpr hpow.2
    have hpow53 : pow2 (E + 1) * pow2 (52 - E : Int) = ((2 ^ 53 : Nat) : Rat) := by
      rw [← pow2_add]
      have hs : E + 1 + (52 - E) = 53 := by omega
      rw [hs]
      simpa using pow2_natCast_eq 53
    rwa [hpow53] at h
  let p := ratFloorParts S
  have hp1ge : 2 ^ 52 ≤ p.1 := ratFloorParts_le_of_le hSnonneg hSge52
  have hp1lt : p.1 < 2 ^ 53 := ratFloorParts_lt_of_lt hSnonneg hSlt53
  have hdec := rat_floor_decomp (q := S) hSnonneg
  obtain ⟨hdecomp, hrlt⟩ := hdec
  have hp1eq : p.1 = Nat.div S.num.toNat S.den := rfl
  have hp2eq : p.2.1 = Nat.mod S.num.toNat S.den := rfl
  have hp3eq : p.2.2 = S.den := rfl
  have hdecompP : S = (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) := by
    rw [hp1eq, hp2eq, hp3eq]
    exact hdecomp
  have hpDpos : 0 < p.2.2 := by
    show 0 < S.den
    exact S.den_pos
  have hratS : ((N : Rat) / (D : Rat)) * pow2 (sNorm E e10) = S := by
    simpa [S] using ratio_scale_norm_eq (N := N) (D := D) (e10 := e10) (qmag := T) hq
  have hpEq : ratFloorParts (((N : Rat) / (D : Rat)) * pow2 (sNorm E e10)) = p := by
    unfold p
    rw [hratS]
  let q0 := roundQuotRem p.1 p.2.1 p.2.2
  let q1 := bnRoundVal p.1 p.2.1 p.2.2 1
  have hq0ge : 2 ^ 52 ≤ q0 := by
    have := roundQuotRem_ge p.1 p.2.1 p.2.2
    omega
  have hq0le : q0 ≤ 2 ^ 53 := by
    have := roundQuotRem_le p.1 p.2.1 p.2.2
    omega
  have hq1le : q1 ≤ 2 ^ 53 := by
    have := bnRoundVal_le_succ p.1 p.2.1 p.2.2 1
    omega
  have hq1scale : scaleQ N D (sNorm E e10) 1 = q1 := by
    have hsucc : p.1 + 1 < 18446744073709551616 := by
      have hbig : (2 ^ 53 : Nat) < 18446744073709551616 := by decide
      omega
    have hlt := bnRoundVal_lt_of_succ_lt (q := p.1) (r := p.2.1) (d := p.2.2)
      (sticky := 1) hsucc
    have h := scaleQ_eq_bnRoundVal_parts_exact (N := N) (D := D)
      (sh := sNorm E e10) (sticky := 1) hDpos hpEq hlt
    simpa [q1, p, ratFloorParts] using h
  have hOutEq : normalOut E q0 = roundAbsBinary64 T := by
    have h := normalOut_eq_roundAbs (qmag := T) (E := E)
      hpow.1 hpow.2 hElo hEhi hTltThr
    simpa [p, q0, S] using h
  have hRoundSome : ∃ y0 : Binary64, roundAbsBinary64 T = some y0 := by
    cases hopt : roundAbsBinary64 T with
    | none =>
      exfalso
      have hspec := roundAbsBinary64_spec (Rat.le_of_lt hTpos)
      rw [hopt] at hspec
      have hthr : roundThreshold ≤ T := by
        have h := hspec
        rw [roundsTo_none_iff, absRat_of_nonneg (Rat.le_of_lt hTpos)] at h
        exact h
      exact (Rat.not_lt.mpr hthr) hTltThr
    | some y => exact ⟨y, rfl⟩
  obtain ⟨y0, hRoundT⟩ := hRoundSome
  have hspecT := roundAbsBinary64_spec (Rat.le_of_lt hTpos)
  rw [hRoundT] at hspecT
  have hOutSome : normalOut E q0 = some y0 := by
    rw [hOutEq, hRoundT]
  have hrel := bnRoundVal_one_eq_roundQuotRem_or p.1 p.2.1 p.2.2
  have hq1ge : 2 ^ 52 ≤ q1 := by
    rcases hrel with heq | hdiff
    · have heq' : q1 = q0 := heq
      rw [heq']; omega
    · rcases hdiff with ⟨hq0Q, hq1Q, _, _⟩
      have hq1Q' : q1 = p.1 + 1 := hq1Q
      rw [hq1Q']; omega
  have hx1exists : ∃ x1 : Binary64, normalOut E q1 = some x1 := by
    rcases hrel with heq | hdiff
    · have heq' : q1 = q0 := heq
      rw [heq']
      exact ⟨y0, hOutSome⟩
    · rcases hdiff with ⟨hq0Q, hq1Q, _, heven⟩
      have hq1Q' : q1 = p.1 + 1 := hq1Q
      have hp1ne : p.1 ≠ 2 ^ 53 - 1 := by
        intro h
        rw [h] at heven
        have hodd : (2 ^ 53 - 1) % 2 = 1 := by decide
        rw [hodd] at heven
        exact absurd heven (by decide)
      have hq1ne : q1 ≠ 2 ^ 53 := by
        rw [hq1Q']
        omega
      unfold normalOut
      rw [if_neg hq1ne]
      exact ⟨⟨false, (E + 1023).toNat, q1 % 2 ^ 52⟩, rfl⟩
  obtain ⟨x1, hx1some⟩ := hx1exists
  have hx1basic := normalOut_basic hElo hEhi hq1ge hq1le hx1some
  have hx1fin : x1.Finite := hx1basic.1
  have hx1sign : x1.sign = false := hx1basic.2.1
  have hx1rat : x1.toRat = (q1 : Rat) * P :=
    normalOut_toRat hElo hEhi hq1ge hq1le hx1some
  have hnear1 : ∀ y : Binary64, y.Finite →
      absRat (T - x1.toRat) ≤ absRat (T - y.toRat) := by
    intro y hyfin
    rcases hrel with heq | hdiff
    · have heq' : q1 = q0 := heq
      have hxy : x1 = y0 := by
        apply Option.some.inj
        rw [← hx1some]
        rw [show normalOut E q1 = normalOut E q0 from by rw [heq']]
        exact hOutSome
      rw [hxy]
      exact hspecT.1.2.1 y hyfin
    · rcases hdiff with ⟨hq0Q, hq1Q, htie, _⟩
      have hq0Q' : q0 = p.1 := hq0Q
      have hq1Q' : q1 = p.1 + 1 := hq1Q
      have hy0rat : y0.toRat = (p.1 : Rat) * P := by
        have h := normalOut_toRat hElo hEhi hq0ge hq0le hOutSome
        rw [h]
        rw [hq0Q']
      have hx1expr : x1.toRat = (p.1 : Rat) * P + P := by
        rw [hx1rat, hq1Q', rat_natCast_add, Rat.add_mul]
        have h1 : ((1 : Nat) : Rat) * P = P := by
          rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
        rw [h1]
      have hfracHalf : (p.2.1 : Rat) / (p.2.2 : Rat) = halfP :=
        floor_frac_eq_half_of_tie hpDpos htie
      have hS_eq : S = (p.1 : Rat) + halfP := by
        rw [hdecompP, hfracHalf]
      have hTexpr : T = (p.1 : Rat) * P + d := by
        have hm := congrArg (fun z : Rat => z * P) hS_eq
        rw [mul_pow2_norm_scale T E, Rat.add_mul] at hm
        simpa [P, S, d] using hm
      have hhalfsum : halfP + halfP = 1 := halfP_add_halfP
      have hPdd : P = d + d := by
        calc
          P = 1 * P := (Rat.one_mul P).symm
          _ = (halfP + halfP) * P := by rw [hhalfsum]
          _ = halfP * P + halfP * P := Rat.add_mul _ _ _
          _ = d + d := rfl
      have hx1Td : x1.toRat = T + d := by
        calc
          x1.toRat = (p.1 : Rat) * P + P := hx1expr
          _ = (p.1 : Rat) * P + (d + d) := by rw [hPdd]
          _ = ((p.1 : Rat) * P + d) + d := by rw [Rat.add_assoc]
          _ = T + d := by rw [← hTexpr]
      have hTy : T - y0.toRat = d := by
        rw [hTexpr, hy0rat, Rat.add_comm ((p.1 : Rat) * P) d, Rat.add_sub_cancel]
      have hxT : x1.toRat - T = d := by
        calc
          x1.toRat - T = (T + d) - T := by rw [hx1Td]
          _ = (d + T) - T := by rw [Rat.add_comm T d]
          _ = d := Rat.add_sub_cancel
      have hTypos : 0 < T - y0.toRat := by
        rw [hTy]; exact hdpos
      have habsY : absRat (T - y0.toRat) = d := by
        rw [absRat_of_nonneg (Rat.le_of_lt hTypos), hTy]
      have habsX : absRat (T - x1.toRat) = d := by
        have hneg : T - x1.toRat = -(x1.toRat - T) := by rw [Rat.neg_sub]
        rw [hneg, absRat_neg, hxT, absRat_of_nonneg (Rat.le_of_lt hdpos)]
      calc
        absRat (T - x1.toRat) = d := habsX
        _ = absRat (T - y0.toRat) := habsY.symm
        _ ≤ absRat (T - y.toRat) := hspecT.1.2.1 y hyfin
  have hboundT : T < (q1 : Rat) * P + d := by
    have hSlt := floor_roundSticky_lt_half (S := S) hSnonneg
    have hSltQ : S < (q1 : Rat) + halfP := by
      simpa [p, q1] using hSlt
    have hm := (Rat.mul_lt_mul_right hPpos).mpr hSltQ
    rw [show S * pow2 (E - 52 : Int) = T from mul_pow2_norm_scale T E] at hm
    rw [Rat.add_mul] at hm
    simpa [P, d] using hm
  have hup1 : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x1.posKey + 1 → T < (x1.toRat + y.toRat) / 2 := by
    intro y hyfin hys hkey
    have hyrat := normalOut_next_toRat hElo hEhi hq1ge hq1le hx1some
      hyfin hys hkey
    by_cases hq53 : q1 = 2 ^ 53
    · have hmid : (x1.toRat + y.toRat) / 2 = (q1 : Rat) * P + P := by
        rw [hx1rat, hyrat, if_pos hq53]
        simpa [P] using rat_mid_succ2_grid q1 P
      rw [hmid]
      have hlt : (q1 : Rat) * P + d < (q1 : Rat) * P + P := by
        have hm := (Rat.mul_lt_mul_right hPpos).mpr halfP_lt_one
        have hdlt : d < P := by simpa [d, Rat.one_mul] using hm
        exact (Rat.add_lt_add_left (c := (q1 : Rat) * P)).mpr hdlt
      exact rat_lt_trans hboundT hlt
    · have hmid : (x1.toRat + y.toRat) / 2 = (q1 : Rat) * P + d := by
        rw [hx1rat, hyrat, if_neg hq53]
        simpa [P, d] using rat_mid_succ_grid q1 P
      rw [hmid]
      exact hboundT
  have hnomid1 : ∀ y : Binary64, y.Finite → y.sign = false →
      y.posKey = x1.posKey + 1 →
      ¬ (T < (x1.toRat + y.toRat) / 2 ∧
         (x1.toRat + y.toRat) / 2 < T + step) := by
    intro y hyfin hys hkey hbet
    refine hnoMid ((x1.toRat + y.toRat) / 2) ?_ hbet
    exact ⟨x1, y, hx1fin, hyfin, hx1sign, hys, hkey, rfl⟩
  have hRNEV : IsRNE V x1 :=
    isRNE_of_sticky_move hx1fin hx1sign hTpos hTV hVhi hnear1 hup1 hnomid1
  have hspecV := roundAbsBinary64_spec (Rat.le_of_lt hVpos)
  cases hAbsV : roundAbsBinary64 V with
  | none =>
    rw [hAbsV] at hspecV
    have hthrV : roundThreshold ≤ V := by
      have h := hspecV
      rw [roundsTo_none_iff, absRat_of_nonneg (Rat.le_of_lt hVpos)] at h
      exact h
    exact absurd hVthr (Rat.not_lt.mpr hthrV)
  | some xV =>
    rw [hAbsV] at hspecV
    have hxVsign : xV.sign = false := roundToBinary64_sign_false hAbsV
    have hxVeq : xV = x1 :=
      isRNE_unique_nonneg hVpos hspecV.1 hRNEV hxVsign hx1sign
    rw [hq1scale]
    rw [hxVeq]
    exact hx1some


theorem magOption_sticky1_eq_roundAbs {E e10 : Int} {N D : Nat} {T V step : Rat}
    (hDpos : 0 < D)
    (hq : ((N : Rat) / (D : Rat)) * pow2 e10 = T)
    (hpow : pow2 E ≤ T ∧ T < pow2 (E + 1))
    (hTpos : 0 < T) (hTV : T < V) (hVhi : V < T + step)
    (hnoThr : ¬ (T < roundThreshold ∧ roundThreshold < T + step))
    (hnoMid : ∀ r : Rat, IsFiniteMidpoint r → ¬ (T < r ∧ r < T + step)) :
    (if E > 1023 then none
     else if -1022 ≤ E then normalOut E (scaleQ N D (sNorm E e10) 1)
     else subOut (scaleQ N D (sSub e10) 1)) = roundAbsBinary64 V := by
  have hVpos : 0 < V := rat_lt_trans hTpos hTV
  by_cases hov : E > 1023
  · rw [if_pos hov]
    have hmono : pow2 (1024 : Int) ≤ pow2 E := pow2_mono (by omega)
    have hlt := rat_lt_le_trans roundThreshold_lt_pow1024 hmono
    have hTthr : roundThreshold ≤ T :=
      Rat.le_trans (Rat.le_of_lt hlt) hpow.1
    have hVthr : roundThreshold ≤ V := Rat.le_trans hTthr (Rat.le_of_lt hTV)
    exact (roundAbsBinary64_none_of_ge hVpos hVthr).symm
  · rw [if_neg hov]
    have hEhi : E ≤ 1023 := by omega
    by_cases hge : -1022 ≤ E
    · rw [if_pos hge]
      by_cases hTthr : roundThreshold ≤ T
      · have hVthr : roundThreshold ≤ V := Rat.le_trans hTthr (Rat.le_of_lt hTV)
        have hAbsNone := roundAbsBinary64_none_of_ge hVpos hVthr
        let S : Rat := T * pow2 (52 - E : Int)
        let p := ratFloorParts S
        let q0 := roundQuotRem p.1 p.2.1 p.2.2
        have hSnonneg : 0 ≤ S :=
          Rat.mul_nonneg (Rat.le_of_lt hTpos) (Rat.le_of_lt (pow2_pos _))
        have hSlt53 : S < ((2 ^ 53 : Nat) : Rat) := by
          have hp := pow2_pos (52 - E : Int)
          have h := (Rat.mul_lt_mul_right hp).mpr hpow.2
          have hpow53 : pow2 (E + 1) * pow2 (52 - E : Int) =
              ((2 ^ 53 : Nat) : Rat) := by
            rw [← pow2_add]
            have hs : E + 1 + (52 - E) = 53 := by omega
            rw [hs]
            simpa using pow2_natCast_eq 53
          rwa [hpow53] at h
        have hp1lt : p.1 < 2 ^ 53 := ratFloorParts_lt_of_lt hSnonneg hSlt53
        have hNo0 : normalOut E q0 = none := by
          have h := normalOut_eq_none_of_threshold (qmag := T) (E := E)
            hpow.1 hpow.2 hge hEhi hTthr
          simpa [p, q0, S] using h
        have hq53 : q0 = 2 ^ 53 := by
          unfold normalOut at hNo0
          by_cases hq : q0 = 2 ^ 53
          · exact hq
          · exfalso
            rw [if_neg hq] at hNo0
            exact absurd hNo0 (by simp)
        have hEeq : E = 1023 := by
          unfold normalOut at hNo0
          rw [if_pos hq53] at hNo0
          by_cases hello : E + 1 > 1023
          · omega
          · exfalso
            rw [if_neg hello] at hNo0
            exact absurd hNo0 (by simp)
        have hp1eq53 : p.1 = 2 ^ 53 - 1 := by
          have hle := roundQuotRem_le p.1 p.2.1 p.2.2
          omega
        have hratS : ((N : Rat) / (D : Rat)) * pow2 (sNorm E e10) = S := by
          simpa [S] using ratio_scale_norm_eq (N := N) (D := D)
            (e10 := e10) (qmag := T) hq
        have hpEq : ratFloorParts (((N : Rat) / (D : Rat)) *
            pow2 (sNorm E e10)) = p := by
          unfold p
          rw [hratS]
        let q1 := bnRoundVal p.1 p.2.1 p.2.2 1
        have hq1le : q1 ≤ 2 ^ 53 := by
          have h := bnRoundVal_le_succ p.1 p.2.1 p.2.2 1
          omega
        have hq1val : q1 = 2 ^ 53 := by
          have hrel := bnRoundVal_one_eq_roundQuotRem_or p.1 p.2.1 p.2.2
          rcases hrel with heq | hdiff
          · have heq' : q1 = q0 := heq
            rw [heq', hq53]
          · exfalso
            rcases hdiff with ⟨hq0p, _, _, _⟩
            have hq0p' : q0 = p.1 := hq0p
            omega
        have hq1scale : scaleQ N D (sNorm E e10) 1 = q1 := by
          have hlt : q1 < 18446744073709551616 := by
            have hbig : (2 ^ 53 : Nat) < 18446744073709551616 := by decide
            omega
          have h := scaleQ_eq_bnRoundVal_parts_exact (N := N) (D := D)
            (sh := sNorm E e10) (sticky := 1) hDpos hpEq hlt
          simpa [q1, p, ratFloorParts] using h
        have hOutNone : normalOut E (scaleQ N D (sNorm E e10) 1) = none := by
          rw [hq1scale]
          unfold normalOut
          rw [if_pos hq1val, if_pos (by omega : E + 1 > 1023)]
        rw [hOutNone, hAbsNone]
      · have hTltThr : T < roundThreshold := Rat.not_le.mp hTthr
        exact normalOut_sticky1_eq_roundAbs (N := N) (D := D)
          (E := E) (e10 := e10) (T := T) (V := V) (step := step)
          hDpos hq hpow hge hEhi hTpos hTV hVhi hTltThr hnoThr hnoMid
    · rw [if_neg hge]
      have hElt : E < -1022 := by omega
      have hE1 : pow2 (E + 1) ≤ pow2 (-1022 : Int) := pow2_mono (by omega)
      have hTlt := rat_lt_le_trans hpow.2 hE1
      have hTltThr : T < roundThreshold :=
        rat_lt_le_trans hTlt (Rat.le_of_lt pow2_neg1022_lt_roundThreshold)
      exact subOut_sticky1_eq_roundAbs (N := N) (D := D) (E := E) (e10 := e10)
        (T := T) (V := V) (step := step)
        hDpos hq hpow hElt hTpos hTV hVhi hTltThr hnoThr hnoMid


theorem finishBits_eq_b64_neg {S : F64Sc} {x : Binary64} {neg : Bool}
    (hfin : x.Finite) (hxs : x.sign = false)
    (hSneg : S.neg = (if neg then 1 else 0)) :
    finishBits S (b64Bits x) = b64Bits ⟨neg, x.exp, x.mant⟩ := by
  rw [finishBits_b64 hfin hxs]
  cases neg with
  | false =>
    have hS0 : S.neg = 0 := by simpa using hSneg
    simp [hS0]
  | true =>
    have hS1 : S.neg = 1 := by simpa using hSneg
    simp [hS1]

theorem finishBits_roundAbs_eq {S : F64Sc} {n : NumberLexeme} {qmag : Rat}
    (hm : n.mantissa ≠ 0) (hqpos : 0 < qmag)
    (hnegS : S.neg = (if n.neg then 1 else 0))
    (hqmag : qmag = decimalValue false n.mantissa n.exp10) :
    (match roundAbsBinary64 qmag with
     | none => none
     | some x => some (finishBits S (b64Bits x))) = roundLexemeBits n := by
  rw [roundLexemeBits_eq_abs_map hm, ← hqmag]
  cases hopt : roundAbsBinary64 qmag with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    congr 1
    have hspec := roundAbsBinary64_spec (Rat.le_of_lt hqpos)
    rw [hopt] at hspec
    have hxfin : x.Finite := hspec.1.1
    have hxsign : x.sign = false := roundToBinary64_sign_false hopt
    exact finishBits_eq_b64_neg hxfin hxsign hnegS

theorem postExpResult_eq_roundLexemeBits {S : F64Sc} {n : NumberLexeme}
    {wsN wsD : List Nat} {e10 E : Int}
    (hscan : ScanOf S n) (hwf : n.WellFormed) (hm : n.mantissa ≠ 0)
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309)
    (hintLo : 1 ≤ S.intCount) (hintMax : S.intCount ≤ 9223372036854775807)
    (hleadMax : S.leadZeros ≤ 9223372036854775807)
    (he10 : e10 = n.truncExp10)
    (hE : E = roundE0 wsN wsD + e10)
    (hNval : bnVal wsN = bnF64Num (digitsToNat n.keptDigits) e10)
    (hDval : bnVal wsD = bnF64Den e10)
    (hNpos : 0 < bnVal wsN) (hDpos : 0 < bnVal wsD)
    (hcN : BnCanon wsN) (hwN : ∀ x ∈ wsN, x < 4294967296)
    (hcD : BnCanon wsD) (hwD : ∀ x ∈ wsD, x < 4294967296) :
    postExpResult S E e10 (bnVal wsN) (bnVal wsD) S.sticky = roundLexemeBits n := by
  rcases hscan with ⟨hSneg, hintS, hleadS, hdigsS, hndS, hstickyS, hseenS,
    hexpsignS, hexpmagS, hnumLenS, hdenLenS, htmpLenS⟩
  let np : NumberLexeme := { n with neg := false }
  let Tdig : Nat := digitsToNat n.keptDigits
  let qmag : Rat := (Tdig : Rat) * pow10 e10
  have hwfp : np.WellFormed := by
    simpa [np, NumberLexeme.WellFormed] using hwf
  have hTdigPos : 0 < Tdig := keptDigits_digitsToNat_pos hwf hm
  have hqpos : 0 < qmag :=
    Rat.mul_pos (rat_natCast_pos (Nat.ne_of_gt hTdigPos)) (pow10_pos e10)
  have hnp_kept : np.keptDigits = n.keptDigits := rfl
  have hnp_tr : np.truncExp10 = n.truncExp10 := rfl
  have hnp_mant : np.mantissa = n.mantissa := rfl
  have hnp_exp : np.exp10 = n.exp10 := rfl
  have hnp_st : np.hasSticky = n.hasSticky := rfl
  have hnpTrunc : np.truncatedValue = qmag := by
    unfold NumberLexeme.truncatedValue
    rw [show np.neg = false from rfl, hnp_kept, hnp_tr,
      show n.truncExp10 = e10 from he10.symm]
    simp [decimalValue, qmag, Tdig]
  have hnpExact : np.exactValue = decimalValue false n.mantissa n.exp10 := by
    unfold NumberLexeme.exactValue
    rw [show np.neg = false from rfl, hnp_mant, hnp_exp]
  have hq : (((bnVal wsN : Nat) : Rat) / ((bnVal wsD : Nat) : Rat)) *
      pow2 e10 = qmag := by
    rw [hNval, hDval]
    exact bnF64Ratio_eq Tdig e10
  have hpow : pow2 E ≤ qmag ∧ qmag < pow2 (E + 1) := by
    have hrb := roundE0_pow_bounds hcN hwN hcD hwD hNpos hDpos
    have hpe := pow2_pos e10
    have h1 := rat_mul_le_mul_right hpe hrb.1
    have h2 := (Rat.mul_lt_mul_right hpe).mpr hrb.2
    rw [hq] at h1 h2
    rw [← pow2_add] at h1 h2
    have hs1 : roundE0 wsN wsD + e10 = E := hE.symm
    have hs2 : roundE0 wsN wsD + 1 + e10 = E + 1 := by omega
    rw [hs1] at h1
    rw [hs2] at h2
    exact ⟨h1, h2⟩
  cases hst : n.hasSticky with
  | false =>
    have hSst : S.sticky = 0 := by
      rw [hstickyS, hst]; rfl
    have hstf : np.hasSticky = false := by rw [hnp_st]; exact hst
    have hqmagExact : qmag = decimalValue false n.mantissa n.exp10 := by
      have hEq := sticky_false_exact_eq (n := np) hstf
      rw [← hnpTrunc, hEq, hnpExact]
    rw [hSst, postExpResult_mag_zero (S := S) (E := E) (e10 := e10)
      (N := bnVal wsN) (D := bnVal wsD) (qmag := qmag) hDpos hq hpow]
    exact finishBits_roundAbs_eq hm hqpos hSneg hqmagExact
  | true =>
    have hSst : S.sticky = 1 := by
      rw [hstickyS, hst]; rfl
    have hstt : np.hasSticky = true := by rw [hnp_st]; exact hst
    have hint := sticky_interval_nonneg (n := np) rfl hwfp hstt
    have hstepnp : pow10 np.truncExp10 = pow10 e10 := by
      have htr : np.truncExp10 = n.truncExp10 := rfl
      rw [htr, ← he10]
    have hTV : qmag < decimalValue false n.mantissa n.exp10 := by
      have h := hint.1
      rw [hnpTrunc, hnpExact] at h
      exact h
    have hVhi : decimalValue false n.mantissa n.exp10 < qmag + pow10 e10 := by
      have h := hint.2
      rw [hnpTrunc, hnpExact, hstepnp] at h
      exact h
    have hnoMid0 : ∀ r : Rat, IsFiniteMidpoint r →
        ¬ (np.truncatedValue < r ∧
           r < np.truncatedValue + pow10 np.truncExp10) := by
      intro r hr
      exact no_midpoint_between_of_sticky (n := np) (r := r) rfl hwfp hstt hr
    have hnoMid : ∀ r : Rat, IsFiniteMidpoint r →
        ¬ (qmag < r ∧ r < qmag + pow10 e10) := by
      intro r hr hb
      apply hnoMid0 r hr
      rw [hnpTrunc, hstepnp]
      exact hb
    have hnoThr0 := no_threshold_between_of_sticky (n := np) rfl hwfp hstt
    have hnoThr : ¬ (qmag < roundThreshold ∧
        roundThreshold < qmag + pow10 e10) := by
      intro h
      apply hnoThr0
      rw [hnpTrunc, hstepnp]
      exact h
    have hmap := postExpResult_map_mag (S := S) (E := E) (e10 := e10)
      (N := bnVal wsN) (D := bnVal wsD) (sticky := 1) (qmag := qmag)
      hDpos hq hpow
    have hmag := magOption_sticky1_eq_roundAbs (E := E) (e10 := e10)
      (N := bnVal wsN) (D := bnVal wsD)
      (T := qmag) (V := decimalValue false n.mantissa n.exp10)
      (step := pow10 e10)
      hDpos hq hpow hqpos hTV hVhi hnoThr hnoMid
    rw [hSst, hmap, hmag]
    have hVpos : 0 < decimalValue false n.mantissa n.exp10 :=
      rat_lt_trans hqpos hTV
    let V := decimalValue false n.mantissa n.exp10
    have hmapEq : Option.map (fun x => finishBits S (b64Bits x))
        (roundAbsBinary64 V) =
        (match roundAbsBinary64 V with
         | none => none
         | some x => some (finishBits S (b64Bits x))) := by
      cases h : roundAbsBinary64 V with
      | none => rfl
      | some x => rfl
    rw [hmapEq]
    exact finishBits_roundAbs_eq (qmag := V) hm hVpos hSneg rfl


theorem exs_round_body {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {n : NumberLexeme}
    (h0 : lc 0 = some (.ptr sp 0)) (h1 : lc 1 = some (.ptr sp 3056))
    (hm : m sp = some blk) (hscr : F64ScratchAt blk S) (hscan : ScanOf S n)
    (hwf : n.WellFormed) (hintLt : n.intDigits.length < 2 ^ 63)
    (hleadLt : n.leadZerosOf < 2 ^ 63) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, false⟩ rRoundBodyStmt
        (match roundLexemeBits n with
         | none => Outcome.ret (some (.int IntTy.i32 0))
         | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧
      F64MemOnly m m' sp ∧
      (match roundLexemeBits n with
       | some bits => List.take 8 (List.drop 3056 blk') = encodeLE 8 bits
       | none => List.take 8 (List.drop 3056 blk') = List.take 8 (List.drop 3056 blk)) := by
  rcases hscan with ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq,
    hseenEq, hexpsignEq, hexpmagEq, hnumLen, hdenLen, htmpLen⟩
  by_cases hzero : n.mantissa = 0
  · obtain ⟨lcZ, blkZ, hZ, hblkZ, hlenZ, hmemZ, hbitsZ⟩ :=
      exs_round_zero_entry (lc := lc) (m := m) (sp := sp) (blk := blk)
        (S := S) (n := n) h0 h1 hm hscr ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq,
          hstickyEq, hseenEq, hexpsignEq, hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hzero
    have hbitsEq := roundLexemeBits_of_zero (n := n) hzero
    refine ⟨lcZ, m.upd sp blkZ, blkZ, ?_, by simp [Mem.upd], hlenZ, hmemZ, ?_⟩
    · rw [rRoundBody_eq_prefix, hbitsEq]
      exact ExS.seq_ret hZ
    · rw [hbitsEq]; exact hbitsZ
  · have hseenField : S.seen = (if n.mantissa = 0 then 0 else 1) := hseenEq
    have hseen1 : S.seen = 1 := by
      rw [hseenField]
      by_cases h : n.mantissa = 0
      · exact False.elim (hzero h)
      · simp [h]
    have hsign : S.expSign = 1 ∨ S.expSign = 4294967295 := by
      rw [hexpsignEq]
      unfold NumberLexeme.expSignWord
      by_cases h : n.expSign = some false
      · right; simp [h]
      · left; simp [h]
    have hintLo : 1 ≤ S.intCount := by
      rw [hintEq]
      cases h : n.intDigits with
      | nil => exact False.elim (hwf.1 h)
      | cons _ _ => simp
    have hintMax : S.intCount ≤ 9223372036854775807 := by
      rw [hintEq]
      have hlim : (9223372036854775807 : Nat) < 2 ^ 63 := by decide
      omega
    have hleadMax : S.leadZeros ≤ 9223372036854775807 := by
      rw [hleadEq]
      have hlim : (9223372036854775807 : Nat) < 2 ^ 63 := by decide
      omega
    have hzeroFalse : ExS Gen.prog ⟨lc, m, false⟩ rZeroMantIte .normal ⟨lc, m, false⟩ :=
      exs_round_zeroIte_false (lc := lc) (m := m) (sp := sp) (blk := blk)
        (S := S) (n := n) h0 hm hscr
        ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
          hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hseen1
    have hdecCall := f64_dec_exp_call_correct (lc := lc) (m := m) (sp := sp)
      (blk := blk) (S := S) (d := 2) h0 hm hscr hsign hintLo hintMax hleadMax
    let lc2 := lc.upd 2 (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))
    have hdecEx : ExS Gen.prog ⟨lc, m, false⟩ rDecExpCall .normal ⟨lc2, m, false⟩ := by
      simpa [rDecExpCall, lc2] using hdecCall
    have h2 : lc2 2 = some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))) := by
      simp [lc2, Locals.upd]
    have h0_2 : lc2 0 = some (.ptr sp 0) := by simp [lc2, Locals.upd, h0]
    have h1_2 : lc2 1 = some (.ptr sp 3056) := by simp [lc2, Locals.upd, h1]
    by_cases hgt : 309 < f64DecExp S
    · have hO := exs_round_overflow_entry (lc := lc2) (m := m) (S := S) h2 hgt
      have hleadGt : 309 < leadingExp n :=
        f64DecExp_gt_imp_leadingExp_gt
          ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
            hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hintLo hintMax hleadMax hgt
      have hbitsEq := roundLexemeBits_of_overflow hwf hzero hleadGt
      refine ⟨lc2, m, blk, ?_, hm, hscr.hlen, F64MemOnly.refl m sp, ?_⟩
      · rw [rRoundBody_eq_prefix, hbitsEq]
        refine ExS.seq hzeroFalse ?_
        refine ExS.seq hdecEx ?_
        exact ExS.seq_ret hO
      · rw [hbitsEq]
    · by_cases hlt : f64DecExp S < -350
      · obtain ⟨lcU, blkU, hU, hblkU, hlenU, hmemU, hbitsU⟩ :=
          exs_round_underflow_entry (lc := lc2) (m := m) (sp := sp) (blk := blk)
            (S := S) (n := n) h0_2 h1_2 h2 hm hscr
            ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
              hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hlt
        have hE309False := exs_round_e309_false (lc := lc2) (m := m) (S := S) h2 (by omega)
        have hleadLt : leadingExp n < -350 :=
          f64DecExp_lt_imp_leadingExp_lt
            ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
              hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hintLo hintMax hleadMax hlt
        have hbitsEq := roundLexemeBits_of_underflow hwf hzero hleadLt
        refine ⟨lcU, m.upd sp blkU, blkU, ?_, by simp [Mem.upd], hlenU, hmemU, ?_⟩
        · rw [rRoundBody_eq_prefix]
          have hU' : ExS Gen.prog ⟨lc2, m, false⟩ rEneg350Ite
              (.ret (some (.int IntTy.i32 1))) ⟨lcU, m.upd sp blkU, false⟩ := hU
          refine ExS.seq hzeroFalse ?_
          refine ExS.seq hdecEx ?_
          refine ExS.seq hE309False ?_
          rw [hbitsEq]
          exact ExS.seq_ret hU'
        · rw [hbitsEq]; exact hbitsU
      · -- normal gate
        have hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309 := by omega
        have hE309False := exs_round_e309_false (lc := lc2) (m := m) (S := S) h2 (by omega)
        have hEnegFalse := exs_round_eneg350_false (lc := lc2) (m := m) (S := S) h2 (by omega)
        obtain ⟨lcI, mI, blkI, hInitEx, h0I, h1I, h2I, h3I, hmI, hlenI,
          hNumI, hDenI, hTmpI, hKI⟩ :=
          exs_round_init (lc := lc2) (m := m) (sp := sp) (blk := blk) (S := S) (n := n)
            h0_2 h1_2 h2 hm hscr
            ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
              hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hintLt hleadLt hgate hseen1
        have hcap := f64DecExp_of_gate_eq_leadingExp
          ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
            hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hintLo hintMax hleadMax hgate
        let e10 : Int := n.truncExp10
        have hdecTerm : f64DecExp S - ((S.ndig : Int) - 1) = e10 := by
          rw [hcap, hndigEq]
          exact leadingExp_sub_kept_eq_truncExp10 n
        have h3I' : lcI 3 = some (.int IntTy.i32 (IntTy.i32.wrap e10)) := by
          have h := h3I
          rw [hdecTerm] at h
          exact h
        have hndle : S.ndig ≤ 800 := by
          rw [hndigEq]
          unfold NumberLexeme.keptDigits
          rw [List.length_take]
          exact Nat.min_le_left _ _
        have hb := ScanOf.e10_bounds (S := S) (n := n)
          ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
            hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hseen1 hgate
        have he10lo : -1149 ≤ e10 := by rw [← hdecTerm]; exact hb.1
        have he10hi : e10 ≤ 309 := by rw [← hdecTerm]; exact hb.2
        have h1pI : lcI 1 = some (.ptr sp 3056) := by rw [h1I, h1_2]
        obtain ⟨lcL, mL, wsN, wsD, hLoopsEx, h0L, h1L, h3L, hNL, hDL, hTL,
          hvalN0, hvalD, hKL⟩ :=
          exs_round_loops (lc := lcI) (m0 := m) (m := mI) (sp := sp)
            (origBlk := blk) (blk := blkI) (S := S) (n := n) (e10 := e10)
            hKI h0I h1pI h3I' hmI hscr
            ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
              hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hNumI hDenI hTmpI hndle
            he10lo he10hi
        have hNval : bnVal wsN = bnF64Num (digitsToNat n.keptDigits) e10 := by
          have h := hvalN0
          rw [hdigsEq] at h
          exact h
        have hDval : bnVal wsD = bnF64Den e10 := hvalD
        have hTpos : 0 < digitsToNat n.keptDigits := keptDigits_digitsToNat_pos hwf hzero
        have hNpos : 0 < bnVal wsN := by
          rw [hNval]
          unfold bnF64Num
          by_cases h : 0 ≤ e10
          · rw [if_pos h]
            exact Nat.mul_pos hTpos (Nat.pow_pos (by decide : 0 < 5))
          · rw [if_neg h]; exact hTpos
        have hDpos : 0 < bnVal wsD := by
          rw [hDval]
          unfold bnF64Den
          by_cases h : e10 < 0
          · rw [if_pos h]; exact Nat.pow_pos (by decide : 0 < 5)
          · rw [if_neg h]; exact Nat.zero_lt_one
        have hTlt : digitsToNat n.keptDigits < 10 ^ n.keptDigits.length :=
          digitsToNat_lt_ten_pow (NumberLexeme.keptDigits_all_digit hwf)
        have hndigLe : n.keptDigits.length ≤ 800 := by
          unfold NumberLexeme.keptDigits
          rw [List.length_take]
          exact Nat.min_le_left _ _
        have hNlt3376 : bnVal wsN < 2 ^ 3376 := by
          rw [hNval]
          exact bnF64Num_lt (T := digitsToNat n.keptDigits) (e10 := e10)
            (ndig := n.keptDigits.length) hTlt hndigLe he10hi
        have hNlt5376 : bnVal wsN < 2 ^ 5376 :=
          Nat.lt_of_lt_of_le hNlt3376
            (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 3376 < 5376)))
        have hDlt2668 : bnVal wsD < 2 ^ 2668 := by
          rw [hDval]; exact bnF64Den_lt he10lo
        have hDlt5376 : bnVal wsD < 2 ^ 5376 :=
          Nat.lt_of_lt_of_le hDlt2668
            (Nat.le_of_lt (Nat.pow_lt_pow_right (by decide) (by decide : 2668 < 5376)))
        rcases hKL.keepBlk with ⟨blkL, hmL, _, _⟩
        obtain ⟨lcE, mE, wsT, hExpEx, h0E, h1E, h3E, h4E, hNE, hDE, hTE, hKE⟩ :=
          exs_round_exp (lc := lcL) (m0 := m) (m := mL) (sp := sp)
            (origBlk := blk) (blk := blkL) (e10 := e10)
            (wsN := wsN) (wsD := wsD)
            h0L h1L h3L hmL hKL hNL hDL hTL hNpos hDpos hNlt5376 hDlt5376
            (by omega) (by omega)
        let E : Int := roundE0 wsN wsD + e10
        have h4E' : lcE 4 = some (.int IntTy.i32 (IntTy.i32.wrap E)) := by
          simpa [E, roundE0] using h4E
        have hcN : BnCanon wsN := hNE.canon
        have hwN : ∀ x ∈ wsN, x < 4294967296 := hNE.words_lt
        have hcD : BnCanon wsD := hDE.canon
        have hwD : ∀ x ∈ wsD, x < 4294967296 := hDE.words_lt
        have hNblpos : 0 < bnBitLen wsN := by
          rw [bnBitLen_eq_bitLenNat hcN hwN]
          exact bitLenNat_pos hNpos
        have hDblpos : 0 < bnBitLen wsD := by
          rw [bnBitLen_eq_bitLenNat hcD hwD]
          exact bitLenNat_pos hDpos
        have hEdef : E = roundE0 wsN wsD + e10 := rfl
        have hconds := postExp_scale_conds (wsN := wsN) (wsD := wsD)
          (T := digitsToNat n.keptDigits) (ndig := n.keptDigits.length)
          (e10 := e10) (E := E)
          hcN hwN hcD hwD hTlt hndigLe he10lo he10hi hNval hDval hNpos hDpos hEdef
        obtain ⟨hSNb, hfitNpos, hfitNneg, hqN, hfrN, hSSb, hfitSpos, hfitSneg,
          hqS, hfrS⟩ := hconds
        have hE0b := roundE0_bounds hcN hwN hcD hwD hNpos hDpos hNlt5376 hDlt5376
        have hE31 : -2147483648 ≤ E := by dsimp [E]; omega
        have hE32 : E < 2147483648 := by dsimp [E]; omega
        have hstickyEq' : S.sticky = S.sticky := rfl
        rcases hKE.keepBlk with ⟨blkE, hmE, _, _⟩
        obtain ⟨lcP, mP, blkP, hPostEx, hmP, hlenP, hmemP, hbitsP⟩ :=
          exs_round_postExp (lc := lcE) (m := mE) (m0 := m) (sp := sp)
            (origBlk := blk) (S := S) (E := E) (e10 := e10)
            (wsN := wsN) (wsD := wsD) (wsT := wsT) (sticky := S.sticky)
            h0E h1E h3E h4E' hKE hmE hscr hNE hDE hTE hNpos hDpos hNblpos hDblpos
            hNlt5376 hDlt5376 (by omega) (by omega) hstickyEq' hE31 hE32
            hSNb.1 hSNb.2 hfitNpos hfitNneg hqN hfrN
            hSSb.1 hSSb.2 hfitSpos hfitSneg hqS hfrS
        have hbridge := postExpResult_eq_roundLexemeBits
          (S := S) (n := n) (wsN := wsN) (wsD := wsD) (e10 := e10) (E := E)
          ⟨hnegS, hintEq, hleadEq, hdigsEq, hndigEq, hstickyEq, hseenField, hexpsignEq,
            hexpmagEq, hnumLen, hdenLen, htmpLen⟩ hwf hzero hgate hintLo hintMax
          hleadMax rfl hEdef hNval hDval hNpos hDpos hcN hwN hcD hwD
        have hPostEx' : ExS Gen.prog ⟨lcE, mE, false⟩ rPostExp
            (match roundLexemeBits n with
             | none => Outcome.ret (some (.int IntTy.i32 0))
             | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lcP, mP, false⟩ := by
          have h := hPostEx
          rw [hbridge] at h
          exact h
        have hbitsP' := hbitsP
        rw [hbridge] at hbitsP'
        have hkeepE : List.take 8 (List.drop 3056 blkE) = List.take 8 (List.drop 3056 blk) := by
          rcases hKE.keepBlk with ⟨blkC, hmC, hlenC, hkeepC⟩
          have hblkCE : blkC = blkE := Option.some.inj (hmC.symm.trans hmE)
          subst hblkCE
          have hle : 3056 + 8 ≤ blk.length := by rw [hscr.hlen]; decide
          exact hkeepC 3056 8 (Or.inr (by decide)) hle
        have hbitsP'' : (match roundLexemeBits n with
             | some bits => List.take 8 (List.drop 3056 blkP) = encodeLE 8 bits
             | none => List.take 8 (List.drop 3056 blkP) = List.take 8 (List.drop 3056 blk)) := by
          cases h : roundLexemeBits n with
          | none =>
            rw [h] at hbitsP'
            exact hbitsP'.trans hkeepE
          | some bits =>
            rw [h] at hbitsP'
            exact hbitsP'
        have hInitEx' : ExS Gen.prog ⟨lc2, m, false⟩ rInitSeq .normal ⟨lcI, mI, false⟩ := by
          simpa [rInitSeq] using hInitEx
        have hExpPost : ExS Gen.prog ⟨lcL, mL, false⟩
            (appendRightStmt rExpCore rPostExp)
            (match roundLexemeBits n with
             | none => Outcome.ret (some (.int IntTy.i32 0))
             | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lcP, mP, false⟩ :=
          ExS.appendRightStmt hExpEx hPostEx'
        have hLoopsTail : ExS Gen.prog ⟨lcI, mI, false⟩
            (appendRightStmt rLoopsSeq (appendRightStmt rExpCore rPostExp))
            (match roundLexemeBits n with
             | none => Outcome.ret (some (.int IntTy.i32 0))
             | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lcP, mP, false⟩ :=
          ExS.appendRightStmt hLoopsEx hExpPost
        have hInitTail : ExS Gen.prog ⟨lc2, m, false⟩
            (appendRightStmt rInitSeq
              (appendRightStmt rLoopsSeq (appendRightStmt rExpCore rPostExp)))
            (match roundLexemeBits n with
             | none => Outcome.ret (some (.int IntTy.i32 0))
             | some _ => Outcome.ret (some (.int IntTy.i32 1))) ⟨lcP, mP, false⟩ :=
          ExS.appendRightStmt hInitEx' hLoopsTail
        have hmemTotal : F64MemOnly m mP sp :=
          F64MemOnly.trans (m0 := m) hKE.memOnly hmemP
        refine ⟨lcP, mP, blkP, ?_, hmP, hlenP, hmemTotal, hbitsP''⟩
        rw [rRoundBody_eq_prefix]
        refine ExS.seq hzeroFalse ?_
        refine ExS.seq hdecEx ?_
        refine ExS.seq hE309False ?_
        exact ExS.seq hEnegFalse hInitTail


theorem tg3json__f64_round_correct
    (lc : Locals) (m : Mem) (ro : Bool) (sp : Nat) (scratch : Block)
    (S : F64Sc) (n : NumberLexeme)
    (h0 : lc 0 = some (.ptr sp 0)) (h1 : lc 1 = some (.ptr sp 3056))
    (hm : m sp = some scratch) (hscr : F64ScratchAt scratch S)
    (hscan : ScanOf S n) (hwf : n.WellFormed)
    (hintLt : n.intDigits.length < 2 ^ 63)
    (hleadLt : n.leadZerosOf < 2 ^ 63)
    (hro : ro = false) :
    ∃ lc' m' blk',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__f64_round.body
        (.ret (some (.int IntTy.i32 (if (roundLexemeSpec n).isSome then 1 else 0))))
        ⟨lc', m', ro⟩ ∧
      m' sp = some blk' ∧ blk'.length = F64ScratchSize ∧ F64MemOnly m m' sp ∧
      (match roundLexemeBits n with
       | some bits => List.take 8 (List.drop 3056 blk') = encodeLE 8 bits
       | none => List.take 8 (List.drop 3056 blk') = List.take 8 (List.drop 3056 scratch)) := by
  subst hro
  obtain ⟨lc', m', blk', hbody, hm', hlen, hmem, hbits⟩ :=
    exs_round_body (lc := lc) (m := m) (sp := sp) (blk := scratch)
      (S := S) (n := n) h0 h1 hm hscr hscan hwf hintLt hleadLt
  have hout : (match roundLexemeBits n with
      | none => Outcome.ret (some (.int IntTy.i32 0))
      | some _ => Outcome.ret (some (.int IntTy.i32 1))) =
      Outcome.ret (some (.int IntTy.i32 (if (roundLexemeSpec n).isSome then 1 else 0))) := by
    cases h : roundLexemeSpec n with
    | none => simp [roundLexemeBits, h]
    | some x => simp [roundLexemeBits, h]
  rw [hout] at hbody
  exact ⟨lc', m', blk', by rwa [rRoundBody_eq], hm', hlen, hmem, hbits⟩


end GlTF.C.Proofs
