/-
  Ordering of finite nonnegative binary64 values.

  The key `exp * 2^52 + mant` is strictly increasing with the represented
  nonnegative finite value, so consecutive keys are adjacent values and the
  mantissas of an adjacent pair have opposite parity.
-/
import GlTF.Json

namespace GlTF.Json

set_option linter.unusedVariables false
set_option linter.deprecated false

def Binary64.posKey (x : Binary64) : Nat :=
  x.exp * 2 ^ 52 + x.mant

def Binary64.posOfKey (k : Nat) : Binary64 :=
  ⟨false, k / 2 ^ 52, k % 2 ^ 52⟩

theorem posOfKey_finite (k : Nat) (hk : k < 2047 * 2 ^ 52) :
    (Binary64.posOfKey k).Finite := by
  unfold Binary64.Finite Binary64.posOfKey
  dsimp only
  constructor
  · have hdiv : k / 2 ^ 52 < 2047 := by
      by_cases h : k / 2 ^ 52 < 2047
      · exact h
      · exfalso
        have hge : 2047 ≤ k / 2 ^ 52 := by omega
        have h1 : 2047 * 2 ^ 52 ≤ (k / 2 ^ 52) * 2 ^ 52 :=
          Nat.mul_le_mul_right _ hge
        have h2 : (k / 2 ^ 52) * 2 ^ 52 ≤ k := Nat.div_mul_le_self k (2 ^ 52)
        omega
    exact hdiv
  · exact Nat.mod_lt _ (by decide)

theorem posKey_posOfKey (k : Nat) :
    (Binary64.posOfKey k).posKey = k := by
  unfold Binary64.posKey Binary64.posOfKey
  dsimp only
  exact Nat.div_add_mod' k (2 ^ 52)

theorem posOfKey_posKey {x : Binary64} (hx : x.Finite) (hs : x.sign = false) :
    Binary64.posOfKey x.posKey = x := by
  unfold Binary64.Finite at hx
  cases x with | mk sign E m =>
  cases sign with
  | true => simp at hs
  | false =>
    dsimp only at hx ⊢
    obtain ⟨hE, hm⟩ := hx
    unfold Binary64.posKey Binary64.posOfKey
    dsimp only
    have h1 : (E * 2 ^ 52 + m) / 2 ^ 52 = E := by
      have h' : E * 2 ^ 52 + m = 2 ^ 52 * E + m := by rw [Nat.mul_comm]
      rw [h', Nat.mul_add_div (by decide : 0 < 2 ^ 52)]
      rw [Nat.div_eq_of_lt hm, Nat.add_zero]
    have h2 : (E * 2 ^ 52 + m) % 2 ^ 52 = m :=
      Nat.mul_add_mod_of_lt (a := E) (b := 2 ^ 52) (c := m) hm
    rw [h1, h2]

theorem finite_pos_upper (x : Binary64) (hfin : x.Finite)
    (hs : x.sign = false) :
    x.toRat < pow2 ((x.exp : Int) - 1022) := by
  unfold Binary64.Finite at hfin
  cases x with | mk sign E m =>
  cases sign with
  | true => simp at hs
  | false =>
    dsimp only at hfin
    obtain ⟨hE, hm⟩ := hfin
    by_cases hE0 : E = 0
    · subst hE0
      rw [subnormal_toRat m]
      change (m : Rat) * pow2 (-1074 : Int) < pow2 (-1022 : Int)
      have hpow : pow2 (-1022 : Int) = ((2 ^ 52 : Nat) : Rat) * pow2 (-1074 : Int) := by
        rw [← pow2_52_r, ← pow2_add]
        congr 1
      rw [hpow]
      have hmR : (m : Rat) < ((2 ^ 52 : Nat) : Rat) := rat_natCast_lt hm
      have hpos : 0 < pow2 (-1074 : Int) := pow2_pos _
      exact (Rat.mul_lt_mul_right hpos).mpr hmR
    · have hE1 : 1 ≤ E := by omega
      rw [normal_toRat E m hE1]
      change ((2 ^ 52 + m : Nat) : Rat) * pow2 ((E : Int) - 1075) <
        pow2 ((E : Int) - 1022)
      have hsum : 2 ^ 52 + m < 2 ^ 53 := by omega
      have hsumR : ((2 ^ 52 + m : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
        rat_natCast_lt hsum
      have hpos : 0 < pow2 ((E : Int) - 1075) := pow2_pos _
      have hmul := (Rat.mul_lt_mul_right hpos).mpr hsumR
      have hpow : ((2 ^ 53 : Nat) : Rat) * pow2 ((E : Int) - 1075) =
          pow2 ((E : Int) - 1022) := by
        rw [← pow2_53_r, ← pow2_add]
        congr 1
        omega
      rwa [hpow] at hmul

theorem finite_pos_lower (x : Binary64) (hfin : x.Finite)
    (hs : x.sign = false) (hE1 : 1 ≤ x.exp) :
    pow2 ((x.exp : Int) - 1023) ≤ x.toRat := by
  unfold Binary64.Finite at hfin
  cases x with | mk sign E m =>
  cases sign with
  | true => simp at hs
  | false =>
    dsimp only at hfin
    obtain ⟨hE, hm⟩ := hfin
    dsimp only at hE1
    rw [normal_toRat E m hE1]
    change pow2 ((E : Int) - 1023) ≤
      ((2 ^ 52 + m : Nat) : Rat) * pow2 ((E : Int) - 1075)
    have hbase : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + m : Nat) : Rat) :=
      rat_natCast_le (Nat.le_add_right _ _)
    have hpos : 0 < pow2 ((E : Int) - 1075) := pow2_pos _
    have hmul := rat_mul_le_mul_right hpos hbase
    have hpow : ((2 ^ 52 : Nat) : Rat) * pow2 ((E : Int) - 1075) =
        pow2 ((E : Int) - 1023) := by
      rw [← pow2_52_r, ← pow2_add]
      congr 1
      omega
    rw [← hpow]
    exact hmul

theorem posKey_lt_implies_exp_le {x y : Binary64}
    (hx : x.Finite) (hy : y.Finite) (hk : x.posKey < y.posKey) :
    x.exp ≤ y.exp := by
  by_cases h : x.exp ≤ y.exp
  · exact h
  · exfalso
    have hgt : y.exp < x.exp := by omega
    have hmy : y.mant < 2 ^ 52 := hy.2
    have h1 : y.exp * 2 ^ 52 + y.mant < (y.exp + 1) * 2 ^ 52 := by
      calc y.exp * 2 ^ 52 + y.mant < y.exp * 2 ^ 52 + 2 ^ 52 :=
            Nat.add_lt_add_left hmy (y.exp * 2 ^ 52)
        _ = (y.exp + 1) * 2 ^ 52 := by rw [Nat.add_mul]
    have h2 : (y.exp + 1) * 2 ^ 52 ≤ x.exp * 2 ^ 52 :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : x.exp * 2 ^ 52 ≤ x.posKey := Nat.le_add_right _ _
    have hyx : y.posKey < x.posKey :=
      Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    exact Nat.lt_asymm hk hyx

theorem posKey_lt_val {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false)
    (hk : x.posKey < y.posKey) : x.toRat < y.toRat := by
  have hexp_le := posKey_lt_implies_exp_le hx hy hk
  by_cases heq : x.exp = y.exp
  · have hmxy : x.mant < y.mant := by
      have hk' := hk
      unfold Binary64.posKey at hk'
      rw [heq] at hk'
      omega
    have hmy : y.mant < 2 ^ 52 := hy.2
    cases x with | mk sx Ex mx =>
    cases y with | mk sy Ey my =>
    cases sx with | true => simp at hsx | false =>
    cases sy with | true => simp at hsy | false =>
    dsimp only at heq hmxy hx hy
    subst heq
    by_cases h0 : Ex = 0
    · subst h0
      rw [subnormal_toRat mx, subnormal_toRat my]
      have hltR : (mx : Rat) < (my : Rat) := rat_natCast_lt hmxy
      have hpos : 0 < pow2 (-1074 : Int) := pow2_pos _
      exact (Rat.mul_lt_mul_right hpos).mpr hltR
    · have hE1 : 1 ≤ Ex := by omega
      rw [normal_toRat Ex mx hE1, normal_toRat Ex my hE1]
      have hsum : 2 ^ 52 + mx < 2 ^ 52 + my := Nat.add_lt_add_left hmxy _
      have hsumR : ((2 ^ 52 + mx : Nat) : Rat) < ((2 ^ 52 + my : Nat) : Rat) :=
        rat_natCast_lt hsum
      have hpos : 0 < pow2 ((Ex : Int) - 1075) := pow2_pos _
      exact (Rat.mul_lt_mul_right hpos).mpr hsumR
  · have hlt : x.exp < y.exp := by omega
    have hx_up := finite_pos_upper x hx hsx
    have hy_lo := finite_pos_lower y hy hsy (by omega : 1 ≤ y.exp)
    have hpowle : pow2 ((x.exp : Int) - 1022) ≤ pow2 ((y.exp : Int) - 1023) :=
      pow2_mono (by omega)
    exact rat_lt_le_trans hx_up (Rat.le_trans hpowle hy_lo)

/-- Nonnegative finite values are strictly ordered by `posKey`. -/
theorem posKey_val_lt_iff {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false) :
    x.posKey < y.posKey ↔ x.toRat < y.toRat := by
  constructor
  · exact posKey_lt_val hx hy hsx hsy
  · intro hlt
    by_cases hk : x.posKey < y.posKey
    · exact hk
    · exfalso
      have hle : y.posKey ≤ x.posKey := by omega
      have hvalle : y.toRat ≤ x.toRat := by
        rcases Nat.lt_or_eq_of_le hle with hylt | heq
        · exact Rat.le_of_lt (posKey_lt_val hy hx hsy hsx hylt)
        · have hxy : y = x := by
            have h1 := posOfKey_posKey hy hsy
            have h2 := posOfKey_posKey hx hsx
            rw [heq] at h1
            exact h1.symm.trans h2
          rw [hxy]
          exact Rat.le_refl
      exact (Rat.not_le.mpr hlt) hvalle

theorem posKey_lt_bound {x : Binary64} (hx : x.Finite) :
    x.posKey < 2047 * 2 ^ 52 := by
  unfold Binary64.posKey
  have hE := hx.1
  have hm := hx.2
  calc x.exp * 2 ^ 52 + x.mant < x.exp * 2 ^ 52 + 2 ^ 52 :=
        Nat.add_lt_add_left hm (x.exp * 2 ^ 52)
    _ = (x.exp + 1) * 2 ^ 52 := by rw [Nat.add_mul]
    _ ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)

/-- Consecutive keys decode to adjacent mantissas (or a binade carry). -/
theorem adjacent_cases {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false)
    (hkey : y.posKey = x.posKey + 1) :
    (y.exp = x.exp ∧ y.mant = x.mant + 1 ∧ x.mant + 1 < 2 ^ 52) ∨
    (y.exp = x.exp + 1 ∧ y.mant = 0 ∧ x.mant = 2 ^ 52 - 1) := by
  have hyeq : y = Binary64.posOfKey (x.posKey + 1) := by
    have h := posOfKey_posKey hy hsy
    rw [hkey] at h
    exact h.symm
  unfold Binary64.Finite at hx
  cases x with | mk sx Ex mx =>
  cases sx with | true => simp at hsx | false =>
  dsimp only at hx
  obtain ⟨hEx, hmx⟩ := hx
  unfold Binary64.posKey at hkey
  dsimp only at hkey
  have hyexp : y.exp = (Ex * 2 ^ 52 + mx + 1) / 2 ^ 52 := by
    have h := congrArg Binary64.exp hyeq
    unfold Binary64.posOfKey at h
    dsimp only at h
    exact h
  have hymant : y.mant = (Ex * 2 ^ 52 + mx + 1) % 2 ^ 52 := by
    have h := congrArg Binary64.mant hyeq
    unfold Binary64.posOfKey at h
    dsimp only at h
    exact h
  by_cases h : mx + 1 < 2 ^ 52
  · left
    have h' : Ex * 2 ^ 52 + mx + 1 = Ex * 2 ^ 52 + (mx + 1) := by
      rw [Nat.add_assoc]
    have h'' : Ex * 2 ^ 52 + mx + 1 = 2 ^ 52 * Ex + (mx + 1) := by
      rw [h', Nat.mul_comm (2 ^ 52) Ex]
    have hdiv : (Ex * 2 ^ 52 + mx + 1) / 2 ^ 52 = Ex := by
      rw [h'', Nat.mul_add_div (by decide : 0 < 2 ^ 52), Nat.div_eq_of_lt h, Nat.add_zero]
    have hmod : (Ex * 2 ^ 52 + mx + 1) % 2 ^ 52 = mx + 1 := by
      rw [h']
      exact Nat.mul_add_mod_of_lt (a := Ex) (b := 2 ^ 52) (c := mx + 1) h
    refine ⟨?_, ?_, h⟩
    · rw [hyexp, hdiv]
    · rw [hymant, hmod]
  · right
    have hmxmax : mx = 2 ^ 52 - 1 := by omega
    have hsum : Ex * 2 ^ 52 + mx + 1 = (Ex + 1) * 2 ^ 52 := by
      rw [hmxmax, Nat.add_mul]
    have hdiv : (Ex * 2 ^ 52 + mx + 1) / 2 ^ 52 = Ex + 1 := by
      rw [hsum, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 52)]
    have hmod : (Ex * 2 ^ 52 + mx + 1) % 2 ^ 52 = 0 := by
      rw [hsum, Nat.mul_comm (Ex + 1) (2 ^ 52), Nat.mul_mod_right]
    refine ⟨?_, ?_, hmxmax⟩
    · rw [hyexp, hdiv]
    · rw [hymant, hmod]

theorem pow2_mul_half (k : Int) : pow2 k * halfP = pow2 (k - 1) := by
  unfold halfP
  rw [← pow2_add]
  congr 1

theorem half_div_two (a : Rat) : a / 2 = a * halfP := by
  rw [Rat.div_def]
  have hinv : (2 : Rat)⁻¹ = halfP := by
    rw [halfP_eq, Rat.div_def, Rat.one_mul]
  rw [hinv]

theorem midpoint_sum_scaled (a b : Nat) (E : Int) :
    (((a : Rat) * pow2 E + (b : Rat) * pow2 E) / 2) =
      (((a + b : Nat) : Rat) * pow2 (E - 1)) := by
  rw [half_div_two]
  rw [← Rat.add_mul]
  rw [← rat_natCast_add]
  rw [Rat.mul_assoc, pow2_mul_half]

/-- For two adjacent finite binary64 values the midpoint is `M * 2^K` with
    `M < 2^54` and `-1075 ≤ K ≤ 970`. -/
theorem adjacent_midpoint_extract {x y : Binary64} (hx : x.Finite) (hy : y.Finite)
    (hsx : x.sign = false) (hsy : y.sign = false)
    (hkey : y.posKey = x.posKey + 1) :
    ∃ M : Nat, M < 2 ^ 54 ∧ ∃ K : Int, -1075 ≤ K ∧ K ≤ 970 ∧
      (x.toRat + y.toRat) / 2 = (M : Rat) * pow2 K := by
  unfold Binary64.Finite at hx hy
  cases x with | mk sx Ex mx =>
  cases y with | mk sy Ey my =>
  cases sx with | true => simp at hsx | false =>
  cases sy with | true => simp at hsy | false =>
  dsimp only at hx hy
  obtain ⟨hEx, hMx⟩ := hx
  obtain ⟨hEy, hMy⟩ := hy
  have hkey' : Ey * 2 ^ 52 + my = Ex * 2 ^ 52 + mx + 1 := by
    simpa [Binary64.posKey] using hkey
  rcases adjacent_cases (x := ⟨false, Ex, mx⟩) (y := ⟨false, Ey, my⟩)
      ⟨hEx, hMx⟩ ⟨hEy, hMy⟩ rfl rfl (by simpa [Binary64.posKey] using hkey') with
    ⟨hEyEq, hmyEq, hlt⟩ | ⟨hEyEq, hmyEq, hmxEq⟩
  · dsimp only at hEyEq hmyEq hlt
    subst Ey
    subst my
    by_cases hEx0 : Ex = 0
    · subst Ex
      refine ⟨mx + (mx + 1), ?_, -1075, by omega, by omega, ?_⟩
      · omega
      · have h := midpoint_sum_scaled mx (mx + 1) (-1074 : Int)
        rw [subnormal_toRat mx, subnormal_toRat (mx + 1)]
        simpa using h
    · have hEx1 : 1 ≤ Ex := by omega
      refine ⟨(2 ^ 52 + mx) + (2 ^ 52 + mx + 1), ?_, (Ex : Int) - 1076,
        by omega, by omega, ?_⟩
      · omega
      · have h := midpoint_sum_scaled (2 ^ 52 + mx) (2 ^ 52 + mx + 1)
            ((Ex : Int) - 1075)
        rw [normal_toRat Ex mx hEx1, normal_toRat Ex (mx + 1) hEx1]
        have hexp : ((Ex : Int) - 1075) - 1 = (Ex : Int) - 1076 := by omega
        rw [hexp] at h
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add, Nat.mul_comm,
          Nat.mul_left_comm, Nat.right_distrib, Nat.left_distrib] using h
  · dsimp only at hEyEq hmyEq hmxEq
    subst Ey
    subst my
    subst mx
    by_cases hEx0 : Ex = 0
    · subst Ex
      refine ⟨2 ^ 53 - 1, ?_, -1075, by omega, by omega, ?_⟩
      · decide
      · have h := midpoint_sum_scaled (2 ^ 52 - 1) (2 ^ 52) (-1074 : Int)
        rw [subnormal_toRat (2 ^ 52 - 1), normal_toRat 1 0 (by decide)]
        simp only [Nat.add_zero]
        simpa using h
    · have hEx1 : 1 ≤ Ex := by omega
      have hExle : Ex + 1 < 2047 := hEy
      refine ⟨2 ^ 54 - 1, ?_, (Ex : Int) - 1076, by omega, by omega, ?_⟩
      · decide
      · have hxval : (⟨false, Ex, 2 ^ 52 - 1⟩ : Binary64).toRat =
            ((2 ^ 53 - 1 : Nat) : Rat) * pow2 ((Ex : Int) - 1075) := by
          rw [normal_toRat Ex (2 ^ 52 - 1) hEx1]
        have hyval : (⟨false, Ex + 1, 0⟩ : Binary64).toRat =
            ((2 ^ 53 : Nat) : Rat) * pow2 ((Ex : Int) - 1075) := by
          rw [normal_toRat (Ex + 1) 0 (by omega), Nat.add_zero]
          have hexp : (((Ex + 1 : Nat) : Int) - 1075) = ((Ex : Int) - 1075) + 1 := by omega
          rw [hexp, pow2_add, pow2_one']
          have h53 : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
            rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, rat_natCast_mul]
            rfl
          rw [h53, Rat.mul_assoc, Rat.mul_comm (2 : Rat) (pow2 ((Ex : Int) - 1075)),
            ← Rat.mul_assoc]
        have h := midpoint_sum_scaled (2 ^ 53 - 1) (2 ^ 53) ((Ex : Int) - 1075)
        rw [hxval, hyval]
        have hexp : ((Ex : Int) - 1075) - 1 = (Ex : Int) - 1076 := by omega
        rw [hexp] at h
        simpa [show 2 ^ 53 - 1 + 2 ^ 53 = 2 ^ 54 - 1 by decide] using h

end GlTF.Json
