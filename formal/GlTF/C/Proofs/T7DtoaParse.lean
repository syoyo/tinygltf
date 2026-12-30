import GlTF.C.Proofs.T7DtoaToken
import GlTF.C.Proofs.T7DtoaEmit
import GlTF.C.Proofs.T4F64Round

/-! The parser normalizes its input rationals before rounding. Transfer
    the exact grid result through that normalization. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.Json
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
variable {a d : Nat} {e : Int}

def gridValue (a d : Nat) (e : Int) := (a : Rat) / (d : Rat) * pow2 (e - 52)

theorem grid_parts (a : Nat) (hd : 0 < d) (e : Int) :
    let p := ratFloorParts (gridValue a d e * pow2 (52-e))
    roundQuotRem p.1 p.2.1 p.2.2 = gridRound a d := by
  have parts := floorParts_scale_eq (N := a) (sh := 0) hd
  simp only [pow2_zero,Rat.mul_one,Int.lt_irrefl,↓reduceIte] at parts
  obtain ⟨eq,frac,_,pos,lt,lt'⟩ := parts
  simp only [gridValue,Rat.mul_assoc,← pow2_add,show e - 52 + (52-e) = 0 by omega,
    pow2_zero,Rat.mul_one,eq,gridRound]
  exact roundQuotRem_eq_of_frac_eq pos hd lt lt' frac

theorem ratio_lt {k : Nat} (hd : 0 < d) (h : a < k*d) :
    (a : Rat) / d < (k : Rat) := by
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr hd),← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast.mpr h

theorem ratio_le {k : Nat} (hd : 0 < d) (h : k*d ≤ a) :
    (k : Rat) ≤ (a : Rat) / d := by
  rw [← Rat.not_lt,Rat.div_lt_iff (Rat.natCast_pos.mpr hd),← Rat.natCast_mul,
    Rat.natCast_lt_natCast]
  omega

theorem grid_upper (hd : 0 < d) (hi : a < 2^53*d) (e : Int) :
    gridValue a d e < pow2 (e+1) := by
  have lt := Rat.mul_lt_mul_of_pos_right (ratio_lt hd hi) (pow2_pos (e-52))
  rw [show ((2^53 : Nat) : Rat) = pow2 53 from (pow2_eq_nat 53).symm,← pow2_add,
    show 53 + (e-52) = e+1 by omega] at lt
  exact lt

theorem grid_threshold (hd : 0 < d) (hi : 2*a < (2^54-1)*d) (he : e ≤ 1023) :
    gridValue a d e < roundThreshold := by
  have lt := Rat.mul_lt_mul_of_pos_right (ratio_lt hd hi) (pow2_pos (e-53))
  rw [rat_two_mul_div,Rat.mul_comm 2,Rat.mul_assoc,show (2 : Rat) = pow2 1 from pow2_one'.symm,
    ← pow2_add,show 1 + (e-53) = e-52 by omega] at lt
  apply rat_lt_le_trans lt
  rw [roundThreshold_eq_form]
  exact Rat.mul_le_mul_of_nonneg_left (pow2_mono (by omega))
    (Rat.le_of_lt (Rat.natCast_pos.mpr (by decide)))

theorem normal_grid (hd : 0 < d) (lo : 2^52*d ≤ a) (hi : a < 2^53*d)
    (safe : e = 1023 → 2*a < (2^54-1)*d)
    (emin : -1022 ≤ e) (emax : e ≤ 1023) :
    roundAbsBinary64 (gridValue a d e) = normalOut e (gridRound a d) := by
  have lower := rat_mul_le_mul_right (pow2_pos (e-52)) (ratio_le hd lo)
  rw [show ((2^52 : Nat) : Rat) = pow2 52 from (pow2_eq_nat 52).symm,← pow2_add,
    show 52 + (e-52) = e by omega] at lower
  have upper := grid_upper hd hi e
  have threshold : gridValue a d e < roundThreshold := by
    by_cases top : e = 1023
    · exact grid_threshold hd (safe top) emax
    apply rat_lt_le_trans upper
    apply Rat.le_trans (pow2_mono (b := 1023) (by omega))
    rw [roundThreshold_eq_form,show (1023 : Int) = 53 + 970 by decide,pow2_add,
      show pow2 53 = ((2^53 : Nat) : Rat) from pow2_eq_nat 53]
    exact rat_mul_le_mul_right (pow2_pos _) (Rat.natCast_le_natCast.mpr (by decide))
  have h := normalOut_eq_roundAbs lower upper emin emax threshold
  rw [← grid_parts a hd e]
  exact h.symm

theorem sub_grid (hd : 0 < d) (lo : 0 < a) (hi : a < 2^52*d) :
    roundAbsBinary64 (gridValue a d (-1022)) = subOut (gridRound a d) := by
  have pos : 0 < gridValue a d (-1022) := by
    apply Rat.mul_pos _ (pow2_pos _)
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr lo) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hd))
  have upper := Rat.mul_lt_mul_of_pos_right (ratio_lt hd hi) (pow2_pos (-1022-52))
  rw [show ((2^52 : Nat) : Rat) = pow2 52 from (pow2_eq_nat 52).symm,← pow2_add] at upper
  have h := grid_threshold hd (a := a) (by omega) (show (-1022 : Int) ≤ 1023 by decide)
  have below : ¬ -1022 ≤ binadeIndex (gridValue a d (-1022)) :=
    fun e => Rat.not_le.mpr upper ((binadeIndex_ge_neg1022 pos h).mp e)
  rw [roundAbsBinary64,ite_eq_right (rat_ne_zero_of_pos pos),ite_eq_right (Rat.not_le.mpr h)]
  dsimp only
  rw [ite_eq_right below]
  let m := gridRound a d
  have limit : gridRound a d ≤ 2^52 := by
    have q : a/d < 2^52 := (Nat.div_lt_iff_lt_mul hd).mpr hi
    unfold gridRound roundQuotRem
    split <;> first | omega | split <;> first | omega | split <;> omega
  have eq := grid_parts a hd (-1022)
  dsimp only at eq
  rw [show (52 - -1022 : Int) = 1074 by decide] at eq
  rw [eq]
  change (if m = 0 then some _ else if m = 2^52 then some _ else some _) = subOut m
  unfold subOut
  rw [show (if 2^52 ≤ m then 2^52 else m) = m by unfold m; split <;> omega]
  unfold subnormalResult
  split <;> first | rfl | split <;> rfl

private theorem half_grid (a s : Nat) (e : Int) (hs : 0 < s) :
    gridValue a (4*s) e = gridValue a (2*s) (e-1) := by
  unfold gridValue
  rw [show (4*s) = 2*s*2 by omega,Rat.natCast_mul,Rat.div_def,Rat.div_def,
    ← rat_inv_mul _ _ (rat_ne_zero_of_pos (Rat.natCast_pos.mpr (by omega))) (by decide),show e-1-52 = (e-52)+(-1) by omega,pow2_add,
    show pow2 (-1) = ((2 : Nat) : Rat)⁻¹ from congrArg (·⁻¹) pow2_one]
  simp only [Rat.mul_assoc]
  rw [Rat.mul_comm (((2 : Nat) : Rat)⁻¹)]

def magnitude (x : Binary64) (den : Nat) (z : Result) :=
  gridValue (coeff z.digits * 10^z.zeros * den) (4*z.scaled) ((max x.exp 1 : Nat) - (1023 : Int))

theorem Output.parsed {x : Binary64} {den : Nat} {z : Result}
    (h : Output x den z) (finite : x.Finite) (p : 0 < significand x) :
    roundAbsBinary64 (magnitude x den z) = some ⟨false,x.exp,x.mant⟩ := by
  let a := coeff z.digits * 10^z.zeros * den
  let s := z.scaled
  let m := significand x
  have hs : 0 < s := h.positive
  have hm : m < 2^53 := by
    have := finite.2
    unfold m significand
    split <;> omega
  have eq : a + z.rem = m * (4*s) + (if up x den z then den else 0) := by
    rw [Nat.mul_left_comm m 4,← Nat.mul_assoc]; exact h.exact_value
  have lt := h.remainder
  have good := choice (digit := z.digit) h.accepted
  dsimp only at good
  have bounds : m * (4*s) ≤ a + 2*s ∧ 2*a < (2^54-1)*(4*s) ∧
      a ≤ m * (4*s) + 2*s := by
    have ub : m * (4*s) ≤ (2^53-1)*(4*s) := Nat.mul_le_mul_right _ (by omega)
    by_cases u : up x den z = true
    · rw [ite_eq_left u] at eq
      unfold up at u
      rw [ite_eq_left u] at good
      have hi := good.1
      have size : upper (margin x s) (asymmetric x) = 2*s := by
        unfold upper margin; split <;> omega
      rw [size] at hi
      simp only [inside,even,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hi
      by_cases max : m = 2^53-1
      · have parity : x.mant % 2 = 1 := by unfold m significand at max; split at max <;> omega
        omega
      have := Nat.mul_le_mul_right (4*s) (show m ≤ 2^53-2 by omega)
      omega
    · rw [ite_eq_right u] at eq
      unfold up at u
      rw [ite_eq_right u] at good
      have lo := good.1
      have size : margin x s ≤ 2*s := by unfold margin; split <;> omega
      simp only [inside,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at lo
      change z.rem < margin x s ∨ z.rem = margin x s ∧ _ at lo
      omega
  have rounded := h.rounds p
  dsimp only at rounded
  change roundAbsBinary64 (gridValue a (4*s) _) = _
  have he := finite.1
  have mt := finite.2
  split at rounded
  · rename_i narrow
    simp only [Bool.and_eq_true,decide_eq_true_eq,asymmetric] at narrow
    obtain ⟨⟨down,gt,zero⟩,nz⟩ := narrow
    have sig : m = 2^52 := by simp [m,significand,zero,show x.exp ≠ 0 by omega]
    rw [sig] at bounds
    rw [sig,ite_eq_right (show ¬ up x den z = true by cases h : up x den z <;> simp_all)] at eq
    rw [half_grid _ _ _ hs,normal_grid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change gridRound a (2*s) = 2^53 at rounded
    rw [rounded]
    simp only [normalOut,↓reduceIte]
    split
    · omega
    rw [zero,show ((↑(max x.exp 1) - 1023 - 1 + 1 + 1023 : Int).toNat) = x.exp by omega]
  · rename_i wide
    change gridRound a (4*s) = m at rounded
    by_cases sub : x.exp = 0 ∨ x.exp = 1 ∧ a < 2^52*(4*s)
    · have low : 0 < a := by
        have := Nat.mul_le_mul_right (4*s) (show 1 ≤ m from p)
        omega
      have limit : a < 2^52*(4*s) := by
        rcases sub with zero|⟨_,lt⟩
        · have sig : m = x.mant := by simp [m,significand,zero]
          have := Nat.mul_le_mul_right (4*s) (show m ≤ 2^52-1 by omega)
          omega
        exact lt
      rw [show (↑(max x.exp 1) - 1023 : Int) = -1022 by omega,sub_grid (by omega) low limit,rounded]
      unfold subOut subnormalResult
      have defm : m = if x.exp = 0 then x.mant else 2^52+x.mant := rfl
      by_cases zero : x.exp = 0
      · have sig : m = x.mant := by simp [defm,zero]
        simp [sig,zero,show ¬ 2^52 ≤ x.mant by omega,show x.mant ≠ 0 by omega,show x.mant ≠ 2^52 by omega]
      have one : x.exp = 1 := by omega
      have large : 2^52 ≤ m := by rw [defm,ite_eq_right zero]; omega
      have mx : x.mant = 0 := by
        by_cases z0 : x.mant = 0
        · exact z0
        have := Nat.mul_le_mul_right (4*s) (show 2^52+1 ≤ m by rw [defm,ite_eq_right zero]; omega)
        omega
      simp [large,one,mx]
    have nonzero : x.exp ≠ 0 := by omega
    have sig : m = 2^52+x.mant := by simp [m,significand,nonzero]
    have low : 2^52*(4*s) ≤ a := by
      by_cases z0 : x.mant = 0
      · by_cases e1 : x.exp = 1
        · omega
        have ax : asymmetric x = true := by simp [asymmetric,z0,show x.exp > 1 by omega]
        have force : up x den z = true ∨ z.rem = 0 := by
          cases u : up x den z <;> simp [u,ax] at wide ⊢ <;> assumption
        rw [sig,z0,Nat.add_zero] at eq
        rcases force with upTrue|remZero
        · rw [ite_eq_left upTrue] at eq; omega
        · rw [remZero] at eq; omega
      have := Nat.mul_le_mul_right (4*s) (show 2^52+1 ≤ m by omega)
      omega
    rw [normal_grid (by omega) low (by omega) (fun _ => bounds.2.1) (by omega) (by omega),rounded]
    simp [normalOut,show m ≠ 2^53 by omega,show max x.exp 1 = x.exp by omega,
      show m % 2^52 = x.mant by omega]

theorem Output.signed {x : Binary64} {den : Nat} {z : Result}
    (h : Output x den z) (finite : x.Finite) (p : 0 < significand x) :
    roundToBinary64 (if x.sign then -magnitude x den z else magnitude x den z) = some x := by
  have parsed := h.parsed finite p
  have pos : 0 < magnitude x den z := by
    have nn : 0 ≤ magnitude x den z := by
      unfold magnitude gridValue
      apply Rat.mul_nonneg _ (Rat.le_of_lt (pow2_pos _))
      rw [Rat.div_def]
      apply Rat.mul_nonneg
      · exact Rat.natCast_nonneg
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by have := h.positive; omega)))
    by_cases zero : magnitude x den z = 0
    · rw [zero] at parsed
      simp [roundAbsBinary64] at parsed
      simp [significand,← parsed.1,← parsed.2] at p
    exact Rat.lt_of_le_of_ne nn (Ne.symm zero)
  unfold roundToBinary64
  dsimp only
  cases x with
  | mk sign e m =>
    cases sign
    · simp only [Bool.false_eq_true,↓reduceIte,absRat_of_nonneg (Rat.le_of_lt pos),parsed]
      simp [Rat.not_lt.mpr (Rat.le_of_lt pos)]
    · have neg := Rat.neg_lt_neg pos
      rw [Rat.neg_zero] at neg
      simp [absRat_neg,absRat_of_nonneg (Rat.le_of_lt pos),parsed,neg]

/-- Any decimal spelling of the emitted coefficient with its exact
    signed magnitude satisfies the writer contract. Integer spellings
    are read through the parser's separate int64 path. -/
theorem Output.fmtOk {x : Binary64} {den : Nat} {z : Result}
    (h : Output x den z) (finite : x.Finite) (p : 0 < significand x)
    {t : GlTF.Bytes} {n : NumberLexeme} (parse : parseNumber t = some (n,[]))
    (value : n.exactValue = if x.sign then -magnitude x den z else magnitude x den z) :
    Write.FmtOk t x := by
  have rounded := h.signed finite p
  rw [← value] at rounded
  rw [Write.fmtOk_iff]
  cases hi : n.intValue with
  | some i =>
    rw [exactValue_int hi] at rounded
    exact ⟨n,.int i,parse,by simp [numberValue,hi],by simp [FromJson.toDouble?,FromJson.toDouble,rounded]⟩
  | none =>
    have nz : n.mantissa ≠ 0 := by
      intro zero
      have eq : n.exactValue = 0 := by simp [NumberLexeme.exactValue,decimalValue,zero]
      rw [eq,roundToBinary64_zero] at rounded
      cases rounded
      simp [significand] at p
    exact ⟨n,.real x,parse,by simp [numberValue,hi,nz,rounded],rfl⟩

end GlTF.C.Proofs.DtoaDigits
