/-
  T4: `tg3json__f64_to_f32_widen_bits` refines `Json.castF64ToF32`.
-/
import GlTF.C.Proofs.T4F64Round
import GlTF.JsonTree

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

/-! ## Expression and statement shapes of the generated function -/

private def f32E (x : Nat) : Expr := .const (.int ⟨32, true⟩ x)
private def f32U (x : Nat) : Expr := .const (.int ⟨64, false⟩ x)

private def f32SignShr : Expr :=
  .bin .shr (some ⟨64, false⟩) (.var 0) (f32E 63)
private def f32ExpExpr : Expr :=
  .cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.var 0) (f32E 52)))
    (f32U 2047))
private def f32MantExpr : Expr :=
  .cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 0))
    (f32U 4503599627370495))
private def f32ExpEq2047 : Expr :=
  .bin .eq (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2)) (f32U 2047)
private def f32ExpEq0 : Expr :=
  .bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (f32E 0))
private def f32SetE : Stmt :=
  .set 10 (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2)) (f32E 1023))
private def f32SetM : Stmt :=
  .set 4 (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
    (f32U 4503599627370496) (.cast ⟨64, false⟩ (.var 3))))
private def f32ELt150 : Expr :=
  .bin .lt (some ⟨32, true⟩) (.var 10) (.un .neg ⟨32, true⟩ (f32E 150))
private def f32ELt126 : Expr :=
  .bin .lt (some ⟨32, true⟩) (.var 10) (.un .neg ⟨32, true⟩ (f32E 126))
private def f32EGt127 : Expr :=
  .bin .gt (some ⟨32, true⟩) (.var 10) (f32E 127)
private def f32ZeroRet : Stmt :=
  .ret (some (.bin .shl (some ⟨64, false⟩) (.var 1) (f32E 63)))

private def f32SetS : Stmt :=
  .set 11 (.un .neg ⟨32, true⟩
    (.bin .add (some ⟨32, true⟩) (.var 10) (f32E 97)))
private def f32SetQSub : Stmt :=
  .set 5 (.bin .shr (some ⟨64, false⟩) (.var 4) (.var 11))
private def f32SetRem : Stmt :=
  .set 6 (.cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 4))
    (.bin .sub (some ⟨64, false⟩)
      (.bin .shl (some ⟨64, false⟩) (f32U 1) (.var 11)) (f32U 1))))
private def f32SetHalf : Stmt :=
  .set 7 (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (f32U 1)
    (.bin .sub (some ⟨32, true⟩) (.var 11) (f32E 1))))
private def f32RoundCond : Expr :=
  .lor (.bin .gt (some ⟨64, false⟩) (.var 6) (.var 7))
    (.land (.bin .eq (some ⟨64, false⟩) (.var 6) (.var 7))
      (.bin .ne (some ⟨64, false⟩)
        (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (f32U 1))
        (.cast ⟨64, false⟩ (f32E 0))))
private def f32IncQ : Stmt :=
  .set 5 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 5))
    (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (f32E 1)))))
private def f32RoundIte : Stmt := .ite f32RoundCond f32IncQ .skip

private def f32SubMinRet : Expr :=
  .cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (.var 1) (f32E 63)))
    (.bin .shl (some ⟨64, false⟩) (f32U 897) (f32E 52)))
private def f32SubMinIte : Stmt :=
  .ite (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (f32U 8388608))
    (.ret (some f32SubMinRet)) .skip
private def f32SubZeroIte : Stmt :=
  .ite (.bin .eq (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (f32E 0)))
    f32ZeroRet .skip
private def f32SubFinalRet : Expr :=
  .cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
      (.bin .shl (some ⟨64, false⟩) (.var 1) (f32E 63))
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (f32E 52))))
    (.bin .shl (some ⟨64, false⟩)
      (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (f32U 8388607))
      (f32E 29)))
private def f32SubBody : Stmt :=
  .seq f32SetS (.seq f32SetQSub (.seq f32SetRem (.seq f32SetHalf
    (.seq f32RoundIte (.seq f32SubMinIte (.seq f32SubZeroIte
      (.seq (.set 8 (.var 5)) (.seq (.set 10 (f32E 897))
        (.seq Gen.tg3json__f64_to_f32_widen_bits_loop0
          (.ret (some f32SubFinalRet)))))))))))

private def f32SetQNorm : Stmt :=
  .set 5 (.bin .shr (some ⟨64, false⟩) (.var 4) (f32E 29))
private def f32SetRemNorm : Stmt :=
  .set 6 (.cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 4)) (f32U 536870911)))
private def f32SetHalfNorm : Stmt :=
  .set 7 (.cast ⟨64, false⟩ (f32U 268435456))
private def f32SetCarry : Stmt :=
  .seq (.set 5 (.cast ⟨64, false⟩ (f32U 8388608)))
    (.set 10 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.var 10)) (.cast ⟨32, true⟩ (f32E 1)))))
private def f32CarryIte : Stmt :=
  .ite (.bin .eq (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (f32U 16777216))
    f32SetCarry .skip
private def f32OverflowRet : Expr :=
  .cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (.var 1) (f32E 63)))
    (f32U 9218868437227405312))
private def f32OverflowIte : Stmt :=
  .ite f32EGt127 (.ret (some f32OverflowRet)) .skip
private def f32SetFbits : Stmt :=
  .set 9 (.cast ⟨64, false⟩ (.bin .add (some ⟨32, true⟩) (.var 10) (f32E 127)))
private def f32NormFinalRet : Expr :=
  .cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
    (.bin .bor (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩) (.var 1) (f32E 63)))
      (.bin .shl (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (f32U 896))
        (f32E 52)))
    (.bin .shl (some ⟨64, false⟩)
      (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (f32U 8388607))
      (f32E 29)))
private def f32NormBody : Stmt :=
  .seq f32SetQNorm (.seq f32SetRemNorm (.seq f32SetHalfNorm
    (.seq f32RoundIte (.seq f32CarryIte (.seq f32OverflowIte
      (.seq f32SetFbits (.ret (some f32NormFinalRet))))))))

private def f32Body : Stmt :=
  .seq (.set 1 f32SignShr)
    (.seq (.set 2 f32ExpExpr)
      (.seq (.set 3 f32MantExpr)
        (.seq (.ite f32ExpEq2047 (.ret (some (.var 0))) .skip)
          (.seq (.ite f32ExpEq0 f32ZeroRet .skip)
            (.seq f32SetE
              (.seq f32SetM
                (.seq (.ite f32ELt150 f32ZeroRet .skip)
                  (.seq (.ite f32ELt126 f32SubBody .skip)
                    f32NormBody))))))))

theorem f32_body_eq : Gen.tg3json__f64_to_f32_widen_bits.body = f32Body := rfl

/-! ## Pure bit and rounding facts -/

private def bitSign (z : Nat) : Nat := z / 2 ^ 63
private def bitExp (z : Nat) : Nat := (z / 2 ^ 52) % 2048
private def bitMant (z : Nat) : Nat := z % 2 ^ 52

private theorem bits_decomp (z : Nat) (hz : z < 2 ^ 64) :
    bitSign z < 2 ∧ bitExp z < 2048 ∧ bitMant z < 2 ^ 52 ∧
      z = bitSign z * 2 ^ 63 + bitExp z * 2 ^ 52 + bitMant z := by
  unfold bitSign bitExp bitMant
  omega

private theorem toBits_ofBits_of_lt {z : Nat} (hz : z < 2 ^ 64) :
    Binary64.toBits (Binary64.ofBits z) = z := by
  obtain ⟨hs2, he2, hm, hzdecomp⟩ := bits_decomp z hz
  unfold Binary64.toBits Binary64.ofBits
  have hsign : (decide (z / 2 ^ 63 % 2 = 1)) = (decide (bitSign z = 1)) := by
    unfold bitSign
    have : z / 2 ^ 63 % 2 = z / 2 ^ 63 := Nat.mod_eq_of_lt (by omega)
    rw [this]
  simp only [hsign]
  by_cases h1 : bitSign z = 1
  · have hd : decide (bitSign z = 1) = true := decide_eq_true h1
    simp only [hd, if_true]
    have hb1 : bitSign z * 2 ^ 63 = 2 ^ 63 := by rw [h1]
    have hb2 : bitExp z = (z / 2 ^ 52) % 2048 := rfl
    have hm2 : bitMant z = z % 2 ^ 52 := rfl
    omega
  · have hd : decide (bitSign z = 1) = false := decide_eq_false h1
    have h0 : bitSign z = 0 := by omega
    simp only [hd, Bool.false_eq_true, if_false]
    omega

private theorem normSubF32Aux_gt (n e m : Nat) :
    (normSubF32Aux n e m).1 ≤ e := by
  induction n generalizing e m with
  | zero => simp [normSubF32Aux]
  | succ n ih =>
    simp only [normSubF32Aux]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (e - 1) (m * 2)) (Nat.sub_le e 1)

private theorem f32WidenBits_lt (b : Nat) : f32WidenBits b < 2 ^ 64 := by
  unfold f32WidenBits
  dsimp only
  have hsign : (b / 2 ^ 31) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hexp : (b / 2 ^ 23) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hmant : b % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have hr1 : (normSubF32Aux 23 897 (b % 2 ^ 23)).1 ≤ 897 :=
    normSubF32Aux_gt 23 897 (b % 2 ^ 23)
  have hr2 : (normSubF32Aux 23 897 (b % 2 ^ 23)).2 % 2 ^ 23 < 2 ^ 23 :=
    Nat.mod_lt _ (by decide)
  split
  · omega
  · rename_i hne255
    split
    · split
      · omega
      · omega
    · omega


private theorem ratFloorParts_pow2_neg (N k : Nat) :
    (ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).1 = N / 2 ^ k ∧
    ((ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).2.1 : Rat) /
        ((ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).2.2 : Rat) =
      ((N % 2 ^ k : Nat) : Rat) / ((2 ^ k : Nat) : Rat) ∧
    0 < (ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).2.2 ∧
    (ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).2.1 <
      (ratFloorParts ((N : Rat) * pow2 (-(k : Int)))).2.2 := by
  let q : Rat := (N : Rat) * pow2 (-(k : Int))
  let p := ratFloorParts q
  have hq0 : 0 ≤ q := Rat.mul_nonneg (rat_natCast_nonneg N) (Rat.le_of_lt (pow2_pos _))
  have hdec := rat_floor_decomp hq0
  have hp1 : p.1 = Nat.div q.num.toNat q.den := rfl
  have hp2 : p.2.1 = Nat.mod q.num.toNat q.den := rfl
  have hp3 : p.2.2 = q.den := rfl
  have hp2pos : 0 < p.2.2 := by rw [hp3]; exact q.den_pos
  have hplt : p.2.1 < p.2.2 := by
    have := hdec.2
    rw [← hp2, ← hp3] at this
    exact this
  have hqdec : q = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have := hdec.1
    rw [← hp1, ← hp2, ← hp3] at this
    exact this
  have hpow : pow2 (-(k : Int)) = (((2 ^ k : Nat) : Rat))⁻¹ := by
    have hmul := pow2_mul_neg ((k : Nat) : Int)
    rw [pow2_natCast_eq k] at hmul
    exact (Rat.inv_eq_of_mul_eq_one hmul).symm
  have hqdiv : q = ((N : Rat) / ((2 ^ k : Nat) : Rat)) := by
    unfold q
    rw [hpow, Rat.div_def]
  have hdpos : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  have hdne : (2 ^ k : Nat) ≠ 0 := Nat.ne_of_gt hdpos
  have hqalt : q = (((N / 2 ^ k : Nat) : Rat) +
      (((N % 2 ^ k : Nat) : Rat) / ((2 ^ k : Nat) : Rat))) := by
    rw [hqdiv]
    exact nat_div_mod_rat N (2 ^ k) hdne
  have hrR : (N % 2 ^ k : Nat) < 2 ^ k := Nat.mod_lt N hdpos
  have huniq := rat_floor_decomp_unique (s := q) (q := p.1) (r := p.2.1) (d := p.2.2)
    (q' := N / 2 ^ k) (r' := N % 2 ^ k) (d' := 2 ^ k)
    hp2pos hdpos hplt hrR hqdec hqalt
  exact ⟨huniq.1, huniq.2, hp2pos, hplt⟩

private theorem roundQuotRem_of_frac_lt_half {q r d : Nat} (hd : 0 < d)
    (hlt : (r : Rat) / (d : Rat) < (1 : Rat) / (2 : Rat)) :
    roundQuotRem q r d = q := by
  have hdr : (0 : Rat) < (d : Rat) := rat_natCast_pos (Nat.ne_of_gt hd)
  have hlt2 : ((r : Rat) / (d : Rat)) * 2 < ((1 : Rat) / (2 : Rat)) * 2 :=
    (Rat.mul_lt_mul_right (by decide : (0 : Rat) < 2)).mpr hlt
  have hhalf : ((1 : Rat) / (2 : Rat)) * 2 = 1 := by
    rw [show ((1 : Rat) / (2 : Rat)) = 1 * (2 : Rat)⁻¹ from rfl]
    rw [Rat.mul_assoc, Rat.inv_mul_cancel (2 : Rat) (by decide), Rat.mul_one]
  rw [hhalf] at hlt2
  have hEq : ((2 * r : Nat) : Rat) / (d : Rat) =
      ((r : Rat) / (d : Rat)) * 2 := by
    have h2n : ((2 * r : Nat) : Rat) = (2 : Rat) * (r : Rat) := by
      rw [rat_natCast_mul]; rfl
    rw [h2n, Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (2 : Rat)]
  have hfrac : ((2 * r : Nat) : Rat) / (d : Rat) < 1 := by rw [hEq]; exact hlt2
  have h2r : 2 * r < d := by
    have h' := (Rat.div_lt_iff hdr).mp hfrac
    rw [Rat.one_mul] at h'
    exact rat_natCast_lt_iff.mpr h'
  unfold roundQuotRem
  rw [if_pos h2r]


private def bitMag (z : Nat) : Rat :=
  if bitExp z = 0 then (bitMant z : Rat) * pow2 (-1074)
  else (((2 ^ 52 : Nat) : Rat) + (bitMant z : Rat)) * pow2 ((bitExp z : Int) - 1075)

private theorem absRat_signed_mul (s : Bool) (m p : Rat) (hm : 0 ≤ m) (hp : 0 < p) :
    absRat ((if s then (-1 : Rat) else 1) * m * p) = m * p := by
  cases s with
  | false =>
    simp only [Bool.false_eq_true, if_false, Rat.one_mul]
    exact absRat_of_nonneg (Rat.mul_nonneg hm (Rat.le_of_lt hp))
  | true =>
    simp only [if_true]
    have hneg : ((-1 : Rat) * m * p) = -(m * p) := by
      simp [Rat.neg_mul, Rat.mul_assoc]
    rw [hneg, absRat_neg]
    exact absRat_of_nonneg (Rat.mul_nonneg hm (Rat.le_of_lt hp))

private theorem absRat_toRat_ofBits (z : Nat) :
    absRat (Binary64.ofBits z).toRat = bitMag z := by
  unfold bitMag bitExp bitMant Binary64.toRat Binary64.ofBits
  dsimp only
  by_cases hb : (z / 2 ^ 52) % 2048 = 0
  · simp only [hb, if_true]
    refine absRat_signed_mul (decide (z / 2 ^ 63 % 2 = 1))
      ((z % 2 ^ 52 : Nat) : Rat) (pow2 (-1074)) (rat_natCast_nonneg _) (pow2_pos _)
  · simp only [hb, if_false]
    have h52 : (0 : Rat) ≤ 2 ^ 52 := by decide
    refine absRat_signed_mul (decide (z / 2 ^ 63 % 2 = 1))
      (2 ^ 52 + ((z % 2 ^ 52 : Nat) : Rat))
      (pow2 ((((z / 2 ^ 52) % 2048 : Nat) : Int) - 1075))
      (Rat.add_nonneg h52 (rat_natCast_nonneg _)) (pow2_pos _)

private theorem rat_scale_bounds {M : Nat} {e : Int}
    (hlo : 2 ^ 52 ≤ M) (hhi : M < 2 ^ 53) :
    pow2 e ≤ (M : Rat) * pow2 (e - 52) ∧
      (M : Rat) * pow2 (e - 52) < pow2 (e + 1) := by
  have hp : 0 < pow2 (e - 52) := pow2_pos _
  constructor
  · have h1 : ((2 ^ 52 : Nat) : Rat) ≤ (M : Rat) := rat_natCast_le hlo
    have hm := rat_mul_le_mul_right hp h1
    rw [← pow2_natCast_eq 52] at hm
    have hpow : pow2 ((52 : Nat) : Int) * pow2 (e - 52) = pow2 e := by
      rw [← pow2_add]
      congr 1
      omega
    rwa [hpow] at hm
  · have h1 : (M : Rat) < ((2 ^ 53 : Nat) : Rat) := rat_natCast_lt hhi
    have hm := (Rat.mul_lt_mul_right hp).mpr h1
    rw [← pow2_natCast_eq 53] at hm
    have hpow : pow2 ((53 : Nat) : Int) * pow2 (e - 52) = pow2 (e + 1) := by
      rw [← pow2_add]
      congr 1
      omega
    rwa [hpow] at hm


private theorem two_pow_succ' (k : Nat) : 2 ^ (k + 1) = 2 ^ k * 2 :=
  Nat.pow_succ 2 k

private theorem mul_two_mul_pow2 (m k : Nat) : (m * 2) * 2 ^ k = m * 2 ^ (k + 1) := by
  calc (m * 2) * 2 ^ k = m * (2 * 2 ^ k) := Nat.mul_assoc m 2 (2 ^ k)
    _ = m * (2 ^ k * 2) := by rw [Nat.mul_comm 2 (2 ^ k)]
    _ = (m * 2 ^ k) * 2 := (Nat.mul_assoc m (2 ^ k) 2).symm
    _ = m * 2 ^ (k + 1) := by rw [two_pow_succ' k, Nat.mul_assoc]

private theorem exists_top_bit : ∀ (n m : Nat), 0 < m → m < 2 ^ (n + 1) →
    ∃ k, k ≤ n ∧ 2 ^ n ≤ m * 2 ^ k ∧ m * 2 ^ k < 2 ^ (n + 1) ∧
      (∀ j, j < k → m * 2 ^ j < 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro m h1 h2
    have hm : m = 1 := by omega
    subst hm
    exact ⟨0, by omega, by simp, by simp, fun j hj => by omega⟩
  | succ n ih =>
    intro m h1 h2
    by_cases hge : 2 ^ (n + 1) ≤ m
    · refine ⟨0, by omega, by simpa using hge, by simpa using h2, fun j hj => by omega⟩
    · have hlt : m < 2 ^ (n + 1) := by omega
      obtain ⟨k, hk, hlo, hhi, hmin⟩ := ih m h1 hlt
      have hmul : m * 2 ^ (k + 1) = (m * 2 ^ k) * 2 := by
        rw [two_pow_succ', Nat.mul_assoc]
      refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
      · rw [hmul]
        have := Nat.mul_le_mul_right 2 hlo
        rwa [← two_pow_succ' n] at this
      · rw [hmul]
        have h2' : (m * 2 ^ k) * 2 < 2 ^ (n + 1) * 2 :=
          Nat.mul_lt_mul_of_pos_right hhi (by decide)
        rw [← two_pow_succ' (n + 1)] at h2'
        rw [show n + 2 = n + 1 + 1 by omega]
        exact h2'
      · intro j hj
        cases j with
        | zero => simpa using hlt
        | succ j' =>
          have hj' : j' < k := by omega
          have h := hmin j' hj'
          have h2' : (m * 2 ^ j') * 2 < 2 ^ n * 2 :=
            Nat.mul_lt_mul_of_pos_right h (by decide)
          have hmul2 : m * 2 ^ (j' + 1) = (m * 2 ^ j') * 2 := by
            rw [two_pow_succ', Nat.mul_assoc]
          rw [hmul2]
          rw [← two_pow_succ' n] at h2'
          exact h2'

private theorem normSubF32Aux_eq_of_shift (n e m k : Nat)
    (hk : k ≤ n)
    (hlo : 2 ^ 23 ≤ m * 2 ^ k) (hhi : m * 2 ^ k < 2 ^ 24)
    (hmin : ∀ j, j < k → m * 2 ^ j < 2 ^ 23) :
    normSubF32Aux n e m = (e - k, m * 2 ^ k) := by
  induction k generalizing n e m with
  | zero =>
    have hm : 2 ^ 23 ≤ m := by simpa using hlo
    cases n with
    | zero =>
      simp only [normSubF32Aux]
      simp
    | succ n' =>
      simp only [normSubF32Aux]
      rw [if_pos hm]
      simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hm0 : m < 2 ^ 23 := by have := hmin 0 (by omega); simpa using this
      simp only [normSubF32Aux]
      rw [if_neg (by omega : ¬ 2 ^ 23 ≤ m)]
      have hmul : (m * 2) * 2 ^ k = m * 2 ^ (k + 1) := mul_two_mul_pow2 m k
      have hk' : k ≤ n' := by omega
      have hlo' : 2 ^ 23 ≤ (m * 2) * 2 ^ k := by rw [hmul]; exact hlo
      have hhi' : (m * 2) * 2 ^ k < 2 ^ 24 := by rw [hmul]; exact hhi
      have hmin' : ∀ j, j < k → (m * 2) * 2 ^ j < 2 ^ 23 := by
        intro j hj
        have hmulj : (m * 2) * 2 ^ j = m * 2 ^ (j + 1) := mul_two_mul_pow2 m j
        rw [hmulj]
        exact hmin (j + 1) (by omega)
      rw [ih n' (e - 1) (m * 2) hk' hlo' hhi' hmin']
      rw [show e - 1 - k = e - (k + 1) by omega, hmul]

private theorem or_pack_f32 (s a m : Nat) (hs : s < 2) (ha : a < 2 ^ 11) (hm : m < 2 ^ 23) :
    ((s * 2 ^ 63) ||| (a * 2 ^ 52)) ||| (m * 2 ^ 29) =
      s * 2 ^ 63 + a * 2 ^ 52 + m * 2 ^ 29 := by
  have hlow1 : a * 2 ^ 52 < 2 ^ 63 := by
    have h := Nat.mul_lt_mul_of_pos_right ha (by decide : 0 < 2 ^ 52)
    rw [← Nat.pow_add] at h
    simpa using h
  have hlow2 : m * 2 ^ 29 < 2 ^ 52 := by
    have h := Nat.mul_lt_mul_of_pos_right hm (by decide : 0 < 2 ^ 29)
    rw [← Nat.pow_add] at h
    simpa using h
  have hlow3 : a * 2 ^ 52 + m * 2 ^ 29 < 2 ^ 63 := by
    have ha' : a ≤ 2 ^ 11 - 1 := by omega
    have hm' : m ≤ 2 ^ 23 - 1 := by omega
    have hle : a * 2 ^ 52 + m * 2 ^ 29 ≤
        (2 ^ 11 - 1) * 2 ^ 52 + (2 ^ 23 - 1) * 2 ^ 29 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha') (Nat.mul_le_mul_right _ hm')
    have hnum : (2 ^ 11 - 1) * 2 ^ 52 + (2 ^ 23 - 1) * 2 ^ 29 < 2 ^ 63 := by decide
    exact Nat.lt_of_le_of_lt hle hnum
  rw [Nat.or_assoc, or_mul_pow_add a (m * 2 ^ 29) 52 hlow2,
    or_mul_pow_add s (a * 2 ^ 52 + m * 2 ^ 29) 63 hlow3]
  rw [Nat.add_assoc]


private theorem f32WidenBits_zero (s : Nat) (hs : s < 2) :
    f32WidenBits (s * 2 ^ 31) = s * 2 ^ 63 := by
  unfold f32WidenBits
  dsimp only
  have hsign : (s * 2 ^ 31 / 2 ^ 31) % 2 = s := by omega
  have hexp : (s * 2 ^ 31 / 2 ^ 23) % 256 = 0 := by omega
  have hmant : s * 2 ^ 31 % 2 ^ 23 = 0 := by omega
  simp only [hsign, hexp, hmant]
  simp

private theorem f32WidenBits_special (s : Nat) (hs : s < 2) (mag : Nat)
    (hlo : 1 ≤ mag) (hhi : mag < 2 ^ 31) :
    let b := mag + s * 2 ^ 31
    f32WidenBits b =
      if (mag / 2 ^ 23) % 256 = 255 then (s * 2 ^ 63 + 2047 * 2 ^ 52)
      else if (mag / 2 ^ 23) % 256 = 0 then
        s * 2 ^ 63 + (normSubF32Aux 23 897 mag).1 * 2 ^ 52 +
          ((normSubF32Aux 23 897 mag).2 % 2 ^ 23) * 2 ^ 29
      else s * 2 ^ 63 + ((mag / 2 ^ 23) % 256 + 896) * 2 ^ 52 +
          (mag % 2 ^ 23) * 2 ^ 29 := by
  intro b
  unfold f32WidenBits
  dsimp only
  have hsign : (b / 2 ^ 31) % 2 = s := by omega
  have hexp : (b / 2 ^ 23) % 256 = (mag / 2 ^ 23) % 256 := by omega
  have hmant : b % 2 ^ 23 = mag % 2 ^ 23 := by omega
  rw [hsign, hexp, hmant]
  by_cases h255 : (mag / 2 ^ 23) % 256 = 255
  · simp [h255]
  · by_cases h0 : (mag / 2 ^ 23) % 256 = 0
    · have hm23 : mag < 2 ^ 23 := by omega
      have hmant2 : mag % 2 ^ 23 = mag := by omega
      have hne : mag ≠ 0 := by omega
      simp [h255, h0, hmant2, hne]
    · simp [h255, h0]


private theorem pow2_lt_of_lt {a b : Int} (hab : a < b) : pow2 a < pow2 b := by
  have hsplit : b = (a + 1) + (b - (a + 1)) := by omega
  have hge1 : 1 ≤ pow2 (b - (a + 1)) := pow2_ge_one_of_nonneg (by omega)
  have hpos : 0 < pow2 (a + 1) := pow2_pos _
  have hmul : pow2 (a + 1) ≤ pow2 (a + 1) * pow2 (b - (a + 1)) := by
    have h := rat_mul_le_mul_right hpos hge1
    rw [Rat.one_mul, Rat.mul_comm (pow2 (b - (a + 1))) (pow2 (a + 1))] at h
    exact h
  have htrans := rat_lt_le_trans (pow2_lt_succ a) hmul
  have hprod : pow2 (a + 1) * pow2 (b - (a + 1)) = pow2 b := by
    rw [← pow2_add]
    congr 1
    omega
  rwa [hprod] at htrans

private theorem pow2_neg_one : pow2 (-1 : Int) = (1 : Rat) / 2 := by
  have h : (-1 : Int) = Int.negSucc 0 := rfl
  rw [h, pow2_negSucc]
  rw [Rat.div_def, Rat.one_mul]
  simp [twoPow]

private theorem one_lt_f32RoundThreshold : (1 : Rat) < f32RoundThreshold := by
  unfold f32RoundThreshold
  have hnat : 1 < (2 ^ 25 - 1) * 2 ^ 103 := by decide
  have hrat : ((1 : Nat) : Rat) < (((2 ^ 25 - 1) * 2 ^ 103 : Nat) : Rat) :=
    rat_natCast_lt hnat
  rw [rat_natCast_mul] at hrat
  have h103eq : (((2 ^ 103 : Nat) : Rat)) = pow2 (103 : Int) :=
    (pow2_natCast_eq 103).symm
  rw [h103eq] at hrat
  simpa [f32RoundThreshold] using hrat

private theorem ratFloorParts_decomp {q : Rat} (hq : 0 ≤ q) :
    q = ((ratFloorParts q).1 : Rat) +
          ((ratFloorParts q).2.1 : Rat) / ((ratFloorParts q).2.2 : Rat) ∧
      0 < (ratFloorParts q).2.2 ∧
      (ratFloorParts q).2.1 < (ratFloorParts q).2.2 := by
  let p := ratFloorParts q
  have hdec := rat_floor_decomp hq
  have hp1 : p.1 = Nat.div q.num.toNat q.den := rfl
  have hp2 : p.2.1 = Nat.mod q.num.toNat q.den := rfl
  have hp3 : p.2.2 = q.den := rfl
  have hqeq : q = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
    have h := hdec.1
    rw [← hp1, ← hp2, ← hp3] at h
    exact h
  have hplt : p.2.1 < p.2.2 := by
    have h := hdec.2
    rw [← hp2, ← hp3] at h
    exact h
  have hp2pos : 0 < p.2.2 := by rw [hp3]; exact q.den_pos
  exact ⟨hqeq, hp2pos, hplt⟩

private theorem rat_frac_lt_half_of {a k : Nat} (h : 2 * a < 2 ^ k) :
    (a : Rat) / ((2 ^ k : Nat) : Rat) < (1 : Rat) / 2 := by
  have hdpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdR : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.ne_of_gt hdpos)
  have hnum : ((2 * a : Nat) : Rat) / ((2 ^ k : Nat) : Rat) < 1 := by
    refine (Rat.div_lt_iff hdR).mpr ?_
    have h' : ((2 * a : Nat) : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_lt h
    rwa [Rat.one_mul]
  have hEq : ((2 * a : Nat) : Rat) / ((2 ^ k : Nat) : Rat) =
      2 * ((a : Rat) / ((2 ^ k : Nat) : Rat)) := by
    have h2n : ((2 * a : Nat) : Rat) = (2 : Rat) * (a : Rat) := by
      rw [rat_natCast_mul]; rfl
    rw [h2n, Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have hmul : ((a : Rat) / ((2 ^ k : Nat) : Rat)) * 2 < 1 := by
    rw [Rat.mul_comm]
    rwa [hEq] at hnum
  exact (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr hmul

private theorem roundAbsBinary32Bits_zero_of_lt (q : Rat) (hq0 : 0 ≤ q)
    (hlt : q < pow2 (-150 : Int)) : roundAbsBinary32Bits q = 0 := by
  unfold roundAbsBinary32Bits
  by_cases hqle : q ≤ 0
  · rw [if_pos hqle]
  · have hqne : q ≠ 0 := by intro h; apply hqle; rw [h]; exact (Rat.le_refl : (0 : Rat) ≤ 0)
    have hqpos : 0 < q := Rat.lt_of_le_of_ne hq0 (Ne.symm hqne)
    have hA1 : pow2 (-150 : Int) ≤ 1 := by
      have := pow2_mono (by decide : (-150 : Int) ≤ 0)
      simpa [pow2_zero] using this
    have hA_lt_thr : pow2 (-150 : Int) < f32RoundThreshold :=
      rat_le_lt_trans hA1 one_lt_f32RoundThreshold
    have hq_thr : q < f32RoundThreshold := rat_lt_trans hlt hA_lt_thr
    have hthr : ¬ f32RoundThreshold ≤ q := Rat.not_le.mpr hq_thr
    have hsmall : ¬ pow2 (-126 : Int) ≤ q := by
      apply Rat.not_le.mpr
      exact rat_lt_trans hlt (pow2_lt_of_lt (by decide))
    rw [if_neg hqle, if_neg hthr, if_neg hsmall]
    dsimp only
    let s := q * pow2 (149 : Int)
    let p := ratFloorParts s
    have hs0 : 0 ≤ s := Rat.mul_nonneg hq0 (Rat.le_of_lt (pow2_pos _))
    have hs_half : s < (1 : Rat) / 2 := by
      have hm := (Rat.mul_lt_mul_right (pow2_pos (149 : Int))).mpr hlt
      have hpow : pow2 (-150 : Int) * pow2 (149 : Int) = (1 : Rat) / 2 := by
        rw [← pow2_add]
        have he : (-150 : Int) + 149 = -1 := by decide
        rw [he, pow2_neg_one]
      rw [hpow] at hm
      exact hm
    have hhalf_lt_one : ((1 : Rat) / 2) < ((1 : Nat) : Rat) := by
      rw [rat_natCast_one]
      have h12 : (1 : Rat) < ((2 : Nat) : Rat) := by
        simpa using rat_natCast_lt (by decide : (1 : Nat) < 2)
      have h : (1 : Rat) / ((2 : Nat) : Rat) < (1 : Rat) := by
        refine (Rat.div_lt_iff (by decide : (0 : Rat) < ((2 : Nat) : Rat))).mpr ?_
        rwa [Rat.one_mul]
      simpa using h
    have hs1 : s < ((1 : Nat) : Rat) := rat_lt_trans hs_half hhalf_lt_one
    have hp1lt : p.1 < 1 := by
      have := ratFloorParts_lt_of_lt (q := s) (k := 1) hs0 hs1
      exact this
    have hp1 : p.1 = 0 := by omega
    obtain ⟨hdec, hp2pos, hplt⟩ := ratFloorParts_decomp hs0
    have hfrac_eq : ((p.2.1 : Rat) / (p.2.2 : Rat)) = s := by
      have h := hdec
      change s = (p.1 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) at h
      rw [hp1] at h
      have h2 : (0 : Rat) + ((p.2.1 : Rat) / (p.2.2 : Rat)) = s := h.symm
      rw [Rat.zero_add] at h2
      exact h2
    have hfrac : ((p.2.1 : Rat) / (p.2.2 : Rat)) < (1 : Rat) / 2 := by
      rw [hfrac_eq]; exact hs_half
    have hr : roundQuotRem p.1 p.2.1 p.2.2 = 0 := by
      have h0 := roundQuotRem_of_frac_lt_half (q := p.1) hp2pos hfrac
      rw [h0, hp1]
    change (if roundQuotRem p.1 p.2.1 p.2.2 = 0 then (0 : Nat)
      else if 2 ^ 23 ≤ roundQuotRem p.1 p.2.1 p.2.2 then 0x00800000
      else roundQuotRem p.1 p.2.1 p.2.2) = 0
    rw [hr]
    rfl


private def rndShift (M k : Nat) : Nat :=
  roundQuotRem (M / 2 ^ k) (M % 2 ^ k) (2 ^ k)

private def subSpecBits (M k : Nat) : Nat :=
  let m := rndShift M k
  if m = 0 then 0 else if 2 ^ 23 ≤ m then 2 ^ 23 else m

private theorem roundAbs_subnormal_spec (M k : Nat)
    (hMlo : 2 ^ 52 ≤ M) (hMhi : M < 2 ^ 53) (hk30 : 30 ≤ k) (hk53 : k ≤ 53) :
    roundAbsBinary32Bits ((M : Rat) * pow2 (-((k : Int) + 149))) =
      subSpecBits M k := by
  let e : Int := -((k : Int) + 97)
  have hq_eq : ((M : Rat) * pow2 (-((k : Int) + 149))) =
      (M : Rat) * pow2 (e - 52) := by
    have hArg : -((k : Int) + 149) = (-((k : Int) + 97)) - 52 := by omega
    change (M : Rat) * pow2 (-((k : Int) + 149)) =
      (M : Rat) * pow2 ((-((k : Int) + 97)) - 52)
    rw [hArg]
  have hMpos : 0 < M := by omega
  have hqpos : 0 < (M : Rat) * pow2 (-((k : Int) + 149)) :=
    Rat.mul_pos (rat_natCast_pos (Nat.ne_of_gt hMpos)) (pow2_pos _)
  have hq126 : (M : Rat) * pow2 (-((k : Int) + 149)) < pow2 (-126 : Int) := by
    rw [hq_eq]
    have hup := (rat_scale_bounds (e := e) hMlo hMhi).2
    have he1 : e + 1 ≤ -126 := by unfold e; omega
    exact rat_lt_le_trans hup (pow2_mono he1)
  have hq_thr : (M : Rat) * pow2 (-((k : Int) + 149)) < f32RoundThreshold := by
    have hq1 : (M : Rat) * pow2 (-((k : Int) + 149)) < 1 := by
      have h126_1 : pow2 (-126 : Int) ≤ 1 := by
        have := pow2_mono (by decide : (-126 : Int) ≤ 0)
        simpa [pow2_zero] using this
      exact rat_lt_le_trans hq126 h126_1
    exact rat_lt_trans hq1 one_lt_f32RoundThreshold
  unfold roundAbsBinary32Bits
  rw [if_neg (Rat.not_le.mpr hqpos),
    if_neg (Rat.not_le.mpr hq_thr),
    if_neg (Rat.not_le.mpr hq126)]
  dsimp only
  let sc := (M : Rat) * pow2 (-((k : Int) + 149)) * pow2 (149 : Int)
  let p := ratFloorParts sc
  have hsc_eq : sc = (M : Rat) * pow2 (-(k : Int)) := by
    unfold sc
    rw [Rat.mul_assoc]
    have hpow : pow2 (-((k : Int) + 149)) * pow2 (149 : Int) = pow2 (-(k : Int)) := by
      rw [← pow2_add]
      congr 1
      omega
    rw [hpow]
  have hfc := ratFloorParts_pow2_neg M k
  have hfc' := hfc
  -- rewrite sc to the form used by ratFloorParts_pow2_neg
  have hp_eq : p = ratFloorParts ((M : Rat) * pow2 (-(k : Int))) := by
    unfold p; rw [hsc_eq]
  have hp1 : p.1 = M / 2 ^ k := by
    rw [hp_eq]; exact hfc'.1
  have hfrac : ((p.2.1 : Rat) / (p.2.2 : Rat)) =
      ((M % 2 ^ k : Nat) : Rat) / ((2 ^ k : Nat) : Rat) := by
    rw [hp_eq]; exact hfc'.2.1
  have hp2pos : 0 < p.2.2 := by rw [hp_eq]; exact hfc'.2.2.1
  have hplt : p.2.1 < p.2.2 := by rw [hp_eq]; exact hfc'.2.2.2
  have hkpos : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  have hmodlt : M % 2 ^ k < 2 ^ k := Nat.mod_lt M hkpos
  have hround : roundQuotRem p.1 p.2.1 p.2.2 = rndShift M k := by
    unfold rndShift
    have h := roundQuotRem_eq_of_frac_eq (q := M / 2 ^ k) hp2pos hkpos hplt hmodlt hfrac
    rw [hp1]
    exact h
  change (if roundQuotRem p.1 p.2.1 p.2.2 = 0 then (0 : Nat)
    else if 2 ^ 23 ≤ roundQuotRem p.1 p.2.1 p.2.2 then 0x00800000
    else roundQuotRem p.1 p.2.1 p.2.2) = subSpecBits M k
  rw [hround]
  unfold subSpecBits
  have hconst : (0x00800000 : Nat) = 2 ^ 23 := by decide
  rw [hconst]


private def normSpecBits (M f : Nat) : Nat :=
  let m := rndShift M 29
  if m = 2 ^ 24 then
    if f + 1 > 254 then 0x7f800000 else (f + 1) * 2 ^ 23
  else
    if f > 254 then 0x7f800000 else f * 2 ^ 23 + (m % 2 ^ 23)

private theorem rndShift_29_eq_two24 {M : Nat}
    (hMlo : 2 ^ 52 ≤ M) (hMhi : M < 2 ^ 53) :
    rndShift M 29 = 2 ^ 24 ↔ 2 ^ 53 - 2 ^ 28 ≤ M := by
  unfold rndShift roundQuotRem
  have hdpos : (0 : Nat) < 2 ^ 29 := by decide
  have hqlo : 2 ^ 23 ≤ M / 2 ^ 29 := by omega
  have hqhi : M / 2 ^ 29 < 2 ^ 24 := by omega
  have hrlt : M % 2 ^ 29 < 2 ^ 29 := Nat.mod_lt _ hdpos
  by_cases h1 : 2 * (M % 2 ^ 29) < 2 ^ 29
  · rw [if_pos h1]
    constructor
    · intro heq; omega
    · intro hge; omega
  · rw [if_neg h1]
    by_cases h2 : 2 ^ 29 < 2 * (M % 2 ^ 29)
    · rw [if_pos h2]
      constructor
      · intro heq; omega
      · intro hge; omega
    · rw [if_neg h2]
      have htie : 2 * (M % 2 ^ 29) = 2 ^ 29 := by omega
      have hrem : M % 2 ^ 29 = 2 ^ 28 := by omega
      by_cases hodd : (M / 2 ^ 29) % 2 = 0
      · rw [if_pos hodd]
        constructor
        · intro heq; omega
        · intro hge; omega
      · rw [if_neg hodd]
        constructor
        · intro heq; omega
        · intro hge; omega


private theorem rat_le_of_mul_le_mul_right {a b p : Rat} (hp : 0 < p) (h : a * p ≤ b * p) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Rat.not_le.mp hab
    have hm := (Rat.mul_lt_mul_right hp).mpr hlt
    exact False.elim ((Rat.not_lt.mpr h) hm)

private theorem rat_lt_of_mul_lt_mul_right {a b p : Rat} (hp : 0 < p) (h : a * p < b * p) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := Rat.not_lt.mp hab
    have hm := rat_mul_le_mul_right hp hle
    exact False.elim ((Rat.not_lt.mpr hm) h)

private theorem pow2_127_lt_f32RoundThreshold :
    pow2 (127 : Int) < f32RoundThreshold := by
  unfold f32RoundThreshold
  change pow2 ((127 : Nat) : Int) < ((2 ^ 25 - 1 : Nat) : Rat) * pow2 ((103 : Nat) : Int)
  rw [pow2_natCast_eq 127, pow2_natCast_eq 103]
  have hnat : 2 ^ 127 < (2 ^ 25 - 1) * 2 ^ 103 := by decide
  have hrat := rat_natCast_lt hnat
  rw [rat_natCast_mul] at hrat
  exact hrat

private theorem f32RoundThreshold_eq_shift75 :
    f32RoundThreshold = ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) * pow2 (75 : Int) := by
  unfold f32RoundThreshold
  change ((2 ^ 25 - 1 : Nat) : Rat) * pow2 ((103 : Nat) : Int) =
    ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) * pow2 ((75 : Nat) : Int)
  have hpow : (2 ^ 103 : Nat) = 2 ^ 28 * 2 ^ 75 := (Nat.pow_add 2 28 75).symm
  rw [pow2_natCast_eq 103, pow2_natCast_eq 75, hpow, rat_natCast_mul]
  have hprod : (((2 ^ 25 - 1 : Nat) : Rat) * ((2 ^ 28 : Nat) : Rat)) =
      ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) := by
    rw [← rat_natCast_mul]
  rw [← Rat.mul_assoc, hprod]


private theorem f32RoundThreshold_lt_pow128 :
    f32RoundThreshold < pow2 (128 : Int) := by
  unfold f32RoundThreshold
  change ((2 ^ 25 - 1 : Nat) : Rat) * pow2 ((103 : Nat) : Int) <
    pow2 ((128 : Nat) : Int)
  rw [pow2_natCast_eq 103, pow2_natCast_eq 128]
  have hnat : (2 ^ 25 - 1) * 2 ^ 103 < 2 ^ 128 := by decide
  have hrat := rat_natCast_lt hnat
  rw [rat_natCast_mul] at hrat
  exact hrat


private theorem f32RoundThreshold_lt_roundThreshold :
    f32RoundThreshold < roundThreshold := by
  have h1 : f32RoundThreshold < pow2 (128 : Int) := f32RoundThreshold_lt_pow128
  have h2 : pow2 (128 : Int) < pow2 (1023 : Int) := pow2_lt_of_lt (by decide)
  have h3 : pow2 (1023 : Int) < roundThreshold := by
    unfold roundThreshold
    change pow2 ((1023 : Nat) : Int) <
      ((2 ^ 53 - 1 : Nat) : Rat) * pow2 ((971 : Nat) : Int) + pow2 ((970 : Nat) : Int)
    rw [pow2_natCast_eq 1023, pow2_natCast_eq 971, pow2_natCast_eq 970]
    have hnat : 2 ^ 1023 < (2 ^ 53 - 1) * 2 ^ 971 + 2 ^ 970 := by decide
    have hrat := rat_natCast_lt hnat
    rw [rat_natCast_add, rat_natCast_mul] at hrat
    exact hrat
  exact rat_lt_trans h1 (rat_lt_trans h2 h3)

private theorem roundAbs_normal_spec (M ef : Nat)
    (hMlo : 2 ^ 52 ≤ M) (hMhi : M < 2 ^ 53)
    (he897 : 897 ≤ ef) (he2047 : ef < 2047) :
    roundAbsBinary32Bits ((M : Rat) * pow2 ((ef : Int) - 1075)) =
      normSpecBits M (ef - 896) := by
  let f : Nat := ef - 896
  let e : Int := (ef : Int) - 1023
  let q : Rat := (M : Rat) * pow2 ((ef : Int) - 1075)
  change roundAbsBinary32Bits q = normSpecBits M f
  have hq_eq : q = (M : Rat) * pow2 (e - 52) := by
    unfold q e
    have hArg : (ef : Int) - 1075 = ((ef : Int) - 1023) - 52 := by omega
    rw [hArg]
  have hf_eq : e + 127 = (f : Int) := by unfold e f; omega
  have hMpos : 0 < M := by omega
  have hqpos : 0 < q := by
    rw [hq_eq]
    exact Rat.mul_pos (rat_natCast_pos (Nat.ne_of_gt hMpos)) (pow2_pos _)
  have hb := rat_scale_bounds (e := e) hMlo hMhi
  have hlow : pow2 e ≤ q := by rw [hq_eq]; exact hb.1
  have hup : q < pow2 (e + 1) := by rw [hq_eq]; exact hb.2
  have h_toNat1 : (e + 127).toNat = f := by
    rw [hf_eq, Int.toNat_natCast]
  have h_toNat2 : (e + 1 + 127).toNat = f + 1 := by
    have heq : e + 1 + 127 = (e + 127) + 1 := by omega
    have hcast : (e + 127) + 1 = ((f + 1 : Nat) : Int) := by
      rw [hf_eq]
      omega
    rw [heq, hcast, Int.toNat_natCast]
  have hcond : 127 < e + 1 ↔ f + 1 > 254 := by omega
  unfold roundAbsBinary32Bits
  by_cases hthr : f32RoundThreshold ≤ q
  · rw [if_neg (Rat.not_le.mpr hqpos), if_pos hthr]
    have h_ef_ge : 1150 ≤ ef := by
      by_cases hge : 1150 ≤ ef
      · exact hge
      · exfalso
        have he1 : e + 1 ≤ 127 := by unfold e; omega
        have hq127 : q < pow2 (127 : Int) :=
          rat_lt_le_trans hup (pow2_mono he1)
        have hqlt : q < f32RoundThreshold := rat_lt_trans hq127 pow2_127_lt_f32RoundThreshold
        exact (Rat.not_le.mpr hqlt) hthr
    by_cases hf254 : f = 254
    · have hef_eq : ef = 1150 := by unfold f at hf254; omega
      have hqe : q = (M : Rat) * pow2 (75 : Int) := by
        unfold q
        have hArg : (ef : Int) - 1075 = (75 : Int) := by omega
        rw [hArg]
      have hmul : ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) * pow2 (75 : Int) ≤
          (M : Rat) * pow2 (75 : Int) := by
        rw [← f32RoundThreshold_eq_shift75, ← hqe]
        exact hthr
      have hMleR : ((2 ^ 53 - 2 ^ 28 : Nat) : Rat) ≤ (M : Rat) :=
        rat_le_of_mul_le_mul_right (pow2_pos 75) hmul
      have hMge : 2 ^ 53 - 2 ^ 28 ≤ M := by
        by_cases hge : 2 ^ 53 - 2 ^ 28 ≤ M
        · exact hge
        · exfalso
          have hMlt : M < 2 ^ 53 - 2 ^ 28 := by omega
          exact (Rat.not_le.mpr (rat_natCast_lt hMlt)) hMleR
      have hm0 : rndShift M 29 = 2 ^ 24 :=
        (rndShift_29_eq_two24 hMlo hMhi).mpr hMge
      have hfgt : f + 1 > 254 := by omega
      unfold normSpecBits
      dsimp only
      rw [hm0]
      simp [hfgt]
    · have hf255 : 254 < f := by unfold f at *; omega
      have hfgt : f + 1 > 254 := by omega
      unfold normSpecBits
      dsimp only
      by_cases hm0 : rndShift M 29 = 2 ^ 24
      · simp [hm0, hfgt]
      · simp [hm0, hf255]
  · rw [if_neg (Rat.not_le.mpr hqpos), if_neg hthr]
    have he126 : (-126 : Int) ≤ e := by unfold e; omega
    have hsmall : pow2 (-126 : Int) ≤ q :=
      Rat.le_trans (pow2_mono he126) hlow
    rw [if_pos hsmall]
    have hnotthr : q < f32RoundThreshold := Rat.not_le.mp hthr
    have hloIdx : (-1075 : Int) ≤ e := by unfold e; omega
    have hhiIdx : e ≤ 1023 := by unfold e; omega
    have hnotthrB64 : q < roundThreshold :=
      rat_lt_trans hnotthr f32RoundThreshold_lt_roundThreshold
    have hbin : binadeIndex q = e :=
      binadeIndex_eq_of_pow_bounds (q := q) (e := e) hloIdx hhiIdx hnotthrB64 hlow hup
    rw [hbin]
    dsimp only
    let sc := q * pow2 (23 - e)
    let p := ratFloorParts sc
    have hseq : sc = (M : Rat) * pow2 (-(29 : Int)) := by
      unfold sc
      calc q * pow2 (23 - e)
          = ((M : Rat) * pow2 (e - 52)) * pow2 (23 - e) := by rw [hq_eq]
        _ = (M : Rat) * (pow2 (e - 52) * pow2 (23 - e)) := by rw [Rat.mul_assoc]
        _ = (M : Rat) * pow2 (-(29 : Int)) := by
              congr 1
              rw [← pow2_add]
              congr 1
              omega
    have hp_eq : p = ratFloorParts ((M : Rat) * pow2 (-(29 : Int))) := by
      unfold p; rw [hseq]
    have hf29 := ratFloorParts_pow2_neg M 29
    have hp1 : p.1 = M / 2 ^ 29 := by rw [hp_eq]; exact hf29.1
    have hfrac : ((p.2.1 : Rat) / (p.2.2 : Rat)) =
        ((M % 2 ^ 29 : Nat) : Rat) / ((2 ^ 29 : Nat) : Rat) := by
      rw [hp_eq]; exact hf29.2.1
    have hp2pos : 0 < p.2.2 := by rw [hp_eq]; exact hf29.2.2.1
    have hplt : p.2.1 < p.2.2 := by rw [hp_eq]; exact hf29.2.2.2
    have hkpos : (0 : Nat) < 2 ^ 29 := Nat.two_pow_pos 29
    have hmodlt : M % 2 ^ 29 < 2 ^ 29 := Nat.mod_lt M hkpos
    have hround : roundQuotRem p.1 p.2.1 p.2.2 = rndShift M 29 := by
      unfold rndShift
      have h := roundQuotRem_eq_of_frac_eq (q := M / 2 ^ 29)
        hp2pos hkpos hplt hmodlt hfrac
      rw [hp1]
      exact h
    change (if roundQuotRem p.1 p.2.1 p.2.2 = 2 ^ 24 then
        if 127 < e + 1 then 0x7f800000 else ((e + 1 + 127).toNat * 2 ^ 23)
      else ((e + 127).toNat * 2 ^ 23) + (roundQuotRem p.1 p.2.1 p.2.2 % 2 ^ 23)) =
      normSpecBits M f
    rw [hround]
    unfold normSpecBits
    dsimp only
    by_cases hm0 : rndShift M 29 = 2 ^ 24
    · by_cases hov : f + 1 > 254
      · have hov' : 127 < e + 1 := hcond.mpr hov
        simp [hm0, hov, hov', h_toNat2]
      · have hov' : ¬ 127 < e + 1 := fun h => hov (hcond.mp h)
        simp [hm0, hov, hov', h_toNat2]
    · have hf_not_gt : ¬ f > 254 := by
        intro hfgt
        have he128 : (128 : Int) ≤ e := by unfold e f at *; omega
        have hpow128 : pow2 (128 : Int) ≤ q :=
          Rat.le_trans (pow2_mono he128) hlow
        have hqgt : f32RoundThreshold < q :=
          rat_lt_le_trans f32RoundThreshold_lt_pow128 hpow128
        exact hthr (Rat.le_of_lt hqgt)
      simp [hm0, hf_not_gt, h_toNat1]


private theorem toBits_castF64ToF32 (bits : Nat) (hbits : bits < 2 ^ 64) :
    Binary64.toBits (castF64ToF32 (Binary64.ofBits bits)) =
      f32WidenBits (roundAbsBinary32Bits (bitMag bits) + bitSign bits * 2 ^ 31) := by
  have hsignBool : (Binary64.ofBits bits).sign = decide (bitSign bits = 1) := by
    unfold Binary64.ofBits bitSign
    have hmod : bits / 2 ^ 63 % 2 = bits / 2 ^ 63 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have hs2 := (bits_decomp bits hbits).1
  have hterm : (if (Binary64.ofBits bits).sign then (2 ^ 31 : Nat) else 0) =
      bitSign bits * 2 ^ 31 := by
    rw [hsignBool]
    by_cases h1 : bitSign bits = 1
    · have hd : decide (bitSign bits = 1) = true := decide_eq_true h1
      simp [hd, h1]
    · have h0 : bitSign bits = 0 := by omega
      have hd : decide (bitSign bits = 1) = false := decide_eq_false h1
      simp [hd, h0]
  unfold castF64ToF32
  dsimp only
  rw [absRat_toRat_ofBits, hterm, toBits_ofBits_of_lt (f32WidenBits_lt _)]

private theorem f32WidenBits_inf (s : Nat) (hs : s < 2) :
    f32WidenBits (0x7f800000 + s * 2 ^ 31) = s * 2 ^ 63 + 2047 * 2 ^ 52 := by
  have h := f32WidenBits_special s hs 0x7f800000 (by decide) (by decide)
  simpa using h

private theorem f32WidenBits_normal (s f m : Nat) (hs : s < 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 254)
    (hm : m < 2 ^ 23) :
    f32WidenBits (f * 2 ^ 23 + m + s * 2 ^ 31) =
      s * 2 ^ 63 + (f + 896) * 2 ^ 52 + m * 2 ^ 29 := by
  have hmag : f * 2 ^ 23 + m < 2 ^ 31 := by omega
  have hmag1 : 1 ≤ f * 2 ^ 23 + m := by omega
  have h := f32WidenBits_special s hs (f * 2 ^ 23 + m) hmag1 hmag
  have hdiv : (f * 2 ^ 23 + m) / 2 ^ 23 = f := by omega
  have hmod : (f * 2 ^ 23 + m) % 2 ^ 23 = m := by omega
  have hdivmod : (f * 2 ^ 23 + m) / 2 ^ 23 % 256 = f := by
    rw [hdiv]; exact Nat.mod_eq_of_lt (by omega)
  have hnot0 : (f * 2 ^ 23 + m) / 2 ^ 23 % 256 ≠ 0 := by rw [hdivmod]; omega
  have hnot255 : (f * 2 ^ 23 + m) / 2 ^ 23 % 256 ≠ 255 := by rw [hdivmod]; omega
  rw [h, if_neg hnot255, if_neg hnot0, hdivmod, hmod]

private theorem f32WidenBits_sub_small (s m : Nat) (hs : s < 2) (hm1 : 1 ≤ m)
    (hm2 : m < 2 ^ 23) :
    f32WidenBits (m + s * 2 ^ 31) =
      s * 2 ^ 63 + (normSubF32Aux 23 897 m).1 * 2 ^ 52 +
        ((normSubF32Aux 23 897 m).2 % 2 ^ 23) * 2 ^ 29 := by
  have hm31 : m < 2 ^ 31 := by omega
  have h := f32WidenBits_special s hs m hm1 hm31
  have hdiv : m / 2 ^ 23 = 0 := by omega
  have hmod : m % 2 ^ 23 = m := by omega
  have hne : ¬ ((m / 2 ^ 23) % 256 = 255) := by rw [hdiv]; decide
  have h0 : (m / 2 ^ 23) % 256 = 0 := by rw [hdiv]
  rw [h, if_neg hne, if_pos h0]


private theorem f32WidenBits_subSpecBits (M k sbit : Nat) (hs : sbit < 2) :
    f32WidenBits (subSpecBits M k + sbit * 2 ^ 31) =
      if 2 ^ 23 ≤ rndShift M k then sbit * 2 ^ 63 + 897 * 2 ^ 52
      else if rndShift M k = 0 then sbit * 2 ^ 63
      else sbit * 2 ^ 63 + (normSubF32Aux 23 897 (rndShift M k)).1 * 2 ^ 52 +
        ((normSubF32Aux 23 897 (rndShift M k)).2 % 2 ^ 23) * 2 ^ 29 := by
  unfold subSpecBits
  dsimp only
  by_cases hge : 2 ^ 23 ≤ rndShift M k
  · have hne : rndShift M k ≠ 0 := by omega
    have hval : (if rndShift M k = 0 then (0 : Nat)
        else if 2 ^ 23 ≤ rndShift M k then 2 ^ 23 else rndShift M k) = 2 ^ 23 := by
      simp [hne, hge]
    rw [hval, if_pos hge]
    have h := f32WidenBits_normal sbit 1 0 hs (by decide) (by decide) (by decide)
    simpa using h
  · by_cases hzero : rndShift M k = 0
    · have hval : (if rndShift M k = 0 then (0 : Nat)
          else if 2 ^ 23 ≤ rndShift M k then 2 ^ 23 else rndShift M k) = 0 := by
        simp [hzero]
      rw [hval, if_neg hge, if_pos hzero]
      have h := f32WidenBits_zero sbit hs
      simpa using h
    · have hval : (if rndShift M k = 0 then (0 : Nat)
          else if 2 ^ 23 ≤ rndShift M k then 2 ^ 23 else rndShift M k) =
            rndShift M k := by
        simp [hge, hzero]
      rw [hval, if_neg hge, if_neg hzero]
      have hm1 : 1 ≤ rndShift M k := by omega
      have hm2 : rndShift M k < 2 ^ 23 := by omega
      exact f32WidenBits_sub_small sbit (rndShift M k) hs hm1 hm2

private theorem f32WidenBits_normal0 (s f : Nat) (hs : s < 2) (hf1 : 1 ≤ f) (hf2 : f ≤ 254) :
    f32WidenBits (f * 2 ^ 23 + s * 2 ^ 31) = s * 2 ^ 63 + (f + 896) * 2 ^ 52 := by
  have h := f32WidenBits_normal s f 0 hs hf1 hf2 (Nat.two_pow_pos 23)
  rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h
  exact h

private theorem f32WidenBits_normSpecBits (M f sbit : Nat) (hs : sbit < 2) (hf1 : 1 ≤ f) :
    f32WidenBits (normSpecBits M f + sbit * 2 ^ 31) =
      if rndShift M 29 = 2 ^ 24 then
        if f + 1 > 254 then sbit * 2 ^ 63 + 2047 * 2 ^ 52
        else sbit * 2 ^ 63 + (f + 1 + 896) * 2 ^ 52
      else
        if f > 254 then sbit * 2 ^ 63 + 2047 * 2 ^ 52
        else sbit * 2 ^ 63 + (f + 896) * 2 ^ 52 +
          ((rndShift M 29) % 2 ^ 23) * 2 ^ 29 := by
  have hinf := f32WidenBits_inf sbit hs
  by_cases hm0 : rndShift M 29 = 2 ^ 24
  · by_cases hov : f + 1 > 254
    · have hn : normSpecBits M f = 0x7f800000 := by
        unfold normSpecBits; dsimp only; rw [if_pos hm0, if_pos hov]
      rw [hn, if_pos hm0, if_pos hov, hinf]
    · have hn : normSpecBits M f = (f + 1) * 2 ^ 23 := by
        unfold normSpecBits; dsimp only; rw [if_pos hm0, if_neg hov]
      rw [hn, if_pos hm0, if_neg hov]
      exact f32WidenBits_normal0 sbit (f + 1) hs (by omega) (by omega)
  · by_cases hfgt : f > 254
    · have hn : normSpecBits M f = 0x7f800000 := by
        unfold normSpecBits; dsimp only; rw [if_neg hm0, if_pos hfgt]
      rw [hn, if_neg hm0, if_pos hfgt, hinf]
    · have hn : normSpecBits M f = f * 2 ^ 23 + rndShift M 29 % 2 ^ 23 := by
        unfold normSpecBits; dsimp only; rw [if_neg hm0, if_neg hfgt]
      have hm23 : rndShift M 29 % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (Nat.two_pow_pos 23)
      rw [hn, if_neg hm0, if_neg hfgt]
      exact f32WidenBits_normal sbit f (rndShift M 29 % 2 ^ 23) hs hf1 (by omega) hm23

private theorem and_two_pow_self (x k : Nat) (h : x / 2 ^ k % 2 = 1) :
    x &&& 2 ^ k = 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst i
    have ht : x.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
    simp [ht]
  · simp [hi, Ne.symm hi]

private def f32LoopCond : Expr :=
  .bin .eq (some ⟨64, false⟩)
    (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 8)) (f32U 8388608))
    (.cast ⟨64, false⟩ (f32E 0))
private def f32LoopSet8 : Stmt :=
  .set 8 (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 8)) (f32E 1)))
private def f32LoopSet10 : Stmt :=
  .set 10 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 10)) (.cast ⟨32, true⟩ (f32E 1))))
private def f32LoopBody : Stmt :=
  .ite f32LoopCond (.seq f32LoopSet8 f32LoopSet10) .brk

private theorem f32_loop0_eq :
    Gen.tg3json__f64_to_f32_widen_bits_loop0 = .loop f32LoopBody .skip := rfl

private theorem ev_f32LoopCond {lc : Locals} {m : Mem} {ro : Bool} {m32 : Nat}
    (h8 : lc 8 = some (.int IntTy.u64 m32)) (hm64 : m32 < 2 ^ 64) :
    EvE Gen.prog ⟨lc, m, ro⟩ f32LoopCond (boolVal (decide (m32 &&& 2 ^ 23 = 0))) := by
  have hc8 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨64, false⟩ (.var 8))
      (.int IntTy.u64 m32) :=
    EvE.cast (EvE.var h8) (td_evalCast_u64_u64' m32 hm64)
  have hband := EvE.bin (s := ⟨lc, m, ro⟩) hc8 (EvE.const _)
    (td_evalBin_band_u64 m32 8388608 hm64 (by decide))
  have hbound : m32 &&& 8388608 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hm64
  have hzero : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨64, false⟩ (f32E 0))
      (.int IntTy.u64 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.toInt]
  exact EvE.bin hband hzero (evalBin_eq_u64_lit (m32 &&& 8388608) 0 hbound (by decide))

private theorem ev_f32LoopSet8 {lc : Locals} {m : Mem} {ro : Bool} {m32 : Nat}
    (h8 : lc 8 = some (.int IntTy.u64 m32)) (hm64 : m32 < 2 ^ 64)
    (hm : m32 * 2 < 2 ^ 64) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 8)) (f32E 1))) (.int IntTy.u64 (m32 * 2)) := by
  have hc8 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨64, false⟩ (.var 8))
      (.int IntTy.u64 m32) := EvE.cast (EvE.var h8) (td_evalCast_u64_u64' m32 hm64)
  have hsh := EvE.bin hc8 (EvE.const _)
    (evalBin_shl_u64_lt m32 1 hm64 (by decide) (by simpa using hm))
  exact EvE.cast hsh (td_evalCast_u64_u64' (m32 * 2) hm)

private theorem ev_f32LoopSet10 {lc : Locals} {m : Mem} {ro : Bool} {e : Nat}
    (h10 : lc 10 = some (.int IntTy.i32 e)) (he31 : e < 2147483648) (he1 : 1 ≤ e) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.var 10)) (.cast ⟨32, true⟩ (f32E 1))))
      (.int IntTy.i32 (e - 1)) := by
  have hc10 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨32, true⟩ (.var 10))
      (.int IntTy.i32 e) := EvE.cast (EvE.var h10) (td_evalCast_i32_i32 e he31)
  have hc1 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨32, true⟩ (f32E 1))
      (.int IntTy.i32 1) := EvE.cast (EvE.const _) (td_evalCast_i32_i32 1 (by decide))
  have hsub := EvE.bin hc10 hc1 (td_evalBin_sub_i32 e 1 he31 (by decide) he1)
  exact EvE.cast hsub (td_evalCast_i32_i32 (e - 1) (by omega))

private theorem f32_loop_exs (ro : Bool) (m : Mem) :
    ∀ (k m32 e : Nat) (lc : Locals),
      k ≤ e → k ≤ 23 →
      lc 8 = some (.int IntTy.u64 m32) →
      lc 10 = some (.int IntTy.i32 e) →
      m32 < 2 ^ 64 → e < 2147483648 →
      2 ^ 23 ≤ m32 * 2 ^ k → m32 * 2 ^ k < 2 ^ 24 →
      (∀ j, j < k → m32 * 2 ^ j < 2 ^ 23) →
      e - k < 2147483648 →
      2 ^ 23 ≤ m32 * 2 ^ k → m32 * 2 ^ k < 2 ^ 64 →
      ∃ l', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__f64_to_f32_widen_bits_loop0
          .normal ⟨l', m, ro⟩ ∧
        l' 8 = some (.int IntTy.u64 (m32 * 2 ^ k)) ∧
        l' 10 = some (.int IntTy.i32 (e - k)) := by
  intro k
  induction k with
  | zero =>
    intro m32 e lc hke hk23 h8 h10 hm64 he31 hlo hhi hmin heout _ _
    have hm24 : m32 < 2 ^ 24 := by simpa using hhi
    have hbit : m32 / 2 ^ 23 % 2 = 1 := by omega
    have hand := and_two_pow_self m32 23 hbit
    have hcond := ev_f32LoopCond (lc := lc) (m := m) (ro := ro) (m32 := m32) h8 hm64
    rw [hand] at hcond
    have hcf : decide (2 ^ 23 = 0) = false := by decide
    rw [hcf] at hcond
    have hboat : boolVal false = boolVal false := rfl
    -- body is ite cond (.seq ...) .brk with false -> brk
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ f32LoopBody .brk ⟨lc, m, ro⟩ := by
      unfold f32LoopBody
      exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__f64_to_f32_widen_bits_loop0
        .normal ⟨lc, m, ro⟩ := by
      rw [f32_loop0_eq]
      exact ExS.loop_brk (body := f32LoopBody) (step := .skip) hbody
    refine ⟨lc, hloop, ?_, ?_⟩
    · simpa using h8
    · simpa using h10
  | succ k ih =>
    intro m32 e lc hke hk23 h8 h10 hm64 he31 hlo hhi hmin heout hlo64 hhi64
    have hm23 : m32 < 2 ^ 23 := by
      have := hmin 0 (by omega)
      simpa using this
    have hbitdiv : m32 / 2 ^ 23 % 2 = 0 := by
      have : m32 / 2 ^ 23 = 0 := by omega
      omega
    have hand := (and_two_pow_eq_zero m32 23).mpr (by omega)
    have hcond := ev_f32LoopCond (lc := lc) (m := m) (ro := ro) (m32 := m32) h8 hm64
    rw [hand] at hcond
    have hct : decide (0 = 0) = true := by decide
    rw [hct] at hcond
    have hset8expr : EvE Gen.prog ⟨lc, m, ro⟩
        (.cast ⟨64, false⟩ (.bin .shl (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 8)) (f32E 1))) (.int IntTy.u64 (m32 * 2)) :=
      ev_f32LoopSet8 h8 hm64 (by omega)
    have hset8 : ExS Gen.prog ⟨lc, m, ro⟩ f32LoopSet8 .normal
        ⟨lc.upd 8 (.int IntTy.u64 (m32 * 2)), m, ro⟩ := ExS.set hset8expr
    have h10' : lc.upd 8 (.int IntTy.u64 (m32 * 2)) 10 = some (.int IntTy.i32 e) := by
      simp [Locals.upd, h10]
    have hset10expr : EvE Gen.prog ⟨lc.upd 8 (.int IntTy.u64 (m32 * 2)), m, ro⟩
        (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 10)) (.cast ⟨32, true⟩ (f32E 1))))
        (.int IntTy.i32 (e - 1)) :=
      ev_f32LoopSet10 h10' he31 (by omega)
    have hset10 : ExS Gen.prog ⟨lc.upd 8 (.int IntTy.u64 (m32 * 2)), m, ro⟩
        f32LoopSet10 .normal
        ⟨(lc.upd 8 (.int IntTy.u64 (m32 * 2))).upd 10 (.int IntTy.i32 (e - 1)), m, ro⟩ :=
      ExS.set hset10expr
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ f32LoopBody .normal
        ⟨(lc.upd 8 (.int IntTy.u64 (m32 * 2))).upd 10 (.int IntTy.i32 (e - 1)), m, ro⟩ := by
      unfold f32LoopBody
      have hcond' : EvE Gen.prog ⟨lc, m, ro⟩ f32LoopCond (boolVal true) := hcond
      exact ExS.ite (bc := true) hcond' (truthy_boolVal true)
        (ExS.seq hset8 hset10)
    let l1 := (lc.upd 8 (.int IntTy.u64 (m32 * 2))).upd 10 (.int IntTy.i32 (e - 1))
    have hl1_8 : l1 8 = some (.int IntTy.u64 (m32 * 2)) := by
      simp [l1, Locals.upd]
    have hl1_10 : l1 10 = some (.int IntTy.i32 (e - 1)) := by
      simp [l1, Locals.upd]
    have hk' : k ≤ 23 := by omega
    have hmul : (m32 * 2) * 2 ^ k = m32 * 2 ^ (k + 1) := mul_two_mul_pow2 m32 k
    have hlo' : 2 ^ 23 ≤ (m32 * 2) * 2 ^ k := by rw [hmul]; exact hlo
    have hhi' : (m32 * 2) * 2 ^ k < 2 ^ 24 := by rw [hmul]; exact hhi
    have hmin' : ∀ j, j < k → (m32 * 2) * 2 ^ j < 2 ^ 23 := by
      intro j hj
      have h := hmin (j + 1) (by omega)
      have hmulj : (m32 * 2) * 2 ^ j = m32 * 2 ^ (j + 1) := mul_two_mul_pow2 m32 j
      rw [hmulj]; exact h
    have he_sub31 : (e - 1) < 2147483648 := by omega
    have hlo64 : 2 ^ 23 ≤ (m32 * 2) * 2 ^ k := by omega
    have hhi64 : (m32 * 2) * 2 ^ k < 2 ^ 64 := by omega
    obtain ⟨l', hloop, hl8, hl10⟩ :=
      ih (m32 * 2) (e - 1) l1 (by omega) hk' hl1_8 hl1_10 (by omega) he_sub31
        hlo' hhi' hmin' (by omega) hlo64 hhi64
    refine ⟨l', ?_, ?_, ?_⟩
    · rw [f32_loop0_eq]
      exact ExS.loop_next (body := f32LoopBody) (step := .skip)
        hbody (Or.inl rfl) ExS.skip hloop
    · rw [← hmul]; exact hl8
    · have hsub : e - 1 - k = e - (k + 1) := by omega
      rw [hsub] at hl10
      exact hl10

end GlTF.C.Proofs











