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

/-! ## Evaluation helpers -/

private abbrev u64v (v : Nat) : Val := .int IntTy.u64 v
private abbrev i32v (z : Int) : Val := .int IntTy.i32 (IntTy.i32.wrap z)

private theorem i32v_nat (n : Nat) (h : n < 2147483648) :
    (Val.int IntTy.i32 n) = i32v (n : Int) := by
  simp only [i32v]; rw [sx_i32_wrap_small _ (by omega) (by omega)]; simp

private theorem f32_i32_bin {op : BinOp} {x y : Int}
    (hx1 : -2147483648 ≤ x) (hx2 : x < 2147483648)
    (hy1 : -2147483648 ≤ y) (hy2 : y < 2147483648) :
    (-2147483648 ≤ x + y → x + y < 2147483648 →
      evalBin .add (some IntTy.i32) (i32v x) (i32v y) = .ok (i32v (x + y))) ∧
    (-2147483648 ≤ x - y → x - y < 2147483648 →
      evalBin .sub (some IntTy.i32) (i32v x) (i32v y) = .ok (i32v (x - y))) ∧
    evalBin .lt (some IntTy.i32) (i32v x) (i32v y) = .ok (boolVal (decide (x < y))) ∧
    evalBin .gt (some IntTy.i32) (i32v x) (i32v y) = .ok (boolVal (decide (x > y))) := by
  have tx := sx_i32_toInt_wrap x hx1 hx2
  have ty := sx_i32_toInt_wrap y hy1 hy2
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, ?_, ?_⟩
  · simp only [i32v, evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
      evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok,
      show IntTy.i32.signed = true from rfl, tx, ty]
    simp only [arith, show IntTy.i32.signed = true from rfl, if_true, sx_inRange_i32 _ h1 h2]
  · simp only [i32v, evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
      evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok,
      show IntTy.i32.signed = true from rfl, tx, ty]
    simp only [arith, show IntTy.i32.signed = true from rfl, if_true, sx_inRange_i32 _ h1 h2]
  · rw [evalBin_lt_i32_toInt _ _ (sx_i32_wrap_lt _) (sx_i32_wrap_lt _), tx, ty]
  · rw [evalBin_gt_i32_toInt _ _ (sx_i32_wrap_lt _) (sx_i32_wrap_lt _), tx, ty]

private theorem f32_i32_neg {x : Int} (h1 : -2147483647 ≤ x) (h2 : x < 2147483648) :
    evalUn .neg IntTy.i32 (i32v x) = .ok (i32v (-x)) := by
  simp only [i32v, evalUn, intOf, if_true, Res.bind_eq, Res.bind_ok,
    sx_i32_toInt_wrap x (by omega) h2, arith, show IntTy.i32.signed = true from rfl,
    sx_inRange_i32 (-x) (by omega) (by omega)]

private theorem f32_cast_i32 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    evalCast IntTy.i32 (i32v x) = .ok (i32v x) := by
  simp only [i32v, evalCast, show IntTy.i32.signed = true from rfl, if_true,
    sx_i32_toInt_wrap x h1 h2]

private theorem f32_cast_u64_i32 {n : Nat} (h : n < 2147483648) :
    evalCast IntTy.u64 (i32v (n : Int)) = .ok (u64v n) := by
  rw [← i32v_nat n h]; exact evalCast_u64_i32_small n h

section Ev
variable {st : State}

private theorem eE (k : Nat) (h : k < 2147483648) : EvE Gen.prog st (f32E k) (i32v (k : Int)) := by
  rw [← i32v_nat k h]; exact EvE.const _

private theorem eCast {e : Expr} {v : Nat} (h : EvE Gen.prog st e (u64v v))
    (hv : v < 18446744073709551616) : EvE Gen.prog st (.cast ⟨64, false⟩ e) (u64v v) :=
  EvE.cast h (evalCast_u64_u64_lt v hv)

private theorem eShl {e : Expr} {v k : Nat} (h : EvE Gen.prog st e (u64v v)) (hk : k < 64)
    (hv : v < 18446744073709551616) (hp : v * 2 ^ k < 18446744073709551616) :
    EvE Gen.prog st (.bin .shl (some ⟨64, false⟩) e (f32E k)) (u64v (v * 2 ^ k)) :=
  EvE.bin h (EvE.const _) (evalBin_shl_u64_lt v k hv hk hp)

private theorem eShr {e : Expr} {v k : Nat} (h : EvE Gen.prog st e (u64v v)) (hk : k < 64)
    (hv : v < 18446744073709551616) :
    EvE Gen.prog st (.bin .shr (some ⟨64, false⟩) e (f32E k)) (u64v (v / 2 ^ k)) :=
  EvE.bin h (EvE.const _) (td_evalBin_shr_u64 v k hv hk)

private theorem eMask {e e' : Expr} {v k : Nat} (h : EvE Gen.prog st e (u64v v))
    (h' : EvE Gen.prog st e' (u64v (2 ^ k - 1))) (hk : k < 64) (hv : v < 18446744073709551616) :
    EvE Gen.prog st (.bin .band (some ⟨64, false⟩) e e') (u64v (v % 2 ^ k)) := by
  have hk64 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb := EvE.bin (op := .band) (t := some ⟨64, false⟩) h h'
    (td_evalBin_band_u64 v (2 ^ k - 1) hv (by omega))
  rwa [Nat.and_two_pow_sub_one_eq_mod] at hb

private theorem eBor {e e' : Expr} {a b : Nat} (h : EvE Gen.prog st e (u64v a))
    (h' : EvE Gen.prog st e' (u64v b)) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    EvE Gen.prog st (.bin .bor (some ⟨64, false⟩) e e') (u64v (a ||| b)) :=
  EvE.bin h h' (td_evalBin_bor_u64 a b ha hb)

private theorem eEq {e e' : Expr} {a b : Nat} (h : EvE Gen.prog st e (u64v a))
    (h' : EvE Gen.prog st e' (u64v b)) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    EvE Gen.prog st (.bin .eq (some ⟨64, false⟩) e e') (boolVal (decide (a = b))) :=
  EvE.bin h h' (evalBin_eq_u64_lit a b ha hb)

private theorem eZero : EvE Gen.prog st (.cast ⟨64, false⟩ (f32E 0)) (u64v 0) :=
  EvE.cast (EvE.const _) evalCast_u64_i32_zero

/-- `if (c) return e;` taken / not taken. -/
private theorem xGuardT {c e : Expr} {v : Val} {P : Prop} [Decidable P]
    (hc : EvE Gen.prog st c (boolVal (decide P))) (hP : P) (he : EvE Gen.prog st e v) :
    ExS Gen.prog st (.ite c (.ret (some e)) .skip) (.ret (some v)) st :=
  ExS.ite (bc := true) (gcond hc hP) (truthy_boolVal true) (ExS.ret he)

private theorem xGuardF {c : Expr} {a : Stmt} {P : Prop} [Decidable P]
    (hc : EvE Gen.prog st c (boolVal (decide P))) (hP : ¬P) :
    ExS Gen.prog st (.ite c a .skip) .normal st :=
  ExS.ite (bc := false) (gcond' hc hP) (truthy_boolVal false) ExS.skip

end Ev

private theorem f32_zeroRet {lc : Locals} {m : Mem} {ro : Bool} {s : Nat} (hs : s < 2)
    (h1 : lc 1 = some (u64v s)) :
    ExS Gen.prog ⟨lc, m, ro⟩ f32ZeroRet (.ret (some (u64v (s * 2 ^ 63)))) ⟨lc, m, ro⟩ :=
  ExS.ret (eShl (evVarL h1) (by decide) (by omega) (by omega))

/-- Round-half-even on `(q, rem, half)`. -/
private theorem f32_round_exs {lc : Locals} {m : Mem} {ro : Bool} {q r half : Nat}
    (h5 : lc 5 = some (u64v q)) (h6 : lc 6 = some (u64v r)) (h7 : lc 7 = some (u64v half))
    (hq : q + 1 < 18446744073709551616) (hr : r < 18446744073709551616)
    (hh : half < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, ro⟩ f32RoundIte .normal
      ⟨lc.upd 5 (u64v (roundQuotRem q r (2 * half))), m, ro⟩ := by
  have v5 := evVarL (m := m) (rr := ro) h5
  have v6 := evVarL (m := m) (rr := ro) h6
  have v7 := evVarL (m := m) (rr := ro) h7
  have hone : EvE Gen.prog ⟨lc, m, ro⟩ (f32U 1) (u64v (2 ^ 1 - 1)) := EvE.const _
  have hodd := EvE.bin (eMask (k := 1) (eCast v5 (by omega)) hone (by decide) (by omega)) eZero
    (bnEvalBin_ne_u64 (q % 2 ^ 1) 0 (by omega) (by decide))
  have hc : EvE Gen.prog ⟨lc, m, ro⟩ f32RoundCond
      (boolVal (decide (r > half) || (decide (r = half) && decide (q % 2 ^ 1 ≠ 0)))) :=
    EvE.lor_bool (aevGtU64 v6 v7 hr hh) (EvE.land_bool (eEq v6 v7 hr hh) hodd)
  have hself : lc.upd 5 (u64v q) = lc := by
    funext i; by_cases hi : i = 5
    · subst hi; simp [Locals.upd, h5]
    · simp [Locals.upd, hi]
  have hinc : ExS Gen.prog ⟨lc, m, ro⟩ f32IncQ .normal ⟨lc.upd 5 (u64v (q + 1)), m, ro⟩ := by
    have h1 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (f32E 1))) (u64v 1) :=
      eCast (EvE.cast (EvE.const _) (evalCast_u64_i32_small 1 (by decide))) (by decide)
    exact ExS.set (eCast (aevAddU64 (eCast v5 (by omega)) h1 (by omega) (by decide) (by omega)) hq)
  unfold roundQuotRem
  by_cases hlt : 2 * r < 2 * half
  · rw [if_pos hlt, hself]
    refine ExS.ite (bc := false) (vc := boolVal false) ?_ (truthy_boolVal false) ExS.skip
    have : (decide (r > half) || (decide (r = half) && decide (q % 2 ^ 1 ≠ 0))) = false := by
      simp; constructor <;> omega
    rwa [this] at hc
  · rw [if_neg hlt]
    by_cases hgt : 2 * half < 2 * r
    · rw [if_pos hgt]
      refine ExS.ite (bc := true) (vc := boolVal true) ?_ (truthy_boolVal true) hinc
      have : (decide (r > half) || (decide (r = half) && decide (q % 2 ^ 1 ≠ 0))) = true := by
        simp; left; omega
      rwa [this] at hc
    · rw [if_neg hgt]
      have hrh : r = half := by omega
      by_cases hev : q % 2 = 0
      · rw [if_pos hev, hself]
        refine ExS.ite (bc := false) (vc := boolVal false) ?_ (truthy_boolVal false) ExS.skip
        have : (decide (r > half) || (decide (r = half) && decide (q % 2 ^ 1 ≠ 0))) = false := by
          simp [hrh, hev]
        rwa [this] at hc
      · rw [if_neg hev]
        refine ExS.ite (bc := true) (vc := boolVal true) ?_ (truthy_boolVal true) hinc
        have : (decide (r > half) || (decide (r = half) && decide (q % 2 ^ 1 ≠ 0))) = true := by
          simp [hrh, hev]
        rwa [this] at hc

private theorem roundQuotRem_le (q r d : Nat) : roundQuotRem q r d ≤ q + 1 := by
  unfold roundQuotRem; split
  · omega
  · split
    · omega
    · split <;> omega

/-! ## The normal range -/

private def normVal (s q f : Nat) : Nat :=
  if f > 254 then s * 2 ^ 63 + 2047 * 2 ^ 52
  else s * 2 ^ 63 + (f + 896) * 2 ^ 52 + (q % 2 ^ 23) * 2 ^ 29

private theorem f32_norm_tail {lc : Locals} {m : Mem} {ro : Bool} {s q f : Nat} (hs : s < 2)
    (hq : q < 18446744073709551616) (hf : f < 4096)
    (h1 : lc 1 = some (u64v s)) (h5 : lc 5 = some (u64v q))
    (h10 : lc 10 = some (i32v ((f : Int) - 127))) :
    ∃ l', ExS Gen.prog ⟨lc, m, ro⟩
      (.seq f32OverflowIte (.seq f32SetFbits (.ret (some f32NormFinalRet))))
      (.ret (some (u64v (normVal s q f)))) ⟨l', m, ro⟩ := by
  have hB := f32_i32_bin (op := .add) (x := (f : Int) - 127) (y := ((127 : Nat) : Int))
    (by omega) (by omega) (by omega) (by omega)
  have hc : EvE Gen.prog ⟨lc, m, ro⟩ f32EGt127 (boolVal (decide ((f : Int) - 127 > ((127 : Nat) : Int)))) :=
    EvE.bin (evVarL h10) (eE 127 (by decide)) hB.2.2.2
  have hsgn := eCast (eShl (st := ⟨lc, m, ro⟩) (evVarL h1) (k := 63) (by decide) (by omega) (by omega))
    (by omega)
  unfold normVal
  by_cases hov : f > 254
  · rw [if_pos hov]
    have hret : EvE Gen.prog ⟨lc, m, ro⟩ f32OverflowRet (u64v (s * 2 ^ 63 + 2047 * 2 ^ 52)) := by
      have hb := eBor hsgn (EvE.const (u64v (2047 * 2 ^ 52))) (by omega) (by decide)
      rw [or_mul_pow_add s (2047 * 2 ^ 52) 63 (by decide)] at hb
      exact eCast hb (by omega)
    exact ⟨lc, ExS.seq_ret (xGuardT hc (by omega) hret)⟩
  · rw [if_neg hov]
    have hadd : EvE Gen.prog ⟨lc, m, ro⟩ (.bin .add (some ⟨32, true⟩) (.var 10) (f32E 127))
        (i32v (f : Int)) := by
      have h := hB.1 (by omega) (by omega)
      rw [show (f : Int) - 127 + ((127 : Nat) : Int) = f by omega] at h
      exact EvE.bin (evVarL h10) (eE 127 (by decide)) h
    have hset : ExS Gen.prog ⟨lc, m, ro⟩ f32SetFbits .normal ⟨lc.upd 9 (u64v f), m, ro⟩ :=
      ExS.set (EvE.cast hadd (f32_cast_u64_i32 (by omega)))
    let l2 := lc.upd 9 (u64v f)
    have k1 : l2 1 = some (u64v s) := by simp [l2, Locals.upd, h1]
    have k5 : l2 5 = some (u64v q) := by simp [l2, Locals.upd, h5]
    have k9 : l2 9 = some (u64v f) := by simp [l2, Locals.upd]
    have e1 := eCast (eShl (st := ⟨l2, m, ro⟩) (evVarL k1) (k := 63) (by decide) (by omega) (by omega))
      (by omega)
    have e2 := eShl (st := ⟨l2, m, ro⟩) (k := 52) (aevAddU64 (eCast (evVarL k9) (by omega))
      (EvE.const (u64v 896)) (by omega) (by decide) (by omega)) (by decide) (by omega) (by omega)
    have hm23 : q % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    have e3 := eShl (st := ⟨l2, m, ro⟩) (k := 29) (eMask (k := 23) (eCast (evVarL k5) hq)
      (EvE.const (u64v (2 ^ 23 - 1))) (by decide) hq) (by decide) (by omega) (by omega)
    have hp := or_pack_f32 s (f + 896) (q % 2 ^ 23) hs (by omega) hm23
    have ha1 : s * 2 ^ 63 ||| (f + 896) * 2 ^ 52 = s * 2 ^ 63 + (f + 896) * 2 ^ 52 :=
      or_mul_pow_add s _ 63 (by omega)
    have e := eCast (eBor (eBor e1 e2 (by omega) (by omega)) e3 (by rw [ha1]; omega) (by omega))
      (by rw [hp]; omega)
    rw [hp] at e
    exact ⟨l2, ExS.seq (xGuardF hc (by omega)) (ExS.seq hset (ExS.ret e))⟩

private theorem f32_norm_exs {lc : Locals} {m : Mem} {ro : Bool} {s M f : Nat} (hs : s < 2)
    (hMlo : 2 ^ 52 ≤ M) (hMhi : M < 2 ^ 53) (hf : f < 2048)
    (h1 : lc 1 = some (u64v s)) (h4 : lc 4 = some (u64v M))
    (h10 : lc 10 = some (i32v ((f : Int) - 127))) :
    ∃ l', ExS Gen.prog ⟨lc, m, ro⟩ f32NormBody
      (.ret (some (u64v (if rndShift M 29 = 2 ^ 24 then normVal s (2 ^ 23) (f + 1)
        else normVal s (rndShift M 29) f)))) ⟨l', m, ro⟩ := by
  have x1 : ExS Gen.prog ⟨lc, m, ro⟩ f32SetQNorm .normal ⟨lc.upd 5 (u64v (M / 2 ^ 29)), m, ro⟩ :=
    ExS.set (eShr (evVarL h4) (by decide) (by omega))
  let l1 := lc.upd 5 (u64v (M / 2 ^ 29))
  have j4 : l1 4 = some (u64v M) := by simp [l1, Locals.upd, h4]
  have x2 : ExS Gen.prog ⟨l1, m, ro⟩ f32SetRemNorm .normal ⟨l1.upd 6 (u64v (M % 2 ^ 29)), m, ro⟩ :=
    ExS.set (eCast (eMask (k := 29) (eCast (evVarL j4) (by omega)) (EvE.const (u64v (2 ^ 29 - 1)))
      (by decide) (by omega)) (by omega))
  let l2 := l1.upd 6 (u64v (M % 2 ^ 29))
  have x3 : ExS Gen.prog ⟨l2, m, ro⟩ f32SetHalfNorm .normal ⟨l2.upd 7 (u64v 268435456), m, ro⟩ :=
    ExS.set (eCast (EvE.const (u64v 268435456)) (by decide))
  let l3 := l2.upd 7 (u64v 268435456)
  have x4 := f32_round_exs (lc := l3) (m := m) (ro := ro) (q := M / 2 ^ 29) (r := M % 2 ^ 29)
    (half := 268435456) (by simp [l3, l2, l1, Locals.upd]) (by simp [l3, l2, l1, Locals.upd])
    (by simp [l3, Locals.upd]) (by omega) (by omega) (by decide)
  have hrs : roundQuotRem (M / 2 ^ 29) (M % 2 ^ 29) (2 * 268435456) = rndShift M 29 := rfl
  rw [hrs] at x4
  have hrle : rndShift M 29 ≤ M / 2 ^ 29 + 1 := roundQuotRem_le _ _ _
  generalize hR : rndShift M 29 = R at x4 hrle ⊢
  let l4 := l3.upd 5 (u64v R)
  have k1 : l4 1 = some (u64v s) := by simp [l4, l3, l2, l1, Locals.upd, h1]
  have k5 : l4 5 = some (u64v R) := by simp [l4, Locals.upd]
  have k10 : l4 10 = some (i32v ((f : Int) - 127)) := by simp [l4, l3, l2, l1, Locals.upd, h10]
  have hc := eEq (st := ⟨l4, m, ro⟩) (eCast (evVarL k5) (by omega)) (EvE.const (u64v 16777216))
    (by omega) (by decide)
  by_cases hcar : R = 2 ^ 24
  · rw [if_pos hcar]
    have hs1 : ExS Gen.prog ⟨l4, m, ro⟩ (.set 5 (.cast ⟨64, false⟩ (f32U 8388608))) .normal
        ⟨l4.upd 5 (u64v (2 ^ 23)), m, ro⟩ := ExS.set (eCast (EvE.const (u64v (2 ^ 23))) (by decide))
    let l5 := l4.upd 5 (u64v (2 ^ 23))
    have i10 : l5 10 = some (i32v ((f : Int) - 127)) := by simp [l5, Locals.upd, k10]
    have hB := (f32_i32_bin (op := .add) (x := (f : Int) - 127) (y := ((1 : Nat) : Int))
      (by omega) (by omega) (by omega) (by omega)).1 (by omega) (by omega)
    rw [show (f : Int) - 127 + ((1 : Nat) : Int) = ((f + 1 : Nat) : Int) - 127 by omega] at hB
    have hs2 : ExS Gen.prog ⟨l5, m, ro⟩ (.set 10 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 10)) (.cast ⟨32, true⟩ (f32E 1))))) .normal
        ⟨l5.upd 10 (i32v (((f + 1 : Nat) : Int) - 127)), m, ro⟩ :=
      ExS.set (EvE.cast (EvE.bin (EvE.cast (evVarL i10) (f32_cast_i32 (by omega) (by omega)))
        (EvE.cast (eE 1 (by decide)) (f32_cast_i32 (by omega) (by omega))) hB)
        (f32_cast_i32 (by omega) (by omega)))
    obtain ⟨l', ht⟩ := f32_norm_tail (lc := l5.upd 10 (i32v (((f + 1 : Nat) : Int) - 127))) (m := m)
      (ro := ro) (s := s) (q := 2 ^ 23) (f := f + 1) hs (by decide) (by omega)
      (by simp [l5, Locals.upd, k1]) (by simp [l5, Locals.upd]) (by simp [Locals.upd])
    exact ⟨l', ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq
      (ExS.ite (bc := true) (gcond hc hcar) (truthy_boolVal true) (ExS.seq hs1 hs2)) ht))))⟩
  · rw [if_neg hcar]
    obtain ⟨l', ht⟩ := f32_norm_tail (lc := l4) (m := m) (ro := ro) (s := s) (q := R) (f := f) hs
      (by omega) (by omega) k1 k5 k10
    exact ⟨l', ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq (xGuardF hc hcar) ht))))⟩

/-! ## The subnormal range -/

private def subVal (s m : Nat) : Nat :=
  if 2 ^ 23 ≤ m then s * 2 ^ 63 + 897 * 2 ^ 52
  else if m = 0 then s * 2 ^ 63
  else s * 2 ^ 63 + (normSubF32Aux 23 897 m).1 * 2 ^ 52 +
    ((normSubF32Aux 23 897 m).2 % 2 ^ 23) * 2 ^ 29

private theorem f32_sub_exs {lc : Locals} {m : Mem} {ro : Bool} {s M k : Nat} (hs : s < 2)
    (hMlo : 2 ^ 52 ≤ M) (hMhi : M < 2 ^ 53) (hk30 : 30 ≤ k) (hk53 : k ≤ 53)
    (h1 : lc 1 = some (u64v s)) (h4 : lc 4 = some (u64v M))
    (h10 : lc 10 = some (i32v (-(k : Int) - 97))) :
    ∃ l', ExS Gen.prog ⟨lc, m, ro⟩ f32SubBody
      (.ret (some (u64v (subVal s (rndShift M k))))) ⟨l', m, ro⟩ := by
  have hkp : 2 ^ k ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hk53
  have hkp30 : 2 ^ 30 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk30
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have x0 : ExS Gen.prog ⟨lc, m, ro⟩ f32SetS .normal ⟨lc.upd 11 (.int IntTy.i32 k), m, ro⟩ := by
    have hB := (f32_i32_bin (op := .add) (x := -(k : Int) - 97) (y := ((97 : Nat) : Int))
      (by omega) (by omega) (by omega) (by omega)).1 (by omega) (by omega)
    have hn := f32_i32_neg (x := -(k : Int) - 97 + ((97 : Nat) : Int)) (by omega) (by omega)
    rw [show -(-(k : Int) - 97 + ((97 : Nat) : Int)) = (k : Int) by omega,
      ← i32v_nat k (by omega)] at hn
    exact ExS.set (EvE.un (EvE.bin (evVarL h10) (eE 97 (by decide)) hB) hn)
  let l0 := lc.upd 11 (.int IntTy.i32 k)
  have a11 : l0 11 = some (.int IntTy.i32 k) := by simp [l0, Locals.upd]
  have a4 : l0 4 = some (u64v M) := by simp [l0, Locals.upd, h4]
  have x1 : ExS Gen.prog ⟨l0, m, ro⟩ f32SetQSub .normal ⟨l0.upd 5 (u64v (M / 2 ^ k)), m, ro⟩ :=
    ExS.set (EvE.bin (evVarL a4) (evVarL a11) (td_evalBin_shr_u64 M k (by omega) (by omega)))
  let l1 := l0.upd 5 (u64v (M / 2 ^ k))
  have b11 : l1 11 = some (.int IntTy.i32 k) := by simp [l1, Locals.upd, a11]
  have b4 : l1 4 = some (u64v M) := by simp [l1, Locals.upd, a4]
  have hmask : EvE Gen.prog ⟨l1, m, ro⟩ (.bin .sub (some ⟨64, false⟩)
      (.bin .shl (some ⟨64, false⟩) (f32U 1) (.var 11)) (f32U 1)) (u64v (2 ^ k - 1)) := by
    have h := EvE.bin (p := Gen.prog) (s := ⟨l1, m, ro⟩) (EvE.const (u64v 1)) (evVarL b11)
      (evalBin_shl_u64_lt 1 k (by decide) (by omega) (by omega))
    have h2 := EvE.bin h (EvE.const (u64v 1)) (evalBin_sub_u64 (1 * 2 ^ k) 1 (by omega) (by decide))
    rw [if_pos (by omega), Nat.one_mul] at h2
    exact h2
  have hrem : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ hkpos
  have x2 : ExS Gen.prog ⟨l1, m, ro⟩ f32SetRem .normal ⟨l1.upd 6 (u64v (M % 2 ^ k)), m, ro⟩ :=
    ExS.set (eCast (eMask (eCast (evVarL b4) (by omega)) hmask (by omega) (by omega)) (by omega))
  let l2 := l1.upd 6 (u64v (M % 2 ^ k))
  have c11 : l2 11 = some (.int IntTy.i32 k) := by simp [l2, Locals.upd, b11]
  have hhalf2 : 2 * (1 * 2 ^ (k - 1)) = 2 ^ k := by
    rw [Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have x3 : ExS Gen.prog ⟨l2, m, ro⟩ f32SetHalf .normal ⟨l2.upd 7 (u64v (1 * 2 ^ (k - 1))), m, ro⟩ :=
    ExS.set (eCast (EvE.bin (EvE.const (u64v 1)) (EvE.bin (evVarL c11) (EvE.const _)
      (td_evalBin_sub_i32 k 1 (by omega) (by decide) (by omega)))
      (evalBin_shl_u64_lt 1 (k - 1) (by decide) (by omega) (by omega))) (by omega))
  let l3 := l2.upd 7 (u64v (1 * 2 ^ (k - 1)))
  have hqb : M / 2 ^ k < 2 ^ 23 := by
    rw [Nat.div_lt_iff_lt_mul hkpos]
    calc M < 2 ^ 23 * 2 ^ 30 := by omega
      _ ≤ 2 ^ 23 * 2 ^ k := Nat.mul_le_mul_left _ hkp30
  have x4 := f32_round_exs (lc := l3) (m := m) (ro := ro) (q := M / 2 ^ k) (r := M % 2 ^ k)
    (half := 1 * 2 ^ (k - 1)) (by simp [l3, l2, l1, Locals.upd]) (by simp [l3, l2, Locals.upd])
    (by simp [l3, Locals.upd]) (by omega) (by omega) (by omega)
  rw [hhalf2, show roundQuotRem (M / 2 ^ k) (M % 2 ^ k) (2 ^ k) = rndShift M k from rfl] at x4
  have hrle : rndShift M k ≤ M / 2 ^ k + 1 := roundQuotRem_le _ _ _
  generalize hR : rndShift M k = R at x4 hrle ⊢
  let l4 := l3.upd 5 (u64v R)
  have k1 : l4 1 = some (u64v s) := by simp [l4, l3, l2, l1, l0, Locals.upd, h1]
  have k5 : l4 5 = some (u64v R) := by simp [l4, Locals.upd]
  have hge : EvE Gen.prog ⟨l4, m, ro⟩ (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5))
      (f32U 8388608)) (boolVal (decide (R ≥ 8388608))) := by
    refine EvE.bin (eCast (evVarL k5) (by omega)) (EvE.const (u64v 8388608)) ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (show R < 18446744073709551616 by omega), boolVal]
  have pre : ∀ {r : Outcome} {l' : Locals}, ExS Gen.prog ⟨l4, m, ro⟩ (.seq f32SubMinIte (.seq f32SubZeroIte
      (.seq (.set 8 (.var 5)) (.seq (.set 10 (f32E 897))
        (.seq Gen.tg3json__f64_to_f32_widen_bits_loop0 (.ret (some f32SubFinalRet))))))) r ⟨l', m, ro⟩ →
      ExS Gen.prog ⟨lc, m, ro⟩ f32SubBody r ⟨l', m, ro⟩ := fun h =>
    ExS.seq x0 (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 h))))
  unfold subVal
  by_cases hbig : 2 ^ 23 ≤ R
  · rw [if_pos hbig]
    have hret : EvE Gen.prog ⟨l4, m, ro⟩ f32SubMinRet (u64v (s * 2 ^ 63 + 897 * 2 ^ 52)) := by
      have hb := eBor (eCast (eShl (st := ⟨l4, m, ro⟩) (evVarL k1) (k := 63) (by decide) (by omega)
        (by omega)) (by omega)) (eShl (EvE.const (u64v 897)) (k := 52) (by decide) (by decide)
        (by decide)) (by omega) (by decide)
      rw [or_mul_pow_add s (897 * 2 ^ 52) 63 (by decide)] at hb
      exact eCast hb (by omega)
    exact ⟨l4, pre (ExS.seq_ret (xGuardT hge hbig hret))⟩
  · rw [if_neg hbig]
    have g1 : ExS Gen.prog ⟨l4, m, ro⟩ f32SubMinIte .normal ⟨l4, m, ro⟩ := xGuardF hge hbig
    have hz := eEq (st := ⟨l4, m, ro⟩) (evVarL k5) eZero (by omega) (by decide)
    by_cases hR0 : R = 0
    · rw [if_pos hR0]
      exact ⟨l4, pre (ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) (gcond hz hR0)
        (truthy_boolVal true) (f32_zeroRet hs k1))))⟩
    · rw [if_neg hR0]
      have g2 : ExS Gen.prog ⟨l4, m, ro⟩ f32SubZeroIte .normal ⟨l4, m, ro⟩ := xGuardF hz hR0
      obtain ⟨j, hj, hlo, hhi, hmin⟩ := exists_top_bit 23 R (by omega) (by omega)
      let l6 := (l4.upd 8 (u64v R)).upd 10 (.int IntTy.i32 897)
      have y1 : ExS Gen.prog ⟨l4, m, ro⟩ (.set 8 (.var 5)) .normal ⟨l4.upd 8 (u64v R), m, ro⟩ :=
        ExS.set (evVarL k5)
      have y2 : ExS Gen.prog ⟨l4.upd 8 (u64v R), m, ro⟩ (.set 10 (f32E 897)) .normal ⟨l6, m, ro⟩ :=
        ExS.set (EvE.const _)
      obtain ⟨l7, hloop, n8, n10⟩ := f32_loop_exs ro m j R 897 l6 (by omega) hj
        (by simp [l6, Locals.upd]) (by simp [l6, Locals.upd]) (by omega) (by decide) hlo hhi hmin
        (by omega) hlo (by omega)
      have n1 : l7 1 = some (u64v s) := by
        have := ExS.frame 1 (by decide) hloop
        exact this.trans (by simp [l6, Locals.upd, k1])
      rw [normSubF32Aux_eq_of_shift 23 897 R j hj hlo hhi hmin]
      generalize hT : R * 2 ^ j = T at n8 hlo hhi ⊢
      have hm23 : T % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
      have e1 := eShl (st := ⟨l7, m, ro⟩) (evVarL n1) (k := 63) (by decide) (by omega) (by omega)
      have e2 := eShl (st := ⟨l7, m, ro⟩) (EvE.cast (evVarL n10)
        (evalCast_u64_i32_small (897 - j) (by omega))) (k := 52) (by decide) (by omega) (by omega)
      have e3 := eShl (st := ⟨l7, m, ro⟩) (k := 29) (eMask (k := 23) (eCast (evVarL n8) (by omega))
        (EvE.const (u64v (2 ^ 23 - 1))) (by decide) (by omega)) (by decide) (by omega) (by omega)
      have hp := or_pack_f32 s (897 - j) (T % 2 ^ 23) hs (by omega) hm23
      have ha1 : s * 2 ^ 63 ||| (897 - j) * 2 ^ 52 = s * 2 ^ 63 + (897 - j) * 2 ^ 52 :=
        or_mul_pow_add s _ 63 (by omega)
      have e := eCast (eBor (eCast (eBor e1 e2 (by omega) (by omega)) (by rw [ha1]; omega)) e3
        (by rw [ha1]; omega) (by omega)) (by rw [hp]; omega)
      rw [hp] at e
      exact ⟨l7, pre (ExS.seq g1 (ExS.seq g2 (ExS.seq y1 (ExS.seq y2 (ExS.seq hloop
        (ExS.ret e))))))⟩

/-! ## The whole function -/

private theorem bitMag_norm {z : Nat} (h : bitExp z ≠ 0) :
    bitMag z = ((2 ^ 52 + bitMant z : Nat) : Rat) * pow2 ((bitExp z : Int) - 1075) := by
  unfold bitMag; rw [if_neg h, rat_natCast_add]

private theorem f32_zero_spec {z : Nat} (hz : z < 2 ^ 64) (h : bitExp z < 873) :
    Binary64.toBits (castF64ToF32 (Binary64.ofBits z)) = bitSign z * 2 ^ 63 := by
  obtain ⟨hs2, _, hm, _⟩ := bits_decomp z hz
  have h0 : roundAbsBinary32Bits (bitMag z) = 0 := by
    by_cases he : bitExp z = 0
    · apply roundAbsBinary32Bits_zero_of_lt
      · unfold bitMag; rw [if_pos he]
        exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt (pow2_pos _))
      · unfold bitMag; rw [if_pos he]
        have h1 : (bitMant z : Rat) * pow2 (-1074) < ((2 ^ 52 : Nat) : Rat) * pow2 (-1074) := by
          refine Rat.mul_lt_mul_of_pos_right ?_ (pow2_pos _)
          exact rat_natCast_lt hm
        refine rat_lt_le_trans h1 ?_
        have h2 := (rat_scale_bounds (M := 2 ^ 52) (e := -1022) (by decide) (by decide)).2
        rw [show (-1022 : Int) - 52 = -1074 by decide] at h2
        exact Rat.le_of_lt (rat_lt_le_trans h2 (pow2_mono (by decide)))
    · rw [bitMag_norm he]
      apply roundAbsBinary32Bits_zero_of_lt
      · exact Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt (pow2_pos _))
      · have h2 := (rat_scale_bounds (M := 2 ^ 52 + bitMant z) (e := (bitExp z : Int) - 1023)
          (by omega) (by omega)).2
        rw [show (bitExp z : Int) - 1023 - 52 = (bitExp z : Int) - 1075 by omega] at h2
        exact rat_lt_le_trans h2 (pow2_mono (by omega))
  rw [toBits_castF64ToF32 z hz, h0, Nat.zero_add]
  exact f32WidenBits_zero _ hs2

private theorem f32_sub_spec {z : Nat} (hz : z < 2 ^ 64) (h1 : 873 ≤ bitExp z)
    (h2 : bitExp z < 897) :
    Binary64.toBits (castF64ToF32 (Binary64.ofBits z)) =
      subVal (bitSign z) (rndShift (2 ^ 52 + bitMant z) (926 - bitExp z)) := by
  obtain ⟨hs2, _, hm, _⟩ := bits_decomp z hz
  have h := roundAbs_subnormal_spec (2 ^ 52 + bitMant z) (926 - bitExp z) (by omega) (by omega)
    (by omega) (by omega)
  rw [show -(((926 - bitExp z : Nat) : Int) + 149) = (bitExp z : Int) - 1075 by omega] at h
  rw [toBits_castF64ToF32 z hz, bitMag_norm (by omega), h, f32WidenBits_subSpecBits _ _ _ hs2]
  rfl

private theorem f32_norm_spec {z : Nat} (hz : z < 2 ^ 64) (h1 : 897 ≤ bitExp z)
    (h2 : bitExp z < 2047) :
    Binary64.toBits (castF64ToF32 (Binary64.ofBits z)) =
      (if rndShift (2 ^ 52 + bitMant z) 29 = 2 ^ 24 then
        normVal (bitSign z) (2 ^ 23) (bitExp z - 896 + 1)
       else normVal (bitSign z) (rndShift (2 ^ 52 + bitMant z) 29) (bitExp z - 896)) := by
  obtain ⟨hs2, _, hm, _⟩ := bits_decomp z hz
  have h := roundAbs_normal_spec (2 ^ 52 + bitMant z) (bitExp z) (by omega) (by omega) h1 h2
  rw [toBits_castF64ToF32 z hz, bitMag_norm (by omega), h,
    f32WidenBits_normSpecBits _ _ _ hs2 (by omega)]
  unfold normVal
  rw [Nat.mod_self, Nat.zero_mul,
    Nat.add_zero (bitSign z * 2 ^ 63 + (bitExp z - 896 + 1 + 896) * 2 ^ 52)]

private theorem f32_cast_i32_u64 {n : Nat} (h : n < 2147483648) :
    evalCast IntTy.i32 (u64v n) = .ok (i32v (n : Int)) := by
  rw [← i32v_nat n h]
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

private theorem eNegE {st : State} (k : Nat) (h : k < 2147483648) :
    EvE Gen.prog st (.un .neg ⟨32, true⟩ (f32E k)) (i32v (-(k : Int))) :=
  EvE.un (eE k h) (f32_i32_neg (by omega) (by omega))

/-- **`tg3json__f64_to_f32_widen_bits`** computes C's `(double)(float)x` on bit
    patterns: for every finite binary64 the result is the bit pattern of
    `Json.castF64ToF32` (nearest-even binary32, overflow to infinity). -/
theorem f64_to_f32_widen_bits_correct (lc : Locals) (m : Mem) (ro : Bool) (z : Nat)
    (h0 : lc 0 = some (.int IntTy.u64 z)) (hz : z < 2 ^ 64)
    (hfin : (z / 2 ^ 52) % 2048 ≠ 2047) :
    ∃ l', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__f64_to_f32_widen_bits.body
      (.ret (some (.int IntTy.u64 (Binary64.toBits (castF64ToF32 (Binary64.ofBits z))))))
      ⟨l', m, ro⟩ := by
  obtain ⟨hs2, he2, hm, _⟩ := bits_decomp z hz
  rw [f32_body_eq]
  have x1 : ExS Gen.prog ⟨lc, m, ro⟩ (.set 1 f32SignShr) .normal
      ⟨lc.upd 1 (u64v (bitSign z)), m, ro⟩ := ExS.set (eShr (evVarL h0) (by decide) (by omega))
  let l1 := lc.upd 1 (u64v (bitSign z))
  have a0 : l1 0 = some (u64v z) := by simp [l1, Locals.upd, h0]
  have x2 : ExS Gen.prog ⟨l1, m, ro⟩ (.set 2 f32ExpExpr) .normal
      ⟨l1.upd 2 (u64v (bitExp z)), m, ro⟩ :=
    ExS.set (eCast (eMask (k := 11) (eCast (eShr (evVarL a0) (by decide) (by omega)) (by omega))
      (EvE.const (u64v (2 ^ 11 - 1))) (by decide) (by omega)) (by omega))
  let l2 := l1.upd 2 (u64v (bitExp z))
  have b0 : l2 0 = some (u64v z) := by simp [l2, Locals.upd, a0]
  have x3 : ExS Gen.prog ⟨l2, m, ro⟩ (.set 3 f32MantExpr) .normal
      ⟨l2.upd 3 (u64v (bitMant z)), m, ro⟩ :=
    ExS.set (eCast (eMask (k := 52) (eCast (evVarL b0) (by omega))
      (EvE.const (u64v (2 ^ 52 - 1))) (by decide) (by omega)) (by omega))
  let l3 := l2.upd 3 (u64v (bitMant z))
  have c1 : l3 1 = some (u64v (bitSign z)) := by simp [l3, l2, l1, Locals.upd]
  have c2 : l3 2 = some (u64v (bitExp z)) := by simp [l3, l2, Locals.upd]
  have c3 : l3 3 = some (u64v (bitMant z)) := by simp [l3, Locals.upd]
  have g1 : ExS Gen.prog ⟨l3, m, ro⟩ (.ite f32ExpEq2047 (.ret (some (.var 0))) .skip) .normal
      ⟨l3, m, ro⟩ :=
    xGuardF (eEq (eCast (evVarL c2) (by omega)) (EvE.const (u64v 2047)) (by omega) (by decide)) hfin
  have hz0 := eEq (evVarL (m := m) (rr := ro) c2) eZero (by omega) (by decide)
  by_cases he0 : bitExp z = 0
  · rw [f32_zero_spec hz (by omega)]
    exact ⟨l3, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq g1 (ExS.seq_ret
      (ExS.ite (bc := true) (gcond hz0 he0) (truthy_boolVal true) (f32_zeroRet hs2 c1))))))⟩
  have g2 : ExS Gen.prog ⟨l3, m, ro⟩ (.ite f32ExpEq0 f32ZeroRet .skip) .normal ⟨l3, m, ro⟩ :=
    xGuardF hz0 he0
  let l4 := l3.upd 10 (i32v ((bitExp z : Int) - 1023))
  have x4 : ExS Gen.prog ⟨l3, m, ro⟩ f32SetE .normal ⟨l4, m, ro⟩ :=
    ExS.set (EvE.bin (EvE.cast (evVarL c2) (f32_cast_i32_u64 (by omega))) (eE 1023 (by decide))
      ((f32_i32_bin (op := .sub) (x := (bitExp z : Int)) (y := ((1023 : Nat) : Int)) (by omega) (by omega)
        (by omega) (by omega)).2.1 (by omega) (by omega)))
  have d3 : l4 3 = some (u64v (bitMant z)) := by simp [l4, Locals.upd, c3]
  let l5 := l4.upd 4 (u64v (2 ^ 52 + bitMant z))
  have x5 : ExS Gen.prog ⟨l4, m, ro⟩ f32SetM .normal ⟨l5, m, ro⟩ := by
    have hb := eBor (EvE.const (u64v (1 * 2 ^ 52))) (eCast (evVarL (m := m) (rr := ro) d3) (by omega))
      (by decide) (by omega)
    rw [or_mul_pow_add 1 (bitMant z) 52 hm, Nat.one_mul] at hb
    exact ExS.set (eCast hb (by omega))
  have e1 : l5 1 = some (u64v (bitSign z)) := by simp [l5, l4, Locals.upd, c1]
  have e4 : l5 4 = some (u64v (2 ^ 52 + bitMant z)) := by simp [l5, Locals.upd]
  have e10 : l5 10 = some (i32v ((bitExp z : Int) - 1023)) := by simp [l5, l4, Locals.upd]
  have hlt : ∀ k : Nat, k < 2147483648 → EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .lt (some ⟨32, true⟩) (.var 10) (.un .neg ⟨32, true⟩ (f32E k)))
      (boolVal (decide ((bitExp z : Int) - 1023 < -(k : Int)))) := fun k hk =>
    EvE.bin (evVarL e10) (eNegE k hk) (f32_i32_bin (op := .lt) (by omega) (by omega) (by omega)
      (by omega)).2.2.1
  have h150 := hlt 150 (by decide)
  have h126 := hlt 126 (by decide)
  have pre : ∀ {r : Outcome} {l' : Locals}, ExS Gen.prog ⟨l5, m, ro⟩
      (.seq (.ite f32ELt150 f32ZeroRet .skip) (.seq (.ite f32ELt126 f32SubBody .skip) f32NormBody))
      r ⟨l', m, ro⟩ → ExS Gen.prog ⟨lc, m, ro⟩ f32Body r ⟨l', m, ro⟩ := fun h =>
    ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq g1 (ExS.seq g2 (ExS.seq x4 (ExS.seq x5 h))))))
  by_cases hA : bitExp z < 873
  · rw [f32_zero_spec hz hA]
    exact ⟨l5, pre (ExS.seq_ret (ExS.ite (bc := true) (gcond h150 (by omega)) (truthy_boolVal true)
      (f32_zeroRet hs2 e1)))⟩
  have g3 : ExS Gen.prog ⟨l5, m, ro⟩ (.ite f32ELt150 f32ZeroRet .skip) .normal ⟨l5, m, ro⟩ :=
    xGuardF h150 (by omega)
  by_cases hB : bitExp z < 897
  · rw [f32_sub_spec hz (by omega) hB]
    obtain ⟨l', hx⟩ := f32_sub_exs (lc := l5) (m := m) (ro := ro) (M := 2 ^ 52 + bitMant z)
      (k := 926 - bitExp z) hs2 (by omega) (by omega) (by omega) (by omega) e1 e4
      (by rw [e10, show (bitExp z : Int) - 1023 = -((926 - bitExp z : Nat) : Int) - 97 by omega])
    exact ⟨l', pre (ExS.seq g3 (ExS.seq_ret (ExS.ite (bc := true) (gcond h126 (by omega))
      (truthy_boolVal true) hx)))⟩
  · rw [f32_norm_spec hz (by omega) (by omega)]
    obtain ⟨l', hx⟩ := f32_norm_exs (lc := l5) (m := m) (ro := ro) (M := 2 ^ 52 + bitMant z)
      (f := bitExp z - 896) hs2 (by omega) (by omega) (by omega) e1 e4
      (by rw [e10, show (bitExp z : Int) - 1023 = ((bitExp z - 896 : Nat) : Int) - 127 by omega])
    exact ⟨l', pre (ExS.seq g3 (ExS.seq (xGuardF h126 (by omega)) hx))⟩

/-! ## Interface used by `tg3json__parse_number` -/

theorem ofBits_b64Bits {x : Binary64} (hx : x.Finite) : Binary64.ofBits (b64Bits x) = x := by
  obtain ⟨s, e, mt⟩ := x
  obtain ⟨he, hm⟩ := hx
  simp only at he hm
  unfold Binary64.ofBits b64Bits
  cases s
  · simp only [Bool.false_eq_true, if_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · simp; omega
    · omega
    · omega
  · simp only [if_true]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · simp; omega
    · omega
    · omega

theorem b64Bits_castF64ToF32_lt {x : Binary64} (hx : x.Finite) :
    b64Bits (castF64ToF32 x) < 18446744073709551616 := by
  have h := toBits_castF64ToF32 (b64Bits x) (b64Bits_lt hx)
  rw [ofBits_b64Bits hx] at h
  change Binary64.toBits _ < _
  rw [h]; exact f32WidenBits_lt _

theorem b64Bits_castF64ToF32_zero (s : Bool) :
    b64Bits (castF64ToF32 ⟨s, 0, 0⟩) = b64Bits ⟨s, 0, 0⟩ := by
  have hx : (⟨s, 0, 0⟩ : Binary64).Finite := ⟨Nat.zero_lt_succ _, Nat.two_pow_pos _⟩
  have h := f32_zero_spec (z := b64Bits ⟨s, 0, 0⟩) (b64Bits_lt hx) (by cases s <;> decide)
  rw [ofBits_b64Bits hx] at h
  change Binary64.toBits _ = _
  rw [h]; cases s <;> decide

/-- The call `tg3json__f64_to_f32_widen_bits(bits)` as an expression. -/
theorem f64_to_f32_ev {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {x : Binary64}
    (hx : x.Finite) (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.int IntTy.u64 (b64Bits x))) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.call 101 [e])
      (.int IntTy.u64 (b64Bits (castF64ToF32 x))) := by
  have hfin : (b64Bits x / 2 ^ 52) % 2048 ≠ 2047 := by
    have h := congrArg Binary64.exp (ofBits_b64Bits hx)
    change (b64Bits x / 2 ^ 52) % 2048 = x.exp at h
    rw [h]; have := hx.1; omega
  obtain ⟨l', h⟩ := f64_to_f32_widen_bits_correct
    (frameLocals Gen.tg3json__f64_to_f32_widen_bits.params [.int IntTy.u64 (b64Bits x)]) m true
    (b64Bits x) rfl (b64Bits_lt hx) hfin
  rw [ofBits_b64Bits hx] at h
  exact EvE.call (EvArgs.cons he EvArgs.nil) rfl rfl h

end GlTF.C.Proofs
