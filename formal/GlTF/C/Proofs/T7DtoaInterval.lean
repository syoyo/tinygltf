import GlTF.C.Proofs.T7DtoaDigits

/-! Convert the exact decimal stopping test to the quotient/remainder
    rounding rule used in Json.roundAbsBinary64. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.Json
variable {m scale r den digit : Nat}

theorem lower_round (p : 0 < m) (s : 0 < scale)
    (lo : inside r scale (decide (m % 2 = 0)) = true) :
    roundQuotRem (m-1) (2*scale-r) (2*scale) = m := by
  simp only [inside,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at lo
  unfold roundQuotRem
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem upper_round (_s : 0 < scale)
    (hi : inside r scale (decide (m % 2 = 0)) = true) :
    roundQuotRem m r (2*scale) = m := by
  simp only [inside,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hi
  unfold roundQuotRem
  split <;> first | omega | split <;> first | omega | split <;> omega

/-- The four-unit binary grid above the value and the two-unit grid
    below powers of two give the same result at the binade transition.
    At that transition, the lower-binade significand rounds to 2^53. -/
theorem endpoint (x : Binary64) (p : 0 < significand x) (s : 0 < scale)
    (done : stop r den ((if asymmetric x then 1 else 2)*scale)
      (decide (x.mant % 2 = 0)) (asymmetric x) = true) :
    let up := roundUp r den ((if asymmetric x then 1 else 2)*scale) digit
      (decide (x.mant % 2 = 0)) (asymmetric x)
    if up then roundQuotRem (significand x) (den-r) (4*scale) = significand x
    else if asymmetric x then roundQuotRem (2^53-1) (2*scale-r) (2*scale) = 2^53
    else roundQuotRem (significand x-1) (4*scale-r) (4*scale) = significand x := by
  have good := choice (digit := digit) done
  have parity : x.mant % 2 = significand x % 2 := by unfold significand; split <;> omega
  dsimp only at good ⊢
  by_cases up : roundUp r den ((if asymmetric x then 1 else 2)*scale) digit (decide (x.mant % 2 = 0)) (asymmetric x) = true
  · rw [ite_eq_left up] at good ⊢
    have hi := good.1
    have size : upper ((if asymmetric x then 1 else 2)*scale) (asymmetric x) = 2*scale := by
      unfold upper; split <;> omega
    rw [size,parity] at hi
    simpa [← Nat.mul_assoc] using upper_round (by omega) hi
  · rw [ite_eq_right up] at good ⊢
    have lo := good.1
    split
    · rename_i a
      have zero := (of_decide_eq_true a : x.exp > 1 ∧ x.mant = 0).2
      simp only [a,↓reduceIte,Nat.one_mul,zero] at lo
      exact lower_round (m := 2^53) (by decide) s lo
    · rename_i a
      rw [ite_eq_right a,parity] at lo
      simpa [← Nat.mul_assoc] using lower_round p (by omega) lo

end GlTF.C.Proofs.DtoaDigits
