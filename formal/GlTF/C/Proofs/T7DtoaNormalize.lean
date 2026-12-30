import GlTF.C.Proofs.T7DtoaDigits

namespace GlTF.C.Proofs.DtoaDigits
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1200

/-- Magnitude of the C estimate, which divides toward zero. -/
def estimate (k : Nat) := k * 30103 / 100000

private theorem estimates :
    (List.range 1075).all (fun k => decide (10^estimate k ≤ 2^k ∧ 2^k < 10^(estimate k+1))) = true := by
  decide

theorem exponent_bounds (k : Nat) (h : k ≤ 1074) :
    10^estimate k ≤ 2^k ∧ 2^k < 10^(estimate k+1) := by
  exact of_decide_eq_true (List.all_eq_true.mp estimates k (List.mem_range.mpr (by omega)))

/-- The arguments represent an exact positive ratio a/b. For nonnegative
    binary exponent k the estimate scales the denominator. -/
theorem scale_pos {a b k : Nat} (lim : k ≤ 1023)
    (lo : b * 2^k ≤ a) (hi : a < b * 2^(k+1)) :
    b * 10^estimate k ≤ a ∧ a < 20 * (b * 10^estimate k) := by
  obtain ⟨lower,upper'⟩ := exponent_bounds k (by omega)
  have l := Nat.mul_le_mul_left b lower
  have u := Nat.mul_le_mul_left b (Nat.le_of_lt upper')
  rw [Nat.pow_succ] at hi
  rw [Nat.pow_succ,← Nat.mul_assoc] at u
  rw [← Nat.mul_assoc] at hi
  omega

/-- For negative binary exponent -k the estimate scales the numerator. -/
theorem scale_neg {a b k : Nat} (lim : k ≤ 1074)
    (lo : b ≤ a * 2^k) (hi : a * 2^k < 2*b) :
    b ≤ 10 * (a * 10^estimate k) ∧ a * 10^estimate k < 2*b := by
  obtain ⟨lower,upper'⟩ := exponent_bounds k lim
  have l := Nat.mul_le_mul_left a lower
  have u := Nat.mul_le_mul_left a (Nat.le_of_lt upper')
  rw [Nat.pow_succ,← Nat.mul_assoc] at u
  omega

/-- At most one iteration of the C lower correction is needed. The
    subsequent upper correction then establishes a nonzero leading digit. -/
theorem normalize {a b : Nat} (_pos : 0 < b) (lo : b ≤ 10*a) (hi : a < 20*b) :
    let rem := if a < b then 10*a else a
    let den := if rem ≥ 10*b then 10*b else b
    den ≤ rem ∧ rem < 10*den ∧ (a < b → rem < 10*b) := by
  dsimp
  split <;> split <;> omega

/-- The reference stores digits least significant first. -/
def coeff : List Nat → Nat
  | [] => 0
  | d::ds => d + 10 * coeff ds

def carry : List Nat → List Nat × Nat
  | [] => ([1],0)
  | d::ds => if d = 9 then
      let r := carry ds
      (r.1,r.2+1)
    else ((d+1)::ds,0)

theorem carry_correct (ds : List Nat) (valid : ∀ d ∈ ds, d < 10) :
    coeff (carry ds).1 * 10^(carry ds).2 = coeff ds + 1 ∧
    (∀ d ∈ (carry ds).1, d < 10) ∧
    (carry ds).1.length + (carry ds).2 =
      ds.length + (if ds.all (· == 9) then 1 else 0) := by
  induction ds with
  | nil => simp [carry,coeff]
  | cons d ds ih =>
    obtain ⟨value,digits,len⟩ := ih (fun x h => valid _ (by simp [h]))
    have hd := valid d (by simp)
    by_cases nine : d = 9
    · subst d
      simp only [carry,↓reduceIte,coeff,Nat.pow_succ,← Nat.mul_assoc,value,
        List.length_cons,List.all_cons,beq_self_eq_true,Bool.true_and]
      exact ⟨by omega,digits,by omega⟩
    · simp [carry,nine,coeff]
      grind

/-- Each C multiply-add appends a digit. Even rounding up after the last
    iteration leaves the coefficient representable in uint64_t. -/
theorem scalar_bound (ds : List Nat) (valid : ∀ d ∈ ds, d < 10)
    (len : ds.length ≤ 17) : coeff ds + 1 < 2^64 := by
  have bound : coeff ds < 10^ds.length := by
    clear len
    induction ds with
    | nil => decide
    | cons d ds ih =>
      have hd := valid d (by simp)
      have h := ih (fun x hx => valid x (by simp [hx]))
      rw [coeff, List.length_cons, Nat.pow_succ]
      omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 10) len
  omega

/-- Division by ten and exponent increment preserve the decimal value.
    The first conjunct gives a decreasing loop measure. -/
theorem scalar_trim (c k : Nat) (pos : 0 < c) (zero : c % 10 = 0) :
    c / 10 < c ∧ 0 < c / 10 ∧ c / 10 * 10^(k+1) = c * 10^k := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm (10^k), ← Nat.mul_assoc,
      show c / 10 * 10 = c by omega]

/-- A scalar increment followed by removing factors of ten gives exactly
    the reference carry, including the case of all nines. -/
theorem scalar_carry (ds : List Nat) (valid : ∀ d ∈ ds, d < 10) :
    (coeff ds + 1) / 10^(carry ds).2 = coeff (carry ds).1 ∧
    coeff (carry ds).1 % 10 ≠ 0 := by
  constructor
  · rw [← (carry_correct ds valid).1, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  · induction ds with
    | nil => decide
    | cons d ds ih =>
      have hd := valid d (by simp)
      by_cases nine : d = 9
      · subst d
        simpa [carry] using ih (fun x hx => valid x (by simp [hx]))
      · simp only [carry, nine, ↓reduceIte, coeff]
        omega

end GlTF.C.Proofs.DtoaDigits
