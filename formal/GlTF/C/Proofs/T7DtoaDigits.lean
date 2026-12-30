import GlTF.Json

/-! Exact integer model of the stopping and rounding branches of
    tg3json__dtoa_c. The bignum representation and C control flow are
    separate proof obligations. -/
namespace GlTF.C.Proofs.DtoaDigits

/-- At a binary midpoint, the even binary significand owns the boundary. -/
def inside (distance margin : Nat) (even : Bool) : Bool :=
  decide (distance < margin) || (decide (distance = margin) && even)

/-- The upper margin doubles at normal powers of two above the smallest normal. -/
def upper (margin : Nat) (asym : Bool) := if asym then margin * 2 else margin

def stop (r den margin : Nat) (even asym : Bool) :=
  inside r margin even || inside (den-r) (upper margin asym) even

def roundUp (r den margin digit : Nat) (even asym : Bool) :=
  inside (den-r) (upper margin asym) even &&
    (!inside r margin even || decide (r > den-r) ||
      (decide (r = den-r) && decide (digit % 2 = 1)))

variable {r den margin digit : Nat} {even asym : Bool}

theorem midpoint : inside margin margin even = even := by simp [inside]

/-- The chosen endpoint is admissible and no farther away than the other
    admissible endpoint. Equal distances prefer an even decimal digit. -/
theorem choice (done : stop r den margin even asym = true) :
    let lo := inside r margin even
    let hi := inside (den-r) (upper margin asym) even
    if roundUp r den margin digit even asym then
      hi = true ∧ (lo = true → den-r ≤ r ∧ (den-r = r → (digit+1) % 2 = 0))
    else
      lo = true ∧ (hi = true → r ≤ den-r ∧ (r = den-r → digit % 2 = 0)) := by
  unfold stop at done
  cases h : inside r margin even <;>
    cases g : inside (den-r) (upper margin asym) even <;>
      simp [roundUp,h,g] at done ⊢ <;> split <;> omega

/-- One division by repeated subtraction, followed by the next decimal
    place if neither neighbor fits. -/
def count (den : Nat) (even asym : Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n+1, rem, m =>
    let r := rem % den
    if stop r den m even asym then some 1
    else (count den even asym n (10*r) (10*m)).map (· + 1)

theorem terminates {n rem : Nat} (pos : 0 < den) (bound : den < 2 * 10^n * margin) :
    ∃ k, count den even asym (n+1) rem margin = some k ∧ 1 ≤ k ∧ k ≤ n+1 := by
  induction n generalizing rem margin with
  | zero =>
    have done : stop (rem % den) den margin even asym = true := by
      have := Nat.mod_lt rem pos
      simp at bound
      by_cases low : rem % den < margin
      · simp [stop,inside,low]
      have high : den - rem % den < upper margin asym := by unfold upper; split <;> omega
      simp [stop,inside,high]
    exact ⟨1,by simp [count,done],by decide,by decide⟩
  | succ n ih =>
    rw [count]
    split
    · exact ⟨1,rfl,by decide,by omega⟩
    · rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_assoc (2 * 10^n)] at bound
      obtain ⟨k,h,lo,hi⟩ := ih (rem := 10 * (rem % den)) bound
      exact ⟨k+1,by simp [h],by omega,by omega⟩

/-- Four units per ulp. The shared scale absorbs the positive powers of
    two and ten used to normalize the numerator and the lower margin. -/
theorem seventeen {mant scale : Nat} (pos : 0 < den)
    (normalized : den ≤ 4 * mant * scale)
    (size : mant < 2^53) (power : asym = true → mant = 2^52) :
    ∃ k, count den even asym 17 (4 * mant * scale) ((if asym then 1 else 2) * scale) =
      some k ∧ 1 ≤ k ∧ k ≤ 17 := by
  apply terminates (n := 16) pos
  have large : 0 < scale := by
    by_cases h : 0 < scale
    · exact h
    have : scale = 0 := by omega
    simp [this] at normalized
    omega
  rw [← Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt normalized
  apply Nat.mul_lt_mul_of_pos_right _ large
  cases asym <;> simp at power ⊢ <;> omega

/-- A normalized numerator yields a single decimal digit. The remainder
    scaled for the next iteration satisfies the same upper bound. -/
theorem digit_step {rem : Nat} (pos : 0 < den) (small : rem < 10 * den) :
    rem / den < 10 ∧ 10 * (rem % den) < 10 * den ∧
    (den ≤ rem → 0 < rem / den) := by
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr small,?_,?_⟩
  · have := Nat.mod_lt rem pos
    omega
  · intro h
    exact Nat.div_pos h pos

open GlTF.Json

def significand (x : Binary64) := if x.exp = 0 then x.mant else 2^52 + x.mant
def asymmetric (x : Binary64) := decide (x.exp > 1 ∧ x.mant = 0)

/-- Instantiate the bound with the implicit leading bit, binary parity
    and lower margin used by the finite binary64 branch. -/
theorem finite_count (x : Binary64) (finite : x.Finite) {scale : Nat}
    (pos : 0 < den) (normalized : den ≤ 4 * significand x * scale) :
    ∃ k, count den (decide (x.mant % 2 = 0)) (asymmetric x) 17 (4 * significand x * scale)
      ((if asymmetric x then 1 else 2) * scale) = some k ∧ 1 ≤ k ∧ k ≤ 17 := by
  apply seventeen pos normalized
  · have := finite.2
    unfold significand
    split <;> omega
  · simp only [asymmetric,decide_eq_true_eq]
    rintro ⟨h,z⟩
    simp [significand,z,show x.exp ≠ 0 by omega]

end GlTF.C.Proofs.DtoaDigits
