import GlTF.C.Proofs.T7DtoaNormalize
import GlTF.C.Proofs.T7DtoaInterval

/-! Exact recurrence of the finite formatter, retaining the unrounded
    prefix, final remainder, and decimal places removed by a carry. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.Json
set_option maxHeartbeats 3000000

structure Result where
  digits : List Nat
  zeros : Nat
  rem : Nat
  digit : Nat
  scaled : Nat

def margin (x : Binary64) (s : Nat) := (if asymmetric x then 1 else 2)*s
def even (x : Binary64) := decide (x.mant % 2 = 0)
def up (x : Binary64) (den : Nat) (a : Result) :=
  roundUp a.rem den (margin x a.scaled) a.digit (even x) (asymmetric x)

def emit (x : Binary64) (den : Nat) : Nat → Nat → Nat → List Nat → Option Result
  | 0, _, _, _ => none
  | n+1, a, s, ds =>
    let r := a % den
    let d := a / den
    if stop r den (margin x s) (even x) (asymmetric x) then
      let out := if roundUp r den (margin x s) d (even x) (asymmetric x) then carry (d::ds)
                 else (d::ds,0)
      some ⟨out.1,out.2,r,d,s⟩
    else emit x den n (10*r) (10*s) (d::ds)

structure Output (x : Binary64) (den : Nat) (a : Result) : Prop where
  valid : ∀ d ∈ a.digits, d < 10
  positive : 0 < a.scaled
  remainder : a.rem < den
  accepted : stop a.rem den (margin x a.scaled) (even x) (asymmetric x) = true
  exact_value : coeff a.digits * 10^a.zeros * den + a.rem =
    4 * significand x * a.scaled + (if up x den a then den else 0)

variable {x : Binary64} {den n a s k : Nat} {ds : List Nat}

theorem emit_correct (pos : 0 < den) (small : a < 10*den) (scale : 0 < s)
    (valid : ∀ d ∈ ds, d < 10)
    (inv : coeff ds * (10*den) + a = 4 * significand x * s)
    (steps : count den (even x) (asymmetric x) n a (margin x s) = some k) :
    ∃ z, emit x den n a s ds = some z ∧ Output x den z ∧
      z.scaled * 10 = s * 10^k ∧ z.digits.length ≤ ds.length + k := by
  induction n generalizing a s ds k with
  | zero => simp [count] at steps
  | succ n ih =>
    have bound := digit_step pos small
    have good : ∀ d ∈ a/den::ds, d < 10 := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|e
      · exact bound.1
      · exact valid _ e
    have identity : coeff (a/den::ds) * den + a%den = 4 * significand x * s := by
      rw [coeff,Nat.add_mul,← inv,Nat.mul_comm 10 (coeff ds),Nat.mul_assoc (coeff ds),
        Nat.mul_comm (a / den) den]
      have := Nat.div_add_mod a den
      omega
    rw [count] at steps
    rw [emit]
    dsimp only
    split
    · rename_i yes
      rw [ite_eq_left yes] at steps
      cases steps
      split
      · rename_i u
        obtain ⟨value,digits,len⟩ := carry_correct _ good
        refine ⟨_,rfl,⟨digits,scale,Nat.mod_lt _ pos,yes,?_⟩,by simp,?_⟩
        · simp only [up,u,↓reduceIte,value,Nat.add_mul,Nat.one_mul]
          omega
        · simp at len
          have nonempty : (carry (a / den :: ds)).2 > 0 ∨
              (carry (a / den :: ds)).1.length = ds.length + 1 := by
            simp only [carry]; split <;> simp
          dsimp only
          split at len <;> omega
      · rename_i u
        exact ⟨_,rfl,⟨good,scale,Nat.mod_lt _ pos,yes,by simpa [up,u] using identity⟩,
          by simp,by simp⟩
    · rename_i no
      rw [ite_eq_right no] at steps
      obtain ⟨j,more,rfl⟩ := Option.map_eq_some_iff.mp steps
      have m : margin x (10*s) = 10 * margin x s := by unfold margin; split <;> omega
      rw [← m] at more
      have next : coeff (a/den::ds) * (10*den) + 10*(a%den) =
          4 * significand x * (10*s) := by
        rw [Nat.mul_left_comm,← Nat.mul_add,identity,Nat.mul_left_comm]
      obtain ⟨z,run,out,mul,len⟩ := ih bound.2.1 (by omega) good next more
      refine ⟨z,run,out,?_,by simp at len; omega⟩
      rw [mul,Nat.pow_succ,Nat.mul_comm 10 s,Nat.mul_assoc,Nat.mul_comm 10]

theorem finite_emit (finite : x.Finite) (pos : 0 < den)
    (normalized : den ≤ 4 * significand x * s) (small : 4 * significand x * s < 10*den) :
    ∃ z, emit x den 17 (4 * significand x * s) s [] = some z ∧
      Output x den z ∧ z.digits.length ≤ 17 := by
  obtain ⟨k,steps,_,limit⟩ := finite_count x finite pos normalized
  have hs : 0 < s := by
    cases s
    · simp at normalized; omega
    · omega
  obtain ⟨z,run,out,_,len⟩ := emit_correct pos small hs (ds := []) (by simp)
    (x := x) (by simp [coeff]) steps
  exact ⟨z,run,out,by simp at len; omega⟩

def gridRound (a b : Nat) := roundQuotRem (a / b) (a % b) b

private theorem grid {m r : Nat} (eq : a = m * den + r) (lt : r < den) :
    gridRound a den = roundQuotRem m r den := by
  have d := Nat.div_eq_of_lt_le (k := m) (n := den) (m := a) (by omega)
    (by rw [Nat.add_mul,Nat.one_mul]; omega)
  have rem := Nat.div_add_mod a den
  rw [d,Nat.mul_comm den m] at rem
  rw [gridRound,d,show a % den = r by omega]

private theorem below {m r : Nat} (p : 0 < m) (hs : 0 < s)
    (eq : a + r = m * (2*s)) (lo : inside r s (decide (m % 2 = 0)) = true) :
    gridRound a (2*s) = m := by
  by_cases z : r = 0
  · rw [grid (m := m) (r := 0) (by omega) (by omega)]
    simp [roundQuotRem,show 0 < 2*s by omega]
  have small : r ≤ s := by simp [inside] at lo; omega
  rw [grid (m := m-1) (r := 2*s-r) (by rw [Nat.mul_sub_right_distrib,Nat.one_mul]; have := Nat.mul_le_mul_right (2*s) p; rw [Nat.one_mul] at this; omega)
    (by omega)]
  exact lower_round p hs lo

/-- On the lower side of a normal power of two the grid has twice as
    many points. A result of 2^53 there carries into the next binade. -/
theorem Output.rounds {z : Result} (h : Output x den z) (p : 0 < significand x) :
    let candidate := coeff z.digits * 10^z.zeros * den
    if !up x den z && asymmetric x && decide (z.rem ≠ 0) then
      gridRound candidate (2*z.scaled) = 2^53
    else gridRound candidate (4*z.scaled) = significand x := by
  have eq := h.exact_value
  have parity : x.mant % 2 = significand x % 2 := by unfold significand; split <;> omega
  have good := choice (digit := z.digit) h.accepted
  have hs := h.positive
  have lt := h.remainder
  dsimp only at good ⊢
  rw [Nat.mul_comm 4 (significand x),Nat.mul_assoc (significand x) 4] at eq
  by_cases u : up x den z = true
  · rw [ite_eq_left u] at eq
    simp only [u,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    unfold up at u
    rw [ite_eq_left u] at good
    have hi := good.1
    have size : upper (margin x z.scaled) (asymmetric x) = 2*z.scaled := by
      unfold margin upper; split <;> omega
    rw [size,even,parity] at hi
    have bound : den-z.rem ≤ 2*z.scaled := by simp [inside] at hi; omega
    rw [grid (m := significand x) (r := den-z.rem) (by omega) (by omega)]
    simpa [← Nat.mul_assoc] using upper_round (by omega) hi
  · rw [ite_eq_right u] at eq
    have down := Bool.eq_false_iff.mpr u
    simp only [down,Bool.not_false,Bool.true_and]
    unfold up at u
    rw [ite_eq_right u] at good
    have lo := good.1
    by_cases z0 : z.rem = 0
    · simp only [z0,ne_eq,not_true_eq_false,decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      rw [grid (m := significand x) (r := 0) (by omega) (by omega)]
      simp [roundQuotRem,show 0 < 4*z.scaled by omega]
    simp only [decide_eq_true z0,Bool.and_true]
    split
    · rename_i asym
      obtain ⟨gt,zero⟩ := (of_decide_eq_true asym : x.exp > 1 ∧ x.mant = 0)
      have sig : significand x = 2^52 := by simp [significand,zero,show x.exp ≠ 0 by omega]
      rw [sig] at eq
      simp only [margin,even,asym,↓reduceIte,Nat.one_mul,zero] at lo
      exact below (by decide) hs (by rw [← Nat.mul_assoc] at eq ⊢; omega) lo
    · rename_i asym
      unfold margin even at lo
      rw [ite_eq_right asym,parity] at lo
      have fact : 4*z.scaled = 2*(2*z.scaled) := by omega
      rw [fact] at eq ⊢
      exact below p (by omega) (by omega) lo

end GlTF.C.Proofs.DtoaDigits
