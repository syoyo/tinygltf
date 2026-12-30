import GlTF.C.Proofs.T7DtoaExtract
import GlTF.C.Proofs.T7DtoaDecimal

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 2000000

/-- Scalar recurrence with unsigned C arithmetic. The loop state contains
    only a coefficient, a numerator, and the current lower margin. -/
def scalar (x : Binary64) (den : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | n+1, a, m, c =>
    let r := a % den
    let d := a / den
    let v := ((c * 10) % 2^64 + d) % 2^64
    if stop r den m (even x) (asymmetric x) then
      some (if roundUp r den m d (even x) (asymmetric x) then (v+1) % 2^64 else v)
    else scalar x den n (10*r) (10*m) v

theorem scalar_emit {x : Binary64} {den a s n : Nat} {ds : List Nat} {z : Result}
    (pos : 0 < den) (small : a < 10*den) (valid : ∀ d ∈ ds, d < 10)
    (len : ds.length + n ≤ 17)
    (run : emit x den n a s ds = some z) :
    scalar x den n a (margin x s) (coeff ds) = some (coeff z.digits * 10^z.zeros) ∧
    coeff z.digits * 10^z.zeros < 2^64 ∧ z.zeros ≤ 18 := by
  induction n generalizing a s ds with
  | zero => simp [emit] at run
  | succ n ih =>
    obtain ⟨digit,next,_⟩ := digit_step pos small
    have good : ∀ d ∈ a/den :: ds, d < 10 := by simp [digit]; exact valid
    have b := scalar_bound _ good (by simp; omega)
    have app : ((coeff ds * 10) % 2^64 + a/den) % 2^64 = coeff (a/den::ds) := by
      rw [coeff] at b ⊢
      rw [Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_succ_lt b) : coeff ds * 10 < 2^64),
          Nat.mod_eq_of_lt (by omega : coeff ds * 10 + a/den < 2^64)]
      omega
    rw [emit] at run
    rw [scalar]
    dsimp only at run ⊢
    rw [app]
    split at run
    · rename_i yes
      rw [ite_eq_left yes]
      split at run
      · rename_i high
        cases run
        obtain ⟨eq,_,size⟩ := carry_correct _ good
        simp only [List.length_cons] at size
        simp only [high,↓reduceIte,eq,Nat.mod_eq_of_lt b]
        exact ⟨True.intro,b,by split at size <;> omega⟩
      · rename_i low
        cases run
        simp only [ite_eq_right low,Nat.pow_zero,Nat.mul_one]
        exact ⟨True.intro,by omega,by decide⟩
    · rename_i no
      rw [ite_eq_right no,← show margin x (10*s) = 10 * margin x s by
        unfold margin; rw [← Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_assoc]]
      exact ih next good (by simp; omega) run

/-- For every finite nonzero input, the scalar model supplies the exact
    uint64_t consumed by the translated trim loop. Its output coefficient
    and adjusted exponent satisfy the specification parser contract. -/
theorem scalar_decimal {x : Binary64} (finite : x.Finite) (p : 0 < significand x) :
    let init := prepare finite p
    ∃ c k t q : Nat, scalar x init.den 17 (4 * significand x * init.scale)
        (margin x init.scale) 0 = some c ∧
      c < 2^64 ∧ 1 ≤ k ∧ k ≤ 17 ∧ t ≤ 18 ∧ q % 10 ≠ 0 ∧
      (∀ l : Locals, ∀ m : Mem, ∀ e : Int,
        l 7 = some (.int IntTy.u64 c) →
        l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)) →
        -2147483648 ≤ e → e + 18 < 2147483648 →
        ∃ out, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c_loop2 .normal ⟨out,m,false⟩ ∧
          out 7 = some (.int IntTy.u64 q) ∧
          out 9 = some (.int IntTy.i32 (IntTy.i32.wrap (e+t))) ∧
          ∀ i, i ≠ 7 → i ≠ 9 → out i = l i) ∧
      ∀ token n, parseNumber token = some (n,[]) →
        n.exactValue = decimalValue x.sign q (init.exponent+1-k+t) →
        Write.FmtOk token x := by
  intro init
  obtain ⟨z,k,run,_,lo,hi,fmt⟩ := binary64_decimal finite p
  obtain ⟨eq,bound,zeros⟩ := scalar_emit init.pos init.high (by simp) (by decide) run
  refine ⟨_,k,z.zeros,coeff z.digits,eq,bound,lo,hi,zeros,
    emit_nonzero init.pos init.high (by simp) (.inl init.low) run,?_,fmt⟩
  intro l m e hc he lower upper
  exact emit_trim_exec init.pos init.low init.high run m e hc he bound lower (by omega)

end GlTF.C.Proofs.DtoaDigits
