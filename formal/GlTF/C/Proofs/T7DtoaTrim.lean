import GlTF.C.Proofs.T7DtoaEmit
import GlTF.C.Proofs.T7DtoaScale
import GlTF.C.Proofs.T7DtoaNormalize
import GlTF.C.Proofs.T3Glue

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C
set_option maxHeartbeats 2000000

/-- Execution of the actual trailing-zero loop. Only coefficient and
    exponent change, including when the signed exponent crosses zero. -/
theorem trim_exec {l : Locals} (m : Mem) (c k : Nat) (e : Int)
    (hc : l 7 = some (.int IntTy.u64 (c * 10^k)))
    (he : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (small : c * 10^k < 18446744073709551616) (nz : c % 10 ≠ 0)
    (lo : -2147483648 ≤ e) (hi : e + k < 2147483648) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c_loop2 .normal ⟨out,m,false⟩ ∧
      out 7 = some (.int IntTy.u64 c) ∧
      out 9 = some (.int IntTy.i32 (IntTy.i32.wrap (e+k))) ∧
      ∀ i, i ≠ 7 → i ≠ 9 → out i = l i := by
  induction k generalizing l e with
  | _ =>
    have ten : EvE Gen.prog ⟨l,m,false⟩ (.cast IntTy.u64 (.const (.int IntTy.u32 10)))
        (.int IntTy.u64 10) := EvE.cast (.const _) rfl
    have zero : EvE Gen.prog ⟨l,m,false⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
        (.int IntTy.u64 0) := EvE.cast (.const _) rfl
    have guard := EvE.bin (EvE.bin (EvE.var hc) ten
      (td_evalBin_mod_u64_small _ 10 small (by decide) (by decide))) zero
      (evalBin_eq_u64_lit _ 0 (by omega) (by decide))
    unfold Gen.tg3json__dtoa_c_loop2
    first
    | rw [decide_eq_false (by simpa using nz)] at guard
      exact ⟨l,ExS.loop_brk (ExS.ite (bc := false) guard rfl ExS.brk),
        by simpa using hc,by simpa using he,fun _ _ _ => rfl⟩
    | rename_i k ih
      have eq : c * 10^(k+1) = c * 10^k * 10 := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [decide_eq_true (by rw [eq]; omega)] at guard
      have div := EvE.bin (EvE.var hc) ten (evalBin_div_u64 _ 10 small (by decide) (by decide))
      rw [show c * 10^(k+1) / 10 = c * 10^k by rw [eq]; omega] at div
      let a := l.upd 7 (.int IntTy.u64 (c * 10^k))
      have exp : a 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)) := by simp [a,he]
      have plus := evalBin_add_i32_toIntWrap (IntTy.i32.wrap e) 1 (sx_i32_wrap_lt e)
        (by decide) (by rw [sx_i32_toInt_wrap e lo (by omega),td_toInt_i32_small 1 (by decide)]; omega)
        (by rw [sx_i32_toInt_wrap e lo (by omega),td_toInt_i32_small 1 (by decide)]; omega)
      rw [sx_i32_toInt_wrap e lo (by omega),td_toInt_i32_small 1 (by decide)] at plus
      have inc : EvE Gen.prog ⟨a,m,false⟩ (.cast IntTy.i32 (.bin .add (some IntTy.i32)
          (.cast IntTy.i32 (.var 9)) (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (IntTy.i32.wrap (e+1))) :=
        EvE.cast (EvE.bin (EvE.cast (.var exp) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt e)))
          (.const _) plus) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _))
      obtain ⟨out,run,x,y,f⟩ := ih (l := a.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (e+1))))
        (e+1) (by simp [a]) (by simp) (by rw [eq] at small; omega) (by omega) (by omega)
      refine ⟨out,ExS.loop_next (ExS.ite (bc := true) guard rfl
        (ExS.seq (ExS.set div) (ExS.set inc))) (.inl rfl) ExS.skip run,x,?_,?_⟩
      · rw [show e + ↑(k+1) = e + 1 + k by omega]; exact y
      · intro i h j
        rw [f i h j]
        simp [a,h,j]

/-- The multiplication and addition in loop 1 are exact, even on digit 17. -/
theorem append_exec {l : Locals} (m : Mem) (ds : List Nat) (d : Nat)
    (valid : ∀ i ∈ ds, i < 10) (hd : d < 10) (len : ds.length < 17)
    (hc : l 7 = some (.int IntTy.u64 (coeff ds)))
    (digit : l 18 = some (.int IntTy.i32 d)) :
    ExS Gen.prog ⟨l,m,false⟩
      (.set 7 (.bin .add (some IntTy.u64)
        (.bin .mul (some IntTy.u64) (.var 7) (.cast IntTy.u64 (.const (.int IntTy.u32 10))))
        (.cast IntTy.u64 (.var 18)))) .normal
      ⟨l.upd 7 (.int IntTy.u64 (coeff (d::ds))),m,false⟩ := by
  have b := scalar_bound (d::ds) (by simp [hd]; exact valid) (by simp; omega)
  rw [coeff] at b
  have mul := evalBin_mul_u64 (coeff ds) 10 (by omega) (by decide)
  rw [Nat.mod_eq_of_lt (by omega : coeff ds * 10 < 18446744073709551616)] at mul
  rw [coeff, Nat.add_comm d, Nat.mul_comm 10]
  exact ExS.set (EvE.bin (EvE.bin (.var hc) (.cast (.const _) rfl) mul)
    (.cast (.var digit) (td_evalCast_u64_i32 d (by omega)))
    (td_evalBin_add_u64_small _ _ (by omega) (by omega) (by omega)))

/-- Increment in the round-up branch followed by the actual trim loop. -/
theorem carry_exec {l : Locals} (m : Mem) (ds : List Nat) (e : Int)
    (valid : ∀ i ∈ ds, i < 10) (len : ds.length ≤ 17)
    (hc : l 7 = some (.int IntTy.u64 (coeff ds)))
    (he : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (lo : -2147483648 ≤ e) (hi : e + 18 < 2147483648) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩
      (.seq (.set 7 (.cast IntTy.u64 (.bin .add (some IntTy.u64)
        (.cast IntTy.u64 (.var 7)) (.const (.int IntTy.u64 1)))))
        Gen.tg3json__dtoa_c_loop2) .normal ⟨out,m,false⟩ ∧
      out 7 = some (.int IntTy.u64 (coeff (carry ds).1)) ∧
      out 9 = some (.int IntTy.i32 (IntTy.i32.wrap (e+(carry ds).2))) ∧
      ∀ i, i ≠ 7 → i ≠ 9 → out i = l i := by
  have b := scalar_bound ds valid len
  obtain ⟨eq,_,sz⟩ := carry_correct ds valid
  obtain ⟨out,run,x,y,f⟩ := trim_exec
    (l := l.upd 7 (.int IntTy.u64 (coeff ds + 1))) m (coeff (carry ds).1) (carry ds).2 e
    (by simp [eq]) (by simp [he]) (by rw [eq]; exact b) (scalar_carry ds valid).2
    lo (by split at sz <;> omega)
  refine ⟨out,ExS.seq (ExS.set (EvE.cast (EvE.bin
    (EvE.cast (.var hc) (bnCast_u64_u64 _ (by omega))) (.const _)
    (td_evalBin_add_u64_small _ 1 (by omega) (by decide) b))
    (bnCast_u64_u64 _ b))) run,x,y,?_⟩
  intro i h j
  simp [f i h j,h]

/-- After a continuation the lower candidate was rejected at the previous
    precision. A zero next digit cannot turn that candidate into a valid
    round-down, since distance and margin both grow by ten. -/
theorem emit_nonzero {x : GlTF.Json.Binary64} {den a s n : Nat} {ds : List Nat} {z : Result}
    (pos : 0 < den) (small : a < 10*den) (valid : ∀ d ∈ ds, d < 10)
    (init : den ≤ a ∨ inside a (margin x s) (even x) = false)
    (run : emit x den n a s ds = some z) :
    coeff z.digits % 10 ≠ 0 := by
  induction n generalizing a s ds with
  | zero => simp [emit] at run
  | succ n ih =>
    obtain ⟨digit,next,_⟩ := digit_step pos small
    have good : ∀ d ∈ a/den :: ds, d < 10 := by simp [digit]; exact valid
    rw [emit] at run
    dsimp only at run
    split at run
    · rename_i done
      split at run
      · cases run
        exact (scalar_carry _ good).2
      · rename_i down
        cases run
        have ok := choice (digit := a / den) done
        dsimp only at ok
        rw [ite_eq_right down] at ok
        have nz : a / den ≠ 0 := by
          intro zero
          have lt := (Nat.div_lt_iff_lt_mul pos).mp (show a / den < 1 by omega)
          simp only [Nat.one_mul] at lt
          rw [Nat.mod_eq_of_lt lt,init.resolve_left (by omega)] at ok
          simp at ok
        simpa [coeff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt digit] using nz
    · rename_i more
      apply ih next good _ run
      right
      have scale : margin x (10*s) = 10 * margin x s := by
        unfold margin
        rw [← Nat.mul_assoc, Nat.mul_comm _ 10, Nat.mul_assoc]
      rw [scale]
      simp [stop,inside] at more
      simp [inside]
      grind

/-- Every successful normalized emission executes loop 2 to precisely the
    reference coefficient and exponent, for either rounding direction. -/
theorem emit_trim_exec {x : GlTF.Json.Binary64} {den a s : Nat} {z : Result}
    (pos : 0 < den) (low : den ≤ a) (high : a < 10*den)
    (run : emit x den 17 a s [] = some z)
    {l : Locals} (m : Mem) (e : Int)
    (hc : l 7 = some (.int IntTy.u64 (coeff z.digits * 10^z.zeros)))
    (he : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (small : coeff z.digits * 10^z.zeros < 18446744073709551616)
    (lo : -2147483648 ≤ e) (hi : e + z.zeros < 2147483648) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c_loop2 .normal ⟨out,m,false⟩ ∧
      out 7 = some (.int IntTy.u64 (coeff z.digits)) ∧
      out 9 = some (.int IntTy.i32 (IntTy.i32.wrap (e+z.zeros))) ∧
      ∀ i, i ≠ 7 → i ≠ 9 → out i = l i :=
  trim_exec m _ _ e hc he small (emit_nonzero pos high (by simp) (.inl low) run) lo hi

end GlTF.C.Proofs.DtoaDigits
