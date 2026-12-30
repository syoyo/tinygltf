import GlTF.C.Proofs.T7DtoaEstimate
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

variable {b : Slots} {m : Mem} {l : Locals} {x : Binary64}

private theorem power_bound {a : Nat} (bound : a ≤ 2^1200) {k : Nat} (lim : k ≤ 324) :
    a * 10^k < 2^5376 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide : 0 < 10) lim)) (by decide)

private theorem shift_bound {a : Nat} (bound : a ≤ 2^55) {k : Nat} (lim : k ≤ 1076) :
    a * 2^k ≤ 2^1200 :=
  Nat.le_trans (Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide : 0 < 2) lim)) (by decide)

theorem init_exec (finite : x.Finite) (p : 0 < significand x) (ptr : Ptrs b l)
    (src : Work b m (4*significand x) 1 (margin x 1) 0)
    (e2 : l 8 = some (.int IntTy.i32 (IntTy.i32.wrap (binaryExp x))))
    (e10 : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap (decimalExp x)))) :
    let init := prepare finite p
    ∃ lc out g, Segment 23 29 l m lc out ∧
      Work b out (4*significand x*init.scale) init.den (margin x init.scale) g ∧
      lc 9 = some (.int IntTy.i32 (IntTy.i32.wrap init.exponent)) ∧
      (∀ i, i ≠ 9 → lc i = l i) ∧ Outside b m out := by
  intro init
  obtain ⟨lb,ub,_,ld,ud⟩ := exp_range finite p
  have lim : (binaryExp x).natAbs ≤ 1076 := by omega
  have dl : (decimalExp x).natAbs ≤ 324 := by omega
  have a : 4*significand x ≤ 2^55 := by
    have := finite.2
    unfold significand; split <;> omega
  have h : 0 < margin x 1 ∧ margin x 1 ≤ 2^55 := by unfold margin; split <;> omega
  have fit : ∀ w, w ≤ 2^55 → w * factor true (binaryExp x).natAbs < 2^5376 :=
    fun _ bound => Nat.lt_of_le_of_lt (shift_bound bound lim) (by decide)
  obtain ⟨m1,t1,y,f1⟩ := power_step true ptr src e2 lim (by omega)
    ⟨fit _ a,fit _ (by decide),fit _ h.2⟩
  simp only [amount,factor,↓reduceIte,Nat.one_mul] at y
  have rcap := shift_bound a (show (binaryExp x).toNat ≤ 1076 by omega)
  have hcap := shift_bound h.2 (show (binaryExp x).toNat ≤ 1076 by omega)
  have dcap : 2^(-(binaryExp x)).toNat ≤ 2^1200 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m2,t2,z,f2⟩ := power_step false ptr y e10 (by omega)
    ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by decide)),Nat.pow_pos (by decide),
      Nat.mul_pos h.1 (Nat.pow_pos (by decide))⟩
    ⟨power_bound rcap dl,power_bound dcap dl,power_bound hcap dl⟩
  have mul : ∀ u v, margin x u * v = margin x (u*v) := by
    intros; unfold margin; rw [Nat.mul_assoc]
  simp only [amount,factor,Bool.false_eq_true,↓reduceIte,Int.neg_neg,mul,Nat.one_mul,Nat.mul_assoc] at z
  have raw : Work b m2 (4*significand x*rawScale x) (rawDen x) (margin x (rawScale x)) 0 := by
    rw [Nat.mul_assoc]; exact z
  have fitR : 4*significand x*rawScale x < 2^5376 := by
    unfold rawScale; rw [← Nat.mul_assoc]; exact power_bound rcap (by omega)
  have fitH : margin x (rawScale x) < 2^5376 := by
    unfold rawScale; rw [← mul,← Nat.one_mul ((2:Nat)^_),← mul]; exact power_bound hcap (by omega)
  have fitD : rawDen x < 2^5376 := power_bound dcap (by omega)
  obtain ⟨l3,m3,t3,w,ex,keep,f3⟩ := correction_lower ptr raw e10 ⟨ld,ud⟩
    ⟨by omega,by omega⟩
  obtain ⟨lc,out,t4,last,ex',keep',f4⟩ :=
    correction_upper (ptr.keep keep) w ex (by split <;> omega) (by omega)
  obtain ⟨s,d,e⟩ := prepare_matches finite p
  refine ⟨lc,out,10*rawDen x,?_,?_,?_,fun i j => (keep' i j).trans (keep i j),
    ((f1.trans f2).trans f3).trans f4⟩
  · intro o st tail
    exact ExS.seq t1 (ExS.seq t2 (ExS.seq t3 (t4 o st tail)))
  · change Work b out _ (prepare finite p).den _ _
    unfold init
    rw [s,d]
    have eq : margin x (10*rawScale x) = 10 * margin x (rawScale x) := by
      unfold margin; rw [← Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_assoc]
    unfold lower
    split <;> simp_all only [↓reduceIte,Nat.mul_left_comm (4*significand x) 10]
  · unfold init; rw [e]; exact ex'

end GlTF.C.Proofs.DtoaDigits
