import GlTF.C.Proofs.T4F64Round

/-! Refinement of the two decimal scaling loops in tg3json__bn_scale10. -/
namespace GlTF.C.Proofs.DtoaScale
open GlTF.C
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

def dec (chunk : Bool) := if chunk then 9 else 1
def test (chunk : Bool) := Expr.bin (if chunk then .ge else .gt) (some IntTy.i32)
  (.var 1) (.const (.int IntTy.i32 (if chunk then 9 else 0)))
def rhs (chunk : Bool) := if chunk then Expr.cast IntTy.i32 (.const (.int IntTy.i32 9))
  else Expr.const (.int IntTy.i32 1)
def body (chunk : Bool) := Stmt.ite (test chunk)
  (.seq (.call none 85 [.var 0,.const (.int IntTy.u32 (10 ^ dec chunk))])
    (.set 1 (.cast IntTy.i32 (.bin .sub (some IntTy.i32)
      (.cast IntTy.i32 (.var 1)) (rhs chunk))))) .brk

variable {l : Locals} {m : Mem} {b o n : Nat} {ws : List Nat}

theorem loop (chunk : Bool)
    (p : l 0 = some (.ptr b o)) (i : l 1 = some (.int IntTy.i32 n))
    (small : n < 2147483648) (src : BnAt m b o ws)
    (fit : bnVal ws * 10^n < 2^5856) :
    ∃ lc out ys r, ExS Gen.prog ⟨l,m,false⟩ (.loop (body chunk) .skip) .normal ⟨lc,out,false⟩ ∧
      lc 0 = some (.ptr b o) ∧ lc 1 = some (.int IntTy.i32 r) ∧ r < dec chunk ∧
      BnAt out b o ys ∧ bnVal ys * 10^r = bnVal ws * 10^n ∧ MemFrame m out b o := by
  induction n using Nat.strongRecOn generalizing l m ws with
  | ind n ih =>
    have cond : EvE Gen.prog ⟨l,m,false⟩ (test chunk) (boolVal (decide (n ≥ dec chunk))) := by
      cases chunk
      · rw [show decide (n ≥ dec false) = decide (n > 0) from by simp [dec,Nat.succ_le_iff]]
        exact EvE.bin (.var i) (.const _) (bnEvalBin_gt_i32_small n 0 small (by decide))
      · exact EvE.bin (.var i) (.const _) (bnEvalBin_ge_i32_small n 9 small (by decide))
    by_cases go : n ≥ dec chunk
    · rw [decide_eq_true go] at cond
      have size : 0 < dec chunk ∧ dec chunk ≤ 9 := by cases chunk <;> decide
      have prod : bnVal ws * 10^dec chunk * 10^(n-dec chunk) = bnVal ws * 10^n := by
        rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le go]
      have bound : bnVal ws * 10^dec chunk < 2^5856 := by
        apply Nat.lt_of_le_of_lt _ fit
        rw [← prod]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      let k := 10 ^ dec chunk
      obtain ⟨loc,mid,ex,at',val,fr⟩ := tg3json__bn_mul_small_correct
        (frameLocals [0,1] [.ptr b o,.int IntTy.u32 k]) m false b o ws k rfl rfl src
        (by unfold k; cases chunk <;> decide) (by unfold k; cases chunk <;> decide)
        (mulFits_of_BnAt src (Nat.pow_pos (by decide)) bound) rfl
      have call : ExS Gen.prog ⟨l,m,false⟩ (.call none 85 [.var 0,.const (.int IntTy.u32 k)])
          .normal ⟨l,mid,false⟩ :=
        ExS.call_any (s := ⟨l,m,false⟩) (f := 85) (p := Gen.prog) (vs := [.ptr b o,.int IntTy.u32 k]) (fn := Gen.tg3json__bn_mul_small) (.cons (.var p) (.cons (.const _) .nil))
          rfl rfl ex (.inr ⟨_,rfl⟩)
      have sub : EvE Gen.prog ⟨l,mid,false⟩ (rhs chunk) (.int IntTy.i32 (dec chunk)) := by
        cases chunk
        · exact EvE.const _
        · exact EvE.cast (EvE.const _) rfl
      have step := ExS.set (i := 1) (EvE.cast (EvE.bin
        (EvE.cast (EvE.var i) (evalCast_i32_i32_u32 n (by omega))) sub
        (bnEvalBin_sub_i32 _ _ small (by omega) go)) (evalCast_i32_i32_u32 _ (by omega)))
      have eq : bnVal (mulResult ws k) * 10^(n-dec chunk) = bnVal ws * 10^n := by rw [val]; exact prod
      obtain ⟨lc,out,ys,r,more,h0,h1,hr,atY,value,frame⟩ := ih (n-dec chunk) (by omega)
        (l := l.upd 1 (.int IntTy.i32 (n-dec chunk))) (by simp [p]) (by simp) (by omega) at'
        (by rw [eq]; exact fit)
      exact ⟨_,_,_,_,ExS.loop_next (ExS.ite (bc := true) cond rfl (ExS.seq call step))
        (.inl rfl) ExS.skip more,h0,h1,hr,atY,value.trans eq,fr.trans frame⟩
    · rw [decide_eq_false go] at cond
      exact ⟨_,_,ws,n,ExS.loop_brk (ExS.ite (bc := false) cond rfl ExS.brk),p,i,
        by omega,src,rfl,MemFrame.refl _ _ _⟩

theorem correct (p : l 0 = some (.ptr b o)) (i : l 1 = some (.int IntTy.i32 n))
    (small : n < 2147483648) (src : BnAt m b o ws)
    (fit : bnVal ws * 10^n < 2^5856) :
    ∃ lc out ys, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__bn_scale10.body .normal ⟨lc,out,false⟩ ∧
      BnAt out b o ys ∧ bnVal ys = bnVal ws * 10^n ∧ MemFrame m out b o := by
  obtain ⟨j,mid,z,r,run,h0,h1,hr,hz,eq,fr⟩ := loop true p i small src fit
  change r < 9 at hr
  obtain ⟨lc,out,ys,t,last,_,_,ht,atY,value,frame⟩ :=
    loop false h0 h1 (by omega) hz (by rw [eq]; exact fit)
  change t < 1 at ht
  exact ⟨_,_,ys,ExS.seq run last,atY,by simpa [show t = 0 by omega] using value.trans eq,fr.trans frame⟩

end GlTF.C.Proofs.DtoaScale
