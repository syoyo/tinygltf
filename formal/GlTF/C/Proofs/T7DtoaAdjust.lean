import GlTF.C.Proofs.T7DtoaPowers
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

def Segment (i j : Nat) (l : Locals) (m : Mem) (lc : Locals) (out : Mem) :=
  ∀ o st, ExS Gen.prog ⟨lc,out,false⟩ (skipStatements j Gen.tg3json__dtoa_c.body) o st →
    ExS Gen.prog ⟨l,m,false⟩ (skipStatements i Gen.tg3json__dtoa_c.body) o st

variable {b : Slots} {m : Mem} {l : Locals} {r d h g : Nat} {e : Int}

theorem Ptrs.keep {lc : Locals} (p : Ptrs b l) (f : ∀ i, i ≠ 9 → lc i = l i) : Ptrs b lc :=
  ⟨(f 14 (by decide)).trans p.r,(f 15 (by decide)).trans p.d,
   (f 16 (by decide)).trans p.h,(f 17 (by decide)).trans p.g⟩

theorem correction_lower (ptr : Ptrs b l) (src : Work b m r d h g)
    (exp : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e))) (bound : -324 ≤ e ∧ e ≤ 308)
    (fit : 10*r < 2^5856 ∧ 10*h < 2^5856) :
    ∃ lc out, ExS Gen.prog ⟨l,m,false⟩ (step 25) .normal ⟨lc,out,false⟩ ∧
      Work b out (if r < d then 10*r else r) d (if r < d then 10*h else h) g ∧
      lc 9 = some (.int IntTy.i32 (IntTy.i32.wrap (if r < d then e-1 else e))) ∧
      (∀ i, i ≠ 9 → lc i = l i) ∧ Outside b m out := by
  have test : evalBin .lt (some IntTy.i32) (.int IntTy.i32 (bnSignCmp r d)) (.int IntTy.i32 0)
      = .ok (boolVal (decide (r < d))) := by
    unfold bnSignCmp; split
    · rw [decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false (by omega)]; split <;> rfl
  have guard := EvE.bin (src.rem.cmp src.den ptr.r ptr.d) (.const _) test
  by_cases low : r < d
  · simp only [low,↓reduceIte,decide_true] at guard ⊢
    obtain ⟨mid,a,y,f⟩ := src.rem.timesTen ptr.r fit.1
    obtain ⟨out,t,w,fr⟩ := (src.mar.keep f b.sep.rh).timesTen ptr.h fit.2
    have sub := evalBin_sub_i32_toIntWrap (IntTy.i32.wrap e) 1 (sx_i32_wrap_lt e)
      (by decide) (by rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)]; omega)
      (by rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)]; omega)
    rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)] at sub
    refine ⟨l.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (e-1))),out,
      ExS.ite (bc := true) guard rfl (ExS.seq a (ExS.seq t (ExS.set
        (EvE.cast (EvE.bin (EvE.cast (.var exp) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt e)))
          (.const _) sub) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _)))))),
      ⟨y.keep fr b.sep.rh.symm,(src.den.keep f b.sep.rd).keep fr b.sep.dh.symm,w,
        (src.gap.keep f b.sep.rg).keep fr b.sep.hg⟩,by simp,?_,
      fun i u _ v _ => (fr.1 i v).trans (f.1 i u)⟩
    intro i j; simp [j]
  · simp only [low,↓reduceIte,decide_false] at guard ⊢
    exact ⟨l,m,ExS.ite (bc := false) guard rfl ExS.skip,src,exp,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem correction_upper (ptr : Ptrs b l) (src : Work b m r d h g)
    (exp : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e))) (bound : -325 ≤ e ∧ e ≤ 308)
    (fit : 10*d < 2^5856) :
    ∃ lc out, Segment 26 29 l m lc out ∧
      Work b out r (if r ≥ 10*d then 10*d else d) h (10*d) ∧
      lc 9 = some (.int IntTy.i32 (IntTy.i32.wrap (if r ≥ 10*d then e+1 else e))) ∧
      (∀ i, i ≠ 9 → lc i = l i) ∧ Outside b m out := by
  obtain ⟨m1,a,y,f⟩ := src.den.copy src.gap ptr.d ptr.g b.sep.dg.symm
  obtain ⟨m2,t,w,fr⟩ := y.timesTen ptr.g fit
  have frame := f.trans fr
  have rem := src.rem.keep frame b.sep.rg.symm
  have den := src.den.keep frame b.sep.dg.symm
  have mar := src.mar.keep frame b.sep.hg.symm
  have test : evalBin .ge (some IntTy.i32) (.int IntTy.i32 (bnSignCmp r (10*d))) (.int IntTy.i32 0)
      = .ok (boolVal (decide (r ≥ 10*d))) := by
    unfold bnSignCmp; split
    · rw [decide_eq_false (by omega)]; rfl
    · rw [decide_eq_true (by omega)]; split <;> rfl
  have guard := EvE.bin (rem.cmp w ptr.r ptr.g) (.const _) test
  by_cases up : r ≥ 10*d
  · simp only [up,↓reduceIte,decide_true] at guard ⊢
    obtain ⟨out,cp,z,f3⟩ := w.copy den ptr.g ptr.d b.sep.dg
    have add := evalBin_add_i32_toIntWrap (IntTy.i32.wrap e) 1 (sx_i32_wrap_lt e)
      (by decide) (by rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)]; omega)
      (by rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)]; omega)
    rw [sx_i32_toInt_wrap e (by omega) (by omega),td_toInt_i32_small 1 (by decide)] at add
    refine ⟨l.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (e+1))),out,?_,
      ⟨rem.keep f3 b.sep.rd.symm,z,mar.keep f3 b.sep.dh,w.keep f3 b.sep.dg⟩,by simp,
      by intro i j; simp [j],fun i _ u _ v => (f3.1 i u).trans (frame.1 i v)⟩
    intro o st tail
    exact ExS.seq a (ExS.seq t (ExS.seq (ExS.ite (bc := true) guard rfl
      (ExS.seq cp (ExS.set (EvE.cast (EvE.bin (EvE.cast (.var exp)
        (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt e))) (.const _) add)
        (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _)))))) tail))
  · simp only [up,↓reduceIte,decide_false] at guard ⊢
    refine ⟨l,m2,?_,⟨rem,den,mar,w⟩,exp,fun _ _ => rfl,fun i _ _ _ v => frame.1 i v⟩
    intro o st tail
    exact ExS.seq a (ExS.seq t (ExS.seq (ExS.ite (bc := false) guard rfl ExS.skip) tail))

end GlTF.C.Proofs.DtoaDigits
