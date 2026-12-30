import GlTF.C.Proofs.T7DtoaTrim

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C
set_option maxHeartbeats 3000000
variable {l : Locals} {m : Mem} {b o d p : Nat} {a den : List Nat}

/-- Repeated subtraction computes a digit and leaves the exact remainder.
    The frame covers all memory except the numerator bignum. -/
theorem extract_exec (q r i : Nat)
    (ha : l 14 = some (.ptr b o)) (hd : l 15 = some (.ptr d p))
    (hi : l 18 = some (.int IntTy.i32 i))
    (src : BnAt m b o a) (divisor : BnAt m d p den) (disj : BnDisj b o d p)
    (value : bnVal a = q * bnVal den + r) (lt : r < bnVal den) (size : i+q < 10) :
    ∃ out ys, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c_loop0 .normal
      ⟨l.upd 18 (.int IntTy.i32 (i+q)),out,false⟩ ∧
      BnAt out b o ys ∧ bnVal ys = r ∧ BnAt out d p den ∧ MemFrame m out b o := by
  induction q generalizing i l m a
  all_goals
    obtain ⟨_,body⟩ := bn_cmp_any_ro
      (frameLocals [0,1] [.ptr b o,.ptr d p]) m true b o d p a den rfl rfl src divisor
    have cmp : EvE Gen.prog ⟨l,m,false⟩ (.call 88 [.var 14,.var 15])
        (.int IntTy.i32 (bnCmpVal a den)) :=
      EvE.call (vs := [.ptr b o,.ptr d p]) (fn := Gen.tg3json__bn_cmp)
        (.cons (.var ha) (.cons (.var hd) .nil)) rfl rfl body
    have test : evalBin .ge (some IntTy.i32) (.int IntTy.i32 (bnCmpVal a den))
        (.int IntTy.i32 0) = .ok (boolVal (decide (bnVal den ≤ bnVal a))) := by
      rcases bnCmpVal_spec src.canon divisor.canon src.words_lt divisor.words_lt with
        ⟨h,t⟩|⟨h,t⟩|⟨h,t⟩
      · rw [h,decide_eq_true (by omega)]; rfl
      · rw [h,decide_eq_false (by omega)]; rfl
      · rw [h,decide_eq_true (by omega)]; rfl
    have guard := EvE.bin cmp (EvE.const _) test
    unfold Gen.tg3json__dtoa_c_loop0
  case zero =>
    simp only [Nat.zero_mul,Nat.zero_add] at value
    rw [decide_eq_false (by omega)] at guard
    have same : l.upd 18 (.int IntTy.i32 (i+0)) = l := by
      funext j
      by_cases h : j = 18
      · subst j; simp [hi]
      · simp [h]
    rw [same]
    exact ⟨m,a,ExS.loop_brk (ExS.ite (bc := false) guard rfl ExS.brk),src,value,
      divisor,MemFrame.refl _ _ _⟩
  case succ q ih _ =>
    rw [Nat.succ_mul] at value
    have ge : bnVal den ≤ bnVal a := by omega
    rw [decide_eq_true ge] at guard
    have ne : den ≠ [] := by intro h; subst den; simp [bnVal] at lt
    obtain ⟨_,mid,z,sub,hz,eq,hden,frame⟩ := tg3json__bn_sub_shl_correct
      (frameLocals [0,1,2] [.ptr b o,.ptr d p,.int IntTy.i32 0])
      m false b o d p a den 0 rfl rfl rfl src divisor disj ne (by decide) (by simpa) rfl
    have call : ExS Gen.prog ⟨l,m,false⟩
        (.call none 91 [.var 14,.var 15,.const (.int IntTy.i32 0)]) .normal ⟨l,mid,false⟩ :=
      ExS.call_any (s := ⟨l,m,false⟩) (p := Gen.prog) (f := 91)
        (vs := [.ptr b o,.ptr d p,.int IntTy.i32 0]) (fn := Gen.tg3json__bn_sub_shl)
        (.cons (.var ha) (.cons (.var hd) (.cons (.const _) .nil))) rfl rfl sub (.inl rfl)
    simp only [Nat.pow_zero,Nat.mul_one] at eq
    obtain ⟨out,ys,run,atY,val,div,fr⟩ := ih (l := l.upd 18 (.int IntTy.i32 (i+1))) (i+1)
      (by simp [ha]) (by simp [hd]) (by simp) hz hden (by omega) (by omega)
    have same : (l.upd 18 (.int IntTy.i32 (i+1))).upd 18 (.int IntTy.i32 (i+1+q)) =
        l.upd 18 (.int IntTy.i32 (i+q.succ)) := by
      rw [show i+1+q = i+q.succ by omega]
      funext j; by_cases h : j = 18 <;> simp [h]
    rw [same] at run
    exact ⟨out,ys,ExS.loop_next (ExS.ite (bc := true) guard rfl
      (ExS.seq call (ExS.set (EvE.cast (EvE.bin
        (EvE.cast (.var hi) (evalCast_i32_i32_u32 _ (by omega))) (.const _)
        (td_evalBin_add_i32 i 1 (by omega) (by decide) (by omega)))
        (evalCast_i32_i32_u32 _ (by omega)))))) (.inl rfl) ExS.skip run,
      atY,val,div,frame.trans fr⟩

/-- Read the first four statements from the generated outer loop so a
    translator change cannot silently invalidate the link to C. -/
def digitPrefix : Stmt :=
  match Gen.tg3json__dtoa_c_loop1 with
  | .loop (.ite _ (.seq s (.seq t (.seq u (.seq v _)))) _) _ =>
      .seq s (.seq t (.seq u v))
  | _ => .skip

theorem digit_exec (ds : List Nat) (valid : ∀ i ∈ ds, i < 10) (len : ds.length < 17)
    (ha : l 14 = some (.ptr b o)) (hd : l 15 = some (.ptr d p))
    (hc : l 7 = some (.int IntTy.u64 (coeff ds)))
    (hn : l 10 = some (.int IntTy.i32 ds.length))
    (src : BnAt m b o a) (divisor : BnAt m d p den) (disj : BnDisj b o d p)
    (pos : 0 < bnVal den) (small : bnVal a < 10 * bnVal den) :
    let q := bnVal a / bnVal den
    let next := ((l.upd 18 (.int IntTy.i32 q)).upd 7
      (.int IntTy.u64 (coeff (q::ds)))).upd 10 (.int IntTy.i32 (q::ds).length)
    ∃ out ys, ExS Gen.prog ⟨l,m,false⟩ digitPrefix .normal ⟨next,out,false⟩ ∧
      BnAt out b o ys ∧ bnVal ys = bnVal a % bnVal den ∧
      BnAt out d p den ∧ MemFrame m out b o := by
  let q := bnVal a / bnVal den
  have hq : q < 10 := (digit_step pos small).1
  obtain ⟨out,ys,run,y,eq,hden,fr⟩ := extract_exec
    (l := l.upd 18 (.int IntTy.i32 0)) q (bnVal a % bnVal den) 0
    (by simp [ha]) (by simp [hd]) (by simp) src divisor disj
    (by unfold q; rw [Nat.mul_comm,Nat.div_add_mod]) (Nat.mod_lt _ pos) (by omega)
  have same : (l.upd 18 (.int IntTy.i32 0)).upd 18 (.int IntTy.i32 (0+q)) =
      l.upd 18 (.int IntTy.i32 q) := by
    funext j; by_cases h : j = 18 <;> simp [h]
  rw [same] at run
  have app := append_exec (l := l.upd 18 (.int IntTy.i32 q)) out ds q valid hq len
    (by simp [hc]) (by simp)
  have count : ((l.upd 18 (.int IntTy.i32 q)).upd 7
      (.int IntTy.u64 (coeff (q::ds)))) 10 = some (.int IntTy.i32 ds.length) := by simp [hn]
  refine ⟨out,ys,?_,y,eq,hden,fr⟩
  unfold digitPrefix
  exact ExS.seq (ExS.set (.const _)) (ExS.seq run (ExS.seq app
    (ExS.set (EvE.cast (EvE.bin
      (EvE.cast (.var count) (evalCast_i32_i32_u32 _ (by omega))) (.const _)
      (td_evalBin_add_i32 ds.length 1 (by omega) (by decide) (by omega)))
      (evalCast_i32_i32_u32 _ (by omega))))))

/-- The next two calls in the generated loop form the distance to the
    candidate above the current prefix. -/
def gapStep : Stmt :=
  match Gen.tg3json__dtoa_c_loop1 with
  | .loop (.ite _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq s (.seq t _)))))) _) _ =>
      .seq s t
  | _ => .skip

theorem gap_exec {g u : Nat} {old : List Nat}
    (ha : l 14 = some (.ptr b o)) (hd : l 15 = some (.ptr d p))
    (hg : l 17 = some (.ptr g u))
    (src : BnAt m b o a) (divisor : BnAt m d p den) (dst : BnAt m g u old)
    (ga : BnDisj g u b o) (gd : BnDisj g u d p) (lt : bnVal a < bnVal den) :
    ∃ out ys, ExS Gen.prog ⟨l,m,false⟩ gapStep .normal ⟨l,out,false⟩ ∧
      BnAt out g u ys ∧ bnVal ys = bnVal den - bnVal a ∧
      BnAt out b o a ∧ BnAt out d p den ∧ MemFrame m out g u := by
  obtain ⟨_,mid,copy,tmp,div,fr⟩ := tg3json__bn_copy_correct
    (frameLocals [0,1] [.ptr g u,.ptr d p]) m false g u d p old den rfl rfl dst divisor gd rfl
  have cp : ExS Gen.prog ⟨l,m,false⟩ (.call none 84 [.var 17,.var 15]) .normal ⟨l,mid,false⟩ :=
    ExS.call_any (s := ⟨l,m,false⟩) (p := Gen.prog) (f := 84)
      (vs := [.ptr g u,.ptr d p]) (fn := Gen.tg3json__bn_copy)
      (.cons (.var hg) (.cons (.var hd) .nil)) rfl rfl copy (.inl rfl)
  obtain ⟨_,out,ys,sub,y,eq,r,frame⟩ := tg3json__bn_sub_shl_general
    (frameLocals [0,1,2] [.ptr g u,.ptr b o,.int IntTy.i32 0])
    mid false g u b o den a 0 rfl rfl rfl tmp (src.preserve fr ga) ga
    (by simp) (by decide) (by simpa using Nat.le_of_lt lt) rfl
  have diff : ExS Gen.prog ⟨l,mid,false⟩
      (.call none 91 [.var 17,.var 14,.const (.int IntTy.i32 0)]) .normal ⟨l,out,false⟩ :=
    ExS.call_any (s := ⟨l,mid,false⟩) (p := Gen.prog) (f := 91)
      (vs := [.ptr g u,.ptr b o,.int IntTy.i32 0]) (fn := Gen.tg3json__bn_sub_shl)
      (.cons (.var hg) (.cons (.var ha) (.cons (.const _) .nil))) rfl rfl sub (.inl rfl)
  exact ⟨out,ys,ExS.seq cp diff,y,by simpa using eq,r,div.preserve frame gd,fr.trans frame⟩

end GlTF.C.Proofs.DtoaDigits
