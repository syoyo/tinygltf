import GlTF.C.Proofs.T7DtoaExtract

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C
set_option maxHeartbeats 3000000

theorem dtoa_or {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE Gen.prog s a (boolVal x)) (hb : EvE Gen.prog s b (boolVal y)) :
    EvE Gen.prog s (.lor a b) (boolVal (x || y)) := by
  cases x
  · exact EvE.lor_false ha (truthy_boolVal false) hb (truthy_boolVal y)
  · exact EvE.lor_true ha (truthy_boolVal true)

theorem dtoa_and {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE Gen.prog s a (boolVal x)) (hb : EvE Gen.prog s b (boolVal y)) :
    EvE Gen.prog s (.land a b) (boolVal (x && y)) := by
  cases x
  · exact EvE.land_false ha (truthy_boolVal false)
  · exact EvE.land_true ha (truthy_boolVal true) hb (truthy_boolVal y)

variable {l : Locals} {m : Mem} {i a b : Nat} {ev : Bool}

theorem inside_eval (cmp : l i = some (.int IntTy.i32 (bnSignCmp a b)))
    (parity : l 5 = some (boolVal ev)) :
    EvE Gen.prog ⟨l,m,false⟩
      (.lor (.bin .lt (some IntTy.i32) (.var i) (.const (.int IntTy.i32 0)))
        (.land (.bin .eq (some IntTy.i32) (.var i) (.const (.int IntTy.i32 0))) (.var 5)))
      (boolVal (inside a b ev)) := by
  have lt : evalBin .lt (some IntTy.i32) (.int IntTy.i32 (bnSignCmp a b)) (.int IntTy.i32 0)
      = .ok (boolVal (decide (a < b))) := by
    unfold bnSignCmp
    split
    · rw [decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false (by omega)]; split <;> rfl
  have eq : evalBin .eq (some IntTy.i32) (.int IntTy.i32 (bnSignCmp a b)) (.int IntTy.i32 0)
      = .ok (boolVal (decide (a = b))) := by
    unfold bnSignCmp
    split
    · rw [decide_eq_false (by omega)]; rfl
    · split
      · rw [decide_eq_false (by omega)]; rfl
      · rw [decide_eq_true (by omega)]; rfl
  exact dtoa_or (EvE.bin (.var cmp) (.const _) lt)
    (dtoa_and (EvE.bin (.var cmp) (.const _) eq) (.var parity))

def marginStep : Stmt :=
  match Gen.tg3json__dtoa_c_loop1 with
  | .loop (.ite _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq s (.seq t (.seq u (.seq v _)))))))))) _) _ =>
      .seq s (.seq t (.seq u v))
  | _ => .skip

/-- Both endpoint tests, including equality at an even binary midpoint
    and the doubled upper margin for asymmetric intervals. -/
theorem margins_exec {r g h : List Nat} {br bg bh : Nat} {asym : Bool}
    (pr : l 14 = some (.ptr br 0)) (pg : l 17 = some (.ptr bg 0))
    (ph : l 16 = some (.ptr bh 0)) (parity : l 5 = some (boolVal ev))
    (flag : l 6 = some (boolVal asym))
    (rem : BnAt m br 0 r) (gap : BnAt m bg 0 g) (marginAt : BnAt m bh 0 h) (nz : h ≠ []) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ marginStep .normal ⟨out,m,false⟩ ∧
      out 19 = some (boolVal (inside (bnVal r) (bnVal h) ev)) ∧
      out 20 = some (boolVal (inside (bnVal g) (upper (bnVal h) asym) ev)) ∧
      ∀ j, j < 19 → out j = l j := by
  have cmp : bnCmpVal r h = bnSignCmp (bnVal r) (bnVal h) := by
    rcases bnCmpVal_spec rem.canon marginAt.canon rem.words_lt marginAt.words_lt with
      ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩ <;> unfold bnSignCmp <;> split <;> try split
    all_goals omega
  obtain ⟨_,body⟩ := bn_cmp_any_ro (frameLocals [0,1] [.ptr br 0,.ptr bh 0])
    m false br 0 bh 0 r h rfl rfl rem marginAt
  rw [cmp] at body
  let l1 := l.upd 21 (.int IntTy.i32 (bnSignCmp (bnVal r) (bnVal h)))
  have lower : ExS Gen.prog ⟨l,m,false⟩ (.call (some 21) 88 [.var 14,.var 16])
      .normal ⟨l1,m,false⟩ :=
    ExS.call_dst (p := Gen.prog) (s := ⟨l,m,false⟩) (d := 21) (f := 88) (fn := Gen.tg3json__bn_cmp) (vs := [.ptr br 0,.ptr bh 0])
      (.cons (.var pr) (.cons (.var ph) .nil)) rfl rfl body
  let k := if asym then 1 else 0
  obtain ⟨_,shift⟩ := tg3json__bn_cmp_shl_correct
    (frameLocals [0,1,2] [.ptr bg 0,.ptr bh 0,.int IntTy.i32 k]) m false bg 0 bh 0 g h k
    rfl rfl rfl gap marginAt nz (by unfold k; split <;> decide)
  have eq : cmpShlVal (bnVal g) (bnVal h) k =
      bnSignCmp (bnVal g) (upper (bnVal h) asym) := by
    cases asym <;> simp [cmpShlVal,k,upper]
  rw [eq] at shift
  let l2 := l1.upd 22 (.int IntTy.i32 (bnSignCmp (bnVal g) (upper (bnVal h) asym)))
  have higher : ExS Gen.prog ⟨l1,m,false⟩ (.call (some 22) 90 [.var 17,.var 16,.var 6])
      .normal ⟨l2,m,false⟩ :=
    ExS.call_dst (p := Gen.prog) (s := ⟨l1,m,false⟩) (d := 22) (f := 90) (fn := Gen.tg3json__bn_cmp_shl)
      (vs := [.ptr bg 0,.ptr bh 0,.int IntTy.i32 k])
      (.cons (.var (by simp [l1,pg])) (.cons (.var (by simp [l1,ph]))
        (.cons (.var (by simp [l1,flag,boolVal,k])) .nil))) rfl rfl shift
  let l3 := l2.upd 19 (boolVal (inside (bnVal r) (bnVal h) ev))
  let l4 := l3.upd 20 (boolVal (inside (bnVal g) (upper (bnVal h) asym) ev))
  refine ⟨l4,ExS.seq lower (ExS.seq higher (ExS.seq
    (ExS.set (inside_eval (l := l2) (a := bnVal r) (b := bnVal h) (i := 21) (ev := ev)
      (by simp [l2,l1]) (by simp [l2,l1,parity])))
    (ExS.set (inside_eval (l := l3) (a := bnVal g) (b := upper (bnVal h) asym)
      (i := 22) (ev := ev) (by simp [l3,l2]) (by simp [l3,l2,l1,parity]))))),
    by simp [l4,l3],by simp [l4],?_⟩
  intro j hj
  simp [l4,l3,l2,l1,show j ≠ 19 by omega,show j ≠ 20 by omega,
    show j ≠ 21 by omega,show j ≠ 22 by omega]

def roundingStep : Stmt :=
  match Gen.tg3json__dtoa_c_loop1 with
  | .loop (.ite _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq _ (.seq _ (.seq _ (.seq _ (.seq step _))))))))))) _) _ => step
  | _ => .skip

private theorem digitOdd (d : Nat) (hd : d < 10) :
    evalBin .band (some IntTy.i32) (.int IntTy.i32 d) (.int IntTy.i32 1) =
      .ok (boolVal (decide (d % 2 = 1))) := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h <;> subst d <;> rfl

theorem rounding_continue {r den h : Nat} {asym : Bool}
    (low : l 19 = some (boolVal (inside r h ev)))
    (high : l 20 = some (boolVal (inside (den-r) (upper h asym) ev)))
    (more : stop r den h ev asym = false) :
    ExS Gen.prog ⟨l,m,false⟩ roundingStep .normal ⟨l,m,false⟩ := by
  have guard : EvE Gen.prog ⟨l,m,false⟩ (.lor (.var 19) (.var 20))
      (boolVal (stop r den h ev asym)) := dtoa_or (.var low) (.var high)
  rw [more] at guard
  exact ExS.ite (bc := false) guard rfl ExS.skip

theorem rounding_break {r g : List Nat} {br bg den h d c : Nat} {asym : Bool}
    (pr : l 14 = some (.ptr br 0)) (pg : l 17 = some (.ptr bg 0))
    (rem : BnAt m br 0 r) (gap : BnAt m bg 0 g) (eq : bnVal g = den - bnVal r)
    (low : l 19 = some (boolVal (inside (bnVal r) h ev)))
    (high : l 20 = some (boolVal (inside (den-bnVal r) (upper h asym) ev)))
    (digit : l 18 = some (.int IntTy.i32 d)) (hd : d < 10)
    (hc : l 7 = some (.int IntTy.u64 c)) (fit : c + 1 < 18446744073709551616)
    (done : stop (bnVal r) den h ev asym = true) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ roundingStep .brk ⟨out,m,false⟩ ∧
      out 7 = some (.int IntTy.u64 (if roundUp (bnVal r) den h d ev asym then c+1 else c)) ∧
      ∀ j, j ≠ 7 → j ≠ 23 → out j = l j := by
  have guard : EvE Gen.prog ⟨l,m,false⟩ (.lor (.var 19) (.var 20))
      (boolVal (stop (bnVal r) den h ev asym)) := dtoa_or (.var low) (.var high)
  rw [done] at guard
  obtain ⟨_,body⟩ := bn_cmp_any_ro (frameLocals [0,1] [.ptr br 0,.ptr bg 0])
    m true br 0 bg 0 r g rfl rfl rem gap
  have cmp : EvE Gen.prog ⟨l,m,false⟩ (.call 88 [.var 14,.var 17])
      (.int IntTy.i32 (bnCmpVal r g)) :=
    EvE.call (vs := [.ptr br 0,.ptr bg 0]) (fn := Gen.tg3json__bn_cmp)
      (.cons (.var pr) (.cons (.var pg) .nil)) rfl rfl body
  let l1 := l.upd 23 (.int IntTy.i32 (bnCmpVal r g))
  have gt : evalBin .gt (some IntTy.i32) (.int IntTy.i32 (bnCmpVal r g)) (.int IntTy.i32 0)
      = .ok (boolVal (decide (bnVal r > den-bnVal r))) := by
    rcases bnCmpVal_spec rem.canon gap.canon rem.words_lt gap.words_lt with ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩
    · rw [v,decide_eq_true (by omega)]; rfl
    · rw [v,decide_eq_false (by omega)]; rfl
    · rw [v,decide_eq_false (by omega)]; rfl
  have tie : evalBin .eq (some IntTy.i32) (.int IntTy.i32 (bnCmpVal r g)) (.int IntTy.i32 0)
      = .ok (boolVal (decide (bnVal r = den-bnVal r))) := by
    rcases bnCmpVal_spec rem.canon gap.canon rem.words_lt gap.words_lt with ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩
    · rw [v,decide_eq_false (by omega)]; rfl
    · rw [v,decide_eq_false (by omega)]; rfl
    · rw [v,decide_eq_true (by omega)]; rfl
  have at23 : EvE Gen.prog ⟨l1,m,false⟩ (.var 23) (.int IntTy.i32 (bnCmpVal r g)) := .var rfl
  have at19 : EvE Gen.prog ⟨l1,m,false⟩ (.var 19) (boolVal (inside (bnVal r) h ev)) :=
    .var (by simp [l1,low])
  have at20 : EvE Gen.prog ⟨l1,m,false⟩ (.var 20) (boolVal (inside (den-bnVal r) (upper h asym) ev)) :=
    .var (by simp [l1,high])
  have at18 : EvE Gen.prog ⟨l1,m,false⟩ (.var 18) (.int IntTy.i32 d) := .var (by simp [l1,digit])
  have up := dtoa_and at20 (dtoa_or (dtoa_or
    (EvE.un at19 (evalUn_lnot_of_truthy _ _ (truthy_boolVal _))) (EvE.bin at23 (.const _) gt))
    (dtoa_and (EvE.bin at23 (.const _) tie) (EvE.bin at18 (.const _) (digitOdd d hd))))
  by_cases yes : roundUp (bnVal r) den h d ev asym = true
  · rw [ite_eq_left yes]
    unfold roundUp at yes
    rw [yes] at up
    have old : l1 7 = some (.int IntTy.u64 c) := by simp [l1,hc]
    refine ⟨l1.upd 7 (.int IntTy.u64 (c+1)),ExS.ite (bc := true) guard rfl
      (ExS.seq (ExS.set cmp) (ExS.seq (ExS.ite (bc := true) up rfl
        (ExS.set (EvE.cast (EvE.bin (EvE.cast (.var old) (bnCast_u64_u64 _ (by omega)))
          (.const _) (td_evalBin_add_u64_small _ 1 (by omega) (by decide) fit))
          (bnCast_u64_u64 _ fit)))) ExS.brk)),by simp,?_⟩
    intro j x y; simp [l1,x,y]
  · rw [ite_eq_right yes]
    unfold roundUp at yes
    rw [Bool.eq_false_iff.mpr yes] at up
    refine ⟨l1,ExS.ite (bc := true) guard rfl (ExS.seq (ExS.set cmp)
      (ExS.seq (ExS.ite (bc := false) up rfl ExS.skip) ExS.brk)),by simp [l1,hc],?_⟩
    intro j _ y; simp [l1,y]

end GlTF.C.Proofs.DtoaDigits
