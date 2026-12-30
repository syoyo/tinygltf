import GlTF.C.Proofs.T7DtoaCore
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

def step (i : Nat) : Stmt :=
  match skipStatements i Gen.tg3json__dtoa_c.body with
  | .seq a _ => a
  | _ => .skip

def Num (m : Mem) (b n : Nat) := ∃ w, BnAt m b 0 w ∧ bnVal w = n

variable {m m' : Mem} {b c n i : Nat} {l : Locals}
theorem Num.keep (h : Num m b n) (f : MemFrame m m' c 0) (ne : c ≠ b) : Num m' b n := by
  obtain ⟨w,a,e⟩ := h
  exact ⟨w,a.preserve f (.inl ne),e⟩

theorem Num.copy {j v : Nat} (src : Num m b n) (dst : Num m c v)
    (p : l i = some (.ptr b 0)) (q : l j = some (.ptr c 0)) (ne : c ≠ b) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ (.call none 84 [.var j,.var i]) .normal ⟨l,out,false⟩ ∧
      Num out c n ∧ MemFrame m out c 0 := by
  obtain ⟨a,ha,eq⟩ := src
  obtain ⟨z,hz,_⟩ := dst
  obtain ⟨_,out,run,y,_,f⟩ := tg3json__bn_copy_correct
    (frameLocals [0,1] [.ptr c 0,.ptr b 0]) m false c 0 b 0 z a rfl rfl hz ha (.inl ne) rfl
  exact ⟨_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 84)
    (vs := [.ptr c 0,.ptr b 0]) (fn := Gen.tg3json__bn_copy)
    (.cons (.var q) (.cons (.var p) .nil)) rfl rfl run (.inl rfl),⟨_,y,eq⟩,f⟩

theorem Num.cmp {j v : Nat} (a : Num m b n) (z : Num m c v)
    (p : l i = some (.ptr b 0)) (q : l j = some (.ptr c 0)) :
    EvE Gen.prog ⟨l,m,false⟩ (.call 88 [.var i,.var j]) (.int IntTy.i32 (bnSignCmp n v)) := by
  obtain ⟨r,hr,rfl⟩ := a
  obtain ⟨d,hd,rfl⟩ := z
  obtain ⟨_,run⟩ := bn_cmp_any_ro (frameLocals [0,1] [.ptr b 0,.ptr c 0]) m true
    b 0 c 0 r d rfl rfl hr hd
  have eq : bnCmpVal r d = bnSignCmp (bnVal r) (bnVal d) := by
    rcases bnCmpVal_spec hr.canon hd.canon hr.words_lt hd.words_lt with
      ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩ <;> unfold bnSignCmp <;> split <;> try split
    all_goals omega
  rw [← eq]
  exact EvE.call (vs := [.ptr b 0,.ptr c 0]) (fn := Gen.tg3json__bn_cmp)
    (.cons (.var p) (.cons (.var q) .nil)) rfl rfl run

theorem Num.timesTen (a : Num m b n) (p : l i = some (.ptr b 0)) (fit : 10*n < 2^5856) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩
      (.call none 85 [.var i,.cast IntTy.u32 (.const (.int IntTy.i32 10))])
      .normal ⟨l,out,false⟩ ∧ Num out b (10*n) ∧ MemFrame m out b 0 := by
  obtain ⟨w,h,rfl⟩ := a
  obtain ⟨_,out,run,y,eq,f⟩ := tg3json__bn_mul_small_correct
    (frameLocals [0,1] [.ptr b 0,.int IntTy.u32 10]) m false b 0 w 10 rfl rfl h
    (by decide) (by decide) (mulFits_of_BnAt h (by decide) (by omega)) rfl
  exact ⟨_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 85)
    (vs := [.ptr b 0,.int IntTy.u32 10]) (fn := Gen.tg3json__bn_mul_small)
    (.cons (.var p) (.cons (.cast (.const _) rfl) .nil)) rfl rfl run (.inr ⟨_,rfl⟩),⟨_,y,by omega⟩,f⟩

def factor (binary : Bool) (k : Nat) := if binary then 2^k else 10^k

theorem Num.scale {k : Nat} {arg : Expr} (binary : Bool) (a : Num m b n) (p : l i = some (.ptr b 0))
    (e : EvE Gen.prog ⟨l,m,false⟩ arg (.int IntTy.i32 k)) (small : k ≤ 1076)
    (pos : 0 < n) (fit : n * factor binary k < 2^5376) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ (.call none (if binary then 89 else 371) [.var i,arg])
      .normal ⟨l,out,false⟩ ∧ Num out b (n * factor binary k) ∧ MemFrame m out b 0 := by
  obtain ⟨w,h,rfl⟩ := a
  cases binary
  · obtain ⟨_,out,ys,run,y,eq,f⟩ := DtoaScale.correct
      (l := frameLocals [0,1] [.ptr b 0,.int IntTy.i32 k]) (n := k) rfl rfl
      (by omega) h (Nat.lt_trans fit (by decide))
    exact ⟨_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 371)
      (vs := [.ptr b 0,.int IntTy.i32 k]) (fn := Gen.tg3json__bn_scale10)
      (.cons (.var p) (.cons e .nil)) rfl rfl run (.inl rfl),⟨_,y,eq⟩,f⟩
  · by_cases zero : k = 0
    · subst k
      let lc := frameLocals [0,1] [.ptr b 0,.int IntTy.i32 0]
      have test : EvE Gen.prog ⟨lc,m,false⟩
          (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal true) :=
        EvE.bin (EvE.var (v := .int IntTy.i32 0) rfl) (.const _) rfl
      have run : ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json__bn_shl.body
          (.ret (some (.int IntTy.i32 1))) ⟨lc,m,false⟩ :=
        ExS.seq_ret (ExS.ite (bc := true) (EvE.lor_true test rfl) rfl (ExS.ret (.const _)))
      exact ⟨_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 89)
        (vs := [.ptr b 0,.int IntTy.i32 0]) (fn := Gen.tg3json__bn_shl)
        (.cons (.var p) (.cons e .nil)) rfl rfl run (.inr ⟨_,rfl⟩),
        ⟨_,h,by simp [factor]⟩,MemFrame.refl _ _ _⟩
    obtain ⟨_,out,run,y,eq,f⟩ := tg3json__bn_shl_correct
      (frameLocals [0,1] [.ptr b 0,.int IntTy.i32 k]) m false b 0 w k rfl rfl h
      (by unfold bnCapBits; omega) (by omega)
      (bnShlFits_of_mul_lt h.canon h.words_lt k (by intro z; simp [z] at pos) fit) rfl
    exact ⟨_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 89)
      (vs := [.ptr b 0,.int IntTy.i32 k]) (fn := Gen.tg3json__bn_shl)
      (.cons (.var p) (.cons e .nil)) rfl rfl run (.inr ⟨_,rfl⟩),⟨_,y,eq⟩,f⟩

end GlTF.C.Proofs.DtoaDigits
