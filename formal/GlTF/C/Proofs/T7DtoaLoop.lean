import GlTF.C.Mono
import GlTF.C.Proofs.T7DtoaMargins
import GlTF.C.Proofs.T7DtoaScalar

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

theorem split_seq {s t : State} {a b : Stmt}
    (run : ExS Gen.prog s (.seq a b) .normal t) :
    ∃ u, ExS Gen.prog s a .normal u ∧ ExS Gen.prog u b .normal t := by
  obtain ⟨k,h⟩ := run
  specialize h (k+1) (by omega)
  cases e : execStmt Gen.prog k s a with
  | ok r =>
    obtain ⟨o,u⟩ := r
    cases o <;> simp [execStmt,e,Res.bind_eq] at h
    exact ⟨u,ExS.of_ok e,ExS.of_ok h⟩
  | _ => simp [execStmt,e,Res.bind_eq] at h

private theorem ten_exec {l : Locals} {m : Mem} {b i : Nat} {ws : List Nat}
    (p : l i = some (.ptr b 0)) (src : BnAt m b 0 ws) (fit : bnVal ws * 10 < 2^5856) :
    ∃ out ys, ExS Gen.prog ⟨l,m,false⟩
      (.call none 85 [.var i,.cast IntTy.u32 (.const (.int IntTy.i32 10))])
      .normal ⟨l,out,false⟩ ∧ BnAt out b 0 ys ∧ bnVal ys = bnVal ws * 10 ∧ MemFrame m out b 0 := by
  obtain ⟨_,out,run,y,eq,f⟩ := tg3json__bn_mul_small_correct
    (frameLocals [0,1] [.ptr b 0,.int IntTy.u32 10]) m false b 0 ws 10 rfl rfl src
    (by decide) (by decide) (mulFits_of_BnAt src (by decide) fit) rfl
  exact ⟨_,_,ExS.call_any (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 85)
    (vs := [.ptr b 0,.int IntTy.u32 10]) (fn := Gen.tg3json__bn_mul_small)
    (.cons (.var p) (.cons (.cast (.const _) rfl) .nil)) rfl rfl run (.inr ⟨_,rfl⟩),y,eq,f⟩

private theorem decrement {l : Locals} {m : Mem} {e : Int}
    (he : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (lo : -2147483648 < e) (hi : e < 2147483648) :
    ExS Gen.prog ⟨l,m,false⟩ (.set 9 (.cast IntTy.i32 (.bin .sub (some IntTy.i32)
      (.cast IntTy.i32 (.var 9)) (.const (.int IntTy.i32 1))))) .normal
      ⟨l.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (e-1))),m,false⟩ := by
  have sub := evalBin_sub_i32_toIntWrap (IntTy.i32.wrap e) 1 (sx_i32_wrap_lt e)
    (by decide) (by rw [sx_i32_toInt_wrap e (by omega) hi,td_toInt_i32_small 1 (by decide)]; omega)
    (by rw [sx_i32_toInt_wrap e (by omega) hi,td_toInt_i32_small 1 (by decide)]; omega)
  rw [sx_i32_toInt_wrap e (by omega) hi,td_toInt_i32_small 1 (by decide)] at sub
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (.var he) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt e)))
    (.const _) sub) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _)))

structure Scratch (br bd bh bg : Nat) : Prop where
  rd : br ≠ bd
  rh : br ≠ bh
  rg : br ≠ bg
  dh : bd ≠ bh
  dg : bd ≠ bg
  hg : bh ≠ bg

/-- The generated outer loop, with arbitrary caller memory outside the
    three scratch blocks it writes. -/
theorem loop_exec {x : Binary64} {br bd bh bg : Nat} (sep : Scratch br bd bh bg)
    {den : List Nat} (pos : 0 < bnVal den) (cap : 10 * bnVal den < 2^5856)
    {l : Locals} {m : Mem} {r h g ds : List Nat} {s n k : Nat} {e : Int} {z : Result}
    (pr : l 14 = some (.ptr br 0)) (pd : l 15 = some (.ptr bd 0))
    (ph : l 16 = some (.ptr bh 0)) (pg : l 17 = some (.ptr bg 0))
    (parity : l 5 = some (boolVal (even x))) (flag : l 6 = some (boolVal (asymmetric x)))
    (hc : l 7 = some (.int IntTy.u64 (coeff ds)))
    (he : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (hn : l 10 = some (.int IntTy.i32 ds.length))
    (rem : BnAt m br 0 r) (div : BnAt m bd 0 den) (mar : BnAt m bh 0 h) (gap : BnAt m bg 0 g)
    (small : bnVal r < 10 * bnVal den) (mh : bnVal h = margin x s)
    (mp : 0 < bnVal h) (mc : bnVal h * 10^n < 2^5856)
    (lo : -2147483648 + (n : Int) ≤ e) (hi : e < 2147483648)
    (len : ds.length + n = 17) (valid : ∀ i ∈ ds, i < 10)
    (run : emit x (bnVal den) n (bnVal r) s ds = some z)
    (steps : count (bnVal den) (even x) (asymmetric x) n (bnVal r) (margin x s) = some k) :
    ∃ out mem, ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c_loop1 .normal ⟨out,mem,false⟩ ∧
      out 7 = some (.int IntTy.u64 (coeff z.digits * 10^z.zeros)) ∧
      out 9 = some (.int IntTy.i32 (IntTy.i32.wrap (e+1-k))) ∧
      (∀ j, j < 7 ∨ j = 12 → out j = l j) ∧
      ∀ b, b ≠ br → b ≠ bg → b ≠ bh → mem b = m b := by
  induction n generalizing l m r h g ds s e k with
  | zero => simp [emit] at run
  | succ n ih =>
    have len' : ds.length < 17 := by omega
    have test := td_evalBin_lt_i32 ds.length 17 (by omega) (by decide)
    rw [decide_eq_true len'] at test
    have guard : EvE Gen.prog ⟨l,m,false⟩
        (.bin .lt (some IntTy.i32) (.var 10) (.const (.int IntTy.i32 17))) (boolVal true) :=
      EvE.bin (.var hn) (.const _) test
    let q := bnVal r / bnVal den
    let ds' := q::ds
    let l1 := ((l.upd 18 (.int IntTy.i32 q)).upd 7 (.int IntTy.u64 (coeff ds'))).upd 10
      (.int IntTy.i32 ds'.length)
    have qlt : q < 10 := (digit_step pos small).1
    have good : ∀ i ∈ ds', i < 10 := by simp [ds',qlt]; exact valid
    obtain ⟨m1,y,prefRun,ry,ey,d1,f1⟩ := digit_exec ds valid len' pr pd hc hn rem div (.inl sep.rd) pos small
    have rp : l1 14 = some (.ptr br 0) := by simp [l1,pr]
    have dp : l1 15 = some (.ptr bd 0) := by simp [l1,pd]
    have gp : l1 17 = some (.ptr bg 0) := by simp [l1,pg]
    have hp : l1 16 = some (.ptr bh 0) := by simp [l1,ph]
    obtain ⟨m2,w,diff,gw,ew,r2,d2,f2⟩ := gap_exec rp dp gp ry d1
      (gap.preserve f1 (.inl sep.rg)) (.inl sep.rg.symm) (.inl sep.dg.symm)
      (by rw [ey]; exact Nat.mod_lt _ pos)
    have h2 := (mar.preserve f1 (.inl sep.rh)).preserve f2 (.inl sep.hg.symm)
    obtain ⟨l2,comp,low,high,keep⟩ := margins_exec (ev := even x) (asym := asymmetric x)
      rp gp hp (by simp [l1,parity]) (by simp [l1,flag]) r2 gw h2
      (by intro empty; rw [empty,bnVal_nil] at mp; omega)
    rw [ew] at high
    rw [mh] at low high
    have exp : l2 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)) := by rw [keep 9 (by decide)]; simp [l1,he]
    have save : ∀ j, j < 7 ∨ j = 12 → l2 j = l j := by
      intro j hj
      rw [keep j (by omega)]
      simp [l1,show j ≠ 18 by omega,show j ≠ 10 by omega,show j ≠ 7 by omega]
    have fr : ∀ b, b ≠ br → b ≠ bg → m2 b = m b := by
      intro b a t; rw [f2.1 b t,f1.1 b a]
    obtain ⟨_,p1,p'⟩ := split_seq prefRun
    obtain ⟨_,p2,p'⟩ := split_seq p'
    obtain ⟨_,p3,p4⟩ := split_seq p'
    obtain ⟨_,p5,p6⟩ := split_seq diff
    obtain ⟨_,p7,p'⟩ := split_seq comp
    obtain ⟨_,p8,p'⟩ := split_seq p'
    obtain ⟨_,p9,p10⟩ := split_seq p'
    rw [emit] at run
    rw [count] at steps
    dsimp only at run steps
    rw [← ey] at run steps
    unfold Gen.tg3json__dtoa_c_loop1
    split at run
    · rename_i done
      rw [ite_eq_left done] at steps
      cases steps
      have bound := scalar_bound ds' good (by simp [ds']; omega)
      obtain ⟨out,stopRun,c,other⟩ := rounding_break
        (by rw [keep 14 (by decide)]; exact rp) (by rw [keep 17 (by decide)]; exact gp)
        r2 gw ew low high (by rw [keep 18 (by decide)]; simp [l1]) qlt
        (by rw [keep 7 (by decide)]; simp [l1]) bound done
      refine ⟨out,m2,ExS.loop_brk (ExS.ite (bc := true) guard rfl
        (ExS.seq p1 (ExS.seq p2 (ExS.seq p3 (ExS.seq p4 (ExS.seq p5 (ExS.seq p6
          (ExS.seq p7 (ExS.seq p8 (ExS.seq p9 (ExS.seq p10 (ExS.seq_brk stopRun)))))))))))),
          ?_,?_,?_,fun b a t _ => fr b a t⟩
      · split at run
        · rename_i up
          cases run
          rw [ite_eq_left up] at c
          rw [← (carry_correct ds' good).1] at c; exact c
        · rename_i down
          cases run
          rw [ite_eq_right down] at c
          simpa using c
      · rw [other 9 (by decide) (by decide),exp]; simp
      · intro j hj; rw [other j (by omega) (by omega),save j hj]
    · rename_i more
      rw [ite_eq_right more] at steps
      obtain ⟨t,rest,kt⟩ := Option.map_eq_some_iff.mp steps
      have cont := rounding_continue (m := m2) low high (Bool.eq_false_iff.mpr more)
      have rp2 := (keep 14 (by decide)).trans rp
      have hp2 := (keep 16 (by decide)).trans hp
      have yr : 10 * bnVal y < 10 * bnVal den := by rw [ey]; exact (digit_step pos small).2.1
      obtain ⟨m3,v,mul1,rv,ev,f3⟩ := ten_exec rp2 r2 (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (10^n),← Nat.mul_assoc] at mc
      obtain ⟨m4,u,mul2,hu,eu,f4⟩ := ten_exec hp2 (h2.preserve f3 (.inl sep.rh))
        (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) mc)
      let l3 := l2.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (e-1)))
      have er : bnVal v = 10 * bnVal y := by omega
      have em : margin x (10*s) = 10 * margin x s := by
        unfold margin; rw [← Nat.mul_assoc,Nat.mul_comm _ 10,Nat.mul_assoc]
      rw [← er] at run rest
      obtain ⟨out,mem,tail,c,ex,other,frame⟩ := ih (l := l3) (e := e-1) (ds := ds') (s := 10*s)
        (by simp [l3,rp2]) (by simp [l3,keep 15 (by decide),dp])
        (by simp [l3,hp2]) (by simp [l3,keep 17 (by decide),gp])
        (by simp [l3,save 5 (by decide),parity]) (by simp [l3,save 6 (by decide),flag])
        (by simp [l3,keep 7 (by decide),l1]) (by simp [l3]) (by simp [l3,keep 10 (by decide),l1])
        (rv.preserve f4 (.inl sep.rh.symm))
        ((d2.preserve f3 (.inl sep.rd)).preserve f4 (.inl sep.dh.symm)) hu
        ((gw.preserve f3 (.inl sep.rg)).preserve f4 (.inl sep.hg))
        (by omega) (by rw [em,← mh]; omega) (by omega) (by rw [eu]; exact mc)
        (by omega) (by omega) (by simp [ds']; omega) good run (by rw [em]; exact rest)
      refine ⟨out,mem,ExS.loop_next (ExS.ite (bc := true) guard rfl
        (ExS.seq p1 (ExS.seq p2 (ExS.seq p3 (ExS.seq p4 (ExS.seq p5 (ExS.seq p6
          (ExS.seq p7 (ExS.seq p8 (ExS.seq p9 (ExS.seq p10 (ExS.seq cont
            (ExS.seq mul1 (ExS.seq mul2 (decrement exp (by omega) hi)))))))))))))))
        (.inl rfl) ExS.skip tail,c,?_,?_,?_⟩
      · rw [show e+1-k = e-1+1-t by omega]; exact ex
      · intro j hj; rw [other j hj]; simp [l3,show j ≠ 9 by omega,save j hj]
      · intro b a t v; rw [frame b a t v,f4.1 b v,f3.1 b a,fr b a t]

theorem prepare_range {x : Binary64} (finite : x.Finite) (p : 0 < significand x) :
    -325 ≤ (prepare finite p).exponent ∧ (prepare finite p).exponent ≤ 309 := by
  have size : significand x < 2^53 := by
    have := finite.2
    unfold significand; split <;> omega
  have bits := (Nat.log2_lt (Nat.ne_of_gt p)).mpr size
  have he := finite.1
  unfold prepare
  dsimp only
  split <;> unfold correctEstimate <;> split
  all_goals try split
  all_goals simp only [estimate,Int.ofNat_eq_natCast] <;> omega

/-- From normalized scratch storage through both translated loops. No
    assumption about the chosen digit count or coefficient is required. -/
theorem normalized_exec {x : Binary64} (finite : x.Finite) (p : 0 < significand x)
    {br bd bh bg : Nat} (sep : Scratch br bd bh bg)
    {l : Locals} {m : Mem} {r den h g : List Nat}
    (pr : l 14 = some (.ptr br 0)) (pd : l 15 = some (.ptr bd 0))
    (ph : l 16 = some (.ptr bh 0)) (pg : l 17 = some (.ptr bg 0))
    (parity : l 5 = some (boolVal (even x))) (flag : l 6 = some (boolVal (asymmetric x)))
    (hc : l 7 = some (.int IntTy.u64 0)) (hn : l 10 = some (.int IntTy.i32 0))
    (rem : BnAt m br 0 r) (div : BnAt m bd 0 den) (mar : BnAt m bh 0 h) (gap : BnAt m bg 0 g) :
    let init := prepare finite p
    l 9 = some (.int IntTy.i32 (IntTy.i32.wrap init.exponent)) →
    bnVal den = init.den → bnVal r = 4 * significand x * init.scale →
    bnVal h = margin x init.scale →
    ∃ out mem,
      ExS Gen.prog ⟨l,m,false⟩ (.seq Gen.tg3json__dtoa_c_loop1 Gen.tg3json__dtoa_c_loop2)
        .normal ⟨out,mem,false⟩ ∧
      out 7 = some (.int IntTy.u64 (coeff (normalZ x finite p).digits)) ∧
      out 9 = some (.int IntTy.i32 (IntTy.i32.wrap
        (init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros))) ∧
      (coeff (normalZ x finite p).digits) % 10 ≠ 0 ∧
      (coeff (normalZ x finite p).digits) < 10^17 ∧
      -341 ≤ init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros ∧
      init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros ≤ 327 ∧
      (∀ j, j < 7 ∨ j = 12 → out j = l j) ∧
      (∀ b, b ≠ br → b ≠ bg → b ≠ bh → mem b = m b) ∧
      ∀ token num, parseNumber token = some (num,[]) →
        num.exactValue = decimalValue x.sign
          (coeff (normalZ x finite p).digits)
          (init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros) →
        Write.FmtOk token x := by
  intro init he ed er eh
  have pos : 0 < bnVal den := ed.symm ▸ init.pos
  have norm : bnVal den ≤ 4 * significand x * init.scale := by rw [ed]; exact init.low
  have high : 4 * significand x * init.scale < 10 * bnVal den := by rw [ed]; exact init.high
  have sp : 0 < init.scale := by
    by_cases z : init.scale = 0
    · simp [z] at norm; omega
    omega
  have bounds : -325 ≤ init.exponent ∧ init.exponent ≤ 309 := prepare_range finite p
  obtain ⟨dc,_,mc⟩ := init.capacity 17 (by decide)
  obtain ⟨k,steps,hk,lim⟩ := finite_count x finite pos norm
  obtain ⟨z,run,output,mul,len⟩ := emit_correct pos high sp (ds := []) (by simp)
    (x := x) (by simp [coeff]) steps
  have hkEq : k = normalK x finite p := by
    have steps' : count (prepare finite p).den (even x) (asymmetric x) 17
        (4 * significand x * (prepare finite p).scale)
        (margin x (prepare finite p).scale) = some k := by
      simpa [init, ed, even, margin] using steps
    have spec := (normalK_spec x finite p).1
    exact Option.some.inj (steps'.symm.trans spec)
  have hzEq : z = normalZ x finite p := by
    have run' : emit x (prepare finite p).den 17
        (4 * significand x * (prepare finite p).scale) (prepare finite p).scale [] = some z := by
      simpa [init, ed, er] using run
    have spec := (normalZ_spec x finite p).1
    exact Option.some.inj (run'.symm.trans spec)
  subst k
  subst z
  obtain ⟨mid,mem,loopRun,c,ex,save,fr⟩ := loop_exec (x := x) (ds := []) (n := 17) (k := normalK x finite p)
    (z := normalZ x finite p) sep pos (by rw [ed]; omega) pr pd ph pg parity flag hc he hn rem div mar gap
    (by rw [er]; exact high) eh (by rw [eh]; unfold margin; split <;> omega)
    (by rw [eh]; rw [Nat.mul_assoc] at mc; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) mc) (by decide)) (by omega) (by omega) rfl (by simp)
    (by rw [er]; exact run) (by rw [er]; exact steps)
  obtain ⟨_,fit,zeros⟩ := scalar_emit pos high (by simp) (by decide) run
  obtain ⟨out,trim,v,exp,keep⟩ := emit_trim_exec pos norm high run mem _ c ex fit (by omega) (by omega)
  have digits : coeff (normalZ x finite p).digits < 10^(normalZ x finite p).digits.length := by
    have good := (normalZ_spec x finite p).2.1.valid
    generalize (normalZ x finite p).digits = ds at good ⊢
    induction ds with
    | nil => decide
    | cons d ds ih =>
      have hd := good d (by simp)
      have prev := ih (fun i h => good i (by simp [h]))
      rw [coeff,List.length_cons,Nat.pow_succ]; omega
  have hnz := emit_nonzero pos high (by simp) (.inl norm) run
  have hcap : coeff (normalZ x finite p).digits < 10^17 :=
    Nat.lt_of_lt_of_le digits (Nat.pow_le_pow_right (by decide) (by simp at len; omega))
  refine ⟨out,mem,ExS.seq loopRun trim,v,exp,hnz,hcap,by omega,by omega,?_,fr,?_⟩
  · intro j hj; rw [keep j (by omega) (by omega),save j hj]
  · intro token num parse exactVal
    have scaled : Scaled x (bnVal den) init.scale init.exponent := by rw [ed]; exact init.scaled
    exact output.fmtOk finite p parse (exactVal.trans ((scaled.emit mul hk).decimal output.positive))

end GlTF.C.Proofs.DtoaDigits
