/-
  T2 reporting: the index reporting pass `tg3__validate_indices`.

  Every check is one call `errs = tg3__idx_repN(ctx, errs, ok, path, fmt, ...)`
  whose `ok` argument is the verified `tg3__idx_ok` / `tg3__opt_idx_ok`.
  Proven here: the helpers and the whole pass terminate without UB, the error
  counter stays in `[0, 64]`, memory is unchanged (diagnostics go to the
  sink), and the returned verdict is `0` whenever `Validate.indicesOk` fails.
-/
import GlTF.C.Proofs.T2SpecReport

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## The `tg3__idx_repN` helpers -/

def repSink (N : Nat) : List Expr :=
  .load .ptr (.field (.var 0) 8) :: .load .ptr (.field (.var 0) 0) ::
  .cast IntTy.u32 (.const (.int IntTy.i32 2)) :: .cast IntTy.u32 (.const (.int IntTy.i32 31)) ::
  (List.range' 3 (N - 3)).map Expr.var

theorem sinkShape_rep {N : Nat} (h : 5 ≤ N) : sinkShape (repSink N) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 5 := ⟨N - 5, by omega⟩
  simp only [repSink, show k + 5 - 3 = k + 1 + 1 by omega, List.range'_succ, List.map_cons, sinkShape]
  rfl

def repBody (N : Nat) : Stmt :=
  .seq (.ite (.var 2) (.ret (some (.var 1))) .skip)
    (.seq (.ite (.bin .lt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 64)))
        (.seq (.sink (repSink N))
          (.ret (some (.bin .add (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1))))))
        .skip)
      (.ret (some (.var 1))))

theorem rep0_body : Gen.tg3__idx_rep0.body = repBody 7 := rfl
theorem rep1_body : Gen.tg3__idx_rep1.body = repBody 8 := rfl
theorem rep2_body : Gen.tg3__idx_rep2.body = repBody 9 := rfl
theorem rep3_body : Gen.tg3__idx_rep3.body = repBody 10 := rfl
theorem rep4_body : Gen.tg3__idx_rep4.body = repBody 11 := rfl

theorem evArgs_vars (s : State) :
    ∀ l : List Nat, (∀ j ∈ l, ∃ v, s.locals j = some v) →
      ∃ vs, vs.length = l.length ∧ EvArgs Gen.prog s (l.map Expr.var) vs := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl, EvArgs.nil⟩
  | cons j t ih =>
    intro h
    obtain ⟨v, hv⟩ := h j (by simp)
    obtain ⟨vs, hl, hvs⟩ := ih (fun k hk => h k (by simp [hk]))
    exact ⟨v :: vs, by simp [hl], EvArgs.cons (EvE.var hv) hvs⟩

theorem evalBin_lt_i32_small (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c) = .ok (boolVal (a < c)) := by
  rw [evalBin_lt_i32_toInt a c (by omega) (by omega)]
  have h1 : IntTy.toInt IntTy.i32 a = a := by
    simp [IntTy.toInt, IntTy.i32]; omega
  have h2 : IntTy.toInt IntTy.i32 c = c := by
    simp [IntTy.toInt, IntTy.i32]; omega
  rw [h1, h2]; simp

theorem evalBin_add_i32_small (a : Nat) (ha : a < 64) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 1) = .ok (.int IntTy.i32 (a + 1)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1]
  have hm : ((a : Int) + 1) % 4294967296 = (a : Int) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [if_pos (by omega), hm]
  rfl

/-- A helper body: from any `ok` flag and a counter `e ≤ 64` it returns a
    counter `e' ≤ 64`, without UB, leaving memory and locals unchanged. -/
theorem rep_body (N : Nat) (hN : 5 ≤ N) (lc : Locals) (m : Mem) (cb cq e b : Nat)
    (h0 : lc 0 = some (.ptr cb cq)) (hc : CtxAt m cb cq)
    (h1 : lc 1 = some (.int IntTy.i32 e)) (he : e ≤ 64)
    (h2 : lc 2 = some (.int IntTy.i32 b))
    (hr : ∀ j, 3 ≤ j → j < N → ∃ v, lc j = some v) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩ (repBody N)
      (.ret (some (.int IntTy.i32 e'))) ⟨lc, m, false⟩ := by
  unfold repBody
  by_cases hb : b = 0
  · subst hb
    have hok : ExS Gen.prog ⟨lc, m, false⟩ (.ite (.var 2) (.ret (some (.var 1))) .skip) .normal
        ⟨lc, m, false⟩ := ExS.ite (bc := false) (EvE.var h2) (by simp [truthy]) ExS.skip
    have hlt := EvE.bin (EvE.var (i := 1) h1 (p := Gen.prog) (s := ⟨lc, m, false⟩))
      (EvE.const (.int IntTy.i32 64)) (evalBin_lt_i32_small e 64 (by omega) (by decide))
    by_cases hcap : e < 64
    · obtain ⟨va, ha, hae⟩ := hc.errE (rr := false) (lc := lc) h0
      obtain ⟨vb, hb'⟩ := evLoadPtrAny lc m false 0 cb cq 0 h0 hc (by decide)
      obtain ⟨vs, -, hvs⟩ := evArgs_vars ⟨lc, m, false⟩ (List.range' 3 (N - 3)) (fun j hj => by
        rw [List.mem_range'_1] at hj; exact hr j (by omega) (by omega))
      have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ (repSink N)
          (va :: vb :: .int IntTy.u32 2 :: .int IntTy.u32 31 :: vs) :=
        EvArgs.cons ha (EvArgs.cons hb' (EvArgs.cons (EvE.cast (EvE.const _) (by
          simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
          (EvArgs.cons (EvE.cast (EvE.const _) (by
          simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus])) hvs)))
      have hadd := EvE.bin (EvE.var (i := 1) h1 (p := Gen.prog) (s := ⟨lc, m, false⟩))
        (EvE.const (.int IntTy.i32 1)) (evalBin_add_i32_small e hcap)
      refine ⟨e + 1, by omega, ExS.seq hok (ExS.seq_ret (ExS.ite (bc := true) hlt
        (by simp [hcap, truthy_boolVal]) (ExS.seq (ExS.sink hargs rfl (hargs.sinkOk ⟨rfl, sinkShape_rep (by omega)⟩ ha hae)) (ExS.ret hadd))))⟩
    · refine ⟨e, he, ExS.seq hok (ExS.seq (ExS.ite (bc := false) hlt
        (by simp [hcap, truthy_boolVal]) ExS.skip) (ExS.ret (EvE.var h1)))⟩
  · refine ⟨e, he, ExS.seq_ret (ExS.ite (bc := true) (EvE.var h2) (by simp [truthy, hb])
      (ExS.ret (EvE.var h1)))⟩

theorem idx_range' (j : Nat) : ∀ n s, s ≤ j → j < s + n →
    List.idxOf? j (List.range' s n) = some (j - s) := by
  intro n
  induction n with
  | zero => intro s h1 h2; omega
  | succ n ih =>
    intro s h1 h2
    rw [List.range'_succ]
    by_cases h : s = j
    · subst h; simp [List.idxOf?_cons]
    · have := ih (s + 1) (by omega) (by omega)
      simp [List.idxOf?_cons, h, this]
      omega

theorem frameLocals_range (vs : List Val) :
    ∀ n j, j < n → frameLocals (List.range n) vs j = vs[j]? := by
  intro n j hj
  rw [List.range_eq_range']
  simp [frameLocals, idx_range' j n 0 (Nat.zero_le _) (by omega)]

/-- Statement call `d = tg3__idx_repN(args)` (`fid = 59 + (N - 7)`). -/
theorem rep_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (cb cq e b : Nat) (rest : List Val)
    (f N : Nat) (fn : Func) (hf : Gen.prog f = some fn) (hparams : fn.params = List.range N)
    (hbody : fn.body = repBody N) (hlen : rest.length + 3 = N)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args
      (.ptr cb cq :: .int IntTy.i32 e :: .int IntTy.i32 b :: rest))
    (he : e ≤ 64) (hc : CtxAt m cb cq) (h5 : 5 ≤ N := by omega) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f args) .normal
      ⟨lc.upd d (.int IntTy.i32 e'), m, false⟩ := by
  let vs : List Val := .ptr cb cq :: .int IntTy.i32 e :: .int IntTy.i32 b :: rest
  have hvl : vs.length = N := by simp [vs]; omega
  have fl : ∀ j, j < N → frameLocals fn.params vs j = vs[j]? := fun j hj => by
    rw [hparams]; exact frameLocals_range vs N j hj
  obtain ⟨e', he', hx⟩ := rep_body N (by omega) (frameLocals fn.params vs) m cb cq e b
    (by rw [fl 0 (by omega)]; rfl) hc (by rw [fl 1 (by omega)]; rfl) he
    (by rw [fl 2 (by omega)]; rfl)
    (fun j h3 hj => by
      rw [fl j hj]
      exact ⟨vs[j]'(by omega), by simp [List.getElem?_eq_getElem (show j < vs.length by omega)]⟩)
  rw [← hbody] at hx
  refine ⟨e', he', ?_⟩
  exact ExS.call_dst hargs hf (by rw [hparams]; simp; omega) hx

/-! ## Capped report loops -/

/-- The error counter in local 4. -/
def ErrsOk (lc : Locals) : Prop := ∃ e, e ≤ 64 ∧ lc 4 = some (.int IntTy.i32 e)

def capCond (J : Nat) (cnt : Expr) : Expr :=
  .land (.bin .lt (some IntTy.u32) (.var J) cnt)
    (.bin .lt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 64)))

def incJ (J : Nat) : Stmt :=
  .set J (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var J))
    (.const (.int IntTy.u32 1))))

theorem incJ_exs (J : Nat) (lc : Locals) (m : Mem) (i : Nat) (hi : i + 1 < 4294967296)
    (hJ : lc J = some (.int IntTy.u32 i)) :
    ExS Gen.prog ⟨lc, m, false⟩ (incJ J) .normal ⟨lc.upd J (.int IntTy.u32 (i + 1)), m, false⟩ := by
  have hc1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.var J)) (.int IntTy.u32 i) :=
    EvE.cast (EvE.var hJ) (evalCast_u32_u32_of_lt i (by omega))
  have hadd := EvE.bin hc1 (EvE.const (.int IntTy.u32 1))
    (evalBin_add_u32 i 1 (by omega) (by decide) hi)
  exact ExS.set (EvE.cast hadd (evalCast_u32_u32_of_lt (i + 1) hi))

/-- Generic `for (J = ...; J < cnt && errs < 64; ++J) body`. `P` is the
    loop-independent part of the state; it must survive updates of `J`. -/
theorem capLoop (m : Mem) (J n : Nat) (cnt : Expr) (body : Stmt) (P : Locals → Prop)
    (hn : n < 4294967296) (hJ4 : J ≠ 4)
    (hPJ : ∀ lc v, P lc → P (lc.upd J v))
    (hcnt : ∀ lc, P lc → EvE Gen.prog ⟨lc, m, false⟩ cnt (.int IntTy.u32 n))
    (hbody : ∀ i lc, i < n → P lc → ErrsOk lc → lc J = some (.int IntTy.u32 i) →
      ∃ lc1 o, (o = Outcome.normal ∨ o = Outcome.cont) ∧
        ExS Gen.prog ⟨lc, m, false⟩ body o ⟨lc1, m, false⟩ ∧ P lc1 ∧ ErrsOk lc1 ∧
        lc1 J = some (.int IntTy.u32 i)) :
    ∀ d i lc, n - i = d → i ≤ n → P lc → ErrsOk lc → lc J = some (.int IntTy.u32 i) →
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ (.loop (.ite (capCond J cnt) body .brk) (incJ J))
        .normal ⟨lc', m, false⟩ ∧ P lc' ∧ ErrsOk lc' := by
  intro d
  induction d with
  | zero =>
    intro i lc hd hi hP hE hJ
    have hlt := EvE.bin (EvE.var (i := J) hJ (p := Gen.prog) (s := ⟨lc, m, false⟩)) (hcnt lc hP)
      (evalBin_lt_u32 i n (by omega) hn)
    have hf : decide (i < n) = false := by simp; omega
    rw [hf] at hlt
    have hc : EvE Gen.prog ⟨lc, m, false⟩ (capCond J cnt) (boolVal false) :=
      EvE.land_false hlt (truthy_boolVal false)
    exact ⟨lc, ExS.loop_brk (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.brk), hP, hE⟩
  | succ d ih =>
    intro i lc hd hi hP hE hJ
    have hilt : i < n := by omega
    have hlt := EvE.bin (EvE.var (i := J) hJ (p := Gen.prog) (s := ⟨lc, m, false⟩)) (hcnt lc hP)
      (evalBin_lt_u32 i n (by omega) hn)
    have ht : decide (i < n) = true := by simp; omega
    rw [ht] at hlt
    obtain ⟨e, he, h4⟩ := hE
    have hel := EvE.bin (EvE.var (i := 4) h4 (p := Gen.prog) (s := ⟨lc, m, false⟩))
      (EvE.const (.int IntTy.i32 64)) (evalBin_lt_i32_small e 64 (by omega) (by decide))
    by_cases hcap : e < 64
    · have hc : EvE Gen.prog ⟨lc, m, false⟩ (capCond J cnt) (boolVal true) := by
        have := EvE.land_true hlt (truthy_boolVal true) hel (truthy_boolVal _)
        simpa [capCond, hcap] using this
      obtain ⟨lc1, o, ho, hb, hP1, hE1, hJ1⟩ := hbody i lc hilt hP ⟨e, he, h4⟩ hJ
      have hs := incJ_exs J lc1 m i (by omega) hJ1
      obtain ⟨lc', hrec, hP', hE'⟩ := ih (i + 1) (lc1.upd J (.int IntTy.u32 (i + 1))) (by omega)
        (by omega) (hPJ _ _ hP1)
        (by obtain ⟨e1, he1, h41⟩ := hE1; exact ⟨e1, he1, by simp [Locals.upd, Ne.symm hJ4, h41]⟩)
        (by simp [Locals.upd])
      exact ⟨lc', ExS.loop_next (ExS.ite (bc := true) hc (truthy_boolVal true) hb) ho hs hrec,
        hP', hE'⟩
    · have hc : EvE Gen.prog ⟨lc, m, false⟩ (capCond J cnt) (boolVal false) := by
        have := EvE.land_true hlt (truthy_boolVal true) hel (truthy_boolVal _)
        simpa [capCond, hcap] using this
      exact ⟨lc, ExS.loop_brk (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.brk), hP,
        ⟨e, he, h4⟩⟩

/-- Run a `capLoop` from `J = 0` (the `(.set J 0); loop` pair the translator emits). -/
theorem capLoop0 (m : Mem) (J n : Nat) (cnt : Expr) (body : Stmt) (P : Locals → Prop)
    (hn : n < 4294967296) (hJ4 : J ≠ 4)
    (hPJ : ∀ lc v, P lc → P (lc.upd J v))
    (hcnt : ∀ lc, P lc → EvE Gen.prog ⟨lc, m, false⟩ cnt (.int IntTy.u32 n))
    (hbody : ∀ i lc, i < n → P lc → ErrsOk lc → lc J = some (.int IntTy.u32 i) →
      ∃ lc1 o, (o = Outcome.normal ∨ o = Outcome.cont) ∧
        ExS Gen.prog ⟨lc, m, false⟩ body o ⟨lc1, m, false⟩ ∧ P lc1 ∧ ErrsOk lc1 ∧
        lc1 J = some (.int IntTy.u32 i))
    (lc : Locals) (hP : P lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.loop (.ite (capCond J cnt) body .brk) (incJ J)))
      .normal ⟨lc', m, false⟩ ∧ P lc' ∧ ErrsOk lc' := by
  have hz : ExS Gen.prog ⟨lc, m, false⟩ (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨lc.upd J (.int IntTy.u32 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  obtain ⟨lc', hL, hP', hE'⟩ := capLoop m J n cnt body P hn hJ4 hPJ hcnt hbody n 0 (lc.upd J (.int IntTy.u32 0))
    (by omega) (Nat.zero_le _) (hPJ _ _ hP)
    (by obtain ⟨e, he, h4⟩ := hE; exact ⟨e, he, by simp [Locals.upd, Ne.symm hJ4, h4]⟩)
    (by simp [Locals.upd])
  exact ⟨lc', ExS.seq hz hL, hP', hE'⟩

/-! ## One index check: `errs = tg3__idx_repN(ctx, errs, G(E, C), path, fmt, xs.., E, C)` -/

def chk (F G : Nat) (E C : Expr) (l1 l2 : Nat) (xs : List Nat) : Stmt :=
  .call (some 4) F ([.var 0, .var 4, .call G [E, C], .const (.ptr 4096 l1), .const (.ptr 4096 l2)]
    ++ xs.map Expr.var ++ [E, C])

theorem evIdxCall (lc : Locals) (m : Mem) (G : Nat) (hG : G = 18 ∨ G = 19) (E C : Expr)
    (ix : Int32) (cnt : Nat) (hcnt : cnt < 4294967296)
    (hE : EvE Gen.prog ⟨lc, m, false⟩ E (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hC : EvE Gen.prog ⟨lc, m, false⟩ C (.int IntTy.u32 cnt)) :
    ∃ b, EvE Gen.prog ⟨lc, m, false⟩ (.call G [E, C]) (.int IntTy.i32 b) := by
  rcases hG with rfl | rfl
  · exact ⟨_, evCallIdxOk lc m false E C ix cnt hcnt hE hC⟩
  · exact ⟨_, evCallOptIdxOk lc m false E C ix cnt hcnt hE hC⟩

theorem evArgs_append {s : State} {a b : List Expr} {va vb : List Val}
    (ha : EvArgs Gen.prog s a va) (hb : EvArgs Gen.prog s b vb) :
    EvArgs Gen.prog s (a ++ b) (va ++ vb) := by
  induction a generalizing va with
  | nil =>
    obtain ⟨K, hK⟩ := ha
    have : va = [] := by
      have := hK (K + 1) (by omega); simp [evalArgs] at this; first | exact this | exact this.symm
    subst this; simpa using hb
  | cons e t ih =>
    obtain ⟨K, hK⟩ := ha
    -- decompose the evaluation of `e :: t`
    have h1 := hK (K + 1) (by omega)
    simp only [evalArgs, Res.bind_eq] at h1
    cases he : evalExpr Gen.prog K s e <;> rw [he] at h1 <;> simp [Res.bind] at h1
    rename_i v
    cases ht : evalArgs Gen.prog K s t <;> rw [ht] at h1 <;> simp [Res.bind, pure] at h1
    rename_i vs
    subst h1
    have hE : EvE Gen.prog s e v := ⟨K, fun n hn => by
      have := hK (n + 1) (by omega)
      simp only [evalArgs, Res.bind_eq] at this
      cases h : evalExpr Gen.prog n s e <;> rw [h] at this <;> simp [Res.bind] at this
      · cases h' : evalArgs Gen.prog n s t <;> rw [h'] at this <;> simp [Res.bind, pure] at this
        rw [this.1]⟩
    have hT : EvArgs Gen.prog s t vs := ⟨K, fun n hn => by
      have := hK (n + 1) (by omega)
      simp only [evalArgs, Res.bind_eq] at this
      cases h : evalExpr Gen.prog n s e <;> rw [h] at this <;> simp [Res.bind] at this
      cases h' : evalArgs Gen.prog n s t <;> rw [h'] at this <;> simp [Res.bind, pure] at this
      rw [this.2]⟩
    exact EvArgs.cons hE (ih hT)

theorem chk_exs (lc : Locals) (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (E C : Expr) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (h0 : lc 0 = some (.ptr cb cq)) (hE4 : ErrsOk lc)
    (hxs : ∀ j ∈ xs, ∃ v, lc j = some v)
    (ix : Int32) (cnt : Nat) (hcnt : cnt < 4294967296)
    (hEv : EvE Gen.prog ⟨lc, m, false⟩ E (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hCv : EvE Gen.prog ⟨lc, m, false⟩ C (.int IntTy.u32 cnt)) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩ (chk F G E C l1 l2 xs) .normal
      ⟨lc.upd 4 (.int IntTy.i32 e'), m, false⟩ := by
  obtain ⟨e, he, h4⟩ := hE4
  obtain ⟨b, hb⟩ := evIdxCall lc m G hG E C ix cnt hcnt hEv hCv
  obtain ⟨vs, hvl, hvs⟩ := evArgs_vars ⟨lc, m, false⟩ xs hxs
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      ([.var 0, .var 4, .call G [E, C], .const (.ptr 4096 l1), .const (.ptr 4096 l2)]
        ++ xs.map Expr.var ++ [E, C])
      (.ptr cb cq :: .int IntTy.i32 e :: .int IntTy.i32 b ::
        ([.ptr 4096 l1, .ptr 4096 l2] ++ vs ++ [.int IntTy.i32 (GlTF.wrap32 ix), .int IntTy.u32 cnt])) := by
    have := evArgs_append (evArgs_append
      (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h4) (EvArgs.cons hb
        (EvArgs.cons (EvE.const (.ptr 4096 l1)) (EvArgs.cons (EvE.const (.ptr 4096 l2))
          EvArgs.nil))))) hvs)
      (EvArgs.cons hEv (EvArgs.cons hCv EvArgs.nil))
    simpa using this
  exact rep_call lc m 4 _ cb cq e b _ F (xs.length + 7) fn hf hparams hbody
    (by simp [hvl]) hargs he hc

/-! ## Loads that only need bounds -/

theorem wrap32_of (v : Nat) (h : v < 4294967296) :
    GlTF.wrap32 (Int32.ofBitVec (BitVec.ofNat 32 v)) = v := by
  simp [GlTF.wrap32]; omega

theorem decodeLE_lt' : ∀ bs : List UInt8, decodeLE bs < 256 ^ bs.length
  | [] => by simp [decodeLE]
  | x :: xs => by
    have := decodeLE_lt' xs
    have hx := x.toNat_lt
    simp only [decodeLE, List.length_cons, Nat.pow_succ]
    have : 256 * decodeLE xs + 256 ≤ 256 * 256 ^ xs.length := by
      have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt this); simpa [Nat.mul_succ] using this
    rw [Nat.mul_comm (256 ^ xs.length)]; omega

/-- A 4-byte integer load from an in-bounds pointer yields some 32-bit value. -/
theorem evLoad4Any {s : State} {e : Expr} {bf off : Nat} {blk : Block} (t : IntTy)
    (ht : t.bytes = 4) (hev : EvE Gen.prog s e (.ptr bf off)) (hm : s.mem bf = some blk)
    (hq : off + 4 ≤ blk.length) :
    ∃ v, v < 4294967296 ∧ EvE Gen.prog s (.load (.int t) e) (.int t v) := by
  refine ⟨decodeLE ((blk.drop off).take 4), ?_, EvE.load hev ?_⟩
  · have := decodeLE_lt' ((blk.drop off).take 4)
    have hl : ((blk.drop off).take 4).length = 4 := by simp; omega
    rw [hl] at this; simpa using this
  · simp [load, readBytes, hm, Ty.size, ht, hq, pure]

/-- `chk` from an index expression with any 32-bit value. -/
theorem chk_any (lc : Locals) (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (E C : Expr) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (h0 : lc 0 = some (.ptr cb cq)) (hE4 : ErrsOk lc)
    (hxs : ∀ j ∈ xs, ∃ v, lc j = some v)
    (v cnt : Nat) (hv : v < 4294967296) (hcnt : cnt < 4294967296)
    (hEv : EvE Gen.prog ⟨lc, m, false⟩ E (.int IntTy.i32 v))
    (hCv : EvE Gen.prog ⟨lc, m, false⟩ C (.int IntTy.u32 cnt)) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩ (chk F G E C l1 l2 xs) .normal
      ⟨lc.upd 4 (.int IntTy.i32 e'), m, false⟩ :=
  chk_exs lc m cb cq hc F G fn E C l1 l2 xs hf hG hparams hbody h0 hE4 hxs
    (Int32.ofBitVec (BitVec.ofNat 32 v)) cnt hcnt (by rw [wrap32_of v hv]; exact hEv) hCv

/-- `chk` where index and count are both 4-byte loads at in-bounds pointers. -/
theorem chk_ld (lc : Locals) (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (Ep Cp : Expr) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (h0 : lc 0 = some (.ptr cb cq)) (hE4 : ErrsOk lc)
    (hxs : ∀ j ∈ xs, ∃ v, lc j = some v)
    (eb eo cbk co : Nat) (eblk cblk : Block)
    (hEp : EvE Gen.prog ⟨lc, m, false⟩ Ep (.ptr eb eo)) (hme : m eb = some eblk)
    (hqe : eo + 4 ≤ eblk.length)
    (hCp : EvE Gen.prog ⟨lc, m, false⟩ Cp (.ptr cbk co)) (hmc : m cbk = some cblk)
    (hqc : co + 4 ≤ cblk.length) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩
      (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) .normal
      ⟨lc.upd 4 (.int IntTy.i32 e'), m, false⟩ := by
  obtain ⟨v, hv, hE⟩ := evLoad4Any (s := ⟨lc, m, false⟩) IntTy.i32 rfl hEp hme hqe
  obtain ⟨c, hcv, hC⟩ := evLoad4Any (s := ⟨lc, m, false⟩) IntTy.u32 rfl hCp hmc hqc
  exact chk_any lc m cb cq hc F G fn _ _ l1 l2 xs hf hG hparams hbody h0 hE4 hxs v c hv hcv hE hC

theorem ErrsOk.upd4 (lc : Locals) (e : Nat) (he : e ≤ 64) :
    ErrsOk (lc.upd 4 (.int IntTy.i32 e)) := ⟨e, he, by simp [Locals.upd]⟩

theorem ErrsOk.upd_ne (lc : Locals) (j : Nat) (v : Val) (hj : j ≠ 4) (h : ErrsOk lc) :
    ErrsOk (lc.upd j v) := by
  obtain ⟨e, he, h4⟩ := h; exact ⟨e, he, by simp [Locals.upd, Ne.symm hj, h4]⟩

theorem upd_ne_get (lc : Locals) (j k : Nat) (v : Val) (h : k ≠ j) :
    (lc.upd j v) k = lc k := by simp [Locals.upd, h]

/-- Where a 4-byte field lives, for every iteration `i < n`. -/
def PtrOk (m : Mem) (lc : Locals) (E : Expr) : Prop :=
  ∃ b o blk, EvE Gen.prog ⟨lc, m, false⟩ E (.ptr b o) ∧ m b = some blk ∧ o + 4 ≤ blk.length

/-- A capped loop whose body is a single `chk`. -/
theorem chkLoop0 (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (J n : Nat) (cntE Ep Cp : Expr) (P : Locals → Prop)
    (hn : n < 4294967296) (hJ4 : J ≠ 4)
    (hPJ : ∀ lc v, P lc → P (lc.upd J v)) (hP4 : ∀ lc v, P lc → P (lc.upd 4 v))
    (hP0 : ∀ lc, P lc → lc 0 = some (.ptr cb cq))
    (hxs : ∀ lc i, P lc → lc J = some (.int IntTy.u32 i) → ∀ j ∈ xs, ∃ v, lc j = some v)
    (hcnt : ∀ lc, P lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hEp : ∀ lc i, P lc → lc J = some (.int IntTy.u32 i) → i < n → PtrOk m lc Ep)
    (hCp : ∀ lc i, P lc → lc J = some (.int IntTy.u32 i) → i < n → PtrOk m lc Cp)
    (lc : Locals) (hP : P lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.loop (.ite (capCond J cntE)
          (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) .brk) (incJ J)))
      .normal ⟨lc', m, false⟩ ∧ P lc' ∧ ErrsOk lc' := by
  refine capLoop0 m J n cntE _ P hn hJ4 hPJ hcnt ?_ lc hP hE
  intro i lc hi hP hE hJ
  obtain ⟨eb, eo, eblk, he, hme, hqe⟩ := hEp lc i hP hJ hi
  obtain ⟨cbk, co, cblk, hcE, hmc, hqc⟩ := hCp lc i hP hJ hi
  obtain ⟨e', he', hx⟩ := chk_ld lc m cb cq hc F G fn Ep Cp l1 l2 xs hf hG hparams hbody
    (hP0 lc hP) hE (hxs lc i hP hJ) eb eo cbk co eblk cblk he hme hqe hcE hmc hqc
  exact ⟨_, _, Or.inl rfl, hx, hP4 _ _ hP, ErrsOk.upd4 _ _ he', by
    simp [Locals.upd, hJ4, hJ]⟩

/-! ## The translated loops, restated with `chk` / `capCond` / `incJ` -/

theorem vi_loop0_eq : Gen.tg3__validate_indices_loop0 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 64))) (chk 60 18 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 56)) (.var 2) 128) 16)) (.load (.int IntTy.u32) (.field (.var 1) 48)) 1160 1404 [2]) .brk) (incJ 2)) := rfl

theorem vi_loop1_eq : Gen.tg3__validate_indices_loop1 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 16))) (.seq (.set 5 (.index (.load .ptr (.field (.var 1) 8)) (.var 2) 416)) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 5) 16)) (.load (.int IntTy.u32) (.field (.var 1) 64)) 1185 1450 [2]) (.ite (.load (.int IntTy.i32) (.field (.field (.var 5) 88) 4)) (.seq (chk 60 18 (.load (.int IntTy.i32) (.field (.field (.field (.var 5) 88) 8) 8)) (.load (.int IntTy.u32) (.field (.var 1) 64)) 1185 1498 [2]) (chk 60 18 (.load (.int IntTy.i32) (.field (.field (.field (.var 5) 88) 96) 0)) (.load (.int IntTy.u32) (.field (.var 1) 64)) 1185 1561 [2])) .skip))) .brk) (incJ 2)) := rfl

theorem vi_loop2_eq : Gen.tg3__validate_indices_loop2 =
    (.loop (.ite (capCond 8 (.load (.int IntTy.u32) (.field (.var 7) 8))) (chk 62 18 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 7) 0)) (.var 8) 24) 16)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1206 1738 [2, 3, 8]) .brk) (incJ 8)) := rfl

theorem vi_loop3_eq : Gen.tg3__validate_indices_loop3 =
    (.loop (.ite (capCond 10 (.var 11)) (chk 63 18 (.load (.int IntTy.i32) (.field (.index (.var 12) (.var 10) 24) 16)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1206 1802 [2, 3, 9, 10]) .brk) (incJ 10)) := rfl

theorem vi_loop4_eq : Gen.tg3__validate_indices_loop4 =
    (.loop (.ite (capCond 9 (.load (.int IntTy.u32) (.field (.var 7) 40))) (.seq (.ite (.un .lnot IntTy.i32 (.load .ptr (.field (.var 7) 24))) .cont .skip) (.seq (.set 12 (.load .ptr (.index (.load .ptr (.field (.var 7) 24)) (.var 9) 8))) (.seq (.ite (.un .lnot IntTy.i32 (.var 12)) .cont .skip) (.seq (.set 11 (.cond (.load .ptr (.field (.var 7) 32)) (.load (.int IntTy.u32) (.index (.load .ptr (.field (.var 7) 32)) (.var 9) 4)) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) (.seq (.set 10 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop3))))) .brk) (incJ 9)) := rfl

theorem vi_loop5_eq : Gen.tg3__validate_indices_loop5 =
    (.loop (.ite (capCond 3 (.load (.int IntTy.u32) (.field (.var 6) 24))) (.seq (.set 7 (.index (.load .ptr (.field (.var 6) 16)) (.var 3) 120)) (.seq (chk 61 19 (.load (.int IntTy.i32) (.field (.var 7) 16)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1206 1623 [2, 3]) (.seq (chk 61 19 (.load (.int IntTy.i32) (.field (.var 7) 12)) (.load (.int IntTy.u32) (.field (.var 1) 80)) 1206 1680 [2, 3]) (.seq (.seq (.set 8 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop2) (.seq (.set 9 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop4))))) .brk) (incJ 3)) := rfl

theorem vi_loop6_eq : Gen.tg3__validate_indices_loop6 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 96))) (.seq (.set 6 (.index (.load .ptr (.field (.var 1) 88)) (.var 2) 120)) (.seq (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop5)) .brk) (incJ 2)) := rfl

theorem vi_loop7_eq : Gen.tg3__validate_indices_loop7 =
    (.loop (.ite (capCond 14 (.load (.int IntTy.u32) (.field (.var 13) 64))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 13) 56)) (.var 14) 4)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 1867 2029 [2, 14]) .brk) (incJ 14)) := rfl

theorem vi_loop8_eq : Gen.tg3__validate_indices_loop8 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 112))) (.seq (.set 13 (.index (.load .ptr (.field (.var 1) 104)) (.var 2) 376)) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 13) 24)) (.load (.int IntTy.u32) (.field (.var 1) 96)) 1867 1874 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 13) 20)) (.load (.int IntTy.u32) (.field (.var 1) 160)) 1867 1912 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 13) 16)) (.load (.int IntTy.u32) (.field (.var 1) 192)) 1867 1950 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 13) 28)) (.load (.int IntTy.u32) (.field (.var 1) 224)) 1867 1990 [2]) (.seq (.set 14 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop7)))))) .brk) (incJ 2)) := rfl

theorem vi_loop9_eq : Gen.tg3__validate_indices_loop9 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 128))) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 120)) (.var 2) 96) 20)) (.load (.int IntTy.u32) (.field (.var 1) 144)) 2075 2085 [2]) (chk 60 19 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 120)) (.var 2) 96) 16)) (.load (.int IntTy.u32) (.field (.var 1) 176)) 2075 2128 [2])) .brk) (incJ 2)) := rfl

theorem vi_loop10_eq : Gen.tg3__validate_indices_loop10 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 144))) (chk 60 19 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 136)) (.var 2) 176) 56)) (.load (.int IntTy.u32) (.field (.var 1) 64)) 2172 2180 [2]) .brk) (incJ 2)) := rfl

theorem vi_loop11_eq : Gen.tg3__validate_indices_loop11 =
    (.loop (.ite (capCond 16 (.load (.int IntTy.u32) (.field (.var 15) 32))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 15) 24)) (.var 16) 4)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 1278 2320 [2, 16]) .brk) (incJ 16)) := rfl

theorem vi_loop12_eq : Gen.tg3__validate_indices_loop12 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 160))) (.seq (.set 15 (.index (.load .ptr (.field (.var 1) 152)) (.var 2) 112)) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 15) 16)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1278 2225 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 15) 20)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 1278 2278 [2]) (.seq (.set 16 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop11)))) .brk) (incJ 2)) := rfl

theorem vi_loop13_eq : Gen.tg3__validate_indices_loop13 =
    (.loop (.ite (capCond 18 (.load (.int IntTy.u32) (.field (.var 17) 24))) (.seq (chk 61 18 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 17) 16)) (.var 18) 176) 0)) (.load (.int IntTy.u32) (.field (.var 17) 40)) 1337 2364 [2, 18]) (chk 61 19 (.load (.int IntTy.i32) (.field (.field (.index (.load .ptr (.field (.var 17) 16)) (.var 18) 176) 8) 0)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 1337 2423 [2, 18])) .brk) (incJ 18)) := rfl

theorem vi_loop14_eq : Gen.tg3__validate_indices_loop14 =
    (.loop (.ite (capCond 18 (.load (.int IntTy.u32) (.field (.var 17) 40))) (.seq (chk 61 18 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 17) 32)) (.var 18) 96) 0)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1337 2486 [2, 18]) (chk 61 18 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 17) 32)) (.var 18) 96) 4)) (.load (.int IntTy.u32) (.field (.var 1) 16)) 1337 2543 [2, 18])) .brk) (incJ 18)) := rfl

theorem vi_loop15_eq : Gen.tg3__validate_indices_loop15 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 32))) (.seq (.set 17 (.index (.load .ptr (.field (.var 1) 24)) (.var 2) 120)) (.seq (.seq (.set 18 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop13) (.seq (.set 18 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop14))) .brk) (incJ 2)) := rfl

theorem vi_loop16_eq : Gen.tg3__validate_indices_loop16 =
    (.loop (.ite (capCond 20 (.load (.int IntTy.u32) (.field (.var 19) 24))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 19) 16)) (.var 20) 4)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 2601 2609 [2, 20]) .brk) (incJ 20)) := rfl

theorem vi_loop17_eq : Gen.tg3__validate_indices_loop17 =
    (.loop (.ite (capCond 20 (.load (.int IntTy.u32) (.field (.var 19) 40))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 19) 32)) (.var 20) 4)) (.load (.int IntTy.u32) (.field (.var 1) 240)) 2601 2653 [2, 20]) .brk) (incJ 20)) := rfl

theorem vi_loop18_eq : Gen.tg3__validate_indices_loop18 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 208))) (.seq (.set 19 (.index (.load .ptr (.field (.var 1) 200)) (.var 2) 120)) (.seq (.seq (.set 20 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop16) (.seq (.set 20 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop17))) .brk) (incJ 2)) := rfl

theorem vi_loop19_eq : Gen.tg3__validate_indices_loop19 =
    (.loop (.ite (capCond 22 (.load (.int IntTy.u32) (.field (.var 21) 48))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 21) 40)) (.var 22) 4)) (.load (.int IntTy.u32) (.field (.var 1) 112)) 1867 2747 [2, 22]) .brk) (incJ 22)) := rfl

theorem vi_loop20_eq : Gen.tg3__validate_indices_loop20 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 112))) (.seq (.set 21 (.index (.load .ptr (.field (.var 1) 104)) (.var 2) 376)) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.var 21) 32)) (.load (.int IntTy.u32) (.field (.var 1) 240)) 1867 2706 [2]) (.seq (.set 22 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop19))) .brk) (incJ 2)) := rfl

theorem vi_loop21_eq : Gen.tg3__validate_indices_loop21 =
    (.loop (.ite (capCond 24 (.load (.int IntTy.u32) (.field (.var 23) 80))) (chk 61 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 23) 72)) (.var 24) 4)) (.load (.int IntTy.u32) (.field (.var 1) 80)) 1221 3093 [2, 24]) .brk) (incJ 24)) := rfl

theorem vi_loop22_eq : Gen.tg3__validate_indices_loop22 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 80))) (.seq (.set 23 (.index (.load .ptr (.field (.var 1) 72)) (.var 2) 696)) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.field (.field (.var 23) 88) 32) 0)) (.load (.int IntTy.u32) (.field (.var 1) 128)) 1221 2789 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.field (.field (.var 23) 88) 128) 0)) (.load (.int IntTy.u32) (.field (.var 1) 128)) 1221 2849 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.field (.var 23) 368) 0)) (.load (.int IntTy.u32) (.field (.var 1) 128)) 1221 2917 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.field (.var 23) 456) 0)) (.load (.int IntTy.u32) (.field (.var 1) 128)) 1221 2974 [2]) (.seq (chk 60 19 (.load (.int IntTy.i32) (.field (.field (.var 23) 544) 0)) (.load (.int IntTy.u32) (.field (.var 1) 128)) 1221 3034 [2]) (.seq (.set 24 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop21))))))) .brk) (incJ 2)) := rfl

theorem vi_loop23_eq : Gen.tg3__validate_indices_loop23 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 256))) (chk 60 19 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 248)) (.var 2) 128) 32)) (.load (.int IntTy.u32) (.field (.var 1) 64)) 3139 3169 [2]) .brk) (incJ 2)) := rfl

theorem vi_loop24_eq : Gen.tg3__validate_indices_loop24 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 240))) (chk 60 19 (.load (.int IntTy.i32) (.field (.index (.load .ptr (.field (.var 1) 232)) (.var 2) 264) 184)) (.load (.int IntTy.u32) (.field (.var 1) 256)) 3221 3252 [2]) .brk) (incJ 2)) := rfl

theorem vi_loop25_eq : Gen.tg3__validate_indices_loop25 =
    (.loop (.ite (capCond 2 (.load (.int IntTy.u32) (.field (.var 1) 288))) (chk 60 18 (.load (.int IntTy.i32) (.index (.load .ptr (.field (.var 1) 280)) (.var 2) 4)) (.load (.int IntTy.u32) (.field (.var 1) 144)) 3301 3313 [2]) .brk) (incJ 2)) := rfl


/-! ## Pointer helpers -/

theorem ptrOk_field_var (m : Mem) (lc : Locals) (k b q o : Nat) (blk : Block)
    (hk : lc k = some (.ptr b q)) (hm : m b = some blk) (hq : q + o + 4 ≤ blk.length) :
    PtrOk m lc (.field (.var k) o) :=
  ⟨b, q + o, blk, evFieldPtr lc m false k b q blk hk hm o (by omega), hm, hq⟩

theorem ptrOk_elem (m : Mem) (lc : Locals) (base : Expr) (J i : Nat) (bf : Loc) (stride foff : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨lc, m, false⟩ base (.ptr bf.b bf.o)) (hJ : lc J = some (.int IntTy.u32 i))
    (hm : m bf.b = some blk) (hq : bf.o + i * stride + foff + 4 ≤ blk.length) :
    PtrOk m lc (.field (.index base (.var J) stride) foff) := by
  have hidx := evIndexPtrVar lc m false J bf.b bf.o i blk base stride hb hJ (by omega) hm
  refine ⟨bf.b, bf.o + i * stride + foff, blk, EvE.field hidx ?_, hm, by omega⟩
  simp [ptrAddN, hm]; omega

theorem ptrOk_elem0 (m : Mem) (lc : Locals) (base : Expr) (J i : Nat) (bf : Loc) (stride : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨lc, m, false⟩ base (.ptr bf.b bf.o)) (hJ : lc J = some (.int IntTy.u32 i))
    (hm : m bf.b = some blk) (hq : bf.o + i * stride + 4 ≤ blk.length) :
    PtrOk m lc (.index base (.var J) stride) :=
  ⟨bf.b, bf.o + i * stride, blk, evIndexPtrVar lc m false J bf.b bf.o i blk base stride hb hJ (by omega) hm,
    hm, by omega⟩

/-- Model pointer in local 1, context in local 0. -/
def Top (cb cq mp mq : Nat) (lc : Locals) : Prop :=
  lc 0 = some (.ptr cb cq) ∧ lc 1 = some (.ptr mp mq)

theorem Top.upd (cb cq mp mq : Nat) (lc : Locals) (j : Nat) (v : Val) (hj : 2 ≤ j)
    (h : Top cb cq mp mq lc) : Top cb cq mp mq (lc.upd j v) := by
  obtain ⟨h0, h1⟩ := h
  exact ⟨by simp [Locals.upd, show (0:Nat) ≠ j by omega, h0],
    by simp [Locals.upd, show (1:Nat) ≠ j by omega, h1]⟩

theorem prog60 : Gen.prog 60 = some Gen.tg3__idx_rep1 := rfl
theorem rep1_params : Gen.tg3__idx_rep1.params = List.range ([2].length + 7) := rfl

/-- Model field count `u32` load. -/
theorem evModelCount (m : Mem) (lc : Locals) (mp mq : Nat) (mblk : Block) (o n : Nat)
    (h1 : lc 1 = some (.ptr mp mq)) (hm : m mp = some mblk) (hq : mq + o + 4 ≤ mblk.length)
    (hn : n < 4294967296) (he : List.take 4 (List.drop (mq + o) mblk) = encodeLE 4 n) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u32) (.field (.var 1) o)) (.int IntTy.u32 n) :=
  evFieldU32 lc m false 1 mp mq mblk h1 hm o n hq hn he

theorem evModelArr (m : Mem) (lc : Locals) (mp mq : Nat) (mblk : Block) (o : Nat) (pb : Loc)
    (h1 : lc 1 = some (.ptr mp mq)) (hm : m mp = some mblk) (hq : mq + o + 8 ≤ mblk.length)
    (hpb : pb.Ok) (he : List.take 8 (List.drop (mq + o) mblk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 1) o)) (.ptr pb.b pb.o) :=
  evLoadPtrAt lc m false 1 mp mq o mblk pb h1 hm hq hpb he

theorem chk_step (lc : Locals) (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (Ep Cp : Expr) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (h0 : lc 0 = some (.ptr cb cq)) (hE4 : ErrsOk lc)
    (hxs : ∀ j ∈ xs, ∃ v, lc j = some v)
    (hEp : PtrOk m lc Ep) (hCp : PtrOk m lc Cp) :
    ∃ e', e' ≤ 64 ∧ ExS Gen.prog ⟨lc, m, false⟩
      (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) .normal
      ⟨lc.upd 4 (.int IntTy.i32 e'), m, false⟩ := by
  obtain ⟨eb, eo, eblk, he, hme, hqe⟩ := hEp
  obtain ⟨cbk, co, cblk, hcE, hmc, hqc⟩ := hCp
  exact chk_ld lc m cb cq hc F G fn Ep Cp l1 l2 xs hf hG hparams hbody h0 hE4 hxs
    eb eo cbk co eblk cblk he hme hqe hcE hmc hqc

theorem upd4_get (lc : Locals) (k : Nat) (v : Val) (h : k ≠ 4) : (lc.upd 4 v) k = lc k := by
  simp [Locals.upd, h]

/-! ## Top-level flat loops -/

theorem vi_l0 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop0)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop0_eq]
  refine chkLoop0 m cb cq hc 60 18 _ _ _ [2] prog60 (Or.inl rfl) rep1_params rep1_body 2
    mo.bufferViews.length _ _ _ (Top cb cq mp mq) hL.spec.hbvlen (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc v h => Top.upd _ _ _ _ lc 4 v (by decide) h)
    (fun lc h => h.1)
    (fun lc i h hJ j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (fun lc h => evModelCount m lc mp mq mblk 64 _ h.2 hL.spec.hm (by omega) hL.spec.hbvlen
      hL.spec.hbvcount)
    (fun lc i h hJ hi => ptrOk_elem m lc _ 2 i _ 128 16 hL.spec.bvblk
      (evModelArr m lc mp mq mblk 56 _ h.2 hL.spec.hm (by omega) hL.spec.hbvbase (hL.spec.hbvptr (by omega)))
      hJ hL.hBVR.hm (by have := hL.hBVR.hbnd i hi; omega))
    (fun lc i h hJ hi => ptrOk_field_var m lc 1 mp mq 48 mblk h.2 hL.spec.hm (by omega))
    lc hT hE

theorem vi_l10 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop10)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop10_eq]
  refine chkLoop0 m cb cq hc 60 19 _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body 2
    mo.images.length _ _ _ (Top cb cq mp mq) hL.lImg (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc v h => Top.upd _ _ _ _ lc 4 v (by decide) h)
    (fun lc h => h.1)
    (fun lc i h hJ j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (fun lc h => evModelCount m lc mp mq mblk 144 _ h.2 hL.spec.hm (by omega) hL.lImg hL.hcImg)
    (fun lc i h hJ hi => ptrOk_elem m lc _ 2 i _ 176 56 hL.imgblk
      (evModelArr m lc mp mq mblk 136 _ h.2 hL.spec.hm (by omega) hL.bImg (hL.hpImg (by omega)))
      hJ hL.hImg.hm (by have := hL.hImg.hbnd i (by simpa using hi); omega))
    (fun lc i h hJ hi => ptrOk_field_var m lc 1 mp mq 64 mblk h.2 hL.spec.hm (by omega))
    lc hT hE

theorem vi_l23 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop23)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop23_eq]
  refine chkLoop0 m cb cq hc 60 19 _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body 2
    mo.audioSources.length _ _ _ (Top cb cq mp mq) hL.lAS (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc v h => Top.upd _ _ _ _ lc 4 v (by decide) h)
    (fun lc h => h.1)
    (fun lc i h hJ j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (fun lc h => evModelCount m lc mp mq mblk 256 _ h.2 hL.spec.hm (by omega) hL.lAS hL.hcAS)
    (fun lc i h hJ hi => ptrOk_elem m lc _ 2 i _ 128 32 hL.asblk
      (evModelArr m lc mp mq mblk 248 _ h.2 hL.spec.hm (by omega) hL.bAS (hL.hpAS (by omega)))
      hJ hL.hAS.hm (by have := hL.hAS.hbnd i (by simpa using hi); omega))
    (fun lc i h hJ hi => ptrOk_field_var m lc 1 mp mq 64 mblk h.2 hL.spec.hm (by omega))
    lc hT hE

theorem vi_l24 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop24)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop24_eq]
  refine chkLoop0 m cb cq hc 60 19 _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body 2
    mo.audioEmitters.length _ _ _ (Top cb cq mp mq) hL.lAE (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc v h => Top.upd _ _ _ _ lc 4 v (by decide) h)
    (fun lc h => h.1)
    (fun lc i h hJ j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (fun lc h => evModelCount m lc mp mq mblk 240 _ h.2 hL.spec.hm (by omega) hL.lAE hL.hcAE)
    (fun lc i h hJ hi => ptrOk_elem m lc _ 2 i _ 264 184 hL.aeblk
      (evModelArr m lc mp mq mblk 232 _ h.2 hL.spec.hm (by omega) hL.bAE (hL.hpAE (by omega)))
      hJ hL.hAE.hm (by have := hL.hAE.hbnd i (by simpa using hi); omega))
    (fun lc i h hJ hi => ptrOk_field_var m lc 1 mp mq 256 mblk h.2 hL.spec.hm (by omega))
    lc hT hE

theorem vi_l25 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop25)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop25_eq]
  refine chkLoop0 m cb cq hc 60 18 _ _ _ [2] prog60 (Or.inl rfl) rep1_params rep1_body 2
    mo.thumbnails.length _ _ _ (Top cb cq mp mq) hL.lTh (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc v h => Top.upd _ _ _ _ lc 4 v (by decide) h)
    (fun lc h => h.1)
    (fun lc i h hJ j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (fun lc h => evModelCount m lc mp mq mblk 288 _ h.2 hL.spec.hm (by omega) hL.lTh hL.hcTh)
    (fun lc i h hJ hi => ptrOk_elem0 m lc _ 2 i _ 4 hL.thblk
      (evModelArr m lc mp mq mblk 280 _ h.2 hL.spec.hm (by omega) hL.bTh (hL.hpTh (by omega)))
      hJ hL.hTh.hm (by have := hL.hTh.hbnd i (by simpa using hi); omega))
    (fun lc i h hJ hi => ptrOk_field_var m lc 1 mp mq 144 mblk h.2 hL.spec.hm (by omega))
    lc hT hE

theorem vi_l9 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop9)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  rw [vi_loop9_eq]
  refine capLoop0 m 2 mo.textures.length _ _ (Top cb cq mp mq) hL.lTex (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc h => evModelCount m lc mp mq mblk 128 _ h.2 hL.spec.hm (by omega) hL.lTex hL.hcTex)
    ?_ lc hT hE
  intro i lc hi hP hE hJ
  have hA : ∀ lc : Locals, lc 1 = some (.ptr mp mq) →
      EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 1) 120)) (.ptr hL.texbase.b hL.texbase.o) :=
    fun lc h1 => evModelArr m lc mp mq mblk 120 _ h1 hL.spec.hm (by omega) hL.bTex (hL.hpTex (by omega))
  have hb := hL.hTex.hbnd i hi
  obtain ⟨e1, he1, hx1⟩ := chk_step lc m cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl)
    rep1_params rep1_body hP.1 hE (fun j hj => by simp at hj; subst hj; exact ⟨_, hJ⟩)
    (ptrOk_elem m lc _ 2 i _ 96 20 hL.texblk (hA lc hP.2) hJ hL.hTex.hm (by omega))
    (ptrOk_field_var m lc 1 mp mq 144 mblk hP.2 hL.spec.hm (by omega))
  let lc1 := lc.upd 4 (.int IntTy.i32 e1)
  have h0' : lc1 0 = some (.ptr cb cq) := by simp [lc1, upd4_get, hP.1]
  have h1' : lc1 1 = some (.ptr mp mq) := by simp [lc1, upd4_get, hP.2]
  have hJ' : lc1 2 = some (.int IntTy.u32 i) := by simp [lc1, upd4_get, hJ]
  obtain ⟨e2, he2, hx2⟩ := chk_step lc1 m cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl)
    rep1_params rep1_body h0' (ErrsOk.upd4 _ _ he1)
    (fun j hj => by simp at hj; subst hj; exact ⟨_, hJ'⟩)
    (ptrOk_elem m lc1 _ 2 i _ 96 16 hL.texblk (hA lc1 h1') hJ' hL.hTex.hm (by omega))
    (ptrOk_field_var m lc1 1 mp mq 176 mblk h1' hL.spec.hm (by omega))
  refine ⟨_, _, Or.inl rfl, ExS.seq hx1 hx2, ⟨?_, ?_⟩, ErrsOk.upd4 _ _ he2, ?_⟩ <;>
    simp [lc1, Locals.upd, hP.1, hP.2, hJ]

/-! ## Nested loops: the frame invariant -/

/-- Every local but the loop counter `K` and the error counter equals `lc0`'s. -/
def FrameK (lc0 : Locals) (K : Nat) (lc : Locals) : Prop :=
  ∀ k, k ≠ K → k ≠ 4 → lc k = lc0 k

theorem FrameK.refl (lc0 : Locals) (K : Nat) : FrameK lc0 K lc0 := fun _ _ _ => rfl

theorem FrameK.updK (lc0 lc : Locals) (K : Nat) (v : Val) (h : FrameK lc0 K lc) :
    FrameK lc0 K (lc.upd K v) := fun k h1 h2 => by simp [Locals.upd, h1, h k h1 h2]

theorem FrameK.upd4 (lc0 lc : Locals) (K : Nat) (v : Val) (h : FrameK lc0 K lc) :
    FrameK lc0 K (lc.upd 4 v) := fun k h1 h2 => by simp [Locals.upd, h2, h k h1 h2]

/-- A capped single-check loop on counter `K` run from `lc0`. -/
theorem frameLoop (m : Mem) (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (K n : Nat) (cntE Ep Cp : Expr) (lc0 : Locals)
    (hn : n < 4294967296) (hK4 : K ≠ 4) (hK0 : K ≠ 0)
    (h0 : lc0 0 = some (.ptr cb cq))
    (hxs : ∀ j ∈ xs, j ≠ K → j ≠ 4 ∧ ∃ v, lc0 j = some v)
    (hcnt : ∀ lc, FrameK lc0 K lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hEp : ∀ lc i, FrameK lc0 K lc → lc K = some (.int IntTy.u32 i) → i < n → PtrOk m lc Ep)
    (hCp : ∀ lc i, FrameK lc0 K lc → lc K = some (.int IntTy.u32 i) → i < n → PtrOk m lc Cp)
    (hE : ErrsOk lc0) :
    ∃ lc', ExS Gen.prog ⟨lc0, m, false⟩
      (.seq (.set K (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.loop (.ite (capCond K cntE)
          (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) .brk) (incJ K)))
      .normal ⟨lc', m, false⟩ ∧ FrameK lc0 K lc' ∧ ErrsOk lc' :=
  chkLoop0 m cb cq hc F G fn l1 l2 xs hf hG hparams hbody K n cntE Ep Cp (FrameK lc0 K)
    hn hK4 (fun lc v h => h.updK _ _ _ _) (fun lc v h => h.upd4 _ _ _ _)
    (fun lc h => by rw [h 0 (Ne.symm hK0) (by decide)]; exact h0)
    (fun lc i h hK j hj => by
      by_cases hjK : j = K
      · subst hjK; exact ⟨_, hK⟩
      · obtain ⟨hj4, v, hv⟩ := hxs j hj hjK
        exact ⟨v, by rw [h j hjK hj4]; exact hv⟩)
    hcnt hEp hCp lc0 (FrameK.refl _ _) hE

theorem prog61 : Gen.prog 61 = some Gen.tg3__idx_rep2 := rfl
theorem rep2_params : Gen.tg3__idx_rep2.params = List.range ([2, 0].length + 7) := rfl

theorem evElemPtr (m : Mem) (lc : Locals) (mp mq : Nat) (mblk : Block) (po : Nat) (pb : Loc) (stride i : Nat)
    (pblk : Block) (J : Nat)
    (h1 : lc 1 = some (.ptr mp mq)) (hm : m mp = some mblk) (hq : mq + po + 8 ≤ mblk.length)
    (hpb : pb.Ok)
    (he : List.take 8 (List.drop (mq + po) mblk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hJ : lc J = some (.int IntTy.u32 i)) (hmp : m pb.b = some pblk)
    (hb : pb.o + i * stride ≤ pblk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.load .ptr (.field (.var 1) po)) (.var J) stride)
      (.ptr pb.b (pb.o + i * stride)) :=
  evIndexPtrVar lc m false J pb.b pb.o i pblk _ stride
    (evModelArr m lc mp mq mblk po pb h1 hm hq hpb he) hJ (by omega) hmp

/-- Inner array pointer stored in an element: `load ptr (field (var V) po)`. -/
theorem evInnerArr (m : Mem) (lc : Locals) (V eb eq po : Nat) (ab : Loc) (eblk : Block)
    (hV : lc V = some (.ptr eb eq)) (hm : m eb = some eblk) (hq : eq + po + 8 ≤ eblk.length)
    (hab : ab.Ok)
    (he : List.take 8 (List.drop (eq + po) eblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var V) po)) (.ptr ab.b ab.o) :=
  evLoadPtrAt lc m false V eb eq po eblk ab hV hm hq hab he

/-! ### Skins (loops 11, 12) -/

theorem vi_l12 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo)
    (lc : Locals) (hT : Top cb cq mp mq lc) (hE : ErrsOk lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop12)
      .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc' := by
  have hmb := hL.spec.hmb
  have hS := hL.hSkinIdx
  rw [vi_loop12_eq]
  refine capLoop0 m 2 mo.skins.length _ _ (Top cb cq mp mq) hL.spec.hsklen (by decide)
    (fun lc v h => Top.upd _ _ _ _ lc 2 v (by decide) h)
    (fun lc h => evModelCount m lc mp mq mblk 160 _ h.2 hL.spec.hm (by omega) hL.spec.hsklen
      hL.spec.hskcount)
    ?_ lc hT hE
  intro i lc hi hP hE hJ
  have hb := hS.hbnd i hi
  have hset := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 15)
    (evElemPtr m lc mp mq mblk 152 _ 112 i _ 2 hP.2 hL.spec.hm (by omega) hL.spec.hskbase
      (hL.spec.hskptr (by omega)) hJ hS.hm (by omega))
  let lc1 := lc.upd 15 (.ptr hL.spec.skbase.b (hL.spec.skbase.o + i * 112))
  have h0 : lc1 0 = some (.ptr cb cq) := by simp [lc1, Locals.upd, hP.1]
  have h1 : lc1 1 = some (.ptr mp mq) := by simp [lc1, Locals.upd, hP.2]
  have h2 : lc1 2 = some (.int IntTy.u32 i) := by simp [lc1, Locals.upd, hJ]
  have h15 : lc1 15 = some (.ptr hL.spec.skbase.b (hL.spec.skbase.o + i * 112)) := by simp [lc1, Locals.upd]
  obtain ⟨e1, he1, hx1⟩ := chk_step lc1 m cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl)
    rep1_params rep1_body h0 (hE.upd_ne _ _ _ (by decide))
    (fun j hj => by simp at hj; subst hj; exact ⟨_, h2⟩)
    (ptrOk_field_var m lc1 15 _ _ 16 _ h15 hS.hm (by omega))
    (ptrOk_field_var m lc1 1 mp mq 16 mblk h1 hL.spec.hm (by omega))
  let lc2 := lc1.upd 4 (.int IntTy.i32 e1)
  have f0 : lc2 0 = some (.ptr cb cq) := by simp [lc2, upd4_get, h0]
  have f1 : lc2 1 = some (.ptr mp mq) := by simp [lc2, upd4_get, h1]
  have f2 : lc2 2 = some (.int IntTy.u32 i) := by simp [lc2, upd4_get, h2]
  have f15 : lc2 15 = some (.ptr hL.spec.skbase.b (hL.spec.skbase.o + i * 112)) := by simp [lc2, upd4_get, h15]
  obtain ⟨e2, he2, hx2⟩ := chk_step lc2 m cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl)
    rep1_params rep1_body f0 (ErrsOk.upd4 _ _ he1)
    (fun j hj => by simp at hj; subst hj; exact ⟨_, f2⟩)
    (ptrOk_field_var m lc2 15 _ _ 20 _ f15 hS.hm (by omega))
    (ptrOk_field_var m lc2 1 mp mq 112 mblk f1 hL.spec.hm (by omega))
  let lc3 := lc2.upd 4 (.int IntTy.i32 e2)
  have g0 : lc3 0 = some (.ptr cb cq) := by simp [lc3, upd4_get, f0]
  have g1 : lc3 1 = some (.ptr mp mq) := by simp [lc3, upd4_get, f1]
  have g2 : lc3 2 = some (.int IntTy.u32 i) := by simp [lc3, upd4_get, f2]
  have g15 : lc3 15 = some (.ptr hL.spec.skbase.b (hL.spec.skbase.o + i * 112)) := by simp [lc3, upd4_get, f15]
  have hjp := hS.hjptr i hi
  have hjc := hS.hjcount i hi
  obtain ⟨lc', hx3, hF, hE'⟩ := frameLoop m cb cq hc 61 18 _ _ _ [2, 16] prog61 (Or.inl rfl)
    rep2_params rep2_body 16 (mo.skins[i].joints.length) _ _ _ lc3 (hS.hjlen32 i hi)
    (by decide) (by decide) g0
    (fun j hj hjK => by
      simp at hj; rcases hj with rfl | rfl
      · exact ⟨by decide, _, g2⟩
      · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 15 _ _ _ (by rw [h 15 (by decide) (by decide)]; exact g15)
      hS.hm 32 _ (by omega) (hS.hjlen32 i hi) (hjc))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 16 k _ 4 _
      (evInnerArr m lc 15 _ _ 24 _ _ (by rw [h 15 (by decide) (by decide)]; exact g15) hS.hm
        (by omega) (hS.hjbase i hi) (hjp (by omega)))
      hK (hS.hjarr i hi).hm (by have := (hS.hjarr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 112 mblk
      (by rw [h 1 (by decide) (by decide)]; exact g1) hL.spec.hm (by omega))
    (ErrsOk.upd4 _ _ he2)
  have hz : ExS Gen.prog ⟨lc3, m, false⟩ (.seq (.set 16 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      Gen.tg3__validate_indices_loop11) .normal ⟨lc', m, false⟩ := by
    rw [vi_loop11_eq]; exact hx3
  refine ⟨lc', _, Or.inl rfl, ExS.seq hset (ExS.seq hx1 (ExS.seq hx2 hz)),
    ⟨?_, ?_⟩, hE', ?_⟩
  · rw [hF 0 (by decide) (by decide)]; exact g0
  · rw [hF 1 (by decide) (by decide)]; exact g1
  · rw [hF 2 (by decide) (by decide)]; exact g2

/-! ## Compositional layer: pinned locals and `Good` statements -/

def Pin (ks : List (Nat × Val)) (lc : Locals) : Prop := ∀ p ∈ ks, lc p.1 = some p.2

theorem Pin.get {ks lc} (h : Pin ks lc) {k v} (hk : (k, v) ∈ ks) : lc k = some v := h _ hk

theorem Pin.upd {ks lc} (h : Pin ks lc) (j : Nat) (v : Val) (hj : ∀ p ∈ ks, p.1 ≠ j) :
    Pin ks (lc.upd j v) := fun p hp => by simp [Locals.upd, hj p hp, h p hp]

theorem Pin.frame {ks lc0 lc} (h : Pin ks lc0) (K : Nat) (hF : FrameK lc0 K lc)
    (hK : ∀ p ∈ ks, p.1 ≠ K) (h4 : ∀ p ∈ ks, p.1 ≠ 4) : Pin ks lc := fun p hp => by
  rw [hF p.1 (hK p hp) (h4 p hp)]; exact h p hp

theorem Pin.cons {ks lc k v} (hk : lc k = some v) (h : Pin ks lc) : Pin ((k, v) :: ks) lc := by
  intro p hp; simp at hp; rcases hp with rfl | hp
  · exact hk
  · exact h p hp

theorem Pin.tail {ks lc p} (h : Pin (p :: ks) lc) : Pin ks lc := fun q hq => h q (by simp [hq])

/-- `st` runs from every pinned state without UB, keeping the pins, the memory
    and the error-counter bound. -/
def Good (m : Mem) (ks : List (Nat × Val)) (st : Stmt) : Prop :=
  ∀ lc, Pin ks lc → ErrsOk lc →
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc', m, false⟩ ∧ Pin ks lc' ∧ ErrsOk lc'

theorem Good.seq {m ks a b} (ha : Good m ks a) (hb : Good m ks b) : Good m ks (.seq a b) := by
  intro lc hP hE
  obtain ⟨lc1, h1, hP1, hE1⟩ := ha lc hP hE
  obtain ⟨lc2, h2, hP2, hE2⟩ := hb lc1 hP1 hE1
  exact ⟨lc2, ExS.seq h1 h2, hP2, hE2⟩

theorem Good.skip {m ks} : Good m ks .skip := fun lc hP hE => ⟨lc, ExS.skip, hP, hE⟩

theorem Good.ite {m ks c a b} (hc : ∀ lc, Pin ks lc → ErrsOk lc →
      ∃ v, EvE Gen.prog ⟨lc, m, false⟩ c (.int IntTy.i32 v))
    (ha : Good m ks a) (hb : Good m ks b) : Good m ks (.ite c a b) := by
  intro lc hP hE
  obtain ⟨v, hv⟩ := hc lc hP hE
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨lc', h, hP', hE'⟩ := hb lc hP hE
    exact ⟨lc', ExS.ite (bc := false) hv (by simp [truthy]) h, hP', hE'⟩
  · obtain ⟨lc', h, hP', hE'⟩ := ha lc hP hE
    exact ⟨lc', ExS.ite (bc := true) hv (by simp [truthy, h0]) h, hP', hE'⟩

theorem Good.check {m ks} (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (Ep Cp : Expr) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (h0 : (0, Val.ptr cb cq) ∈ ks) (h4 : ∀ p ∈ ks, p.1 ≠ 4)
    (hxs : ∀ j ∈ xs, ∃ v, (j, v) ∈ ks)
    (hEp : ∀ lc, Pin ks lc → PtrOk m lc Ep) (hCp : ∀ lc, Pin ks lc → PtrOk m lc Cp) :
    Good m ks (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) := by
  intro lc hP hE
  obtain ⟨e, he, hx⟩ := chk_step lc m cb cq hc F G fn Ep Cp l1 l2 xs hf hG hparams hbody
    (hP.get h0) hE (fun j hj => by obtain ⟨v, hv⟩ := hxs j hj; exact ⟨v, hP.get hv⟩)
    (hEp lc hP) (hCp lc hP)
  exact ⟨_, hx, hP.upd 4 _ h4, ErrsOk.upd4 _ _ he⟩

theorem Good.cloop {m ks} (cb cq : Nat) (hc : CtxAt m cb cq)
    (F G : Nat) (fn : Func) (l1 l2 : Nat) (xs : List Nat)
    (hf : Gen.prog F = some fn) (hG : G = 18 ∨ G = 19)
    (hparams : fn.params = List.range (xs.length + 7)) (hbody : fn.body = repBody (xs.length + 7))
    (K n : Nat) (cntE Ep Cp : Expr) (hn : n < 4294967296) (hK4 : K ≠ 4) (hK0 : K ≠ 0)
    (h0 : (0, Val.ptr cb cq) ∈ ks) (h4 : ∀ p ∈ ks, p.1 ≠ 4) (hKk : ∀ p ∈ ks, p.1 ≠ K)
    (hxs : ∀ j ∈ xs, j ≠ K → ∃ v, (j, v) ∈ ks)
    (hcnt : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hEp : ∀ lc i, Pin ks lc → lc K = some (.int IntTy.u32 i) → i < n → PtrOk m lc Ep)
    (hCp : ∀ lc i, Pin ks lc → lc K = some (.int IntTy.u32 i) → i < n → PtrOk m lc Cp) :
    Good m ks (.seq (.set K (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.loop (.ite (capCond K cntE)
          (chk F G (.load (.int IntTy.i32) Ep) (.load (.int IntTy.u32) Cp) l1 l2 xs) .brk) (incJ K))) := by
  intro lc0 hP hE
  have pf : ∀ lc, FrameK lc0 K lc → Pin ks lc := fun lc h => hP.frame K h hKk h4
  obtain ⟨lc', hx, hF, hE'⟩ := frameLoop m cb cq hc F G fn l1 l2 xs hf hG hparams hbody K n
    cntE Ep Cp lc0 hn hK4 hK0 (hP.get h0)
    (fun j hj hjK => by
      obtain ⟨v, hv⟩ := hxs j hj hjK
      exact ⟨h4 _ hv, v, hP.get hv⟩)
    (fun lc h => hcnt lc (pf lc h)) (fun lc i h hK hi => hEp lc i (pf lc h) hK hi)
    (fun lc i h hK hi => hCp lc i (pf lc h) hK hi) hE
  exact ⟨lc', hx, pf lc' hF, hE'⟩

theorem Good.outer0 {m ks} (J n : Nat) (cntE : Expr) (body : Stmt)
    (hn : n < 4294967296) (hJ4 : J ≠ 4) (hJk : ∀ p ∈ ks, p.1 ≠ J)
    (hcnt : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hbody : ∀ i, i < n → Good m ((J, .int IntTy.u32 i) :: ks) body) :
    Good m ks (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.loop (.ite (capCond J cntE) body .brk) (incJ J))) := by
  intro lc hP hE
  exact capLoop0 m J n cntE body (Pin ks) hn hJ4 (fun lc v h => h.upd J v hJk) hcnt
    (fun i lc hi hP hE hJ => by
      obtain ⟨lc', hx, hP', hE'⟩ := hbody i hi lc (hP.cons hJ) hE
      exact ⟨lc', _, Or.inl rfl, hx, hP'.tail, hE', hP'.get (by simp)⟩) lc hP hE

theorem Good.outer {m ks} (J V n : Nat) (cntE elemE : Expr) (vV : Nat → Val) (rest : Stmt)
    (hn : n < 4294967296) (hJ4 : J ≠ 4) (hV4 : V ≠ 4) (hJV : J ≠ V)
    (hJk : ∀ p ∈ ks, p.1 ≠ J) (hVk : ∀ p ∈ ks, p.1 ≠ V)
    (hcnt : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (helem : ∀ lc i, Pin ks lc → lc J = some (.int IntTy.u32 i) → i < n →
      EvE Gen.prog ⟨lc, m, false⟩ elemE (vV i))
    (hrest : ∀ i, i < n → Good m ((V, vV i) :: (J, .int IntTy.u32 i) :: ks) rest) :
    Good m ks (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.loop (.ite (capCond J cntE) (.seq (.set V elemE) rest) .brk) (incJ J))) := by
  refine Good.outer0 J n cntE _ hn hJ4 hJk hcnt (fun i hi => ?_)
  intro lc hP hE
  have hJ := hP.get (k := J) (v := .int IntTy.u32 i) (by simp)
  have hset := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := V)
    (helem lc i hP.tail hJ hi)
  have hP1 : Pin ((V, vV i) :: (J, .int IntTy.u32 i) :: ks) (lc.upd V (vV i)) :=
    Pin.cons (by simp [Locals.upd]) (hP.upd V _ (by
      intro p hp; simp at hp; rcases hp with rfl | hp
      · exact hJV
      · exact hVk p hp))
  obtain ⟨lc', hx, hP', hE'⟩ := hrest i hi _ hP1 (hE.upd_ne _ _ _ hV4)
  exact ⟨lc', ExS.seq hset hx, hP'.tail, hE'⟩

/-- Like `Good`, but the statement may also end in `continue`. -/
def GoodK (m : Mem) (ks : List (Nat × Val)) (st : Stmt) : Prop :=
  ∀ lc, Pin ks lc → ErrsOk lc →
    ∃ lc' o, (o = Outcome.normal ∨ o = Outcome.cont) ∧
      ExS Gen.prog ⟨lc, m, false⟩ st o ⟨lc', m, false⟩ ∧ Pin ks lc' ∧ ErrsOk lc'

theorem Good.toK {m ks st} (h : Good m ks st) : GoodK m ks st := fun lc hP hE => by
  obtain ⟨lc', hx, h2⟩ := h lc hP hE
  exact ⟨lc', _, Or.inl rfl, hx, h2⟩

theorem GoodK.seq {m ks a b} (ha : Good m ks a) (hb : GoodK m ks b) : GoodK m ks (.seq a b) := by
  intro lc hP hE
  obtain ⟨lc1, h1, hP1, hE1⟩ := ha lc hP hE
  obtain ⟨lc2, o, ho, h2, h3⟩ := hb lc1 hP1 hE1
  exact ⟨lc2, o, ho, ExS.seq h1 h2, h3⟩

theorem GoodK.set {m ks} (j : Nat) (e : Expr) (v : Val) (rest : Stmt)
    (hj4 : j ≠ 4) (hjk : ∀ p ∈ ks, p.1 ≠ j)
    (he : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ e v)
    (hr : GoodK m ((j, v) :: ks) rest) : GoodK m ks (.seq (.set j e) rest) := by
  intro lc hP hE
  have hs := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := j) (he lc hP)
  obtain ⟨lc', o, ho, hx, hP', hE'⟩ := hr _ (Pin.cons (by simp [Locals.upd]) (hP.upd j v hjk))
    (hE.upd_ne _ _ _ hj4)
  exact ⟨lc', o, ho, ExS.seq hs hx, hP'.tail, hE'⟩

/-- `if (!p) continue; …` with a null `p`. -/
theorem GoodK.null_cont {m ks} (e : Expr) (b rest : Stmt)
    (he : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ e .null) :
    GoodK m ks (.seq (.ite (.un .lnot IntTy.i32 e) .cont b) rest) := fun lc hP hE =>
  ⟨lc, _, Or.inr rfl, ExS.seq_cont (ExS.ite (bc := true)
    (evLnotNullTrue lc m false e (he lc hP)) (by simp [truthy_boolVal]) ExS.cont), hP, hE⟩

theorem GoodK.outer0 {m ks} (J n : Nat) (cntE : Expr) (body : Stmt)
    (hn : n < 4294967296) (hJ4 : J ≠ 4) (hJk : ∀ p ∈ ks, p.1 ≠ J)
    (hcnt : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hbody : ∀ i, i < n → GoodK m ((J, .int IntTy.u32 i) :: ks) body) :
    Good m ks (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.loop (.ite (capCond J cntE) body .brk) (incJ J))) := by
  intro lc hP hE
  exact capLoop0 m J n cntE body (Pin ks) hn hJ4 (fun lc v h => h.upd J v hJk) hcnt
    (fun i lc hi hP hE hJ => by
      obtain ⟨lc', o, ho, hx, hP', hE'⟩ := hbody i hi lc (hP.cons hJ) hE
      exact ⟨lc', o, ho, hx, hP'.tail, hE', hP'.get (by simp)⟩) lc hP hE

def ks0 (cb cq mp mq : Nat) : List (Nat × Val) := [(0, .ptr cb cq), (1, .ptr mp mq)]

theorem prog62 : Gen.prog 62 = some Gen.tg3__idx_rep3 := rfl
theorem rep3_params : Gen.tg3__idx_rep3.params = List.range ([2, 0, 0].length + 7) := rfl
theorem prog63 : Gen.prog 63 = some Gen.tg3__idx_rep4 := rfl
theorem rep4_params : Gen.tg3__idx_rep4.params = List.range ([2, 0, 0, 0].length + 7) := rfl

/-! ### Nodes (loops 7, 8) -/

theorem vi_l8 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop8) := by
  have hmb := hL.spec.hmb
  have hN := hL.hNode
  have hm := hL.spec.hm
  rw [vi_loop8_eq, vi_loop7_eq]
  refine Good.outer 2 13 mo.nodes.length _ _ (fun i => .ptr hL.nbase.b (hL.nbase.o + i * 376)) _ hL.lNode
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 112 _ (h.get (by simp [ks0])) hm (by omega)
      hL.lNode hL.hcNode)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 104 _ 376 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.bNode (hL.hpNode (by omega)) hJ hN.hm (by have := hN.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hN.hbnd i hi
  have p13 : ∀ lc, Pin ((13, Val.ptr hL.nbase.b (hL.nbase.o + i * 376)) :: (2, .int IntTy.u32 i) ::
      ks0 cb cq mp mq) lc → lc 13 = some (.ptr hL.nbase.b (hL.nbase.o + i * 376)) :=
    fun lc h => h.get (by simp)
  have p1 : ∀ lc, Pin ((13, Val.ptr hL.nbase.b (hL.nbase.o + i * 376)) :: (2, .int IntTy.u32 i) ::
      ks0 cb cq mp mq) lc → lc 1 = some (.ptr mp mq) :=
    fun lc h => h.get (by simp [ks0])
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 13 _ _ 24 _ (p13 lc h) hN.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 96 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 13 _ _ 20 _ (p13 lc h) hN.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 160 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 13 _ _ 16 _ (p13 lc h) hN.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 192 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 13 _ _ 28 _ (p13 lc h) hN.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 224 mblk (p1 lc h) hm (by omega))) ?_
  have hcp := hN.hcptr i hi
  have hcc := hN.hccount i hi
  exact Good.cloop cb cq hc 61 18 _ _ _ [2, 14] prog61 (Or.inl rfl) rep2_params rep2_body 14
    (mo.nodes[i].children.length) _ _ _ (hN.hclen32 i hi) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0])
    (fun j hj hjK => by simp at hj; rcases hj with rfl | rfl
                        · exact ⟨.int IntTy.u32 i, by simp⟩
                        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 13 _ _ _ (p13 lc h) hN.hm 64 _ (by omega) (hN.hclen32 i hi)
      (hcc))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 14 k _ 4 _
      (evInnerArr m lc 13 _ _ 56 _ _ (p13 lc h) hN.hm (by omega) (hN.hcbase i hi)
        (hcp (by omega)))
      hK (hN.hcarr i hi).hm (by have := (hN.hcarr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 112 mblk (p1 lc h) hm (by omega))

/-! ## More building blocks -/

theorem evFieldE {m : Mem} {lc : Locals} {e : Expr} {b q : Nat} {blk : Block} (o : Nat)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b q)) (hm : m b = some blk)
    (hq : q + o ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field e o) (.ptr b (q + o)) :=
  EvE.field he (by simp [ptrAddN, hm, hq])

theorem evVarP {m : Mem} {lc : Locals} {k b q : Nat} (h : lc k = some (.ptr b q)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.var k) (.ptr b q) := EvE.var h

theorem ptrOk_of {m : Mem} {lc : Locals} {e : Expr} {b q : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b q)) (hm : m b = some blk)
    (hq : q + 4 ≤ blk.length) : PtrOk m lc e := ⟨b, q, blk, he, hm, hq⟩

theorem Good.set {m ks} (j : Nat) (e : Expr) (v : Val) (rest : Stmt)
    (hj4 : j ≠ 4) (hjk : ∀ p ∈ ks, p.1 ≠ j)
    (he : ∀ lc, Pin ks lc → EvE Gen.prog ⟨lc, m, false⟩ e v)
    (hr : Good m ((j, v) :: ks) rest) : Good m ks (.seq (.set j e) rest) := by
  intro lc hP hE
  have hs := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := j) (he lc hP)
  obtain ⟨lc', hx, hP', hE'⟩ := hr _ (Pin.cons (by simp [Locals.upd]) (hP.upd j v hjk))
    (hE.upd_ne _ _ _ hj4)
  exact ⟨lc', ExS.seq hs hx, hP'.tail, hE'⟩

theorem Good.ite_false {m ks} (c : Expr) (a b : Stmt)
    (hc : ∀ lc, Pin ks lc → ∃ v, EvE Gen.prog ⟨lc, m, false⟩ c v ∧ truthy v = .ok false)
    (hb : Good m ks b) : Good m ks (.ite c a b) := by
  intro lc hP hE
  obtain ⟨v, hv, ht⟩ := hc lc hP
  obtain ⟨lc', hx, hP', hE'⟩ := hb lc hP hE
  exact ⟨lc', ExS.ite (bc := false) hv ht hx, hP', hE'⟩

theorem lnot_ptr_false {m : Mem} {lc : Locals} {e : Expr} {b o : Nat}
    (h : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) :
    ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 e) v ∧ truthy v = .ok false :=
  ⟨_, evLnotPtrFalse lc m false e b o h, by simp [truthy_boolVal]⟩

theorem ld4_any {m : Mem} {lc : Locals} {e : Expr} {b q : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b q)) (hm : m b = some blk)
    (hq : q + 4 ≤ blk.length) :
    ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) e) (.int IntTy.i32 v) := by
  obtain ⟨v, -, h⟩ := evLoad4Any (s := ⟨lc, m, false⟩) IntTy.i32 rfl he hm hq
  exact ⟨v, h⟩

theorem vi_l20 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop20) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hNode
  rw [vi_loop20_eq, vi_loop19_eq]
  refine Good.outer 2 21 mo.nodes.length _ _ (fun i => .ptr hL.nbase.b (hL.nbase.o + i * 376)) _ hL.lNode
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 112 _ (h.get (by simp [ks0])) hm (by omega)
      hL.lNode hL.hcNode)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 104 _ 376 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.bNode (hL.hpNode (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  have pV : ∀ lc, Pin (((21 : Nat), Val.ptr hL.nbase.b (hL.nbase.o + i * 376)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 21 = some (.ptr hL.nbase.b (hL.nbase.o + i * 376)) :=
    fun lc h => h.get (by simp)
  have p1 : ∀ lc, Pin (((21 : Nat), Val.ptr hL.nbase.b (hL.nbase.o + i * 376)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
  have x2 : ∀ j ∈ [2], ∃ v, (j, v) ∈ (((21 : Nat), Val.ptr hL.nbase.b (hL.nbase.o + i * 376)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) :=
    fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 32 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 240 mblk (p1 lc h) hm (by omega))) ?_
  exact Good.cloop cb cq hc 61 18 _ _ _ [2, 22] prog61 (Or.inl rfl) rep2_params rep2_body 22
    _ _ _ _ (hX.hllen32 i hi) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0])
    (fun j hj hjK => by simp at hj; rcases hj with rfl | rfl
                        · exact ⟨.int IntTy.u32 i, by simp⟩
                        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 21 _ _ _ (pV lc h) hX.hm 48 _ (by omega) (hX.hllen32 i hi)
      (hX.hlcount i hi))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 22 k _ 4 _
      (evInnerArr m lc 21 _ _ 40 _ _ (pV lc h) hX.hm (by omega) (hX.hlbase i hi)
        (hX.hlptr i hi (by omega)))
      hK (hX.hlarr i hi).hm (by have := (hX.hlarr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 112 mblk (p1 lc h) hm (by omega))

theorem vi_l22 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop22) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hMatIdx
  rw [vi_loop22_eq, vi_loop21_eq]
  refine Good.outer 2 23 mo.materials.length _ _ (fun i => .ptr hL.spec.matbase.b (hL.spec.matbase.o + i * 696)) _ hL.spec.hmatlen
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 80 _ (h.get (by simp [ks0])) hm (by omega)
      hL.spec.hmatlen hL.spec.hmatcount)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 72 _ 696 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.spec.hmatbase (hL.spec.hmatptr (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  have pV : ∀ lc, Pin (((23 : Nat), Val.ptr hL.spec.matbase.b (hL.spec.matbase.o + i * 696)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 23 = some (.ptr hL.spec.matbase.b (hL.spec.matbase.o + i * 696)) :=
    fun lc h => h.get (by simp)
  have p1 : ∀ lc, Pin (((23 : Nat), Val.ptr hL.spec.matbase.b (hL.spec.matbase.o + i * 696)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
  have x2 : ∀ j ∈ [2], ∃ v, (j, v) ∈ (((23 : Nat), Val.ptr hL.spec.matbase.b (hL.spec.matbase.o + i * 696)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) :=
    fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 32 (evFieldE 88 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 128 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 128 (evFieldE 88 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 128 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 368 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 128 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 456 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 128 mblk (p1 lc h) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) x2
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 544 (evVarP (pV lc h)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 128 mblk (p1 lc h) hm (by omega))) ?_
  exact Good.cloop cb cq hc 61 18 _ _ _ [2, 24] prog61 (Or.inl rfl) rep2_params rep2_body 24
    _ _ _ _ (hX.hllen32 i hi) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0])
    (fun j hj hjK => by simp at hj; rcases hj with rfl | rfl
                        · exact ⟨.int IntTy.u32 i, by simp⟩
                        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 23 _ _ _ (pV lc h) hX.hm 80 _ (by omega) (hX.hllen32 i hi)
      (hX.hlcount i hi))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 24 k _ 4 _
      (evInnerArr m lc 23 _ _ 72 _ _ (pV lc h) hX.hm (by omega) (hX.hlbase i hi)
        (hX.hlptr i hi (by omega)))
      hK (hX.hlarr i hi).hm (by have := (hX.hlarr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 80 mblk (p1 lc h) hm (by omega))

theorem vi_l18 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop18) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hScene
  rw [vi_loop18_eq, vi_loop16_eq, vi_loop17_eq]
  refine Good.outer 2 19 mo.scenes.length _ _ (fun i => .ptr hL.scbase.b (hL.scbase.o + i * 120)) _ hL.lScene
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 208 _ (h.get (by simp [ks0])) hm (by omega)
      hL.lScene hL.hcScene)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 200 _ 120 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.bScene (hL.hpScene (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  have pV : ∀ lc, Pin (((19 : Nat), Val.ptr hL.scbase.b (hL.scbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 19 = some (.ptr hL.scbase.b (hL.scbase.o + i * 120)) :=
    fun lc h => h.get (by simp)
  have p1 : ∀ lc, Pin (((19 : Nat), Val.ptr hL.scbase.b (hL.scbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
  have x2 : ∀ j ∈ [2], ∃ v, (j, v) ∈ (((19 : Nat), Val.ptr hL.scbase.b (hL.scbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) :=
    fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩
  refine Good.seq (Good.cloop cb cq hc 61 18 _ _ _ [2, 20] prog61 (Or.inl rfl) rep2_params rep2_body 20
    _ _ _ _ (hX.hnlen32 i hi) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0])
    (fun j hj hjK => by simp at hj; rcases hj with rfl | rfl
                        · exact ⟨.int IntTy.u32 i, by simp⟩
                        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 19 _ _ _ (pV lc h) hX.hm 24 _ (by omega) (hX.hnlen32 i hi)
      (hX.hncount i hi))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 20 k _ 4 _
      (evInnerArr m lc 19 _ _ 16 _ _ (pV lc h) hX.hm (by omega) (hX.hnbase i hi)
        (hX.hnptr i hi (by omega)))
      hK (hX.hnarr i hi).hm (by have := (hX.hnarr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 112 mblk (p1 lc h) hm (by omega))) ?_
  exact Good.cloop cb cq hc 61 18 _ _ _ [2, 20] prog61 (Or.inl rfl) rep2_params rep2_body 20
    _ _ _ _ (hX.helen32 i hi) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0])
    (fun j hj hjK => by simp at hj; rcases hj with rfl | rfl
                        · exact ⟨.int IntTy.u32 i, by simp⟩
                        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 19 _ _ _ (pV lc h) hX.hm 40 _ (by omega) (hX.helen32 i hi)
      (hX.hecount i hi))
    (fun lc k h hK hk => ptrOk_elem0 m lc _ 20 k _ 4 _
      (evInnerArr m lc 19 _ _ 32 _ _ (pV lc h) hX.hm (by omega) (hX.hebase i hi)
        (hX.heptr i hi (by omega)))
      hK (hX.hearr i hi).hm (by have := (hX.hearr i hi).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 240 mblk (p1 lc h) hm (by omega))

theorem vi_l15 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop15) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hAnimIdx
  rw [vi_loop15_eq, vi_loop13_eq, vi_loop14_eq]
  refine Good.outer 2 17 mo.animations.length _ _ (fun i => .ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) _ hL.spec.hanlen
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 32 _ (h.get (by simp [ks0])) hm (by omega)
      hL.spec.hanlen hL.spec.hancount)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 24 _ 120 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.spec.hanbase (hL.spec.hanptr (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  have pV : ∀ lc, Pin (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 17 = some (.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :=
    fun lc h => h.get (by simp)
  have p1 : ∀ lc, Pin (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
  have x2 : ∀ j ∈ [2], ∃ v, (j, v) ∈ (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq) :=
    fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩
  refine Good.seq ?_ ?_
  · refine Good.outer0 18 _ _ _ (hX.hchlen32 i hi) (by decide) (by simp [ks0])
      (fun lc h => evFieldU32 lc m false 17 _ _ _ (pV lc h) hX.hm 24 _ (by omega) (hX.hchlen32 i hi)
        (hX.hchcount i hi))
      (fun k hk => ?_)
    have pK : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 18 = some (.int IntTy.u32 k) := fun lc h => h.get (by simp)
    have pV' : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 17 = some (.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :=
      fun lc h => h.get (by simp)
    have p1' : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
    have xk : ∀ j ∈ [2, 18], ∃ v, (j, v) ∈ (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) := fun j hj => by
      simp at hj; rcases hj with rfl | rfl
      · exact ⟨.int IntTy.u32 i, by simp⟩
      · exact ⟨.int IntTy.u32 k, by simp⟩
    have hbk := (hX.hchS i hi).hbnd k (by simpa using hk)
    have hbk2 := (hX.hchT i hi).hbnd k (by simpa using hk)
    have hArr : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc →
        EvE Gen.prog ⟨lc, m, false⟩ (.index (.load .ptr (.field (.var 17) 16)) (.var 18) 176)
          (.ptr (hL.spec.cbase i).b ((hL.spec.cbase i).o + k * 176)) := fun lc h =>
      evIndexPtrVar lc m false 18 _ _ k _ _ 176
        (evInnerArr m lc 17 _ _ 16 _ _ (pV' lc h) hX.hm (by omega) (hX.hchbase i hi)
          (hX.hchptr i hi (by omega)))
        (pK lc h) (by omega) ((hX.hchS i hi).hm)
    refine Good.seq (Good.check cb cq hc 61 18 _ _ _ _ _ [2, 18] prog61 (Or.inl rfl) rep2_params rep2_body
        (by simp [ks0]) (by simp [ks0]) xk
        (fun lc h => ptrOk_of (evFieldE 0 (hArr lc h) ((hX.hchS i hi).hm) (by omega)) ((hX.hchS i hi).hm)
          (by have := (hX.hchS i hi).hbnd k (by simpa using hk); omega))
        (fun lc h => ptrOk_field_var m lc 17 _ _ 40 _ (pV' lc h) hX.hm (by omega))) ?_
    exact Good.check cb cq hc 61 19 _ _ _ _ _ [2, 18] prog61 (Or.inr rfl) rep2_params rep2_body
        (by simp [ks0]) (by simp [ks0]) xk
        (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 8 (hArr lc h) ((hX.hchS i hi).hm) (by omega)) ((hX.hchS i hi).hm) (by omega)) ((hX.hchS i hi).hm)
          (by have := (hX.hchT i hi).hbnd k (by simpa using hk); omega))
        (fun lc h => ptrOk_field_var m lc 1 mp mq 112 mblk (p1' lc h) hm (by omega))
  · refine Good.outer0 18 _ _ _ (hX.hsamlen32 i hi) (by decide) (by simp [ks0])
      (fun lc h => evFieldU32 lc m false 17 _ _ _ (pV lc h) hX.hm 40 _ (by omega) (hX.hsamlen32 i hi)
        (hX.hsamcount i hi))
      (fun k hk => ?_)
    have pK : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 18 = some (.int IntTy.u32 k) := fun lc h => h.get (by simp)
    have pV' : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 17 = some (.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :=
      fun lc h => h.get (by simp)
    have p1' : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc → lc 1 = some (.ptr mp mq) := fun lc h => h.get (by simp [ks0])
    have xk : ∀ j ∈ [2, 18], ∃ v, (j, v) ∈ (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) := fun j hj => by
      simp at hj; rcases hj with rfl | rfl
      · exact ⟨.int IntTy.u32 i, by simp⟩
      · exact ⟨.int IntTy.u32 k, by simp⟩
    have hbk := (hX.hsamIn i hi).hbnd k (by simpa using hk)
    have hbk2 := (hX.hsamOut i hi).hbnd k (by simpa using hk)
    have hArr : ∀ lc, Pin (((18 : Nat), Val.int IntTy.u32 k) :: (((17 : Nat), Val.ptr hL.spec.anbase.b (hL.spec.anbase.o + i * 120)) :: ((2 : Nat), Val.int IntTy.u32 i) :: ks0 cb cq mp mq)) lc →
        EvE Gen.prog ⟨lc, m, false⟩ (.index (.load .ptr (.field (.var 17) 32)) (.var 18) 96)
          (.ptr (hL.spec.sbase i).b ((hL.spec.sbase i).o + k * 96)) := fun lc h =>
      evIndexPtrVar lc m false 18 _ _ k _ _ 96
        (evInnerArr m lc 17 _ _ 32 _ _ (pV' lc h) hX.hm (by omega) (hX.hsambase i hi)
          (hX.hsamptr i hi (by omega)))
        (pK lc h) (by omega) ((hX.hsamIn i hi).hm)
    refine Good.seq (Good.check cb cq hc 61 18 _ _ _ _ _ [2, 18] prog61 (Or.inl rfl) rep2_params rep2_body
        (by simp [ks0]) (by simp [ks0]) xk
        (fun lc h => ptrOk_of (evFieldE 0 (hArr lc h) ((hX.hsamIn i hi).hm) (by omega)) ((hX.hsamIn i hi).hm)
          (by have := (hX.hsamIn i hi).hbnd k (by simpa using hk); omega))
        (fun lc h => ptrOk_field_var m lc 1 mp mq 16 mblk (p1' lc h) hm (by omega))) ?_
    exact Good.check cb cq hc 61 18 _ _ _ _ _ [2, 18] prog61 (Or.inl rfl) rep2_params rep2_body
        (by simp [ks0]) (by simp [ks0]) xk
        (fun lc h => ptrOk_of (evFieldE 4 (hArr lc h) ((hX.hsamIn i hi).hm) (by omega)) ((hX.hsamIn i hi).hm)
          (by have := (hX.hsamOut i hi).hbnd k (by simpa using hk); omega))
        (fun lc h => ptrOk_field_var m lc 1 mp mq 16 mblk (p1' lc h) hm (by omega))

theorem vi_l1 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop1) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hAccR
  rw [vi_loop1_eq]
  refine Good.outer 2 5 mo.accessors.length _ _ (fun i => .ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) _
    hL.spec.hacclen (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 16 _ (h.get (by simp [ks0])) hm (by omega)
      hL.spec.hacclen hL.spec.hacccount)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 8 _ 416 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.spec.haccbase (hL.spec.haccptr (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  refine Good.seq (Good.check cb cq hc 60 19 _ _ _ _ _ [2] prog60 (Or.inr rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_of (evFieldE 16 (evVarP (h.get (k := 5) (v := Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) (by simp [ks0]))) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 64 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega))) ?_
  refine Good.ite (fun lc h _ => ld4_any (evFieldE 4 (evFieldE 88 (evVarP (h.get (k := 5) (v := Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) (by simp [ks0]))) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega)) ?_ Good.skip
  exact Good.seq (Good.check cb cq hc 60 18 _ _ _ _ _ [2] prog60 (Or.inl rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_of (evFieldE 8 (evFieldE 8 (evFieldE 88 (evVarP (h.get (k := 5) (v := Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) (by simp [ks0]))) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 64 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega)))
    (Good.check cb cq hc 60 18 _ _ _ _ _ [2] prog60 (Or.inl rfl) rep1_params rep1_body
      (by simp [ks0]) (by simp [ks0]) (fun j hj => by simp at hj; subst hj; exact ⟨.int IntTy.u32 i, by simp⟩)
      (fun lc h => ptrOk_of (evFieldE 0 (evFieldE 96 (evFieldE 88 (evVarP (h.get (k := 5) (v := Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) (by simp [ks0]))) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega)) hX.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 64 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega)))

theorem vi_l6 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop6) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hX := hL.hMeshIdx
  rw [vi_loop6_eq, vi_loop5_eq, vi_loop2_eq, vi_loop4_eq, vi_loop3_eq]
  refine Good.outer 2 6 mo.meshes.length _ _ (fun i => .ptr hL.spec.meshbase.b (hL.spec.meshbase.o + i * 120)) _
    hL.spec.hmeshlen (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evModelCount m lc mp mq mblk 96 _ (h.get (by simp [ks0])) hm (by omega)
      hL.spec.hmeshlen hL.spec.hmeshcount)
    (fun lc i h hJ hi => evElemPtr m lc mp mq mblk 88 _ 120 i _ 2 (h.get (by simp [ks0])) hm
      (by omega) hL.spec.hmeshbase (hL.spec.hmeshptr (by omega)) hJ hX.hm (by have := hX.hbnd i hi; omega))
    (fun i hi => ?_)
  have hb := hX.hbnd i hi
  have hPR := hX.hprims i hi
  refine Good.outer 3 7 (mo.meshes[i].primitives.length) _ _
    (fun j => .ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) _ (hX.hlen32 i hi)
    (by decide) (by decide) (by decide) (by simp [ks0]) (by simp [ks0])
    (fun lc h => evFieldU32 lc m false 6 _ _ _ (h.get (k := 6) (v := Val.ptr hL.spec.meshbase.b (hL.spec.meshbase.o + i * 120)) (by simp [ks0])) hX.hm 24 _ (by omega) (hX.hlen32 i hi)
      (hX.hcount i hi))
    (fun lc j h hJ hj => evIndexPtrVar lc m false 3 _ _ j _ _ 120
      (evInnerArr m lc 6 _ _ 16 _ _ (h.get (k := 6) (v := Val.ptr hL.spec.meshbase.b (hL.spec.meshbase.o + i * 120)) (by simp [ks0])) hX.hm (by omega) (hX.hpbase i hi)
        (hX.hptr i hi (by omega)))
      hJ (by have := hPR.hbnd j hj; omega) hPR.hm)
    (fun j hj => ?_)
  have hbj := hPR.hbnd j hj
  refine Good.seq (Good.check cb cq hc 61 19 _ _ _ _ _ [2, 3] prog61 (Or.inr rfl) rep2_params rep2_body
      (by simp [ks0]) (by simp [ks0]) (fun j' hj' => by
        simp at hj'; rcases hj' with rfl | rfl
        · exact ⟨Val.int IntTy.u32 i, by simp⟩
        · exact ⟨Val.int IntTy.u32 j, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 7 _ _ 16 _ (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])) hPR.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 16 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega))) ?_
  refine Good.seq (Good.check cb cq hc 61 19 _ _ _ _ _ [2, 3] prog61 (Or.inr rfl) rep2_params rep2_body
      (by simp [ks0]) (by simp [ks0]) (fun j' hj' => by
        simp at hj'; rcases hj' with rfl | rfl
        · exact ⟨Val.int IntTy.u32 i, by simp⟩
        · exact ⟨Val.int IntTy.u32 j, by simp⟩)
      (fun lc h => ptrOk_field_var m lc 7 _ _ 12 _ (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])) hPR.hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 80 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega))) ?_
  -- attributes (loop 2)
  refine Good.seq (Good.cloop cb cq hc 62 18 _ _ _ [2, 3, 8] prog62 (Or.inl rfl) rep3_params rep3_body 8
    _ _ _ _ (hPR.hattrLen32 j hj) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0]) (fun j' hj' hjK => by
        simp at hj'; rcases hj' with rfl | rfl | rfl
        · exact ⟨Val.int IntTy.u32 i, by simp⟩
        · exact ⟨Val.int IntTy.u32 j, by simp⟩
        · exact absurd rfl hjK)
    (fun lc h => evFieldU32 lc m false 7 _ _ _ (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])) hPR.hm 8 _ (by omega) (hPR.hattrLen32 j hj)
      (hPR.hattrCount j hj))
    (fun lc k h hK hk => ptrOk_elem m lc _ 8 k _ 24 16 _
      (evInnerArr m lc 7 _ _ 0 _ _ (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])) hPR.hm (by omega) (hPR.habase j hj)
        (hPR.hattrptr j hj (by omega)))
      hK (hPR.hattrs j hj).hm (by have := (hPR.hattrs j hj).hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 16 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega))) ?_
  -- targets (loops 4, 3)
  refine GoodK.outer0 9 _ _ _ (hPR.htcnt32 j hj) (by decide) (by simp [ks0])
    (fun lc h => evFieldU32 lc m false 7 _ _ _ (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])) hPR.hm 40 _ (by omega) (hPR.htcnt32 j hj)
      (hPR.htcount j hj))
    (fun t ht => ?_)
  have hTP : ∀ lc, lc 7 = some (Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) →
      EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 7) 24)) (.ptr (hL.meshTbase i j).b (hL.meshTbase i j).o) :=
    fun lc h7 => evInnerArr m lc 7 _ _ 24 _ _ h7 hPR.hm (by omega) (hPR.htbase j hj)
      (hPR.htptr j hj (by omega))
  have hCP : ∀ lc, lc 7 = some (Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) →
      EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 7) 32)) (.ptr (hL.meshCbase i j).b (hL.meshCbase i j).o) :=
    fun lc h7 => evInnerArr m lc 7 _ _ 32 _ _ h7 hPR.hm (by omega) (hPR.hcbase j hj)
      (hPR.hcptr j hj (by omega))
  refine GoodK.seq (Good.ite_false _ _ _ (fun lc h => lnot_ptr_false (hTP lc (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0])))) Good.skip) ?_
  rcases hPR.hslot j hj t ht with ⟨hnull, -⟩ | ⟨hnn, htpb, hTA⟩
  · refine GoodK.set 12 _ Val.null _ (by decide) (by simp [ks0])
      (fun lc h => evLoadPtrIndexNull lc m false _ _ _ 8 t 9 _ (hTP lc (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0]))) (h.get (k := 9) (v := Val.int IntTy.u32 t) (by simp [ks0]))
        (hPR.htblk j hj) (hPR.htbnd j hj t ht) hnull) ?_
    exact GoodK.null_cont _ _ _ (fun lc h => EvE.var (h.get (k := 12) (v := Val.null) (by simp)))
  refine Good.toK ?_
  refine Good.set 12 _ (Val.ptr (hL.meshTpbase i j t).b (hL.meshTpbase i j t).o) _ (by decide) (by simp [ks0])
    (fun lc h => evLoadPtrIndex lc m false _ _ _ 8 t 9 _ _ (hTP lc (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0]))) (h.get (k := 9) (v := Val.int IntTy.u32 t) (by simp [ks0]))
      (hPR.htblk j hj) (by have := hPR.htbnd j hj t ht; omega) htpb
      hnn) ?_
  refine Good.seq (Good.ite_false _ _ _
    (fun lc h => lnot_ptr_false (evVarP (h.get (k := 12) (v := Val.ptr (hL.meshTpbase i j t).b (hL.meshTpbase i j t).o) (by simp [ks0])))) Good.skip) ?_
  have hcnts := hPR.hcounts j hj
  have hci : t < ((PrimTargetValues (mo.meshes[i].primitives[j]'hj)).map List.length).length := by
    simpa using ht
  refine Good.set 11 _ (Val.int IntTy.u32 ((PrimTargetValues (mo.meshes[i].primitives[j]'hj))[t]'ht).length)
    _ (by decide) (by simp [ks0])
    (fun lc h => EvE.cond (bc := true) (hCP lc (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0]))) (by simp [truthy]) (by
      simp only [ite_true]
      have hidx := evIndexPtrVar lc m false 9 _ _ t _ _ 4 (hCP lc (h.get (k := 7) (v := Val.ptr (hL.spec.pbase i).b ((hL.spec.pbase i).o + j * 120)) (by simp [ks0]))) (h.get (k := 9) (v := Val.int IntTy.u32 t) (by simp [ks0]))
        (by have := hcnts.hbnd t hci; omega) (hPR.hcblk j hj)
      have hv := hcnts.hval t hci
      exact evLoadIntAt lc m false _ _ _ _ IntTy.u32 4 _ hidx rfl (hPR.hcblk j hj)
        (by have := hcnts.hbnd t hci; omega) (hPR.hlen32 j hj t ht) (by simpa using hv))) ?_
  exact Good.cloop cb cq hc 63 18 _ _ _ [2, 3, 9, 10] prog63 (Or.inl rfl) rep4_params rep4_body 10
    _ _ _ _ (hPR.hlen32 j hj t ht) (by decide) (by decide)
    (by simp [ks0]) (by simp [ks0]) (by simp [ks0]) (fun j' hj' hjK => by
        simp at hj'; rcases hj' with rfl | rfl | rfl | rfl
        · exact ⟨Val.int IntTy.u32 i, by simp⟩
        · exact ⟨Val.int IntTy.u32 j, by simp⟩
        · exact ⟨Val.int IntTy.u32 t, by simp⟩
        · exact absurd rfl hjK)
    (fun lc h => EvE.var (h.get (k := 11) (v := Val.int IntTy.u32 ((PrimTargetValues (mo.meshes[i].primitives[j]'hj))[t]'ht).length) (by simp [ks0])))
    (fun lc k h hK hk => ptrOk_elem m lc _ 10 k _ 24 16 _ (evVarP (h.get (k := 12) (v := Val.ptr (hL.meshTpbase i j t).b (hL.meshTpbase i j t).o) (by simp [ks0]))) hK hTA.hm
      (by have := hTA.hbnd k hk; omega))
    (fun lc k h hK hk => ptrOk_field_var m lc 1 mp mq 16 mblk (h.get (k := 1) (v := Val.ptr mp mq) (by simp [ks0])) hm (by omega))

/-! ## The whole pass -/

theorem vi_body_eq : Gen.tg3__validate_indices.body =
    (.seq (.set 4 (.const (.int IntTy.i32 0))) (.seq (.ite (.bin .ne (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 292)) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))) (chk 59 19 (.load (.int IntTy.i32) (.field (.var 1) 292)) (.load (.int IntTy.u32) (.field (.var 1) 208)) 1360 1367 []) .skip) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop0) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop1) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop6) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop8) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop9) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop10) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop12) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop15) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop18) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop20) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop22) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop23) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop24) (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_indices_loop25) (.seq (.ite (.un .lnot IntTy.i32 (.call 23 [(.var 1)])) (.seq (.ite (.bin .eq (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0))) (.sink [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 31))), (.const (.ptr 4096 3351)), (.const .null), (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .skip) (.ret (some (.const (.int IntTy.i32 0))))) .skip) (.ret (some (.bin .eq (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))))))))))))))))))))) := rfl

theorem Good.of_top {m cb cq mp mq} {st : Stmt}
    (h : ∀ lc, Top cb cq mp mq lc → ErrsOk lc →
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc', m, false⟩ ∧ Top cb cq mp mq lc' ∧ ErrsOk lc') :
    Good m (ks0 cb cq mp mq) st := by
  intro lc hP hE
  obtain ⟨lc', hx, hT, hE'⟩ := h lc ⟨hP.get (by simp [ks0]), hP.get (by simp [ks0])⟩ hE
  exact ⟨lc', hx, fun p hp => by
    simp [ks0] at hp; rcases hp with rfl | rfl
    · exact hT.1
    · exact hT.2, hE'⟩

/-- Statements that always return a value. -/
def GoodR (m : Mem) (ks : List (Nat × Val)) (st : Stmt) : Prop :=
  ∀ lc, Pin ks lc → ErrsOk lc →
    ∃ v lc', ExS Gen.prog ⟨lc, m, false⟩ st (.ret (some v)) ⟨lc', m, false⟩

theorem GoodR.seq {m ks a b} (ha : Good m ks a) (hb : GoodR m ks b) : GoodR m ks (.seq a b) := by
  intro lc hP hE
  obtain ⟨lc1, h1, hP1, hE1⟩ := ha lc hP hE
  obtain ⟨v, lc2, h2⟩ := hb lc1 hP1 hE1
  exact ⟨v, lc2, ExS.seq h1 h2⟩

theorem truthy_boolVal_ex (b : Bool) : ∃ v, boolVal b = .int IntTy.i32 v := by
  cases b <;> exact ⟨_, rfl⟩

theorem vi_tail (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    GoodR m (ks0 cb cq mp mq)
      (.seq (.ite (.un .lnot IntTy.i32 (.call 23 [(.var 1)]))
        (.seq (.ite (.bin .eq (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
          (.sink [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
            (.cast IntTy.u32 (.const (.int IntTy.i32 31))), (.const (.ptr 4096 3351)), (.const .null),
            (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .skip)
          (.ret (some (.const (.int IntTy.i32 0))))) .skip)
        (.ret (some (.bin .eq (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))))) := by
  intro lc hP hE
  have h0 : lc 0 = some (.ptr cb cq) := hP.get (by simp [ks0])
  have h1 : lc 1 = some (.ptr mp mq) := hP.get (by simp [ks0])
  obtain ⟨e, he, h4⟩ := hE
  -- `tg3__indices_ok(m)` with the model in local 1
  have hcall0 := indices_ok_call (fun _ => some (.ptr mp mq)) m false mp mq mblk mo rfl hL
  have hcall : EvE Gen.prog ⟨lc, m, false⟩ (.call 23 [.var 1])
      (.int IntTy.i32 (flagNat (Validate.indicesOk mo))) :=
    EvE.call1_congr hcall0 (fun n => by cases n <;> simp [evalExpr, h1]) rfl
  have hlnot := evLnotBool lc m false _ (Validate.indicesOk mo)
    (show EvE Gen.prog ⟨lc, m, false⟩ (.call 23 [.var 1]) (boolVal (Validate.indicesOk mo)) from hcall)
  have heq := EvE.bin (EvE.var (i := 4) h4 (p := Gen.prog) (s := ⟨lc, m, false⟩))
    (EvE.const (.int IntTy.i32 0)) (evalBin_eq_i32_zero e (by omega))
  have hret := ExS.ret heq
  cases hok : Validate.indicesOk mo
  · -- verdict failed: maybe push the summary, then return 0
    rw [hok] at hlnot
    have hsink : ∃ s', ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.bin .eq (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
          (.sink [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
            (.cast IntTy.u32 (.const (.int IntTy.i32 31))), (.const (.ptr 4096 3351)), (.const .null),
            (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .skip) .normal s' ∧
          s' = ⟨lc, m, false⟩ := by
      by_cases hz : e = 0
      · obtain ⟨va, ha, hae⟩ := hc.errE (rr := false) (lc := lc) h0
        have hneg := EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
          (p := Gen.prog) (s := ⟨lc, m, false⟩)
        have hc64 : evalCast ⟨64, true⟩ (.int IntTy.i32 4294967295) =
            .ok (.int ⟨64, true⟩ 18446744073709551615) := by
          simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.inRange,
            IntTy.minVal, IntTy.maxVal]
        have c2 : evalCast IntTy.u32 (.int IntTy.i32 2) = .ok (.int IntTy.u32 2) := by
          simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
        have c31 : evalCast IntTy.u32 (.int IntTy.i32 31) = .ok (.int IntTy.u32 31) := by
          simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
        have hargs := EvArgs.cons ha (EvArgs.cons (EvE.cast (EvE.const _) c2)
          (EvArgs.cons (EvE.cast (EvE.const _) c31)
          (EvArgs.cons (EvE.const (.ptr 4096 3351)) (EvArgs.cons (EvE.const .null)
          (EvArgs.cons (EvE.cast hneg hc64) EvArgs.nil)))))
        exact ⟨_, ExS.ite (bc := true) heq (by simp [hz, truthy_boolVal])
          (ExS.sink hargs rfl (hargs.sinkOk ⟨rfl, rfl⟩ ha hae)), rfl⟩
      · exact ⟨_, ExS.ite (bc := false) heq (by simp [hz, truthy_boolVal]) ExS.skip, rfl⟩
    obtain ⟨s', hs, rfl⟩ := hsink
    exact ⟨_, lc, ExS.seq_ret (ExS.ite (bc := true) hlnot (by simp [truthy_boolVal])
      (ExS.seq hs (ExS.ret (EvE.const _))))⟩
  · rw [hok] at hlnot
    exact ⟨_, lc, ExS.seq (ExS.ite (bc := false) hlnot (by simp [truthy_boolVal]) ExS.skip) hret⟩

theorem vi_default (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    Good m (ks0 cb cq mp mq)
      (.ite (.bin .ne (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 292))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (chk 59 19 (.load (.int IntTy.i32) (.field (.var 1) 292))
          (.load (.int IntTy.u32) (.field (.var 1) 208)) 1360 1367 []) .skip) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  refine Good.ite (fun lc h _ => ?_) ?_ Good.skip
  · have h1 : lc 1 = some (.ptr mp mq) := h.get (by simp [ks0])
    obtain ⟨v, hv, hE⟩ := evLoad4Any (s := ⟨lc, m, false⟩) IntTy.i32 rfl
      (evFieldPtr lc m false 1 mp mq mblk h1 hm 292 (by omega)) hm (by omega)
    have hneg := EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
      (p := Gen.prog) (s := ⟨lc, m, false⟩)
    obtain ⟨w, hw⟩ := truthy_boolVal_ex (decide (IntTy.toInt IntTy.i32 v ≠ IntTy.toInt IntTy.i32 4294967295))
    exact ⟨w, by rw [← hw]; exact EvE.bin hE hneg (evalBin_ne_i32_gen v _ hv (by decide))⟩
  · exact Good.check cb cq hc 59 19 _ _ _ _ _ [] rfl (Or.inr rfl) rfl rep0_body
      (by simp [ks0]) (by simp [ks0]) (by simp)
      (fun lc h => ptrOk_field_var m lc 1 mp mq 292 mblk (h.get (by simp [ks0])) hm (by omega))
      (fun lc h => ptrOk_field_var m lc 1 mp mq 208 mblk (h.get (by simp [ks0])) hm (by omega))

/-- **`tg3__validate_indices` is safe.**  For a laid-out model and a context,
    the reporting pass terminates without UB, returns a value, and leaves
    memory unchanged (its diagnostics go to the sink). -/
theorem validate_indices_correct (lc : Locals) (m : Mem) (cb cq mp mq : Nat) (mblk : Block)
    (mo : Model) (h0 : lc 0 = some (.ptr cb cq)) (h1 : lc 1 = some (.ptr mp mq))
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    ∃ v lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__validate_indices.body (.ret (some v))
      ⟨lc', m, false⟩ := by
  have hs := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 4)
    (EvE.const (.int IntTy.i32 0))
  let lc1 := lc.upd 4 (.int IntTy.i32 0)
  have hP : Pin (ks0 cb cq mp mq) lc1 := fun p hp => by
    simp [ks0] at hp; rcases hp with rfl | rfl <;> simp [lc1, Locals.upd, h0, h1]
  have hE : ErrsOk lc1 := ⟨0, by decide, by simp [lc1, Locals.upd]⟩
  have G : GoodR m (ks0 cb cq mp mq) (match Gen.tg3__validate_indices.body with
      | .seq _ r => r | st => st) := by
    rw [vi_body_eq]
    exact GoodR.seq (vi_default m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (Good.of_top (vi_l0 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (vi_l1 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (vi_l6 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (vi_l8 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (Good.of_top (vi_l9 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (Good.of_top (vi_l10 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (Good.of_top (vi_l12 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (vi_l15 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (vi_l18 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (vi_l20 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (vi_l22 m cb cq mp mq mblk mo hc hL)
      (GoodR.seq (Good.of_top (vi_l23 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (Good.of_top (vi_l24 m cb cq mp mq mblk mo hc hL))
      (GoodR.seq (Good.of_top (vi_l25 m cb cq mp mq mblk mo hc hL))
        (vi_tail m cb cq mp mq mblk mo hc hL)))))))))))))))
  obtain ⟨v, lc', hx⟩ := G lc1 hP hE
  rw [vi_body_eq] at hx ⊢
  exact ⟨v, lc', ExS.seq hs hx⟩

theorem ExS.call_ret {p : Prog} {s : State} {f args vs fn v s'} (hargs : EvArgs p s args vs)
    (hf : p f = some fn) (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body (.ret v) s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  refine ⟨max K1 K2 + 2, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e2 := h2 n (by omega)
  simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true, e2]
  cases v <;> rfl

theorem validate_indices_call (lc : Locals) (m : Mem) (args : List Expr) (cb cq mp mq : Nat)
    (mblk : Block) (mo : Model)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb cq, .ptr mp mq])
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 64 args) .normal ⟨lc, m, false⟩ := by
  obtain ⟨v, lc', hb⟩ := validate_indices_correct (frameLocals [0, 1] [.ptr cb cq, .ptr mp mq]) m
    cb cq mp mq mblk mo rfl rfl hc hL
  exact ExS.call_ret (fn := Gen.tg3__validate_indices) hargs rfl rfl hb

end GlTF.C.Proofs
