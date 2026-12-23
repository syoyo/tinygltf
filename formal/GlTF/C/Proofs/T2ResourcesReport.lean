/-
  T2 reporting: the range reporting pass `tg3__validate_resources` and its
  helper `tg3__rep_range`.

  The pass reuses the verified range predicates of `tg3__ranges_ok`; its
  diagnostics go to the sink and its result is discarded by
  `tg3__validate_model`.  Proven here: for a laid-out model and a context,
  the pass terminates without UB and leaves memory unchanged.
-/
import GlTF.C.Proofs.T2IndicesReport
import GlTF.C.Proofs.T3

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Typed values -/

/-- `e` evaluates to some normalized integer of type `t`. -/
def EvI (m : Mem) (lc : Locals) (e : Expr) (t : IntTy) : Prop :=
  ∃ n, n < 2 ^ t.width ∧ EvE Gen.prog ⟨lc, m, false⟩ e (.int t n)

def IntV (t : IntTy) (v : Val) : Prop := ∃ n, n < 2 ^ t.width ∧ v = .int t n

theorem EvI.var {m lc t} {k : Nat} {v : Val} (h : lc k = some v) (hv : IntV t v) :
    EvI m lc (.var k) t := by
  obtain ⟨n, hn, rfl⟩ := hv; exact ⟨n, hn, EvE.var h⟩

theorem EvI.const {m lc} (t : IntTy) (n : Nat) (hn : n < 2 ^ t.width) :
    EvI m lc (.const (.int t n)) t := ⟨n, hn, EvE.const _⟩

theorem wrapR_lt (t : IntTy) (z : Int) : t.wrap z < 2 ^ t.width := by
  unfold IntTy.wrap IntTy.modulus
  have hp : (0 : Int) < (2 ^ t.width : Nat) := by exact_mod_cast Nat.two_pow_pos t.width
  have h1 := Int.emod_lt_of_pos z hp
  have h2 := Int.emod_nonneg z (by omega : ((2 ^ t.width : Nat) : Int) ≠ 0)
  have h3 : ((z % ((2 ^ t.width : Nat) : Int)).toNat : Int) = z % ((2 ^ t.width : Nat) : Int) :=
    Int.toNat_of_nonneg h2
  omega

theorem EvI.cast {m lc e t'} (t : IntTy) (h : EvI m lc e t') : EvI m lc (.cast t e) t := by
  obtain ⟨n, hn, he⟩ := h
  by_cases hs : t'.signed
  · exact ⟨t.wrap (t'.toInt n), wrapR_lt t _, EvE.cast he (by simp [evalCast, hs])⟩
  · refine ⟨n % 2 ^ t.width, Nat.mod_lt _ (Nat.two_pow_pos _),
      EvE.cast he (by simp [evalCast, hs, IntTy.modulus])⟩

theorem EvI.ld {m lc e} {b o : Nat} {blk : Block} (t : IntTy) (hw : t.width = 8 * t.bytes)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hm : m b = some blk)
    (hq : o + t.bytes ≤ blk.length) : EvI m lc (.load (.int t) e) t := by
  refine ⟨decodeLE ((blk.drop o).take t.bytes), ?_, EvE.load he ?_⟩
  · have := decodeLE_lt' ((blk.drop o).take t.bytes)
    have hl : ((blk.drop o).take t.bytes).length = t.bytes := by simp; omega
    rw [hl] at this; rw [hw, Nat.pow_mul]; simpa using this
  · simp [load, readBytes, hm, Ty.size, hq, pure]

theorem EvI.ld_i32 {m lc e} {b o : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hm : m b = some blk)
    (hq : o + 4 ≤ blk.length) : EvI m lc (.load (.int IntTy.i32) e) IntTy.i32 :=
  EvI.ld IntTy.i32 rfl he hm hq

theorem EvI.ld_u32 {m lc e} {b o : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hm : m b = some blk)
    (hq : o + 4 ≤ blk.length) : EvI m lc (.load (.int IntTy.u32) e) IntTy.u32 :=
  EvI.ld IntTy.u32 rfl he hm hq

theorem EvI.ld_u64 {m lc e} {b o : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hm : m b = some blk)
    (hq : o + 8 ≤ blk.length) : EvI m lc (.load (.int IntTy.u64) e) IntTy.u64 :=
  EvI.ld IntTy.u64 rfl he hm hq

/-- Unsigned `+`, `-`, `*` never trap. -/
theorem EvI.arithU {m lc a b t} (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (hs : t.signed = false) (ha : EvI m lc a t) (hb : EvI m lc b t) :
    EvI m lc (.bin op (some t) a b) t := by
  obtain ⟨x, hx, ea⟩ := ha
  obtain ⟨y, hy, eb⟩ := hb
  have hM : 0 < 2 ^ t.width := Nat.two_pow_pos _
  rcases hop with rfl | rfl | rfl
  · exact ⟨_, Nat.mod_lt _ hM, EvE.bin ea eb (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs, IntTy.modulus]; rfl)⟩
  · by_cases hle : y ≤ x
    · exact ⟨x - y, by omega, EvE.bin ea eb (by
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs, IntTy.modulus, hle])⟩
    · exact ⟨x + 2 ^ t.width - y, by omega, EvE.bin ea eb (by
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs, IntTy.modulus, hle])⟩
  · exact ⟨_, Nat.mod_lt _ hM, EvE.bin ea eb (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs, IntTy.modulus]; rfl)⟩

/-- Unsigned division by a nonzero value. -/
theorem EvI.divU {m lc a b t} {d : Nat} (hs : t.signed = false) (ha : EvI m lc a t)
    (hb : EvE Gen.prog ⟨lc, m, false⟩ b (.int t d)) (hd : d ≠ 0) :
    EvI m lc (.bin .div (some t) a b) t := by
  obtain ⟨x, hx, ea⟩ := ha
  exact ⟨x / d, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx, EvE.bin ea hb (by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs, hd])⟩

theorem boolVal_lt (b : Bool) : ∃ n, n < 2 ^ IntTy.i32.width ∧ boolVal b = .int IntTy.i32 n := by
  cases b
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

/-- Comparisons never trap. -/
theorem EvI.cmp {m lc a b t} (op : BinOp)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge ∨ op = .eq ∨ op = .ne)
    (ha : EvI m lc a t) (hb : EvI m lc b t) :
    EvI m lc (.bin op (some t) a b) IntTy.i32 := by
  obtain ⟨x, hx, ea⟩ := ha
  obtain ⟨y, hy, eb⟩ := hb
  have key : ∀ c : Bool, evalBin op (some t) (.int t x) (.int t y) = .ok (boolVal c) →
      EvI m lc (.bin op (some t) a b) IntTy.i32 := fun c hc => by
    obtain ⟨n, hn, hv⟩ := boolVal_lt c
    exact ⟨n, hn, by rw [← hv]; exact EvE.bin ea eb hc⟩
  cases hs : t.signed <;>
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact key _ (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, hs]; rfl)

theorem EvI.lnot {m lc a t} (ha : EvI m lc a t) : EvI m lc (.un .lnot IntTy.i32 a) IntTy.i32 := by
  obtain ⟨x, hx, ea⟩ := ha
  obtain ⟨n, hn, hv⟩ := boolVal_lt (!(x != 0))
  exact ⟨n, hn, EvE.un ea (by simp [evalUn, truthy, ← hv])⟩

theorem EvI.land {m lc a b t t'} (ha : EvI m lc a t)
    (hb : ∀ n, EvE Gen.prog ⟨lc, m, false⟩ a (.int t n) → n ≠ 0 → EvI m lc b t') :
    EvI m lc (.land a b) IntTy.i32 := by
  obtain ⟨x, hx, ea⟩ := ha
  by_cases h0 : x = 0
  · subst h0
    obtain ⟨n, hn, hv⟩ := boolVal_lt false
    exact ⟨n, hn, by rw [← hv]; exact EvE.land_false ea (by simp [truthy])⟩
  · obtain ⟨y, hy, eb⟩ := hb x ea h0
    obtain ⟨n, hn, hv⟩ := boolVal_lt (y != 0)
    exact ⟨n, hn, by rw [← hv]; exact EvE.land_true ea (by simp [truthy, h0]) eb (by simp [truthy])⟩

theorem EvI.lor {m lc a b t t'} (ha : EvI m lc a t)
    (hb : ∀ n, EvE Gen.prog ⟨lc, m, false⟩ a (.int t n) → n = 0 → EvI m lc b t') :
    EvI m lc (.lor a b) IntTy.i32 := by
  obtain ⟨x, hx, ea⟩ := ha
  by_cases h0 : x = 0
  · subst h0
    obtain ⟨y, hy, eb⟩ := hb 0 ea rfl
    obtain ⟨n, hn, hv⟩ := boolVal_lt (y != 0)
    exact ⟨n, hn, by rw [← hv]; exact EvE.lor_false ea (by simp [truthy]) eb (by simp [truthy])⟩
  · obtain ⟨n, hn, hv⟩ := boolVal_lt true
    exact ⟨n, hn, by rw [← hv]; exact EvE.lor_true ea (by simp [truthy, h0])⟩

theorem EvI.cond {m lc c x y t t'} (hc : EvI m lc c t) (hx : EvI m lc x t') (hy : EvI m lc y t') :
    EvI m lc (.cond c x y) t' := by
  obtain ⟨n, hn, ec⟩ := hc
  by_cases h0 : n = 0
  · obtain ⟨v, hv, ev⟩ := hy
    exact ⟨v, hv, EvE.cond (bc := false) ec (by simp [truthy, h0]) (by simpa using ev)⟩
  · obtain ⟨v, hv, ev⟩ := hx
    exact ⟨v, hv, EvE.cond (bc := true) ec (by simp [truthy, h0]) (by simpa using ev)⟩

/-! ## Any value -/

def EvA (m : Mem) (lc : Locals) (e : Expr) : Prop := ∃ v, EvE Gen.prog ⟨lc, m, false⟩ e v

theorem EvI.any {m lc e t} (h : EvI m lc e t) : EvA m lc e := by
  obtain ⟨n, -, he⟩ := h; exact ⟨_, he⟩

theorem evArgsA {m lc} : ∀ es : List Expr, (∀ e ∈ es, EvA m lc e) →
    ∃ vs, EvArgs Gen.prog ⟨lc, m, false⟩ es vs
  | [], _ => ⟨[], EvArgs.nil⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := h e (by simp)
    obtain ⟨vs, hvs⟩ := evArgsA es (fun x hx => h x (by simp [hx]))
    exact ⟨v :: vs, EvArgs.cons hv hvs⟩

theorem EvA.var {m lc} {k : Nat} {v : Val} (h : lc k = some v) : EvA m lc (.var k) := ⟨v, EvE.var h⟩
theorem EvA.const {m lc} (v : Val) : EvA m lc (.const v) := ⟨v, EvE.const v⟩

theorem EvA.ctx {m lc} {cb cq : Nat} (h0 : lc 0 = some (.ptr cb cq)) (hc : CtxAt m cb cq)
    (off : Nat) (ho : off + 8 ≤ 24) : EvA m lc (.load .ptr (.field (.var 0) off)) :=
  evLoadPtrAny lc m false 0 cb cq off h0 hc ho

/-! ## `tg3__rep_range` -/

theorem pow_u64 : (2 : Nat) ^ IntTy.u64.width = 18446744073709551616 := rfl
theorem pow_i32 : (2 : Nat) ^ IntTy.i32.width = 4294967296 := rfl
theorem pow_u32 : (2 : Nat) ^ IntTy.u32.width = 4294967296 := rfl

theorem u64_lt (n : Nat) (h : n < 2 ^ IntTy.u64.width) : n < 18446744073709551616 := by
  rw [pow_u64] at h; exact h

theorem rep_range_body (lc : Locals) (m : Mem) (cb cq off len cap : Nat) (wp : Val)
    (hc : CtxAt m cb cq)
    (h0 : lc 0 = some (.ptr cb cq)) (h1 : lc 1 = some (.int IntTy.u64 off))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.int IntTy.u64 cap))
    (h4 : lc 4 = some wp)
    (ho : off < 18446744073709551616) (hl : len < 18446744073709551616)
    (hp : cap < 18446744073709551616) :
    ∃ r, r < 2 ∧ ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__rep_range.body
      (.ret (some (.int IntTy.i32 r))) ⟨lc, m, false⟩ := by
  have hcall := evCallRangeFits lc m false (.var 1) (.var 2) (.var 3) off len cap ho hl hp
    (EvE.var h1) (EvE.var h2) (EvE.var h3)
  have I1 : EvI m lc (.var 1) IntTy.u64 := EvI.var h1 ⟨off, by rw [pow_u64]; exact ho, rfl⟩
  have I2 : EvI m lc (.var 2) IntTy.u64 := EvI.var h2 ⟨len, by rw [pow_u64]; exact hl, rfl⟩
  have I3 : EvI m lc (.var 3) IntTy.u64 := EvI.var h3 ⟨cap, by rw [pow_u64]; exact hp, rfl⟩
  have IM : EvI m lc (.const (.int IntTy.u64 18446744073709551615)) IntTy.u64 :=
    EvI.const _ _ (by decide)
  by_cases hf : Validate.fits off len cap
  · refine ⟨1, by decide, ?_⟩
    simp only [hf, ite_true] at hcall
    show ExS Gen.prog _ (.seq (.ite (.call 20 [(.var 1), (.var 2), (.var 3)])
      (.ret (some (.const (.int IntTy.i32 1)))) .skip) _) _ _
    exact ExS.seq_ret (ExS.ite (bc := true) hcall (by simp [truthy]) (ExS.ret (EvE.const _)))
  · refine ⟨0, by decide, ?_⟩
    simp only [hf, ite_false] at hcall
    obtain ⟨vs, hvs⟩ := evArgsA (m := m) (lc := lc)
      [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
        (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))),
        (.const (.ptr 4096 1185)), (.const (.ptr 4096 3382)), (.var 4), (.cast IntTy.u64 (.var 1)),
        (.cast IntTy.u64 (.cond (.bin .gt (some IntTy.u64) (.var 1)
          (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
          (.const (.int IntTy.u64 18446744073709551615))
          (.bin .add (some IntTy.u64) (.var 1) (.var 2)))),
        (.cast IntTy.u64 (.var 3))] (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact EvA.ctx h0 hc 8 (by decide)
      · exact EvA.ctx h0 hc 0 (by decide)
      · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 2 (by decide))).any
      · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 34 (by decide))).any
      · exact EvA.const _
      · exact EvA.const _
      · exact EvA.var h4
      · exact (EvI.cast IntTy.u64 I1).any
      · exact (EvI.cast IntTy.u64 (EvI.cond (EvI.cmp .gt (by simp) I1
          (EvI.arithU .sub (by simp) rfl IM I2)) IM (EvI.arithU .add (by simp) rfl I1 I2))).any
      · exact (EvI.cast IntTy.u64 I3).any)
    show ExS Gen.prog _ (.seq (.ite (.call 20 [(.var 1), (.var 2), (.var 3)])
      (.ret (some (.const (.int IntTy.i32 1)))) .skip) (.seq (.sink _) _)) _ _
    exact ExS.seq (ExS.ite (bc := false) hcall (by simp [truthy]) ExS.skip)
      (ExS.seq (ExS.sink hvs rfl (by obtain ⟨_, e1, e2⟩ := hc.errE (rr := false) (lc := lc) h0; exact hvs.sinkOk ⟨rfl, rfl⟩ e1 e2)) (ExS.ret (EvE.const _)))

/-- Statement call `d = tg3__rep_range(ctx, off, len, cap, what)`. -/
theorem rep_range_call (lc : Locals) (m : Mem) (d : Nat) (cb cq : Nat) (hc : CtxAt m cb cq)
    (h0 : lc 0 = some (.ptr cb cq)) (E1 E2 E3 E4 : Expr)
    (I1 : EvI m lc E1 IntTy.u64) (I2 : EvI m lc E2 IntTy.u64) (I3 : EvI m lc E3 IntTy.u64)
    (I4 : EvA m lc E4) :
    ∃ r, r < 2 ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 65 [.var 0, E1, E2, E3, E4]) .normal
      ⟨lc.upd d (.int IntTy.i32 r), m, false⟩ := by
  obtain ⟨a1, ha1, e1⟩ := I1
  obtain ⟨a2, ha2, e2⟩ := I2
  obtain ⟨a3, ha3, e3⟩ := I3
  obtain ⟨w, e4⟩ := I4
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, E1, E2, E3, E4]
      [.ptr cb cq, .int IntTy.u64 a1, .int IntTy.u64 a2, .int IntTy.u64 a3, w] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons e1 (EvArgs.cons e2 (EvArgs.cons e3
      (EvArgs.cons e4 EvArgs.nil))))
  obtain ⟨r, hr, hb⟩ := rep_range_body
    (frameLocals [0, 1, 2, 3, 4] [.ptr cb cq, .int IntTy.u64 a1, .int IntTy.u64 a2,
      .int IntTy.u64 a3, w]) m cb cq a1 a2 a3 w hc rfl rfl rfl rfl rfl
    (u64_lt _ ha1) (u64_lt _ ha2) (u64_lt _ ha3)
  exact ⟨r, hr, ExS.call_dst (fn := Gen.tg3__rep_range) hargs rfl rfl hb⟩

/-! ## Statements: invariants on locals, `continue` allowed -/

/-- Each listed local holds a value satisfying its predicate. -/
def Has (ks : List (Nat × (Val → Prop))) (lc : Locals) : Prop :=
  ∀ p ∈ ks, ∃ v, lc p.1 = some v ∧ p.2 v

theorem Has.get {ks lc} (h : Has ks lc) {k P} (hk : (k, P) ∈ ks) : ∃ v, lc k = some v ∧ P v :=
  h _ hk

theorem Has.tail {ks lc p} (h : Has (p :: ks) lc) : Has ks lc := fun q hq => h q (by simp [hq])

theorem Has.upd_keep {ks lc} (h : Has ks lc) (j : Nat) (v : Val) (hv : ∀ p ∈ ks, p.1 = j → p.2 v) :
    Has ks (lc.upd j v) := fun p hp => by
  by_cases hj : p.1 = j
  · exact ⟨v, by simp [Locals.upd, hj], hv p hp hj⟩
  · obtain ⟨w, hw, hP⟩ := h p hp; exact ⟨w, by simp [Locals.upd, hj, hw], hP⟩

theorem Has.cons_upd {ks lc} (h : Has ks lc) (j : Nat) (P : Val → Prop) (v : Val) (hv : P v)
    (hj : ∀ p ∈ ks, p.1 ≠ j) : Has ((j, P) :: ks) (lc.upd j v) := by
  intro p hp; simp at hp; rcases hp with rfl | hp
  · exact ⟨v, by simp [Locals.upd], hv⟩
  · exact (h.upd_keep j v (fun q hq hqj => absurd hqj (hj q hq))) p hp

/-- `st` runs from every state satisfying the invariant, ends normally or
    with `continue`, keeps the invariant and the memory. -/
def GoodC (m : Mem) (ks : List (Nat × (Val → Prop))) (st : Stmt) : Prop :=
  ∀ lc, Has ks lc → ∃ lc' o, (o = Outcome.normal ∨ o = Outcome.cont) ∧
    ExS Gen.prog ⟨lc, m, false⟩ st o ⟨lc', m, false⟩ ∧ Has ks lc'

theorem GoodC.seq {m ks a b} (ha : GoodC m ks a) (hb : GoodC m ks b) : GoodC m ks (.seq a b) := by
  intro lc h
  obtain ⟨lc1, o1, ho1, h1, hh1⟩ := ha lc h
  rcases ho1 with rfl | rfl
  · obtain ⟨lc2, o2, ho2, h2, hh2⟩ := hb lc1 hh1
    exact ⟨lc2, o2, ho2, ExS.seq h1 h2, hh2⟩
  · exact ⟨lc1, _, Or.inr rfl, ExS.seq_cont h1, hh1⟩

theorem GoodC.skip {m ks} : GoodC m ks .skip := fun lc h => ⟨lc, _, Or.inl rfl, ExS.skip, h⟩
theorem GoodC.cont {m ks} : GoodC m ks .cont := fun lc h => ⟨lc, _, Or.inr rfl, ExS.cont, h⟩

theorem GoodC.ite {m ks c a b} (t : IntTy) (hc : ∀ lc, Has ks lc → EvI m lc c t)
    (ha : GoodC m ks a) (hb : GoodC m ks b) : GoodC m ks (.ite c a b) := by
  intro lc h
  obtain ⟨n, -, ec⟩ := hc lc h
  by_cases h0 : n = 0
  · obtain ⟨lc', o, ho, hx, hh⟩ := hb lc h
    exact ⟨lc', o, ho, ExS.ite (bc := false) ec (by simp [truthy, h0]) hx, hh⟩
  · obtain ⟨lc', o, ho, hx, hh⟩ := ha lc h
    exact ⟨lc', o, ho, ExS.ite (bc := true) ec (by simp [truthy, h0]) hx, hh⟩

theorem GoodC.ite_by {m ks c a b} (F : Prop) [Decidable F]
    (hc : ∀ lc, Has ks lc → EvE Gen.prog ⟨lc, m, false⟩ c (boolVal (decide F)))
    (ha : F → GoodC m ks a) (hb : ¬F → GoodC m ks b) : GoodC m ks (.ite c a b) := by
  intro lc h
  by_cases hF : F
  · obtain ⟨lc', o, ho, hx, hh⟩ := ha hF lc h
    exact ⟨lc', o, ho, ExS.ite (bc := true) (hc lc h) (by simp [hF, truthy_boolVal]) hx, hh⟩
  · obtain ⟨lc', o, ho, hx, hh⟩ := hb hF lc h
    exact ⟨lc', o, ho, ExS.ite (bc := false) (hc lc h) (by simp [hF, truthy_boolVal]) hx, hh⟩

theorem GoodC.set_keep {m ks} (j : Nat) (e : Expr)
    (he : ∀ lc, Has ks lc → ∃ v, EvE Gen.prog ⟨lc, m, false⟩ e v ∧ ∀ p ∈ ks, p.1 = j → p.2 v) :
    GoodC m ks (.set j e) := by
  intro lc h
  obtain ⟨v, ev, hv⟩ := he lc h
  exact ⟨_, _, Or.inl rfl, ExS.set ev, h.upd_keep j v hv⟩

theorem GoodC.intro {m ks} (j : Nat) (P : Val → Prop) (e : Expr) (rest : Stmt)
    (hj : ∀ p ∈ ks, p.1 ≠ j)
    (he : ∀ lc, Has ks lc → ∃ v, P v ∧ EvE Gen.prog ⟨lc, m, false⟩ e v)
    (hr : GoodC m ((j, P) :: ks) rest) : GoodC m ks (.seq (.set j e) rest) := by
  intro lc h
  obtain ⟨v, hv, ev⟩ := he lc h
  obtain ⟨lc', o, ho, hx, hh⟩ := hr _ (h.cons_upd j P v hv hj)
  exact ⟨lc', o, ho, ExS.seq (ExS.set ev) hx, hh.tail⟩

theorem GoodC.callIntro {m ks} (d : Nat) (P : Val → Prop) (f : Nat) (args : List Expr) (rest : Stmt)
    (hj : ∀ p ∈ ks, p.1 ≠ d)
    (hcall : ∀ lc, Has ks lc → ∃ v, P v ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f args)
      .normal ⟨lc.upd d v, m, false⟩)
    (hr : GoodC m ((d, P) :: ks) rest) : GoodC m ks (.seq (.call (some d) f args) rest) := by
  intro lc h
  obtain ⟨v, hv, ex⟩ := hcall lc h
  obtain ⟨lc', o, ho, hx, hh⟩ := hr _ (h.cons_upd d P v hv hj)
  exact ⟨lc', o, ho, ExS.seq ex hx, hh.tail⟩

theorem GoodC.sink {m ks} (args : List Expr)
    (hev : ∀ lc, Has ks lc → ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 0) 8)) v ∧ errArg v = true)
    (ha : ∀ lc, Has ks lc → ∀ e ∈ args, EvA m lc e)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    GoodC m ks (.sink args) := by
  intro lc h
  obtain ⟨v, e1, e2⟩ := hev lc h
  obtain ⟨vs, hvs⟩ := evArgsA args (ha lc h)
  exact ⟨lc, _, Or.inl rfl, ExS.sink hvs rfl (hvs.sinkOk hhd e1 e2), h⟩

/-- Like `GoodC`, but the statement always ends normally. -/
def GoodN (m : Mem) (ks : List (Nat × (Val → Prop))) (st : Stmt) : Prop :=
  ∀ lc, Has ks lc → ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc', m, false⟩ ∧ Has ks lc'

theorem GoodN.seq {m ks a b} (ha : GoodN m ks a) (hb : GoodN m ks b) : GoodN m ks (.seq a b) :=
  fun lc h => by
    obtain ⟨lc1, h1, hh1⟩ := ha lc h
    obtain ⟨lc2, h2, hh2⟩ := hb lc1 hh1
    exact ⟨lc2, ExS.seq h1 h2, hh2⟩

theorem GoodN.skip {m ks} : GoodN m ks .skip := fun lc h => ⟨lc, ExS.skip, h⟩

theorem GoodN.sink {m ks} (args : List Expr)
    (hev : ∀ lc, Has ks lc → ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 0) 8)) v ∧ errArg v = true)
    (ha : ∀ lc, Has ks lc → ∀ e ∈ args, EvA m lc e)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    GoodN m ks (.sink args) := by
  intro lc h
  obtain ⟨v, e1, e2⟩ := hev lc h
  obtain ⟨vs, hvs⟩ := evArgsA args (ha lc h)
  exact ⟨lc, ExS.sink hvs rfl (hvs.sinkOk hhd e1 e2), h⟩

theorem GoodN.ite {m ks c a b} (t : IntTy) (hc : ∀ lc, Has ks lc → EvI m lc c t)
    (ha : GoodN m ks a) (hb : GoodN m ks b) : GoodN m ks (.ite c a b) := by
  intro lc h
  obtain ⟨n, -, ec⟩ := hc lc h
  by_cases h0 : n = 0
  · obtain ⟨lc', hx, hh⟩ := hb lc h
    exact ⟨lc', ExS.ite (bc := false) ec (by simp [truthy, h0]) hx, hh⟩
  · obtain ⟨lc', hx, hh⟩ := ha lc h
    exact ⟨lc', ExS.ite (bc := true) ec (by simp [truthy, h0]) hx, hh⟩

/-- `for (J = 0; J < n; ++J) body`. -/
theorem GoodN.loop {m ks} (J n : Nat) (cntE : Expr) (body : Stmt)
    (hn : n < 4294967296) (hJ : ∀ p ∈ ks, p.1 ≠ J)
    (hcnt : ∀ lc, Has ks lc → EvE Gen.prog ⟨lc, m, false⟩ cntE (.int IntTy.u32 n))
    (hbody : ∀ i, i < n → GoodC m ((J, (· = Val.int IntTy.u32 i)) :: ks) body) :
    GoodN m ks (.seq (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.loop (.ite (.bin .lt (some IntTy.u32) (.var J) cntE) body .brk) (incJ J))) := by
  have main : ∀ d i lc, n - i = d → i ≤ n →
      Has ((J, (· = Val.int IntTy.u32 i)) :: ks) lc →
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
        (.loop (.ite (.bin .lt (some IntTy.u32) (.var J) cntE) body .brk) (incJ J))
        .normal ⟨lc', m, false⟩ ∧ Has ks lc' := by
    intro d
    induction d with
    | zero =>
      intro i lc hd hi h
      obtain ⟨v, hv, rfl⟩ := h.get (k := J) (P := (· = Val.int IntTy.u32 i)) (by simp)
      have hlt := EvE.bin (EvE.var (i := J) hv (p := Gen.prog) (s := ⟨lc, m, false⟩))
        (hcnt lc h.tail) (evalBin_lt_u32 i n (by omega) hn)
      have hf : decide (i < n) = false := by simp; omega
      rw [hf] at hlt
      exact ⟨lc, ExS.loop_brk (ExS.ite (bc := false) hlt (truthy_boolVal false) ExS.brk), h.tail⟩
    | succ d ih =>
      intro i lc hd hi h
      obtain ⟨v, hv, rfl⟩ := h.get (k := J) (P := (· = Val.int IntTy.u32 i)) (by simp)
      have hlt := EvE.bin (EvE.var (i := J) hv (p := Gen.prog) (s := ⟨lc, m, false⟩))
        (hcnt lc h.tail) (evalBin_lt_u32 i n (by omega) hn)
      have ht : decide (i < n) = true := by simp; omega
      rw [ht] at hlt
      obtain ⟨lc1, o, ho, hb, hh1⟩ := hbody i (by omega) lc h
      obtain ⟨w, hw, rfl⟩ := hh1.get (k := J) (P := (· = Val.int IntTy.u32 i)) (by simp)
      have hs := incJ_exs J lc1 m i (by omega) hw
      obtain ⟨lc', hrec, hh'⟩ := ih (i + 1) _ (by omega) (by omega)
        (hh1.tail.cons_upd J _ _ rfl hJ)
      exact ⟨lc', ExS.loop_next (ExS.ite (bc := true) hlt (truthy_boolVal true) hb) ho hs hrec, hh'⟩
  intro lc h
  have hz : ExS Gen.prog ⟨lc, m, false⟩ (.set J (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨lc.upd J (.int IntTy.u32 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  obtain ⟨lc', hL, hh⟩ := main n 0 _ (by omega) (Nat.zero_le _) (h.cons_upd J _ _ rfl hJ)
  exact ⟨lc', ExS.seq hz hL, hh⟩

/-! ## The pass -/

def KS0 (cb cq mp mq : Nat) : List (Nat × (Val → Prop)) :=
  [(0, (· = Val.ptr cb cq)), (1, (· = Val.ptr mp mq)), (3, IntV IntTy.i32)]

theorem Has.eq {ks lc} (h : Has ks lc) {k : Nat} {v : Val} (hk : (k, (· = v)) ∈ ks) :
    lc k = some v := by
  obtain ⟨w, hw, rfl⟩ := h.get hk; exact hw

theorem GoodC.set3 {m} (cb cq mp mq : Nat) (xs : List (Nat × (Val → Prop)))
    (hx : ∀ p ∈ xs, p.1 ≠ 3) :
    GoodC m (xs ++ KS0 cb cq mp mq) (.set 3 (.const (.int IntTy.i32 0))) :=
  GoodC.set_keep 3 _ (fun lc h => ⟨_, EvE.const _, fun p hp h3 => by
    simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · exact absurd h3 (hx p hp)
    · simp [KS0] at hp; rcases hp with rfl | rfl | rfl
      · simp at h3
      · simp at h3
      · exact ⟨0, by decide, rfl⟩⟩)

theorem vr_loop0_eq : Gen.tg3__validate_resources_loop0 =
    (.loop (.ite (.bin .lt (some IntTy.u32) (.var 2) (.load (.int IntTy.u32) (.field (.var 1) 48)))
      (.seq (.set 5 (.index (.load .ptr (.field (.var 1) 40)) (.var 2) 128))
        (.ite (.un .lnot IntTy.i32 (.call 40 [(.var 5)]))
          (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
            (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 45))),
            (.const (.ptr 4096 1143)), (.const (.ptr 4096 3439)), (.var 2),
            (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 5) 16))),
            (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.field (.var 5) 24) 8)))])
            (.set 3 (.const (.int IntTy.i32 0)))) .skip)) .brk) (incJ 2)) := rfl

theorem vr_loop1_eq : Gen.tg3__validate_resources_loop1 =
    (.loop (.ite (.bin .lt (some IntTy.u32) (.var 2) (.load (.int IntTy.u32) (.field (.var 1) 64)))
      (.seq (.set 6 (.index (.load .ptr (.field (.var 1) 56)) (.var 2) 128))
        (.ite (.un .lnot IntTy.i32 (.call 41 [(.var 1), (.var 6)]))
          (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
            (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 36))),
            (.const (.ptr 4096 1160)), (.const (.ptr 4096 3497)), (.var 2),
            (.load (.int IntTy.i32) (.field (.var 6) 16))])
            (.set 3 (.const (.int IntTy.i32 0)))) .skip)) .brk) (incJ 2)) := rfl

theorem flag_IntV (b : Bool) : IntV IntTy.i32 (.int IntTy.i32 (if b then 1 else 0)) := by
  cases b
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

theorem vr_l0 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    GoodN m (KS0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop0) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hB := hL.hBufR
  rw [vr_loop0_eq]
  refine GoodN.loop 2 mo.buffers.length _ _ hL.spec.hbuflen (by simp [KS0])
    (fun lc h => evModelCount m lc mp mq mblk 48 _ (h.eq (by simp [KS0])) hm (by omega)
      hL.spec.hbuflen hL.spec.hbufcount) (fun i hi => ?_)
  have hb := hB.hbnd i hi
  refine GoodC.intro 5 (· = Val.ptr hL.spec.bufbase.b (hL.spec.bufbase.o + i * 128)) _ _ (by simp [KS0])
    (fun lc h => ⟨_, rfl, evElemPtr m lc mp mq mblk 40 _ 128 i _ 2 (h.eq (by simp [KS0])) hm
      (by omega) hL.spec.hbufbase (hL.spec.hbufptr (by omega)) (h.eq (v := Val.int IntTy.u32 i) (by simp)) hB.hm (by omega)⟩) ?_
  have p5 : ∀ lc, Has ((5, (· = Val.ptr hL.spec.bufbase.b (hL.spec.bufbase.o + i * 128))) ::
      (2, (· = Val.int IntTy.u32 i)) :: KS0 cb cq mp mq) lc →
      lc 5 = some (.ptr hL.spec.bufbase.b (hL.spec.bufbase.o + i * 128)) := fun lc h => h.eq (by simp)
  refine GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (t := IntTy.i32) ⟨_, ?_,
    evCallBufferOk lc m false (.var 5) _ _ _ (mo.buffers[i]) hB.hm (by omega)
      (hB.hbyte i hi)
      (hB.hdata i hi)
      (EvE.var (p5 lc h))⟩) ?_ GoodC.skip
  · split <;> decide
  refine GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h e he => ?_))
    (GoodC.set3 cb cq mp mq [(5, _), (2, _)] (by simp))
  have h0 : lc 0 = some (.ptr cb cq) := h.eq (by simp [KS0])
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvA.ctx h0 hc 8 (by decide)
  · exact EvA.ctx h0 hc 0 (by decide)
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 2 (by decide))).any
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 45 (by decide))).any
  · exact EvA.const _
  · exact EvA.const _
  · exact EvA.var (h.eq (v := Val.int IntTy.u32 i) (by simp))
  · exact (EvI.cast IntTy.u64 (EvI.ld_u64 (evFieldE 16 (evVarP (p5 lc h)) hB.hm (by omega))
      hB.hm (by omega))).any
  · exact (EvI.cast IntTy.u64 (EvI.ld_u64 (evFieldE 8 (evFieldE 24 (evVarP (p5 lc h)) hB.hm
      (by omega)) hB.hm (by omega)) hB.hm (by omega))).any

theorem vr_l1 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    GoodN m (KS0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop1) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have hB := hL.hBVR
  rw [vr_loop1_eq]
  refine GoodN.loop 2 mo.bufferViews.length _ _ hL.spec.hbvlen (by simp [KS0])
    (fun lc h => evModelCount m lc mp mq mblk 64 _ (h.eq (by simp [KS0])) hm (by omega)
      hL.spec.hbvlen hL.spec.hbvcount) (fun i hi => ?_)
  have hb := hB.hbnd i hi
  refine GoodC.intro 6 (· = Val.ptr hL.spec.bvbase.b (hL.spec.bvbase.o + i * 128)) _ _ (by simp [KS0])
    (fun lc h => ⟨_, rfl, evElemPtr m lc mp mq mblk 56 _ 128 i _ 2 (h.eq (by simp [KS0])) hm
      (by omega) hL.spec.hbvbase (hL.spec.hbvptr (by omega)) (h.eq (v := Val.int IntTy.u32 i) (by simp))
      hB.hm (by omega)⟩) ?_
  have p6 : ∀ lc, Has ((6, (· = Val.ptr hL.spec.bvbase.b (hL.spec.bvbase.o + i * 128))) ::
      (2, (· = Val.int IntTy.u32 i)) :: KS0 cb cq mp mq) lc →
      lc 6 = some (.ptr hL.spec.bvbase.b (hL.spec.bvbase.o + i * 128)) := fun lc h => h.eq (by simp)
  refine GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (t := IntTy.i32) ⟨_, ?_,
    evCallBufferViewOk lc m false (.var 1) (.var 6) mp mq mblk _ _ _ mo (mo.bufferViews[i])
      hL.spec.bufbase hL.spec.bufblk hm (by omega) hL.spec.hbufptr hL.spec.hbufbase
      hL.spec.hbufcount hL.spec.hbuflen hL.hBufR hB.hm (by omega)
      (hB.hbuf i hi)
      (hB.hoff i hi)
      (hB.hlen i hi)
      (EvE.var (h.eq (by simp [KS0]))) (EvE.var (p6 lc h))⟩) ?_ GoodC.skip
  · split <;> decide
  refine GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h e he => ?_))
    (GoodC.set3 cb cq mp mq [(6, _), (2, _)] (by simp))
  have h0 : lc 0 = some (.ptr cb cq) := h.eq (by simp [KS0])
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EvA.ctx h0 hc 8 (by decide)
  · exact EvA.ctx h0 hc 0 (by decide)
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 2 (by decide))).any
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 36 (by decide))).any
  · exact EvA.const _
  · exact EvA.const _
  · exact EvA.var (h.eq (v := Val.int IntTy.u32 i) (by simp))
  · exact (EvI.ld_i32 (evFieldE 16 (evVarP (p6 lc h)) hB.hm (by omega)) hB.hm (by omega)).any

/-! ## Accessor-loop helpers -/

theorem EvE.det {s : State} {e : Expr} {v w : Val} (h1 : EvE Gen.prog s e v)
    (h2 : EvE Gen.prog s e w) : v = w := by
  obtain ⟨K1, k1⟩ := h1
  obtain ⟨K2, k2⟩ := h2
  have a := k1 (max K1 K2) (by omega)
  have b := k2 (max K1 K2) (by omega)
  rw [a] at b; cases b; rfl

theorem Has.evi {ks lc} (m : Mem) (h : Has ks lc) {k : Nat} {t : IntTy} (hk : (k, IntV t) ∈ ks) :
    EvI m lc (.var k) t := by
  obtain ⟨v, hv, hp⟩ := h.get hk; exact EvI.var hv hp

/-- `e >= 0 && (uint32_t)e < c` for a signed index `e`. -/
theorem evGuardIdx {m lc} {L C : Expr} {v c : Nat} (hv : v < 4294967296) (hc : c < 4294967296)
    (hL : EvE Gen.prog ⟨lc, m, false⟩ L (.int IntTy.i32 v))
    (hC : EvE Gen.prog ⟨lc, m, false⟩ C (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.land (.bin .ge (some IntTy.i32) L (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.u32) (.cast IntTy.u32 L) C))
      (boolVal (decide (v < 2147483648 ∧ v < c))) := by
  have hge := EvE.bin hL (EvE.const (.int IntTy.i32 0)) (evalBin_ge_i32_toInt v 0 hv (by decide))
  have h0 : IntTy.toInt IntTy.i32 0 = 0 := by decide
  rw [toInt_i32_eq v hv, h0] at hge
  by_cases hs : v < 2147483648
  · have hg : decide ((if v < 2147483648 then (v : Int) else (v : Int) - 4294967296) ≥ 0) = true := by
      simp [hs]
    rw [hg] at hge
    have hcast : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 L) (.int IntTy.u32 v) :=
      EvE.cast hL (by
        simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
        have : ¬ (2147483648 ≤ v) := by omega
        simp [this]; omega)
    have hlt := EvE.bin hcast hC (evalBin_lt_u32 v c hv hc)
    have := EvE.land_true hge (truthy_boolVal true) hlt (truthy_boolVal _)
    simpa [hs] using this
  · have hg : decide ((if v < 2147483648 then (v : Int) else (v : Int) - 4294967296) ≥ 0) = false := by
      simp [hs]; omega
    rw [hg] at hge
    have := EvE.land_false (b := .bin .lt (some IntTy.u32) (.cast IntTy.u32 L) C) hge
      (truthy_boolVal false)
    simpa [hs] using this

/-- Statement call `d = tg3_component_size(e)` / `tg3_num_components(e)`. -/
theorem size_call {m lc} (d f : Nat) (hf : f = 11 ∨ f = 12) (e : Expr)
    (he : EvI m lc e IntTy.i32) :
    ∃ v, IntV IntTy.i32 v ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f [e]) .normal
      ⟨lc.upd d v, m, false⟩ := by
  obtain ⟨n, hn, ev⟩ := he
  rw [pow_i32] at hn
  rcases hf with rfl | rfl
  · exact ⟨_, ⟨_, by rw [pow_i32]; exact w32 _, rfl⟩,
      ExS.call_dst (fn := Gen.tg3_component_size) (EvArgs.cons ev EvArgs.nil) rfl rfl
        (component_size_correct _ m false n rfl hn)⟩
  · exact ⟨_, ⟨_, by rw [pow_i32]; exact w32 _, rfl⟩,
      ExS.call_dst (fn := Gen.tg3_num_components) (EvArgs.cons ev EvArgs.nil) rfl rfl
        (num_components_correct _ m false n rfl hn)⟩

theorem EvI.call_i32 {m lc} (f : Nat) (hf : f = 21 ∨ f = 22) (e : Expr) (he : EvI m lc e IntTy.i32) :
    EvI m lc (.call f [e]) IntTy.i32 := by
  obtain ⟨n, hn, ev⟩ := he
  rw [pow_i32] at hn
  have ev' : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 (GlTF.wrap32 (Int32.ofBitVec (BitVec.ofNat 32 n)))) := by
    rw [wrap32_of n hn]; exact ev
  rcases hf with rfl | rfl
  · exact ⟨_, by rw [pow_i32]; split <;> decide, evCallCtAccessor lc m false e _ ev'⟩
  · exact ⟨_, by rw [pow_i32]; split <;> decide, evCallCtSparse lc m false e _ ev'⟩

theorem EvI.call45 {m lc} (e0 e1 : Expr) (h0 : EvI m lc e0 IntTy.i32) (h1 : EvI m lc e1 IntTy.u64) :
    EvI m lc (.call 45 [e0, e1]) IntTy.i32 := by
  obtain ⟨n, hn, ev⟩ := h0
  obtain ⟨c, hc, ec⟩ := h1
  rw [pow_i32] at hn
  have ev' : EvE Gen.prog ⟨lc, m, false⟩ e0 (.int IntTy.i32 (GlTF.wrap32 (Int32.ofBitVec (BitVec.ofNat 32 n)))) := by
    rw [wrap32_of n hn]; exact ev
  exact ⟨_, by rw [pow_i32]; split <;> decide,
    evCallSparseCount lc m false _ c e0 e1 (u64_lt c hc) ev' ec⟩

theorem vr_loop2_eq : Gen.tg3__validate_resources_loop2 =
    (.loop (.ite (.bin .lt (some IntTy.u32) (.var 2) (.load (.int IntTy.u32) (.field (.var 1) 16))) (.seq (.set 7 (.index (.load .ptr (.field (.var 1) 8)) (.var 2) 416)) (.seq (.ite (.un .lnot IntTy.i32 (.call 21 [(.load (.int IntTy.i32) (.field (.var 7) 36))])) (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 1185)), (.const (.ptr 4096 3555)), (.var 2), (.load (.int IntTy.i32) (.field (.var 7) 36))]) (.seq (.set 3 (.const (.int IntTy.i32 0))) .cont)) .skip) (.seq (.call (some 8) 11 [(.load (.int IntTy.i32) (.field (.var 7) 36))]) (.seq (.call (some 9) 12 [(.load (.int IntTy.i32) (.field (.var 7) 48))]) (.seq (.ite (.lor (.bin .le (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 0))) (.bin .le (some IntTy.i32) (.var 9) (.const (.int IntTy.i32 0)))) (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 1185)), (.const (.ptr 4096 3597)), (.var 2), (.load (.int IntTy.i32) (.field (.var 7) 48))]) (.seq (.set 3 (.const (.int IntTy.i32 0))) .cont)) .skip) (.seq (.set 10 (.bin .mul (some IntTy.u64) (.cast IntTy.u64 (.var 8)) (.cast IntTy.u64 (.var 9)))) (.seq (.ite (.land (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 7) 16)) (.const (.int IntTy.i32 0))) (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 7) 16))) (.load (.int IntTy.u32) (.field (.var 1) 64)))) (.seq (.set 6 (.index (.load .ptr (.field (.var 1) 56)) (.load (.int IntTy.i32) (.field (.var 7) 16)) 128)) (.seq (.set 11 (.cond (.load (.int IntTy.u32) (.field (.var 6) 40)) (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 6) 40))) (.var 10))) (.seq (.set 13 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.seq (.set 12 (.cond (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 7) 40)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 7) 40)) (.cast IntTy.u64 (.const (.int IntTy.u32 1)))) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (.ite (.lor (.bin .lt (some IntTy.u64) (.var 11) (.var 10)) (.land (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 7) 40)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.lor (.land (.bin .ne (some IntTy.u64) (.var 12) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.bin .gt (some IntTy.u64) (.var 11) (.bin .div (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 12)))) (.bin .gt (some IntTy.u64) (.bin .mul (some IntTy.u64) (.var 12) (.var 11)) (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 10)))))) (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 1185)), (.const (.ptr 4096 3630)), (.var 2)]) (.set 3 (.const (.int IntTy.i32 0)))) (.seq (.ite (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 7) 40)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.set 13 (.bin .add (some IntTy.u64) (.bin .mul (some IntTy.u64) (.var 12) (.var 11)) (.var 10))) .skip) (.seq (.call (some 16) 65 [(.var 0), (.load (.int IntTy.u64) (.field (.var 7) 24)), (.var 13), (.load (.int IntTy.u64) (.field (.var 6) 32)), (.const (.ptr 4096 3672))]) (.ite (.un .lnot IntTy.i32 (.var 16)) (.set 3 (.const (.int IntTy.i32 0))) .skip)))))))) .skip) (.ite (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 4)) (.seq (.ite (.un .lnot IntTy.i32 (.call 45 [(.load (.int IntTy.i32) (.field (.field (.var 7) 88) 0)), (.load (.int IntTy.u64) (.field (.var 7) 40))])) (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 1185)), (.const (.ptr 4096 3681)), (.var 2), (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 0))]) (.seq (.set 3 (.const (.int IntTy.i32 0))) .cont)) .skip) (.seq (.set 14 (.cast IntTy.u64 (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 0)))) (.seq (.ite (.un .lnot IntTy.i32 (.call 22 [(.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 12))])) (.seq (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 1185)), (.const (.ptr 4096 3722)), (.var 2), (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 12))]) (.set 3 (.const (.int IntTy.i32 0)))) .skip) (.seq (.ite (.land (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8)) (.const (.int IntTy.i32 0))) (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8))) (.load (.int IntTy.u32) (.field (.var 1) 64)))) (.seq (.set 6 (.index (.load .ptr (.field (.var 1) 56)) (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8)) 128)) (.seq (.call (some 15) 11 [(.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 12))]) (.ite (.lor (.bin .le (some IntTy.i32) (.var 15) (.const (.int IntTy.i32 0))) (.land (.bin .ne (some IntTy.u64) (.var 14) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 15)) (.bin .div (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 14))))) (.set 3 (.const (.int IntTy.i32 0))) (.seq (.call (some 16) 65 [(.var 0), (.load (.int IntTy.u64) (.field (.field (.field (.var 7) 88) 8) 0)), (.bin .mul (some IntTy.u64) (.var 14) (.cast IntTy.u64 (.var 15))), (.load (.int IntTy.u64) (.field (.var 6) 32)), (.const (.ptr 4096 3779))]) (.ite (.un .lnot IntTy.i32 (.var 16)) (.set 3 (.const (.int IntTy.i32 0))) .skip))))) .skip) (.ite (.land (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0)) (.const (.int IntTy.i32 0))) (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0))) (.load (.int IntTy.u32) (.field (.var 1) 64)))) (.seq (.set 6 (.index (.load .ptr (.field (.var 1) 56)) (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0)) 128)) (.ite (.land (.bin .ne (some IntTy.u64) (.var 14) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.bin .gt (some IntTy.u64) (.var 10) (.bin .div (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 14)))) (.set 3 (.const (.int IntTy.i32 0))) (.seq (.call (some 16) 65 [(.var 0), (.load (.int IntTy.u64) (.field (.field (.field (.var 7) 88) 96) 8)), (.bin .mul (some IntTy.u64) (.var 14) (.var 10)), (.load (.int IntTy.u64) (.field (.var 6) 32)), (.const (.ptr 4096 3794))]) (.ite (.un .lnot IntTy.i32 (.var 16)) (.set 3 (.const (.int IntTy.i32 0))) .skip)))) .skip))))) .skip)))))))) .brk) (incJ 2)) := rfl

theorem sinkA {m : Mem} {lc : Locals} {cb cq : Nat} (hc : CtxAt m cb cq)
    (h0 : lc 0 = some (.ptr cb cq)) {v2 : Val} (h2 : lc 2 = some v2) (c : Nat)
    (hcl : c < 4294967296) (p1 p2 : Val) (ex : List Expr) (hex : ∀ e ∈ ex, EvA m lc e) :
    ∀ e ∈ ([.load .ptr (.field (.var 0) 8), .load .ptr (.field (.var 0) 0),
      .cast IntTy.u32 (.const (.int IntTy.i32 2)), .cast IntTy.u32 (.const (.int IntTy.i32 c)),
      .const p1, .const p2, .var 2] ++ ex), EvA m lc e := by
  intro e he
  simp only [List.cons_append, List.nil_append, List.mem_cons] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
  · exact EvA.ctx h0 hc 8 (by decide)
  · exact EvA.ctx h0 hc 0 (by decide)
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 2 (by decide))).any
  · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 c (by rw [pow_i32]; exact hcl))).any
  · exact EvA.const _
  · exact EvA.const _
  · exact EvA.var h2
  · exact hex e he

theorem EvI.ld_exact_i32 {m lc e} {b o : Nat} {blk : Block} {v : Nat}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hm : m b = some blk)
    (hq : o + 4 ≤ blk.length) (hv : v < 4294967296)
    (heq : List.take 4 (List.drop o blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) e) (.int IntTy.i32 v) :=
  evLoadIntAt lc m false e b o blk IntTy.i32 4 v he rfl hm hq hv heq

theorem evSignedIdx {m lc} (base : Expr) (L : Expr) (bf : Loc) (blk : Block) (v stride : Nat)
    (hb : EvE Gen.prog ⟨lc, m, false⟩ base (.ptr bf.b bf.o))
    (hL : EvE Gen.prog ⟨lc, m, false⟩ L (.int IntTy.i32 v)) (hv : v < 2147483648)
    (hq : bf.o + v * stride ≤ blk.length) (hm : m bf.b = some blk) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index base L stride) (.ptr bf.b (bf.o + v * stride)) :=
  evIndexPtrSignedExpr lc m false bf.b bf.o blk base L v v stride hb hL (by omega)
    (by rw [toInt_i32_eq v (by omega)]; simp [hv]) (by omega) hm

theorem evCast_u64_zero {m lc} : EvE Gen.prog ⟨lc, m, false⟩
    (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
  EvE.cast (EvE.const _) (by simp [evalCast, IntTy.i32, IntTy.u64, IntTy.toInt, IntTy.wrap, IntTy.modulus])

/-- `k != 0 && x > UINT64_MAX / k`. -/
theorem EvI.divGuard {m lc} (k : Nat) (X : Expr) {d : Nat} (hk : lc k = some (.int IntTy.u64 d))
    (hd : d < 2 ^ IntTy.u64.width) (hX : EvI m lc X IntTy.u64) :
    EvI m lc (.land (.bin .ne (some IntTy.u64) (.var k) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.bin .gt (some IntTy.u64) X (.bin .div (some IntTy.u64)
        (.const (.int IntTy.u64 18446744073709551615)) (.var k)))) IntTy.i32 := by
  have hne : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .ne (some IntTy.u64) (.var k) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (decide (d ≠ 0))) :=
    EvE.bin (EvE.var hk) evCast_u64_zero (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, show IntTy.u64.signed = false from rfl])
  obtain ⟨n0, hn0, hb0⟩ := boolVal_lt (decide (d ≠ 0))
  refine EvI.land (t := IntTy.i32) (t' := IntTy.i32) ⟨n0, hn0, by rw [← hb0]; exact hne⟩ (fun n en hn => ?_)
  · have := EvE.det en hne
    have hd0 : d ≠ 0 := by
      intro h0; subst h0; simp [boolVal] at this; exact hn this
    exact EvI.cmp .gt (by simp) hX
      (EvI.divU rfl (EvI.const _ _ (by rw [pow_u64]; decide)) (EvE.var hk) hd0)

/-- Re-assign a local whose invariant is "some `u64`". -/
theorem GoodC.set_u64 {m ks} (j : Nat) (e : Expr)
    (hk : ∀ p ∈ ks, p.1 = j → p.2 = IntV IntTy.u64)
    (he : ∀ lc, Has ks lc → EvI m lc e IntTy.u64) : GoodC m ks (.set j e) :=
  GoodC.set_keep j e (fun lc h => by
    obtain ⟨n, hn, ev⟩ := he lc h
    exact ⟨_, ev, fun p hp hj => by rw [hk p hp hj]; exact ⟨n, hn, rfl⟩⟩)

theorem rep_IntV {m lc} (d : Nat) (cb cq : Nat) (hc : CtxAt m cb cq)
    (h0 : lc 0 = some (.ptr cb cq)) (E1 E2 E3 E4 : Expr)
    (I1 : EvI m lc E1 IntTy.u64) (I2 : EvI m lc E2 IntTy.u64) (I3 : EvI m lc E3 IntTy.u64)
    (I4 : EvA m lc E4) :
    ∃ v, IntV IntTy.i32 v ∧ ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 65 [.var 0, E1, E2, E3, E4])
      .normal ⟨lc.upd d v, m, false⟩ := by
  obtain ⟨r, hr, hx⟩ := rep_range_call lc m d cb cq hc h0 E1 E2 E3 E4 I1 I2 I3 I4
  exact ⟨_, ⟨r, by rw [pow_i32]; omega, rfl⟩, hx⟩

theorem vr_l2 (m : Mem) (cb cq mp mq : Nat) (mblk : Block) (mo : Model)
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    GoodN m (KS0 cb cq mp mq)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop2) := by
  have hmb := hL.spec.hmb
  have hm := hL.spec.hm
  have A := hL.hAccR
  have BV := hL.hBVR
  rw [vr_loop2_eq]
  refine GoodN.loop 2 mo.accessors.length _ _ hL.spec.hacclen (by simp [KS0])
    (fun lc h => evModelCount m lc mp mq mblk 16 _ (h.eq (by simp [KS0])) hm (by omega)
      hL.spec.hacclen hL.spec.hacccount) (fun i hi => ?_)
  have hb := A.hbnd i hi
  obtain ⟨e16, e24, e36, e40, e48, e92, e88, e108, e104, e96, e184, e192⟩ := A.hamap i hi
  -- every list below contains these
  have g0 : ∀ ks lc, Has ks lc → (0, (· = Val.ptr cb cq)) ∈ ks → lc 0 = some (.ptr cb cq) :=
    fun ks lc h hk => h.eq hk
  have F7 : ∀ ks lc (o : Nat), Has ks lc →
      (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → o ≤ 196 →
      EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 7) o) (.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416 + o)) :=
    fun ks lc o h hk ho => evFieldE o (evVarP (h.eq hk)) A.hm (by omega)
  have F88 : ∀ ks lc (o : Nat), Has ks lc →
      (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → o ≤ 108 →
      EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var 7) 88) o)
        (.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416 + 88 + o)) :=
    fun ks lc o h hk ho => evFieldE o (F7 ks lc 88 h hk (by omega)) A.hm (by omega)
  have M1 : ∀ ks lc, Has ks lc → (1, (· = Val.ptr mp mq)) ∈ ks → lc 1 = some (.ptr mp mq) :=
    fun ks lc h hk => h.eq hk
  have CBV : ∀ ks lc, Has ks lc → (1, (· = Val.ptr mp mq)) ∈ ks →
      EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u32) (.field (.var 1) 64))
        (.int IntTy.u32 mo.bufferViews.length) :=
    fun ks lc h hk => evModelCount m lc mp mq mblk 64 _ (h.eq hk) hm (by omega)
      hL.spec.hbvlen hL.spec.hbvcount
  have BVP : ∀ ks lc, Has ks lc → (1, (· = Val.ptr mp mq)) ∈ ks → 0 < mo.bufferViews.length →
      EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 1) 56)) (.ptr hL.spec.bvbase.b hL.spec.bvbase.o) :=
    fun ks lc h hk h0 => evModelArr m lc mp mq mblk 56 _ (h.eq hk) hm (by omega)
      hL.spec.hbvbase (hL.spec.hbvptr (by omega))
  refine GoodC.intro 7 (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416)) _ _ (by simp [KS0])
    (fun lc h => ⟨_, rfl, evElemPtr m lc mp mq mblk 8 _ 416 i _ 2 (h.eq (by simp [KS0])) hm
      (by omega) hL.spec.haccbase (hL.spec.haccptr (by omega)) (h.eq (v := Val.int IntTy.u32 i) (by simp))
      A.hm (by omega)⟩) ?_
  -- S1: component type
  refine GoodC.seq (GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (EvI.call_i32 21 (Or.inl rfl) _
      (EvI.ld_i32 (F7 _ lc 36 h (by simp) (by omega)) A.hm (by omega))))
    (GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h => sinkA hc (h.eq (by simp [KS0]))
        (h.eq (v := Val.int IntTy.u32 i) (by simp)) 34 (by decide) _ _ _ (fun e he => by
          simp at he; subst he
          exact (EvI.ld_i32 (F7 _ lc 36 h (by simp) (by omega)) A.hm (by omega)).any)))
      (GoodC.seq (GoodC.set3 cb cq mp mq [(7, _), (2, _)] (by simp)) GoodC.cont)) GoodC.skip) ?_
  -- S2, S3: component size and count
  refine GoodC.callIntro 8 (IntV IntTy.i32) 11 _ _ (by simp [KS0]) (fun lc h => size_call 8 11
    (Or.inl rfl) _ (EvI.ld_i32 (F7 _ lc 36 h (by simp) (by omega)) A.hm (by omega))) ?_
  refine GoodC.callIntro 9 (IntV IntTy.i32) 12 _ _ (by simp [KS0]) (fun lc h => size_call 9 12
    (Or.inr rfl) _ (EvI.ld_i32 (F7 _ lc 48 h (by simp) (by omega)) A.hm (by omega))) ?_
  -- S4
  refine GoodC.seq (GoodC.ite IntTy.i32 (fun lc h => EvI.lor
      (EvI.cmp .le (by simp) (h.evi m (by simp)) (EvI.const IntTy.i32 0 (by decide)))
      (fun _ _ _ => EvI.cmp .le (by simp) (h.evi m (by simp)) (EvI.const IntTy.i32 0 (by decide))))
    (GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h => sinkA hc (h.eq (by simp [KS0]))
        (h.eq (v := Val.int IntTy.u32 i) (by simp)) 34 (by decide) _ _ _ (fun e he => by
          simp at he; subst he
          exact (EvI.ld_i32 (F7 _ lc 48 h (by simp) (by omega)) A.hm (by omega)).any)))
      (GoodC.seq (GoodC.set3 cb cq mp mq [(9, _), (8, _), (7, _), (2, _)] (by simp)) GoodC.cont))
    GoodC.skip) ?_
  -- S5: element size
  refine GoodC.intro 10 (IntV IntTy.u64) _ _ (by simp [KS0]) (fun lc h => by
    obtain ⟨n, hn, ev⟩ := EvI.arithU (m := m) (lc := lc) .mul (by simp) rfl
      (EvI.cast IntTy.u64 (h.evi m (k := 8) (t := IntTy.i32) (by simp)))
      (EvI.cast IntTy.u64 (h.evi m (k := 9) (t := IntTy.i32) (by simp)))
    exact ⟨_, ⟨n, hn, rfl⟩, ev⟩) ?_
  have Z : ∀ lc, EvI m lc (.cast IntTy.u64 (.const (.int IntTy.i32 0))) IntTy.u64 :=
    fun lc => EvI.cast IntTy.u64 (EvI.const IntTy.i32 0 (by decide))
  have MX : ∀ lc, EvI m lc (.const (.int IntTy.u64 18446744073709551615)) IntTy.u64 :=
    fun lc => EvI.const _ _ (by rw [pow_u64]; decide)
  have L40 : ∀ ks lc, Has ks lc → (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks →
      EvI m lc (.load (.int IntTy.u64) (.field (.var 7) 40)) IntTy.u64 :=
    fun ks lc h hk => EvI.ld_u64 (F7 ks lc 40 h hk (by omega)) A.hm (by omega)
  -- S6: the accessor's own bufferView range
  refine GoodC.seq (GoodC.ite_by (GlTF.wrap32 (mo.accessors[i]).bufferView < 2147483648 ∧
      GlTF.wrap32 (mo.accessors[i]).bufferView < mo.bufferViews.length)
    (fun lc h => evGuardIdx (w32 _) hL.spec.hbvlen
      (EvI.ld_exact_i32 (F7 _ lc 16 h (by simp) (by omega)) A.hm (by omega) (w32 _)
        (e16))
      (CBV _ lc h (by simp [KS0])))
    (fun hF => ?bv) (fun _ => GoodC.skip)) ?sp
  case bv =>
    have hvb := BV.hbnd _ hF.2
    refine GoodC.intro 6 (· = Val.ptr hL.spec.bvbase.b
        (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).bufferView * 128)) _ _ (by simp [KS0])
      (fun lc h => ⟨_, rfl, evSignedIdx _ _ _ _ _ 128 (BVP _ lc h (by simp [KS0]) (by omega))
        (EvI.ld_exact_i32 (F7 _ lc 16 h (by simp) (by omega)) A.hm (by omega) (w32 _)
          (e16))
        hF.1 (by omega) BV.hm⟩) ?_
    have F6 : ∀ ks lc (o : Nat), Has ks lc → (6, (· = Val.ptr hL.spec.bvbase.b
        (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).bufferView * 128))) ∈ ks → o ≤ 40 →
        EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 6) o) (.ptr hL.spec.bvbase.b
          (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).bufferView * 128 + o)) :=
      fun ks lc o h hk ho => evFieldE o (evVarP (h.eq hk)) BV.hm (by omega)
    refine GoodC.intro 11 (IntV IntTy.u64) _ _ (by simp [KS0]) (fun lc h => by
      obtain ⟨n, hn, ev⟩ := EvI.cond (EvI.ld_u32 (F6 _ lc 40 h (by simp) (by omega)) BV.hm (by omega))
        (EvI.cast IntTy.u64 (EvI.ld_u32 (F6 _ lc 40 h (by simp) (by omega)) BV.hm (by omega)))
        (h.evi m (k := 10) (t := IntTy.u64) (by simp))
      exact ⟨_, ⟨n, hn, rfl⟩, ev⟩) ?_
    refine GoodC.intro 13 (IntV IntTy.u64) _ _ (by simp [KS0])
      (fun lc h => ⟨_, ⟨0, by rw [pow_u64]; decide, rfl⟩, evCast_u64_zero⟩) ?_
    refine GoodC.intro 12 (IntV IntTy.u64) _ _ (by simp [KS0]) (fun lc h => by
      obtain ⟨n, hn, ev⟩ := EvI.cond (EvI.cmp .gt (by simp) (L40 _ lc h (by simp)) (Z lc))
        (EvI.arithU .sub (by simp) rfl (L40 _ lc h (by simp))
          (EvI.cast IntTy.u64 (EvI.const IntTy.u32 1 (by decide)))) (Z lc)
      exact ⟨_, ⟨n, hn, rfl⟩, ev⟩) ?_
    refine GoodC.ite IntTy.i32 (fun lc h => ?_) ?_ ?_
    · have I10 := h.evi m (k := 10) (t := IntTy.u64) (by simp)
      have I11 := h.evi m (k := 11) (t := IntTy.u64) (by simp)
      have I12 := h.evi m (k := 12) (t := IntTy.u64) (by simp)
      obtain ⟨w, hw, ⟨d, hd, rfl⟩⟩ := h.get (k := 12) (P := IntV IntTy.u64) (by simp)
      exact EvI.lor (EvI.cmp .lt (by simp) I11 I10) (fun _ _ _ =>
        EvI.land (EvI.cmp .gt (by simp) (L40 _ lc h (by simp)) (Z lc)) (fun _ _ _ =>
          EvI.lor (EvI.divGuard 12 _ hw hd I11) (fun _ _ _ =>
            EvI.cmp .gt (by simp) (EvI.arithU .mul (by simp) rfl I12 I11)
              (EvI.arithU .sub (by simp) rfl (MX lc) I10))))
    · exact GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h => sinkA hc (h.eq (by simp [KS0]))
        (h.eq (v := Val.int IntTy.u32 i) (by simp)) 34 (by decide) _ _ [] (by simp)))
        (GoodC.set3 cb cq mp mq [(12, _), (13, _), (11, _), (6, _), (10, _), (9, _), (8, _),
          (7, _), (2, _)] (by simp))
    refine GoodC.seq (GoodC.ite IntTy.i32 (fun lc h => EvI.cmp .gt (by simp) (L40 _ lc h (by simp))
        (Z lc))
      (GoodC.set_u64 13 _ (by
          intro p hp hj; simp [KS0] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp_all)
        (fun lc h => EvI.arithU .add (by simp) rfl
          (EvI.arithU .mul (by simp) rfl (h.evi m (k := 12) (t := IntTy.u64) (by simp))
            (h.evi m (k := 11) (t := IntTy.u64) (by simp)))
          (h.evi m (k := 10) (t := IntTy.u64) (by simp)))) GoodC.skip) ?_
    refine GoodC.callIntro 16 (IntV IntTy.i32) 65 _ _ (by simp [KS0])
      (fun lc h => rep_IntV 16 cb cq hc (h.eq (by simp [KS0])) _ _ _ _
        (EvI.ld_u64 (F7 _ lc 24 h (by simp) (by omega)) A.hm (by omega))
        (h.evi m (k := 13) (t := IntTy.u64) (by simp))
        (EvI.ld_u64 (F6 _ lc 32 h (by simp) (by omega)) BV.hm (by omega)) (EvA.const _)) ?_
    exact GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (h.evi m (k := 16) (t := IntTy.i32) (by simp)))
      (GoodC.set3 cb cq mp mq [(16, _), (12, _), (13, _), (11, _), (6, _), (10, _), (9, _), (8, _),
        (7, _), (2, _)] (by simp)) GoodC.skip
  case sp =>
    have F3 : ∀ ks lc (a b : Nat), Has ks lc →
        (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → a ≤ 96 → b ≤ 12 →
        EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.field (.var 7) 88) a) b)
          (.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416 + 88 + a + b)) :=
      fun ks lc a b h hk ha hb' => evFieldE b (F88 ks lc a h hk (by omega)) A.hm (by omega)
    have LDI : ∀ ks lc (a b : Nat), Has ks lc →
        (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → a ≤ 96 → b ≤ 12 →
        EvI m lc (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) a) b)) IntTy.i32 :=
      fun ks lc a b h hk ha hb' => EvI.ld_i32 (F3 ks lc a b h hk ha hb') A.hm (by omega)
    have LDU : ∀ ks lc (a b : Nat), Has ks lc →
        (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → a ≤ 96 → b ≤ 8 →
        EvI m lc (.load (.int IntTy.u64) (.field (.field (.field (.var 7) 88) a) b)) IntTy.u64 :=
      fun ks lc a b h hk ha hb' => EvI.ld_u64 (F3 ks lc a b h hk ha (by omega)) A.hm (by omega)
    have L88 : ∀ ks lc (o : Nat), Has ks lc →
        (7, (· = Val.ptr hL.spec.accbase.b (hL.spec.accbase.o + i * 416))) ∈ ks → o ≤ 4 →
        EvI m lc (.load (.int IntTy.i32) (.field (.field (.var 7) 88) o)) IntTy.i32 :=
      fun ks lc o h hk ho => EvI.ld_i32 (F88 ks lc o h hk (by omega)) A.hm (by omega)
    refine GoodC.ite IntTy.i32 (fun lc h => L88 _ lc 4 h (by simp) (by omega)) ?_ GoodC.skip
    refine GoodC.seq (GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (EvI.call45 _ _
        (L88 _ lc 0 h (by simp) (by omega)) (L40 _ lc h (by simp))))
      (GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h => sinkA hc (h.eq (by simp [KS0]))
          (h.eq (v := Val.int IntTy.u32 i) (by simp)) 34 (by decide) _ _ _ (fun e he => by
            simp at he; subst he; exact (L88 _ lc 0 h (by simp) (by omega)).any)))
        (GoodC.seq (GoodC.set3 cb cq mp mq [(10, _), (9, _), (8, _), (7, _), (2, _)] (by simp))
          GoodC.cont)) GoodC.skip) ?_
    refine GoodC.intro 14 (IntV IntTy.u64) _ _ (by simp [KS0]) (fun lc h => by
      obtain ⟨n, hn, ev⟩ := EvI.cast IntTy.u64 (L88 _ lc 0 h (by simp) (by omega))
      exact ⟨_, ⟨n, hn, rfl⟩, ev⟩) ?_
    refine GoodC.seq (GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (EvI.call_i32 22 (Or.inr rfl) _
        (LDI _ lc 8 12 h (by simp) (by omega) (by omega))))
      (GoodC.seq (GoodC.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h => sinkA hc (h.eq (by simp [KS0]))
          (h.eq (v := Val.int IntTy.u32 i) (by simp)) 34 (by decide) _ _ _ (fun e he => by
            simp at he; subst he; exact (LDI _ lc 8 12 h (by simp) (by omega) (by omega)).any)))
        (GoodC.set3 cb cq mp mq [(14, _), (10, _), (9, _), (8, _), (7, _), (2, _)] (by simp)))
      GoodC.skip) ?_
    refine GoodC.seq ?idx ?val
    case idx =>
      refine GoodC.ite_by (GlTF.wrap32 (mo.accessors[i]).sparse.indices.bufferView < 2147483648 ∧
          GlTF.wrap32 (mo.accessors[i]).sparse.indices.bufferView < mo.bufferViews.length)
        (fun lc h => evGuardIdx (w32 _) hL.spec.hbvlen
          (EvI.ld_exact_i32 (F3 _ lc 8 8 h (by simp) (by omega) (by omega)) A.hm (by omega) (w32 _)
            (by rw [show hL.spec.accbase.o + i * 416 + 88 + 8 + 8 = hL.spec.accbase.o + i * 416 + 104 by omega]; exact e104))
          (CBV _ lc h (by simp [KS0]))) (fun hF => ?_) (fun _ => GoodC.skip)
      have hvb := BV.hbnd _ hF.2
      refine GoodC.intro 6 (· = Val.ptr hL.spec.bvbase.b
          (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).sparse.indices.bufferView * 128)) _ _ (by simp [KS0])
        (fun lc h => ⟨_, rfl, evSignedIdx _ _ _ _ _ 128 (BVP _ lc h (by simp [KS0]) (by omega))
          (EvI.ld_exact_i32 (F3 _ lc 8 8 h (by simp) (by omega) (by omega)) A.hm (by omega) (w32 _)
            (by rw [show hL.spec.accbase.o + i * 416 + 88 + 8 + 8 = hL.spec.accbase.o + i * 416 + 104 by omega]; exact e104))
          hF.1 (by omega) BV.hm⟩) ?_
      refine GoodC.callIntro 15 (IntV IntTy.i32) 11 _ _ (by simp [KS0]) (fun lc h => size_call 15 11
        (Or.inl rfl) _ (LDI _ lc 8 12 h (by simp) (by omega) (by omega))) ?_
      refine GoodC.ite IntTy.i32 (fun lc h => ?_)
        (GoodC.set3 cb cq mp mq [(15, _), (6, _), (14, _), (10, _), (9, _), (8, _), (7, _), (2, _)]
          (by simp)) ?_
      · obtain ⟨w, hw, ⟨d, hd, rfl⟩⟩ := h.get (k := 14) (P := IntV IntTy.u64) (by simp)
        exact EvI.lor (EvI.cmp .le (by simp) (h.evi m (k := 15) (t := IntTy.i32) (by simp))
            (EvI.const IntTy.i32 0 (by decide)))
          (fun _ _ _ => EvI.divGuard 14 _ hw hd
            (EvI.cast IntTy.u64 (h.evi m (k := 15) (t := IntTy.i32) (by simp))))
      refine GoodC.callIntro 16 (IntV IntTy.i32) 65 _ _ (by simp [KS0])
        (fun lc h => rep_IntV 16 cb cq hc (h.eq (by simp [KS0])) _ _ _ _
          (LDU _ lc 8 0 h (by simp) (by omega) (by omega))
          (EvI.arithU .mul (by simp) rfl (h.evi m (k := 14) (t := IntTy.u64) (by simp))
            (EvI.cast IntTy.u64 (h.evi m (k := 15) (t := IntTy.i32) (by simp))))
          (EvI.ld_u64 (evFieldE 32 (evVarP (h.eq (k := 6) (v := Val.ptr hL.spec.bvbase.b
            (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).sparse.indices.bufferView * 128)) (by simp))) BV.hm (by omega))
            BV.hm (by omega)) (EvA.const _)) ?_
      exact GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (h.evi m (k := 16) (t := IntTy.i32) (by simp)))
        (GoodC.set3 cb cq mp mq [(16, _), (15, _), (6, _), (14, _), (10, _), (9, _), (8, _),
          (7, _), (2, _)] (by simp)) GoodC.skip
    case val =>
      refine GoodC.ite_by (GlTF.wrap32 (mo.accessors[i]).sparse.values.bufferView < 2147483648 ∧
          GlTF.wrap32 (mo.accessors[i]).sparse.values.bufferView < mo.bufferViews.length)
        (fun lc h => evGuardIdx (w32 _) hL.spec.hbvlen
          (EvI.ld_exact_i32 (F3 _ lc 96 0 h (by simp) (by omega) (by omega)) A.hm (by omega) (w32 _)
            (by rw [show hL.spec.accbase.o + i * 416 + 88 + 96 + 0 = hL.spec.accbase.o + i * 416 + 184 by omega]; exact e184))
          (CBV _ lc h (by simp [KS0]))) (fun hF => ?_) (fun _ => GoodC.skip)
      have hvb := BV.hbnd _ hF.2
      refine GoodC.intro 6 (· = Val.ptr hL.spec.bvbase.b
          (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).sparse.values.bufferView * 128)) _ _ (by simp [KS0])
        (fun lc h => ⟨_, rfl, evSignedIdx _ _ _ _ _ 128 (BVP _ lc h (by simp [KS0]) (by omega))
          (EvI.ld_exact_i32 (F3 _ lc 96 0 h (by simp) (by omega) (by omega)) A.hm (by omega) (w32 _)
            (by rw [show hL.spec.accbase.o + i * 416 + 88 + 96 + 0 = hL.spec.accbase.o + i * 416 + 184 by omega]; exact e184))
          hF.1 (by omega) BV.hm⟩) ?_
      refine GoodC.ite IntTy.i32 (fun lc h => ?_)
        (GoodC.set3 cb cq mp mq [(6, _), (14, _), (10, _), (9, _), (8, _), (7, _), (2, _)]
          (by simp)) ?_
      · obtain ⟨w, hw, ⟨d, hd, rfl⟩⟩ := h.get (k := 14) (P := IntV IntTy.u64) (by simp)
        exact EvI.divGuard 14 _ hw hd (h.evi m (k := 10) (t := IntTy.u64) (by simp))
      refine GoodC.callIntro 16 (IntV IntTy.i32) 65 _ _ (by simp [KS0])
        (fun lc h => rep_IntV 16 cb cq hc (h.eq (by simp [KS0])) _ _ _ _
          (LDU _ lc 96 8 h (by simp) (by omega) (by omega))
          (EvI.arithU .mul (by simp) rfl (h.evi m (k := 14) (t := IntTy.u64) (by simp))
            (h.evi m (k := 10) (t := IntTy.u64) (by simp)))
          (EvI.ld_u64 (evFieldE 32 (evVarP (h.eq (k := 6) (v := Val.ptr hL.spec.bvbase.b
            (hL.spec.bvbase.o + GlTF.wrap32 (mo.accessors[i]).sparse.values.bufferView * 128)) (by simp))) BV.hm (by omega))
            BV.hm (by omega)) (EvA.const _)) ?_
      exact GoodC.ite IntTy.i32 (fun lc h => EvI.lnot (h.evi m (k := 16) (t := IntTy.i32) (by simp)))
        (GoodC.set3 cb cq mp mq [(16, _), (6, _), (14, _), (10, _), (9, _), (8, _),
          (7, _), (2, _)] (by simp)) GoodC.skip


theorem vr_body_eq : Gen.tg3__validate_resources.body =
    .seq (.set 3 (.const (.int IntTy.i32 1)))
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop0)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop1)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_resources_loop2)
      (.seq (.call (some 4) 24 [(.var 1)])
      (.seq (.ite (.land (.un .lnot IntTy.i32 (.var 4)) (.var 3))
          (.sink [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
            (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 3808)), (.const .null),
            (.cast IntTy.i64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .skip)
        (.ret (some (.land (.var 3) (.var 4))))))))) := rfl

/-- Statement call `d = tg3__ranges_ok(m)` from a writable context. -/
theorem ranges_ok_stmt (lc : Locals) (m : Mem) (d : Nat) (mp mq : Nat) (mblk : Block) (mo : Model)
    (h1 : lc 1 = some (.ptr mp mq)) (hL : ModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 24 [.var 1]) .normal
      ⟨lc.upd d (.int IntTy.i32 (if Validate.rangesOk mo then 1 else 0)), m, false⟩ := by
  obtain ⟨st', hx, hm', _⟩ := ranges_ok_correct
      (loc := frameLocals [0] [.ptr mp mq]) (m := m) (ro := false)
      (mp := mp) (mq := mq) (mblk := mblk)
      (bbase := hL.spec.bufbase) (bblk := hL.spec.bufblk)
      (bvbase := hL.spec.bvbase) (bvblk := hL.spec.bvblk)
      (accbase := hL.spec.accbase) (ablk := hL.spec.accblk) (mo := mo)
      (h0 := frameLocals_one0 _) (hm := hL.spec.hm)
      (hmblk := by have := hL.spec.hmb; omega)
      (hbptr := hL.spec.hbufptr) (hbbase := hL.spec.hbufbase)
      (hbcount := hL.spec.hbufcount) (hblen32 := hL.spec.hbuflen) (hbufs := hL.hBufR)
      (hvptr := hL.spec.hbvptr) (hvbase := hL.spec.hbvbase)
      (hvcount := hL.spec.hbvcount) (hvlen32 := hL.spec.hbvlen) (hbvs := hL.hBVR)
      (haptr := hL.spec.haccptr) (habase := hL.spec.haccbase)
      (hacount := hL.spec.hacccount) (halen32 := hL.spec.hacclen) (haccs := hL.hAccR)
  have := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 24)
    (fn := Gen.tg3__ranges_ok) (EvArgs.cons (EvE.var h1) EvArgs.nil) rfl rfl hx
  rw [hm'] at this
  exact this

theorem validate_resources_correct (lc : Locals) (m : Mem) (cb cq mp mq : Nat) (mblk : Block)
    (mo : Model) (h0 : lc 0 = some (.ptr cb cq)) (h1 : lc 1 = some (.ptr mp mq))
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    ∃ v lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__validate_resources.body (.ret (some v))
      ⟨lc', m, false⟩ := by
  have hs := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3) (EvE.const (.int IntTy.i32 1))
  have hH : Has (KS0 cb cq mp mq) (lc.upd 3 (.int IntTy.i32 1)) := by
    intro p hp; simp [KS0] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨_, by simp [Locals.upd, h0], rfl⟩
    · exact ⟨_, by simp [Locals.upd, h1], rfl⟩
    · exact ⟨_, by simp [Locals.upd], 1, by decide, rfl⟩
  obtain ⟨lc0, hx0, hH0⟩ := vr_l0 m cb cq mp mq mblk mo hc hL _ hH
  obtain ⟨lc1, hx1, hH1⟩ := vr_l1 m cb cq mp mq mblk mo hc hL _ hH0
  obtain ⟨lc3, hx2, hH3⟩ := vr_l2 m cb cq mp mq mblk mo hc hL _ hH1
  have hr := ranges_ok_stmt lc3 m 4 mp mq mblk mo (hH3.eq (by simp [KS0])) hL
  have hH4 : Has ((4, IntV IntTy.i32) :: KS0 cb cq mp mq)
      (lc3.upd 4 (.int IntTy.i32 (if Validate.rangesOk mo then 1 else 0))) :=
    hH3.cons_upd 4 _ _ (by split <;> exact ⟨_, by decide, rfl⟩) (by simp [KS0])
  have G5 : GoodN m ((4, IntV IntTy.i32) :: KS0 cb cq mp mq)
      (.ite (.land (.un .lnot IntTy.i32 (.var 4)) (.var 3))
          (.sink [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
            (.cast IntTy.u32 (.const (.int IntTy.i32 34))), (.const (.ptr 4096 3808)), (.const .null),
            (.cast IntTy.i64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]) .skip) :=
    GoodN.ite IntTy.i32 (fun lc h =>
      EvI.land (EvI.lnot (h.evi m (k := 4) (t := IntTy.i32) (by simp)))
        (fun _ _ _ => h.evi m (k := 3) (t := IntTy.i32) (by simp [KS0])))
    (GoodN.sink _ (fun lc h => hc.errE (h.eq (by simp [KS0]))) (fun lc h e he => by
      have h0' : lc 0 = some (.ptr cb cq) := h.eq (by simp [KS0])
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact EvA.ctx h0' hc 8 (by decide)
      · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 2 (by decide))).any
      · exact (EvI.cast IntTy.u32 (EvI.const IntTy.i32 34 (by decide))).any
      · exact EvA.const _
      · exact EvA.const _
      · exact ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩)) GoodN.skip
  obtain ⟨lc5, h5, hH5⟩ := G5 _ hH4
  obtain ⟨n, -, ev⟩ := EvI.land (m := m) (lc := lc5) (t := IntTy.i32) (t' := IntTy.i32)
    (hH5.evi m (k := 3) (t := IntTy.i32) (by simp [KS0]))
    (fun _ _ _ => hH5.evi m (k := 4) (t := IntTy.i32) (by simp))
  rw [vr_body_eq]
  exact ⟨_, lc5, ExS.seq hs (ExS.seq hx0 (ExS.seq hx1 (ExS.seq hx2 (ExS.seq hr
    (ExS.seq h5 (ExS.ret ev))))))⟩

theorem validate_resources_call (lc : Locals) (m : Mem) (args : List Expr) (cb cq mp mq : Nat)
    (mblk : Block) (mo : Model)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb cq, .ptr mp mq])
    (hc : CtxAt m cb cq) (hL : ModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 66 args) .normal ⟨lc, m, false⟩ := by
  obtain ⟨v, lc', hb⟩ := validate_resources_correct (frameLocals [0, 1] [.ptr cb cq, .ptr mp mq]) m
    cb cq mp mq mblk mo rfl rfl hc hL
  exact ExS.call_ret (fn := Gen.tg3__validate_resources) hargs rfl rfl hb


end GlTF.C.Proofs
