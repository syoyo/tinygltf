/-
  The checks on the names of external files: `tg3__uri_is_safe` and
  `tg3__dir_len`.
-/
import GlTF.C.Proofs.T3Data
import GlTF.C.Proofs.T5Query
import GlTF.FromJsonModel

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### Truth of conditions -/

/-- `e` evaluates to a value that is true exactly if `P`. -/
def TE (s : State) (e : Expr) (P : Prop) : Prop :=
  ∃ v b, EvE Gen.prog s e v ∧ truthy v = .ok b ∧ (b = true ↔ P)

namespace TE
variable {s : State} {a b : Expr} {P Q : Prop}

theorem bool {e : Expr} {x : Bool} (h : EvE Gen.prog s e (boolVal x)) (hx : x = true ↔ P) : TE s e P :=
  ⟨_, x, h, truthy_boolVal x, hx⟩

theorem congr (h : TE s a P) (hx : P ↔ Q) : TE s a Q := by
  obtain ⟨v, x, h1, h2, h3⟩ := h; exact ⟨v, x, h1, h2, h3.trans hx⟩

theorem ptr {x y : Nat} (h : EvE Gen.prog s a (.ptr x y)) : TE s a True := ⟨_, true, h, rfl, by simp⟩
theorem null (h : EvE Gen.prog s a .null) : TE s a False := ⟨_, false, h, rfl, by simp⟩

theorem lnot (h : TE s a P) : TE s (.un .lnot IntTy.i32 a) (¬ P) := by
  obtain ⟨v, x, h1, h2, h3⟩ := h
  refine bool (x := !x) (EvE.un h1 (by simp only [evalUn, h2]; rfl)) ?_
  rw [← h3]; cases x <;> simp

theorem land (h : TE s a P) (h' : P → TE s b Q) : TE s (.land a b) (P ∧ Q) := by
  obtain ⟨v, x, h1, h2, h3⟩ := h
  cases x with
  | false => exact bool (EvE.land_false h1 h2) (by simp only [Bool.false_eq_true, false_iff] at h3 ⊢; exact fun h => h3 h.1)
  | true =>
    have hP := h3.1 rfl
    obtain ⟨v', x', h1', h2', h3'⟩ := h' hP
    exact bool (EvE.land_true h1 h2 h1' h2') (h3'.trans ⟨fun h => ⟨hP, h⟩, fun h => h.2⟩)

theorem lor (h : TE s a P) (h' : ¬ P → TE s b Q) : TE s (.lor a b) (P ∨ Q) := by
  obtain ⟨v, x, h1, h2, h3⟩ := h
  cases x with
  | true => exact bool (EvE.lor_true h1 h2) (by simp [h3.1 rfl])
  | false =>
    have hP : ¬ P := by simpa using h3
    obtain ⟨v', x', h1', h2', h3'⟩ := h' hP
    exact bool (EvE.lor_false h1 h2 h1' h2') (h3'.trans ⟨Or.inr, fun h => h.resolve_left hP⟩)

theorem ite {st st' : Stmt} {o : Outcome} {s' : State} (h : TE s a P) (hp : P → ExS Gen.prog s st o s')
    (hn : ¬ P → ExS Gen.prog s st' o s') : ExS Gen.prog s (.ite a st st') o s' := by
  obtain ⟨v, x, h1, h2, h3⟩ := h
  cases x with
  | true => exact ExS.ite (bc := true) h1 h2 (hp (h3.1 rfl))
  | false => exact ExS.ite (bc := false) h1 h2 (hn (by simpa using h3))

/-- The truth value, for `Goal.guard` and `Goal.ite`. -/
theorem get (h : TE s a P) : ∃ v b, EvE Gen.prog s a v ∧ truthy v = .ok b ∧ (b = true ↔ P) := h
end TE

/-! ### Loops with a 32-bit counter -/

def forU (vi : Nat) (nE : Expr) (body : Stmt) : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u32) (.var vi) nE) body .brk)
    (.set vi (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var vi)) (.const (.int IntTy.u32 1)))))

theorem cast_u32 {n : Nat} (h : n < 4294967296) : evalCast IntTy.u32 (.int IntTy.u32 n) = .ok (.int IntTy.u32 n) := by
  have : IntTy.wrap IntTy.u32 (n : Int) = n := by
    simp only [IntTy.wrap, IntTy.u32, IntTy.modulus]; omega
  simp only [evalCast, IntTy.toInt]
  simp [IntTy.u32] at this ⊢; exact this

theorem add_u32 {a b : Nat} (h : a + b < 4294967296) :
    evalBin .add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) = .ok (.int IntTy.u32 (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt (show a < 4294967296 by omega), Nat.mod_eq_of_lt (show b < 4294967296 by omega), Nat.mod_eq_of_lt h]

theorem sub_u32 {a b : Nat} (h : a < 4294967296) (hb : b ≤ a) :
    evalBin .sub (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b) = .ok (.int IntTy.u32 (a - b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show b < 4294967296 by omega)]
  omega

theorem for_u32 {vi n : Nat} {nE : Expr} {body : Stmt} {I : Nat → State → Prop} {R : Val → State → Prop}
    (hn : n < 4294967296) (hi : ∀ i s, I i s → s.locals vi = some (.int IntTy.u32 i) ∧ EvE Gen.prog s nE (.int IntTy.u32 n))
    (step : ∀ i s, i < n → I i s →
      (∃ s', ExS Gen.prog s body .normal s' ∧ s'.locals vi = some (.int IntTy.u32 i) ∧
        I (i + 1) { s' with locals := s'.locals.upd vi (.int IntTy.u32 (i + 1)) }) ∨
      ∃ v s', ExS Gen.prog s body (.ret (some v)) s' ∧ R v s') :
    ∀ k i s, i + k = n → I i s →
      (∃ s', ExS Gen.prog s (forU vi nE body) .normal s' ∧ I n s') ∨
      ∃ v s', ExS Gen.prog s (forU vi nE body) (.ret (some v)) s' ∧ R v s' := by
  intro k
  induction k with
  | zero =>
    intro i s hk h
    obtain rfl : i = n := by omega
    obtain ⟨h1, h2⟩ := hi _ _ h
    exact Or.inl ⟨s, ExS.loop_brk (ExS.ite (bc := false) (EvE.bin (EvE.var h1) h2 (evalBin_lt_u32 _ _ hn hn))
      (by simp [truthy_boolVal]) ExS.brk), h⟩
  | succ k ih =>
    intro i s hk h
    obtain ⟨h1, h2⟩ := hi _ _ h
    have hin : i < n := by omega
    have hc : ∀ {o s'}, ExS Gen.prog s body o s' → ExS Gen.prog s (.ite (.bin .lt (some IntTy.u32) (.var vi) nE) body .brk) o s' := fun x =>
      ExS.ite (bc := true) (EvE.bin (EvE.var h1) h2 (evalBin_lt_u32 _ _ (by omega) hn)) (by simp [truthy_boolVal, hin]) x
    rcases step i s hin h with ⟨s1, x, g1, g2⟩ | ⟨v, s1, x, g⟩
    · have hs : ExS Gen.prog s1 (.set vi (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var vi)) (.const (.int IntTy.u32 1)))))
          .normal { s1 with locals := s1.locals.upd vi (.int IntTy.u32 (i + 1)) } :=
        ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var g1) (cast_u32 (by omega))) (EvE.const _) (add_u32 (by omega))) (cast_u32 (by omega)))
      rcases ih (i + 1) _ (by omega) g2 with ⟨s2, x2, g⟩ | ⟨v, s2, x2, g⟩
      · exact Or.inl ⟨s2, ExS.loop_next (hc x) (Or.inl rfl) hs x2, g⟩
      · exact Or.inr ⟨v, s2, ExS.loop_next (hc x) (Or.inl rfl) hs x2, g⟩
    · exact Or.inr ⟨v, s1, ExS.loop_ret (hc x), g⟩

/-! ### Characters -/

def chr (c : UInt8) : Nat := IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 c.toNat)

theorem toInt_chr (c : UInt8) : IntTy.toInt IntTy.i32 (chr c) = if c.toNat < 128 then (c.toNat : Int) else (c.toNat : Int) - 256 := by
  have hc := c.toNat_lt
  unfold chr; rw [int32_wrap_i8_value _ hc]
  split <;> simp only [IntTy.toInt, IntTy.i32, IntTy.modulus] <;> simp <;> omega

theorem toInt_small {k : Nat} (hk : k < 128) : IntTy.toInt IntTy.i32 k = k := by
  simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]; simp; omega

private theorem binI {op : BinOp} {a b : Nat} : evalBin op (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
    evalBinInt op IntTy.i32 (.int IntTy.i32 a) (.int IntTy.i32 b) := by
  cases op <;> rfl

private theorem fin' {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (pure (Val.int IntTy.i32 (if decide P = true then 1 else 0)) : Res Val) = .ok (boolVal (decide Q)) := by
  by_cases hq : Q <;> simp [h, hq, boolVal, pure]

private theorem chr_eq (k : UInt8) (hk : k.toNat < 128) (c : UInt8) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 (chr c)) (.int IntTy.i32 k.toNat) = .ok (boolVal (decide (c = k))) := by
  have hc := c.toNat_lt
  have h1 := toInt_chr c
  have h2 := toInt_small hk
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf, Bool.false_or, Bool.false_eq_true, if_false, Res.bind_ok, Res.bind_eq,
    show IntTy.i32.signed = true from rfl, if_true, h1, h2]
  exact fin' (by rw [← UInt8.toNat_inj]; split <;> omega)

variable {lc : Locals} {m : Mem} {ro : Bool}

/-- `(int)p[i]` for a string `p` of `n` bytes. -/
theorem ev_chr {pE iE : Expr} {b o i : Nat} {u : Bytes} {blk : Block} {t : IntTy} (hp : EvE Gen.prog ⟨lc, m, ro⟩ pE (.ptr b o))
    (hi : EvE Gen.prog ⟨lc, m, ro⟩ iE (.int t i)) (ht : t.toInt i = i) (hm : m b = some blk)
    (hu : o + u.length ≤ blk.length ∧ (blk.drop o).take u.length = u) (hin : i < u.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.load (.int IntTy.i8) (.index pE iE 1))) (.int IntTy.i32 (chr (u.getD i 0))) := by
  have hb : blk[o + i]? = some (u.getD i 0) := by
    have := congrArg (·[i]?) hu.2
    simp only [List.getElem?_take, hin, if_true, List.getElem?_drop] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]; rfl
  have hu1 := hu.1
  refine EvE.cast (EvE.load (EvE.index (r := .ptr b (o + i)) hp hi ?_) (load_i8_byte m b blk _ _ hm (by omega) hb)) (evalCast_i32_i8 _ (UInt8.toNat_lt _))
  by_cases hs : t.signed = true
  · simp only [hs, if_true, ht, ptrAdd, hm]
    rw [if_pos (by omega)]; congr 2; omega
  · simp only [hs, ptrAddN, hm, Bool.false_eq_true, if_false, Nat.mul_one]
    rw [if_pos (by omega)]

theorem te_eq {e : Expr} {c : UInt8} (k : UInt8) (hk : k.toNat < 128) (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.int IntTy.i32 (chr c))) :
    TE ⟨lc, m, ro⟩ (.bin .eq (some IntTy.i32) e (.const (.int IntTy.i32 k.toNat))) (c = k) :=
  TE.bool (EvE.bin he (EvE.const _) (chr_eq k hk c)) (by simp)

theorem te_ne {e : Expr} {c : UInt8} (k : UInt8) (hk : k.toNat < 128) (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.int IntTy.i32 (chr c))) :
    TE ⟨lc, m, ro⟩ (.bin .ne (some IntTy.i32) e (.const (.int IntTy.i32 k.toNat))) (c ≠ k) := by
  have hc := c.toNat_lt
  have h1 := toInt_chr c
  have h2 := toInt_small hk
  refine TE.bool (x := decide (c ≠ k)) (EvE.bin he (EvE.const _) ?_) (by simp)
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf, Bool.false_or, Bool.false_eq_true, if_false, Res.bind_ok, Res.bind_eq,
    show IntTy.i32.signed = true from rfl, if_true, h1, h2]
  exact fin' (by rw [show c ≠ k ↔ c.toNat ≠ k.toNat from not_congr UInt8.toNat_inj.symm]; split <;> omega)

theorem te_ge {e : Expr} {c : UInt8} {k : Nat} (h0 : 0 < k) (hk : k < 128) (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.int IntTy.i32 (chr c))) :
    TE ⟨lc, m, ro⟩ (.bin .ge (some IntTy.i32) e (.const (.int IntTy.i32 k))) (k ≤ c.toNat ∧ c.toNat < 128) := by
  have hc := c.toNat_lt
  refine TE.bool (x := decide (k ≤ c.toNat ∧ c.toNat < 128)) (EvE.bin he (EvE.const _) ?_) (by simp)
  have h1 := toInt_chr c
  have h2 := toInt_small hk
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf, Bool.false_or, Bool.false_eq_true, if_false, Res.bind_ok, Res.bind_eq,
    show IntTy.i32.signed = true from rfl, if_true, h1, h2]
  exact fin' (by split <;> omega)

theorem te_le {e : Expr} {c : UInt8} {k : Nat} (hk : k < 128) (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.int IntTy.i32 (chr c))) :
    TE ⟨lc, m, ro⟩ (.bin .le (some IntTy.i32) e (.const (.int IntTy.i32 k))) (c.toNat ≤ k ∨ 128 ≤ c.toNat) := by
  have hc := c.toNat_lt
  refine TE.bool (x := decide (c.toNat ≤ k ∨ 128 ≤ c.toNat)) (EvE.bin he (EvE.const _) ?_) (by simp)
  have h1 := toInt_chr c
  have h2 := toInt_small hk
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf, Bool.false_or, Bool.false_eq_true, if_false, Res.bind_ok, Res.bind_eq,
    show IntTy.i32.signed = true from rfl, if_true, h1, h2]
  exact fin' (by split <;> omega)

theorem te_u32eq {a b : Expr} {x y : Nat} (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u32 x)) (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) : TE ⟨lc, m, ro⟩ (.bin .eq (some IntTy.u32) a b) (x = y) :=
  TE.bool (x := decide (x = y)) (EvE.bin ha hb (by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, boolVal])) (by simp)

theorem te_u32ge {a b : Expr} {x y : Nat} (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u32 x)) (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) : TE ⟨lc, m, ro⟩ (.bin .ge (some IntTy.u32) a b) (y ≤ x) :=
  TE.bool (x := decide (x ≥ y)) (EvE.bin ha hb (evalBin_ge_u32 _ _ hx hy)) (by simp)

theorem te_u32gt {a b : Expr} {x y : Nat} (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u32 x)) (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) : TE ⟨lc, m, ro⟩ (.bin .gt (some IntTy.u32) a b) (y < x) :=
  TE.bool (x := decide (x > y)) (EvE.bin ha hb (evalBin_gt_u32 _ _ hx hy)) (by simp)

theorem ev0u32 {s : State} : EvE Gen.prog s (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) := EvE.cast (EvE.const _) rfl

/-! ### `tg3__uri_is_safe` -/

/-- The bytes `u` at `p`; null is possible for no bytes only. -/
def StrIn (m : Mem) (p : Val) (u : Bytes) : Prop :=
  (u = [] ∧ p = .null) ∨ ∃ b o blk, p = .ptr b o ∧ m b = some blk ∧ o + u.length ≤ blk.length ∧ (blk.drop o).take u.length = u

theorem uri_safe_body {u : Bytes} {p : Val} (hp : StrIn m p u) (hu : u.length < 4294967296) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .int IntTy.u32 u.length], m, ro⟩ Gen.tg3__uri_is_safe.body
      (.ret (some (boolVal (decide (uriSafe u))))) s' := by
  generalize hl0 : frameLocals [0, 1] [p, .int IntTy.u32 u.length] = l0
  have a0 : l0 0 = some p := by rw [← hl0]; rfl
  have a1 : l0 1 = some (.int IntTy.u32 u.length) := by rw [← hl0]; rfl
  have ret0 : ∀ {s : State}, ¬ uriSafe u → ExS Gen.prog s (.ret (some (.const (.int IntTy.i32 0)))) (.ret (some (boolVal (decide (uriSafe u))))) s :=
    fun h => by rw [decide_eq_false h]; exact ExS.ret (EvE.const _)
  unfold Gen.tg3__uri_is_safe
  have t0 : TE ⟨l0, m, ro⟩ (.lor (.un .lnot IntTy.i32 (.var 0)) (.bin .eq (some IntTy.u32) (.var 1) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) (u = []) := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨b, o, blk, rfl, hm, hb⟩
    · exact (TE.lor (TE.null (EvE.var a0)).lnot (Q := True) fun h => absurd not_false h).congr (by simp)
    · exact (TE.lor (TE.ptr (EvE.var a0)).lnot fun _ => te_u32eq (EvE.var a1) ev0u32 hu (by decide)).congr (by simp)
  by_cases hne : u = []
  · obtain ⟨v, b, h1, h2, h3⟩ := t0
    obtain rfl := h3.2 hne
    exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) h1 h2 (ret0 fun h => h.1 hne))⟩
  rcases hp with ⟨h, _⟩ | ⟨b, o, blk, rfl, hm, hb⟩
  · exact absurd h hne
  have hpos : 0 < u.length := List.length_pos_iff.2 hne
  have x0 := t0.ite (st := .ret (some (.const (.int IntTy.i32 0)))) (st' := .skip) (fun h => absurd h hne) fun _ => ExS.skip
  -- no NUL
  let I : Nat → State → Prop := fun i s => s = ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩
  have hI : ∀ i s, I i s → s.locals 2 = some (.int IntTy.u32 i) ∧ EvE Gen.prog s (.var 1) (.int IntTy.u32 u.length) := by
    rintro i s rfl; exact ⟨by simp [Locals.upd], EvE.var (by simp [Locals.upd, a1])⟩
  have cr : ∀ {i : Nat} {e : Expr} {t : IntTy} {k : Nat}, EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ e (.int t k) → t.toInt k = k → k < u.length →
      EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) e 1))) (.int IntTy.i32 (chr (u.getD k 0))) :=
    fun h1 h2 h3 => ev_chr (EvE.var (by simp [Locals.upd, a0])) h1 h2 hm hb h3
  have tu : ∀ k, IntTy.toInt IntTy.u32 k = k := fun k => by simp [IntTy.toInt, IntTy.u32]
  have upd2 : ∀ i j : Nat, (l0.upd 2 (.int IntTy.u32 i)).upd 2 (.int IntTy.u32 j) = l0.upd 2 (.int IntTy.u32 j) := fun i j => by
    funext x; by_cases h : x = 2 <;> simp [Locals.upd, h]
  have L0 := for_u32 (vi := 2) (n := u.length) (nE := .var 1)
    (body := .ite (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.var 2) 1))) (.const (.int IntTy.i32 0)))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    (I := fun i s => I i s ∧ ∀ j, j < i → u.getD j 0 ≠ 0) (R := fun v s => v = boolVal (decide (uriSafe u))) hu (fun i s h => hI i s h.1)
    (by
      rintro i s hi ⟨rfl, hz⟩
      have t := te_eq 0 (by decide) (cr (i := i) (e := .var 2) (EvE.var (by simp [Locals.upd])) (tu i) hi)
      by_cases h : u.getD i 0 = 0
      · exact Or.inr ⟨_, _, t.ite (fun _ => ret0 fun hs => hs.2.1 i hi h) (fun h' => absurd h h'), rfl⟩
      · refine Or.inl ⟨_, t.ite (fun h' => absurd h' h) (fun _ => ExS.skip), by simp [Locals.upd], by simp only [upd2]; rfl, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hz j hj
        · exact h)
    u.length 0 ⟨l0.upd 2 (.int IntTy.u32 0), m, ro⟩ (by omega) ⟨rfl, by omega⟩
  have xs : ∀ {lc}, ExS Gen.prog ⟨lc, m, ro⟩ (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal ⟨lc.upd 2 (.int IntTy.u32 0), m, ro⟩ := ExS.set ev0u32
  rcases L0 with ⟨s1, y1, rfl, hz⟩ | ⟨v, s1, y1, rfl⟩
  rotate_left
  · exact ⟨_, ExS.seq x0 (ExS.seq_ret (ExS.seq xs y1))⟩
  -- not absolute
  have e0 : ∀ {i : Nat}, EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
  have c0 := cr (i := u.length) e0 rfl hpos
  have t1 := TE.lor (te_eq 47 (by decide) c0) fun _ => te_eq 92 (by decide) c0
  by_cases hs : isSep (u.getD 0 0)
  · obtain ⟨v, b, h1, h2, h3⟩ := t1
    obtain rfl := h3.2 hs
    exact ⟨_, ExS.seq x0 (ExS.seq (ExS.seq xs y1) (ExS.seq_ret (ExS.ite (bc := true) h1 h2 (ret0 fun h => h.2.2.1 hs))))⟩
  have x1 := t1.ite (st := .ret (some (.const (.int IntTy.i32 0)))) (st' := .skip) (fun h => absurd h hs) fun _ => ExS.skip
  have t2 := TE.land (TE.land (te_u32ge (ro := ro) (lc := l0.upd 2 (.int IntTy.u32 u.length)) (m := m) (a := .var 1) (b := .cast IntTy.u32 (.const (.int IntTy.i32 2)))
      (EvE.var (by simp [Locals.upd, a1])) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 2 (by decide))) hu (by decide))
      fun h => te_eq 58 (by decide) (cr (i := u.length) (EvE.const (.int IntTy.i32 1)) rfl (show 1 < _ by omega)))
    fun _ => TE.lor (TE.land (te_ge (k := 65) (by decide) (by decide) c0) fun _ => te_le (k := 90) (by decide) c0) fun _ =>
      TE.land (te_ge (k := 97) (by decide) (by decide) c0) fun _ => te_le (k := 122) (by decide) c0
  have t2' := t2.congr (Q := 2 ≤ u.length ∧ u.getD 1 0 = 58 ∧
      ((65 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 90) ∨ (97 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 122))) (by
    rw [and_assoc]; refine and_congr_right fun _ => and_congr_right fun _ => ?_
    omega)
  by_cases hd : 2 ≤ u.length ∧ u.getD 1 0 = 58 ∧
      ((65 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 90) ∨ (97 ≤ (u.getD 0 0).toNat ∧ (u.getD 0 0).toNat ≤ 122))
  · obtain ⟨v, b, h1, h2, h3⟩ := t2'
    obtain rfl := h3.2 hd
    exact ⟨_, ExS.seq x0 (ExS.seq (ExS.seq xs y1) (ExS.seq x1 (ExS.seq_ret (ExS.ite (bc := true) h1 h2 (ret0 fun h => h.2.2.2.1 hd)))))⟩
  have x2 := t2'.ite (st := .ret (some (.const (.int IntTy.i32 0)))) (st' := .skip) (fun h => absurd h hd) fun _ => ExS.skip
  -- no segment ".."
  let D : Nat → Prop := fun i => u.getD i 0 = 46 ∧ u.getD (i + 1) 0 = 46 ∧
    (i = 0 ∨ isSep (u.getD (i - 1) 0)) ∧ (i + 2 = u.length ∨ isSep (u.getD (i + 2) 0))
  have ev2 : ∀ {i}, EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.var 2) (.int IntTy.u32 i) := EvE.var (by simp [Locals.upd])
  have ev1 : ∀ {i}, EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.var 1) (.int IntTy.u32 u.length) := EvE.var (by simp [Locals.upd, a1])
  have T : ∀ i, i < u.length - 1 → TE ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ _ (D i) := fun i hi => by
    have ep : EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.bin .add (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 1))) (.int IntTy.u32 (i + 1)) :=
      EvE.bin ev2 (EvE.const _) (add_u32 (by omega))
    have ep2 : i + 2 < 4294967296 → EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.bin .add (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 2))) (.int IntTy.u32 (i + 2)) :=
      fun h => EvE.bin ev2 (EvE.const _) (add_u32 h)
    have em : i ≠ 0 → EvE Gen.prog ⟨l0.upd 2 (.int IntTy.u32 i), m, ro⟩ (.bin .sub (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 1))) (.int IntTy.u32 (i - 1)) :=
      fun h => EvE.bin ev2 (EvE.const _) (sub_u32 (by omega) (by omega))
    exact (TE.land (TE.land (TE.land (te_eq 46 (by decide) (cr ev2 (tu _) (by omega))) fun _ => te_eq 46 (by decide) (cr ep (tu _) (by omega)))
      fun _ => TE.lor (TE.lor (te_u32eq ev2 ev0u32 (by omega) (by decide)) fun h => te_eq 47 (by decide) (cr (em h) (tu _) (by omega)))
        fun h => te_eq 92 (by decide) (cr (em fun h' => h (Or.inl h')) (tu _) (by omega)))
      fun _ => TE.lor (TE.lor (te_u32eq (ep2 (by omega)) ev1 (by omega) hu) fun h => te_eq 47 (by decide) (cr (ep2 (by omega)) (tu _) (by omega)))
        fun h => te_eq 92 (by decide) (cr (ep2 (by omega)) (tu _) (by have := fun h' => h (Or.inl h'); omega))).congr
      (by simp only [D, isSep, or_assoc, and_assoc])
  have L1 := for_u32 (vi := 2) (n := u.length - 1) (nE := .bin .sub (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 1)))
    (body := .ite _ (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    (I := fun i s => I i s ∧ ∀ j, j < i → ¬ D j) (R := fun v s => v = boolVal (decide (uriSafe u))) (by omega)
    (fun i s h => ⟨(hI i s h.1).1, EvE.bin (hI i s h.1).2 (EvE.const _) (sub_u32 hu (by omega))⟩)
    (by
      rintro i s hi ⟨rfl, hz⟩
      by_cases h : D i
      · exact Or.inr ⟨_, _, (T i hi).ite (fun _ => ret0 fun hs => hs.2.2.2.2 i hi h) (fun h' => absurd h h'), rfl⟩
      · refine Or.inl ⟨_, (T i hi).ite (fun h' => absurd h' h) (fun _ => ExS.skip), by simp [Locals.upd], by simp only [upd2]; rfl, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hz j hj
        · exact h)
    (u.length - 1) 0 ⟨l0.upd 2 (.int IntTy.u32 0), m, ro⟩ (by omega) ⟨rfl, by omega⟩
  have xs' := xs (lc := l0.upd 2 (.int IntTy.u32 u.length))
  rw [upd2] at xs'
  rcases L1 with ⟨s2, y2, rfl, hz2⟩ | ⟨v, s2, y2, rfl⟩
  · rw [decide_eq_true (show uriSafe u from ⟨hne, hz, hs, hd, hz2⟩)]
    exact ⟨_, ExS.seq x0 (ExS.seq (ExS.seq xs y1) (ExS.seq x1 (ExS.seq x2 (ExS.seq (ExS.seq xs' y2) (ExS.ret (EvE.const _))))))⟩
  · exact ⟨_, ExS.seq x0 (ExS.seq (ExS.seq xs y1) (ExS.seq x1 (ExS.seq x2 (ExS.seq_ret (ExS.seq xs' y2)))))⟩

theorem uri_safe_ev {s : State} {args : List Expr} {u : Bytes} {p : Val} (hp : StrIn s.mem p u) (hu : u.length < 4294967296)
    (ha : EvArgs Gen.prog s args [p, .int IntTy.u32 u.length]) :
    EvE Gen.prog s (.call 226 args) (boolVal (decide (uriSafe u))) := by
  obtain ⟨s', h⟩ := uri_safe_body (ro := true) hp hu
  exact EvE.call (fn := Gen.tg3__uri_is_safe) ha rfl rfl h

/-! ### `tg3__dir_len` -/

theorem dirLen_step (u : Bytes) (i : Nat) : (List.range (i + 1)).foldl (fun n i => if isSep (u.getD i 0) then (if 0 < i then i else 1) else n) 0 =
    if isSep (u.getD i 0) then (if 0 < i then i else 1) else
      (List.range i).foldl (fun n i => if isSep (u.getD i 0) then (if 0 < i then i else 1) else n) 0 := by
  rw [List.range_succ, List.foldl_append]; rfl

theorem dirLen_le (u : Bytes) : dirLen u ≤ u.length := by
  have : ∀ i, (List.range i).foldl (fun n i => if isSep (u.getD i 0) then (if 0 < i then i else 1) else n) 0 ≤ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [dirLen_step]
      split
      · split <;> omega
      · omega
  exact this _

theorem dir_len_body {u : Bytes} {p : Val} (hp : StrIn m p u) (hu : u.length < 4294967296) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .int IntTy.u32 u.length], m, ro⟩ Gen.tg3__dir_len.body
      (.ret (some (.int IntTy.u32 (dirLen u)))) s' ∧ s'.mem = m := by
  generalize hl0 : frameLocals [0, 1] [p, .int IntTy.u32 u.length] = l0
  have a0 : l0 0 = some p := by rw [← hl0]; rfl
  have a1 : l0 1 = some (.int IntTy.u32 u.length) := by rw [← hl0]; rfl
  unfold Gen.tg3__dir_len
  have L := for_u32 (vi := 2) (n := u.length) (nE := .var 1)
    (body := .ite (.lor (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.var 2) 1))) (.const (.int IntTy.i32 47)))
      (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.var 2) 1))) (.const (.int IntTy.i32 92))))
      (.set 3 (.cond (.bin .gt (some IntTy.u32) (.var 2) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.var 2) (.const (.int IntTy.u32 1)))) .skip)
    (I := fun i s => ∃ lc n, s = ⟨lc, m, ro⟩ ∧ lc 0 = some p ∧ lc 1 = some (.int IntTy.u32 u.length) ∧ lc 2 = some (.int IntTy.u32 i) ∧
      lc 3 = some (.int IntTy.u32 n) ∧
        n = (List.range i).foldl (fun n i => if isSep (u.getD i 0) then (if 0 < i then i else 1) else n) 0) (R := fun _ _ => False) hu
    (by rintro i s ⟨lc, n, rfl, h0, h1, h2, h3, hn⟩; exact ⟨h2, EvE.var h1⟩)
    (by
      rintro i s hi ⟨lc, n, rfl, h0, h1, h2, h3, hn⟩
      rcases hp with ⟨rfl, _⟩ | ⟨b, o, blk, rfl, hm, hb⟩
      · simp at hi
      have c : EvE Gen.prog ⟨lc, m, ro⟩ _ _ := ev_chr (iE := .var 2) (EvE.var h0) (EvE.var h2) (by simp [IntTy.toInt, IntTy.u32]) hm hb hi
      have t := TE.lor (te_eq 47 (by decide) c) fun _ => te_eq 92 (by decide) c
      left
      by_cases h : u.getD i 0 = 47 ∨ u.getD i 0 = 92
      · obtain ⟨v, bb, g1, g2, g3⟩ := te_u32gt (lc := lc) (m := m) (ro := ro) (EvE.var h2) ev0u32 (by omega) (by decide)
        cases bb with
        | true => exact ⟨_, t.ite (fun _ => ExS.set (EvE.cond g1 g2 (EvE.var h2))) (fun h' => absurd h h'), by simp [Locals.upd, h2],
            _, i, rfl, by simp [Locals.upd, h0], by simp [Locals.upd, h1], by simp [Locals.upd], by simp [Locals.upd], by rw [dirLen_step, if_pos (show isSep _ from h), if_pos (g3.1 rfl)]⟩
        | false => exact ⟨_, t.ite (fun _ => ExS.set (EvE.cond g1 g2 (EvE.const _))) (fun h' => absurd h h'), by simp [Locals.upd, h2],
            _, 1, rfl, by simp [Locals.upd, h0], by simp [Locals.upd, h1], by simp [Locals.upd], by simp [Locals.upd], by rw [dirLen_step, if_pos (show isSep _ from h), if_neg fun h0 => by simpa using g3.2 h0]⟩
      · exact ⟨_, t.ite (fun h' => absurd h' h) (fun _ => ExS.skip), h2, _, n, rfl, by simp [Locals.upd, h0], by simp [Locals.upd, h1],
          by simp [Locals.upd], by simp [Locals.upd, h3], by rw [dirLen_step, if_neg (show ¬ isSep _ from h)]; exact hn⟩)
    u.length 0 ⟨(l0.upd 3 (.int IntTy.u32 0)).upd 2 (.int IntTy.u32 0), m, ro⟩ (by omega)
    ⟨_, 0, rfl, by simp [Locals.upd, a0], by simp [Locals.upd, a1], by simp [Locals.upd], by simp [Locals.upd], rfl⟩
  rcases L with ⟨s', y, lc, n, rfl, _, _, _, h3, hn⟩ | ⟨_, _, _, h⟩
  · subst hn; exact ⟨_, ExS.seq (ExS.set ev0u32) (ExS.seq (ExS.seq (ExS.set ev0u32) y) (ExS.ret (EvE.var h3))), rfl⟩
  · exact h.elim

end GlTF.C.Proofs
