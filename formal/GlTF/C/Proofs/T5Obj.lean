/-
  T5: running the body of an object parser. `Run` records what is known about
  the output struct after some of its members have been parsed: which regions
  hold which contents, and which parts of the specification have succeeded.
-/
import GlTF.C.Proofs.T5Extras

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World}

/-- A member: bytes `off .. off + wd` of the struct satisfy `P`. -/
structure Fd where
  off : Nat
  wd : Nat
  P : Mem → Prop

/-- Members untouched by a write of `k` bytes at `d`. -/
def keepFd (d k : Nat) (f : Fd) : Bool := Nat.ble (d + k) f.off || Nat.ble (f.off + f.wd) d

def cutFd (d k : Nat) : List Fd → List Fd
  | [] => []
  | f :: fs => match keepFd d k f with
    | true => f :: cutFd d k fs
    | false => cutFd d k fs

theorem mem_cutFd {d k : Nat} {f : Fd} : ∀ {F : List Fd}, f ∈ cutFd d k F →
    f ∈ F ∧ (d + k ≤ f.off ∨ f.off + f.wd ≤ d)
  | [], h => by simp [cutFd] at h
  | g :: F, h => by
    unfold cutFd at h
    split at h
    · rename_i hk
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨by simp, ?_⟩
        simpa [keepFd, Nat.ble_eq] using hk
      · exact ⟨List.mem_cons_of_mem _ (mem_cutFd h).1, (mem_cutFd h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (mem_cutFd h).1, (mem_cutFd h).2⟩

structure Run (w : World) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat) (F : List Fd) (Q : Prop)
    (m : Mem) (A : Arena) (c : Block) : Prop where
  T : w.To m0 A0 c0 m A c (Reg q qo N)
  O : w.Out m0 A0 q qo N
  fd : ∀ f ∈ F, f.off + f.wd ≤ N ∧ Holds w.ap w.cb m A (Rest m0 A0 q (qo + f.off) f.wd) f.P
  sp : ¬ hasErr c → Q

variable {m0 m m' : Mem} {A0 A A' : Arena} {c0 c c' : Block} {q qo N : Nat} {F : List Fd} {Q : Prop}

theorem Run.out (r : w.Run m0 A0 c0 q qo N F Q m A c) : w.Out m A q qo N := r.O.next r.T

theorem Run.now {off wd : Nat} {P : Mem → Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (h : ⟨off, wd, P⟩ ∈ F) : P m := (r.fd _ h).2.now r.T.st.env.own

/-- Members survive a step that writes `d .. d + k`. -/
theorem Run.write {d k : Nat} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N)
    (T : w.To m A c m' A' c' (Reg q (qo + d) k)) : w.Run m0 A0 c0 q qo N (cutFd d k F) Q m' A' c' := by
  refine ⟨r.T.trans T fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩, r.O, ?_,
    fun h => r.sp (T.err h)⟩
  intro f hf
  obtain ⟨hF, hdis⟩ := mem_cutFd hf
  obtain ⟨h1, h2⟩ := r.fd f hF
  refine ⟨h1, h2.step T.step (fun x i _ _ h => ?_) T.st.env.nodup⟩
  obtain ⟨rfl, h3, h4⟩ := h
  exact ⟨r.O.old (by omega) (by omega), fun hr => by have := hr.2.1; have := hr.2.2; omega⟩

theorem Run.nil (r : w.Run m0 A0 c0 q qo N F Q m A c) (T : w.To m A c m' A' c' Nil) :
    w.Run m0 A0 c0 q qo N F Q m' A' c' := by
  refine ⟨r.T.trans T fun x i _ _ h => h.elim, r.O, fun f hF => ?_, fun h => r.sp (T.err h)⟩
  obtain ⟨h1, h2⟩ := r.fd f hF
  exact ⟨h1, h2.step T.step (fun x i _ _ h => h.elim) T.st.env.nodup⟩

theorem Run.add {d k : Nat} {P : Mem → Prop} {Q' : Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (hd : d + k ≤ N) (h : Holds w.ap w.cb m A (Rest m0 A0 q (qo + d) k) P) (hQ : ¬ hasErr c → Q') :
    w.Run m0 A0 c0 q qo N (⟨d, k, P⟩ :: F) (Q ∧ Q') m A c := by
  refine ⟨r.T, r.O, fun f hf => ?_, fun h => ⟨r.sp h, hQ h⟩⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨hd, h⟩
  · exact r.fd f hf

theorem Run.put {d k : Nat} {P : Mem → Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N)
    (T : w.To m A c m' A' c' (Reg q (qo + d) k)) (h : Holds w.ap w.cb m' A' (Rest m A q (qo + d) k) P) :
    w.Run m0 A0 c0 q qo N (⟨d, k, P⟩ :: cutFd d k F) Q m' A' c' := by
  have r' := (r.write hd T).add (Q' := True) hd
    (h.mono fun y i hy _ h => ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩) (fun _ => trivial)
  exact ⟨r'.T, r'.O, r'.fd, fun h => (r'.sp h).1⟩

/-- Members survive a parser of member `d`, whose result becomes known. -/
theorem Run.res {α : Type} {d k : Nat} {C : Nat → Nat → α → Mem → Prop} {spec : Option α}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N) (h : w.Res m A c m' q (qo + d) k C spec) :
    ∃ A' c' x, w.Run m0 A0 c0 q qo N (⟨d, k, C q (qo + d) x⟩ :: cutFd d k F) (Q ∧ spec = some x) m' A' c' := by
  obtain ⟨A', c', x, T, hC, hs⟩ := h
  refine ⟨A', c', x, (r.write hd T).add hd (hC.mono fun y i hy _ h => ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩) hs⟩

/-- Members survive a parser of member `d`, whose result becomes known. -/
theorem Run.resP {α : Type} {d k : Nat} {C : Nat → Nat → α → Mem → Prop} {P : α → Prop}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N) (h : w.ResP m A c m' q (qo + d) k C P) :
    ∃ A' c' x, w.Run m0 A0 c0 q qo N (⟨d, k, C q (qo + d) x⟩ :: cutFd d k F) (Q ∧ P x) m' A' c' := by
  obtain ⟨A', c', x, T, hC, hs⟩ := h
  refine ⟨A', c', x, (r.write hd T).add hd (hC.mono fun y i hy _ h => ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩) hs⟩

/-! ### Goals -/

/-- Running `st` terminates without undefined behaviour in a state satisfying `Post`. -/
def Wp (Post : Outcome → State → Prop) (lc : Locals) (m : Mem) (st : Stmt) : Prop :=
  ∃ o s', ExS Gen.prog ⟨lc, m, false⟩ st o s' ∧ Post o s'

/-- The object is finished: the result is `C x` with `spec = some x` unless an
    error is recorded. -/
def Fin (w : World) {α : Type} (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat)
    (C : Nat → Nat → α → Mem → Prop) (spec : Option α) (o : Outcome) (s' : State) : Prop :=
  (o = .normal ∨ ∃ v, o = .ret v) ∧ w.Res m0 A0 c0 s'.mem q qo N C spec

def FinP (w : World) {α : Type} (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat)
    (C : Nat → Nat → α → Mem → Prop) (P : α → Prop) (o : Outcome) (s' : State) : Prop :=
  (o = .normal ∨ ∃ v, o = .ret v) ∧ w.ResP m0 A0 c0 s'.mem q qo N C P

theorem Goal.seq {Post : Outcome → State → Prop} {lc lc' : Locals} {a b : Stmt}
    (hx : ExS Gen.prog ⟨lc, m, false⟩ a .normal ⟨lc', m', false⟩)
    (h : Wp Post lc' m' b) : Wp Post lc m (.seq a b) := by
  obtain ⟨o, s', hy, hr⟩ := h
  exact ⟨o, s', ExS.seq hx hy, hr⟩

theorem Goal.ite {Post : Outcome → State → Prop} {lc : Locals} {a b : Stmt}
    {e : Expr} {v : Val} {x : Bool} (he : EvE Gen.prog ⟨lc, m, false⟩ e v) (hv : truthy v = .ok x)
    (h1 : x = true → Wp Post lc m a) (h2 : x = false → Wp Post lc m b) :
    Wp Post lc m (.ite e a b) := by
  cases x with
  | true => obtain ⟨o, s', hx, h⟩ := h1 rfl; exact ⟨o, s', ExS.ite (bc := true) he hv hx, h⟩
  | false => obtain ⟨o, s', hx, h⟩ := h2 rfl; exact ⟨o, s', ExS.ite (bc := false) he hv hx, h⟩

/-- `if (e) return ...;` and other guards that end the function when taken. -/
theorem Goal.guard {Post : Outcome → State → Prop} {lc : Locals} {a rest : Stmt}
    {e : Expr} {v : Val} {x : Bool} (he : EvE Gen.prog ⟨lc, m, false⟩ e v) (hv : truthy v = .ok x)
    (h1 : x = true → Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc m a)
    (h2 : x = false → Wp Post lc m rest) : Wp Post lc m (.seq (.ite e a .skip) rest) := by
  cases x with
  | true =>
    obtain ⟨o, s', hx, ⟨r, rfl⟩, h⟩ := h1 rfl
    exact ⟨_, s', ExS.seq_ret (ExS.ite (bc := true) he hv hx), h⟩
  | false =>
    obtain ⟨o, s', hx, h⟩ := h2 rfl
    exact ⟨o, s', ExS.seq (ExS.ite (bc := false) he hv ExS.skip) hx, h⟩

/-- Prove a statement on its own and continue from what it establishes. -/
theorem Goal.join {Post : Outcome → State → Prop} (Mid : Locals → Mem → Prop) {lc : Locals} {a rest : Stmt}
    (h1 : Wp (fun o s => o = .normal ∧ s.ro = false ∧ Mid s.locals s.mem) lc m a)
    (h2 : ∀ lc' m', Mid lc' m' → Wp Post lc' m' rest) : Wp Post lc m (.seq a rest) := by
  obtain ⟨o, ⟨lc', m', ro⟩, hx, rfl, hro, h⟩ := h1
  obtain rfl : ro = false := hro
  exact Goal.seq hx (h2 _ _ h)

/-- A statement as the first of a sequence. -/
theorem Goal.last {Post : Outcome → State → Prop} {lc : Locals} {a : Stmt} (h : Wp Post lc m (.seq a .skip)) :
    Wp Post lc m a := by
  obtain ⟨o, s', ⟨K, hx⟩, hp⟩ := h
  refine ⟨o, s', ⟨K + 1, fun n hn => ?_⟩, hp⟩
  have h1 := hx (n + 1) (by omega)
  simp only [execStmt, Res.bind_eq] at h1
  cases ha : execStmt Gen.prog n ⟨lc, m, false⟩ a with
  | ok r =>
    obtain ⟨o1, s1⟩ := r
    rw [ha] at h1
    cases o1 with
    | normal =>
      cases n with
      | zero => omega
      | succ n => simpa [execStmt, Res.bind_ok] using h1
    | _ => simpa [Res.bind_ok] using h1
  | _ => rw [ha] at h1; simp [Res.bind] at h1

/-- A nested sequence. -/
theorem Goal.inner {Post : Outcome → State → Prop} {lc : Locals} {a rest : Stmt}
    (h : Wp (fun o s => o = .normal ∧ s.ro = false ∧ Wp Post s.locals s.mem rest) lc m a) :
    Wp Post lc m (.seq a rest) := by
  obtain ⟨o, ⟨lc', m', ro⟩, hx, rfl, hro, h⟩ := h
  obtain rfl : ro = false := hro
  exact Goal.seq hx h

theorem Goal.skip {Post : Outcome → State → Prop} {lc : Locals} (h : Post .normal ⟨lc, m, false⟩) :
    Wp Post lc m .skip := ⟨_, _, ExS.skip, h⟩

theorem Goal.ret {Post : Outcome → State → Prop} {lc : Locals} {e : Expr} {v : Val}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e v) (h : Post (.ret (some v)) ⟨lc, m, false⟩) :
    Wp Post lc m (.ret (some e)) := ⟨_, _, ExS.ret he, h⟩

/-- All members at once, for later steps that leave the object alone. -/
theorem Run.all (r : w.Run m0 A0 c0 q qo N F Q m A c) :
    Holds w.ap w.cb m A (Rest m0 A0 q qo N) (fun m => ∀ f ∈ F, f.P m) := by
  intro m' A' mz h1 h2 hz f hf
  obtain ⟨h3, h4⟩ := r.fd f hf
  have hw : ∀ y i, ¬ Own w.ap w.cb y → Old m A y i → Rest m0 A0 q qo N y i → Rest m0 A0 q (qo + f.off) f.wd y i :=
    fun y i _ _ h => ⟨h.1, fun hr => h.2 ⟨hr.1, by have := hr.2.1; omega, by have := hr.2.2; omega⟩⟩
  exact h4 m' A' mz (h1.weaken hw) h2 (hz.weaken hw)

theorem fdNow {off wd : Nat} {P : Mem → Prop} (h : ∀ f ∈ F, f.P m) (hf : ⟨off, wd, P⟩ ∈ F) : P m := h _ hf

/-- The object is complete: from here on it is about the collected members. -/
theorem Run.fin {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {s' : State}
    {o : Outcome} (r : w.Run m0 A0 c0 q qo N F Q s'.mem A c) (x : α) (ho : o = .normal ∨ ∃ v, o = .ret v)
    (hC : ∀ m, (∀ f ∈ F, f.P m) → C q qo x m) (hs : ¬ hasErr c → Q → spec = some x) :
    w.Fin m0 A0 c0 q qo N C spec o s' := by
  exact ⟨ho, A, c, x, r.T, r.all.imp hC, fun h => hs h (r.sp h)⟩

/-- `return constant;` at the end of an object parser. -/
theorem Run.done {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {v : Val}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (x : α)
    (hC : ∀ m, (∀ f ∈ F, f.P m) → C q qo x m) (hs : ¬ hasErr c → Q → spec = some x) :
    Wp (w.Fin m0 A0 c0 q qo N C spec) lc m (.ret (some (.const v))) :=
  Goal.ret (EvE.const _) (Run.fin (s' := ⟨lc, m, false⟩) r x (Or.inr ⟨_, rfl⟩) hC hs)

/-- From a finished function body to the call statement. -/
theorem Goal.call {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {args : List Expr}
    {vs : List Val} {f : Nat} {fn : Func} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs)
    (hf : Gen.prog f = some fn) (hl : fn.params.length = vs.length)
    (h : Wp (w.Fin m A c q qo N C spec) (frameLocals fn.params vs) m fn.body) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C spec := by
  obtain ⟨o, s', hx, ho, hr⟩ := h
  exact ⟨_, ExS.call_any ha hf hl hx ho, hr⟩

theorem Run.finP {α : Type} {C : Nat → Nat → α → Mem → Prop} {P : α → Prop} {s' : State}
    {o : Outcome} (r : w.Run m0 A0 c0 q qo N F Q s'.mem A c) (x : α) (ho : o = .normal ∨ ∃ v, o = .ret v)
    (hC : ∀ m, (∀ f ∈ F, f.P m) → C q qo x m) (hs : ¬ hasErr c → Q → P x) :
    w.FinP m0 A0 c0 q qo N C P o s' := by
  exact ⟨ho, A, c, x, r.T, r.all.imp hC, fun h => hs h (r.sp h)⟩

/-- `return constant;` at the end of an object parser. -/
theorem Run.doneP {α : Type} {C : Nat → Nat → α → Mem → Prop} {P : α → Prop} {lc : Locals} {v : Val}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (x : α)
    (hC : ∀ m, (∀ f ∈ F, f.P m) → C q qo x m) (hs : ¬ hasErr c → Q → P x) :
    Wp (w.FinP m0 A0 c0 q qo N C P) lc m (.ret (some (.const v))) :=
  Goal.ret (EvE.const _) (Run.finP (s' := ⟨lc, m, false⟩) r x (Or.inr ⟨_, rfl⟩) hC hs)

/-- From a finished function body to the call statement. -/
theorem Goal.callP {α : Type} {C : Nat → Nat → α → Mem → Prop} {P : α → Prop} {lc : Locals} {args : List Expr}
    {vs : List Val} {f : Nat} {fn : Func} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs)
    (hf : Gen.prog f = some fn) (hl : fn.params.length = vs.length)
    (h : Wp (w.FinP m A c q qo N C P) (frameLocals fn.params vs) m fn.body) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.ResP m A c m' q qo N C P := by
  obtain ⟨o, s', hx, ho, hr⟩ := h
  exact ⟨_, ExS.call_any ha hf hl hx ho, hr⟩

/-! ### Locations inside the struct -/

/-- Byte offset of a member expression from the pointer in local `j`. -/
def offE (j : Nat) : Expr → Option Nat
  | .var i => if Nat.beq i j then some 0 else none
  | .field e k => match offE j e with | some a => some (a + k) | none => none
  | .index e (.const (.int ⟨32, true⟩ i)) sz => match Nat.ble i 1000 with
    | true => match offE j e with | some a => some (a + i * sz) | none => none
    | false => none
  | _ => none

theorem Out.offE (O : w.Out m A q qo N) {lc : Locals} {j : Nat} (hj : lc j = some (.ptr q qo)) :
    ∀ {e : Expr} {d : Nat}, World.offE j e = some d → d ≤ N → EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q (qo + d)) := by
  obtain ⟨blk, hO⟩ := O.ex
  have hl := hO.len
  intro e
  induction e using World.offE.induct (j := j) with
  | case1 i h =>
    intro d hd _
    simp only [World.offE, h, if_true, Option.some.injEq] at hd
    subst hd
    exact EvE.var (by rw [Nat.eq_of_beq_eq_true h]; exact hj)
  | case2 i h => intro d hd; simp [World.offE, h] at hd
  | case3 e k a ha ih =>
    intro d hd hN
    simp only [World.offE, ha, Option.some.injEq] at hd
    subst hd
    exact EvE.field (ih ha (by omega)) (by simp only [ptrAddN, hO.mem]; rw [if_pos (by omega)]; simp [Nat.add_assoc])
  | case4 e k ha ih => intro d hd; simp [World.offE, ha] at hd
  | case5 e i sz hi a ha ih =>
    intro d hd hN
    simp only [World.offE, hi, ha, Option.some.injEq] at hd
    subst hd
    have hi := Nat.le_of_ble_eq_true hi
    refine EvE.index (ih ha (by omega)) (EvE.const _) ?_
    have ht : IntTy.toInt ⟨32, true⟩ i = (i : Int) := by simp [IntTy.toInt]; omega
    simp only [if_true, ht, ptrAdd, hO.mem]
    have hc : ((qo + a : Nat) : Int) + (i : Int) * (sz : Int) = ((qo + (a + i * sz) : Nat) : Int) := by
      push_cast; omega
    rw [hc, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
  | case6 e i sz hi ha ih => intro d hd; simp [World.offE, hi, ha] at hd
  | case7 e i sz hi => intro d hd; simp [World.offE, hi] at hd
  | case8 e h1 h2 h3 => intro d hd; simp [World.offE] at hd

/-! ### Zeroed structs -/

theorem Zs.i32 {q d : Nat} {m : Mem} (h : Zs q d 4 m) : I32 q d 0 m := h.at (Nat.le_refl _) (Nat.le_refl _)
theorem Zs.u64 {q d : Nat} {m : Mem} (h : Zs q d 8 m) : U64 q d 0 m := h.at (Nat.le_refl _) (Nat.le_refl _)
theorem Zs.d64 {q d : Nat} {m : Mem} (h : Zs q d 8 m) : D64 q d ⟨0⟩ m := h.at (Nat.le_refl _) (Nat.le_refl _)
theorem Zs.strZ {q d : Nat} {m : Mem} (h : Zs q d 16 m) : StrZ q d m :=
  ⟨h.at (Nat.le_refl _) (by omega), h.at (by omega) (by omega)⟩
theorem Zs.arrZ {q d : Nat} {m : Mem} (h : Zs q d 12 m) : ArrZ q d m :=
  ⟨h.at (Nat.le_refl _) (by omega), h.at (by omega) (by omega)⟩

theorem zs_holds {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop} {n d k : Nat}
    (O : w.Out m A q qo n) (T : w.To m A c m' A' c' R) (h : Zs q qo n m') (hd : d + k ≤ n)
    (hk : 0 < k := by omega) :
    Holds w.ap w.cb m' A' (Rest m A q (qo + d) k) (Zs q (qo + d) k) := by
  obtain ⟨blk, hm, hl, hz⟩ := h
  have O' := O.next T
  have ha : At m' q (qo + d) (List.replicate k 0) := by
    have := (show Zs q qo n m' from ⟨blk, hm, hl, hz⟩).at (d := qo + d) (k := k) (by omega) (by omega)
    rwa [encodeLE_zero] at this
  refine (Holds.at ha O.own (fun i h1 h2 => (O'.old (i := i) (by simp at h2; omega) (by simp at h2; omega)).2)
    (fun i h1 h2 h => h.2 ⟨rfl, h1, by simpa using h2⟩) (by simpa using hk)).imp fun m ⟨b, h1, h2, h3⟩ => ⟨b, h1, by simpa using h2,
      fun i hi hi' => ?_⟩
  have := congrArg (·[i - (qo + d)]?) h3
  simp only [List.length_replicate] at this
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show qo + d + (i - (qo + d)) = i by omega,
    List.getElem?_replicate, if_pos (by omega)] at this
  exact this

theorem Goal.zero {Post : Outcome → State → Prop} {lc : Locals} {rest : Stmt}
    {j : Nat} (F : List Fd) (S : w.St m A c) (O : w.Out m A q qo N) (hj : lc j = some (.ptr q qo))
    (hN : N < 18446744073709551616)
    (hF : ∀ f ∈ F, 0 < f.wd ∧ f.off + f.wd ≤ N ∧ ∀ m, Zs q (qo + f.off) f.wd m → f.P m)
    (k : ∀ m' A' c', w.Run m A c q qo N F True m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none 141 [.var j, .const (.int IntTy.u64 N)]) rest) := by
  obtain ⟨m', A', c', hx, T, hz⟩ := zero_call (args := [.var j, .const (.int IntTy.u64 N)]) S O hN
    (EvArgs.cons (EvE.var hj) (EvArgs.cons (EvE.const _) EvArgs.nil))
  exact Goal.seq hx (k m' A' c' ⟨T, O, fun f hf => ⟨(hF f hf).2.1, (zs_holds O T hz (hF f hf).2.1 (hF f hf).1).imp (hF f hf).2.2⟩,
    fun _ => trivial⟩)

/-! ### Steps -/

section
variable {Post : Outcome → State → Prop} {lc : Locals} {rest : Stmt}
  {pe path : Expr} {kp op par : Val} {ov : Value} {key : String} {jo jp d : Nat}

/-- Common premises of the calls: context, JSON object and output pointer. -/
structure Args (w : World) (lc : Locals) (jo jp : Nat) (op : Val) (ov : Value) (q qo : Nat) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  ho : lc jo = some op
  hp : lc jp = some (.ptr q qo)
  jv : w.JV op (some ov)

theorem Goal.int (req : Bool) (key : String) (dv : Int32) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + 4 ≤ N)
    (hF : ⟨d, 4, I32 q (qo + d) dv⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 4, I32 q (qo + d) x⟩ :: cutFd d 4 F)
      (Q ∧ FromJson.int ov key dv req = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 128 [.var 0, .var jo, .const kp, pe, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := int_call (d := dv) (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.uint64 (req : Bool) (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + 8 ≤ N)
    (hF : ⟨d, 8, U64 q (qo + d) 0⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 8, U64 q (qo + d) x⟩ :: cutFd d 8 F)
      (Q ∧ FromJson.uint64 ov key req = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 129 [.var 0, .var jo, .const kp, pe, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := uint64_call (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.double (req : Bool) (key : String) (dv : F64) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + 8 ≤ N)
    (hF : ⟨d, 8, D64 q (qo + d) dv⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 8, D64 q (qo + d) x⟩ :: cutFd d 8 F)
      (Q ∧ FromJson.double ov key dv req = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 130 [.var 0, .var jo, .const kp, pe, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := double_call (d := dv) (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.bool (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + 4 ≤ N)
    (hF : ⟨d, 4, I32 q (qo + d) 0⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 4, I32 q (qo + d) x⟩ :: cutFd d 4 F)
      (Q ∧ FromJson.bool ov key = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 131 [.var 0, .var jo, .const kp, pe, .const (.int IntTy.i32 0), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := bool_call r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.string (req : Bool) (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + 16 ≤ N)
    (hF : ⟨d, 16, StrZ q (qo + d)⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 16, StrC q (qo + d) x⟩ :: cutFd d 16 F)
      (Q ∧ FromJson.string ov key req = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 135 [.var 0, .var jo, .const kp, pe, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := string_call (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.extras (hopt : w.Opts) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hd : offE jp pe = some d) (hN : d + 72 ≤ N)
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (cutFd d 72 F) Q m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none 147 [.var 0, .var jo, pe]) rest) := by
  obtain ⟨m', A', c', hx, T⟩ := extras_call hopt r.T.st (r.out.sub (qo' := qo + d) (n' := 72) (by omega) (by omega))
    a.jv (args := [.var 0, .var jo, pe]) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) EvArgs.nil)))
  exact Goal.seq hx (k _ _ _ (r.write hN T))

/-- `field = constant;` for an `int32_t` member. -/
theorem Goal.setI32 {vE : Expr} (x : Int32) (r : w.Run m0 A0 c0 q qo N F Q m A c) (hp : lc jp = some (.ptr q qo))
    (hd : offE jp pe = some d) (hN : d + 4 ≤ N)
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.i32 (wrap32 x)))
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (⟨d, 4, I32 q (qo + d) x⟩ :: cutFd d 4 F) Q m' A' c' →
      Wp Post lc m' rest) :
    Wp Post lc m (.seq (.store (.int IntTy.i32) pe vE) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := 4) (by omega) (by omega)
  obtain ⟨m', hx, T, a⟩ := store_i32 r.T.st O (r.out.offE hp hd (by omega)) hv
  exact Goal.seq hx (k _ _ _ (r.put hN T (O.holds T a (Nat.le_refl _) (by simp))))

/-- `field = constant;` for a `double` member. -/
theorem Goal.setF64 {vE : Expr} (x : F64) (r : w.Run m0 A0 c0 q qo N F Q m A c) (hp : lc jp = some (.ptr q qo))
    (hd : offE jp pe = some d) (hN : d + 8 ≤ N)
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.f64 x.bits.toNat))
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (⟨d, 8, D64 q (qo + d) x⟩ :: cutFd d 8 F) Q m' A' c' →
      Wp Post lc m' rest) :
    Wp Post lc m (.seq (.store .f64 pe vE) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := 8) (by omega) (by omega)
  obtain ⟨m', hx, T, a⟩ := store_f64 r.T.st O (r.out.offE hp hd (by omega)) hv
  exact Goal.seq hx (k _ _ _ (r.put hN T (O.holds T a (Nat.le_refl _) (by simp))))

theorem Goal.ints (req : Bool) (key : String) {ce : Expr} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d)
    (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC 4 I32 q (qo + d) x⟩ :: cutFd d 12 F)
      (Q ∧ FromJson.ints ov key req = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 138 [.var 0, .var jo, .const kp, pe, ce, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := ints_call (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega))
        (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil))))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.doubles (key : String) {ce : Expr} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d)
    (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N)
    (hF : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) (hpa : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ path par)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC 8 D64 q (qo + d) x⟩ :: cutFd d 12 F)
      (Q ∧ FromJson.doubles ov key = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m
      (.seq (.call none 137 [.var 0, .var jo, .const kp, pe, ce, .const (.int IntTy.i32 0), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := doubles_call r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega))
        (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil))))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

/-- `it = tg3__json_get(o, key);` -/
theorem Goal.get {j jo : Nat} {kp op : Val} {ov : Value} (key : String) (S : w.St m A c) (ho : lc jo = some op)
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key))
    (k : ∀ p, w.JV p (get? ov (str key)) → Wp Post (lc.upd j p) m rest) :
    Wp Post lc m (.seq (.set j (.call 126 [.var jo, .const kp])) rest) := by
  obtain ⟨r, h1, h2⟩ := get_ev S ho hv hk
  exact Goal.seq (ExS.set h1) (k r h2)

/-- `if (tg3__json_is_object(it)) a else b`, in terms of `obj?`. -/
theorem Goal.isObj {j : Nat} {p : Val} {ov : Value} {key : String} {a b : Stmt} (S : w.St m A c)
    (hj : lc j = some p) (hv : w.JV p (get? ov (str key)))
    (h1 : ∀ v, obj? ov key = some v → w.JV p (some v) → Wp Post lc m a)
    (h2 : obj? ov key = none → Wp Post lc m b) : Wp Post lc m (.ite (.call 120 [.var j]) a b) := by
  refine Goal.ite (is_object_ev (s := ⟨lc, m, false⟩) (a := .var j) (EvE.var hj) (hv.at S).at) (truthy_boolVal _)
    (fun h => ?_) (fun h => h2 ?_)
  · unfold obj? at h1
    cases hg : get? ov (str key) with
    | none => rw [hg] at h; simp at h
    | some v =>
      rw [hg] at h h1 hv
      cases v <;> simp [isObjV] at h
      exact h1 _ rfl hv
  · unfold obj?
    cases hg : get? ov (str key) with
    | none => rfl
    | some v => rw [hg] at h; cases v <;> simp [isObjV] at h <;> rfl

/-- `if (!it) return ..; if (!tg3__json_is_object(it)) return ..;` -/
theorem Goal.needObj {j : Nat} {p v1 v2 : Val} {ov : Value} {key : String} (S : w.St m A c)
    (hj : lc j = some p) (hv : w.JV p (get? ov (str key)))
    (h1 : obj? ov key = none → ∀ v, Post (.ret (some v)) ⟨lc, m, false⟩)
    (h2 : ∀ v, obj? ov key = some v → w.JV p (some v) → Wp Post lc m rest) :
    Wp Post lc m (.seq (.ite (.un .lnot IntTy.i32 (.var j)) (.ret (some (.const v1))) .skip)
      (.seq (.ite (.un .lnot IntTy.i32 (.call 120 [.var j])) (.ret (some (.const v2))) .skip) rest)) := by
  have hq : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var j)) (boolVal (!(get? ov (str key)).isSome)) :=
    EvE.un (EvE.var hj) (by simp only [evalUn, jv_truthy hv]; rfl)
  refine Goal.guard hq (truthy_boolVal _) (fun h => ⟨_, _, ExS.ret (EvE.const _), ⟨_, rfl⟩, h1 ?_ _⟩) fun _ => ?_
  · unfold obj?
    cases hg : get? ov (str key) with
    | none => rfl
    | some v => rw [hg] at h; simp at h
  have ho := ev_lnot (is_object_ev (s := ⟨lc, m, false⟩) (a := .var j) (EvE.var hj) (hv.at S).at)
  refine Goal.guard ho (truthy_boolVal _) (fun h => ⟨_, _, ExS.ret (EvE.const _), ⟨_, rfl⟩, h1 ?_ _⟩) fun h => ?_
  · unfold obj?
    cases hg : get? ov (str key) with
    | none => rfl
    | some v => rw [hg] at h; cases v <;> simp [isObjV] at h <;> rfl
  · cases hg : get? ov (str key) with
    | none => rw [hg] at h; simp at h
    | some v =>
      rw [hg] at h hv
      cases v <;> simp [isObjV] at h
      exact h2 _ (by simp [obj?, hg]) hv

end

theorem get_var {j jo jk : Nat} {kp op : Val} {ov : Value} {key : Bytes} {rest : Stmt}
    {Post : Outcome → State → Prop} {lc : Locals} (S : w.St m A c)
    (ho : lc jo = some op) (hk' : lc jk = some kp) (hv : w.JV op (some ov)) (hk : w.Key kp key)
    (k : ∀ p, w.JV p (get? ov key) → Wp Post (lc.upd j p) m rest) :
    Wp Post lc m (.seq (.set j (.call 126 [.var jo, .var jk])) rest) := by
  obtain ⟨r, h1, h2⟩ := json_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var ho) (EvE.var hk') (hv.at S) (hk.at S)
    hk.ne hk.len
  exact Goal.seq (ExS.set h1) (k r (JV.of S h2 (fun v h => (hv.fits ov rfl).get? h)
    (fun v h => (hv.small ov rfl).get? h)))

/-! ### Nested structs -/

def shiftFd (d : Nat) (f : Fd) : Fd := ⟨d + f.off, f.wd, f.P⟩

theorem Run.sub {d k : Nat} {G : List Fd} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N)
    (r' : w.Run m A c q (qo + d) k G True m' A' c') :
    w.Run m0 A0 c0 q qo N (G.map (shiftFd d) ++ cutFd d k F) Q m' A' c' := by
  have h := r.write hd r'.T
  refine ⟨h.T, h.O, fun f hf => ?_, h.sp⟩
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    obtain ⟨h1, h2⟩ := r'.fd g hg
    refine ⟨by simp only [shiftFd]; omega, h2.mono fun y i hy _ h => ?_⟩
    simp only [shiftFd] at h
    rw [← Nat.add_assoc] at h
    exact ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩
  · exact h.fd f hf

/-- An initialiser of an `N`-byte struct establishing the members `F0`. -/
def InitOk (w : World) (f N : Nat) (F0 : Nat → Nat → List Fd) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr},
    w.St m A c → w.Out m A q qo N → EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo] →
    ∃ m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Run m A c q qo N (F0 q qo) True m' A' c'

/-- Postcondition of an initialiser. -/
def IFin (w : World) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat) (F0 : List Fd)
    (o : Outcome) (s' : State) : Prop :=
  (o = .normal ∨ ∃ v, o = .ret v) ∧ ∃ A c, w.Run m0 A0 c0 q qo N F0 True s'.mem A c

theorem InitOk.of {f N : Nat} {fn : Func} {F0 : Nat → Nat → List Fd} (hf : Gen.prog f = some fn)
    (hp : fn.params = [0])
    (h : ∀ {m A c q qo} {lc : Locals}, w.St m A c → w.Out m A q qo N → lc 0 = some (.ptr q qo) →
      Wp (w.IFin m A c q qo N (F0 q qo)) lc m fn.body) : w.InitOk f N F0 := by
  intro m A c q qo lc args S O ha
  obtain ⟨o, s', hx, ho, A', c', r⟩ := h (lc := frameLocals [0] [.ptr q qo]) S O rfl
  exact ⟨_, A', c', ExS.call_any ha hf (by rw [hp]; rfl) (by rw [hp]; exact hx) ho, r⟩

section
variable {Post : Outcome → State → Prop} {lc : Locals} {rest : Stmt} {pe : Expr} {j d k f : Nat}

/-- The struct itself is initialised by a function. -/
theorem Goal.init {F0 : Nat → Nat → List Fd} (h : w.InitOk f N F0) (S : w.St m A c) (O : w.Out m A q qo N)
    (hj : lc j = some (.ptr q qo))
    (k : ∀ m' A' c', w.Run m A c q qo N (F0 q qo) True m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none f [.var j]) rest) := by
  obtain ⟨m', A', c', hx, r⟩ := h S O (EvArgs.cons (EvE.var hj) EvArgs.nil)
  exact Goal.seq hx (k _ _ _ r)

/-- A nested struct is initialised by a function. -/
theorem Goal.initAt {F0 : Nat → Nat → List Fd} (h : w.InitOk f k F0) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (hj : lc j = some (.ptr q qo)) (hd : offE j pe = some d) (hN : d + k ≤ N)
    (kk : ∀ m' A' c', w.Run m0 A0 c0 q qo N ((F0 q (qo + d)).map (shiftFd d) ++ cutFd d k F) Q m' A' c' →
      Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none f [pe]) rest) := by
  obtain ⟨m', A', c', hx, r'⟩ := h r.T.st (r.out.sub (qo' := qo + d) (n' := k) (by omega) (by omega))
    (EvArgs.cons (r.out.offE hj hd (by omega)) EvArgs.nil)
  exact Goal.seq hx (kk _ _ _ (r.sub hN r'))

/-- Any statement that parses member `d`. -/
theorem Goal.res {α : Type} {st : Stmt} {C : Nat → Nat → α → Mem → Prop} {spec : Option α}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (hN : d + k ≤ N)
    (h : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc, m', false⟩ ∧ w.Res m A c m' q (qo + d) k C spec)
    (kk : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, k, C q (qo + d) x⟩ :: cutFd d k F) (Q ∧ spec = some x) m' A' c' →
      Wp Post lc m' rest) : Wp Post lc m (.seq st rest) := by
  obtain ⟨m', hx, hr⟩ := h
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (kk _ _ _ x r')

end

/-! ### Optional parts, defaults and errors -/

theorem Run.weak {F' : List Fd} {Q' : Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hF : ∀ f ∈ F', f ∈ F)
    (hQ : Q → Q') : w.Run m0 A0 c0 q qo N F' Q' m A c :=
  ⟨r.T, r.O, fun f hf => r.fd f (hF f hf), fun h => hQ (r.sp h)⟩

theorem Run.failed {Q' : Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c) (he : hasErr c) :
    w.Run m0 A0 c0 q qo N F Q' m A c := ⟨r.T, r.O, r.fd, fun h => absurd he h⟩

/-- A zeroed string or array is the empty one. -/
theorem Run.strZ {d : Nat} (r : w.Run m0 A0 c0 q qo N F Q m A c) (h : ⟨d, 16, StrZ q (qo + d)⟩ ∈ F) :
    w.Run m0 A0 c0 q qo N (⟨d, 16, StrC q (qo + d) []⟩ :: F) Q m A c :=
  (r.add (r.fd _ h).1 ((r.fd _ h).2.imp fun _ h => strC_nil h.1 h.2) (fun _ => trivial)).weak (fun _ h => h) And.left

theorem Run.arrZ {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {d : Nat}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (h : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ F) :
    w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz C q (qo + d) []⟩ :: F) Q m A c :=
  (r.add (r.fd _ h).1 ((r.fd _ h).2.imp fun _ h => ⟨h.2, Nat.zero_lt_succ _, Or.inl ⟨rfl, h.1⟩⟩)
    (fun _ => trivial)).weak (fun _ h => h) And.left

/-- What holds at the end of an optional part, for some value `x` of its members. -/
def Mid (w : World) {β : Type} (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat) (L : Locals → Prop)
    (G : β → List Fd) (P : β → Prop) (o : Outcome) (s : State) : Prop :=
  o = .normal ∧ s.ro = false ∧ L s.locals ∧ ∃ A c x, w.Run m0 A0 c0 q qo N (G x) (P x) s.mem A c

/-- An optional part of the object, proved on its own. -/
theorem Goal.part {β : Type} {Post : Outcome → State → Prop} {lc : Locals} {a rest : Stmt}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (L : Locals → Prop)
    (G : β → List Fd) (P : β → Prop)
    (h1 : Wp (w.Mid m0 A0 c0 q qo N L G P) lc m a)
    (h2 : ∀ lc' m' A' c' x, L lc' → w.Run m0 A0 c0 q qo N (G x) (P x) m' A' c' → Wp Post lc' m' rest) :
    Wp Post lc m (.seq a rest) :=
  Goal.join (fun lc' m' => L lc' ∧ ∃ A c x, w.Run m0 A0 c0 q qo N (G x) (P x) m' A c) h1
    fun lc' m' ⟨hL, A, c, x, r⟩ => h2 lc' m' A c x hL r

theorem Goal.partEnd {β : Type} {L : Locals → Prop} {G : β → List Fd} {P : β → Prop} {lc : Locals} (x : β)
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (hL : L lc) (hF : ∀ f ∈ G x, f ∈ F) (hQ : Q → P x) :
    Wp (w.Mid m0 A0 c0 q qo N L G P) lc m .skip :=
  Goal.skip ⟨rfl, rfl, hL, A, c, x, r.weak hF hQ⟩

section
variable {Post : Outcome → State → Prop} {lc : Locals} {rest : Stmt} {pe : Expr} {j d : Nat}

theorem Goal.err {args : List Expr} (r : w.Run m0 A0 c0 q qo N F Q m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (ha : ∀ m' c', w.St m' A c' → ∀ e ∈ args, ∃ v, EvE Gen.prog ⟨lc, m', false⟩ e v)
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N F Q m' A' c' → hasErr c' → Wp Post lc m' rest)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    Wp Post lc m (.seq (errJ args) rest) := by
  obtain ⟨m', c', hx, T, he⟩ := err_step r.T.st h0 ha hhd
  exact Goal.seq hx (k _ _ _ (r.nil T) he)

theorem ld32 {v : Nat} {t : IntTy} (O : w.Out m A q qo N) (hj : lc j = some (.ptr q qo))
    (hd : offE j pe = some d) (hN : d + 4 ≤ N) (h : At m q (qo + d) (encodeLE 4 v)) (hv : v < 4294967296)
    (ht : t.bytes = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int t) pe) (.int t v) := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  rw [encodeLE_length] at h1 h2
  exact evLoadIntAt lc m false _ q (qo + d) blk t 4 v (O.offE hj hd (by omega)) ht hm h1
    (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hv) h2

/-- The context's option flags. -/
theorem ctx_i32 {a b : Nat} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) (ho : a + b + 4 ≤ 304) :
    ∃ n, EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.field (.var 0) a) b)) (.int IntTy.i32 n) := by
  have hl := S.env.ctxLen
  exact ⟨decodeLE ((c.drop (a + b)).take 4), EvE.load (EvE.field (evFieldVar (o := a) h0 S.env.ctx (by omega))
    (by simp only [ptrAddN, S.env.ctx]; rw [if_pos (by omega)])) (by
      simp only [load, readBytes, S.env.ctx, Ty.size, show IntTy.i32.bytes = 4 from rfl, Nat.zero_add,
        show a + b + 4 ≤ c.length by omega, if_true, Res.bind_eq, Res.bind_ok]; rfl)⟩

/-- `if (s.len == 0) s = "default";` -/
theorem Goal.strDefault {s dflt : Bytes} {k n : Nat} (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (h0 : lc 0 = some (.ptr w.cb 0)) (hj : lc j = some (.ptr q qo)) (hd : offE j pe = some d) (hN : d + 16 ≤ N)
    (hF : ⟨d, 16, StrC q (qo + d) s⟩ ∈ F)
    (hl : k + dflt.length ≤ Gen.literals.length ∧ (Gen.literals.drop k).take dflt.length = dflt)
    (hn : n = dflt.length) (hn' : n < 2147483648)
    (kk : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 16, StrC q (qo + d) x⟩ :: cutFd d 16 F)
      (Q ∧ orDefault s dflt = x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.ite (.bin .eq (some IntTy.u32) (.load (.int IntTy.u32) (.field pe 8))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (.call none 134 [.var 0, .const (.ptr 4096 k),
        .cast IntTy.u32 (.const (.int IntTy.i32 n)), pe]) .skip) rest) := by
  have hs := r.now hF
  have he := EvE.bin (ld32 (t := IntTy.u32) (pe := .field pe 8) (d := d + 8) r.out hj
    (by simp only [offE, hd]) (by omega) (by rw [← Nat.add_assoc]; exact hs.1) hs.2.1 rfl)
    (EvE.cast (EvE.const (.int IntTy.i32 0)) (vfree_cast_u32_i32 0 (by omega)))
    (evalBin_eq_u32' _ 0 hs.2.1 (by omega))
  by_cases hz : s = []
  · subst hz hn
    obtain ⟨m', hx, hr⟩ := ctx_str_call (q := q) (qo := qo + d) r.T.st (r.out.sub (by omega) (by omega))
      (s := dflt) (by omega) (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.const (.ptr 4096 k)) (EvArgs.cons
        (EvE.cast (EvE.const _) (vfree_cast_u32_i32 dflt.length hn')) (EvArgs.cons
          (r.out.offE hj hd (by omega)) EvArgs.nil))))
      (Or.inr ⟨4096, k, rfl, ⟨_, r.T.st.lits, hl⟩, r.T.st.litJ⟩)
    obtain ⟨A', c', x, r'⟩ := r.res hN hr
    refine Goal.seq (ExS.ite (bc := true) he rfl hx) (kk _ A' c' x ?_)
    exact r'.weak (fun _ h => h) fun h => ⟨h.1, by simpa [orDefault] using h.2⟩
  · have hz' : s.length ≠ 0 := fun h => hz (List.length_eq_zero_iff.1 h)
    refine Goal.seq (ExS.ite (bc := false) he (by rw [truthy_boolVal]; simp [hz']) ExS.skip) (kk _ A c s ?_)
    refine ⟨r.T, r.O, fun f hf => ?_, fun h => ⟨r.sp h, by simp [orDefault, hz]⟩⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact r.fd _ hF
    · exact r.fd _ (mem_cutFd hf).1

/-- The same lookup as a call statement. -/
theorem Goal.get' {j jo : Nat} {kp op : Val} {ov : Value} (key : String) (S : w.St m A c) (ho : lc jo = some op)
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key))
    (k : ∀ p, w.JV p (get? ov (str key)) → Wp Post (lc.upd j p) m rest) :
    Wp Post lc m (.seq (.call (some j) 126 [.var jo, .const kp]) rest) := by
  obtain ⟨r, hr, h2⟩ := object_get_in_ev (s := ⟨frameLocals [0, 1] [op, kp], m, false⟩) (a := .var 0) (ke := .var 1)
    (EvE.var rfl) (EvE.var rfl) (hv.at S) (hk.at S) hk.ne hk.len
  exact Goal.seq (ExS.call_dst (s := ⟨lc, m, false⟩) (fn := Gen.tg3__json_get) (EvArgs.cons (EvE.var ho)
    (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl (ExS.ret hr)) (k r
      (JV.of S h2 (fun v h => (hv.fits ov rfl).get? h) (fun v h => (hv.small ov rfl).get? h)))

/-- `tg3json_object_get` -/
theorem Goal.oget {j jo : Nat} {kp op : Val} {ov : Value} (key : String) (S : w.St m A c) (ho : lc jo = some op)
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key))
    (k : ∀ p, w.JV p (get? ov (str key)) → Wp Post (lc.upd j p) m rest) :
    Wp Post lc m (.seq (.set j (.call 125 [.var jo, .const kp])) rest) := by
  obtain ⟨r, h1, h2⟩ := object_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var ho) (EvE.const kp) (hv.at S) (hk.at S)
    hk.ne hk.len
  exact Goal.seq (ExS.set h1) (k r (JV.of S h2 (fun v h => (hv.fits ov rfl).get? h)
    (fun v h => (hv.small ov rfl).get? h)))

end

/-- `it->is_...` tests of nested objects: a parser of the whole struct. -/
def ObjOk (w : World) {α : Type} (f N : Nat) (C : Nat → Nat → α → Mem → Prop) (spec : Value → Option α) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr} {op : Val} {ov : Value},
    w.St m A c → w.Out m A q qo N → w.JV op (some ov) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo] →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C (spec ov)

/-- A parser of the object member `key`. -/
def KeyOk (w : World) {α : Type} (f N : Nat) (C : Nat → Nat → α → Mem → Prop)
    (spec : Value → String → Option α) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr} {op kp : Val} {ov : Value}
    {key : String}, w.St m A c → w.Out m A q qo N → w.JV op (some ov) → w.Key kp (str key) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo] →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C (spec ov key)

section
variable {Post : Outcome → State → Prop} {lc : Locals} {rest : Stmt} {pe : Expr} {j jo d k f : Nat} {op kp : Val}
  {ov : Value} {α : Type} {C : Nat → Nat → α → Mem → Prop}

theorem Goal.obj {spec : Value → Option α} (h : w.ObjOk f k C spec) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo j op ov q qo) (hd : offE j pe = some d) (hN : d + k ≤ N)
    (kk : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, k, C q (qo + d) x⟩ :: cutFd d k F) (Q ∧ spec ov = some x) m' A' c' →
      Wp Post lc m' rest) : Wp Post lc m (.seq (.call none f [.var 0, .var jo, pe]) rest) :=
  Goal.res r hN (h r.T.st (r.out.sub (by omega) (by omega)) a.jv (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho)
    (EvArgs.cons (r.out.offE a.hp hd (by omega)) EvArgs.nil)))) kk

theorem Goal.keyObj {spec : Value → String → Option α} (h : w.KeyOk f k C spec) (key : String)
    (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo j op ov q qo) (hk : w.Key kp (str key)) (hd : offE j pe = some d) (hN : d + k ≤ N)
    (kk : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, k, C q (qo + d) x⟩ :: cutFd d k F)
      (Q ∧ spec ov key = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none f [.var 0, .var jo, .const kp, pe]) rest) :=
  Goal.res r hN (h r.T.st (r.out.sub (by omega) (by omega)) a.jv hk (EvArgs.cons (EvE.var a.h0)
    (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons (r.out.offE a.hp hd (by omega)) EvArgs.nil))))) kk

/-- `field = constant;` for a `uint32_t` member. -/
theorem Goal.setU32 {vE : Expr} (v : Nat) (r : w.Run m0 A0 c0 q qo N F Q m A c) (hp : lc j = some (.ptr q qo))
    (hd : offE j pe = some d) (hN : d + 4 ≤ N) (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.u32 v))
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (⟨d, 4, (At · q (qo + d) (encodeLE 4 v))⟩ :: cutFd d 4 F) Q m' A' c' →
      Wp Post lc m' rest) :
    Wp Post lc m (.seq (.store (.int IntTy.u32) pe vE) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := 4) (by omega) (by omega)
  obtain ⟨m', hx, T, a⟩ := store_u32 r.T.st O (r.out.offE hp hd (by omega)) hv
  exact Goal.seq hx (k _ _ _ (r.put hN T (O.holds T a (Nat.le_refl _) (by simp))))

end

/-- Several members as one. -/
theorem Run.group (G : List Fd) {d k : Nat} {P : Mem → Prop} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hd : d + k ≤ N)
    (hG : ∀ f ∈ G, f ∈ F) (hG' : ∀ f ∈ G, d ≤ f.off ∧ f.off + f.wd ≤ d + k)
    (hP : ∀ m, (∀ f ∈ G, f.P m) → P m) : w.Run m0 A0 c0 q qo N (⟨d, k, P⟩ :: F) Q m A c := by
  refine (r.add hd ?_ (fun _ => trivial)).weak (fun _ h => h) And.left
  have : Holds w.ap w.cb m A (Rest m0 A0 q (qo + d) k) (fun m => ∀ f, f ∈ G → f.P m) :=
    Holds.all fun f => Holds.all fun hf => (r.fd f (hG f hf)).2.mono fun y i _ _ h =>
      ⟨h.1, fun hr => h.2 ⟨hr.1, by have := hr.2.1; have := hG' f hf; omega,
        by have := hr.2.2; have := hG' f hf; omega⟩⟩
  exact this.imp hP

theorem Args.keep {lc : Locals} {jo jp : Nat} {op v : Val} {ov : Value} (a : w.Args lc jo jp op ov q qo) {j : Nat}
    (h0 : 0 ≠ j) (ho : jo ≠ j) (hp : jp ≠ j) : w.Args (lc.upd j v) jo jp op ov q qo :=
  ⟨by simp [Locals.upd, h0, a.h0], by simp [Locals.upd, ho, a.ho], by simp [Locals.upd, hp, a.hp], a.jv⟩

/-- Context and output pointer, whatever the object. -/
def Base (w : World) (lc : Locals) (jp q qo : Nat) : Prop :=
  lc 0 = some (.ptr w.cb 0) ∧ lc jp = some (.ptr q qo)

theorem Args.base {lc : Locals} {jo jp : Nat} {op : Val} {ov : Value} (a : w.Args lc jo jp op ov q qo) :
    w.Base lc jp q qo := ⟨a.h0, a.hp⟩

theorem Base.keep {lc : Locals} {jp j : Nat} {v : Val} (a : w.Base lc jp q qo) (h0 : 0 ≠ j) (hp : jp ≠ j) :
    w.Base (lc.upd j v) jp q qo := ⟨by simp [Locals.upd, h0, a.1], by simp [Locals.upd, hp, a.2]⟩

/-- The nested object that has just been looked up. -/
theorem Base.sub {lc : Locals} {jp : Nat} {p : Val} {v : Value} (a : w.Base lc jp q qo) {j : Nat}
    (hv : w.JV p (some v)) (h0 : 0 ≠ j) (hp : jp ≠ j) : w.Args (lc.upd j p) j jp p v q qo :=
  ⟨by simp [Locals.upd, h0, a.1], by simp [Locals.upd], by simp [Locals.upd, hp, a.2], hv⟩

theorem Base.at3 {lc : Locals} {jp j : Nat} {p : Val} {v : Value} (a : w.Base lc jp q qo) (h : lc j = some p)
    (hv : w.JV p (some v)) : w.Args lc j jp p v q qo := ⟨a.1, h, a.2, hv⟩

/-! ### Tactics -/

/-- Finds a member in the list of known members. -/
macro "fd_mem" : tactic => `(tactic| (repeat first | exact List.Mem.head _ | apply List.Mem.tail))
syntax "base_ok" : tactic
macro_rules
  | `(tactic| base_ok) => `(tactic| first
    | exact Args.base (by assumption)
    | (refine Base.keep ?_ (by decide) (by decide); base_ok))
syntax "args_ok" : tactic
macro_rules
  | `(tactic| args_ok) => `(tactic| first
    | assumption
    | (refine Base.sub ?_ (by assumption) (by decide) (by decide); base_ok)
    | (refine Args.keep ?_ (by decide) (by decide) (by decide); args_ok))
/-- The members listed are among the known ones. -/
macro "fds_sub" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals fd_mem))
/-- A key literal of the C source. -/
macro "key_lit" S:term : tactic => `(tactic|
  exact lit_key $S (by decide) (by decide) (by decide) (by decide) (by decide))
/-- Initial members of a zeroed struct. -/
macro "zero_fds" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | omega
    | exact fun _ h => h.i32
    | exact fun _ h => h.u64
    | exact fun _ h => h.d64
    | exact fun _ h => h.strZ
    | exact fun _ h => h.arrZ))

abbrev I (q qo d : Nat) (x : Int32) : Fd := ⟨d, 4, I32 q (qo + d) x⟩
abbrev U (q qo d : Nat) (x : UInt64) : Fd := ⟨d, 8, U64 q (qo + d) x⟩
abbrev D (q qo d : Nat) (x : F64) : Fd := ⟨d, 8, D64 q (qo + d) x⟩
abbrev Sz (q qo d : Nat) : Fd := ⟨d, 16, StrZ q (qo + d)⟩
abbrev Az (q qo d : Nat) : Fd := ⟨d, 12, ArrZ q (qo + d)⟩

end World
end GlTF.C.Proofs
