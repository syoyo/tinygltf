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

/-! ### Goals -/

/-- Running `st` finishes the object: some outcome, and the result `C x` with
    `spec = some x` unless an error is recorded. -/
def Goal (w : World) {α : Type} (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo N : Nat)
    (C : Nat → Nat → α → Mem → Prop) (spec : Option α) (lc : Locals) (m : Mem) (st : Stmt) : Prop :=
  ∃ o s', ExS Gen.prog ⟨lc, m, false⟩ st o s' ∧ (o = .normal ∨ ∃ v, o = .ret v) ∧
    w.Res m0 A0 c0 s'.mem q qo N C spec

theorem Goal.seq {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc lc' : Locals} {a b : Stmt}
    (hx : ExS Gen.prog ⟨lc, m, false⟩ a .normal ⟨lc', m', false⟩)
    (h : w.Goal m0 A0 c0 q qo N C spec lc' m' b) : w.Goal m0 A0 c0 q qo N C spec lc m (.seq a b) := by
  obtain ⟨o, s', hy, ho, hr⟩ := h
  exact ⟨o, s', ExS.seq hx hy, ho, hr⟩

theorem Goal.ite {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {a b : Stmt}
    {e : Expr} {v : Val} {x : Bool} (he : EvE Gen.prog ⟨lc, m, false⟩ e v) (hv : truthy v = .ok x)
    (h1 : x = true → w.Goal m0 A0 c0 q qo N C spec lc m a)
    (h2 : x = false → w.Goal m0 A0 c0 q qo N C spec lc m b) :
    w.Goal m0 A0 c0 q qo N C spec lc m (.ite e a b) := by
  cases x with
  | true => obtain ⟨o, s', hx, h⟩ := h1 rfl; exact ⟨o, s', ExS.ite (bc := true) he hv hx, h⟩
  | false => obtain ⟨o, s', hx, h⟩ := h2 rfl; exact ⟨o, s', ExS.ite (bc := false) he hv hx, h⟩

/-- The last statement: from here on it is about the collected members. -/
theorem Run.done {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {st : Stmt}
    {o : Outcome} (r : w.Run m0 A0 c0 q qo N F Q m A c) (x : α)
    (hx : ExS Gen.prog ⟨lc, m, false⟩ st o ⟨lc, m, false⟩) (ho : o = .normal ∨ ∃ v, o = .ret v)
    (hC : ∀ m, (∀ f ∈ F, f.P m) → C q qo x m) (hs : Q → spec = some x) :
    w.Goal m0 A0 c0 q qo N C spec lc m st := by
  refine ⟨o, _, hx, ho, A, c, x, r.T, fun m' A' h1 h2 => hC m' fun f hf => ?_, fun h => hs (r.sp h)⟩
  obtain ⟨h3, h4⟩ := r.fd f hf
  exact h4 m' A' (h1.weaken fun y i _ _ h => ⟨h.1, fun hr => h.2 ⟨hr.1, by have := hr.2.1; omega,
    by have := hr.2.2; omega⟩⟩) h2

/-- From a finished function body to the call statement. -/
theorem Goal.call {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {args : List Expr}
    {vs : List Val} {f : Nat} {fn : Func} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs)
    (hf : Gen.prog f = some fn) (hl : fn.params.length = vs.length)
    (h : w.Goal m A c q qo N C spec (frameLocals fn.params vs) m fn.body) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C spec := by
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
    (O : w.Out m A q qo n) (T : w.To m A c m' A' c' R) (h : Zs q qo n m') (hd : d + k ≤ n) :
    Holds w.ap w.cb m' A' (Rest m A q (qo + d) k) (Zs q (qo + d) k) := by
  obtain ⟨blk, hm, hl, hz⟩ := h
  have O' := O.next T
  have ha : At m' q (qo + d) (List.replicate k 0) := by
    have := (show Zs q qo n m' from ⟨blk, hm, hl, hz⟩).at (d := qo + d) (k := k) (by omega) (by omega)
    rwa [encodeLE_zero] at this
  refine (Holds.at ha O.own (fun i h1 h2 => (O'.old (i := i) (by simp at h2; omega) (by simp at h2; omega)).2)
    (fun i h1 h2 h => h.2 ⟨rfl, h1, by simpa using h2⟩)).imp fun m ⟨b, h1, h2, h3⟩ => ⟨b, h1, by simpa using h2,
      fun i hi hi' => ?_⟩
  have := congrArg (·[i - (qo + d)]?) h3
  simp only [List.length_replicate] at this
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show qo + d + (i - (qo + d)) = i by omega,
    List.getElem?_replicate, if_pos (by omega)] at this
  exact this

theorem Goal.zero {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {rest : Stmt}
    {j : Nat} (F : List Fd) (S : w.St m A c) (O : w.Out m A q qo N) (hj : lc j = some (.ptr q qo))
    (hN : N < 18446744073709551616)
    (hF : ∀ f ∈ F, f.off + f.wd ≤ N ∧ ∀ m, Zs q (qo + f.off) f.wd m → f.P m)
    (k : ∀ m' A' c', w.Run m A c q qo N F True m' A' c' → w.Goal m A c q qo N C spec lc m' rest) :
    w.Goal m A c q qo N C spec lc m (.seq (.call none 141 [.var j, .const (.int IntTy.u64 N)]) rest) := by
  obtain ⟨m', A', c', hx, T, hz⟩ := zero_call (args := [.var j, .const (.int IntTy.u64 N)]) S O hN
    (EvArgs.cons (EvE.var hj) (EvArgs.cons (EvE.const _) EvArgs.nil))
  exact Goal.seq hx (k m' A' c' ⟨T, O, fun f hf => ⟨(hF f hf).1, (zs_holds O T hz (hF f hf).1).imp (hF f hf).2⟩,
    fun _ => trivial⟩)

/-! ### Steps -/

section
variable {α : Type} {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {lc : Locals} {rest : Stmt}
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
      (Q ∧ FromJson.int ov key dv req = some x) m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m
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
      (Q ∧ FromJson.uint64 ov key req = some x) m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m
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
      (Q ∧ FromJson.double ov key dv req = some x) m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m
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
      (Q ∧ FromJson.bool ov key = some x) m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m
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
      (Q ∧ FromJson.string ov key req = some x) m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m
      (.seq (.call none 135 [.var 0, .var jo, .const kp, pe, .const (boolVal req), path]) rest) := by
  obtain ⟨m', hx, hr⟩ := string_call (req := req) r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega))
    (r.now hF) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (hpa _) EvArgs.nil)))))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x r')

theorem Goal.extras (hopt : w.Opts) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hd : offE jp pe = some d) (hN : d + 72 ≤ N)
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (cutFd d 72 F) Q m' A' c' → w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m (.seq (.call none 147 [.var 0, .var jo, pe]) rest) := by
  obtain ⟨m', A', c', hx, T⟩ := extras_call hopt r.T.st (r.out.sub (qo' := qo + d) (n' := 72) (by omega) (by omega))
    a.jv (args := [.var 0, .var jo, pe]) (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) EvArgs.nil)))
  exact Goal.seq hx (k _ _ _ (r.write hN T))

/-- `field = constant;` for an `int32_t` member. -/
theorem Goal.setI32 {vE : Expr} (x : Int32) (r : w.Run m0 A0 c0 q qo N F Q m A c) (hp : lc jp = some (.ptr q qo))
    (hd : offE jp pe = some d) (hN : d + 4 ≤ N)
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.i32 (wrap32 x)))
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (⟨d, 4, I32 q (qo + d) x⟩ :: cutFd d 4 F) Q m' A' c' →
      w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m (.seq (.store (.int IntTy.i32) pe vE) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := 4) (by omega) (by omega)
  obtain ⟨m', hx, T, a⟩ := store_i32 r.T.st O (r.out.offE hp hd (by omega)) hv
  exact Goal.seq hx (k _ _ _ (r.put hN T (O.holds T a (Nat.le_refl _) (by simp))))

/-- `field = constant;` for a `double` member. -/
theorem Goal.setF64 {vE : Expr} (x : F64) (r : w.Run m0 A0 c0 q qo N F Q m A c) (hp : lc jp = some (.ptr q qo))
    (hd : offE jp pe = some d) (hN : d + 8 ≤ N)
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.f64 x.bits.toNat))
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (⟨d, 8, D64 q (qo + d) x⟩ :: cutFd d 8 F) Q m' A' c' →
      w.Goal m0 A0 c0 q qo N C spec lc m' rest) :
    w.Goal m0 A0 c0 q qo N C spec lc m (.seq (.store .f64 pe vE) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := 8) (by omega) (by omega)
  obtain ⟨m', hx, T, a⟩ := store_f64 r.T.st O (r.out.offE hp hd (by omega)) hv
  exact Goal.seq hx (k _ _ _ (r.put hN T (O.holds T a (Nat.le_refl _) (by simp))))

end

/-! ### Tactics -/

/-- Finds a member in the list of known members. -/
macro "fd_mem" : tactic => `(tactic| (repeat first | exact List.Mem.head _ | apply List.Mem.tail))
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
