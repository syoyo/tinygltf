/-
  T5: error reports, `tg3__array_count_ok` and the number, integer and string
  array parsers.
-/
import GlTF.C.Proofs.T5Fill

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World}

/-- The step touches no earlier data (only the parse context and new memory). -/
abbrev Nil : Nat → Nat → Prop := fun _ _ => False

theorem To.ofNil {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop}
    (h : w.To m A c m' A' c' Nil) : w.To m A c m' A' c' R := h.mono fun _ _ _ _ h => h.elim

/-- Output bytes that a step does not touch stay. -/
theorem To.at {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop} {q qo n d : Nat}
    {bs : Bytes} (h : w.To m A c m' A' c' R) (O : w.Out m A q qo n) (ha : At m q d bs)
    (hd : qo ≤ d) (hw : d + bs.length ≤ qo + n)
    (hR : ∀ i, d ≤ i → i < d + bs.length → ¬ R q i) : At m' q d bs :=
  h.step.at ha O.own (fun i h1 h2 => (O.old (i := i) (by omega) (by omega)).2) hR

/-! ### Error reports -/

theorem ctxp {m : Mem} {A : Arena} {c : Block} {lc : Locals} (S : w.St m A c)
    (h0 : lc 0 = some (.ptr w.cb 0)) {k : Nat} (hk : k + 8 ≤ 304) :
    ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 0) k)) v := by
  have hl := S.env.ctxLen
  have hc := S.env.ctx
  exact ⟨_, EvE.load (evFieldVar h0 hc (by omega)) (by
    simp only [load, readBytes, hc, Ty.size, show 0 + k + 8 ≤ c.length by omega, if_true,
      Res.bind_eq, Res.bind_ok]; rfl)⟩

theorem evArgs_ex {s : State} : ∀ {es : List Expr}, (∀ e ∈ es, ∃ v, EvE Gen.prog s e v) →
    ∃ vs, EvArgs Gen.prog s es vs
  | [], _ => ⟨[], EvArgs.nil⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := h e (by simp)
    obtain ⟨vs, hvs⟩ := evArgs_ex (es := es) fun e he => h e (by simp [he])
    exact ⟨_, EvArgs.cons hv hvs⟩

def errJ (args : List Expr) : Stmt :=
  .seq (.store (.int IntTy.i32) (.field (.var 0) 284) (.const (.int IntTy.i32 1))) (.sink args)

theorem err_step {m : Mem} {A : Arena} {c : Block} {lc : Locals} {args : List Expr}
    (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (ha : ∀ m' c', w.St m' A c' → ∀ e ∈ args, ∃ v, EvE Gen.prog ⟨lc, m', false⟩ e v)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (errJ args) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c' Nil ∧ hasErr c' := by
  have hl := S.env.ctxLen
  have hE := CtxTo.setErr S.env.ctxLen
  obtain ⟨E', S'⟩ := S.env.setCtx hE.1 Nil
  have T := S.next E' hE.1 (fun _ => hE.2) S' (fun _ _ _ h => h)
  obtain ⟨vs, hv⟩ := evArgs_ex (ha _ _ T.st)
  obtain ⟨v0, e1, e2⟩ := T.st.env.ctxErr.ev (cq := 0) (rr := false) h0 T.st.env.ctx
  exact ⟨_, _, ExS.seq (ExS.store (evFieldVar h0 S.env.ctx (by omega)) (EvE.const _) rfl
    (by
      have h := store_int m w.cb 284 c S.env.ctx IntTy.i32 1 (show 284 + 4 ≤ _ by omega)
      simpa [show IntTy.i32.bytes = 4 from rfl] using h))
    (ExS.sink hv rfl (hv.sinkOk hhd e1 e2)), T, hE.2⟩

/-- Arguments of `TG3__CTX_ERROR*` always evaluate. -/
macro "sink_ok" : tactic => `(tactic| (
  intro m' c' S'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact ctxp S' (by assumption) (by omega)
    | exact ⟨_, EvE.const _⟩
    | exact ⟨_, EvE.cast (EvE.const _) rfl⟩
    | exact ⟨_, EvE.var (by assumption)⟩
    | exact ⟨_, EvE.cast (EvE.var (by assumption)) rfl⟩))

theorem res_zero {α : Type} {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo n : Nat}
    {C : Nat → Nat → α → Mem → Prop} {spec : Option α} {x : α}
    (T : w.To m A c m' A' c' (Reg q qo n)) (he : hasErr c')
    (h : Holds w.ap w.cb m' A' (Rest m A q qo n) (C q qo x)) : w.Res m A c m' q qo n C spec :=
  ⟨A', c', x, T, h, fun h => absurd he h⟩

/-! ### `tg3__array_count_ok` -/

theorem cast_u32_u64 {n : Nat} (h : n < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u64 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.u32, IntTy.u64, IntTy.modulus]; omega

theorem count_call {m : Mem} {A : Arena} {c : Block} {lc : Locals} {args : List Expr} {path : Val}
    {n sz d : Nat} (S : w.St m A c) (hsz : 0 < sz)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr w.cb 0, .int IntTy.u64 n, .int IntTy.u64 sz, path]) :
    ∃ m' c' b, ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 136 args) .normal
        ⟨lc.upd d (boolVal b), m', false⟩ ∧ w.To m A c m' A c' Nil ∧
      ((b = true ∧ n < 4294967296 ∧ n * sz < 18446744073709551616) ∨ (b = false ∧ hasErr c')) := by
  generalize hlc : frameLocals [0, 1, 2, 3] [.ptr w.cb 0, .int IntTy.u64 n, .int IntTy.u64 sz, path] = l
  have h0 : l 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
  have h1 : l 1 = some (.int IntTy.u64 n) := by rw [← hlc]; rfl
  have h2 : l 2 = some (.int IntTy.u64 sz) := by rw [← hlc]; rfl
  have h3 : l 3 = some path := by rw [← hlc]; rfl
  have g1 := evGtU64 l m false n 4294967295 (.var 1) (.cast IntTy.u64 (.const (.int IntTy.u32 4294967295)))
    (EvE.var h1) (EvE.cast (EvE.const _) rfl)
  have g2 := evGtU64 l m false sz 0 (.var 2) (.cast IntTy.u64 (.const (.int IntTy.u32 0)))
    (EvE.var h2) (EvE.cast (EvE.const _) rfl)
  have g3 := evGtU64 l m false n (18446744073709551615 / sz) (.var 1)
    (.bin .div (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 2)) (EvE.var h1)
    (evDivU64 l m false _ _ _ _ (EvE.const _) (EvE.var h2) (by omega))
  rw [show (decide (sz > 0)) = true by simpa using hsz] at g2
  have g := ev_lor g1 (fun _ => EvE.land_true g2 rfl g3 (truthy_boolVal _))
  by_cases hb : n < 4294967296 ∧ n ≤ 18446744073709551615 / sz
  · refine ⟨m, c, true, ExS.call_dst (s := ⟨lc, m, false⟩) (s' := ⟨l, m, false⟩) (fn := Gen.tg3__array_count_ok) ha rfl rfl
      ?_, S.refl _, Or.inl ⟨rfl, hb.1, ?_⟩⟩
    · show ExS _ ⟨frameLocals [0, 1, 2, 3] _, _, _⟩ _ _ _
      rw [hlc]
      exact ExS.seq (ExS.ite (bc := false) g (by
        rw [truthy_boolVal]; congr 1; simp; omega) ExS.skip) (ExS.ret (EvE.const _))
    · have := (Nat.le_div_iff_mul_le hsz).1 hb.2; omega
  · obtain ⟨m', c', hx, T, he⟩ := err_step (lc := l) S h0 (args := [(.load .ptr (.field (.var 0) 8)),
      (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 50))), (.const .null), (.const (.ptr 4096 4124)),
      (.var 3)]) (by sink_ok)
    refine ⟨m', c', false, ExS.call_dst (s := ⟨lc, m, false⟩) (s' := ⟨l, m', false⟩) (fn := Gen.tg3__array_count_ok) ha rfl rfl
      ?_, T, Or.inr ⟨rfl, he⟩⟩
    show ExS _ ⟨frameLocals [0, 1, 2, 3] _, _, _⟩ _ _ _
    rw [hlc]
    exact ExS.seq_ret (ExS.ite (bc := true) g (by rw [truthy_boolVal]; congr 1; simp; omega)
      (ExS.seq hx (ExS.ret (EvE.const _))))

/-! ### Arrays -/

/-- An array member: pointer at `qo`, `uint32_t` count at `qo + 8`. -/
def ArrC {α : Type} (sz : Nat) (C : Nat → Nat → α → Mem → Prop) (q qo : Nat) (xs : List α)
    (m : Mem) : Prop :=
  At m q (qo + 8) (encodeLE 4 xs.length) ∧ xs.length < 4294967296 ∧
    ((xs = [] ∧ At m q qo (encodeLE 8 0)) ∨
     ∃ b o, b < 4294967295 ∧ o + xs.length * sz < 4294967296 ∧
       At m q qo (encodeLE 8 (ptrPack (.ptr b o))) ∧ Elems sz C b o xs m)

/-- A null array, as in initialised structs. -/
def ArrZ (q qo : Nat) (m : Mem) : Prop := At m q qo (encodeLE 8 0) ∧ At m q (qo + 8) (encodeLE 4 0)

theorem arrZ_holds {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {m m' : Mem}
    {A A' : Arena} {c c' : Block} {q qo : Nat} {R : Nat → Nat → Prop} (O : w.Out m A q qo 12)
    (T : w.To m A c m' A' c' R) (h : ArrZ q qo m') :
    Holds w.ap w.cb m' A' (Rest m A q qo 12) (ArrC sz C q qo []) :=
  ((O.holds T h.1 (Nat.le_refl _) (by simp)).and (O.holds T h.2 (by omega) (by simp))).imp
    fun _ h => ⟨h.2, Nat.zero_lt_succ _, Or.inl ⟨rfl, h.1⟩⟩

theorem ArrZ.keep {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo : Nat} (h : ArrZ q qo m)
    (O : w.Out m A q qo 12) (T : w.To m A c m' A' c' Nil) : ArrZ q qo m' :=
  ⟨T.at O h.1 (Nat.le_refl _) (by simp) (fun _ _ _ h => h),
   T.at O h.2 (by omega) (by simp) (fun _ _ _ h => h)⟩

/-- Storing the pointer and the count of an array. -/
theorem store_arr {m : Mem} {A : Arena} {c : Block} {q qo n : Nat} {lc : Locals} {pE nE : Expr}
    {p : Val} (S : w.St m A c) (O : w.Out m A q qo 12) (h3 : lc 3 = some (.ptr q qo))
    (h4 : lc 4 = some (.ptr q (qo + 8))) (hp : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ pE p)
    (hn : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ nE (.int IntTy.u32 n)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.store .ptr (.var 3) pE) (.seq (.store (.int IntTy.u32) (.var 4) nE)
          (.ret (some (.const (.int IntTy.i32 1)))))) (.ret (some (boolVal true))) ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 12) ∧ At m' q qo (encodeLE 8 (ptrPack p)) ∧
      At m' q (qo + 8) (encodeLE 4 n) := by
  obtain ⟨m1, x1, T1, a1⟩ := store_p S (O.sub (Nat.le_refl _) (by omega)) (EvE.var h3) (hp m)
  have O1 := O.next T1
  obtain ⟨m2, x2, T2, a2⟩ := store_u32 T1.st (O1.sub (qo' := qo + 8) (by omega) (by omega))
    (EvE.var h4) (hn m1)
  refine ⟨m2, ExS.seq x1 (ExS.seq x2 (ExS.ret (EvE.const _))),
    (T1.mono fun x i _ _ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩).trans T2
      fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩,
    T2.at O1 a1 (Nat.le_refl _) (by simp) fun i h1 h2 h => ?_, a2⟩
  have := h.2.1; simp at h2; omega

/-- Locals of the array parsers inside the element loop. -/
structure ALoc (w : World) (q qo n b o : Nat) (it kv par : Val) (i : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h2 : lc 2 = some kv
  h3 : lc 3 = some (.ptr q qo)
  h4 : lc 4 = some (.ptr q (qo + 8))
  h6 : lc 6 = some par
  h7 : lc 7 = some it
  h8 : lc 8 = some (.int IntTy.u64 n)
  h9 : lc 9 = some (.int IntTy.u64 i)
  h10 : lc 10 = some (.ptr b o)

theorem ALoc.upd {q qo n b o i j : Nat} {it kv par v : Val} {lc : Locals}
    (h : w.ALoc q qo n b o it kv par i lc) (hj : 10 < j) : w.ALoc q qo n b o it kv par i (lc.upd j v) := by
  obtain ⟨h0, h2, h3, h4, h6, h7, h8, h9, h10⟩ := h
  constructor <;> simp only [Locals.upd] <;> rw [if_neg (by omega)] <;> assumption

theorem ALoc.next {q qo n b o i : Nat} {it kv par : Val} {lc : Locals}
    (h : w.ALoc q qo n b o it kv par i lc) :
    w.ALoc q qo n b o it kv par (i + 1) (lc.upd 9 (.int IntTy.u64 (i + 1))) := by
  obtain ⟨h0, h2, h3, h4, h6, h7, h8, h9, h10⟩ := h
  constructor <;> first | rfl | assumption

/-- What the loop body does with element `v` at index `i`. -/
def ElemOk (w : World) {α : Type} (sz : Nat) (C : Nat → Nat → α → Mem → Prop)
    (el : Value → Option α) (body : Stmt) : Prop :=
  ∀ {q qo n b o i : Nat} {it kv par : Val} {vs : List Value} {v : Value} {lc : Locals} {m : Mem}
    {A : Arena} {c : Block}, w.ALoc q qo n b o it kv par i lc → w.St m A c →
    w.Out m A b (o + i * sz) sz → w.JV it (some (.array vs)) → vs[i]? = some v →
    i < 18446744073709551616 →
    ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
      (((out = .normal ∨ out = .cont) ∧ w.ALoc q qo n b o it kv par i lc' ∧
          w.Res m A c m' b (o + i * sz) sz C (el v)) ∨
       (out = .ret (some (boolVal false)) ∧ ∃ A' c',
          w.To m A c m' A' c' (Reg b (o + i * sz) sz) ∧ hasErr c'))

def arrRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))
def zeroArr : Stmt :=
  .seq (.store .ptr (.var 3) (.const .null)) (.seq
    (.store (.int IntTy.u32) (.var 4) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
    (.ret (some (.const (.int IntTy.i32 1)))))
def reqArgs : List Expr := [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
  (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 12))),
  (.var 6), (.const (.ptr 4096 3875)), (.var 2)]

def arrTail (sz : Nat) (body : Stmt) : Stmt :=
  .seq (.call (some 8) 122 [.var 7])
    (.seq (.ite (.bin .eq (some IntTy.u64) (.var 8) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) zeroArr .skip)
      (.seq (.call (some 11) 136 [.var 0, .var 8, .const (.int IntTy.u64 sz), .var 2])
        (.seq (.ite (.un .lnot IntTy.i32 (.var 11)) arrRet0 .skip)
          (.seq (.call (some 10) 133 [.var 0, .bin .mul (some IntTy.u64) (.var 8) (.const (.int IntTy.u64 sz)), .var 6])
            (.seq (.ite (.un .lnot IntTy.i32 (.var 10)) arrRet0 .skip)
              (.seq (.seq (.set 9 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (forS 9 8 body))
                (.seq (.store .ptr (.var 3) (.var 10))
                  (.seq (.store (.int IntTy.u32) (.var 4) (.cast IntTy.u32 (.var 8)))
                    (.ret (some (.const (.int IntTy.i32 1))))))))))))

def arrBody (sz : Nat) (na body : Stmt) : Stmt :=
  .seq (.set 7 (.call 126 [.var 1, .var 2]))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 7))
        (.seq (.ite (.var 5) (.seq (errJ reqArgs) arrRet0) .skip) zeroArr) .skip)
      (.seq (.ite (.un .lnot IntTy.i32 (.call 121 [.var 7])) na .skip) (arrTail sz body)))

theorem ev_mulU64 {lc : Locals} {m : Mem} {a b : Nat} {x y : Expr}
    (hx : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u64 a))
    (hy : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u64 b)) (h : a * b < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .mul (some IntTy.u64) x y) (.int IntTy.u64 (a * b)) :=
  evMulU64 lc m false a b x y hx hy h

theorem jv_len {it : Val} {vs : List Value} (h : w.JV it (some (.array vs))) :
    vs.length < 18446744073709551616 := by
  obtain ⟨b, o, ids, _, h, _⟩ := h.val
  cases h with
  | array_nil => simp
  | array_cons _ _ _ _ _ _ _ _ _ hc _ _ _ => exact hc.2.2

theorem mapM_of_get {α : Type} {el : Value → Option α} : ∀ {vs : List Value} {items : List α},
    items.length = vs.length → (∀ i, i < vs.length → vs[i]?.bind el = items[i]?) →
    vs.mapM el = some items
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, x :: items, h, hg => by
    have h0 : el v = some x := by simpa using hg 0 (by simp)
    have ht := mapM_of_get (vs := vs) (items := items) (el := el) (by simpa using h)
      fun i hi => by simpa using hg (i + 1) (by simpa using hi)
    simp [List.mapM_cons, h0, ht]

/-- The part of the array parsers after the member is known to be an array. -/
theorem arrTail_exs {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {el : Value → Option α}
    {body : Stmt} (hsz : 0 < sz) (hsz' : sz < 18446744073709551616) (hel : w.ElemOk sz C el body)
    {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {it kv par : Val}
    {vs : List Value} (S : w.St m A c) (O : w.Out m A q qo 12) (hz : ArrZ q qo m)
    (h0 : lc 0 = some (.ptr w.cb 0)) (h2 : lc 2 = some kv) (h3 : lc 3 = some (.ptr q qo))
    (h4 : lc 4 = some (.ptr q (qo + 8))) (h6 : lc 6 = some par) (h7 : lc 7 = some it)
    (hv : w.JV it (some (.array vs))) :
    ∃ r lc' m', ExS Gen.prog ⟨lc, m, false⟩ (arrTail sz body) (.ret (some r)) ⟨lc', m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC sz C) (vs.mapM el) := by
  have hn64 := jv_len hv
  -- count
  have x1 : ExS Gen.prog ⟨lc, m, false⟩ (.call (some 8) 122 [.var 7]) .normal
      ⟨lc.upd 8 (.int IntTy.u64 vs.length), m, false⟩ := by
    obtain ⟨l', hs⟩ := array_size_exs (ro := false) (hv.at S).at
    exact ExS.call_dst (s := ⟨lc, m, false⟩) (s' := ⟨l', m, false⟩) (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var h7) EvArgs.nil) rfl rfl hs
  generalize hl1 : lc.upd 8 (.int IntTy.u64 vs.length) = l1 at x1
  have a0 : l1 0 = some (.ptr w.cb 0) := by rw [← hl1]; exact h0
  have a2 : l1 2 = some kv := by rw [← hl1]; exact h2
  have a3 : l1 3 = some (.ptr q qo) := by rw [← hl1]; exact h3
  have a4 : l1 4 = some (.ptr q (qo + 8)) := by rw [← hl1]; exact h4
  have a6 : l1 6 = some par := by rw [← hl1]; exact h6
  have a7 : l1 7 = some it := by rw [← hl1]; exact h7
  have a8 : l1 8 = some (.int IntTy.u64 vs.length) := by rw [← hl1]; rfl
  have e0 := evEqU64 (s := ⟨l1, m, false⟩) (EvE.var a8)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hn64 (by decide)
  by_cases hnil : vs = []
  · subst hnil
    obtain ⟨m', hx, T, b1, b2⟩ := store_arr (pE := .const .null)
      (nE := .cast IntTy.u32 (.const (.int IntTy.i32 0))) (p := .null) (n := 0) S O a3 a4
      (fun _ => EvE.const _) (fun _ => EvE.cast (EvE.const _) rfl)
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq_ret (ExS.ite (bc := true) e0 rfl hx)), A, c, [], T,
      arrZ_holds O T ⟨b1, b2⟩, fun _ => rfl⟩
  have hpos : 0 < vs.length := List.length_pos_iff.2 hnil
  have x2 := ExS.ite (p := Gen.prog) (a := zeroArr) (b := .skip) (bc := false) e0
    (by rw [truthy_boolVal]; congr 1; simp; omega) ExS.skip
  -- count check
  obtain ⟨m1, c1, bb, x3, T1, hb⟩ := count_call (d := 11) (path := kv) (n := vs.length) (sz := sz) S hsz
    (EvArgs.cons (EvE.var a0) (EvArgs.cons (EvE.var a8) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.var a2) EvArgs.nil))))
  have hn11 := ev_lnot (EvE.var (p := Gen.prog) (s := ⟨l1.upd 11 (boolVal bb), m1, false⟩) (i := 11)
    (v := boolVal bb) (by simp [Locals.upd]))
  rcases hb with ⟨rfl, hn32, hmul⟩ | ⟨rfl, he⟩
  rotate_left
  · exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq_ret (ExS.ite (bc := true) hn11 rfl
      (ExS.ret (EvE.const _)))))), res_zero T1.ofNil he (arrZ_holds O T1 (hz.keep O T1))⟩
  have x4 := ExS.ite (p := Gen.prog) (a := arrRet0) (b := .skip) (bc := false) hn11 rfl ExS.skip
  -- allocation
  obtain ⟨r, m2, A2, c2, x5, T2, hr⟩ := alloc_call (d := 10) (path := par) (n := vs.length * sz)
    (lc := l1.upd 11 (boolVal true))
    (args := [.var 0, .bin .mul (some IntTy.u64) (.var 8) (.const (.int IntTy.u64 sz)), .var 6])
    T1.st hmul (Nat.ne_of_gt (Nat.mul_pos hpos hsz))
    (EvArgs.cons (EvE.var a0) (EvArgs.cons (ev_mulU64 (EvE.var a8) (EvE.const _) hmul)
      (EvArgs.cons (EvE.var a6) EvArgs.nil)))
  have T12 : w.To m A c m2 A2 c2 Nil := T1.trans T2 fun _ _ _ _ h => h
  rcases hr with ⟨rfl, he, _⟩ | ⟨b, o, rfl, rfl, OB, hb32, ho32, hnew⟩
  · have hn10 := evLnotNull (EvE.var (p := Gen.prog)
      (s := ⟨(l1.upd 11 (boolVal true)).upd 10 (resVal none), m2, false⟩) (i := 10) rfl)
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq_ret
      (ExS.ite (bc := true) hn10 rfl (ExS.ret (EvE.const _)))))))),
      res_zero T12.ofNil he (arrZ_holds O T12 (hz.keep O T12))⟩
  have hn10 : EvE Gen.prog ⟨(l1.upd 11 (boolVal true)).upd 10 (.ptr b o), m2, false⟩
      (.un .lnot IntTy.i32 (.var 10)) (boolVal false) := evLnotPtr (EvE.var rfl)
  have x6 := ExS.ite (p := Gen.prog) (a := arrRet0) (b := .skip) (bc := false) hn10 rfl ExS.skip
  -- the loop
  have x7 := ExS.set (p := Gen.prog) (s := ⟨(l1.upd 11 (boolVal true)).upd 10 (.ptr b o), m2, false⟩)
    (i := 9) (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
  have hL0 : w.ALoc q qo vs.length b o it kv par 0
      (((l1.upd 11 (boolVal true)).upd 10 (.ptr b o)).upd 9 (.int IntTy.u64 0)) :=
    ⟨a0, a2, a3, a4, a6, a7, a8, rfl, rfl⟩
  have hbody : ∀ i k lc m A c, i < vs.length → k ≤ i →
      (k = i ∧ w.ALoc q qo vs.length b o it kv par i lc) → w.St m A c → w.Out m A b (o + k * sz) sz →
      ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
        w.Iter C b (o + k * sz) sz (fun k lc => k = i + 1 ∧ w.ALoc q qo vs.length b o it kv par i lc) k (vs[i]?.bind el) m A c
          (some (boolVal false)) out lc' m' := by
    rintro i k lc m A c hi _ ⟨rfl, hl⟩ S' O'
    obtain ⟨out, lc', m', hx, h⟩ := hel hl S' O' hv (List.getElem?_eq_getElem hi) (by omega)
    refine ⟨out, lc', m', hx, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, ⟨rfl, h2⟩, by simpa [List.getElem?_eq_getElem hi] using h3⟩
    · exact Or.inr (Or.inr ⟨⟨_, rfl, h1⟩, h2⟩)
  obtain ⟨out, l3, m3, A3, c3, x8, T3, hout⟩ := fill_loop (w := w) (C := C) (sz := sz) (n := vs.length)
    (b := b) (o := o) (vi := 9) (vn := 8) (r0 := some (boolVal false)) (specs := fun i => vs[i]?.bind el)
    (body := body) (L := fun i k lc => k = i ∧ w.ALoc q qo vs.length b o it kv par i lc)
    (M := fun i k lc => k = i + 1 ∧ w.ALoc q qo vs.length b o it kv par i lc) hn64
    (fun _ _ _ h => h.2.h9) (fun _ _ _ h => h.2.h8) (fun _ _ _ h => h.2.h9)
    (fun _ _ _ h => ⟨h.1, h.2.next⟩)
    hbody T2.st OB ⟨rfl, hL0⟩
  have T123 : w.To m A c m3 A3 c3 Nil := T12.trans T3 fun x i hx ho h => by
    obtain ⟨rfl, h1, h2⟩ := h
    exact hnew i h1 h2 (T1.step.old T1.st.env.nodup hx ho)
  have pre := fun {o' s'} (h : ExS Gen.prog ⟨l3, m3, false⟩ (.seq (.store .ptr (.var 3) (.var 10))
      (.seq (.store (.int IntTy.u32) (.var 4) (.cast IntTy.u32 (.var 8)))
        (.ret (some (.const (.int IntTy.i32 1)))))) o' s') (h' : out = .normal) =>
    ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq x6
      (ExS.seq (ExS.seq x7 (h' ▸ x8)) h))))))
  rcases hout with ⟨rfl, items, hle, ⟨hk, hL⟩, hH, hsp⟩ | ⟨⟨_, h, rfl⟩, he⟩
  · have O3 := O.next T123
    obtain ⟨m4, x9, T4, b1, b2⟩ := store_arr (pE := .var 10) (nE := .cast IntTy.u32 (.var 8)) (p := .ptr b o)
      (n := vs.length) T3.st O3 hL.h3 hL.h4 (fun _ => EvE.var hL.h10)
      (fun _ => EvE.cast (EvE.var hL.h8) (cast_u32_u64 hn32))
    have TT := T123.ofNil (R := Reg q qo 12) |>.trans T4 fun _ _ _ _ h => h
    refine ⟨_, _, _, pre x9 rfl, A3, c3, items, TT, ?_, fun he => ?_⟩
    · have hne : ∀ i, qo ≤ i → i < qo + 12 → ¬ Reg b o (vs.length * sz) q i := fun i h1 h2 h => by
        obtain ⟨rfl, h3, h4⟩ := h
        exact hnew i h3 h4 (T1.step.old T1.st.env.nodup O.own (O.old h1 h2))
      have g := (hH.step T4.step (fun x i hx _ h => by
        obtain ⟨rfl, h1, h2⟩ := h
        exact ⟨T2.step.old T2.st.env.nodup hx (T1.step.old T1.st.env.nodup hx (O.old h1 h2)),
          hne i h1 h2⟩) T4.st.env.nodup).mono (W' := Rest m A q qo 12) fun x i hx _ h =>
        ⟨T12.step.old T12.st.env.nodup hx h.1, fun hr => by
          obtain ⟨rfl, h1, h2⟩ := hr
          exact hnew i h1 h2 (T1.step.old T1.st.env.nodup hx h.1)⟩
      refine (g.and ((O.holds TT b1 (Nat.le_refl _) (by simp)).and
        (O.holds TT b2 (by omega) (by simp)))).imp fun _ h => ?_
      rw [← hk] at h
      exact ⟨h.2.2, by omega, Or.inr ⟨b, o, hb32, by rw [hk]; exact ho32, h.2.1, h.1⟩⟩
    · obtain ⟨h1, h2⟩ := hsp he
      exact mapM_of_get h1 h2
  · exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq x6
      (ExS.seq_ret (ExS.seq x7 x8))))))),
      res_zero T123.ofNil he (arrZ_holds O T123 (hz.keep O T123))⟩

/-! ### The three element bodies -/

theorem ev_index {lc : Locals} {m : Mem} {b o i sz n vb vi : Nat} {A : Arena} (O : w.Out m A b (o + i * sz) n)
    (hb : lc vb = some (.ptr b o)) (hi : lc vi = some (.int IntTy.u64 i)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.var vb) (.var vi) sz) (.ptr b (o + i * sz)) := by
  obtain ⟨blk, h⟩ := O.ex
  refine EvE.index (EvE.var hb) (EvE.var hi) ?_
  have := h.len
  simp [IntTy.u64, ptrAddN, h.mem, show o + i * sz ≤ blk.length by omega]

/-- `item = tg3json_array_get(it, i)` -/
theorem elem_get {lc : Locals} {m : Mem} {A : Arena} {c : Block} {q qo n b o i : Nat}
    {it kv par : Val} {vs : List Value} {v : Value} (h : w.ALoc q qo n b o it kv par i lc)
    (S : w.St m A c) (hv : w.JV it (some (.array vs))) (hg : vs[i]? = some v)
    (hi : i < 18446744073709551616) :
    ∃ p, ExS Gen.prog ⟨lc, m, false⟩ (.set 12 (.call 123 [.var 7, .var 9])) .normal
        ⟨lc.upd 12 p, m, false⟩ ∧ w.JV p (some v) := by
  obtain ⟨p, hp, hpv⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var h.h7) (EvE.var h.h9) hi (hv.at S)
  simp only [Option.map_some, Option.getD_some, arrItems, hg] at hpv
  exact ⟨p, ExS.set hp, JV.of S hpv (fun u hu => by cases hu; exact (hv.fits _ rfl).elem hg)
    (fun u hu => by cases hu; exact (hv.small _ rfl).elem hg)⟩

def elErr (fmt : Nat) : Stmt := .seq (errJ [(.load .ptr (.field (.var 0) 8)),
  (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
  (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.var 6), (.const (.ptr 4096 fmt)), (.var 2),
  (.cast IntTy.u32 (.var 9))]) arrRet0

theorem elErr_step {lc : Locals} {m : Mem} {A : Arena} {c : Block} {q qo n b o i : Nat}
    {it kv par : Val} (h : w.ALoc q qo n b o it kv par i lc) (S : w.St m A c) (fmt : Nat) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (elErr fmt) (.ret (some (boolVal false))) ⟨lc, m', false⟩ ∧
      w.To m A c m' A c' Nil ∧ hasErr c' := by
  have h0 := h.h0; have h2 := h.h2; have h6 := h.h6; have h9 := h.h9
  obtain ⟨m', c', hx, T, he⟩ := err_step (lc := lc) S h.h0 (args := [(.load .ptr (.field (.var 0) 8)),
    (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
    (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.var 6), (.const (.ptr 4096 fmt)), (.var 2),
    (.cast IntTy.u32 (.var 9))]) (by sink_ok)
  exact ⟨m', c', ExS.seq hx (ExS.ret (EvE.const _)), T, he⟩

def numBody : Stmt := .seq (.set 12 (.call 123 [.var 7, .var 9]))
  (.seq (.ite (.un .lnot IntTy.i32 (.call 116 [.var 12])) (elErr 4185) .skip)
    (.store .f64 (.index (.var 10) (.var 9) 8) (.call 119 [.var 12])))

theorem num_elem : w.ElemOk 8 D64 (fun v => (toDouble? v).map f64) numBody := by
  intro q qo n b o i it kv par vs v lc m A c h S O hv hg hi
  obtain ⟨p, x1, hp⟩ := elem_get h S hv hg hi
  have h' := h.upd (j := 12) (v := p) (by omega)
  have hn := ev_lnot (is_number_ev (s := ⟨lc.upd 12 p, m, false⟩) (a := .var 12) (EvE.var rfl) (hp.at S).at)
  cases hb : isNumV v with
  | false =>
    obtain ⟨m', c', x2, T, he⟩ := elErr_step h' S 4185
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq_ret (ExS.ite (bc := true) hn (by simp [hb]; rfl) x2)),
      Or.inr ⟨rfl, _, _, T.ofNil, he⟩⟩
  | true =>
    have hd : toDouble? v = some (toDouble v) := by cases v <;> simp [isNumV] at hb <;> rfl
    have hf := number_to_double_ev (s := ⟨lc.upd 12 p, m, false⟩) (a := .var 12) (EvE.var rfl)
      (hp.at S).at (fun u hu => by cases hu; exact (hp.fits v rfl).numFits)
    obtain ⟨m', x2, T, a⟩ := store_f64 S O (ev_index O h'.h10 h'.h9) hf
    refine ⟨_, _, _, ExS.seq x1 (ExS.seq (ExS.ite (bc := false) hn (by simp [hb]; rfl) ExS.skip) x2),
      Or.inl ⟨Or.inl rfl, h', _, _, f64 (toDouble v), T, ?_, fun _ => by simp [hd]⟩⟩
    refine O.holds T ?_ (Nat.le_refl _) (by simp)
    show At m' b _ (encodeLE 8 (f64 (toDouble v)).bits.toNat)
    rw [f64_toNat (toDouble_fits (hp.fits v rfl).numFits)]; simpa using a

def intBody : Stmt := .seq (.set 12 (.call 123 [.var 7, .var 9]))
  (.seq (.call (some 11) 117 [.var 12, .index (.var 10) (.var 9) 4])
    (.ite (.un .lnot IntTy.i32 (.var 11)) (elErr 4224) .skip))

theorem int_elem : w.ElemOk 4 I32 (fun v => (toInt32? v).map Int32.ofInt) intBody := by
  intro q qo n b o i it kv par vs v lc m A c h S O hv hg hi
  obtain ⟨p, x1, hp⟩ := elem_get h S hv hg hi
  have h' := h.upd (j := 12) (v := p) (by omega)
  obtain ⟨qb, hO⟩ := O.ex
  obtain ⟨r, s', hx, hr⟩ := number_to_int32_exs (hp.at S).at
    (fun u hu => by cases hu; exact (hp.fits v rfl).numFits) hO.mem hO.len
  have x2 := ExS.call_dst (p := Gen.prog) (d := 11) (f := 117) (fn := Gen.tg3__json_number_to_int32)
    (EvArgs.cons (EvE.var (i := 12) (s := ⟨lc.upd 12 p, m, false⟩) rfl)
      (EvArgs.cons (ev_index O h'.h10 h'.h9) EvArgs.nil)) rfl rfl hx
  have h'' : w.ALoc q qo n b o it kv par i ((lc.upd 12 p).upd 11 r) := h'.upd (by omega)
  simp only [Option.bind_some] at hr
  cases ht : toInt32? v with
  | none =>
    rw [ht] at hr
    obtain ⟨rfl, hm⟩ := hr
    rw [hm] at x2
    have hn := ev_lnot (EvE.var (p := Gen.prog) (i := 11) (v := boolVal false)
      (s := ⟨(lc.upd 12 p).upd 11 (boolVal false), m, false⟩) rfl)
    obtain ⟨m', c', x3, T, he⟩ := elErr_step h'' S 4224
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.ite (bc := true) hn rfl x3)),
      Or.inr ⟨rfl, _, _, T.ofNil, he⟩⟩
  | some z =>
    rw [ht] at hr
    obtain ⟨rfl, hm⟩ := hr
    rw [hm] at x2
    obtain ⟨blk, e, _, T, a⟩ := S.write (bs := encodeLE 4 (IntTy.i32.wrap z)) O (Nat.le_refl _) (by simp)
      (enc_ne (by omega))
    rw [hO.mem] at e; cases e
    rw [encodeLE_length] at T
    have hn := ev_lnot (EvE.var (p := Gen.prog) (i := 11) (v := boolVal true)
      (s := ⟨(lc.upd 12 p).upd 11 (boolVal true), m.upd b (splice qb (o + i * 4) (encodeLE 4 (IntTy.i32.wrap z))), false⟩) rfl)
    refine ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.ite (bc := false) hn rfl ExS.skip)),
      Or.inl ⟨Or.inl rfl, h'', _, _, Int32.ofInt z, T, ?_, fun _ => by simp [ht]⟩⟩
    exact O.holds T (by rw [wrap32_ofInt]; exact a) (Nat.le_refl _) (by simp)

/-- `item->u.str.ptr` and `item->u.str.len` of a string value in local `j`. -/
theorem str_payload {lc : Locals} {m : Mem} {A : Arena} {c : Block} {j : Nat} {p : Val} {s : Bytes}
    (S : w.St m A c) (hj : lc j = some p) (hp : w.JV p (some (.string s))) :
    (∃ sp, EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.field (.field (.var j) 8) 0) 0)) sp ∧
      ((sp = .null ∧ s = []) ∨ ∃ sb so, sp = .ptr sb so ∧ At m sb so s ∧ w.J sb)) ∧
    EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.load (.int IntTy.u64)
      (.field (.field (.field (.var j) 8) 0) 8))) (.int IntTy.u32 s.length) := by
  have hs := (hp.small _ rfl).str
  obtain ⟨b, o, ids, rfl, hval, hb, hF⟩ := hp.at S
  cases hval with
  | string hm _ hlen _ h8 h16 hrep _ _ =>
    have fe : ∀ k, k ≤ 16 → EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.field (.var j) 8) 0) k)
        (.ptr b (o + 8 + k)) := fun k hk => by
      refine EvE.field (EvE.field (r := .ptr b (o + 8)) (evFieldVar (o := 8) hj hm (by omega)) ?_) ?_
      · simp only [ptrAddN, hm, Nat.add_zero]; rw [if_pos (by omega)]
      · simp only [ptrAddN, hm]; rw [if_pos (by omega)]
    refine ⟨?_, EvE.cast (evLoadFld (fe 8 (by omega)) hm (by
      rw [show o + 8 + 8 = o + 16 by omega]; exact h16)) (cast_u32_u64 hs)⟩
    cases hrep with
    | nil => exact ⟨.null, by simpa [optPtr] using evLoadFldPtr (x := none) (fe 0 (by omega)) hm h8 (by simp),
        Or.inl ⟨rfl, rfl⟩⟩
    | @some sb sblk _ hsb _ hsm hsl hst =>
      refine ⟨.ptr sb 0, vfree_evLoadPtrAt (fe 0 (by omega)) hm h8 hsb, Or.inr ⟨sb, 0, rfl,
        ⟨sblk, hsm, by omega, ?_⟩, hF sb (List.mem_singleton_self _)⟩⟩
      have := congrArg (List.take s.length) hst
      rw [List.take_take, Nat.min_eq_left (by omega)] at this
      simpa using this

def strBody : Stmt := .seq (.set 12 (.call 123 [.var 7, .var 9]))
  (.seq (.ite (.lor (.un .lnot IntTy.i32 (.var 12)) (.bin .ne (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 12) 0)))
        (.cast IntTy.u32 (.const (.int IntTy.i32 4)))))
      (.seq (.store .ptr (.field (.index (.var 10) (.var 9) 16) 0) (.const .null))
        (.seq (.store (.int IntTy.u32) (.field (.index (.var 10) (.var 9) 16) 8)
          (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .cont)) .skip)
    (.call none 134 [.var 0, .load .ptr (.field (.field (.field (.var 12) 8) 0) 0),
      .cast IntTy.u32 (.load (.int IntTy.u64) (.field (.field (.field (.var 12) 8) 0) 8)),
      .index (.var 10) (.var 9) 16]))

theorem Out.ev_field {lc : Locals} {m : Mem} {A : Arena} {q qo n k : Nat} {e : Expr} (O : w.Out m A q qo n)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q qo)) (hk : k ≤ n) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field e k) (.ptr q (qo + k)) := by
  obtain ⟨blk, h⟩ := O.ex
  have := h.len
  exact EvE.field he (by simp only [ptrAddN, h.mem]; rw [if_pos (by omega)])

theorem not_string_ev {lc : Locals} {m : Mem} {A : Arena} {c : Block} {j : Nat} {p : Val} {v : Value}
    (S : w.St m A c) (hj : lc j = some p) (hp : w.JV p (some v)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.lor (.un .lnot IntTy.i32 (.var j)) (.bin .ne (some IntTy.u32)
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var j) 0)))
      (.cast IntTy.u32 (.const (.int IntTy.i32 4))))) (boolVal (decide (valTypeCode v ≠ 4))) := by
  obtain ⟨b, o, ids, rfl, hval, _⟩ := hp.at S
  obtain ⟨blk, hm, hbl, hf⟩ := valAt_type hval
  have ht := EvE.bin (EvE.cast (evLoadU32Fld (ro := false) (evFieldVar (o := 0) hj hm (by omega)) hm hf)
    (vfree_cast_u32_self _ hf.2.2)) (EvE.cast (EvE.const (.int IntTy.i32 4))
      (vfree_cast_u32_i32 4 (by omega))) (evalBin_ne_u32 _ 4 hf.2.2 (by omega))
  simpa using ev_lor (evLnotPtr (EvE.var hj)) (fun _ => ht)

theorem str_elem : w.ElemOk 16 StrC (fun v => some ((toString? v).getD [])) strBody := by
  intro q qo n b o i it kv par vs v lc m A c h S O hv hg hi
  obtain ⟨p, x1, hp⟩ := elem_get h S hv hg hi
  have h' := h.upd (j := 12) (v := p) (by omega)
  have ht := not_string_ev (lc := lc.upd 12 p) (j := 12) S rfl hp
  by_cases hty : valTypeCode v = 4
  · cases v with
    | string s =>
      obtain ⟨⟨sp, e1, hs⟩, e2⟩ := str_payload (lc := lc.upd 12 p) (j := 12) S rfl hp
      obtain ⟨m', x2, hr⟩ := ctx_str_call (lc := lc.upd 12 p) S O (hp.small _ rfl).str
        (EvArgs.cons (EvE.var (i := 0) h'.h0) (EvArgs.cons e1 (EvArgs.cons e2
          (EvArgs.cons (ev_index O h'.h10 h'.h9) EvArgs.nil)))) hs
      exact ⟨_, _, _, ExS.seq x1 (ExS.seq (ExS.ite (bc := false) ht (by simp [hty]; rfl) ExS.skip) x2),
        Or.inl ⟨Or.inl rfl, h', hr⟩⟩
    | _ => simp [valTypeCode] at hty
  · have hb := ev_index O h'.h10 h'.h9
    obtain ⟨m1, y1, T1, a1⟩ := store_p (v := .null) (vE := .const .null) S
      (O.sub (qo' := o + i * 16 + 0) (by omega) (by omega)) (O.ev_field hb (by omega)) (EvE.const _)
    have O1 := O.next T1
    obtain ⟨m2, y2, T2, a2⟩ := store_u32 (v := 0) (vE := .cast IntTy.u32 (.const (.int IntTy.i32 0))) T1.st
      (O1.sub (qo' := o + i * 16 + 8) (by omega) (by omega))
      (O1.ev_field (ev_index O1 h'.h10 h'.h9) (by omega)) (EvE.cast (EvE.const _) rfl)
    have T : w.To m A c m2 A c (Reg b (o + i * 16) 16) :=
      (T1.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩).trans T2
        fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
    have a1' := T2.at O1 a1 (by omega) (by simp) fun j h1 h2 h => by
      have := h.2.1; simp at h2; omega
    refine ⟨_, _, _, ExS.seq x1 (ExS.seq_cont (ExS.ite (bc := true) ht (by simp [hty]; rfl)
      (ExS.seq y1 (ExS.seq y2 ExS.cont)))), Or.inl ⟨Or.inr rfl, h', _, _, [], T, ?_, fun _ => ?_⟩⟩
    · exact ((O.holds T a1' (by omega) (by simp)).and (O.holds T a2 (by omega) (by simp))).imp
        fun _ h => strC_nil h.1 h.2
    · cases v <;> first | rfl | simp [valTypeCode] at hty

/-! ### The array parsers -/

/-- What a parser does with a member that is not an array. -/
def NaOk (w : World) {α : Type} (na : Stmt) (spec : Option (List α)) : Prop :=
  ∀ {lc : Locals} {m : Mem} {A : Arena} {c : Block} {kv par : Val}, w.St m A c →
    lc 0 = some (.ptr w.cb 0) → lc 2 = some kv → lc 6 = some par →
    ∃ r m' c', ExS Gen.prog ⟨lc, m, false⟩ na (.ret (some r)) ⟨lc, m', false⟩ ∧
      w.To m A c m' A c' Nil ∧ (hasErr c' ∨ spec = some [])

/-- The array a member denotes. -/
def arrSpec {α : Type} (el : Value → Option α) (na : Option (List α)) (req : Bool) :
    Option Value → Option (List α)
  | none => if req then none else some []
  | some (.array vs) => vs.mapM el
  | some _ => na

theorem arr_call {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {el : Value → Option α}
    {na body : Stmt} {nas : Option (List α)} {f : Nat} {fn : Func}
    (hf : Gen.prog f = some fn) (hps : fn.params = [0, 1, 2, 3, 4, 5, 6])
    (hfb : fn.body = arrBody sz na body) (hsz : 0 < sz) (hsz' : sz < 18446744073709551616)
    (hel : w.ElemOk sz C el body) (hna : w.NaOk na nas)
    {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc0 : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : Bytes} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 12) (hz : ArrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc0, m, false⟩ args
      [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp key) :
    ∃ m', ExS Gen.prog ⟨lc0, m, false⟩ (.call none f args) .normal ⟨lc0, m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC sz C) (arrSpec el nas req (get? ov key)) := by
  suffices h : ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1, 2, 3, 4, 5, 6]
      [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal req, par], m, false⟩ (arrBody sz na body)
      (.ret (some r)) s' ∧ w.Res m A c s'.mem q qo 12 (ArrC sz C) (arrSpec el nas req (get? ov key)) by
    obtain ⟨r, s', hx, hr⟩ := h
    exact ⟨_, ExS.call_any ha hf (by rw [hps]; rfl) (by rw [hps, hfb]; exact hx) (Or.inr ⟨_, rfl⟩), hr⟩
  generalize hlc : frameLocals [0, 1, 2, 3, 4, 5, 6]
    [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal req, par] = lc
  obtain ⟨p, hp, hpv⟩ := json_get_in_ev (s := ⟨lc, m, false⟩) (a := .var 1) (ke := .var 2)
    (EvE.var (by rw [← hlc]; rfl)) (EvE.var (by rw [← hlc]; rfl)) (hv.at S) (hk.at S) hk.ne hk.len
  simp only [Option.bind_some] at hpv
  have a0 : (lc.upd 7 p) 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
  have a2 : (lc.upd 7 p) 2 = some kp := by rw [← hlc]; rfl
  have a3 : (lc.upd 7 p) 3 = some (.ptr q qo) := by rw [← hlc]; rfl
  have a4 : (lc.upd 7 p) 4 = some (.ptr q (qo + 8)) := by rw [← hlc]; rfl
  have a5 : (lc.upd 7 p) 5 = some (boolVal req) := by rw [← hlc]; rfl
  have a6 : (lc.upd 7 p) 6 = some par := by rw [← hlc]; rfl
  have a7 : (lc.upd 7 p) 7 = some p := rfl
  have x1 := ExS.set (p := Gen.prog) (i := 7) hp
  cases hg : get? ov key with
  | none =>
    rw [hg] at hpv
    obtain rfl : p = .null := hpv
    have hn := evLnotNull (EvE.var (p := Gen.prog) (i := 7) (s := ⟨lc.upd 7 .null, m, false⟩) a7)
    cases req with
    | true =>
      obtain ⟨m', c', x2, T, he⟩ := err_step (lc := lc.upd 7 .null) S a0 (args := reqArgs)
        (by unfold reqArgs; sink_ok)
      exact ⟨_, _, ExS.seq x1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq_ret
        (ExS.ite (bc := true) (EvE.var a5) rfl (ExS.seq x2 (ExS.ret (EvE.const _))))))),
        res_zero T.ofNil he (arrZ_holds O T (hz.keep O T))⟩
    | false =>
      obtain ⟨m', hx, T, b1, b2⟩ := store_arr (pE := .const .null)
        (nE := .cast IntTy.u32 (.const (.int IntTy.i32 0))) (p := .null) (n := 0) S O a3 a4
        (fun _ => EvE.const _) (fun _ => EvE.cast (EvE.const _) rfl)
      exact ⟨_, _, ExS.seq x1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq
        (ExS.ite (bc := false) (EvE.var a5) rfl ExS.skip) hx))), A, c, [], T,
        arrZ_holds O T ⟨b1, b2⟩, fun _ => rfl⟩
  | some v =>
    rw [hg] at hpv
    have hJ : w.JV p (some v) := JV.of S hpv (fun u hu => by cases hu; exact (hv.fits ov rfl).get? hg)
      (fun u hu => by cases hu; exact (hv.small ov rfl).get? hg)
    obtain ⟨b, o, ids, rfl, _⟩ := hpv
    have hn : EvE Gen.prog ⟨lc.upd 7 (.ptr b o), m, false⟩ (.un .lnot IntTy.i32 (.var 7)) (boolVal false) :=
      evLnotPtr (EvE.var a7)
    have x2 := ExS.ite (p := Gen.prog) (a := .seq (.ite (.var 5) (.seq (errJ reqArgs) arrRet0) .skip) zeroArr)
      (b := .skip) (bc := false) hn rfl ExS.skip
    have hi := ev_lnot (is_array_ev (s := ⟨lc.upd 7 (.ptr b o), m, false⟩) (a := .var 7) (EvE.var a7) (hJ.at S).at)
    by_cases harr : isArrV v = true
    · cases v with
      | array vs =>
        obtain ⟨r, lc', m', x4, hr⟩ := arrTail_exs hsz hsz' hel S O hz a0 a2 a3 a4 a6 a7 hJ
        exact ⟨r, _, ExS.seq x1 (ExS.seq x2 (ExS.seq (ExS.ite (bc := false) hi rfl ExS.skip) x4)), hr⟩
      | _ => simp [isArrV] at harr
    · obtain ⟨r, m', c', x3, T, h⟩ := hna S a0 a2 a6
      refine ⟨r, _, ExS.seq x1 (ExS.seq x2 (ExS.seq_ret (ExS.ite (bc := true) hi
        (by simp [harr]; rfl) x3))), ?_⟩
      have hH := arrZ_holds (sz := sz) (C := C) O T (hz.keep O T)
      refine ⟨A, c', [], T.ofNil, hH, fun he => ?_⟩
      have := h.resolve_left he
      cases v <;> first | exact this | simp [isArrV] at harr

def naArgs : List Expr := [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
  (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))),
  (.var 6), (.const (.ptr 4096 4157)), (.var 2)]

theorem na_err {α : Type} : w.NaOk (α := α) (.seq (errJ naArgs) arrRet0) none := by
  intro lc m A c kv par S h0 h2 h6
  obtain ⟨m', c', hx, T, he⟩ := err_step (lc := lc) S h0 (args := naArgs) (by unfold naArgs; sink_ok)
  exact ⟨_, m', c', ExS.seq hx (ExS.ret (EvE.const _)), T, Or.inl he⟩

theorem na_ignore {α : Type} : w.NaOk (α := α) arrRet0 (some []) := by
  intro lc m A c kv par S h0 h2 h6
  exact ⟨_, m, c, ExS.ret (EvE.const _), S.refl _, Or.inr rfl⟩

theorem mapM_map {α β γ : Type} (g : α → Option β) (f : β → γ) : ∀ vs : List α,
    vs.mapM (fun v => (g v).map f) = (vs.mapM g).map (List.map f)
  | [] => rfl
  | v :: vs => by
    simp only [List.mapM_cons, mapM_map g f vs]
    cases g v <;> simp
    cases vs.mapM g <;> simp

theorem arrSpec_memb {α β : Type} (g : Value → Option β) (f : β → α) (conv : Value → Option (List α))
    (ov : Value) (key : String) (req : Bool)
    (h1 : ∀ vs, conv (.array vs) = (vs.mapM g).map (List.map f))
    (h2 : ∀ v, isArrV v = false → conv v = none) :
    arrSpec (fun v => (g v).map f) none req (get? ov (str key)) = memb conv ov key req [] := by
  unfold memb field arrSpec
  cases get? ov (str key) with
  | none => cases req <;> rfl
  | some v =>
    by_cases hv : isArrV v = true
    · cases v with
      | array vs => simp only [h1, mapM_map]; cases vs.mapM g <;> rfl
      | _ => simp [isArrV] at hv
    · have := h2 v (by simpa using hv)
      simp only [this]
      cases v <;> first | rfl | simp [isArrV] at hv

section
variable {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
  {op kp par : Val} {ov : Value} {key : String} {req : Bool}

/-- `tg3__parse_number_array` as a statement. -/
theorem doubles_call (S : w.St m A c) (O : w.Out m A q qo 12) (hz : ArrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal false, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 137 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC 8 D64) (doubles ov key) := by
  have := arr_call (f := 137) (fn := Gen.tg3__parse_number_array) rfl rfl rfl (by omega) (by omega) num_elem na_err
    S O hz ha hv hk
  rwa [arrSpec_memb toDouble? f64 (fun v => (toDoubles? v).map (List.map f64)) ov key false
    (fun _ => rfl) (fun v h => by cases v <;> first | rfl | simp [isArrV] at h)] at this

/-- `tg3__parse_int_array` as a statement. -/
theorem ints_call (S : w.St m A c) (O : w.Out m A q qo 12) (hz : ArrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 138 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC 4 I32) (ints ov key req) := by
  have := arr_call (f := 138) (fn := Gen.tg3__parse_int_array) rfl rfl rfl (by omega) (by omega) int_elem na_err
    S O hz ha hv hk
  rwa [arrSpec_memb toInt32? Int32.ofInt (fun v => (toInt32s? v).map (List.map Int32.ofInt)) ov key req
    (fun _ => rfl) (fun v h => by cases v <;> first | rfl | simp [isArrV] at h)] at this

theorem mapM_some {α β : Type} (f : α → β) : ∀ vs : List α, vs.mapM (fun v => some (f v)) = some (vs.map f)
  | [] => rfl
  | v :: vs => by simp [List.mapM_cons, mapM_some f vs]

/-- `tg3__parse_string_array` as a statement. -/
theorem strings_call (S : w.St m A c) (O : w.Out m A q qo 12) (hz : ArrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), boolVal false, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 140 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC 16 StrC) (some (strings ov key)) := by
  have := arr_call (f := 140) (fn := Gen.tg3__parse_string_array) rfl rfl rfl (by omega) (by omega) str_elem na_ignore
    S O hz ha hv hk
  have e : arrSpec (fun v => some ((toString? v).getD [])) (some []) false (get? ov (str key)) =
      some (strings ov key) := by
    unfold arrSpec strings
    cases get? ov (str key) with
    | none => rfl
    | some v => cases v <;> first | rfl | simp [toStrings?, mapM_some]
  rwa [e] at this

end

end World
end GlTF.C.Proofs
