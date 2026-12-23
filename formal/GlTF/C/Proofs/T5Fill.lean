/-
  T5: strings, allocation and element loops as steps of the model builder.
-/
import GlTF.C.Proofs.T5Scalar

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World}

/-! ### Strings -/

/-- A `tg3_str` holding `s`: null when empty, otherwise a NUL-terminated copy. -/
def StrC (q qo : Nat) (s : Bytes) (m : Mem) : Prop :=
  At m q (qo + 8) (encodeLE 4 s.length) ∧ s.length < 4294967296 ∧
    ((s = [] ∧ At m q qo (encodeLE 8 0)) ∨
     ∃ b o, b < 4294967295 ∧ o + (s.length + 1) < 4294967296 ∧
       At m q qo (encodeLE 8 (ptrPack (.ptr b o))) ∧ At m b o (s ++ [0]))

theorem strC_nil {m : Mem} {q qo : Nat} (h1 : At m q qo (encodeLE 8 0))
    (h2 : At m q (qo + 8) (encodeLE 4 0)) : StrC q qo [] m := ⟨h2, by decide, Or.inl ⟨rfl, h1⟩⟩

/-- The all-zero `tg3_str` that initialised structs contain. -/
def StrZ (q qo : Nat) (m : Mem) : Prop := At m q qo (encodeLE 8 0) ∧ At m q (qo + 8) (encodeLE 4 0)

theorem strZero_holds {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo : Nat}
    {R : Nat → Nat → Prop} (O : w.Out m A q qo 16) (T : w.To m A c m' A' c' R)
    (h : StrZero m' q qo) : Holds w.ap w.cb m' A' (Rest m A q qo 16) (StrC q qo []) := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  exact ((O.holds T (at_of_fld hm h2) (Nat.le_refl _) (by simp)).and
    (O.holds T (at_of_fld32 hm h1) (by omega) (by simp))).imp fun _ h => strC_nil h.1 h.2

theorem strNew_holds {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo : Nat} {s : Bytes}
    {R : Nat → Nat → Prop} (O : w.Out m A q qo 16) (T : w.To m A c m' A' c' R)
    (hs : s.length < 4294967296) (h : StrNew m m' A A' q qo s) :
    Holds w.ap w.cb m' A' (Rest m A q qo 16) (StrC q qo s) := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  have g1 := O.holds T (at_of_fld32 hm h1) (d := qo + 8) (by omega) (by simp)
  rcases h2 with ⟨rfl, h2⟩ | ⟨b, o, ob, h2, hf, hob, hl, ht⟩
  · exact ((O.holds T (at_of_fld hm h2) (Nat.le_refl _) (by simp)).and g1).imp
      fun _ h => strC_nil h.1 h.2
  · have g2 := O.holds T (at_of_fld hm h2) (Nat.le_refl _) (by simp)
    have hat : At m' b o (s ++ [0]) := ⟨ob, hob, by simpa using hl, by simpa using ht⟩
    have g3 : Holds w.ap w.cb m' A' (Rest m A q qo 16) (At · b o (s ++ [0])) :=
      Holds.at hat (T.st.env.own b hf.mem) (fun i h1 h2 => hf.now i h1 (by simpa using h2))
        (fun i h1 h2 h => by
          obtain ⟨⟨blk, hb⟩, hv⟩ := h.1
          exact hf.before i h1 (by simpa using h2) blk hb hv) (by simp)
    exact (g1.and (g2.and g3)).imp fun _ h =>
      ⟨h.1, hs, Or.inr ⟨b, o, hf.small.1, hf.small.2, h.2.1, h.2.2⟩⟩

/-- `tg3__ctx_str` as a statement. -/
theorem ctx_str_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {p : Val} {s : Bytes} (S : w.St m A c) (O : w.Out m A q qo 16) (hs : s.length < 4294967296)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, p, .int IntTy.u32 s.length, .ptr q qo])
    (hp : (p = .null ∧ s = []) ∨ ∃ sb so, p = .ptr sb so ∧ At m sb so s ∧ w.J sb) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 134 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 16 StrC (some s) := by
  obtain ⟨qblk, hq⟩ := O.ex
  have hsrc : SrcAt w.ap w.cb m A q p s := by
    rcases hp with h | ⟨sb, so, rfl, ⟨blk, h1, h2, h3⟩, hJ⟩
    · exact Or.inl h
    · obtain ⟨_, _, g1, g2⟩ := S.ro sb hJ
      exact Or.inr ⟨sb, so, blk, rfl, h1, h2, h3, g1, fun e => O.notJ (e ▸ hJ), g2⟩
  obtain ⟨o, s', c', A', hx, ho, E', hct, hS, hr⟩ := ctx_str_exs S.env hq hsrc hs S.inv
  refine ⟨_, ExS.call (fn := Gen.tg3__ctx_str) ha rfl rfl hx ho, A', c', ?_⟩
  rcases hr with ⟨rfl, h⟩ | ⟨h1, h2, h⟩
  · have T := S.next E' hct S.inv hS O.regJ
    exact ⟨s, T, strNew_holds O T hs h, fun _ => rfl⟩
  · have T := S.next E' hct (fun _ => h2) hS O.regJ
    exact ⟨[], T, strZero_holds O T h, fun h => absurd h2 h⟩

/-- `tg3__parse_string` as a statement. Even after an error a non-empty
    result is the string of the document. -/
theorem string_call' {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 16) (hd : StrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 135 args) .normal ⟨lc, m', false⟩ ∧
      ∃ A' c' x, w.To m A c m' A' c' (Reg q qo 16) ∧ Holds w.ap w.cb m' A' (Rest m A q qo 16) (StrC q qo x) ∧
        (¬ hasErr c' → FromJson.string ov key req = some x) ∧ (x = [] ∨ FromJson.string ov key req = some x) := by
  obtain ⟨qblk, hq⟩ := O.ex
  have hsm : ∀ s, get? ov (str key) = some (.string s) → s.length < 4294967296 :=
    fun s h => ((hv.small ov rfl).get? h).str
  obtain ⟨r, s', c', A', hx, E', hct, hS, hr⟩ := parse_string_exs (req := req) (par := par) S.env hq
    (optValIn_imp (hv.at S) fun x => S.foreign O.notJ) (hk.at S) hk.ne hk.len hsm S.inv
  refine ⟨_, ExS.call_any (fn := Gen.tg3__parse_string) ha rfl rfl hx (Or.inr ⟨_, rfl⟩), A', c', ?_⟩
  unfold FromJson.string memb
  cases hf : field toString? ov (str key) req with
  | error =>
    rw [hf] at hr
    obtain ⟨_, he, rfl, hm⟩ := hr
    have T := S.next E' hct (fun _ => he) hS O.regJ
    have hqc : q ≠ w.cb := fun e => O.own (Or.inr (Or.inr (Or.inl e)))
    refine ⟨[], T, ?_, fun h => absurd he h, Or.inl rfl⟩
    have e : s'.mem q = m q := by rw [hm]; simp [Mem.upd, hqc]
    have mv : ∀ {d bs}, At m q d bs → At s'.mem q d bs := fun ⟨b, h1, h2⟩ => ⟨b, e.trans h1, h2⟩
    obtain ⟨h0, h1⟩ := hd
    exact ((O.holds T (mv h0) (Nat.le_refl _) (by simp)).and
      (O.holds T (mv h1) (by omega) (by simp))).imp fun _ h => strC_nil h.1 h.2
  | absent =>
    rw [hf] at hr
    obtain ⟨_, rfl, h⟩ := hr
    have T := S.next E' hct S.inv hS O.regJ
    exact ⟨[], T, strNew_holds O T (by decide) h, fun _ => rfl, Or.inl rfl⟩
  | value s =>
    rw [hf] at hr
    have hs : s.length < 4294967296 := by
      unfold field at hf
      cases hg : get? ov (str key) with
      | none => rw [hg] at hf; cases req <;> simp at hf
      | some v =>
        rw [hg] at hf
        cases v <;> simp [toString?] at hf
        subst hf; exact hsm _ hg
    rcases hr with ⟨_, rfl, h⟩ | ⟨_, h1, h2, h⟩
    · have T := S.next E' hct S.inv hS O.regJ
      exact ⟨s, T, strNew_holds O T hs h, fun _ => rfl, Or.inr rfl⟩
    · have T := S.next E' hct (fun _ => h2) hS O.regJ
      exact ⟨[], T, strZero_holds O T h, fun h => absurd h2 h, Or.inl rfl⟩

theorem string_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 16) (hd : StrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 135 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 16 StrC (FromJson.string ov key req) := by
  obtain ⟨m', hx, A', c', x, T, h, hs, _⟩ := string_call' S O hd ha hv hk
  exact ⟨m', hx, A', c', x, T, h, hs⟩

/-! ### Allocation -/

/-- `tg3__ctx_alloc` as an assignment: null with an error recorded, or `n`
    writable bytes that no earlier data shares. -/
theorem alloc_call {m : Mem} {A : Arena} {c : Block} {lc : Locals} {args : List Expr} {path : Val}
    {n d : Nat} (S : w.St m A c) (hn : n < 18446744073709551616) (hn0 : n ≠ 0)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, .int IntTy.u64 n, path]) :
    ∃ r m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 133 args) .normal
        ⟨lc.upd d (resVal r), m', false⟩ ∧ w.To m A c m' A' c' (fun _ _ => False) ∧
      ((r = none ∧ hasErr c' ∧ oomErr c') ∨ ∃ b o, r = some (b, o) ∧ c' = c ∧ w.Out m' A' b o n ∧
        b < 4294967295 ∧ o + n < 4294967296 ∧
        ∀ i, o ≤ i → i < o + n → ¬ Old m A b i) := by
  obtain ⟨s', c', hx, E', hct, hS, h1, h2⟩ := ctx_alloc_exs (path := path) S.env hn S.inv
    (fun _ _ => False)
  refine ⟨_, _, (A.alloc n).2, c', ExS.call_dst (fn := Gen.tg3__ctx_alloc) ha rfl rfl hx, ?_⟩
  cases hr : (A.alloc n).1 with
  | none =>
    obtain ⟨g1, g2⟩ := h2 hr hn0
    exact ⟨S.next E' hct (fun _ => g2) hS (fun _ _ _ h => h), Or.inl ⟨rfl, g2, g1⟩⟩
  | some bo =>
    obtain ⟨b, o⟩ := bo
    obtain ⟨rfl, hf, blk, hm, hl⟩ := h1 b o hr
    have T := S.next E' hct S.inv hS (fun _ _ _ h => h)
    refine ⟨T, Or.inr ⟨b, o, rfl, rfl, ⟨⟨blk, hm, hl, E'.own b hf.mem, hf.now⟩, fun hJ => ?_⟩,
      hf.small.1, hf.small.2, fun i h1 h2 h => ?_⟩⟩
    · exact (T.st.ro b hJ).2.2.2 hf.mem
    · obtain ⟨⟨blk', hb⟩, hv⟩ := h
      exact hf.before i h1 h2 blk' hb hv

/-! ### Loops that fill an array -/

/-- `for (vi = ...; vi < vn; ++vi) body` -/
def forS (vi vn : Nat) (body : Stmt) : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u64) (.var vi) (.var vn)) body .brk)
    (.set vi (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var vi))
      (.const (.int IntTy.u64 1)))))

/-- Elements `items` of `sz` bytes each from `(b, o)`. -/
def Elems {α : Type} (sz : Nat) (C : Nat → Nat → α → Mem → Prop) (b o : Nat) (items : List α)
    (m : Mem) : Prop := ∀ i (h : i < items.length), C b (o + i * sz) items[i] m

/-- What one iteration may do: store element `k`, leave the element out and
    record an error, or give up with an error. -/
def IterP (w : World) {α : Type} (C : Nat → Nat → α → Mem → Prop) (b eo sz : Nat)
    (L : Nat → Locals → Prop) (k : Nat) (P : α → Prop) (m : Mem) (A : Arena) (c : Block)
    (r0 : Option Val) (out : Outcome) (lc' : Locals) (m' : Mem) : Prop :=
  ((out = .normal ∨ out = .cont) ∧ L (k + 1) lc' ∧ w.ResP m A c m' b eo sz C P) ∨
  ((out = .normal ∨ out = .cont) ∧ L k lc' ∧
    ∃ A' c', w.To m A c m' A' c' (Reg b eo sz) ∧ hasErr c') ∨
  ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ ∃ A' c', w.To m A c m' A' c' (Reg b eo sz) ∧ hasErr c')

theorem fill_loopP {α : Type} {C : Nat → Nat → α → Mem → Prop} {sz n b o vi vn : Nat} {r0 : Option Val}
    {P : Nat → α → Prop} {body : Stmt} {L M : Nat → Nat → Locals → Prop}
    (hn : n < 18446744073709551616)
    (hi : ∀ i k lc, L i k lc → lc vi = some (.int IntTy.u64 i))
    (hv : ∀ i k lc, L i k lc → lc vn = some (.int IntTy.u64 n))
    (hi' : ∀ i k lc, M i k lc → lc vi = some (.int IntTy.u64 i))
    (hstep : ∀ i k lc, M i k lc → L (i + 1) k (lc.upd vi (.int IntTy.u64 (i + 1))))
    (hbody : ∀ i k lc m A c, i < n → k ≤ i → L i k lc → w.St m A c → w.Out m A b (o + k * sz) sz →
      ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
        IterP w C b (o + k * sz) sz (M i) k (P i) m A c r0 out lc' m')
    {m0 : Mem} {A0 : Arena} {c0 : Block} {lc0 : Locals} (S0 : w.St m0 A0 c0)
    (O0 : w.Out m0 A0 b o (n * sz)) (hL : L 0 0 lc0) :
    ∃ out lc' m' A' c', ExS Gen.prog ⟨lc0, m0, false⟩ (forS vi vn body) out ⟨lc', m', false⟩ ∧
      w.To m0 A0 c0 m' A' c' (Reg b o (n * sz)) ∧
      ((out = .normal ∧ ∃ items : List α, items.length ≤ n ∧ L n items.length lc' ∧
          Holds w.ap w.cb m' A' (Rest m0 A0 b o (n * sz)) (Elems sz C b o items) ∧
          (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → ∃ x, items[i]? = some x ∧ P i x)) ∨
       ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ hasErr c')) := by
  -- generalised over the elements already stored
  suffices H : ∀ r i (items : List α) lc m A c, n - i = r → i ≤ n → items.length ≤ i →
      L i items.length lc → w.To m0 A0 c0 m A c (Reg b o (n * sz)) →
      Holds w.ap w.cb m A (Rest m0 A0 b o (items.length * sz)) (Elems sz C b o items) →
      (¬ hasErr c → items.length = i ∧ ∀ j, j < i → ∃ x, items[j]? = some x ∧ P j x) →
      ∃ out lc' m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (forS vi vn body) out ⟨lc', m', false⟩ ∧
        w.To m0 A0 c0 m' A' c' (Reg b o (n * sz)) ∧
        ((out = .normal ∧ ∃ items : List α, items.length ≤ n ∧ L n items.length lc' ∧
            Holds w.ap w.cb m' A' (Rest m0 A0 b o (n * sz)) (Elems sz C b o items) ∧
            (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → ∃ x, items[i]? = some x ∧ P i x)) ∨
         ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ hasErr c')) by
    exact H _ 0 [] lc0 m0 A0 c0 rfl (Nat.zero_le _) (Nat.le_refl _) hL (S0.refl _)
      (fun _ _ _ _ _ _ i h => absurd h (Nat.not_lt_zero _)) (fun _ => ⟨rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩)
  intro r
  induction r with
  | zero =>
    intro i items lc m A c hr hin hk hL T hH hspec
    obtain rfl : i = n := by omega
    have hcond := evLtU64 lc m false i i _ _ (EvE.var (hi _ _ _ hL)) (EvE.var (hv _ _ _ hL))
    refine ⟨_, lc, m, A, c, ExS.loop_brk (ExS.ite (bc := false) (by simpa using hcond) rfl ExS.brk), T,
      Or.inl ⟨rfl, items, hk, hL, hH.mono fun x j _ _ h => ⟨h.1, fun hr => h.2 ⟨hr.1, hr.2.1, ?_⟩⟩, hspec⟩⟩
    have := Nat.mul_le_mul_right sz hk
    have := hr.2.2
    omega
  | succ r ih =>
    intro i items lc m A c hr hin hk hL T hH hspec
    have hlt : i < n := by omega
    have hcond := evLtU64 lc m false i n _ _ (EvE.var (hi _ _ _ hL)) (EvE.var (hv _ _ _ hL))
    have hcond' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var vi) (.var vn)) (boolVal true) := by simpa [hlt] using hcond
    have hbnd : items.length * sz + sz ≤ n * sz := by
      have := Nat.mul_le_mul_right sz (show items.length + 1 ≤ n by omega)
      rwa [Nat.succ_mul] at this
    have O := O0.next T
    obtain ⟨out, lc', m', hx, hI⟩ := hbody i items.length lc m A c hlt hk hL T.st
      (O.sub (by omega) (by omega))
    have hsub : ∀ x j, Reg b (o + items.length * sz) sz x j → Reg b o (n * sz) x j :=
      fun x j h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
    have hx' := ExS.ite (p := Gen.prog) (b := .brk) (bc := true) hcond' rfl hx
    -- the elements stored so far survive an iteration
    have keep : ∀ {A' c'}, w.To m A c m' A' c' (Reg b (o + items.length * sz) sz) →
        Holds w.ap w.cb m' A' (Rest m0 A0 b o (items.length * sz)) (Elems sz C b o items) :=
      fun T' => hH.mono (fun x j _ _ h => h) |>.step T'.step (fun x j ho hold h => ?_) T'.st.env.nodup
    have next : ∀ {A' c'} (items' : List α), (out = .normal ∨ out = .cont) →
        w.To m A c m' A' c' (Reg b (o + items.length * sz) sz) → items'.length ≤ i + 1 →
        M i items'.length lc' →
        Holds w.ap w.cb m' A' (Rest m0 A0 b o (items'.length * sz)) (Elems sz C b o items') →
        (¬ hasErr c' → items'.length = i + 1 ∧ ∀ j, j < i + 1 → ∃ x, items'[j]? = some x ∧ P j x) →
        ∃ out lc' m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (forS vi vn body) out ⟨lc', m', false⟩ ∧
          w.To m0 A0 c0 m' A' c' (Reg b o (n * sz)) ∧
          ((out = .normal ∧ ∃ items : List α, items.length ≤ n ∧ L n items.length lc' ∧
              Holds w.ap w.cb m' A' (Rest m0 A0 b o (n * sz)) (Elems sz C b o items) ∧
              (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → ∃ x, items[i]? = some x ∧ P i x)) ∨
           ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ hasErr c')) := by
      intro A' c' items' ho T' hk' hL' hH' hs'
      have hinc :=
        ExS.set (p := Gen.prog) (i := vi) (evIncU64Var lc' m' false vi i (by omega) (hi' _ _ _ hL'))
      obtain ⟨out2, lc2, m2, A2, c2, hx2, hT2, hr2⟩ := ih (i + 1) items' _ m' A' c' (by omega) (by omega)
        hk' (hstep _ _ _ hL') (T.trans T' fun x j _ _ => hsub x j) hH' hs'
      exact ⟨out2, lc2, m2, A2, c2, ExS.loop_next hx' ho hinc hx2, hT2, hr2⟩
    rcases hI with ⟨ho, hL', A', c', x, T', hC, hsp⟩ | ⟨ho, hL', A', c', T', he⟩ | ⟨⟨v, hv0, rfl⟩, A', c', T', he⟩
    · refine next (items ++ [x]) ho T' (by simpa using hk) (by simpa using hL') ?_ ?_
      · have g1 := keep T'
        intro m2 A2 mz h1 h2 h3 j hj
        simp only [List.length_append, List.length_singleton] at hj h1 h3
        by_cases hjk : j < items.length
        · rw [List.getElem_append_left hjk]
          have hw : ∀ x j, ¬ Own w.ap w.cb x → Old m' A' x j → Rest m0 A0 b o ((items.length + 1) * sz) x j →
              Rest m0 A0 b o (items.length * sz) x j := fun x j _ _ h => ⟨h.1, fun hr => h.2 ⟨hr.1, hr.2.1, by
            have := hr.2.2; rw [Nat.succ_mul]; omega⟩⟩
          exact g1 m2 A2 mz (h1.weaken hw) h2 (h3.weaken hw) j hjk
        · obtain rfl : j = items.length := by omega
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          have hw : ∀ x j, ¬ Own w.ap w.cb x → Old m' A' x j → Rest m0 A0 b o ((items.length + 1) * sz) x j →
              Rest m A b (o + items.length * sz) sz x j := fun x j ho _ h => ⟨T.step.old T.st.env.nodup ho h.1,
            fun hr => h.2 ⟨hr.1, by have := hr.2.1; omega, by have := hr.2.2; rw [Nat.succ_mul]; omega⟩⟩
          exact hC m2 A2 mz (h1.weaken hw) h2 (h3.weaken hw)
      · intro he
        obtain ⟨h1, h2⟩ := hspec (T'.err he)
        refine ⟨by simp [h1], fun j hj => ?_⟩
        by_cases hji : j < i
        · rw [List.getElem?_append_left (by omega)]; exact h2 j hji
        · obtain rfl : j = i := by omega
          exact ⟨x, by rw [List.getElem?_append_right (by omega), h1]; simp, hsp he⟩
    · exact next items ho T' (by omega) hL' (keep T') (fun h => absurd he h)
    · exact ⟨_, lc', m', A', c', ExS.loop_ret hx', T.trans T' fun x j _ _ => hsub x j, Or.inr ⟨⟨v, hv0, rfl⟩, he⟩⟩
    · obtain ⟨rfl, h1, h2⟩ := h
      exact ⟨O0.old (by omega) (by omega), fun hr => by have := hr.2.2; omega⟩

/-- `IterP` for a specification that is a function. -/
def Iter (w : World) {α : Type} (C : Nat → Nat → α → Mem → Prop) (b eo sz : Nat)
    (L : Nat → Locals → Prop) (k : Nat) (spec : Option α) (m : Mem) (A : Arena) (c : Block)
    (r0 : Option Val) (out : Outcome) (lc' : Locals) (m' : Mem) : Prop :=
  ((out = .normal ∨ out = .cont) ∧ L (k + 1) lc' ∧ w.Res m A c m' b eo sz C spec) ∨
  ((out = .normal ∨ out = .cont) ∧ L k lc' ∧
    ∃ A' c', w.To m A c m' A' c' (Reg b eo sz) ∧ hasErr c') ∨
  ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ ∃ A' c', w.To m A c m' A' c' (Reg b eo sz) ∧ hasErr c')

theorem specs_of {α : Type} {n : Nat} {specs : Nat → Option α} {items : List α} {p q : Prop}
    (h : p → q ∧ ∀ i, i < n → ∃ x, items[i]? = some x ∧ specs i = some x) : p → q ∧ ∀ i, i < n → specs i = items[i]? :=
  fun hp => ⟨(h hp).1, fun i hi => by obtain ⟨x, h1, h2⟩ := (h hp).2 i hi; rw [h1, h2]⟩

theorem fill_loop {α : Type} {C : Nat → Nat → α → Mem → Prop} {sz n b o vi vn : Nat} {r0 : Option Val}
    {specs : Nat → Option α} {body : Stmt} {L M : Nat → Nat → Locals → Prop}
    (hn : n < 18446744073709551616)
    (hi : ∀ i k lc, L i k lc → lc vi = some (.int IntTy.u64 i))
    (hv : ∀ i k lc, L i k lc → lc vn = some (.int IntTy.u64 n))
    (hi' : ∀ i k lc, M i k lc → lc vi = some (.int IntTy.u64 i))
    (hstep : ∀ i k lc, M i k lc → L (i + 1) k (lc.upd vi (.int IntTy.u64 (i + 1))))
    (hbody : ∀ i k lc m A c, i < n → k ≤ i → L i k lc → w.St m A c → w.Out m A b (o + k * sz) sz →
      ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
        Iter w C b (o + k * sz) sz (M i) k (specs i) m A c r0 out lc' m')
    {m0 : Mem} {A0 : Arena} {c0 : Block} {lc0 : Locals} (S0 : w.St m0 A0 c0)
    (O0 : w.Out m0 A0 b o (n * sz)) (hL : L 0 0 lc0) :
    ∃ out lc' m' A' c', ExS Gen.prog ⟨lc0, m0, false⟩ (forS vi vn body) out ⟨lc', m', false⟩ ∧
      w.To m0 A0 c0 m' A' c' (Reg b o (n * sz)) ∧
      ((out = .normal ∧ ∃ items : List α, items.length ≤ n ∧ L n items.length lc' ∧
          Holds w.ap w.cb m' A' (Rest m0 A0 b o (n * sz)) (Elems sz C b o items) ∧
          (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → specs i = items[i]?)) ∨
       ((∃ v, r0 = some v ∧ out = .ret (some v)) ∧ hasErr c')) := by
  obtain ⟨out, lc', m', A', c', x, T, h⟩ := fill_loopP (P := fun i x => specs i = some x) hn hi hv hi' hstep hbody S0 O0 hL
  refine ⟨out, lc', m', A', c', x, T, h.imp ?_ id⟩
  rintro ⟨h1, items, h2, h3, h4, h5⟩
  exact ⟨h1, items, h2, h3, h4, specs_of h5⟩

end World
end GlTF.C.Proofs
