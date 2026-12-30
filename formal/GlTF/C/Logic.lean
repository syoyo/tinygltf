/-
  Proof rules for MiniC ("eventually" semantics).

  `EvE p s e v` : for all sufficiently large fuel, `e` evaluates to `v`.
  `ExS p s st r`: for all sufficiently large fuel, `st` terminates with `r`.

  Both rule out undefined behaviour and non-termination. The rules below
  are lemmas about the executable semantics; nothing here is an axiom.
-/
import GlTF.C.Semantics

namespace GlTF.C

def EvE (p : Prog) (s : State) (e : Expr) (v : Val) : Prop :=
  ∃ K, ∀ n, K ≤ n → evalExpr p n s e = .ok v

def EvArgs (p : Prog) (s : State) (es : List Expr) (vs : List Val) : Prop :=
  ∃ K, ∀ n, K ≤ n → evalArgs p n s es = .ok vs

def ExS (p : Prog) (s : State) (st : Stmt) (o : Outcome) (s' : State) : Prop :=
  ∃ K, ∀ n, K ≤ n → execStmt p n s st = .ok (o, s')

section
variable {p : Prog} {s : State}

/-- Lift a single-step fuel shift. -/
private theorem shift {α} {f : Nat → Res α} {r : Res α} {K : Nat}
    (h : ∀ n, K ≤ n → f (n + 1) = r) : ∀ n, K + 1 ≤ n → f n = r := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h m (by omega)

theorem EvE.const (v : Val) : EvE p s (.const v) v :=
  ⟨1, shift (K := 0) fun _ _ => rfl⟩

theorem EvE.var {i : Nat} {v : Val} (h : s.locals i = some v) : EvE p s (.var i) v :=
  ⟨1, shift (K := 0) fun _ _ => by simp [evalExpr, h]⟩

theorem EvE.load {ty a pa v} (ha : EvE p s a pa) (hl : load s.mem ty pa = .ok v) :
    EvE p s (.load ty a) v := by
  obtain ⟨K, hK⟩ := ha
  exact ⟨K + 1, shift fun n hn => by simp only [evalExpr, hK n hn, Res.bind_eq, Res.bind_ok, hl]⟩

theorem EvE.index {base idx pb t i r} {elem : Nat} (hb : EvE p s base pb) (hi : EvE p s idx (.int t i))
    (hr : (if t.signed then ptrAdd s.mem pb (t.toInt i * (elem : Int)) else ptrAddN s.mem pb (i * elem))
      = .ok r) : EvE p s (.index base idx elem) r := by
  obtain ⟨K1, h1⟩ := hb
  obtain ⟨K2, h2⟩ := hi
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, hr]⟩

theorem EvE.field {base pb r} {off : Nat} (hb : EvE p s base pb)
    (hr : ptrAddN s.mem pb off = .ok r) : EvE p s (.field base off) r := by
  obtain ⟨K1, h1⟩ := hb
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hr]⟩

theorem EvE.bin {op t a b va vb v} (ha : EvE p s a va) (hb : EvE p s b vb)
    (hv : evalBin op t va vb = .ok v) : EvE p s (.bin op t a b) v := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, hv]⟩

theorem EvE.un {op t a va v} (ha : EvE p s a va) (hv : evalUn op t va = .ok v) :
    EvE p s (.un op t a) v := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hv]⟩

theorem EvE.cast {t a va v} (ha : EvE p s a va) (hv : evalCast t va = .ok v) :
    EvE p s (.cast t a) v := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hv]⟩

theorem EvE.land_false {a b va} (ha : EvE p s a va) (hf : truthy va = .ok false) :
    EvE p s (.land a b) (boolVal false) := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf]; rfl⟩

theorem EvE.land_true {a b va vb bb} (ha : EvE p s a va) (ht : truthy va = .ok true)
    (hb : EvE p s b vb) (hbb : truthy vb = .ok bb) : EvE p s (.land a b) (boolVal bb) := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, ht, hbb,
      ite_true]; rfl⟩

theorem EvE.lor_true {a b va} (ha : EvE p s a va) (ht : truthy va = .ok true) :
    EvE p s (.lor a b) (boolVal true) := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, ht, ite_true]; rfl⟩

theorem EvE.lor_false {a b va vb bb} (ha : EvE p s a va) (hf : truthy va = .ok false)
    (hb : EvE p s b vb) (hbb : truthy vb = .ok bb) : EvE p s (.lor a b) (boolVal bb) := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, hf, hbb]
    rfl⟩

theorem EvE.cond {c a b vc bc v} (hc : EvE p s c vc) (hbc : truthy vc = .ok bc)
    (hv : EvE p s (if bc then a else b) v) : EvE p s (.cond c a b) v := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := hv
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hbc]
    cases bc <;> simpa using h2 n (by omega)⟩

theorem EvArgs.nil : EvArgs p s [] [] := ⟨1, shift (K := 0) fun _ _ => rfl⟩

theorem EvArgs.cons {e es v vs} (h : EvE p s e v) (hs : EvArgs p s es vs) :
    EvArgs p s (e :: es) (v :: vs) := by
  obtain ⟨K1, h1⟩ := h
  obtain ⟨K2, h2⟩ := hs
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalArgs, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem EvE.memcmp {a b n va vb t k v} (ha : EvE p s a va) (hb : EvE p s b vb)
    (hn : EvE p s n (.int t k)) (hm : memcmpAt s.mem va vb k = .ok v) :
    EvE p s (.memcmp a b n) v := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  obtain ⟨K3, h3⟩ := hn
  exact ⟨max (max K1 K2) K3 + 1, shift fun m hf => by
    simp only [evalExpr, h1 m (by omega), h2 m (by omega), h3 m (by omega),
      Res.bind_eq, Res.bind_ok]
    exact hm⟩

theorem EvE.strlen {a va v} (ha : EvE p s a va) (hs : strlenAt s.mem va = .ok v) :
    EvE p s (.strlen a) v := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun m hm => by
    simp only [evalExpr, h1 m (by omega), Res.bind_eq, Res.bind_ok, hs]⟩

theorem EvE.f64FromBits {a va n} (ha : EvE p s a va)
    (hva : va = .int .u64 n) :
    EvE p s (.f64FromBits a) (.f64 (n % 2 ^ 64)) := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun m hm => by
    simp only [evalExpr, h1 m (by omega), hva, Res.bind_eq, Res.bind_ok]
    simp [IntTy.u64]⟩

theorem EvE.f64ToBits {a va n} (ha : EvE p s a va)
    (hva : va = .f64 n) :
    EvE p s (.f64ToBits a) (.int .u64 n) := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun m hm => by
    simp only [evalExpr, h1 m (by omega), hva, Res.bind_eq, Res.bind_ok]⟩

theorem EvE.f64OfInt {a va v} (ha : EvE p s a va) (hv : castToF64 va = .ok v) :
    EvE p s (.f64OfInt a) v := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun m hm => by
    simp only [evalExpr, h1 m (by omega), Res.bind_eq, Res.bind_ok, hv]⟩

theorem EvE.f64ToInt {t a va v} (ha : EvE p s a va) (hv : castF64ToInt t va = .ok v) :
    EvE p s (.f64ToInt t a) v := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun m hm => by
    simp only [evalExpr, h1 m (by omega), Res.bind_eq, Res.bind_ok, hv]⟩

theorem EvE.call {f args vs fn v s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, true⟩ fn.body (.ret (some v)) s') :
    EvE p s (.call f args) v := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [evalExpr, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true]
    simp only [h2 n (by omega), Res.bind_ok]⟩

/-! ### Statements -/

theorem ExS.skip : ExS p s .skip .normal s := ⟨1, shift (K := 0) fun _ _ => rfl⟩

theorem ExS.set {i e v} (h : EvE p s e v) :
    ExS p s (.set i e) .normal { s with locals := s.locals.upd i v } := by
  obtain ⟨K1, h1⟩ := h
  exact ⟨K1 + 1, shift fun n hn => by simp only [execStmt, h1 n hn, Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.store {ty a e pa v m'} (ha : EvE p s a pa) (he : EvE p s e v) (hro : s.ro = false)
    (hm : store s.mem ty pa v = .ok m') :
    ExS p s (.store ty a e) .normal { s with mem := m' } := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := he
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, hro, hm,
      guard, Bool.not_false, ite_true]; rfl⟩

theorem EvE.det {e v w} (h1 : EvE p s e v) (h2 : EvE p s e w) : v = w := by
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h2⟩ := h2
  have := (h1 (max K1 K2) (by omega)).symm.trans (h2 (max K1 K2) (by omega))
  cases this; rfl

theorem EvArgs.uncons {e es vs} (h : EvArgs p s (e :: es) vs) : ∃ v ws, vs = v :: ws ∧ EvE p s e v ∧ EvArgs p s es ws := by
  obtain ⟨K, h⟩ := h
  have h0 := h (K + 1) (by omega)
  simp only [evalArgs] at h0
  cases h1 : evalExpr p K s e with
  | ub => rw [h1] at h0; cases h0
  | timeout => rw [h1] at h0; cases h0
  | ok v =>
    cases h2 : evalArgs p K s es with
    | ub => rw [h1, h2] at h0; cases h0
    | timeout => rw [h1, h2] at h0; cases h0
    | ok ws =>
      rw [h1, h2] at h0
      cases h0
      refine ⟨v, ws, rfl, ⟨K, fun n hn => ?_⟩, ⟨K, fun n hn => ?_⟩⟩ <;>
      · have h3 := h (n + 1) (by omega)
        simp only [evalArgs] at h3
        cases g1 : evalExpr p n s e <;> rw [g1] at h3 <;> try cases h3
        cases g2 : evalArgs p n s es <;> rw [g2] at h3 <;> cases h3
        rfl

theorem EvArgs.unnil {vs} (h : EvArgs p s [] vs) : vs = [] := by
  obtain ⟨K, h⟩ := h
  have := h (K + 1) (by omega)
  simp only [evalArgs] at this
  cases this; rfl

theorem EvE.uncast {t : IntTy} {e v} (h : EvE p s (.cast t e) v) : ∃ n, v = .int t n ∧ n < t.modulus := by
  obtain ⟨K, h⟩ := h
  have h := h (K + 1) (by omega)
  have hp : 0 < t.modulus := Nat.two_pow_pos _
  simp only [evalExpr] at h
  cases h1 : evalExpr p K s e <;> rw [h1] at h <;> try cases h
  rename_i w
  cases w with
  | int t' n =>
    simp only [Res.bind_eq, Res.bind_ok, evalCast] at h
    split at h <;> cases h
    · refine ⟨_, rfl, ?_⟩
      have := Int.emod_lt_of_pos (t'.toInt n) (show (0 : Int) < t.modulus by omega)
      have := Int.emod_nonneg (t'.toInt n) (show (t.modulus : Int) ≠ 0 by omega)
      simp only [IntTy.wrap]; omega
    · exact ⟨_, rfl, Nat.mod_lt _ hp⟩
  | _ => cases h

theorem EvE.unloadPtr {e v} (h : EvE p s (.load .ptr e) v) : isPtr v = true := by
  obtain ⟨K, h⟩ := h
  have h := h (K + 1) (by omega)
  simp only [evalExpr] at h
  cases h1 : evalExpr p K s e <;> rw [h1] at h <;> try cases h
  rename_i w
  cases w with
  | ptr b o =>
    simp only [Res.bind_eq, Res.bind_ok, C.load] at h
    cases h2 : readBytes s.mem b o Ty.ptr.size <;> rw [h2] at h <;> try cases h
    simp only [ptrUnpack]; split <;> rfl
  | _ => cases h

/-- The argument types of a push, read off the expressions. -/
def sinkShape : List Expr → Bool
  | _ :: .load .ptr _ :: .cast t _ :: .cast t' _ :: _ :: _ :: _ => t == IntTy.u32 && t' == IntTy.u32
  | [_, .cast t _, .cast t' _, _, _, .cast t'' _] => t == IntTy.u32 && t' == IntTy.u32 && t'' == IntTy.i64
  | _ => false

theorem u32Arg_cast {e v} (h : EvE p s (.cast IntTy.u32 e) v) : u32Arg v = true := by
  obtain ⟨n, rfl, hn⟩ := h.uncast
  simp only [u32Arg, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hn

/-- A push whose first argument is the error stack is well formed. -/
theorem EvArgs.sinkOk {args vs e v} (h : EvArgs p s args vs) (hd : args.head? = some e ∧ sinkShape args = true) (he : EvE p s e v)
    (hk : errArg v = true) : GlTF.C.sinkOk vs = true := by
  obtain ⟨hd, hs⟩ := hd
  unfold sinkShape at hs
  split at hs
  · simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    obtain ⟨v0, _, rfl, h0, h⟩ := h.uncons
    obtain ⟨v1, _, rfl, h1, h⟩ := h.uncons
    obtain ⟨v2, _, rfl, h2, h⟩ := h.uncons
    obtain ⟨v3, _, rfl, h3, h⟩ := h.uncons
    obtain ⟨v4, _, rfl, h4, h⟩ := h.uncons
    obtain ⟨v5, _, rfl, h5, h⟩ := h.uncons
    obtain rfl := h0.det he
    have h1 := h1.unloadPtr
    cases v1 <;> simp_all [GlTF.C.sinkOk, u32Arg_cast h2, u32Arg_cast h3, isPtr]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    obtain ⟨v0, _, rfl, h0, h⟩ := h.uncons
    obtain ⟨v1, _, rfl, h1, h⟩ := h.uncons
    obtain ⟨v2, _, rfl, h2, h⟩ := h.uncons
    obtain ⟨v3, _, rfl, h3, h⟩ := h.uncons
    obtain ⟨v4, _, rfl, h4, h⟩ := h.uncons
    obtain ⟨v5, _, rfl, h5, h⟩ := h.uncons
    obtain rfl := h.unnil
    obtain rfl := h0.det he
    have g1 := u32Arg_cast h1
    obtain ⟨n, rfl, _⟩ := h1.uncast
    obtain ⟨n5, rfl, _⟩ := h5.uncast
    simp [GlTF.C.sinkOk, u32Arg_cast h2, g1, hk]
  · cases hs

/-- The diagnostic sink: arguments evaluate, writable context, no effect. -/
theorem ExS.sink {args vs} (h : EvArgs p s args vs) (hro : s.ro = false) (hk : sinkOk vs = true) :
    ExS p s (.sink args) .normal s := by
  obtain ⟨K1, h1⟩ := h
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n hn, Res.bind_eq, Res.bind_ok, hro, hk, guard, Bool.not_false,
      ite_true]; rfl⟩

theorem ExS.memcpy {de se ne vd vs n m'} (hd : EvE p s de vd) (hs : EvE p s se vs)
    (hn : EvE p s ne (.int t n)) (hro : s.ro = false) (hm : memcpyMem s.mem vd vs n = .ok m') :
    ExS p s (.memcpy de se ne) .normal { s with mem := m' } := by
  obtain ⟨K1, h1⟩ := hd
  obtain ⟨K2, h2⟩ := hs
  obtain ⟨K3, h3⟩ := hn
  exact ⟨max (max K1 K2) K3 + 1, shift fun k hk => by
    simp only [execStmt, h1 k (by omega), h2 k (by omega), h3 k (by omega), Res.bind_eq,
      Res.bind_ok, hro]
    simp [guard, hm, pure, bind, Res.bind]⟩

theorem ExS.free {pe se b n blk} (hp : EvE p s pe (.ptr b 0)) (hs : EvE p s se (.int t n))
    (hro : s.ro = false) (hmeta : b ≠ allocMetaBlockId) (hm : s.mem b = some blk)
    (hl : blk.length = n) : ExS p s (.free pe se) .normal { s with mem := s.mem.erase b } := by
  obtain ⟨K1, h1⟩ := hp
  obtain ⟨K2, h2⟩ := hs
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok, hro]
    simp [guard, hmeta, hm, hl, pure, bind, Res.bind]⟩

theorem ExS.freeAny {pe b blk} (hp : EvE p s pe (.ptr b 0))
    (hro : s.ro = false) (hmeta : b ≠ allocMetaBlockId) (hm : s.mem b = some blk) :
    ExS p s (.freeAny pe) .normal { s with mem := s.mem.erase b } := by
  obtain ⟨K1, h1⟩ := hp
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hro]
    simp [guard, hmeta, hm, pure, bind, Res.bind]⟩

theorem ExS.freeAny_null {pe} (hp : EvE p s pe .null) (hro : s.ro = false) :
    ExS p s (.freeAny pe) .normal s := by
  obtain ⟨K1, h1⟩ := hp
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hro]
    simp [guard, pure, bind, Res.bind]⟩

theorem ExS.seq {a b s1 r s2} (ha : ExS p s a .normal s1) (hb : ExS p s1 b r s2) :
    ExS p s (.seq a b) r s2 := by
  obtain ⟨K1, h1⟩ := ha
  obtain ⟨K2, h2⟩ := hb
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), h2 n (by omega), Res.bind_eq, Res.bind_ok]⟩

theorem ExS.seq_ret {a b s1 v} (ha : ExS p s a (.ret v) s1) : ExS p s (.seq a b) (.ret v) s1 := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.seq_brk {a b s1} (ha : ExS p s a .brk s1) : ExS p s (.seq a b) .brk s1 := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.ite {c a b vc bc r s'} (hc : EvE p s c vc) (hbc : truthy vc = .ok bc)
    (h : ExS p s (if bc then a else b) r s') : ExS p s (.ite c a b) r s' := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := h
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hbc]
    cases bc <;> simpa using h2 n (by omega)⟩

theorem ExS.brk : ExS p s .brk .brk s := ⟨1, shift (K := 0) fun _ _ => rfl⟩

theorem ExS.ret {e v} (h : EvE p s e v) : ExS p s (.ret (some e)) (.ret (some v)) s := by
  obtain ⟨K1, h1⟩ := h
  exact ⟨K1 + 1, shift fun n hn => by simp only [execStmt, h1 n hn, Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.ret_none : ExS p s (.ret none) (.ret none) s := ⟨1, shift (K := 0) fun _ _ => rfl⟩

/-- Loop iteration: body ends normally (or by `continue`), the step runs,
    and the loop continues from the resulting state. -/
theorem ExS.loop_next {body step s1 s2 r s3} {o : Outcome}
    (hb : ExS p s body o s1) (ho : o = .normal ∨ o = .cont)
    (hs : ExS p s1 step .normal s2) (hl : ExS p s2 (.loop body step) r s3) :
    ExS p s (.loop body step) r s3 := by
  obtain ⟨K1, h1⟩ := hb
  obtain ⟨K2, h2⟩ := hs
  obtain ⟨K3, h3⟩ := hl
  exact ⟨max K1 (max K2 K3) + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]
    rcases ho with rfl | rfl <;>
      simp only [h2 n (by omega), h3 n (by omega), Res.bind_ok]⟩

theorem ExS.loop_brk {body step s1} (hb : ExS p s body .brk s1) :
    ExS p s (.loop body step) .normal s1 := by
  obtain ⟨K1, h1⟩ := hb
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.loop_ret {body step s1 v} (hb : ExS p s body (.ret v) s1) :
    ExS p s (.loop body step) (.ret v) s1 := by
  obtain ⟨K1, h1⟩ := hb
  exact ⟨K1 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem ExS.call {f args vs fn o s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o s')
    (ho : o = .normal ∨ o = .ret none) :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true]
    rcases ho with rfl | rfl <;> simp only [h2 n (by omega), Res.bind_ok] <;> rfl⟩

/-- Call whose result, if any, is discarded. -/
theorem ExS.call_any {f args vs fn o s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o s')
    (ho : o = .normal ∨ ∃ v, o = .ret v) :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true]
    rcases ho with rfl | ⟨v, rfl⟩ <;> simp only [h2 n (by omega), Res.bind_ok] <;> rfl⟩

theorem ExS.call_dst {d f args vs fn v s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body (.ret (some v)) s') :
    ExS p s (.call (some d) f args) .normal { s with mem := s'.mem, locals := s.locals.upd d v } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true,
      h2 n (by omega)]
    rfl⟩

/-- Statement call with stack cleanup: newly allocated callee stack blocks are
    removed, caller-owned stack blocks keep changes, heap effects are kept. -/
theorem ExS.callS {f args vs fn o s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o s')
    (ho : o = .normal ∨ o = .ret none) :
    ExS p s (.callS none f args) .normal { s with mem := restoreStack s.mem s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true]
    rcases ho with rfl | rfl <;> simp only [h2 n (by omega), Res.bind_ok] <;> rfl⟩

theorem ExS.callS_any {f args vs fn o s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o s')
    (ho : o = .normal ∨ ∃ v, o = .ret v) :
    ExS p s (.callS none f args) .normal { s with mem := restoreStack s.mem s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true]
    rcases ho with rfl | ⟨v, rfl⟩ <;> simp only [h2 n (by omega), Res.bind_ok] <;> rfl⟩

theorem ExS.callS_dst {d f args vs fn v s'} (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body (.ret (some v)) s') :
    ExS p s (.callS (some d) f args) .normal
      { s with mem := restoreStack s.mem s'.mem, locals := s.locals.upd d v } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  exact ⟨max K1 K2 + 1, shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true,
      h2 n (by omega)]
    rfl⟩

theorem ExS.seq_ex {a b s1 r} {P : State → Prop} (ha : ExS p s a .normal s1)
    (hb : ∃ s2, ExS p s1 b r s2 ∧ P s2) : ∃ s2, ExS p s (.seq a b) r s2 ∧ P s2 := by
  obtain ⟨s2, h, hp⟩ := hb
  exact ⟨s2, ExS.seq ha h, hp⟩

/-- Whole-function call from the outside. -/
theorem callFunc_of_ExS {f fn args m v s'} (hf : p f = some fn)
    (hlen : fn.params.length = args.length)
    (h : ExS p ⟨frameLocals fn.params args, m, false⟩ fn.body (.ret v) s') :
    ∃ K, ∀ n, K ≤ n → callFunc p n f args m = .ok (v, s'.mem) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun n hn => ?_⟩
  simp only [callFunc, hf, hlen, ite_true, hK n hn]

end

end GlTF.C
