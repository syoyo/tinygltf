/-
  The error stack (`tg3_error_stack`): what it looks like in memory, and the
  message pool (`tg3__error_store_msg`).

  `StackAt m q d S`: block `q` holds a `tg3_error_stack` at offset `d` whose
  entries, message blocks and counters are `S`.
  `Mv q d m S m' S'`: what an operation on the stack may change.
-/
import GlTF.C.Proofs.T6Parse

namespace GlTF.C.Proofs.ErrStack
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Proofs
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q d n k v b o : Nat} {lc : Locals} {args : List Expr}

/-! ### Small steps on plain memory -/

theorem _root_.GlTF.C.Proofs.At.room {bs : Bytes} (h : At m q d bs) : Room m q (d + bs.length) := by
  obtain ⟨b, h1, h2, _⟩ := h; exact ⟨b, h1, h2⟩

theorem _root_.GlTF.C.Proofs.At.app {a c : Bytes} (h1 : At m q d a) (h2 : At m q (d + a.length) c) : At m q d (a ++ c) := by
  obtain ⟨blk, hb, hl, ht⟩ := h1
  obtain ⟨g1, g2⟩ := h2.get hb
  refine ⟨blk, hb, by simp; omega, ?_⟩
  rw [List.length_append, List.take_add, ht, List.drop_drop, g2]

theorem _root_.GlTF.C.Proofs.At.nil' (h : Room m q d) : At m q d [] := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, h1, by simpa using h2, by simp⟩

theorem _root_.GlTF.C.Proofs.At.eqm {bs : Bytes} (h : At m q d bs) (e : m' q = m q) : At m' q d bs := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, e.trans h1, h2⟩

theorem raw_index {be ie : Expr} {t : IntTy} {o i el : Nat} (hb : EvE Gen.prog ⟨lc, m, false⟩ be (.ptr q o))
    (hi : EvE Gen.prog ⟨lc, m, false⟩ ie (.int t i)) (ht : t.signed = false) (hh : Room m q (o + i * el)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index be ie el) (.ptr q (o + i * el)) := by
  obtain ⟨blk, h1, h2⟩ := hh
  exact EvE.index hb hi (by simp [ht, ptrAddN, h1]; omega)

theorem raw_copy {de se ne : Expr} {s so : Nat} {bs : Bytes} (hd : EvE Gen.prog ⟨lc, m, false⟩ de (.ptr q d))
    (hs : EvE Gen.prog ⟨lc, m, false⟩ se (.ptr s so)) (hn : EvE Gen.prog ⟨lc, m, false⟩ ne (.int IntTy.u64 bs.length))
    (hsrc : At m s so bs) (hne : q ≠ s) (hh : Room m q (d + bs.length)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.memcpy de se ne) .normal ⟨lc, m', false⟩ ∧ Wr q d bs.length m m' ∧ At m' q d bs := by
  obtain ⟨b, hb, hl⟩ := hh
  obtain ⟨sb, h1, h2, h3⟩ := hsrc
  obtain ⟨g1, g2⟩ := wr_splice hb hl
  refine ⟨_, ExS.memcpy hd hs hn rfl ?_, g1, g2⟩
  simp only [memcpyMem, hne, false_and, if_false, readBytes, h1, h2, if_true, h3]
  exact writeBytes_eq m q d b hb bs hl

/-! ### The stack in memory -/

/-- One `tg3_error_entry`. The two pointers are stored, never followed. -/
structure Ent where
  sev : Nat
  code : Nat
  msg : Val
  path : Val
  off : Nat

def Ent.enc (x : Ent) : Bytes :=
  encodeLE 4 x.sev ++ (encodeLE 4 x.code ++ (encodeLE 8 (ptrPack x.msg) ++ (encodeLE 8 (ptrPack x.path) ++ encodeLE 8 x.off)))

theorem Ent.enc_len (x : Ent) : x.enc.length = 32 := by simp [Ent.enc, encodeLE_length]

def logB (l : List Ent) : Bytes := l.flatMap Ent.enc

theorem logB_len (l : List Ent) : (logB l).length = l.length * 32 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [logB, List.flatMap_cons, List.length_append, Ent.enc_len, List.length_cons] at ih ⊢; omega

/-- One block of the message pool. -/
structure Msg where
  b : Nat
  used : Nat
  cap : Nat

structure ES where
  ent : Nat
  cap : Nat
  log : List Ent
  err : Nat
  errs : Nat
  msgs : List Msg

def ES.empty : ES := ⟨0, 0, [], 0, 0, []⟩
def ES.entp (S : ES) : Val := if S.cap = 0 then .null else .ptr S.ent 0
def ES.eids (S : ES) : List Nat := if S.cap = 0 then [] else [S.ent]
def hdp : List Msg → Val | [] => .null | x :: _ => .ptr x.b 0

/-- The blocks the stack owns. -/
def ES.ids (S : ES) : List Nat := S.eids ++ S.msgs.map Msg.b

/-- A pool block: `next`, `used`, `cap`, then `cap` bytes. -/
structure MB (m : Mem) (x : Msg) (nx : Val) : Prop where
  blk : ∃ blk, m x.b = some blk ∧ blk.length = 24 + x.cap
  next : At m x.b 0 (encodeLE 8 (ptrPack nx))
  used : At m x.b 8 (encodeLE 8 x.used)
  cap : At m x.b 16 (encodeLE 8 x.cap)
  le : x.used ≤ x.cap
  cap32 : x.cap < 4294967272
  id32 : x.b < 4294967295

def Chain (m : Mem) : List Msg → Prop
  | [] => True
  | x :: xs => MB m x (hdp xs) ∧ Chain m xs

theorem MB.eqm {x : Msg} {nx : Val} (h : MB m x nx) (e : m' x.b = m x.b) : MB m' x nx := by
  obtain ⟨⟨blk, h1, h2⟩, a, b, c, r1, r2, r3⟩ := h
  exact ⟨⟨blk, e.trans h1, h2⟩, a.eqm e, b.eqm e, c.eqm e, r1, r2, r3⟩

theorem Chain.eqm {l : List Msg} (h : Chain m l) (e : ∀ x ∈ l, m' x.b = m x.b) : Chain m' l := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h.1.eqm (e x (by simp)), ih h.2 fun y hy => e y (by simp [hy])⟩

/-- The 32 bytes of the struct itself. -/
structure Hd (m : Mem) (q d : Nat) (p : Val) (cnt cap err errs : Nat) (h : Val) : Prop where
  h0 : At m q d (encodeLE 8 (ptrPack p))
  h8 : At m q (d + 8) (encodeLE 4 cnt)
  h12 : At m q (d + 12) (encodeLE 4 cap)
  h16 : At m q (d + 16) (encodeLE 4 err)
  h20 : At m q (d + 20) (encodeLE 4 errs)
  h24 : At m q (d + 24) (encodeLE 8 (ptrPack h))

theorem Hd.eqm {p h : Val} {a b c f : Nat} (H : Hd m q d p a b c f h) (e : m' q = m q) : Hd m' q d p a b c f h :=
  ⟨H.h0.eqm e, H.h8.eqm e, H.h12.eqm e, H.h16.eqm e, H.h20.eqm e, H.h24.eqm e⟩

theorem Hd.room {p h : Val} {a b c e : Nat} (H : Hd m q d p a b c e h) : Room m q (d + 32) := by
  have := At.room H.h24; rw [encodeLE_length] at this; exact this

structure EntAt (m : Mem) (S : ES) : Prop where
  id32 : S.ent < 4294967295
  blk : ∃ blk, m S.ent = some blk ∧ blk.length = S.cap * 32
  log : At m S.ent 0 (logB S.log)

structure StackAt (m : Mem) (q d : Nat) (S : ES) : Prop where
  hd : Hd m q d S.entp S.log.length S.cap S.err S.errs (hdp S.msgs)
  err32 : S.err < 4294967296
  errs32 : S.errs < 4294967296
  le : S.log.length ≤ S.cap
  cap32 : S.cap < 134217728
  ent : S.cap ≠ 0 → EntAt m S
  chain : Chain m S.msgs
  nd : (q :: S.ids).Nodup
  qm : q ≠ allocMetaBlockId
  im : allocMetaBlockId ∉ S.ids
  inv : AllocInv m

theorem StackAt.qn {S : ES} (H : StackAt m q d S) : q ∉ S.ids := (List.nodup_cons.1 H.nd).1

/-- What an operation on the stack may change. -/
structure Mv (q d : Nat) (m : Mem) (S : ES) (m' : Mem) (S' : ES) : Prop where
  /-- memory the stack does not own is untouched (the allocator's own state aside) -/
  other : ∀ x, x ≠ q → x ≠ allocMetaBlockId → x ∉ S.ids → x ∉ S'.ids → m' x = m x
  /-- new blocks were free before -/
  fresh : ∀ x ∈ S'.ids, x ∉ S.ids → m x = none
  /-- no leaks: a block the stack gives up is released -/
  freed : ∀ x ∈ S.ids, x ∉ S'.ids → m' x = none
  /-- the rest of the block that contains the struct is untouched -/
  rest : ∀ o bs, o + bs.length ≤ d ∨ d + 32 ≤ o → At m q o bs → At m' q o bs
  /-- message blocks stay, and only fill up -/
  pool : ∀ x ∈ S.msgs, ∃ y ∈ S'.msgs, y.b = x.b ∧ x.used ≤ y.used
  /-- stored messages never move or change -/
  text : ∀ x ∈ S.msgs, ∀ o bs, 24 ≤ o → o + bs.length ≤ 24 + x.used → At m x.b o bs → At m' x.b o bs

theorem Mv.refl {S : ES} : Mv q d m S m S :=
  ⟨fun _ _ _ _ _ => rfl, fun x h g => absurd h g, fun x h g => absurd h g, fun _ _ _ h => h,
   fun x h => ⟨x, h, rfl, Nat.le_refl _⟩, fun _ _ _ _ _ _ h => h⟩

theorem Mv.trans {S S1 S2 : ES} (h1 : Mv q d m S m1 S1) (h2 : Mv q d m1 S1 m2 S2) (hq : q ∉ S1.ids) (hq2 : q ∉ S2.ids)
    (hm : allocMetaBlockId ∉ S1.ids) (hm2 : allocMetaBlockId ∉ S2.ids) (hq0 : q ∉ S.ids) (hm0 : allocMetaBlockId ∉ S.ids) : Mv q d m S m2 S2 := by
  have ne : ∀ {l : List Nat} {x y : Nat}, y ∉ l → x ∈ l → x ≠ y := fun h g e => h (e ▸ g)
  refine ⟨fun x a b c e => ?_, fun x a c => ?_, fun x a c => ?_, fun o bs a b => h2.rest o bs a (h1.rest o bs a b), fun x hx => ?_,
    fun x hx o bs a b c => ?_⟩
  · by_cases hx : x ∈ S1.ids
    · rw [h2.freed x hx e, h1.fresh x hx c]
    · rw [h2.other x a b hx e, h1.other x a b c hx]
  · by_cases hx : x ∈ S1.ids
    · exact h1.fresh x hx c
    · rw [← h1.other x (ne hq2 a) (ne hm2 a) c hx]; exact h2.fresh x a hx
  · by_cases hx : x ∈ S1.ids
    · exact h2.freed x hx c
    · rw [h2.other x (ne hq0 a) (ne hm0 a) hx c]; exact h1.freed x a hx
  · obtain ⟨y, y1, y2, y3⟩ := h1.pool x hx
    obtain ⟨z, z1, z2, z3⟩ := h2.pool y y1
    exact ⟨z, z1, z2.trans y2, by omega⟩
  · obtain ⟨y, y1, y2, y3⟩ := h1.pool x hx
    have := h2.text y y1 o bs a (by omega) (by rw [y2]; exact h1.text x hx o bs a b c)
    rwa [y2] at this

/-- `[o, o + l)` lies in the filled part of pool block `b`. -/
def InPool (l : List Msg) (b o n : Nat) : Prop := ∃ x ∈ l, x.b = b ∧ 24 ≤ o ∧ o + n ≤ 24 + x.used

/-- A stored message is still there after any later operation. -/
theorem Mv.keep {S S' : ES} {bs : Bytes} (h : Mv q d m S m' S') (hi : InPool S.msgs b o bs.length) (ha : At m b o bs) :
    InPool S'.msgs b o bs.length ∧ At m' b o bs := by
  obtain ⟨x, h1, rfl, h2, h3⟩ := hi
  obtain ⟨y, y1, y2, y3⟩ := h.pool x h1
  exact ⟨⟨y, y1, y2, h2, by omega⟩, h.text x h1 o bs h2 h3 ha⟩

/-! ### `tg3__error_store_msg` -/

def tailS : Stmt := (.seq (.set 4 (.index (.field (.var 3) 24) (.load (.int ⟨64, false⟩) (.field (.var 3) 8)) 1)) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.memcpy (.var 4) (.var 1) (.var 2)) .skip) (.seq (.store (.int ⟨8, true⟩) (.index (.var 4) (.var 2) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 3) 8) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 3) 8))) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))) (.ret (some (.var 4)))))))

/-- Copying the text into the first pool block. -/
theorem store_tail {u cp s so : Nat} {bs : Bytes} {nx : Val} (h3 : lc 3 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr s so))
    (h2 : lc 2 = some (.int IntTy.u64 bs.length)) (hb : MB m ⟨b, u, cp⟩ nx) (hfit : u + bs.length + 1 ≤ cp) (hs : At m s so bs) (hne : s ≠ b) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ tailS (.ret (some (.ptr b (24 + u)))) ⟨lc', m', false⟩ ∧ (∀ x, x ≠ b → m' x = m x) ∧
      MB m' ⟨b, u + bs.length + 1, cp⟩ nx ∧ At m' b (24 + u) (bs ++ [0]) ∧
      ∀ o l, 24 ≤ o → o + l.length ≤ 24 + u → At m b o l → At m' b o l := by
  obtain ⟨⟨blk, e1, e2⟩, a0, a8, a16, r1, r2, r3⟩ := hb
  dsimp only at e1 e2 a0 a8 a16 r1 r2 r3
  have hh : Room m b (24 + cp) := ⟨blk, e1, by omega⟩
  let l4 := lc.upd 4 (.ptr b (24 + u))
  have x4 : ExS Gen.prog ⟨lc, m, false⟩ (.set 4 (.index (.field (.var 3) 24) (.load (.int ⟨64, false⟩) (.field (.var 3) 8)) 1)) .normal ⟨l4, m, false⟩ := by
    have f8 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 3) 8) (.ptr b 8) := by
      have := raw_field (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3) (hh.le (n' := 0 + 8) (by omega)); simpa using this
    have f24 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 3) 24) (.ptr b 24) := by
      have := raw_field (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3) (hh.le (n' := 0 + 24) (by omega)); simpa using this
    have := raw_index (el := 1) f24 (ld_u64 f8 a8 (by omega)) rfl (hh.le (by omega))
    rw [Nat.mul_one] at this
    exact ExS.set this
  have v4 : ∀ m, EvE Gen.prog ⟨l4, m, false⟩ (.var 4) (.ptr b (24 + u)) := fun _ => EvE.var rfl
  have v2 : ∀ m, EvE Gen.prog ⟨l4, m, false⟩ (.var 2) (.int IntTy.u64 bs.length) := fun _ => EvE.var h2
  have v3 : ∀ m, EvE Gen.prog ⟨l4, m, false⟩ (.var 3) (.ptr b 0) := fun _ => EvE.var h3
  -- the copy
  obtain ⟨m1, x5, w5, a5⟩ : ∃ m1, ExS Gen.prog ⟨l4, m, false⟩ (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.memcpy (.var 4) (.var 1) (.var 2)) .skip)
      .normal ⟨l4, m1, false⟩ ∧ Wr b (24 + u) bs.length m m1 ∧ At m1 b (24 + u) bs := by
    have hc := evGtU64 l4 m false bs.length 0 _ _ (v2 m) (EvE.cast (EvE.const (.int IntTy.i32 0)) rfl)
    by_cases h0 : bs.length > 0
    · obtain ⟨m1, x, w, a⟩ := raw_copy (v4 m) (EvE.var (i := 1) (s := ⟨l4, m, false⟩) h1) (v2 m) hs (Ne.symm hne) (hh.le (by omega))
      exact ⟨m1, ExS.ite (bc := true) (by have := hc; rw [decide_eq_true h0] at this; exact this) rfl x, w, a⟩
    · have hz : bs = [] := List.length_eq_zero_iff.1 (by omega)
      have h0 : ¬ bs.length > 0 := h0
      subst hz
      exact ⟨m, ExS.ite (bc := false) (by have := hc; rw [decide_eq_false h0] at this; exact this) rfl ExS.skip, Wr.refl e1, At.nil' (hh.le (by omega))⟩
  have hh1 := w5.has hh
  -- the terminator
  obtain ⟨m2, x6, w6, a6⟩ := raw_store (k := 1) (v := 0) (x := .int ⟨8, true⟩ 0) (ty := .int ⟨8, true⟩) (lc := l4) (d := 24 + u + bs.length * 1)
    (pE := .index (.var 4) (.var 2) 1) (vE := .cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0))) (hh1.le (by omega))
    (raw_index (v4 m1) (v2 m1) rfl (hh1.le (by omega))) (EvE.cast (EvE.const _) rfl) (fun blk e1 e2 => store_int m1 b _ blk e1 ⟨8, true⟩ 0 e2)
  rw [Nat.mul_one] at w6 a6
  have hh2 := w6.has hh1
  have k2 : ∀ {o l}, o + l.length ≤ 24 + u → At m b o l → At m2 b o l := fun h g => w6.at (w5.at g (by omega)) (by omega)
  have a8' := k2 (by rw [encodeLE_length]; omega) a8
  have f8 : EvE Gen.prog ⟨l4, m2, false⟩ (.field (.var 3) 8) (.ptr b 8) := by
    have := raw_field (v3 m2) (hh2.le (n' := 0 + 8) (by omega)); simpa using this
  have hv : EvE Gen.prog ⟨l4, m2, false⟩ (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 3) 8))) (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
      (.int IntTy.u64 (u + (bs.length + 1))) := by
    have i1 := EvE.cast (ld_u64 f8 a8' (by omega)) (evalCast_u64_u64_lt u (by omega))
    have i2 := evAddU64 l4 m2 false bs.length 1 _ _ (v2 m2) (EvE.cast (EvE.const (.int IntTy.u32 1)) rfl) (by omega)
    exact EvE.cast (evAddU64 l4 m2 false u (bs.length + 1) _ _ i1 (EvE.cast i2 (evalCast_u64_u64_lt _ (by omega))) (by omega)) (evalCast_u64_u64_lt _ (by omega))
  obtain ⟨m3, x7, w7, a7⟩ := raw_u64 (hh2.le (by omega)) f8 hv
  have k3 : ∀ {o l}, o + l.length ≤ 8 ∨ 16 ≤ o → At m2 b o l → At m3 b o l := fun h g => w7.at g (by omega)
  have hw : ∀ x, x ≠ b → m3 x = m x := fun x hx => by rw [w7.other x hx, w6.other x hx, w5.other x hx]
  have hl3 : ∃ blk, m3 b = some blk ∧ blk.length = 24 + cp := by
    obtain ⟨_, b0, b1, p1, p2, l1, _⟩ := w5
    obtain ⟨_, b1', b2, p3, p4, l2, _⟩ := w6
    obtain ⟨_, b2', b3, p5, p6, l3, _⟩ := w7
    rw [e1] at p1; cases p1; rw [p2] at p3; cases p3; rw [p4] at p5; cases p5
    exact ⟨b3, p6, by omega⟩
  refine ⟨l4, m3, ExS.seq x4 (ExS.seq x5 (ExS.seq x6 (ExS.seq x7 (ExS.ret (EvE.var rfl))))), hw,
    ⟨hl3, k3 (Or.inl (by simp [encodeLE_length])) (k2 (by rw [encodeLE_length]; omega) a0), by rw [Nat.add_assoc]; exact a7,
     k3 (by omega) (k2 (by rw [encodeLE_length]; omega) a16), hfit, r2, r3⟩, ?_, fun o l h g a => k3 (by omega) (k2 g a)⟩
  exact At.app (k3 (by omega) (w6.at a5 (by omega))) (k3 (by omega) (by simpa [encodeLE] using a6))

/-- Size of a new pool block's text area. -/
def newCap (n : Nat) : Nat := if n + 1 > 4096 then n + 1 else 4096

/-- `tg3__error_store_msg`: null if the allocator refuses, otherwise a
    NUL-terminated copy in the pool. -/
theorem store_msg_ok {S : ES} {s so i : Nat} {bs : Bytes} (H : StackAt m q d S) (hs : At m s so bs) (hsq : s ≠ q) (hsi : s ∉ S.ids)
    (hsm : s ≠ allocMetaBlockId) (hn : bs.length < 4294967271) (hd : d + 32 < 4294967296)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d, .ptr s so, .int IntTy.u64 bs.length]) :
    ∃ v m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 217 args) .normal ⟨lc.upd i v, m', false⟩ ∧
      ((v = .null ∧ m' = m ∧ allocStep m (24 + newCap bs.length) = .ok (none, m)) ∨
       ∃ b o l, v = .ptr b o ∧ StackAt m' q d { S with msgs := l } ∧ Mv q d m S m' { S with msgs := l } ∧
         InPool l b o (bs ++ [0]).length ∧ At m' b o (bs ++ [0])) := by
  let fl := frameLocals [0, 1, 2] [.ptr q d, .ptr s so, .int IntTy.u64 bs.length]
  have hroom := H.hd.room
  have f24 : ∀ {lc : Locals} {m1 : Mem}, lc 0 = some (.ptr q d) → Room m1 q (d + 32) → EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 0) 24) (.ptr q (d + 24)) :=
    fun h g => raw_field (EvE.var h) (g.le (by omega))
  let l3 := fl.upd 3 (hdp S.msgs)
  have x3 : ExS Gen.prog ⟨fl, m, false⟩ (.set 3 (.load .ptr (.field (.var 0) 24))) .normal ⟨l3, m, false⟩ := by
    refine ExS.set ?_
    have h24 := H.hd.h24
    have hc := H.chain
    cases hm : S.msgs with
    | nil => rw [hm] at h24; exact ld_null (f24 rfl hroom) h24
    | cons x xs => rw [hm] at h24 hc; exact ld_ptr (f24 rfl hroom) h24 hc.1.id32 (by omega)
  have add1 : ∀ {lc : Locals} {m1 : Mem}, lc 2 = some (.int IntTy.u64 bs.length) → EvE Gen.prog ⟨lc, m1, false⟩
      (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.int IntTy.u64 (bs.length + 1)) :=
    fun h => evAddU64 _ _ false bs.length 1 _ _ (EvE.var h) (EvE.cast (EvE.const (.int IntTy.u32 1)) rfl) (by omega)
  by_cases hfit : ∃ x xs, S.msgs = x :: xs ∧ x.used + bs.length + 1 ≤ x.cap
  · -- the first block has room
    obtain ⟨⟨b, u, cp⟩, xs, hms, hfit⟩ := hfit
    dsimp only at hfit
    have hc := H.chain
    rw [hms] at hc
    obtain ⟨hb, hc⟩ := hc
    have hbi : b ∈ S.ids := by simp [ES.ids, hms]
    have hv3 : l3 3 = some (.ptr b 0) := by simp [l3, Locals.upd, hms, hdp]
    obtain ⟨blk, e1, e2⟩ := hb.blk
    have hh : Room m b (24 + cp) := ⟨blk, e1, by rw [e2]; exact Nat.le_refl _⟩
    have g8 : EvE Gen.prog ⟨l3, m, false⟩ (.field (.var 3) 8) (.ptr b 8) := by
      have := raw_field (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3) (hh.le (n' := 0 + 8) (by omega)); simpa using this
    have g16 : EvE Gen.prog ⟨l3, m, false⟩ (.field (.var 3) 16) (.ptr b 16) := by
      have := raw_field (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3) (hh.le (n' := 0 + 16) (by omega)); simpa using this
    have r2 := hb.cap32
    have r1 := hb.le
    dsimp only at r1 r2
    have hsub := evSubU64Le l3 m false cp u _ _ (ld_u64 g16 hb.cap (by omega)) (ld_u64 g8 hb.used (by omega)) r1
    have hlt := evLtU64 l3 m false (cp - u) (bs.length + 1) _ _ hsub (add1 rfl)
    have hcond := EvE.lor_false (evLnotPtr (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3)) (truthy_boolVal false) hlt (bb := false)
      (by simp [boolVal, truthy, show ¬ cp - u < bs.length + 1 by omega])
    obtain ⟨lc', m', x, ho, hb', ht, hk⟩ := store_tail (lc := l3) hv3 rfl rfl hb hfit hs (fun e => hsi (e ▸ hbi))
    have hidn : ({ S with msgs := ⟨b, u + bs.length + 1, cp⟩ :: xs } : ES).ids = S.ids := by
      simp [ES.ids, ES.eids, hms]
    have hqb : q ≠ b := fun e => H.qn (e ▸ hbi)
    have hnd := H.nd
    have hndb : b ∉ xs.map Msg.b ∧ (S.cap ≠ 0 → S.ent ≠ b) := by
      have := (List.nodup_cons.1 hnd).2
      rw [ES.ids, hms] at this
      obtain ⟨_, p2, p3⟩ := List.nodup_append.1 this
      refine ⟨by simpa using (List.nodup_cons.1 p2).1, fun h => p3 _ (by simp [ES.eids, h]) _ (by simp)⟩
    refine ⟨_, m', ExS.call_dst (fn := Gen.tg3__error_store_msg) ha rfl rfl
      (ExS.seq x3 (ExS.seq (ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip) x)), Or.inr ⟨b, 24 + u, ⟨b, u + bs.length + 1, cp⟩ :: xs, rfl, ?_, ?_, ?_, ht⟩⟩
    · refine ⟨by have := H.hd; rw [hms] at this; exact this.eqm (ho q hqb), H.err32, H.errs32, H.le, H.cap32, fun h => ?_, ⟨hb', hc.eqm fun x hx => ho _ fun e => hndb.1 (e ▸ List.mem_map_of_mem hx)⟩,
        by rw [hidn]; exact hnd, H.qm, by rw [hidn]; exact H.im, ?_⟩
      · obtain ⟨p1, ⟨blk, p2, p3⟩, p4⟩ := H.ent h
        have e := ho S.ent (hndb.2 h)
        exact ⟨p1, ⟨blk, e.trans p2, p3⟩, p4.eqm e⟩
      · exact AllocInv.other (y := b) H.inv ho ⟨_, e1⟩ (fun e => H.im (e ▸ hbi))
    · refine ⟨fun x _ _ h _ => ho x fun e => h (e ▸ hbi), fun x h g => absurd (hidn ▸ h) g, fun x h g => absurd (hidn ▸ h) g, fun o l _ h => h.eqm (ho q hqb),
        fun x hx => ?_, fun x hx o l h1 h2 h3 => ?_⟩
      · rw [hms] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, List.mem_cons_self .., rfl, by dsimp only; omega⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, rfl, Nat.le_refl _⟩
      · rw [hms] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hk o l h1 h2 h3
        · exact h3.eqm (ho _ fun e => hndb.1 (e ▸ List.mem_map_of_mem hx))
    · exact ⟨_, List.mem_cons_self .., rfl, by omega, by simp; omega⟩
  · -- a new block
    have hcond : EvE Gen.prog ⟨l3, m, false⟩ (.lor (.un .lnot ⟨32, true⟩ (.var 3)) (.bin .lt (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 3) 16)) (.load (.int ⟨64, false⟩) (.field (.var 3) 8))) (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))
        (boolVal true) := by
      cases hms : S.msgs with
      | nil => exact EvE.lor_true (evLnotNull (EvE.var (i := 3) (by simp [l3, Locals.upd, hms, hdp]))) (truthy_boolVal true)
      | cons x xs =>
        have hc := H.chain
        rw [hms] at hc
        obtain ⟨hb, _⟩ := hc
        have hv3 : l3 3 = some (.ptr x.b 0) := by simp [l3, Locals.upd, hms, hdp]
        obtain ⟨blk, e1, e2⟩ := hb.blk
        have hh : Room m x.b (24 + x.cap) := ⟨blk, e1, by rw [e2]; exact Nat.le_refl _⟩
        have g8 : EvE Gen.prog ⟨l3, m, false⟩ (.field (.var 3) 8) (.ptr x.b 8) := by
          have := raw_field (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3) (hh.le (n' := 0 + 8) (by omega)); simpa using this
        have g16 : EvE Gen.prog ⟨l3, m, false⟩ (.field (.var 3) 16) (.ptr x.b 16) := by
          have := raw_field (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3) (hh.le (n' := 0 + 16) (by omega)); simpa using this
        have r2 := hb.cap32
        have r1 := hb.le
        have hno : ¬ x.used + bs.length + 1 ≤ x.cap := fun h => hfit ⟨x, xs, hms, h⟩
        have hsub := evSubU64Le l3 m false x.cap x.used _ _ (ld_u64 g16 hb.cap (by omega)) (ld_u64 g8 hb.used (by omega)) r1
        have hlt := evLtU64 l3 m false (x.cap - x.used) (bs.length + 1) _ _ hsub (add1 rfl)
        exact EvE.lor_false (evLnotPtr (EvE.var (p := Gen.prog) (s := ⟨l3, m, false⟩) (i := 3) hv3)) (truthy_boolVal false) hlt
          (by simp [boolVal, truthy, show x.cap - x.used < bs.length + 1 by omega])
    let cp := newCap bs.length
    have hcp : bs.length + 1 ≤ cp ∧ cp < 4294967272 := by simp only [cp, newCap]; split <;> omega
    let l5 := l3.upd 5 (.int IntTy.u64 4096)
    let l5' := l3.upd 5 (.int IntTy.u64 cp)
    have x5 : ExS Gen.prog ⟨l3, m, false⟩ (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096)))) .normal ⟨l5, m, false⟩ := ExS.set (EvE.cast (EvE.const _) rfl)
    have x5' : ExS Gen.prog ⟨l5, m, false⟩ (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 5)) (.set 5 (.bin .add (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .skip)
        .normal ⟨l5', m, false⟩ := by
      have hc := evGtU64 l5 m false (bs.length + 1) 4096 _ _ (add1 rfl) (EvE.var (i := 5) rfl)
      by_cases h : bs.length + 1 > 4096
      · have hh : l5' = l5.upd 5 (.int IntTy.u64 (bs.length + 1)) := by simp only [l5', l5, cp, newCap, if_pos h, Locals.upd_upd_same]
        rw [hh]
        exact ExS.ite (bc := true) (by have := hc; rw [decide_eq_true h] at this; exact this) rfl (ExS.set (add1 rfl))
      · have hh : l5' = l5 := by simp only [l5', l5, cp, newCap, if_neg h]
        rw [hh]
        exact ExS.ite (bc := false) (by have := hc; rw [decide_eq_false h] at this; exact this) rfl ExS.skip
    have hsz := evAddU64 l5' m false 24 cp _ _ (EvE.const _) (EvE.var (i := 5) rfl) (by omega)
    rcases allocStep_cases H.inv (24 + cp) with ⟨hal, _⟩ | ⟨nb, m1, hal, hlt, hnm, hnone, hblk, hk, hI1, _⟩
    · have x6 := exs_alloc_dst (d := 6) hsz hal
      exact ⟨.null, m, ExS.call_dst (fn := Gen.tg3__error_store_msg) ha rfl rfl
        (ExS.seq x3 (ExS.seq_ret (ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.seq x5 (ExS.seq x5' (ExS.seq x6 (ExS.seq_ret
          (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) (truthy_boolVal true) (ExS.ret (EvE.const _)))))))))), Or.inl ⟨rfl, rfl, hal⟩⟩
    have x6 := exs_alloc_dst (d := 6) hsz hal
    let l6 := l5'.upd 6 (.ptr nb 0)
    have own : ∀ x ∈ q :: S.ids, ∃ blk, m x = some blk := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨b, h, _⟩ := hroom; exact ⟨b, h⟩
      · rcases List.mem_append.1 hx with hx | hx
        · unfold ES.eids at hx; split at hx
          · cases hx
          · rename_i h0; simp at hx; subst hx; obtain ⟨b, h, _⟩ := (H.ent h0).blk; exact ⟨b, h⟩
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have : ∀ l, Chain m l → y ∈ l → ∃ blk, m y.b = some blk := by
            intro l; induction l with
            | nil => intro _ h; cases h
            | cons z l ih => intro hc h; rcases List.mem_cons.1 h with rfl | h
                             · obtain ⟨b, h, _⟩ := hc.1.blk; exact ⟨b, h⟩
                             · exact ih hc.2 h
          exact this _ H.chain hy
    have hnn : ∀ x ∈ q :: S.ids, x ≠ nb := fun x hx e => by obtain ⟨b, h⟩ := own x hx; rw [e, hnone] at h; cases h
    have hqn : q ≠ nb := hnn q (by simp)
    have hsn : s ≠ nb := fun e => by obtain ⟨b, h, _⟩ := hs; rw [e, hnone] at h; cases h
    have hh1 : Room m1 nb (24 + cp) := ⟨_, hblk, by simp⟩
    have p6 : ∀ m, EvE Gen.prog ⟨l6, m, false⟩ (.var 6) (.ptr nb 0) := fun _ => EvE.var rfl
    obtain ⟨m2, x7, w7, a7⟩ := raw_ptr (d := 0 + 0) (vE := .var 3) (x := hdp S.msgs) (hh1.le (by omega)) (raw_field (p6 m1) (hh1.le (by omega))) (EvE.var rfl)
    have hh2 := w7.has hh1
    obtain ⟨m3, x8, w8, a8⟩ := raw_u64 (d := 0 + 8) (v := 0) (vE := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (hh2.le (by omega)) (raw_field (p6 m2) (hh2.le (by omega))) (EvE.cast (EvE.const _) rfl)
    have hh3 := w8.has hh2
    obtain ⟨m4, x9, w9, a9⟩ := raw_u64 (d := 0 + 16) (v := cp) (vE := .var 5) (hh3.le (by omega)) (raw_field (p6 m3) (hh3.le (by omega))) (EvE.var rfl)
    have W : Wr nb 0 24 m1 m4 := ((w7.mono (by omega) (by omega)).trans (w8.mono (by omega) (by omega))).trans (w9.mono (by omega) (by omega))
    have keep4 : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → m4 x = m x := fun x h g => (W.other x h).trans (hk x h g)
    have hr4 : Room m4 q (d + 32) := by obtain ⟨b, h, g⟩ := hroom; exact ⟨b, (keep4 q hqn H.qm).trans h, g⟩
    obtain ⟨m5, x10, w10, a10⟩ := raw_ptr (vE := .var 6) (x := .ptr nb 0) (hr4.le (by omega)) (f24 (lc := l6) rfl hr4) (p6 m4)
    have e5 : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → x ≠ q → m5 x = m x := fun x h g r => (w10.other x r).trans (keep4 x h g)
    have en : m5 nb = m4 nb := w10.other nb (Ne.symm hqn)
    have hbm : MB m5 ⟨nb, 0, cp⟩ (hdp S.msgs) := by
      refine ⟨?_, (w9.at (w8.at a7 (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)).eqm en, (w9.at a8 (by rw [encodeLE_length]; omega)).eqm en, a9.eqm en, by simp, hcp.2, hlt⟩
      obtain ⟨_, b, b', p1, p2, l, _⟩ := W
      rw [hblk] at p1; cases p1
      exact ⟨b', en.trans p2, by simpa using l⟩
    obtain ⟨lc', m', x, ho, hb', ht, _⟩ := store_tail (lc := l6.upd 3 (.ptr nb 0)) (u := 0) rfl rfl rfl hbm (by omega) (hs.eqm (e5 s hsn hsm hsq)) hsn
    rw [Nat.zero_add] at hb'
    have e' : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → x ≠ q → m' x = m x := fun x h g r => (ho x h).trans (e5 x h g r)
    have hidn : ({ S with msgs := ⟨nb, bs.length + 1, cp⟩ :: S.msgs } : ES).ids = S.eids ++ nb :: S.msgs.map Msg.b := rfl
    have hsub : ∀ x, x ∈ S.eids ++ nb :: S.msgs.map Msg.b ↔ x = nb ∨ x ∈ S.ids := by intro x; simp [ES.ids]; constructor <;> (rintro (h | h | h) <;> simp [h])
    have oid : ∀ x ∈ S.ids, m' x = m x := fun x hx => e' x (hnn x (by simp [hx])) (fun e => H.im (e ▸ hx)) (fun e => H.qn (e ▸ hx))
    have oq : ∀ {o l}, o + l.length ≤ d + 24 ∨ d + 32 ≤ o → At m q o l → At m' q o l := fun h g =>
      ((w10.at (g.eqm (keep4 q hqn H.qm)) (by omega))).eqm (ho q hqn)
    refine ⟨_, m', ExS.call_dst (fn := Gen.tg3__error_store_msg) ha rfl rfl
      (ExS.seq x3 (ExS.seq (ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.seq x5 (ExS.seq x5' (ExS.seq x6 (ExS.seq
          (ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x7 (ExS.seq x8 (ExS.seq x9 (ExS.seq x10 (ExS.set (p6 m5))))))))))) x)),
      Or.inr ⟨nb, 24 + 0, ⟨nb, bs.length + 1, cp⟩ :: S.msgs, rfl, ⟨?_, H.err32, H.errs32, H.le, H.cap32, fun h => ?_, ⟨hb', H.chain.eqm fun x hx => oid _ (by simp only [ES.ids, List.mem_append]; exact Or.inr (List.mem_map_of_mem hx))⟩, ?_, H.qm, ?_, ?_⟩, ⟨?_, ?_, ?_, fun o l h => oq (by omega), ?_, ?_⟩, ?_, ht⟩⟩
    · have h := H.hd
      exact ⟨oq (by rw [encodeLE_length]; omega) h.h0, oq (by rw [encodeLE_length]; omega) h.h8, oq (by rw [encodeLE_length]; omega) h.h12, oq (by rw [encodeLE_length]; omega) h.h16, oq (by rw [encodeLE_length]; omega) h.h20, a10.eqm (ho q hqn)⟩
    · obtain ⟨p1, ⟨blk, p2, p3⟩, p4⟩ := H.ent h
      have e := oid S.ent (by simp [ES.ids, ES.eids, h])
      exact ⟨p1, ⟨blk, e.trans p2, p3⟩, p4.eqm e⟩
    · rw [hidn]
      have : (q :: (S.eids ++ nb :: S.msgs.map Msg.b)).Perm (nb :: q :: S.ids) :=
        (List.Perm.cons q List.perm_middle).trans (List.Perm.swap ..)
      exact this.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => hnn nb h rfl, H.nd⟩)
    · rw [hidn, hsub]; rintro (h | h)
      · exact hnm h.symm
      · exact H.im h
    · have I4 := W.inv hnm hI1
      have I5 := w10.inv H.qm I4
      exact AllocInv.other (y := nb) I5 ho (by obtain ⟨b, h, _⟩ := hbm.blk; exact ⟨b, h⟩) hnm
    · intro x h1 h2 h3 h4
      rw [hidn, hsub] at h4
      exact e' x (fun e => h4 (Or.inl e)) h2 h1
    · intro x h g
      rw [hidn, hsub] at h
      rcases h with rfl | h
      · exact hnone
      · exact absurd h g
    · intro x h g; rw [hidn, hsub] at g; exact absurd (Or.inr h) g
    · exact fun x hx => ⟨x, List.mem_cons_of_mem _ hx, rfl, Nat.le_refl _⟩
    · exact fun x hx o l _ _ h => h.eqm (oid _ (by simp only [ES.ids, List.mem_append]; exact Or.inr (List.mem_map_of_mem hx)))
    · exact ⟨_, List.mem_cons_self .., rfl, by omega, by simp⟩

end GlTF.C.Proofs.ErrStack
