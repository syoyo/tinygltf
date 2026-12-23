/-
  T6: the set-up steps of a parse. They run before the arena and the parse
  context exist, so they are stated on plain memory: which bytes a step may
  change (`Wr`) and which bytes are known afterwards (`At`).
-/
import GlTF.C.Proofs.T5Model

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q d n k v : Nat} {lc : Locals} {args : List Expr}

/-- From `m` to `m'` only the bytes `[d, d + n)` of block `q` may change. -/
structure Wr (q d n : Nat) (m m' : Mem) : Prop where
  other : ∀ x, x ≠ q → m' x = m x
  same : ∃ b b', m q = some b ∧ m' q = some b' ∧ b'.length = b.length ∧
    ∀ i, i < d ∨ d + n ≤ i → b'[i]? = b[i]?

theorem Wr.refl {b : Block} (h : m q = some b) : Wr q d n m m := ⟨fun _ _ => rfl, b, b, h, h, rfl, fun _ _ => rfl⟩

theorem Wr.trans (h1 : Wr q d n m m1) (h2 : Wr q d n m1 m2) : Wr q d n m m2 := by
  obtain ⟨a1, b, b1, e1, e2, l1, s1⟩ := h1
  obtain ⟨a2, b1', b2, e3, e4, l2, s2⟩ := h2
  rw [e2] at e3; cases e3
  exact ⟨fun x hx => (a2 x hx).trans (a1 x hx), b, b2, e1, e4, l2.trans l1, fun i hi => (s2 i hi).trans (s1 i hi)⟩

theorem Wr.mono {d' n' : Nat} (h : Wr q d n m m') (h1 : d' ≤ d) (h2 : d + n ≤ d' + n') : Wr q d' n' m m' := by
  obtain ⟨a, b, b', e1, e2, l, s⟩ := h
  exact ⟨a, b, b', e1, e2, l, fun i hi => s i (by omega)⟩

theorem Wr.at {x o : Nat} {bs : Bytes} (h : Wr q d n m m') (ha : At m x o bs)
    (hd : x ≠ q ∨ o + bs.length ≤ d ∨ d + n ≤ o) : At m' x o bs := by
  obtain ⟨blk, hm, hl, ht⟩ := ha
  by_cases hx : x = q
  · subst hx
    obtain ⟨_, b, b', e1, e2, l, s⟩ := h
    rw [e1] at hm; cases hm
    exact ⟨b', e2, by omega, by rw [take_drop_congr fun i h1 h2 => s i (by omega)]; exact ht⟩
  · exact ⟨blk, (h.other x hx).trans hm, hl, ht⟩

theorem Wr.inv (h : Wr q d n m m') (hq : q ≠ allocMetaBlockId) (hI : AllocInv m) : AllocInv m' := by
  obtain ⟨nx, rm, h1, h2, h3⟩ := hI
  refine ⟨nx, rm, by rw [meta_of_eq (h.other _ (Ne.symm hq))]; exact h1, h2, fun k hk hkm => ?_⟩
  have : k ≠ q := by
    rintro rfl
    obtain ⟨_, b, _, e, _⟩ := h
    rw [h3 k hk hkm] at e; cases e
  rw [h.other k this]; exact h3 k hk hkm

/-- Block `q` has at least `n` bytes. -/
def Room (m : Mem) (q n : Nat) : Prop := ∃ b : Block, m q = some b ∧ n ≤ b.length

theorem Wr.has {x l : Nat} (h : Wr q d n m m') (ha : Room m x l) : Room m' x l := by
  obtain ⟨b0, h1, h2⟩ := ha
  by_cases hx : x = q
  · subst hx
    obtain ⟨_, b, b', e1, e2, l, _⟩ := h
    rw [e1] at h1; cases h1; exact ⟨b', e2, by omega⟩
  · exact ⟨b0, (h.other x hx).trans h1, h2⟩

theorem wr_splice {b : Block} {bs : Bytes} (hb : m q = some b) (hl : d + bs.length ≤ b.length) :
    Wr q d bs.length m (m.upd q (splice b d bs)) ∧ At (m.upd q (splice b d bs)) q d bs := by
  refine ⟨⟨fun x hx => by simp [Mem.upd, hx], b, _, hb, by simp [Mem.upd], splice_length _ _ _ hl, fun i hi => ?_⟩, at_splice hl⟩
  rw [splice_getElem? _ _ _ hl]
  split
  · rfl
  · rw [if_neg (by omega)]

/-- A store of a scalar or pointer whose bytes are `encodeLE k v`. -/
theorem raw_store {ty : Ty} {pE vE : Expr} {x : Val} (hh : Room m q (d + k))
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q d)) (hv : EvE Gen.prog ⟨lc, m, false⟩ vE x)
    (hst : ∀ blk, m q = some blk → d + k ≤ blk.length → store m ty (.ptr q d) x = .ok (m.upd q (splice blk d (encodeLE k v)))) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store ty pE vE) .normal ⟨lc, m', false⟩ ∧ Wr q d k m m' ∧ At m' q d (encodeLE k v) := by
  obtain ⟨b, hb, hl⟩ := hh
  obtain ⟨h1, h2⟩ := wr_splice (bs := encodeLE k v) hb (by rw [encodeLE_length]; exact hl)
  rw [encodeLE_length] at h1
  exact ⟨_, ExS.store hp hv rfl (hst b hb hl), h1, h2⟩

theorem raw_u64 {pE vE : Expr} (hh : Room m q (d + 8)) (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q d))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.u64 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) pE vE) .normal ⟨lc, m', false⟩ ∧ Wr q d 8 m m' ∧ At m' q d (encodeLE 8 v) :=
  raw_store hh hp hv fun _ h1 h2 => store_u64_fld h1 h2 v

theorem raw_i32 {pE vE : Expr} (hh : Room m q (d + 4)) (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q d))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.i32 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i32) pE vE) .normal ⟨lc, m', false⟩ ∧ Wr q d 4 m m' ∧ At m' q d (encodeLE 4 v) :=
  raw_store hh hp hv fun blk h1 h2 => store_int m q d blk h1 IntTy.i32 v h2

theorem raw_u32 {pE vE : Expr} (hh : Room m q (d + 4)) (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q d))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.u32 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u32) pE vE) .normal ⟨lc, m', false⟩ ∧ Wr q d 4 m m' ∧ At m' q d (encodeLE 4 v) :=
  raw_store hh hp hv fun blk h1 h2 => store_int m q d blk h1 IntTy.u32 v h2

theorem raw_ptr {pE vE : Expr} {x : Val} (hh : Room m q (d + 8)) (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q d))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE x) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store .ptr pE vE) .normal ⟨lc, m', false⟩ ∧ Wr q d 8 m m' ∧ At m' q d (encodeLE 8 (ptrPack x)) :=
  raw_store hh hp hv fun _ h1 h2 => store_ptr_fld h1 h2 x

theorem raw_field {e : Expr} {o a : Nat} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q o)) (hh : Room m q (o + a)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field e a) (.ptr q (o + a)) := by
  obtain ⟨b, hb, hl⟩ := hh
  exact evFieldShift he hb hl

theorem ld_u64 {e : Expr} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q d)) (h : At m q d (encodeLE 8 v)) (hv : v < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) e) (.int IntTy.u64 v) := by
  obtain ⟨b, hb, _⟩ := id h
  exact evLoadFld he hb (h.fld hb hv)

theorem ld_ptr {e : Expr} {b o : Nat} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q d)) (h : At m q d (encodeLE 8 (ptrPack (.ptr b o))))
    (hb : b < 4294967295) (ho : o < 4294967296) : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr e) (.ptr b o) := by
  obtain ⟨blk, hm, _⟩ := id h
  exact evLoadFldPtr' he hm (h.fld hm (ptrPack_lt2 hb ho)) (by omega) ho

theorem ld_null {e : Expr} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q d)) (h : At m q d (encodeLE 8 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr e) .null := by
  obtain ⟨blk, hm, _⟩ := id h
  exact evLoadFldPtr (x := none) he hm (h.fld hm (by decide)) (by simp)

theorem ld_int {e : Expr} (t : IntTy) (ht : t.width / 8 = 4) (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q d)) (h : At m q d (encodeLE 4 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int t) e) (.int t v) := by
  obtain ⟨b, hb, _⟩ := id h
  have hf := h.fld32 hb hv
  exact evLoadIntAt lc m false e q d b t 4 v he ht hb hf.1 (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hv) hf.2.1

/-- `memcpy` between different blocks. -/
theorem raw_memcpy {de se : Expr} {s so : Nat} {bs : Bytes} (hd : EvE Gen.prog ⟨lc, m, false⟩ de (.ptr q d))
    (hs : EvE Gen.prog ⟨lc, m, false⟩ se (.ptr s so)) (hsrc : At m s so bs) (hne : q ≠ s) (hh : Room m q (d + bs.length)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.memcpy de se (.const (.int IntTy.u64 bs.length))) .normal ⟨lc, m', false⟩ ∧
      Wr q d bs.length m m' ∧ At m' q d bs := by
  obtain ⟨b, hb, hl⟩ := hh
  obtain ⟨sb, h1, h2, h3⟩ := hsrc
  obtain ⟨g1, g2⟩ := wr_splice hb hl
  refine ⟨_, ExS.memcpy hd hs (EvE.const _) rfl ?_, g1, g2⟩
  simp only [memcpyMem, hne, false_and, if_false, readBytes, h1, h2, if_true, h3]
  exact writeBytes_eq m q d b hb bs hl

/-- `tg3__zero` on plain memory. -/
theorem zero_raw {qo : Nat} (hh : Room m q (qo + n)) (hn : n < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo, .int IntTy.u64 n]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 141 args) .normal ⟨lc, m', false⟩ ∧ Wr q qo n m m' ∧ World.Zs q qo n m' := by
  let l1 := ((frameLocals [0, 1] [.ptr q qo, .int IntTy.u64 n]).upd 2 (.ptr q qo)).upd 3 (.int IntTy.u64 0)
  suffices H : ∀ r i (lc : Locals) (m1 : Mem), n - i = r → i ≤ n → lc 1 = some (.int IntTy.u64 n) → lc 2 = some (.ptr q qo) →
      lc 3 = some (.int IntTy.u64 i) → Wr q qo n m m1 → World.Zs q qo i m1 →
      ∃ lc' m', ExS Gen.prog ⟨lc, m1, false⟩ (World.forS 3 1 (.store (.int ⟨8, false⟩) (.index (.var 2) (.var 3) 1)
        (.cast ⟨8, false⟩ (.const (.int IntTy.i32 0))))) .normal ⟨lc', m', false⟩ ∧ Wr q qo n m m' ∧ World.Zs q qo n m' by
    obtain ⟨b, hb, hl⟩ := id hh
    obtain ⟨lc', m', hx, hw, hz⟩ := H n 0 l1 m (by omega) (by omega) rfl rfl rfl (Wr.refl hb)
      ⟨b, hb, by omega, fun i h1 h2 => by omega⟩
    exact ⟨m', ExS.call_any (fn := Gen.tg3__zero) ha rfl rfl
      (ExS.seq (ExS.set (EvE.var rfl)) (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) hx) : ExS _ _ _ .normal ⟨lc', m', false⟩) (Or.inl rfl), hw, hz⟩
  intro r
  induction r with
  | zero =>
    intro i lc m1 hr hi h1 h2 h3 hw hz
    obtain rfl : i = n := by omega
    have hc := evLtU64 lc m1 false i i _ _ (EvE.var h3) (EvE.var h1)
    exact ⟨lc, m1, ExS.loop_brk (ExS.ite (bc := false) (by simpa using hc) rfl ExS.brk), hw, hz⟩
  | succ r ih =>
    intro i lc m1 hr hi h1 h2 h3 hw hz
    have hlt : i < n := by omega
    have hc := evLtU64 lc m1 false i n _ _ (EvE.var h3) (EvE.var h1)
    have hh1 := hw.has hh
    obtain ⟨b1, hb1, hl1⟩ := id hh1
    obtain ⟨m2, hx, w2, a2⟩ := raw_store (k := 1) (v := 0) (x := .int ⟨8, false⟩ 0) (ty := .int ⟨8, false⟩) (lc := lc)
      (pE := .index (.var 2) (.var 3) 1) (vE := .cast ⟨8, false⟩ (.const (.int IntTy.i32 0)))
      (show Room m1 q (qo + i + 1) from ⟨b1, hb1, by omega⟩)
      (EvE.index (EvE.var h2) (EvE.var h3) (by simp [IntTy.u64, ptrAddN, hb1]; omega))
      (EvE.cast (EvE.const _) rfl) (fun blk e1 e2 => store_int m1 q _ blk e1 ⟨8, false⟩ 0 e2)
    have hz2 : World.Zs q qo (i + 1) m2 := by
      obtain ⟨_, b, b', e1, e2, l, s⟩ := w2
      obtain ⟨b0, z1, z2, z3⟩ := hz
      rw [e1] at z1; cases z1
      rw [e1] at hb1; cases hb1
      refine ⟨b', e2, by omega, fun j g1 g2 => ?_⟩
      by_cases hj : j < qo + i
      · rw [s j (Or.inl hj)]; exact z3 j g1 hj
      · obtain rfl : j = qo + i := by omega
        have := congrArg (·[0]?) (a2.get e2).2
        simpa [encodeLE] using this
    obtain ⟨lc', m', hy, g⟩ := ih (i + 1) (lc.upd 3 (.int IntTy.u64 (i + 1))) m2 (by omega) (by omega) h1 h2 rfl
      (hw.trans (w2.mono (by omega) (by omega))) hz2
    exact ⟨lc', m', ExS.loop_next (ExS.ite (bc := true) (by simpa [hlt] using hc) rfl hx) (Or.inl rfl)
      (ExS.set (evIncU64Var lc m2 false 3 i (by omega) h3)) hy, g⟩

theorem World.Zs.wr {x o l : Nat} (h : Wr q d n m m') (hz : World.Zs x o l m) (hd : x ≠ q ∨ o + l ≤ d ∨ d + n ≤ o) : World.Zs x o l m' := by
  obtain ⟨b0, h1, h2, h3⟩ := hz
  by_cases hx : x = q
  · subst hx
    obtain ⟨_, b, b', e1, e2, l, s⟩ := h
    rw [e1] at h1; cases h1
    exact ⟨b', e2, by omega, fun i g1 g2 => (s i (by omega)).trans (h3 i g1 g2)⟩
  · exact ⟨b0, (h.other x hx).trans h1, h2, h3⟩

theorem World.Zs.sub {x o l o' l' : Nat} (h : World.Zs x o l m) (h1 : o ≤ o') (h2 : o' + l' ≤ o + l) : World.Zs x o' l' m := by
  obtain ⟨b, g1, g2, g3⟩ := h
  exact ⟨b, g1, by omega, fun i a b => g3 i (by omega) (by omega)⟩

theorem World.Zs.has {x o l : Nat} (h : World.Zs x o l m) : Room m x (o + l) := by obtain ⟨b, g1, g2, _⟩ := h; exact ⟨b, g1, g2⟩

/-- `tg3__model_init` on plain memory. -/
theorem model_init_raw {qo : Nat} (hh : Room m q (qo + 536)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 142 args) .normal ⟨lc, m', false⟩ ∧ Wr q qo 536 m m' ∧ World.ModelInit 0 q qo m' := by
  obtain ⟨m1, x1, w1, z⟩ := zero_raw (lc := frameLocals [0] [.ptr q qo]) (args := [.var 0, .const (.int IntTy.u64 536)]) hh (by omega)
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have h1 := w1.has hh
  have h1' : Room m1 q (qo + 292) := by obtain ⟨b, g1, g2⟩ := h1; exact ⟨b, g1, by omega⟩
  have h1'' : Room m1 q (qo + 292 + 4) := by obtain ⟨b, g1, g2⟩ := h1; exact ⟨b, g1, by omega⟩
  obtain ⟨m2, x2, w2, a2⟩ := raw_i32 (lc := frameLocals [0] [.ptr q qo]) (vE := .un .neg IntTy.i32 (.const (.int IntTy.i32 1))) (v := wrap32 (-1))
    h1'' (raw_field (EvE.var (i := 0) rfl) h1') (EvE.un (EvE.const _) rfl)
  refine ⟨m2, ExS.call_any (fn := Gen.tg3__model_init) ha rfl rfl (ExS.seq x1 x2) (Or.inl rfl), w1.trans (w2.mono (by omega) (by omega)), ?_, ?_, a2, ?_⟩
  · exact ((z.sub (o' := qo + 0) (l' := 8) (by omega) (by omega)).wr w2 (by omega)).at (Nat.le_refl _) (Nat.le_refl _)
  · exact (z.sub (by omega) (by omega)).wr w2 (by omega)
  · exact (z.sub (by omega) (by omega)).wr w2 (by omega)

/-! ### Parse options -/

/-- The parse options that the verified core reads. -/
structure POpts where
  req : Nat
  strict : Nat
  budget : Nat
  maxSingle : Nat
  blockSize : Nat
  f32 : Bool
  indices : Nat
  ranges : Nat
  /-- `fs.read_file`, `fs.free_file` and `stream`, as stored; 0 is null. -/
  read : Nat
  free : Nat
  stream : Nat
  /-- `borrow_input_buffers` -/
  borrow : Nat

/-- The 232 bytes of a `tg3_parse_options` without `store_original_json`. -/
structure OptB (ob : Bytes) (P : POpts) : Prop where
  len : ob.length = 232
  req : Fld32 ob 0 P.req
  strict : Fld32 ob 4 P.strict
  budget : Fld ob 8 P.budget
  maxSingle : Fld ob 16 P.maxSingle
  blockSize : Fld32 ob 24 P.blockSize
  read : Fld ob 72 P.read
  free : Fld ob 80 P.free
  stream : Fld ob 168 P.stream
  maxSize : ∃ v, Fld ob 224 v
  noOrig : Fld32 ob 200 0
  skip : ∃ v, Fld32 ob 204 v
  borrow : Fld32 ob 208 P.borrow
  f32 : Fld32 ob 212 (if P.f32 then 1 else 0)
  indices : Fld32 ob 216 P.indices
  ranges : Fld32 ob 220 P.ranges

/-- `tg3_parse_options_init`: the options used for `options == NULL`. -/
def POpts.default : POpts := ⟨1, 0, 1073741824, 0, 262144, false, 1, 1, 0, 0, 0, 0⟩

theorem At.sub8 {o a : Nat} {bs : Bytes} (h : At m q o bs) (hf : Fld bs a v) : At m q (o + a) (encodeLE 8 v) := by
  obtain ⟨b, h1, h2, h3⟩ := h
  have := hf.1
  refine ⟨b, h1, by simp; omega, ?_⟩
  rw [encodeLE_length, ← hf.2.1, ← h3, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem At.sub4 {o a : Nat} {bs : Bytes} (h : At m q o bs) (hf : Fld32 bs a v) : At m q (o + a) (encodeLE 4 v) := by
  obtain ⟨b, h1, h2, h3⟩ := h
  have := hf.1
  refine ⟨b, h1, by simp; omega, ?_⟩
  rw [encodeLE_length, ← hf.2.1, ← h3, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem At.of8 {o a : Nat} {bs : Bytes} (h : At m q o bs) (ha : At m q (o + a) (encodeLE 8 v)) (hl : a + 8 ≤ bs.length) (hv : v < 18446744073709551616) :
    Fld bs a v := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨hl, ?_, hv⟩
  have := (ha.get h1).2
  rw [encodeLE_length] at this
  rw [← this, ← h3, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem At.of4 {o a : Nat} {bs : Bytes} (h : At m q o bs) (ha : At m q (o + a) (encodeLE 4 v)) (hl : a + 4 ≤ bs.length) (hv : v < 4294967296) :
    Fld32 bs a v := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨hl, ?_, hv⟩
  have := (ha.get h1).2
  rw [encodeLE_length] at this
  rw [← this, ← h3, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem Room.at {o : Nat} (h : Room m q (o + n)) : ∃ bs : Bytes, bs.length = n ∧ At m q o bs := by
  obtain ⟨b, h1, h2⟩ := h
  have hl : ((b.drop o).take n).length = n := by simp; omega
  exact ⟨(b.drop o).take n, hl, b, h1, by omega, by rw [hl]⟩

theorem Room.le {n' : Nat} (h : Room m q n) (hl : n' ≤ n) : Room m q n' := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, h1, by omega⟩

theorem options_init_raw {qo : Nat} (hh : Room m q (qo + 232)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo]) :
    ∃ m' ob, ExS Gen.prog ⟨lc, m, false⟩ (.call none 208 args) .normal ⟨lc, m', false⟩ ∧ Wr q qo 232 m m' ∧ At m' q qo ob ∧ OptB ob .default := by
  let fl := frameLocals [0] [.ptr q qo]
  have p0 : ∀ m, EvE Gen.prog ⟨fl, m, false⟩ (.var 0) (.ptr q qo) := fun _ => EvE.var rfl
  obtain ⟨m1, x1, w1, z⟩ := zero_raw (lc := fl) (args := [.var 0, .const (.int IntTy.u64 232)]) hh (by omega)
    (EvArgs.cons (p0 _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have h1 := w1.has hh
  obtain ⟨m2, x2, w2, a2⟩ := raw_u32 (d := qo + 0) (h1.le (by omega)) (raw_field (p0 _) (h1.le (by omega)))
    (EvE.cast (EvE.const (.int IntTy.i32 1)) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 1) from rfl))
  have h2 := w2.has h1
  obtain ⟨m3, x3, w3, a3⟩ := raw_u32 (d := qo + 4) (h2.le (by omega)) (raw_field (p0 _) (h2.le (by omega)))
    (EvE.cast (EvE.const (.int IntTy.i32 0)) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 0) from rfl))
  have h3 := w3.has h2
  obtain ⟨m4, x4, w4, a4⟩ := raw_u64 (d := qo + 8 + 0) (h3.le (by omega)) (raw_field (raw_field (p0 _) (h3.le (by omega))) (h3.le (by omega)))
    (EvE.cast (EvE.bin (EvE.const (.int IntTy.u64 1)) (EvE.const (.int IntTy.i32 30)) (show evalBin .shl (some IntTy.u64) _ _ = .ok (.int IntTy.u64 1073741824) from rfl))
      (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 1073741824) from rfl))
  have h4 := w4.has h3
  obtain ⟨m5, x5, w5, a5⟩ := raw_u32 (d := qo + 8 + 16) (h4.le (by omega)) (raw_field (raw_field (p0 _) (h4.le (by omega))) (h4.le (by omega)))
    (EvE.bin (EvE.const (.int IntTy.u32 256)) (EvE.const (.int IntTy.u32 1024)) (show evalBin .mul (some IntTy.u32) _ _ = .ok (.int IntTy.u32 262144) from rfl))
  have h5 := w5.has h4
  obtain ⟨m6, x6, w6, a6⟩ := raw_u64 (d := qo + 224) (h5.le (by omega)) (raw_field (p0 _) (h5.le (by omega)))
    (EvE.cast (EvE.const (.int IntTy.i32 0)) (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 0) from rfl))
  have h6 := w6.has h5
  obtain ⟨m7, x7, w7, a7⟩ := raw_i32 (d := qo + 216) (h6.le (by omega)) (raw_field (p0 _) (h6.le (by omega))) (EvE.const (.int IntTy.i32 1))
  have h7 := w7.has h6
  obtain ⟨m8, x8, w8, a8⟩ := raw_i32 (d := qo + 220) (h7.le (by omega)) (raw_field (p0 _) (h7.le (by omega))) (EvE.const (.int IntTy.i32 1))
  have h8 := w8.has h7
  obtain ⟨ob, hl, hob⟩ := h8.at
  have z8 : ∀ a k, a + k ≤ 232 → (28 ≤ a ∧ a + k ≤ 216 ∨ 16 ≤ a ∧ a + k ≤ 24) → At m8 q (qo + a) (encodeLE k 0) := fun a k g1 g2 =>
    ((((((((z.sub (o' := qo + a) (l' := k) (by omega) (by omega)).wr w2 (by omega)).wr w3 (by omega)).wr w4 (by omega)).wr w5 (by omega)).wr w6 (by omega)).wr w7
      (by omega)).wr w8 (by omega)).at (Nat.le_refl _) (Nat.le_refl _)
  have e8 : ∀ {a k v}, At m3 q (qo + a) (encodeLE k v) → a + k ≤ 8 → At m8 q (qo + a) (encodeLE k v) := fun h g =>
    w8.at (w7.at (w6.at (w5.at (w4.at h (by simp; omega)) (by simp; omega)) (by simp; omega)) (by simp; omega)) (by simp; omega)
  refine ⟨m8, ob, ExS.call_any (fn := Gen.tg3_parse_options_init) ha rfl rfl (ExS.seq (ExS.ite (bc := false) (evLnotPtr (p0 _)) (truthy_boolVal false) ExS.skip)
      (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq x6 (ExS.seq x7 x8)))))))) (Or.inl rfl),
    w1.trans ((w2.mono (by omega) (by omega)).trans ((w3.mono (by omega) (by omega)).trans ((w4.mono (by omega) (by omega)).trans ((w5.mono (by omega) (by omega)).trans
      ((w6.mono (by omega) (by omega)).trans ((w7.mono (by omega) (by omega)).trans (w8.mono (by omega) (by omega)))))))), hob, ?_⟩
  exact {
    len := hl
    req := hob.of4 (e8 (w3.at a2 (by simp)) (by omega)) (by omega) (by decide)
    strict := hob.of4 (e8 a3 (by omega)) (by omega) (by decide)
    budget := hob.of8 (a := 8) (w8.at (w7.at (w6.at (w5.at a4 (by simp)) (by simp)) (by simp)) (by simp)) (by omega) (by decide)
    maxSingle := hob.of8 (z8 16 8 (by omega) (by omega)) (by omega) (by decide)
    blockSize := hob.of4 (a := 24) (w8.at (w7.at (w6.at a5 (by simp)) (by simp)) (by simp)) (by omega) (by decide)
    read := hob.of8 (z8 72 8 (by omega) (by omega)) (by omega) (by decide)
    free := hob.of8 (z8 80 8 (by omega) (by omega)) (by omega) (by decide)
    maxSize := ⟨0, hob.of8 (a := 224) (w8.at (w7.at a6 (by simp)) (by simp)) (by omega) (by decide)⟩
    stream := hob.of8 (z8 168 8 (by omega) (by omega)) (by omega) (by decide)
    noOrig := hob.of4 (z8 200 4 (by omega) (by omega)) (by omega) (by decide)
    skip := ⟨0, hob.of4 (z8 204 4 (by omega) (by omega)) (by omega) (by decide)⟩
    borrow := hob.of4 (z8 208 4 (by omega) (by omega)) (by omega) (by decide)
    f32 := hob.of4 (z8 212 4 (by omega) (by omega)) (by omega) (by decide)
    indices := hob.of4 (w8.at a7 (by simp)) (by omega) (by decide)
    ranges := hob.of4 a8 (by omega) (by decide) }

/-- `tg3__json_parse_options_from_tg3` -/
theorem json_options_raw {qo b o : Nat} {ob : Bytes} {P : POpts} (hh : Room m q (qo + 40)) (hob : At m b o ob) (hP : OptB ob P) (hne : b ≠ q ∨ o + 232 ≤ qo ∨ qo + 40 ≤ o)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr b o, .ptr q qo]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 210 args) .normal ⟨lc, m', false⟩ ∧ Wr q qo 40 m m' ∧
      At m' q qo (encodeLE 8 512) ∧ At m' q (qo + 8) (encodeLE 8 P.budget) ∧ At m' q (qo + 16) (encodeLE 8 P.maxSingle) ∧
      At m' q (qo + 24) (encodeLE 8 67108864) ∧ At m' q (qo + 32) (encodeLE 4 (if P.f32 then 1 else 0)) := by
  let fl := frameLocals [0, 1] [.ptr b o, .ptr q qo]
  have p0 : ∀ m, EvE Gen.prog ⟨fl, m, false⟩ (.var 0) (.ptr b o) := fun _ => EvE.var rfl
  have p1 : ∀ m, EvE Gen.prog ⟨fl, m, false⟩ (.var 1) (.ptr q qo) := fun _ => EvE.var rfl
  have hbl := hP.len
  have keep : ∀ {m m' d n}, Wr q d n m m' → qo ≤ d → d + n ≤ qo + 40 → At m b o ob → At m' b o ob := fun w g1 g2 h => w.at h (by omega)
  have hasb : ∀ {m}, At m b o ob → Room m b (o + 232) := fun h => by obtain ⟨x, h1, h2, _⟩ := h; exact ⟨x, h1, by omega⟩
  obtain ⟨m1, x1, w1, _⟩ := zero_raw (lc := fl) (args := [.var 1, .const (.int IntTy.u64 40)]) hh (by omega)
    (EvArgs.cons (p1 _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have h1 := w1.has hh
  have o1 := keep w1 (by omega) (by omega) hob
  obtain ⟨m2, x2, w2, a2⟩ := raw_u64 (d := qo + 0) (h1.le (by omega)) (raw_field (p1 _) (h1.le (by omega)))
    (EvE.cast (EvE.const (.int IntTy.i32 512)) (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 512) from rfl))
  have h2 := w2.has h1
  have o2 := keep w2 (by omega) (by omega) o1
  have f8 : ∀ {m} (a : Nat), a ≤ 212 → At m b o ob → EvE Gen.prog ⟨fl, m, false⟩ (.field (.field (.var 0) 8) a) (.ptr b (o + 8 + a)) := fun a g h =>
    raw_field (raw_field (p0 _) ((hasb h).le (by omega))) ((hasb h).le (by omega))
  obtain ⟨m3, x3, w3, a3⟩ := raw_u64 (d := qo + 8) (v := P.budget) (h2.le (by omega)) (raw_field (p1 _) (h2.le (by omega)))
    (EvE.cond (bc := true) (b := .cast IntTy.u64 (.const (.int IntTy.i32 0))) (p0 _) rfl (ld_u64 (f8 0 (by omega) o2) (o2.sub8 hP.budget) hP.budget.2.2))
  have h3 := w3.has h2
  have o3 := keep w3 (by omega) (by omega) o2
  obtain ⟨m4, x4, w4, a4⟩ := raw_u64 (d := qo + 16) (v := P.maxSingle) (h3.le (by omega)) (raw_field (p1 _) (h3.le (by omega)))
    (EvE.cond (bc := true) (b := .cast IntTy.u64 (.const (.int IntTy.i32 0))) (p0 _) rfl (ld_u64 (f8 8 (by omega) o3) (by
      have := o3.sub8 hP.maxSingle; rwa [show o + 16 = o + 8 + 8 by omega] at this) hP.maxSingle.2.2))
  have h4 := w4.has h3
  have o4 := keep w4 (by omega) (by omega) o3
  obtain ⟨m5, x5, w5, a5⟩ := raw_u64 (d := qo + 24) (h4.le (by omega)) (raw_field (p1 _) (h4.le (by omega)))
    (EvE.cast (EvE.bin (EvE.bin (EvE.const (.int IntTy.i32 64)) (EvE.const (.int IntTy.i32 1024)) (show evalBin .mul (some IntTy.i32) _ _ = .ok (.int IntTy.i32 65536) from rfl))
      (EvE.const (.int IntTy.i32 1024)) (show evalBin .mul (some IntTy.i32) _ _ = .ok (.int IntTy.i32 67108864) from rfl))
      (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 67108864) from rfl))
  have h5 := w5.has h4
  have o5 := keep w5 (by omega) (by omega) o4
  obtain ⟨m6, x6, w6, a6⟩ := raw_i32 (d := qo + 32) (v := if P.f32 then 1 else 0) (h5.le (by omega)) (raw_field (p1 _) (h5.le (by omega)))
    (EvE.cond (bc := true) (b := .const (.int IntTy.i32 0)) (p0 _) rfl (ld_int IntTy.i32 rfl (raw_field (p0 _) ((hasb o5).le (by omega))) (o5.sub4 hP.f32) hP.f32.2.2))
  refine ⟨m6, ExS.call_any (fn := Gen.tg3__json_parse_options_from_tg3) ha rfl rfl (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 x6))))) (Or.inl rfl),
    w1.trans ((w2.mono (by omega) (by omega)).trans ((w3.mono (by omega) (by omega)).trans ((w4.mono (by omega) (by omega)).trans ((w5.mono (by omega) (by omega)).trans
      (w6.mono (by omega) (by omega)))))), ?_, ?_, ?_, ?_, a6⟩
  · exact w6.at (w5.at (w4.at (w3.at a2 (by simp)) (by simp)) (by simp)) (by simp)
  · exact w6.at (w5.at (w4.at a3 (by simp)) (by simp)) (by simp)
  · exact w6.at (w5.at a4 (by simp)) (by simp)
  · exact w6.at a5 (by simp)

/-! ### The arena -/

theorem ArenaAt.inv {ap : Nat} {A : Arena} (h : ArenaAt m ap A) : AllocInv m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hal, hfr, hnx, _⟩ := h
  exact ⟨_, _, hal, hnx, hfr⟩

/-- An arena without blocks only depends on its own struct and on the
    allocator bookkeeping. -/
theorem arena_init_move {ap bud maxs bsz n r : Nat} (h : ArenaAt m ap (Arena.init bud maxs bsz n r)) (hb : m' ap = m ap) (hI : AllocInv m') :
    ∃ n' r', ArenaAt m' ap (Arena.init bud maxs bsz n' r') := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := h
  obtain ⟨n', r', g1, g2, g3⟩ := hI
  exact ⟨n', r', ab, hb.trans hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, fun i hi => absurd hi (Nat.not_lt_zero _), hnd,
    fun b hb => absurd hb List.not_mem_nil, g1, g3, g2, htot, hle⟩

/-- `tg3__arena_create`: null and nothing allocated, or a new empty arena. -/
theorem arena_create_raw {c co a ao bud maxs bsz i : Nat} {ab : Bytes} (hI : AllocInv m)
    (h1 : At m c co (encodeLE 8 bud)) (h2 : At m c (co + 8) (encodeLE 8 maxs)) (h3 : At m c (co + 16) (encodeLE 4 bsz))
    (hb1 : bud < 18446744073709551616) (hb2 : maxs < 18446744073709551616) (hb3 : bsz < 4294967296)
    (hal : At m a ao ab) (habl : ab.length = 32) (hcm : c ≠ allocMetaBlockId) (ham : a ≠ allocMetaBlockId)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr c co, .ptr a ao]) :
    ∃ v m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 209 args) .normal ⟨lc.upd i v, m', false⟩ ∧
      ((v = .null ∧ m' = m) ∨ ∃ ap n r, v = .ptr ap 0 ∧ ap < 4294967295 ∧ ap ≠ allocMetaBlockId ∧ m ap = none ∧
        ArenaAt m' ap (Arena.init bud maxs bsz n r) ∧ ∀ x, x ≠ ap → x ≠ allocMetaBlockId → m' x = m x) := by
  let fl := frameLocals [0, 1] [.ptr c co, .ptr a ao]
  rcases allocStep_cases hI 80 with ⟨hs, _⟩ | ⟨ap, m1, hs, hlt, hapm, hnone, hap, hk, hI1, _⟩
  · have x := exs_alloc_dst (d := 2) (EvE.const (p := Gen.prog) (s := ⟨fl, m, false⟩) (.int IntTy.u64 80)) hs
    exact ⟨.null, m, ExS.call_dst (fn := Gen.tg3__arena_create) ha rfl rfl
      (ExS.seq x (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) (truthy_boolVal true) (ExS.ret (EvE.const _))))), Or.inl ⟨rfl, rfl⟩⟩
  · have x := exs_alloc_dst (d := 2) (EvE.const (p := Gen.prog) (s := ⟨fl, m, false⟩) (.int IntTy.u64 80)) hs
    let l2 := fl.upd 2 (.ptr ap 0)
    have hne : ∀ {x o bs}, At m x o bs → x ≠ ap := fun h e => by obtain ⟨_, g, _⟩ := h; rw [e, hnone] at g; cases g
    have mv : ∀ {x o bs}, x ≠ allocMetaBlockId → At m x o bs → At m1 x o bs := fun hx h => by
      have := hk _ (hne h) hx
      obtain ⟨b, g⟩ := h; exact ⟨b, this.trans g.1, g.2⟩
    have hh : Room m1 ap (0 + 80) := ⟨_, hap, by simp⟩
    obtain ⟨m2, x2, w2, _⟩ := zero_raw (lc := l2) (args := [.var 2, .const (.int IntTy.u64 80)]) hh (by omega)
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) EvArgs.nil))
    have hh2 := w2.has hh
    obtain ⟨m3, x3, w3, _⟩ := raw_memcpy (lc := l2) (q := ap) (d := 0 + 48) (se := .var 1) (raw_field (EvE.var (i := 2) rfl) (hh2.le (by omega))) (EvE.var rfl)
      (w2.at (mv ham hal) (Or.inl (hne hal))) (Ne.symm (hne hal)) (hh2.le (by omega))
    rw [habl] at x3 w3
    have W : Wr ap 0 80 m1 m3 := (w2.mono (by omega) (by omega)).trans (w3.mono (by omega) (by omega))
    have up : ∀ {o bs}, At m c o bs → At m3 c o bs := fun h => W.at (mv hcm h) (Or.inl (hne h))
    have f : ∀ k, k ≤ 16 → EvE Gen.prog ⟨l2, m3, false⟩ (.field (.var 0) k) (.ptr c (co + k)) := fun k hk => by
      obtain ⟨b, g1, g2, _⟩ := up h3
      exact raw_field (EvE.var rfl) ⟨b, g1, by simp at g2; omega⟩
    obtain ⟨n, r, g1, g2, g3⟩ := W.inv hapm hI1
    obtain ⟨b3, hb3', hl3⟩ : ∃ b : Block, m3 ap = some b ∧ b.length = 80 := by
      obtain ⟨_, b, b', e1, e2, l, _⟩ := W
      rw [hap] at e1; cases e1; exact ⟨b', e2, by simpa using l⟩
    obtain ⟨m4, x4, hA, hk4⟩ := arena_init_call l2 m3 [.var 2, .load (.int IntTy.u64) (.field (.var 0) 0), .load (.int IntTy.u64) (.field (.var 0) 8), .load (.int IntTy.u32) (.field (.var 0) 16)]
      ap b3 bud maxs bsz n r (EvArgs.cons (EvE.var rfl) (EvArgs.cons (ld_u64 (f 0 (by omega)) (up h1) hb1) (EvArgs.cons (ld_u64 (f 8 (by omega)) (up h2) hb2)
        (EvArgs.cons (ld_int IntTy.u32 rfl (f 16 (by omega)) (up h3) hb3) EvArgs.nil)))) hb1 hb2 hb3 hb3' hl3 hapm g1 g3 g2
    refine ⟨.ptr ap 0, m4, ExS.call_dst (fn := Gen.tg3__arena_create) ha rfl rfl
      (ExS.seq x (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.ret (EvE.var rfl))))))),
      Or.inr ⟨ap, n, r, rfl, hlt, hapm, hnone, hA, fun x hx hxm => ?_⟩⟩
    rw [hk4 x hx, W.other x hx, hk x hx hxm]

/-! ### The parse context -/

/-- `tg3__parse_ctx_init` -/
theorem ctx_init_raw {cb ap ob oo bl : Nat} {ev bv : Val} {bs : Bytes} (hh : Room m cb (0 + 4416)) (hob : At m ob oo bs) (hbl : bs.length = 232) (hne : cb ≠ ob)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr ap 0, ev, .ptr ob oo, bv, .int IntTy.u32 bl]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 212 args) .normal ⟨lc, m', false⟩ ∧ Wr cb 0 4416 m m' ∧
      At m' cb 0 (encodeLE 8 (ptrPack (.ptr ap 0))) ∧ At m' cb 8 (encodeLE 8 (ptrPack ev)) ∧ At m' cb 16 bs ∧ World.Zs cb 264 4152 m' ∧
      At m' cb 248 (encodeLE 8 (ptrPack bv)) ∧ At m' cb 256 (encodeLE 4 bl) := by
  let fl := frameLocals [0, 1, 2, 3, 4, 5] [.ptr cb 0, .ptr ap 0, ev, .ptr ob oo, bv, .int IntTy.u32 bl]
  have p0 : ∀ m, EvE Gen.prog ⟨fl, m, false⟩ (.var 0) (.ptr cb 0) := fun _ => EvE.var rfl
  obtain ⟨m1, x1, w1, z⟩ := zero_raw (lc := fl) (args := [.var 0, .const (.int IntTy.u64 4416)]) hh (by omega)
    (EvArgs.cons (p0 _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have h1 := w1.has hh
  obtain ⟨m2, x2, w2, a2⟩ := raw_ptr (d := 0 + 0) (h1.le (by omega)) (raw_field (p0 _) (h1.le (by omega))) (EvE.var (i := 1) (v := .ptr ap 0) rfl)
  have h2 := w2.has h1
  obtain ⟨m3, x3, w3, a3⟩ := raw_ptr (d := 0 + 8) (h2.le (by omega)) (raw_field (p0 _) (h2.le (by omega))) (EvE.var (i := 2) (v := ev) rfl)
  have h3 := w3.has h2
  have o3 := w3.at (w2.at (w1.at hob (Or.inl (Ne.symm hne))) (Or.inl (Ne.symm hne))) (Or.inl (Ne.symm hne))
  obtain ⟨m4, x4, w4, a4⟩ := raw_memcpy (d := 0 + 16) (se := .var 3) (raw_field (p0 _) (h3.le (by omega))) (EvE.var rfl) o3 hne (h3.le (by omega))
  rw [hbl] at x4 w4
  have h4 := w4.has h3
  obtain ⟨m5, x5, w5, a5⟩ := raw_ptr (d := 0 + 248) (h4.le (by omega)) (raw_field (p0 _) (h4.le (by omega))) (EvE.var (i := 4) (v := bv) rfl)
  have h5 := w5.has h4
  obtain ⟨m6, x6, w6, a6⟩ := raw_u32 (d := 0 + 256) (h5.le (by omega)) (raw_field (p0 _) (h5.le (by omega))) (EvE.var (i := 5) (v := .int IntTy.u32 bl) rfl)
  refine ⟨m6, ExS.call_any (fn := Gen.tg3__parse_ctx_init) ha rfl rfl (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 x6))))) (Or.inl rfl),
    w1.trans ((w2.mono (by omega) (by omega)).trans ((w3.mono (by omega) (by omega)).trans ((w4.mono (by omega) (by omega)).trans ((w5.mono (by omega) (by omega)).trans
      (w6.mono (by omega) (by omega)))))), ?_, ?_, ?_, ?_, w6.at a5 (by simp), a6⟩
  · exact w6.at (w5.at (w4.at (w3.at a2 (by simp)) (by simp)) (by simp)) (by simp)
  · exact w6.at (w5.at (w4.at a3 (by simp)) (by simp)) (by simp)
  · exact w6.at (w5.at a4 (by omega)) (by omega)
  · exact ((((((z.sub (by omega) (by omega)).wr w2 (by omega)).wr w3 (by omega)).wr w4 (by omega)).wr w5 (by omega)).wr w6 (by omega))

end GlTF.C.Proofs
