/-
  T3: the arena (`tg3__arena_init`, `tg3__arena_new_block`,
  `tg3__arena_alloc`, `tg3__arena_strdup`, `tg3__arena_destroy`).

  `ArenaAt m ap A` says the arena struct at block `ap` and its block chain in
  memory `m` represent the abstract arena `A` (`GlTF/Arena.lean`), together
  with the user-allocator state (MiniC's allocator metadata block).  The
  theorems show that every arena function refines its specification: no UB,
  termination, the returned pointer is the one `Arena.alloc` computes, the
  invariant is kept, and memory outside the arena is unchanged.

  Layout (LP64): `tg3_arena` is 80 bytes — head@0, current@8,
  total_allocated@16, memory_budget@24, max_single_alloc@32, block_size@40,
  allocator callbacks@48.  A block is a 32-byte header — next@0, base@8,
  used@16, capacity@24 — followed by `capacity` payload bytes.
-/
import GlTF.Arena
import GlTF.C.Splice
import GlTF.C.Proofs.T2ResourcesReport

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.deprecated false

/-! ## 8-byte fields -/

/-- Block `blk` holds the 8-byte little-endian value `v` at offset `o`. -/
def Fld (blk : Block) (o v : Nat) : Prop :=
  o + 8 ≤ blk.length ∧ List.take 8 (List.drop o blk) = encodeLE 8 v ∧ v < 18446744073709551616

theorem Fld.splice_same {blk : Block} {o v : Nat} (h : o + 8 ≤ blk.length) (hv : v < 18446744073709551616) :
    Fld (splice blk o (encodeLE 8 v)) o v := by
  have hl : o + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl]; exact h, ?_, hv⟩
  have := splice_inside blk o (encodeLE 8 v) hl
  simpa using this

theorem Fld.splice_other {blk : Block} {o o' w : Nat} {bs : Block} (hf : Fld blk o' w)
    (hl : o + bs.length ≤ blk.length) (hd : o' + 8 ≤ o ∨ o + bs.length ≤ o') :
    Fld (splice blk o bs) o' w := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨by rw [splice_length _ _ _ hl]; exact h1, ?_, h3⟩
  rcases hd with hd | hd
  · rw [read_prefix blk o bs hl o' 8 hd]; exact h2
  · rw [read_suffix blk o bs hl o' 8 hd]; exact h2

/-- Pointer to the start of an optional block. -/
def optPtr : Option Nat → Val
  | none => .null
  | some b => .ptr b 0

theorem ptrPack_optPtr_lt {x : Option Nat} (h : ∀ b, x = some b → b < 4294967295) :
    ptrPack (optPtr x) < 18446744073709551616 := by
  cases x with
  | none => show 0 < 18446744073709551616; decide
  | some b => have := h b rfl; show 1 + b * 4294967296 + 0 < 18446744073709551616; omega

theorem ptrUnpack_optPtr {x : Option Nat} (h : ∀ b, x = some b → b < 4294967295) :
    ptrUnpack (ptrPack (optPtr x)) = optPtr x := by
  cases x with
  | none => simp [optPtr, ptrPack, ptrUnpack]
  | some b => exact ptrUnpack_pack b 0 (by have := h b rfl; omega) (by decide)

theorem evLoadFld {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b o : Nat} {blk : Block}
    {v : Nat} (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b o)) (hm : m b = some blk)
    (hf : Fld blk o v) : EvE Gen.prog ⟨lc, m, rr⟩ (.load (.int IntTy.u64) e) (.int IntTy.u64 v) :=
  evLoadIntAt lc m rr e b o blk IntTy.u64 8 v he rfl hm hf.1
    (by have := hf.2.2; simpa using this) hf.2.1

theorem evLoadFldPtr {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b o : Nat} {blk : Block}
    {x : Option Nat} (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b o)) (hm : m b = some blk)
    (hf : Fld blk o (ptrPack (optPtr x))) (hx : ∀ b, x = some b → b < 4294967295) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) (optPtr x) := by
  refine EvE.load he ?_
  have h8 : o + 8 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt (by simpa using hf.2.2), ptrUnpack_optPtr hx]
  rfl

theorem store_u64_fld {m : Mem} {b o : Nat} {blk : Block} (hm : m b = some blk)
    (h : o + 8 ≤ blk.length) (v : Nat) :
    C.store m (.int IntTy.u64) (.ptr b o) (.int IntTy.u64 v)
      = .ok (m.upd b (splice blk o (encodeLE 8 v))) :=
  store_int m b o blk hm IntTy.u64 v h

theorem store_ptr_fld {m : Mem} {b o : Nat} {blk : Block} (hm : m b = some blk)
    (h : o + 8 ≤ blk.length) (p : Val) :
    C.store m .ptr (.ptr b o) p = .ok (m.upd b (splice blk o (encodeLE 8 (ptrPack p)))) := by
  have h' : o + (encodeLE 8 (ptrPack p)).length ≤ blk.length := by simp; omega
  simp only [C.store]
  exact writeBytes_eq m b o blk hm _ h'

/-! ## The invariant -/

/-- One block in memory: header fields and payload capacity. -/
def BlockAt (m : Mem) (b : ABlock) (nxt : Option Nat) : Prop :=
  ∃ blk, m b.id = some blk ∧ blk.length = 32 + b.cap ∧
    Fld blk 0 (ptrPack (optPtr nxt)) ∧ Fld blk 8 (ptrPack (.ptr b.id 32)) ∧
    Fld blk 16 b.used ∧ Fld blk 24 b.cap ∧ b.used ≤ b.cap ∧ b.used % 8 = 0

/-- The block chain, linked through the `next` fields. -/
def ChainAt (m : Mem) (bs : List ABlock) : Prop :=
  ∀ i (h : i < bs.length), BlockAt m bs[i] (bs[i + 1]?.map ABlock.id)

def ids (A : Arena) : List Nat := A.blocks.map ABlock.id

/-- The arena struct at block `ap` (and its blocks) represents `A`. -/
def ArenaAt (m : Mem) (ap : Nat) (A : Arena) : Prop :=
  ∃ ab, m ap = some ab ∧ ab.length = 80 ∧ ap ≠ allocMetaBlockId ∧
    Fld ab 0 (ptrPack (optPtr (A.blocks.head?.map ABlock.id))) ∧
    Fld ab 8 (ptrPack (optPtr (A.blocks.getLast?.map ABlock.id))) ∧
    Fld ab 16 A.total ∧ Fld ab 24 A.budget ∧ Fld ab 32 A.maxSingle ∧ Fld ab 40 A.blockSize ∧
    ChainAt m A.blocks ∧ (ids A).Nodup ∧
    (∀ b ∈ A.blocks, b.id < A.next ∧ b.id ≠ ap) ∧
    readAllocMeta m = some (A.next, A.rem) ∧
    (∀ k, A.next ≤ k → k ≠ allocMetaBlockId → m k = none) ∧
    A.next ≤ 4294967295 ∧
    A.total = (A.blocks.map (fun b => Arena.hdr + b.cap)).sum ∧ A.total ≤ A.budget

/-! ## Store steps through a pointer in local `j` -/

theorem evFieldVar {lc : Locals} {m : Mem} {rr : Bool} {j b q o : Nat} {blk : Block}
    (h : lc j = some (.ptr b q)) (hm : m b = some blk) (ho : q + o ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var j) o) (.ptr b (q + o)) :=
  EvE.field (EvE.var h) (by simp [ptrAddN, hm]; omega)

theorem exs_store_u64 {lc : Locals} {m : Mem} {j b o : Nat} {blk : Block} {e : Expr} {v : Nat}
    (h : lc j = some (.ptr b 0)) (hm : m b = some blk) (ho : o + 8 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) (.field (.var j) o) e) .normal
      ⟨lc, m.upd b (splice blk o (encodeLE 8 v)), false⟩ := by
  have hf := evFieldVar (rr := false) h hm (o := o) (by omega)
  rw [Nat.zero_add] at hf
  exact ExS.store hf he rfl (store_u64_fld hm ho v)

theorem exs_store_ptr {lc : Locals} {m : Mem} {j b o : Nat} {blk : Block} {e : Expr} {p : Val}
    (h : lc j = some (.ptr b 0)) (hm : m b = some blk) (ho : o + 8 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e p) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store .ptr (.field (.var j) o) e) .normal
      ⟨lc, m.upd b (splice blk o (encodeLE 8 (ptrPack p))), false⟩ := by
  have hf := evFieldVar (rr := false) h hm (o := o) (by omega)
  rw [Nat.zero_add] at hf
  exact ExS.store hf he rfl (store_ptr_fld hm ho p)

theorem splice8_length {blk : Block} {o v : Nat} (h : o + 8 ≤ blk.length) :
    (splice blk o (encodeLE 8 v)).length = blk.length :=
  splice_length _ _ _ (by simp; omega)

theorem Fld.upd8 {blk : Block} {o o' w v : Nat} (hf : Fld blk o' w) (h : o + 8 ≤ blk.length)
    (hd : o' + 8 ≤ o ∨ o + 8 ≤ o') : Fld (splice blk o (encodeLE 8 v)) o' w :=
  Fld.splice_other hf (by simp; omega) (by simpa using hd)

theorem Fld.upd8' {blk blk' : Block} {o o' w v : Nat} (hb : blk' = splice blk o (encodeLE 8 v))
    (hf : Fld blk o' w) (h : o + 8 ≤ blk.length) (hd : o' + 8 ≤ o ∨ o + 8 ≤ o') : Fld blk' o' w :=
  hb ▸ Fld.upd8 hf h hd

theorem Fld.same' {blk blk' : Block} {o v : Nat} (hb : blk' = splice blk o (encodeLE 8 v))
    (h : o + 8 ≤ blk.length) (hv : v < 18446744073709551616) : Fld blk' o v :=
  hb ▸ Fld.splice_same h hv

theorem len8' {blk blk' : Block} {o v : Nat} (hb : blk' = splice blk o (encodeLE 8 v))
    (h : o + 8 ≤ blk.length) : blk'.length = blk.length := hb ▸ splice8_length h

/-! ## `tg3__arena_init` -/

theorem arena_init_body_eq : Gen.tg3__arena_init.body =
    .seq (.store .ptr (.field (.var 0) 0) (.const .null))
    (.seq (.store .ptr (.field (.var 0) 8) (.const .null))
    (.seq (.store (.int IntTy.u64) (.field (.var 0) 16) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.seq (.store (.int IntTy.u64) (.field (.var 0) 40)
        (.cond (.bin .gt (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
          (.cast IntTy.u64 (.var 3))
          (.cast IntTy.u64 (.bin .mul (some IntTy.u32) (.const (.int IntTy.u32 256))
            (.const (.int IntTy.u32 1024))))))
    (.seq (.store (.int IntTy.u64) (.field (.var 0) 24)
        (.cond (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.var 1)
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64) (.const (.int IntTy.u64 1))
            (.const (.int IntTy.i32 30))))))
    (.store (.int IntTy.u64) (.field (.var 0) 32) (.var 2)))))) := rfl

theorem ev_init_bsz {lc : Locals} {m : Mem} {bsz : Nat} (h : lc 3 = some (.int IntTy.u32 bsz))
    (hb : bsz < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cond (.bin .gt (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
          (.cast IntTy.u64 (.var 3))
          (.cast IntTy.u64 (.bin .mul (some IntTy.u32) (.const (.int IntTy.u32 256))
            (.const (.int IntTy.u32 1024)))))
      (.int IntTy.u64 (if bsz > 0 then bsz else Arena.defaultBlockSize)) := by
  have hz : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
      (.int IntTy.u32 0) := EvE.cast (EvE.const _) (by rfl)
  have hg := EvE.bin (EvE.var h) hz (evalBin_lt_u32 0 bsz (by decide) hb |> fun _ =>
    (show evalBin .gt (some IntTy.u32) (.int IntTy.u32 bsz) (.int IntTy.u32 0)
      = .ok (boolVal (decide (bsz > 0))) by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
        Nat.mod_eq_of_lt hb, boolVal]))
  by_cases hp : bsz > 0
  · simp only [hp, ite_true, decide_true] at hg ⊢
    exact EvE.cond (bc := true) hg (truthy_boolVal true) (EvE.cast (EvE.var h) (by
      simp [evalCast, IntTy.u32, IntTy.u64, IntTy.wrap, IntTy.modulus, IntTy.toInt]; omega))
  · simp only [hp, ite_false, decide_false] at hg ⊢
    exact EvE.cond (bc := false) hg (truthy_boolVal false)
      (EvE.cast (EvE.bin (EvE.const _) (EvE.const _) (by rfl)) (by rfl))

theorem ev_init_budget {lc : Locals} {m : Mem} {bud : Nat} (h : lc 1 = some (.int IntTy.u64 bud))
    (hb : bud < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cond (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.var 1)
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64) (.const (.int IntTy.u64 1))
            (.const (.int IntTy.i32 30)))))
      (.int IntTy.u64 (if bud > 0 then bud else Arena.defaultBudget)) := by
  have hz : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
      (.int IntTy.u64 0) := EvE.cast (EvE.const _) (by rfl)
  have hg := EvE.bin (EvE.var h) hz
    (show evalBin .gt (some IntTy.u64) (.int IntTy.u64 bud) (.int IntTy.u64 0)
      = .ok (boolVal (decide (bud > 0))) by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
        Nat.mod_eq_of_lt hb, boolVal])
  by_cases hp : bud > 0
  · simp only [hp, ite_true, decide_true] at hg ⊢
    exact EvE.cond (bc := true) hg (truthy_boolVal true) (EvE.var h)
  · simp only [hp, ite_false, decide_false] at hg ⊢
    exact EvE.cond (bc := false) hg (truthy_boolVal false)
      (EvE.cast (EvE.bin (EvE.const _) (EvE.const _) (by rfl)) (by rfl))

/-- **`tg3__arena_init`** turns an 80-byte block into the empty arena
    `Arena.init`, touching nothing else. -/
theorem arena_init_call (lc : Locals) (m : Mem) (args : List Expr) (ap : Nat) (ab : Block)
    (bud maxs bsz next rem : Nat)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr ap 0, .int IntTy.u64 bud, .int IntTy.u64 maxs, .int IntTy.u32 bsz])
    (hbud : bud < 18446744073709551616) (hmaxs : maxs < 18446744073709551616)
    (hbsz : bsz < 4294967296)
    (hm : m ap = some ab) (hl : ab.length = 80) (hmeta : ap ≠ allocMetaBlockId)
    (hal : readAllocMeta m = some (next, rem))
    (hfresh : ∀ k, next ≤ k → k ≠ allocMetaBlockId → m k = none) (hnext : next ≤ 4294967295) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 68 args) .normal ⟨lc, m', false⟩ ∧
      ArenaAt m' ap (Arena.init bud maxs bsz next rem) ∧ (∀ x, x ≠ ap → m' x = m x) := by
  let lf := frameLocals [0, 1, 2, 3]
    [.ptr ap 0, .int IntTy.u64 bud, .int IntTy.u64 maxs, .int IntTy.u32 bsz]
  have l0 : lf 0 = some (.ptr ap 0) := rfl
  have l1 : lf 1 = some (.int IntTy.u64 bud) := rfl
  have l2 : lf 2 = some (.int IntTy.u64 maxs) := rfl
  have l3 : lf 3 = some (.int IntTy.u32 bsz) := rfl
  obtain ⟨vB, hvBd⟩ : ∃ v, v = (if bsz > 0 then bsz else Arena.defaultBlockSize) := ⟨_, rfl⟩
  obtain ⟨vG, hvGd⟩ : ∃ v, v = (if bud > 0 then bud else Arena.defaultBudget) := ⟨_, rfl⟩
  have hvB : vB < 18446744073709551616 := by
    rw [hvBd]; split
    · omega
    · decide
  have hvG : vG < 18446744073709551616 := by
    rw [hvGd]; split
    · omega
    · decide
  -- the six stores
  obtain ⟨b1, e1⟩ : ∃ b, b = splice ab 0 (encodeLE 8 (ptrPack .null)) := ⟨_, rfl⟩
  obtain ⟨b2, e2⟩ : ∃ b, b = splice b1 8 (encodeLE 8 (ptrPack .null)) := ⟨_, rfl⟩
  obtain ⟨b3, e3⟩ : ∃ b, b = splice b2 16 (encodeLE 8 0) := ⟨_, rfl⟩
  obtain ⟨b4, e4⟩ : ∃ b, b = splice b3 40 (encodeLE 8 vB) := ⟨_, rfl⟩
  obtain ⟨b5, e5⟩ : ∃ b, b = splice b4 24 (encodeLE 8 vG) := ⟨_, rfl⟩
  obtain ⟨b6, e6⟩ : ∃ b, b = splice b5 32 (encodeLE 8 maxs) := ⟨_, rfl⟩
  have L1 : b1.length = 80 := by rw [len8' e1 (by omega)]; exact hl
  have L2 : b2.length = 80 := by rw [len8' e2 (by omega)]; exact L1
  have L3 : b3.length = 80 := by rw [len8' e3 (by omega)]; exact L2
  have L4 : b4.length = 80 := by rw [len8' e4 (by omega)]; exact L3
  have L5 : b5.length = 80 := by rw [len8' e5 (by omega)]; exact L4
  have L6 : b6.length = 80 := by rw [len8' e6 (by omega)]; exact L5
  have s1 := exs_store_ptr (lc := lf) (m := m) (o := 0) l0 hm (by omega) (EvE.const .null)
  rw [← e1] at s1
  have s2 := exs_store_ptr (lc := lf) (m := m.upd ap b1) (blk := b1) (o := 8) l0 (by simp [Mem.upd])
    (by omega) (EvE.const .null)
  rw [← e2] at s2
  have s3 := exs_store_u64 (lc := lf) (m := (m.upd ap b1).upd ap b2) (blk := b2) (o := 16) (v := 0) l0
    (by simp [Mem.upd]) (by omega) (EvE.cast (EvE.const (.int IntTy.i32 0)) (by rfl))
  rw [← e3] at s3
  have s4 := exs_store_u64 (lc := lf) (m := ((m.upd ap b1).upd ap b2).upd ap b3) (blk := b3) (o := 40) l0
    (by simp [Mem.upd]) (by omega) (hvBd ▸ ev_init_bsz l3 hbsz)
  rw [← e4] at s4
  have s5 := exs_store_u64 (lc := lf) (m := (((m.upd ap b1).upd ap b2).upd ap b3).upd ap b4)
    (blk := b4) (o := 24) l0 (by simp [Mem.upd]) (by omega) (hvGd ▸ ev_init_budget l1 hbud)
  rw [← e5] at s5
  have s6 := exs_store_u64 (lc := lf)
    (m := ((((m.upd ap b1).upd ap b2).upd ap b3).upd ap b4).upd ap b5)
    (blk := b5) (o := 32) (v := maxs) l0 (by simp [Mem.upd]) (by omega) (EvE.var (i := 2) l2)
  rw [← e6] at s6
  have hmem : (((((m.upd ap b1).upd ap b2).upd ap b3).upd ap b4).upd ap b5).upd ap b6 =
      m.upd ap b6 := by
    funext x; simp only [Mem.upd]; split <;> rfl
  have hbody : ExS Gen.prog ⟨lf, m, false⟩ Gen.tg3__arena_init.body .normal
      ⟨lf, m.upd ap b6, false⟩ := by
    rw [arena_init_body_eq, ← hmem]
    exact ExS.seq s1 (ExS.seq s2 (ExS.seq s3 (ExS.seq s4 (ExS.seq s5 s6))))
  refine ⟨m.upd ap b6, ExS.call (fn := Gen.tg3__arena_init) hargs rfl rfl hbody (Or.inl rfl), ?_,
    fun x hx => by simp [Mem.upd, hx]⟩
  -- the invariant
  have F0 : Fld b6 0 0 :=
    ((((((Fld.same' e1 (by omega) (by decide) : Fld b1 0 0).upd8' e2 (by omega) (by omega)
      ).upd8' e3 (by omega) (by omega)).upd8' e4 (by omega) (by omega)).upd8' e5 (by omega)
      (by omega)).upd8' e6 (by omega) (by omega))
  have F8 : Fld b6 8 0 :=
    (((((Fld.same' e2 (by omega) (by decide) : Fld b2 8 0).upd8' e3 (by omega) (by omega)
      ).upd8' e4 (by omega) (by omega)).upd8' e5 (by omega) (by omega)).upd8' e6 (by omega)
      (by omega))
  have F16 : Fld b6 16 0 :=
    ((((Fld.same' e3 (by omega) (by decide) : Fld b3 16 0).upd8' e4 (by omega) (by omega)
      ).upd8' e5 (by omega) (by omega)).upd8' e6 (by omega) (by omega))
  have F40 : Fld b6 40 vB :=
    (((Fld.same' e4 (by omega) hvB : Fld b4 40 vB).upd8' e5 (by omega) (by omega)
      ).upd8' e6 (by omega) (by omega))
  have F24 : Fld b6 24 vG :=
    ((Fld.same' e5 (by omega) hvG : Fld b5 24 vG).upd8' e6 (by omega) (by omega))
  have F32 : Fld b6 32 maxs := Fld.same' e6 (by omega) hmaxs
  have hal' : readAllocMeta (m.upd ap b6) = some (next, rem) := by
    simp only [readAllocMeta, Mem.upd, Ne.symm hmeta, ite_false]
    simpa [readAllocMeta] using hal
  refine ⟨b6, by simp [Mem.upd], L6, hmeta, F0, F8, F16, by simpa [Arena.init, ← hvGd] using F24, F32,
    by simpa [Arena.init, ← hvBd] using F40, fun i h => absurd h (by simp [Arena.init]),
    List.nodup_nil, by simp [Arena.init], hal', ?_, hnext, rfl, Nat.zero_le _⟩
  · intro k hk hkm
    have hka : k ≠ ap := by
      intro e; subst e; rw [hfresh k hk hkm] at hm; cases hm
    simp [Mem.upd, hka, hfresh k hk hkm]

/-! ## `tg3__arena_new_block` -/

def nb0 : Stmt := (.set 2 (.load (.int IntTy.u64) (.field (.var 0) 40)))
def nb1 : Stmt := (.ite (.bin .lt (some IntTy.u64) (.var 2) (.var 1)) (.set 2 (.var 1)) .skip)
def nb2 : Stmt := (.ite (.land (.load (.int IntTy.u64) (.field (.var 0) 32)) (.bin .gt (some IntTy.u64) (.var 2) (.load (.int IntTy.u64) (.field (.var 0) 32)))) (.ret (some (.const .null))) .skip)
def nb3 : Stmt := (.seq (.set 5 (.const (.int IntTy.u64 32))) (.seq (.ite (.bin .lt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 24)) (.var 5)) (.ret (some (.const .null))) .skip) (.seq (.ite (.bin .gt (some IntTy.u64) (.var 2) (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 24)) (.var 5))) (.ret (some (.const .null))) .skip) (.ite (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 16)) (.bin .sub (some IntTy.u64) (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 24)) (.var 5)) (.var 2))) (.ret (some (.const .null))) .skip))))
def nb4 : Stmt := (.ite (.bin .gt (some IntTy.u64) (.const (.int IntTy.u64 32)) (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 2))) (.ret (some (.const .null))) .skip)
def nb5 : Stmt := (.alloc (some 3) (.bin .add (some IntTy.u64) (.const (.int IntTy.u64 32)) (.var 2)))
def nb6 : Stmt := (.ite (.un .lnot IntTy.i32 (.var 3)) (.ret (some (.const .null))) .skip)
def nb7 : Stmt := (.set 4 (.var 3))
def nb8 : Stmt := (.store .ptr (.field (.var 4) 0) (.const .null))
def nb9 : Stmt := (.store .ptr (.field (.var 4) 8) (.index (.var 3) (.const (.int IntTy.u64 32)) 1))
def nb10 : Stmt := (.store (.int IntTy.u64) (.field (.var 4) 16) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
def nb11 : Stmt := (.store (.int IntTy.u64) (.field (.var 4) 24) (.var 2))
def nb12 : Stmt := (.store (.int IntTy.u64) (.field (.var 0) 16) (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 16))) (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.const (.int IntTy.u64 32)) (.var 2))))))
def nb13 : Stmt := (.ite (.load .ptr (.field (.var 0) 8)) (.store .ptr (.field (.load .ptr (.field (.var 0) 8)) 0) (.var 4)) (.store .ptr (.field (.var 0) 0) (.var 4)))
def nb14 : Stmt := (.store .ptr (.field (.var 0) 8) (.var 4))
def nb15 : Stmt := (.ret (some (.var 4)))

theorem nb_body_eq : Gen.tg3__arena_new_block.body =
    (.seq nb0 (.seq nb1 (.seq nb2 (.seq nb3 (.seq nb4 (.seq nb5 (.seq nb6 (.seq nb7 (.seq nb8 (.seq nb9 (.seq nb10 (.seq nb11 (.seq nb12 (.seq nb13 (.seq nb14 nb15))))))))))))))) := rfl

/-! ### Guards and small evaluation facts -/

theorem gseq_ret {s : State} {c : Expr} {r : Stmt} (hc : EvE Gen.prog s c (boolVal true)) :
    ExS Gen.prog s (.seq (.ite c (.ret (some (.const .null))) .skip) r) (.ret (some .null)) s :=
  ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true) (ExS.ret (EvE.const _)))

theorem gseq_skip {s s' : State} {c : Expr} {r : Stmt} {o : Outcome}
    (hc : EvE Gen.prog s c (boolVal false)) (hr : ExS Gen.prog s r o s') :
    ExS Gen.prog s (.seq (.ite c (.ret (some (.const .null))) .skip) r) o s' :=
  ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip) hr

theorem gite_ret {s : State} {c : Expr} (hc : EvE Gen.prog s c (boolVal true)) :
    ExS Gen.prog s (.ite c (.ret (some (.const .null))) .skip) (.ret (some .null)) s :=
  ExS.ite (bc := true) hc (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem gite_skip {s : State} {c : Expr} (hc : EvE Gen.prog s c (boolVal false)) :
    ExS Gen.prog s (.ite c (.ret (some (.const .null))) .skip) .normal s :=
  ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip

theorem gcond {s : State} {c : Expr} {P : Prop} [Decidable P]
    (hc : EvE Gen.prog s c (boolVal (decide P))) (hP : P) : EvE Gen.prog s c (boolVal true) := by
  simpa [hP] using hc

theorem gcond' {s : State} {c : Expr} {P : Prop} [Decidable P]
    (hc : EvE Gen.prog s c (boolVal (decide P))) (hP : ¬P) : EvE Gen.prog s c (boolVal false) := by
  simpa [hP] using hc

theorem evLandU64 {s : State} {a b : Expr} {x : Nat} {c : Bool}
    (ha : EvE Gen.prog s a (.int IntTy.u64 x)) (hb : EvE Gen.prog s b (boolVal c)) :
    EvE Gen.prog s (.land a b) (boolVal (decide (x ≠ 0) && c)) := by
  by_cases hx : x = 0
  · subst hx; simpa using EvE.land_false (b := b) ha (by simp [truthy])
  · simpa [hx] using EvE.land_true ha (by simp [truthy, hx]) hb (truthy_boolVal c)

theorem aevGtU64 {s : State} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hb : EvE Gen.prog s b (.int IntTy.u64 y)) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) :
    EvE Gen.prog s (.bin .gt (some IntTy.u64) a b) (boolVal (decide (x > y))) :=
  EvE.bin ha hb (evalBin_gt_u64 x y hx hy)

theorem aevLtU64 {s : State} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hb : EvE Gen.prog s b (.int IntTy.u64 y)) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) :
    EvE Gen.prog s (.bin .lt (some IntTy.u64) a b) (boolVal (decide (x < y))) :=
  EvE.bin ha hb (evalBin_lt_u64 x y hx hy)

theorem aevSubU64 {s : State} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hb : EvE Gen.prog s b (.int IntTy.u64 y)) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) (hyx : y ≤ x) :
    EvE Gen.prog s (.bin .sub (some IntTy.u64) a b) (.int IntTy.u64 (x - y)) := by
  have := EvE.bin ha hb (evalBin_sub_u64 x y hx hy)
  simpa [hyx] using this

theorem aevAddU64 {s : State} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hb : EvE Gen.prog s b (.int IntTy.u64 y)) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) (hxy : x + y < 18446744073709551616) :
    EvE Gen.prog s (.bin .add (some IntTy.u64) a b) (.int IntTy.u64 (x + y)) := by
  have := EvE.bin ha hb (evalBin_add_u64' x y hx hy)
  rwa [Nat.mod_eq_of_lt hxy] at this

theorem aevCastU64 {s : State} {a : Expr} {x : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hx : x < 18446744073709551616) : EvE Gen.prog s (.cast IntTy.u64 a) (.int IntTy.u64 x) :=
  EvE.cast ha (by simp [evalCast, IntTy.u64, IntTy.modulus]; omega)

theorem evLnotPtr {s : State} {a : Expr} {b o : Nat} (ha : EvE Gen.prog s a (.ptr b o)) :
    EvE Gen.prog s (.un .lnot IntTy.i32 a) (boolVal false) :=
  EvE.un ha (by simp [evalUn, truthy, boolVal])

theorem evLnotNull {s : State} {a : Expr} (ha : EvE Gen.prog s a .null) :
    EvE Gen.prog s (.un .lnot IntTy.i32 a) (boolVal true) :=
  EvE.un ha (by simp [evalUn, truthy, boolVal])

theorem evField0 {lc : Locals} {m : Mem} {rr : Bool} {j b o : Nat} {blk : Block}
    (h : lc j = some (.ptr b 0)) (hm : m b = some blk) (ho : o ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var j) o) (.ptr b o) := by
  have := evFieldVar (rr := rr) h hm (o := o) (by omega)
  rwa [Nat.zero_add] at this

/-! ### Memory and allocator metadata -/

@[simp] theorem Mem.upd_upd_same (m : Mem) (b : Nat) (x y : Block) :
    (m.upd b x).upd b y = m.upd b y := by
  funext z; simp only [Mem.upd]; split <;> rfl

theorem readAllocMeta_upd {m : Mem} {b : Nat} {blk : Block} (hb : b ≠ allocMetaBlockId) :
    readAllocMeta (m.upd b blk) = readAllocMeta m := by
  simp [readAllocMeta, Mem.upd, Ne.symm hb]

theorem readAllocMeta_write {m : Mem} {a r : Nat} (ha : a < 18446744073709551616)
    (hr : r < 18446744073709551616) : readAllocMeta (writeAllocMeta m a r) = some (a, r) := by
  simp only [readAllocMeta, writeAllocMeta, Mem.upd, ite_true]
  have hl : 16 ≤ (encodeLE 8 a ++ encodeLE 8 r).length := by simp
  rw [if_pos hl]
  have e1 : List.take 8 (encodeLE 8 a ++ encodeLE 8 r) = encodeLE 8 a :=
    List.take_left' (by simp)
  have e2 : List.drop 8 (encodeLE 8 a ++ encodeLE 8 r) = encodeLE 8 r :=
    List.drop_left' (by simp)
  rw [e1, e2, List.take_of_length_le (by simp), decodeLE_encodeLE, decodeLE_encodeLE,
    Nat.mod_eq_of_lt (by simpa using ha), Nat.mod_eq_of_lt (by simpa using hr)]

theorem readAllocMeta_lt {m : Mem} {a r : Nat} (h : readAllocMeta m = some (a, r)) :
    a < 18446744073709551616 ∧ r < 18446744073709551616 := by
  unfold readAllocMeta at h
  split at h
  · rename_i blk _
    split at h
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have l1 : (blk.take 8).length = 8 := by simp; omega
      have l2 : ((blk.drop 8).take 8).length = 8 := by simp; omega
      have d1 := decodeLE_lt' (blk.take 8)
      have d2 := decodeLE_lt' ((blk.drop 8).take 8)
      rw [l1] at d1; rw [l2] at d2
      exact ⟨by simpa using d1, by simpa using d2⟩
    · simp at h
  · simp at h

theorem allocStep_meta {m : Mem} {next rem size : Nat} (hal : readAllocMeta m = some (next, rem))
    (hfr : ∀ k, next ≤ k → k ≠ allocMetaBlockId → m k = none) :
    allocStep m size =
      if size > rem ∨ stackBlockBase ≤ next then .ok (none, m)
      else .ok (some next, (writeAllocMeta m (next + 1) (rem - size)).upd next
        (List.replicate size 0)) := by
  unfold allocStep
  rw [hal]
  simp only
  by_cases h : size > rem ∨ stackBlockBase ≤ next
  · rw [if_pos h]
    rw [if_pos]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rw [if_neg h, if_neg]
    unfold stackBlockBase at h
    have hne : next ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
    simp only [not_or, stackBlockBase]
    refine ⟨by omega, by omega, hne, by omega, by simp [hfr next (Nat.le_refl _) hne]⟩

theorem evVarL {lc : Locals} {m : Mem} {rr : Bool} {j : Nat} {v : Val} (h : lc j = some v) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.var j) v := EvE.var h

theorem exs_alloc_dst {lc : Locals} {m : Mem} {d : Nat} {sizeE : Expr} {t : IntTy} {n : Nat}
    {oid : Option Nat} {m1 : Mem}
    (he : EvE Gen.prog ⟨lc, m, false⟩ sizeE (.int t n)) (ha : allocStep m n = .ok (oid, m1)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.alloc (some d) sizeE) .normal
      ⟨lc.upd d (match oid with | some id => .ptr id 0 | none => .null), m1, false⟩ := by
  obtain ⟨K, hK⟩ := he
  refine ExS.of_eq (K + 1) (fun q => ?_)
  have hq : q + (K + 1) = (q + K) + 1 := by omega
  have hev := hK (q + K) (by omega)
  rw [hq]
  cases oid <;> simp only [execStmt, hev, Res.bind_eq, Res.bind_ok, ha] <;> rfl

@[simp] theorem Locals.upd_same (l : Locals) (i : Nat) (v : Val) : l.upd i v i = some v := by
  simp [Locals.upd]

theorem Locals.upd_other (l : Locals) {i j : Nat} (v : Val) (h : j ≠ i) : l.upd i v j = l j := by
  simp [Locals.upd, h]

@[simp] theorem Locals.upd_upd_same (l : Locals) (i : Nat) (v w : Val) :
    (l.upd i v).upd i w = l.upd i w := by
  funext j; simp only [Locals.upd]; split <;> rfl

/-- Memory outside the arena struct, the allocator metadata and the arena's
    blocks is unchanged, and every old block keeps its length and payload. -/
def ArenaFrame (m m' : Mem) (ap : Nat) (A A' : Arena) : Prop :=
  (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids A' → m' x = m x) ∧
  (∀ b ∈ A.blocks, ∃ blk blk', m b.id = some blk ∧ m' b.id = some blk' ∧
      blk'.length = blk.length ∧ blk'.drop 32 = blk.drop 32)

theorem newBlock_unfold (A : Arena) (sz cap : Nat)
    (hcap : cap = if A.blockSize < sz then sz else A.blockSize) :
    A.newBlock sz =
      if A.maxSingle ≠ 0 ∧ cap > A.maxSingle then none
      else if A.budget < 32 then none
      else if cap > A.budget - 32 then none
      else if A.total > A.budget - 32 - cap then none
      else if 32 > Arena.u64max - cap then none
      else if 32 + cap > A.rem ∨ stackBlockBase ≤ A.next then none
      else some (A.next, { A with
        blocks := A.blocks ++ [⟨A.next, 0, cap⟩],
        total := A.total + (32 + cap),
        next := A.next + 1, rem := A.rem - (32 + cap) }) := by
  subst hcap; rfl

/-! ### Block-chain lemmas -/

theorem BlockAt.frame {m m' : Mem} {b : ABlock} {x : Option Nat} (h : BlockAt m b x)
    (he : m' b.id = m b.id) : BlockAt m' b x := by
  obtain ⟨blk, hm, rest⟩ := h
  exact ⟨blk, by rw [he]; exact hm, rest⟩

theorem BlockAt.exBlk {m : Mem} {b : ABlock} {x : Option Nat} (h : BlockAt m b x) :
    ∃ blk, m b.id = some blk ∧ blk.length = 32 + b.cap := by
  obtain ⟨blk, hm, hl, -⟩ := h; exact ⟨blk, hm, hl⟩

theorem drop_splice_after {blk bs : Block} {o k : Nat} (h : o + bs.length ≤ blk.length)
    (hk : o + bs.length ≤ k) : (splice blk o bs).drop k = blk.drop k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_drop]
  rw [splice_getElem? _ _ _ h, if_neg (by omega), if_neg (by omega)]

/-- Rewriting a block's `next` field. -/
theorem BlockAt.setNext {m m' : Mem} {b : ABlock} {x y : Option Nat} {lb : Block}
    (h : BlockAt m b x) (hm : m b.id = some lb)
    (hm' : m' b.id = some (splice lb 0 (encodeLE 8 (ptrPack (optPtr y)))))
    (hy : ∀ c, y = some c → c < 4294967295) : BlockAt m' b y := by
  obtain ⟨blk, hb, hl, F0, F8, F16, F24, hu, h8⟩ := h
  have e : blk = lb := by rw [hm] at hb; exact (Option.some.inj hb).symm
  subst e
  have hl8 : 0 + 8 ≤ blk.length := by omega
  refine ⟨_, hm', by rw [splice8_length hl8]; exact hl, Fld.splice_same hl8 (ptrPack_optPtr_lt hy),
    F8.upd8 hl8 (by omega), F16.upd8 hl8 (by omega), F24.upd8 hl8 (by omega), hu, h8⟩

theorem ChainAt.get {m : Mem} {bs : List ABlock} (h : ChainAt m bs) {b : ABlock} (hb : b ∈ bs) :
    ∃ blk, m b.id = some blk ∧ blk.length = 32 + b.cap := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  exact (h i hi).exBlk

theorem ids_nodup_ne {bs : List ABlock} (hnd : (bs.map ABlock.id).Nodup) {i j : Nat}
    (hi : i < bs.length) (hj : j < bs.length) (hij : i ≠ j) : bs[i].id ≠ bs[j].id := by
  intro he
  apply hij
  exact List.Nodup.eq_of_getElem_eq hnd (by simpa using hi) (by simpa using hj)
    (by simpa using he)

/-- Appending a block: old blocks other than the last are untouched, the old
    last block now points to the new one, and the new block is in place. -/
theorem ChainAt.snoc {m m' : Mem} {bs : List ABlock} {nb : ABlock} (h : ChainAt m bs)
    (hkeep : ∀ i (hi : i + 1 < bs.length), m' bs[i].id = m bs[i].id)
    (hlast : ∀ (hn : 0 < bs.length), BlockAt m' bs[bs.length - 1] (some nb.id))
    (hnew : BlockAt m' nb none) : ChainAt m' (bs ++ [nb]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h1 : i + 1 < bs.length
  · have e1 : (bs ++ [nb])[i] = bs[i] := List.getElem_append_left (by omega)
    have e2 : (bs ++ [nb])[i + 1]? = bs[i + 1]? := by
      rw [List.getElem?_append_left h1]
    rw [e1, e2]
    exact (h i (by omega)).frame (hkeep i h1)
  · by_cases h2 : i < bs.length
    · have hi' : i = bs.length - 1 := by omega
      have e1 : (bs ++ [nb])[i] = bs[bs.length - 1] := by
        rw [List.getElem_append_left h2]; simp [hi']
      have e2 : (bs ++ [nb])[i + 1]? = some nb := by
        rw [List.getElem?_append_right (by omega)]; simp [show i + 1 - bs.length = 0 by omega]
      rw [e1, e2]
      exact hlast (by omega)
    · have hi' : i = bs.length := by omega
      have e1 : (bs ++ [nb])[i] = nb := by
        rw [List.getElem_append_right (by omega)]; simp [hi']
      have e2 : (bs ++ [nb])[i + 1]? = none := by
        rw [List.getElem?_eq_none]; simp; omega
      rw [e1, e2]
      exact hnew

/-- The success path of `tg3__arena_new_block`, from just after the user
    allocator returned block `next`. -/
theorem nb_post (m : Mem) (ap : Nat) (A : Arena) (ab : Block) (lc : Locals) (cap : Nat)
    (hA : ArenaAt m ap A) (hm : m ap = some ab)
    (h0 : lc 0 = some (.ptr ap 0)) (h2 : lc 2 = some (.int IntTy.u64 cap))
    (h3 : lc 3 = some (.ptr A.next 0))
    (hcap : cap < 18446744073709551616) (hbud : A.total + (32 + cap) ≤ A.budget)
    (hrem : 32 + cap ≤ A.rem) (hnext : A.next < 4294967295) :
    let A' : Arena := { A with
        blocks := A.blocks ++ [⟨A.next, 0, cap⟩],
        total := A.total + (32 + cap),
        next := A.next + 1, rem := A.rem - (32 + cap) }
    ∃ lc' m', ExS Gen.prog
        ⟨lc, (writeAllocMeta m (A.next + 1) (A.rem - (32 + cap))).upd A.next
          (List.replicate (32 + cap) 0), false⟩
        (.seq nb7 (.seq nb8 (.seq nb9 (.seq nb10 (.seq nb11 (.seq nb12 (.seq nb13
          (.seq nb14 nb15))))))))
        (.ret (some (.ptr A.next 0))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap A' ∧ ArenaFrame m m' ap A A' := by
  intro A'
  obtain ⟨ab0, hm0, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  obtain rfl : ab = ab0 := by rw [hm] at hm0; exact Option.some.inj hm0
  have hNmeta : A.next ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
  have hapN : ap < A.next := by
    refine Nat.lt_of_not_le (fun hc => ?_)
    have := hfr ap hc hmeta
    rw [this] at hm; cases hm
  have hNap : A.next ≠ ap := by omega
  have hRlt := readAllocMeta_lt hal
  have hT : A.total + (32 + cap) < 18446744073709551616 := by have := Fb.2.2; omega
  let m1 := (writeAllocMeta m (A.next + 1) (A.rem - (32 + cap))).upd A.next
    (List.replicate (32 + cap) 0)
  have m1N : m1 A.next = some (List.replicate (32 + cap) 0) := by simp [m1, Mem.upd]
  have m1x : ∀ x, x ≠ A.next → x ≠ allocMetaBlockId → m1 x = m x := by
    intro x h1 h2; simp [m1, Mem.upd, writeAllocMeta, h1, h2]
  have m1ap : m1 ap = some ab := by rw [m1x ap (Ne.symm hNap) hmeta]; exact hm
  -- locals
  let lc4 := lc.upd 4 (.ptr A.next 0)
  have k0 : lc4 0 = some (.ptr ap 0) := by
    simp only [lc4]; rw [Locals.upd_other _ _ (by decide)]; exact h0
  have k2 : lc4 2 = some (.int IntTy.u64 cap) := by
    simp only [lc4]; rw [Locals.upd_other _ _ (by decide)]; exact h2
  have k3 : lc4 3 = some (.ptr A.next 0) := by
    simp only [lc4]; rw [Locals.upd_other _ _ (by decide)]; exact h3
  have k4 : lc4 4 = some (.ptr A.next 0) := by simp [lc4]
  have e7 : ExS Gen.prog ⟨lc, m1, false⟩ nb7 .normal ⟨lc4, m1, false⟩ := ExS.set (evVarL h3)
  -- the new block's header
  obtain ⟨z, ez⟩ : ∃ b : Block, b = List.replicate (32 + cap) 0 := ⟨_, rfl⟩
  have zl : z.length = 32 + cap := by simp [ez]
  rw [← ez] at m1N
  obtain ⟨n1, en1⟩ : ∃ b, b = splice z 0 (encodeLE 8 (ptrPack .null)) := ⟨_, rfl⟩
  obtain ⟨n2, en2⟩ : ∃ b, b = splice n1 8 (encodeLE 8 (ptrPack (.ptr A.next 32))) := ⟨_, rfl⟩
  obtain ⟨n3, en3⟩ : ∃ b, b = splice n2 16 (encodeLE 8 0) := ⟨_, rfl⟩
  obtain ⟨n4, en4⟩ : ∃ b, b = splice n3 24 (encodeLE 8 cap) := ⟨_, rfl⟩
  have nl1 : n1.length = 32 + cap := by rw [len8' en1 (by omega)]; exact zl
  have nl2 : n2.length = 32 + cap := by rw [len8' en2 (by omega)]; exact nl1
  have nl3 : n3.length = 32 + cap := by rw [len8' en3 (by omega)]; exact nl2
  have nl4 : n4.length = 32 + cap := by rw [len8' en4 (by omega)]; exact nl3
  have e8 := exs_store_ptr (lc := lc4) (m := m1) (j := 4) (blk := z) (o := 0) (p := .null)
    k4 m1N (by omega) (EvE.const .null)
  rw [← en1] at e8
  have e9 : ExS Gen.prog ⟨lc4, m1.upd A.next n1, false⟩ nb9 .normal ⟨lc4, m1.upd A.next n2, false⟩ := by
    have h := exs_store_ptr (lc := lc4) (m := m1.upd A.next n1) (j := 4) (blk := n1) (o := 8)
      (p := .ptr A.next 32) k4 (by simp [Mem.upd]) (by omega)
      (EvE.index (i := 32) (t := IntTy.u64) (elem := 1) (evVarL k3) (EvE.const _)
        (by simp [ptrAddN, Mem.upd, IntTy.u64, nl1]))
    rw [← en2] at h; simp only [Mem.upd_upd_same] at h; exact h
  have e10 : ExS Gen.prog ⟨lc4, m1.upd A.next n2, false⟩ nb10 .normal
      ⟨lc4, m1.upd A.next n3, false⟩ := by
    have h := exs_store_u64 (lc := lc4) (m := m1.upd A.next n2) (j := 4) (blk := n2) (o := 16)
      (v := 0) k4 (by simp [Mem.upd]) (by omega) (EvE.cast (EvE.const (.int IntTy.i32 0)) (by rfl))
    rw [← en3] at h; simp only [Mem.upd_upd_same] at h; exact h
  have e11 : ExS Gen.prog ⟨lc4, m1.upd A.next n3, false⟩ nb11 .normal
      ⟨lc4, m1.upd A.next n4, false⟩ := by
    have h := exs_store_u64 (lc := lc4) (m := m1.upd A.next n3) (j := 4) (blk := n3) (o := 24)
      (v := cap) k4 (by simp [Mem.upd]) (by omega) (evVarL k2)
    rw [← en4] at h; simp only [Mem.upd_upd_same] at h; exact h
  have NB : BlockAt ((m1.upd A.next n4)) ⟨A.next, 0, cap⟩ none := by
    refine ⟨n4, by simp [Mem.upd], nl4, ?_, ?_, ?_, ?_, Nat.zero_le _, rfl⟩
    · exact (((Fld.same' en1 (by omega) (by decide) : Fld n1 0 (ptrPack .null)).upd8' en2 (by omega)
        (by omega)).upd8' en3 (by omega) (by omega)).upd8' en4 (by omega) (by omega)
    · exact ((Fld.same' en2 (by omega)
        (by show 1 + A.next * 4294967296 + 32 < _; omega) : Fld n2 8 _).upd8' en3 (by omega)
        (by omega)).upd8' en4 (by omega) (by omega)
    · exact (Fld.same' en3 (by omega) (by decide) : Fld n3 16 0).upd8' en4 (by omega) (by omega)
    · exact Fld.same' en4 (by omega) hcap
  -- total_allocated
  let M := m1.upd A.next n4
  have Map : M ap = some ab := by simp only [M, Mem.upd, Ne.symm hNap, if_false]; exact m1ap
  have ldt := evLoadFld (evField0 (rr := false) (lc := lc4) (m := M) k0 Map (by omega)) Map Ft
  have vT := aevCastU64 (aevAddU64 (aevCastU64 ldt Ft.2.2)
    (aevCastU64 (aevAddU64 (EvE.const (.int IntTy.u64 32)) (evVarL k2) (by decide) hcap (by omega))
      (by omega)) Ft.2.2 (by omega) hT) hT
  have e12 := exs_store_u64 (lc := lc4) (m := M) (j := 0) (blk := ab) (o := 16)
    (v := A.total + (32 + cap)) k0 Map (by omega) vT
  obtain ⟨ab1, eab1⟩ : ∃ b, b = splice ab 16 (encodeLE 8 (A.total + (32 + cap))) := ⟨_, rfl⟩
  rw [← eab1] at e12
  have al1 : ab1.length = 80 := by rw [len8' eab1 (by omega)]; exact hlen
  have Fc1 := Fc.upd8' eab1 (by omega) (by omega)
  have Fh1 := Fh.upd8' eab1 (by omega) (by omega)
  have Ft1 : Fld ab1 16 (A.total + (32 + cap)) := Fld.same' eab1 (by omega) hT
  have Fb1 := Fb.upd8' eab1 (by omega) (by omega)
  have Fx1 := Fx.upd8' eab1 (by omega) (by omega)
  have Fs1 := Fs.upd8' eab1 (by omega) (by omega)
  have M1ap : (M.upd ap ab1) ap = some ab1 := by simp [Mem.upd]
  have hpre : ExS Gen.prog ⟨lc, m1, false⟩ (.seq nb7 (.seq nb8 (.seq nb9 (.seq nb10 (.seq nb11
      (.seq nb12 (.seq nb13 (.seq nb14 nb15)))))))) =
      ExS Gen.prog ⟨lc, m1, false⟩ (.seq nb7 (.seq nb8 (.seq nb9 (.seq nb10 (.seq nb11
      (.seq nb12 (.seq nb13 (.seq nb14 nb15)))))))) := rfl
  -- facts shared by both cases
  have hNnot : A.next ∉ ids A := by
    intro h; obtain ⟨b, hb, he⟩ := List.mem_map.mp h; have := (hids b hb).1; omega
  have hnd' : (ids A').Nodup := by
    simp only [A', ids, List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hnd, by simp, by
      intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hNnot ha⟩
  have hids' : ∀ b ∈ A'.blocks, b.id < A'.next ∧ b.id ≠ ap := by
    intro b hb
    simp only [A', List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ⟨by have := (hids b hb).1; simp only [A']; omega, (hids b hb).2⟩
    · exact ⟨by simp only [A']; omega, hNap⟩
  have hsum : A'.total = (A'.blocks.map (fun b => Arena.hdr + b.cap)).sum := by
    show A.total + (32 + cap) = ((A.blocks ++ [(⟨A.next, 0, cap⟩ : ABlock)]).map
      (fun b => Arena.hdr + b.cap)).sum
    rw [htot]; simp [Arena.hdr]
  have hleb : A'.total ≤ A'.budget := by simp only [A']; omega
  have hnx' : A'.next ≤ 4294967295 := by simp only [A']; omega
  have hlast' : A'.blocks.getLast?.map ABlock.id = some A.next := by simp [A']
  have hmeta' : readAllocMeta (writeAllocMeta m (A.next + 1) (A.rem - (32 + cap))) =
      some (A.next + 1, A.rem - (32 + cap)) := readAllocMeta_write (by omega) (by omega)
  have pfx : ∀ (r : Stmt) (o : Outcome) (s' : State),
      ExS Gen.prog ⟨lc4, M.upd ap ab1, false⟩ r o s' →
      ExS Gen.prog ⟨lc, m1, false⟩ (.seq nb7 (.seq nb8 (.seq nb9 (.seq nb10 (.seq nb11
        (.seq nb12 r)))))) o s' :=
    fun r o s' h => ExS.seq e7 (ExS.seq e8 (ExS.seq e9 (ExS.seq e10 (ExS.seq e11 (ExS.seq e12 h)))))
  have e15 : ∀ mm, ExS Gen.prog ⟨lc4, mm, false⟩ nb15 (.ret (some (.ptr A.next 0))) ⟨lc4, mm, false⟩ :=
    fun mm => ExS.ret (evVarL k4)
  have hidsA : ∀ b ∈ A.blocks, b.id ≠ A.next ∧ b.id ≠ ap ∧ b.id ≠ allocMetaBlockId := by
    intro b hb; have := hids b hb
    exact ⟨by omega, this.2, by simp [allocMetaBlockId]; omega⟩
  cases hL : A.blocks.getLast? with
  | none =>
    have hnil : A.blocks = [] := List.getLast?_eq_none_iff.mp hL
    have hld : EvE Gen.prog ⟨lc4, M.upd ap ab1, false⟩ (.load .ptr (.field (.var 0) 8)) .null := by
      have := evLoadFldPtr (evField0 (rr := false) k0 M1ap (by omega)) M1ap
        (x := A.blocks.getLast?.map ABlock.id) Fc1 (by simp [hL])
      simpa [hL, optPtr] using this
    obtain ⟨ab2, eab2⟩ : ∃ b, b = splice ab1 0 (encodeLE 8 (ptrPack (.ptr A.next 0))) := ⟨_, rfl⟩
    obtain ⟨ab3, eab3⟩ : ∃ b, b = splice ab2 8 (encodeLE 8 (ptrPack (.ptr A.next 0))) := ⟨_, rfl⟩
    have al2 : ab2.length = 80 := by rw [len8' eab2 (by omega)]; exact al1
    have al3 : ab3.length = 80 := by rw [len8' eab3 (by omega)]; exact al2
    have e13 := exs_store_ptr (lc := lc4) (m := M.upd ap ab1) (j := 0) (blk := ab1) (o := 0)
      (p := .ptr A.next 0) k0 M1ap (by omega) (evVarL k4)
    rw [← eab2, Mem.upd_upd_same] at e13
    have e14 := exs_store_ptr (lc := lc4) (m := M.upd ap ab2) (j := 0) (blk := ab2) (o := 8)
      (p := .ptr A.next 0) k0 (by simp [Mem.upd]) (by omega) (evVarL k4)
    rw [← eab3, Mem.upd_upd_same] at e14
    have hpN : ptrPack (.ptr A.next 0) < 18446744073709551616 := by
      show 1 + A.next * 4294967296 + 0 < _; omega
    refine ⟨lc4, M.upd ap ab3, pfx _ _ _ (ExS.seq
      (ExS.ite (bc := false) hld (by simp [truthy]) e13) (ExS.seq e14 (e15 _))), ?_, ?_⟩
    · refine ⟨ab3, by simp [Mem.upd], al3, hmeta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnd', hids', ?_, ?_,
        hnx', hsum, hleb⟩
      · have : A'.blocks.head?.map ABlock.id = some A.next := by simp [A', hnil]
        rw [this]
        exact (Fld.same' eab2 (by omega) hpN : Fld ab2 0 _).upd8' eab3 (by omega) (by omega)
      · rw [hlast']; exact Fld.same' eab3 (by omega) hpN
      · exact (Ft1.upd8' eab2 (by omega) (by omega)).upd8' eab3 (by omega) (by omega)
      · exact (Fb1.upd8' eab2 (by omega) (by omega)).upd8' eab3 (by omega) (by omega)
      · exact (Fx1.upd8' eab2 (by omega) (by omega)).upd8' eab3 (by omega) (by omega)
      · exact (Fs1.upd8' eab2 (by omega) (by omega)).upd8' eab3 (by omega) (by omega)
      · show ChainAt (M.upd ap ab3) (A.blocks ++ [⟨A.next, 0, cap⟩])
        rw [hnil]
        intro i hi
        simp at hi; subst hi
        exact NB.frame (by simp [M, Mem.upd, hNap])
      · show readAllocMeta (M.upd ap ab3) = some (A.next + 1, A.rem - (32 + cap))
        rw [readAllocMeta_upd hmeta, readAllocMeta_upd hNmeta, readAllocMeta_upd hNmeta]
        exact hmeta'
      · intro k hk hkm
        have hk1 : k ≠ ap := by simp only [A'] at hk; omega
        have hk2 : k ≠ A.next := by simp only [A'] at hk; omega
        simp only [M, m1, Mem.upd, writeAllocMeta, hk1, hk2, hkm, if_false]
        exact hfr k (by simp only [A'] at hk; omega) hkm
    · refine ⟨fun x hx1 hx2 hx3 => ?_, fun b hb => by simp [hnil] at hb⟩
      have hx4 : x ≠ A.next := by
        intro e; apply hx3; simp [ids, A', e]
      simp [M, m1, Mem.upd, writeAllocMeta, hx1, hx2, hx4]
  | some L =>
    have hLmem : L ∈ A.blocks := List.mem_of_getLast? hL
    have hn : 0 < A.blocks.length := List.length_pos_of_mem hLmem
    have hLeq : A.blocks[A.blocks.length - 1] = L := by
      rw [List.getLast?_eq_getElem?] at hL
      rw [List.getElem?_eq_getElem (by omega)] at hL
      exact Option.some.inj hL
    have hLB : BlockAt m L none := by
      have := hch (A.blocks.length - 1) (by omega)
      rw [hLeq, show A.blocks.length - 1 + 1 = A.blocks.length by omega,
        List.getElem?_eq_none (Nat.le_refl _)] at this
      exact this
    obtain ⟨lb, hlb, hlbl⟩ := hLB.exBlk
    obtain ⟨hL1, hL2, hL3⟩ := hidsA L hLmem
    have M1L : (M.upd ap ab1) L.id = some lb := by
      simp only [M, m1, Mem.upd, hL1, hL2, writeAllocMeta, hL3, if_false]; exact hlb
    have hld : EvE Gen.prog ⟨lc4, M.upd ap ab1, false⟩ (.load .ptr (.field (.var 0) 8))
        (.ptr L.id 0) := by
      have := evLoadFldPtr (evField0 (rr := false) k0 M1ap (by omega)) M1ap
        (x := A.blocks.getLast?.map ABlock.id) Fc1
        (by intro c hc; simp [hL] at hc; subst hc; have := (hids L hLmem).1; omega)
      simpa [hL, optPtr] using this
    obtain ⟨lb', elb'⟩ : ∃ b, b = splice lb 0 (encodeLE 8 (ptrPack (.ptr A.next 0))) := ⟨_, rfl⟩
    have haddr : EvE Gen.prog ⟨lc4, M.upd ap ab1, false⟩ (.field (.load .ptr (.field (.var 0) 8)) 0)
        (.ptr L.id 0) := EvE.field hld (by simp [ptrAddN, M1L])
    have e13 : ExS Gen.prog ⟨lc4, M.upd ap ab1, false⟩ nb13 .normal
        ⟨lc4, (M.upd ap ab1).upd L.id lb', false⟩ := by
      refine ExS.ite (bc := true) hld (by simp [truthy]) ?_
      rw [elb']
      exact ExS.store haddr (evVarL k4) rfl (store_ptr_fld M1L (by omega) _)
    obtain ⟨ab3, eab3⟩ : ∃ b, b = splice ab1 8 (encodeLE 8 (ptrPack (.ptr A.next 0))) := ⟨_, rfl⟩
    have al3 : ab3.length = 80 := by rw [len8' eab3 (by omega)]; exact al1
    have e14 := exs_store_ptr (lc := lc4) (m := (M.upd ap ab1).upd L.id lb') (j := 0) (blk := ab1)
      (o := 8) (p := .ptr A.next 0) k0 (by simp [Mem.upd, Ne.symm hL2]) (by omega) (evVarL k4)
    rw [← eab3] at e14
    have hpN : ptrPack (.ptr A.next 0) < 18446744073709551616 := by
      show 1 + A.next * 4294967296 + 0 < _; omega
    let mf := ((M.upd ap ab1).upd L.id lb').upd ap ab3
    have mfx : ∀ x, x ≠ ap → x ≠ L.id → x ≠ A.next → x ≠ allocMetaBlockId → mf x = m x := by
      intro x h1 h2 h3 h4
      simp [mf, M, m1, Mem.upd, writeAllocMeta, h1, h2, h3, h4]
    have mfL : mf L.id = some lb' := by simp [mf, Mem.upd, hL2]
    refine ⟨lc4, mf, pfx _ _ _ (ExS.seq e13 (ExS.seq e14 (e15 _))), ?_, ?_⟩
    · refine ⟨ab3, by simp [mf, Mem.upd], al3, hmeta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnd', hids', ?_,
        ?_, hnx', hsum, hleb⟩
      · have : A'.blocks.head? = A.blocks.head? := by
          simp only [A']
          cases hb : A.blocks with
          | nil => rw [hb] at hLmem; cases hLmem
          | cons x xs => simp
        rw [this]; exact Fh1.upd8' eab3 (by omega) (by omega)
      · rw [hlast']; exact Fld.same' eab3 (by omega) hpN
      · exact Ft1.upd8' eab3 (by omega) (by omega)
      · exact Fb1.upd8' eab3 (by omega) (by omega)
      · exact Fx1.upd8' eab3 (by omega) (by omega)
      · exact Fs1.upd8' eab3 (by omega) (by omega)
      · show ChainAt mf (A.blocks ++ [⟨A.next, 0, cap⟩])
        refine ChainAt.snoc hch (fun i hi => ?_) (fun _ => ?_) ?_
        · have hne : A.blocks[i].id ≠ L.id := by
            rw [← hLeq]; exact ids_nodup_ne hnd (by omega) (by omega) (by omega)
          obtain ⟨q1, q2, q3⟩ := hidsA A.blocks[i] (List.getElem_mem (h := by omega))
          exact mfx _ q2 hne q1 q3
        · rw [hLeq]
          exact hLB.setNext hlb (by rw [mfL, elb']; rfl) (by intro c hc; cases hc; omega)
        · exact NB.frame (by simp [mf, M, Mem.upd, hNap, hL1.symm])
      · show readAllocMeta mf = some (A.next + 1, A.rem - (32 + cap))
        simp only [mf, M, m1]
        rw [readAllocMeta_upd hmeta, readAllocMeta_upd hL3, readAllocMeta_upd hmeta,
          readAllocMeta_upd hNmeta, readAllocMeta_upd hNmeta]
        exact hmeta'
      · intro k hk hkm
        have hk' : A.next + 1 ≤ k := by simpa [A'] using hk
        have hLk : k ≠ L.id := by have := (hids L hLmem).1; omega
        rw [mfx k (by omega) hLk (by omega) hkm]
        exact hfr k (by omega) hkm
    · refine ⟨fun x hx1 hx2 hx3 => ?_, fun b hb => ?_⟩
      · have hx4 : x ≠ A.next := by intro e; apply hx3; simp [ids, A', e]
        have hx5 : x ≠ L.id := by
          intro e; apply hx3; simp only [ids, A', List.map_append, List.mem_append]
          exact Or.inl (List.mem_map.mpr ⟨L, hLmem, e.symm⟩)
        exact mfx x hx1 hx5 hx4 hx2
      · obtain ⟨blk, hblk, hbl⟩ := hch.get hb
        obtain ⟨q1, q2, q3⟩ := hidsA b hb
        by_cases hbL : b.id = L.id
        · rw [hbL] at hblk ⊢
          rw [hlb] at hblk; cases hblk
          refine ⟨lb, lb', hlb, mfL, ?_, ?_⟩
          · rw [elb', splice8_length (by omega)]
          · rw [elb']; exact drop_splice_after (by simp; omega) (by simp)
        · exact ⟨blk, blk, hblk, by rw [mfx _ q2 hbL q1 q3]; exact hblk, rfl, rfl⟩


theorem nb_body (m : Mem) (ap : Nat) (A : Arena) (lc : Locals) (sz : Nat)
    (hA : ArenaAt m ap A) (h0 : lc 0 = some (.ptr ap 0)) (h1 : lc 1 = some (.int IntTy.u64 sz))
    (hsz : sz < 18446744073709551616) :
    match A.newBlock sz with
    | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_new_block.body
        (.ret (some .null)) ⟨lc', m, false⟩
    | some (id, A') => ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_new_block.body
        (.ret (some (.ptr id 0))) ⟨lc', m', false⟩ ∧ ArenaAt m' ap A' ∧ ArenaFrame m m' ap A A' := by
  have hA0 := hA
  obtain ⟨ab, hm, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  have hbs := Fs.2.2
  have hbud := Fb.2.2
  have hmx := Fx.2.2
  have htt := Ft.2.2
  obtain ⟨cap, hcap⟩ : ∃ c, c = (if A.blockSize < sz then sz else A.blockSize) := ⟨_, rfl⟩
  have hcap64 : cap < 18446744073709551616 := by rw [hcap]; split <;> omega
  rw [newBlock_unfold A sz cap hcap]
  have ld : ∀ (lc' : Locals) (o v : Nat), lc' 0 = some (.ptr ap 0) → Fld ab o v →
      EvE Gen.prog ⟨lc', m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) o)) (.int IntTy.u64 v) :=
    fun lc' o v h F => evLoadFld (evField0 h hm (by have := F.1; omega)) hm F
  -- nb0, nb1: cap
  let lc2 := lc.upd 2 (.int IntTy.u64 cap)
  have e0 : ExS Gen.prog ⟨lc, m, false⟩ nb0 .normal ⟨lc.upd 2 (.int IntTy.u64 A.blockSize), m, false⟩ :=
    ExS.set (ld lc 40 _ h0 Fs)
  have e1 : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.u64 A.blockSize), m, false⟩ nb1 .normal ⟨lc2, m, false⟩ := by
    have hv2 : (lc.upd 2 (.int IntTy.u64 A.blockSize)) 2 = some (.int IntTy.u64 A.blockSize) := by simp
    have hv1 : (lc.upd 2 (.int IntTy.u64 A.blockSize)) 1 = some (.int IntTy.u64 sz) := by
      rw [Locals.upd_other _ _ (by decide)]; exact h1
    have c := aevLtU64 (s := ⟨lc.upd 2 (.int IntTy.u64 A.blockSize), m, false⟩) (evVarL hv2) (evVarL hv1) hbs hsz
    by_cases hb : A.blockSize < sz
    · have : cap = sz := by rw [hcap, if_pos hb]
      have hs := ExS.set (p := Gen.prog) (s := ⟨lc.upd 2 (.int IntTy.u64 A.blockSize), m, false⟩) (i := 2) (evVarL hv1)
      simp only [Locals.upd_upd_same] at hs
      simp only [lc2, this]
      exact ExS.ite (bc := true) (gcond c hb) (truthy_boolVal true) hs
    · have : cap = A.blockSize := by rw [hcap, if_neg hb]
      simp only [lc2, this]
      exact ExS.ite (bc := false) (gcond' c hb) (truthy_boolVal false) ExS.skip
  have l0 : lc2 0 = some (.ptr ap 0) := by simp only [lc2]; rw [Locals.upd_other _ _ (by decide)]; exact h0
  have l2 : lc2 2 = some (.int IntTy.u64 cap) := by simp [lc2]
  -- nb2
  have g1 : EvE Gen.prog ⟨lc2, m, false⟩
      (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
        (.bin .gt (some IntTy.u64) (.var 2) (.load (.int IntTy.u64) (.field (.var 0) 32))))
      (boolVal (decide (A.maxSingle ≠ 0 ∧ cap > A.maxSingle))) := by
    have := evLandU64 (ld lc2 32 _ l0 Fx) (aevGtU64 (evVarL l2) (ld lc2 32 _ l0 Fx) hcap64 hmx)
    rwa [← Bool.decide_and] at this
  by_cases c1 : A.maxSingle ≠ 0 ∧ cap > A.maxSingle
  · rw [if_pos c1]
    exact ⟨lc2, by rw [nb_body_eq]; exact ExS.seq e0 (ExS.seq e1 (gseq_ret (gcond g1 c1)))⟩
  rw [if_neg c1]
  -- nb3: budget checks
  let lc3 := lc2.upd 5 (.int IntTy.u64 32)
  have m0 : lc3 0 = some (.ptr ap 0) := by simp only [lc3]; rw [Locals.upd_other _ _ (by decide)]; exact l0
  have m2 : lc3 2 = some (.int IntTy.u64 cap) := by simp only [lc3]; rw [Locals.upd_other _ _ (by decide)]; exact l2
  have m5 : lc3 5 = some (.int IntTy.u64 32) := by simp [lc3]
  have e5 : ExS Gen.prog ⟨lc2, m, false⟩ (.set 5 (.const (.int IntTy.u64 32))) .normal ⟨lc3, m, false⟩ :=
    ExS.set (EvE.const _)
  have g2 := aevLtU64 (ld lc3 24 _ m0 Fb) (evVarL m5) hbud (by decide)
  have pre : ∀ (r : Stmt) (o : Outcome) (s' : State), ExS Gen.prog ⟨lc3, m, false⟩ r o s' →
      ExS Gen.prog ⟨lc2, m, false⟩ (.seq (.set 5 (.const (.int IntTy.u64 32))) r) o s' :=
    fun r o s' h => ExS.seq e5 h
  by_cases c2 : A.budget < 32
  · rw [if_pos c2]
    exact ⟨lc3, by
      rw [nb_body_eq]
      exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1)
        (ExS.seq_ret (pre _ _ _ (gseq_ret (gcond g2 c2))))))⟩
  rw [if_neg c2]
  have bsub := aevSubU64 (ld lc3 24 _ m0 Fb) (evVarL m5) hbud (by decide) (by omega)
  have g3 := aevGtU64 (evVarL m2) bsub hcap64 (by omega)
  by_cases c3 : cap > A.budget - 32
  · rw [if_pos c3]
    exact ⟨lc3, by
      rw [nb_body_eq]
      exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1)
        (ExS.seq_ret (pre _ _ _ (gseq_skip (gcond' g2 c2) (gseq_ret (gcond g3 c3)))))))⟩
  rw [if_neg c3]
  have g4 := aevGtU64 (ld lc3 16 _ m0 Ft) (aevSubU64 bsub (evVarL m2) (by omega) hcap64 (by omega))
    htt (by omega)
  by_cases c4 : A.total > A.budget - 32 - cap
  · rw [if_pos c4]
    exact ⟨lc3, by
      rw [nb_body_eq]
      exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1)
        (ExS.seq_ret (pre _ _ _ (gseq_skip (gcond' g2 c2) (gseq_skip (gcond' g3 c3)
          (gite_ret (gcond g4 c4))))))))⟩
  rw [if_neg c4]
  have e3 : ExS Gen.prog ⟨lc2, m, false⟩ nb3 .normal ⟨lc3, m, false⟩ :=
    pre _ _ _ (gseq_skip (gcond' g2 c2) (gseq_skip (gcond' g3 c3) (gite_skip (gcond' g4 c4))))
  -- nb4
  have g5 := aevGtU64 (s := ⟨lc3, m, false⟩) (EvE.const (.int IntTy.u64 32))
    (aevSubU64 (EvE.const (.int IntTy.u64 18446744073709551615)) (evVarL m2) (by decide) hcap64
      (by omega)) (by decide) (by omega)
  by_cases c5 : 32 > Arena.u64max - cap
  · rw [if_pos c5]
    exact ⟨lc3, by
      rw [nb_body_eq]
      exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1) (ExS.seq e3
        (gseq_ret (gcond g5 (by simpa [Arena.u64max] using c5))))))⟩
  rw [if_neg c5]
  have e4 : ExS Gen.prog ⟨lc3, m, false⟩ nb4 .normal ⟨lc3, m, false⟩ := by
    exact ExS.ite (bc := false) (gcond' g5 (by simpa [Arena.u64max] using c5))
      (truthy_boolVal false) ExS.skip
  -- nb5: the user allocator
  have hsize := aevAddU64 (s := ⟨lc3, m, false⟩) (EvE.const (.int IntTy.u64 32)) (evVarL m2)
    (by decide) hcap64 (by simp [Arena.u64max] at c5; omega)
  have hstep := allocStep_meta (size := 32 + cap) hal hfr
  have hstack : stackBlockBase < 4294967295 := by decide
  by_cases c6 : 32 + cap > A.rem ∨ stackBlockBase ≤ A.next
  · rw [if_pos c6]
    rw [if_pos c6] at hstep
    have e5' := exs_alloc_dst (d := 3) hsize hstep
    simp only at e5'
    refine ⟨lc3.upd 3 .null, ?_⟩
    rw [nb_body_eq]
    exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1) (ExS.seq e3 (ExS.seq e4
      (ExS.seq e5' (gseq_ret (evLnotNull (evVarL (by simp)))))))))
  rw [if_neg c6]
  rw [if_neg c6] at hstep
  have e5' := exs_alloc_dst (d := 3) hsize hstep
  simp only at e5'
  have hv3 : (lc3.upd 3 (.ptr A.next 0)) 3 = some (.ptr A.next 0) := by simp
  have e6 : ExS Gen.prog ⟨lc3.upd 3 (.ptr A.next 0), (writeAllocMeta m (A.next + 1)
      (A.rem - (32 + cap))).upd A.next (List.replicate (32 + cap) 0), false⟩ nb6 .normal
      ⟨lc3.upd 3 (.ptr A.next 0), (writeAllocMeta m (A.next + 1)
      (A.rem - (32 + cap))).upd A.next (List.replicate (32 + cap) 0), false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (evVarL hv3)) (truthy_boolVal false) ExS.skip
  obtain ⟨lc', m', hx, hA', hF⟩ := nb_post m ap A ab (lc3.upd 3 (.ptr A.next 0)) cap hA0 hm
    (by rw [Locals.upd_other _ _ (by decide)]; exact m0)
    (by rw [Locals.upd_other _ _ (by decide)]; exact m2) hv3 hcap64
    (by omega) (by omega) (by omega)
  refine ⟨lc', m', ?_, hA', hF⟩
  rw [nb_body_eq]
  exact ExS.seq e0 (ExS.seq e1 (gseq_skip (gcond' g1 c1) (ExS.seq e3 (ExS.seq e4
    (ExS.seq e5' (ExS.seq e6 hx))))))

/-- Statement call `d = tg3__arena_new_block(arena, size)`. -/
theorem new_block_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr) (ap sz : Nat)
    (A : Arena) (hA : ArenaAt m ap A)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr ap 0, .int IntTy.u64 sz])
    (hsz : sz < 18446744073709551616) :
    match A.newBlock sz with
    | none => ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 69 args) .normal
        ⟨lc.upd d .null, m, false⟩
    | some (id, A') => ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 69 args) .normal
        ⟨lc.upd d (.ptr id 0), m', false⟩ ∧ ArenaAt m' ap A' ∧ ArenaFrame m m' ap A A' := by
  have hb := nb_body m ap A (frameLocals [0, 1] [.ptr ap 0, .int IntTy.u64 sz]) sz hA rfl rfl hsz
  split at hb
  · obtain ⟨lc', hx⟩ := hb
    exact ExS.call_dst (fn := Gen.tg3__arena_new_block) hargs rfl rfl hx
  · obtain ⟨lc', m', hx, hA', hF⟩ := hb
    exact ⟨m', ExS.call_dst (fn := Gen.tg3__arena_new_block) hargs rfl rfl hx, hA', hF⟩

/-! ## `tg3__arena_alloc` -/

def aa0 : Stmt := (.ite (.lor (.un .lnot IntTy.i32 (.var 0)) (.bin .eq (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (.ret (some (.const .null))) .skip)
def aa1 : Stmt := (.ite (.land (.load (.int IntTy.u64) (.field (.var 0) 32)) (.bin .gt (some IntTy.u64) (.var 1) (.load (.int IntTy.u64) (.field (.var 0) 32)))) (.ret (some (.const .null))) .skip)
def aa2 : Stmt := (.ite (.bin .gt (some IntTy.u64) (.var 1) (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.cast IntTy.u64 (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1)))))) (.ret (some (.const .null))) .skip)
def aa3 : Stmt := (.set 1 (.bin .band (some IntTy.u64) (.bin .add (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1))))) (.un .bnot IntTy.u64 (.cast IntTy.u64 (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1)))))))
def aa4 : Stmt := (.set 2 (.load .ptr (.field (.var 0) 8)))
def aa5 : Stmt := (.ite (.lor (.lor (.un .lnot IntTy.i32 (.var 2)) (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 2) 16)) (.load (.int IntTy.u64) (.field (.var 2) 24)))) (.bin .gt (some IntTy.u64) (.var 1) (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 2) 24)) (.load (.int IntTy.u64) (.field (.var 2) 16))))) (.seq (.call (some 2) 69 [(.var 0), (.var 1)]) (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)) .skip)
def aa6 : Stmt := (.set 3 (.index (.load .ptr (.field (.var 2) 8)) (.load (.int IntTy.u64) (.field (.var 2) 16)) 1))
def aa7 : Stmt := (.store (.int IntTy.u64) (.field (.var 2) 16) (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 2) 16))) (.cast IntTy.u64 (.var 1)))))
def aa8 : Stmt := (.ret (some (.var 3)))

theorem aa_body_eq : Gen.tg3__arena_alloc.body = (.seq aa0 (.seq aa1 (.seq aa2 (.seq aa3 (.seq aa4 (.seq aa5 (.seq aa6 (.seq aa7 aa8)))))))) := rfl

/-- `(n + 7) & ~7` is `align8 n` for `n + 7 < 2^64`. -/
theorem band_align (x : Nat) (hx : x < 18446744073709551616) :
    x &&& 18446744073709551608 = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (18446744073709551608 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by decide
  have e2 : x / 8 * 8 = x / 2 ^ 3 * 2 ^ 3 := rfl
  rw [e1, e2, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · rw [show i - 3 + 3 = i by omega]
    by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 64 ≤ i)))
      simp [h3, this]
  · simp [h3]

theorem align8_eq (n : Nat) : Arena.align8 n = (n + 7) / 8 * 8 := rfl

/-! ### `bumpLast` -/

theorem bumpLast_append (pre : List ABlock) (L : ABlock) (k : Nat) :
    Arena.bumpLast (pre ++ [L]) k = pre ++ [{ L with used := L.used + k }] := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append] at ih ⊢
      rw [show Arena.bumpLast (x :: y :: (ys ++ [L])) k = x :: Arena.bumpLast (y :: (ys ++ [L])) k
        from rfl, ih]

theorem blocks_split {bs : List ABlock} {L : ABlock} (h : bs.getLast? = some L) :
    bs = bs.dropLast ++ [L] := by
  have hne : bs ≠ [] := by intro e; subst e; simp at h
  rw [List.getLast?_eq_getLast hne] at h
  have := List.dropLast_concat_getLast hne
  rw [Option.some.inj h] at this
  exact this.symm


theorem evLoadFldPtr' {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b o : Nat} {blk : Block}
    {pb po : Nat} (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b o)) (hm : m b = some blk)
    (hf : Fld blk o (ptrPack (.ptr pb po))) (hpb : pb < 4294967296) (hpo : po < 4294967296) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) (.ptr pb po) := by
  refine EvE.load he ?_
  have h8 : o + 8 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt (by simpa using hf.2.2), ptrUnpack_pack pb po hpb hpo]
  rfl

/-- Carving `sz` bytes from the last block `L` (it has room). -/
theorem aa_bump (m : Mem) (ap : Nat) (A : Arena) (lc : Locals) (sz : Nat) (L : ABlock)
    (hA : ArenaAt m ap A) (hL : A.blocks.getLast? = some L)
    (h0 : lc 0 = some (.ptr ap 0)) (h1 : lc 1 = some (.int IntTy.u64 sz))
    (h2 : lc 2 = some (.ptr L.id 0))
    (hfit : sz ≤ L.cap - L.used) (h8 : sz % 8 = 0) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ (.seq aa6 (.seq aa7 aa8))
        (.ret (some (.ptr L.id (32 + L.used)))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap { A with blocks := Arena.bumpLast A.blocks sz } ∧
      ArenaFrame m m' ap A { A with blocks := Arena.bumpLast A.blocks sz } := by
  obtain ⟨ab, hm, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  have hLmem : L ∈ A.blocks := List.mem_of_getLast? hL
  have hsplit := blocks_split hL
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = A.blocks.dropLast := ⟨_, rfl⟩
  rw [← hpre] at hsplit
  have hlenA : A.blocks.length = pre.length + 1 := by rw [hsplit]; simp
  have hLB : BlockAt m L none := by
    have := hch pre.length (by omega)
    have e1 : A.blocks[pre.length] = L := by
      simp only [hsplit]; rw [List.getElem_append_right (by omega)]; simp
    have e2 : A.blocks[pre.length + 1]? = none := List.getElem?_eq_none (by omega)
    rw [e1, e2] at this; exact this
  obtain ⟨lb, hlb, hll, G0, G8, G16, G24, hu, hu8⟩ := hLB
  have hLid := hids L hLmem
  have hLmeta : L.id ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
  have hLap : L.id ≠ ap := hLid.2
  -- aa6
  have hbase := evLoadFldPtr' (rr := false) (evField0 (lc := lc) (m := m) h2 hlb (o := 8) (by omega))
    hlb G8 (by omega) (by decide)
  have hused := evLoadFld (evField0 (rr := false) (lc := lc) (m := m) h2 hlb (o := 16) (by omega))
    hlb G16
  have hix : EvE Gen.prog ⟨lc, m, false⟩
      (.index (.load .ptr (.field (.var 2) 8)) (.load (.int IntTy.u64) (.field (.var 2) 16)) 1)
      (.ptr L.id (32 + L.used)) :=
    EvE.index hbase hused (by simp [ptrAddN, hlb, IntTy.u64]; omega)
  have e6 : ExS Gen.prog ⟨lc, m, false⟩ aa6 .normal ⟨lc.upd 3 (.ptr L.id (32 + L.used)), m, false⟩ :=
    ExS.set hix
  let lc3 := lc.upd 3 (.ptr L.id (32 + L.used))
  have q1 : lc3 1 = some (.int IntTy.u64 sz) := by
    simp only [lc3]; rw [Locals.upd_other _ _ (by decide)]; exact h1
  have q2 : lc3 2 = some (.ptr L.id 0) := by
    simp only [lc3]; rw [Locals.upd_other _ _ (by decide)]; exact h2
  have q3 : lc3 3 = some (.ptr L.id (32 + L.used)) := by simp [lc3]
  have hcap64 := G24.2.2
  have hnew : L.used + sz < 18446744073709551616 := by omega
  have vU := aevCastU64 (aevAddU64
    (aevCastU64 (evLoadFld (evField0 (rr := false) (lc := lc3) (m := m) q2 hlb (o := 16) (by omega))
      hlb G16) G16.2.2)
    (aevCastU64 (evVarL q1) (by omega)) G16.2.2 (by omega) hnew) hnew
  have e7 := exs_store_u64 (lc := lc3) (m := m) (j := 2) (blk := lb) (o := 16)
    (v := L.used + sz) q2 hlb (by omega) vU
  obtain ⟨lb', elb'⟩ : ∃ b, b = splice lb 16 (encodeLE 8 (L.used + sz)) := ⟨_, rfl⟩
  rw [← elb'] at e7
  have e8 : ExS Gen.prog ⟨lc3, m.upd L.id lb', false⟩ aa8
      (.ret (some (.ptr L.id (32 + L.used)))) ⟨lc3, m.upd L.id lb', false⟩ := ExS.ret (evVarL q3)
  let L' : ABlock := { L with used := L.used + sz }
  have hbl : Arena.bumpLast A.blocks sz = pre ++ [L'] := by rw [hsplit, bumpLast_append]
  have hmapid : (Arena.bumpLast A.blocks sz).map ABlock.id = A.blocks.map ABlock.id := by
    rw [hbl, hsplit]; simp [L']
  have hmapcap : (Arena.bumpLast A.blocks sz).map (fun b => Arena.hdr + b.cap) =
      A.blocks.map (fun b => Arena.hdr + b.cap) := by
    rw [hbl, hsplit]; simp [L']
  have mx : ∀ x, x ≠ L.id → (m.upd L.id lb') x = m x := fun x hx => by simp [Mem.upd, hx]
  refine ⟨lc3, m.upd L.id lb', ExS.seq e6 (ExS.seq e7 e8), ?_, ?_⟩
  · refine ⟨ab, by rw [mx ap (Ne.symm hLap)]; exact hm, hlen, hmeta, ?_, ?_, Ft, Fb, Fx, Fs, ?_,
      ?_, ?_, ?_, ?_, hnx, ?_, hle⟩
    · show Fld ab 0 (ptrPack (optPtr ((Arena.bumpLast A.blocks sz).head?.map ABlock.id)))
      rw [← List.head?_map, hmapid, List.head?_map]; exact Fh
    · show Fld ab 8 (ptrPack (optPtr ((Arena.bumpLast A.blocks sz).getLast?.map ABlock.id)))
      rw [← List.getLast?_map, hmapid, List.getLast?_map]; exact Fc
    · show ChainAt (m.upd L.id lb') (Arena.bumpLast A.blocks sz)
      rw [hbl]
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hip : i < pre.length
      · have e1 : (pre ++ [L'])[i] = pre[i] := List.getElem_append_left hip
        have e2 : (pre ++ [L'])[i + 1]?.map ABlock.id = (pre ++ [L])[i + 1]?.map ABlock.id := by
          by_cases h' : i + 1 < pre.length
          · rw [List.getElem?_append_left h', List.getElem?_append_left h']
          · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            simp [show i + 1 - pre.length = 0 by omega, L']
        rw [e1, e2]
        have := hch i (by omega)
        have e3 : A.blocks[i] = pre[i] := by
          simp only [hsplit]; exact List.getElem_append_left hip
        have e4 : A.blocks[i + 1]? = (pre ++ [L])[i + 1]? := by rw [← hsplit]
        rw [e3, e4] at this
        have hne : pre[i].id ≠ L.id := by
          have := ids_nodup_ne hnd (i := i) (j := pre.length) (by omega) (by omega) (by omega)
          rw [e3] at this
          have e5 : A.blocks[pre.length] = L := by
            simp only [hsplit]; rw [List.getElem_append_right (by omega)]; simp
          rwa [e5] at this
        exact this.frame (mx _ hne)
      · have hi' : i = pre.length := by omega
        have e1 : (pre ++ [L'])[i] = L' := by
          rw [List.getElem_append_right (by omega)]; simp [hi']
        have e2 : (pre ++ [L'])[i + 1]? = none := List.getElem?_eq_none (by simp; omega)
        rw [e1, e2]
        have hl8 : 16 + 8 ≤ lb.length := by omega
        refine ⟨lb', by simp [Mem.upd, L'], by rw [len8' elb' hl8]; exact hll, ?_, ?_, ?_, ?_,
          by simp [L']; omega, by simp [L']; omega⟩
        · exact G0.upd8' elb' hl8 (by omega)
        · exact G8.upd8' elb' hl8 (by omega)
        · exact Fld.same' elb' hl8 hnew
        · exact G24.upd8' elb' hl8 (by omega)
    · show (List.map ABlock.id (Arena.bumpLast A.blocks sz)).Nodup
      rw [hmapid]; exact hnd
    · intro b hb
      have : b.id ∈ A.blocks.map ABlock.id := by
        rw [← hmapid]; exact List.mem_map_of_mem hb
      obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
      rw [← hce]; exact hids c hc
    · rw [readAllocMeta_upd hLmeta]; exact hal
    · intro k hk hkm
      have hk' : A.next ≤ k := hk
      rw [mx k (by have := hLid.1; omega)]; exact hfr k hk' hkm
    · show A.total = ((Arena.bumpLast A.blocks sz).map (fun b => Arena.hdr + b.cap)).sum
      rw [hmapcap]; exact htot
  · refine ⟨fun x hx1 hx2 hx3 => mx x ?_, fun b hb => ?_⟩
    · intro e; apply hx3
      show x ∈ (Arena.bumpLast A.blocks sz).map ABlock.id
      rw [hmapid, e]; exact List.mem_map_of_mem hLmem
    · obtain ⟨blk, hblk, hbl'⟩ := hch.get hb
      by_cases hbL : b.id = L.id
      · rw [hbL] at hblk ⊢
        rw [hlb] at hblk; cases hblk
        refine ⟨lb, lb', hlb, by simp [Mem.upd], ?_, ?_⟩
        · rw [len8' elb' (by omega)]
        · rw [elb']; exact drop_splice_after (by simp; omega) (by simp)
      · exact ⟨blk, blk, hblk, by rw [mx _ hbL]; exact hblk, rfl, rfl⟩


theorem ArenaFrame.refl (m : Mem) (ap : Nat) (A : Arena) (hch : ChainAt m A.blocks) :
    ArenaFrame m m ap A A :=
  ⟨fun _ _ _ _ => rfl, fun b hb => by
    obtain ⟨blk, h, -⟩ := hch.get hb; exact ⟨blk, blk, h, h, rfl, rfl⟩⟩

theorem ArenaFrame.trans {m m1 m2 : Mem} {ap : Nat} {A A1 A2 : Arena}
    (f1 : ArenaFrame m m1 ap A A1) (f2 : ArenaFrame m1 m2 ap A1 A2) (hids : ids A2 = ids A1)
    (hsub : ∀ b ∈ A.blocks, ∃ c ∈ A1.blocks, c.id = b.id) : ArenaFrame m m2 ap A A2 := by
  refine ⟨fun x h1 h2 h3 => ?_, fun b hb => ?_⟩
  · have h3' : x ∉ ids A1 := by rw [← hids]; exact h3
    rw [f2.1 x h1 h2 h3]
    refine f1.1 x h1 h2 (fun hx => h3' ?_)
    exact hx
  · obtain ⟨blk, blk1, e0, e1, l1, d1⟩ := f1.2 b hb
    obtain ⟨c, hc, hce⟩ := hsub b hb
    obtain ⟨blk1', blk2, e1', e2, l2, d2⟩ := f2.2 c hc
    rw [hce, e1] at e1'; cases e1'
    rw [hce] at e2
    exact ⟨blk, blk2, e0, e2, by rw [l2, l1], by rw [d2, d1]⟩

theorem ArenaAt.chain {m : Mem} {ap : Nat} {A : Arena} (h : ArenaAt m ap A) : ChainAt m A.blocks := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hch, _⟩ := h; exact hch

def resVal : Option (Nat × Nat) → Val
  | none => .null
  | some (b, o) => .ptr b o

theorem newBlock_some {A : Arena} {sz id : Nat} {A1 : Arena} (h : A.newBlock sz = some (id, A1)) :
    id = A.next ∧ sz ≤ (if A.blockSize < sz then sz else A.blockSize) ∧
    A1.blocks = A.blocks ++ [⟨id, 0, if A.blockSize < sz then sz else A.blockSize⟩] ∧
    A1.next = A.next + 1 := by
  obtain ⟨cap, hcap⟩ : ∃ c, c = (if A.blockSize < sz then sz else A.blockSize) := ⟨_, rfl⟩
  rw [newBlock_unfold A sz cap hcap] at h
  rw [← hcap]
  have hsc : sz ≤ cap := by rw [hcap]; split <;> omega
  by_cases a1 : A.maxSingle ≠ 0 ∧ cap > A.maxSingle
  · rw [if_pos a1] at h; cases h
  rw [if_neg a1] at h
  by_cases a2 : A.budget < 32
  · rw [if_pos a2] at h; cases h
  rw [if_neg a2] at h
  by_cases a3 : cap > A.budget - 32
  · rw [if_pos a3] at h; cases h
  rw [if_neg a3] at h
  by_cases a4 : A.total > A.budget - 32 - cap
  · rw [if_pos a4] at h; cases h
  rw [if_neg a4] at h
  by_cases a5 : 32 > Arena.u64max - cap
  · rw [if_pos a5] at h; cases h
  rw [if_neg a5] at h
  have hstack : stackBlockBase < 4294967295 := by decide
  by_cases a6 : 32 + cap > A.rem ∨ stackBlockBase ≤ A.next
  · rw [if_pos a6] at h; cases h
  rw [if_neg a6] at h
  cases h
  exact ⟨rfl, hsc, rfl, rfl⟩

/-- After a successful `new_block`, carve the allocation from the new block. -/
theorem aa_after_new (m : Mem) (ap : Nat) (A A1 : Arena) (lc : Locals) (sz id : Nat) (m1 : Mem)
    (hA1 : ArenaAt m1 ap A1) (hF1 : ArenaFrame m m1 ap A A1) (hnb : A.newBlock sz = some (id, A1))
    (h0 : lc 0 = some (.ptr ap 0)) (h1 : lc 1 = some (.int IntTy.u64 sz))
    (h2 : lc 2 = some (.ptr id 0)) (h8 : sz % 8 = 0) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m1, false⟩ (.seq aa6 (.seq aa7 aa8))
        (.ret (some (.ptr id (32 + 0)))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap { A1 with blocks := Arena.bumpLast A1.blocks sz } ∧
      ArenaFrame m m' ap A { A1 with blocks := Arena.bumpLast A1.blocks sz } := by
  obtain ⟨hid, hsz, hbl, -⟩ := newBlock_some hnb
  have hL : A1.blocks.getLast? = some ⟨id, 0, if A.blockSize < sz then sz else A.blockSize⟩ := by
    rw [hbl]; simp
  obtain ⟨lc', m', hx, hA', hF'⟩ := aa_bump m1 ap A1 lc sz _ hA1 hL h0 h1 h2 (by simpa using hsz) h8
  refine ⟨lc', m', hx, hA', hF1.trans hF' ?_ ?_⟩
  · simp only [ids]
    rw [hbl, bumpLast_append]; simp
  · intro b hb; exact ⟨b, by rw [hbl]; exact List.mem_append_left _ hb, rfl⟩

theorem evEqU64 {s : State} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hb : EvE Gen.prog s b (.int IntTy.u64 y)) (hx : x < 18446744073709551616)
    (hy : y < 18446744073709551616) :
    EvE Gen.prog s (.bin .eq (some IntTy.u64) a b) (boolVal (decide (x = y))) :=
  EvE.bin ha hb (by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, boolVal])

theorem ev7 {s : State} : EvE Gen.prog s
    (.cast IntTy.u64 (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1))))
    (.int IntTy.u64 7) :=
  EvE.cast (EvE.bin (EvE.const _) (EvE.const _) (by rfl)) (by rfl)

/-- **`tg3__arena_alloc` refines `Arena.alloc`.** -/
theorem aa_body (m : Mem) (ap : Nat) (A : Arena) (lc : Locals) (n : Nat)
    (hA : ArenaAt m ap A) (h0 : lc 0 = some (.ptr ap 0)) (h1 : lc 1 = some (.int IntTy.u64 n))
    (hn : n < 18446744073709551616) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_alloc.body
        (.ret (some (resVal (A.alloc n).1))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap (A.alloc n).2 ∧ ArenaFrame m m' ap A (A.alloc n).2 := by
  have hA0 := hA
  have hrefl := ArenaFrame.refl m ap A hA.chain
  obtain ⟨ab, hm, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  rw [aa_body_eq]
  -- aa0
  have g0 : EvE Gen.prog ⟨lc, m, false⟩ (.lor (.un .lnot IntTy.i32 (.var 0))
      (.bin .eq (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
      (boolVal (decide (n = 0))) :=
    EvE.lor_false (evLnotPtr (evVarL h0)) (truthy_boolVal false)
      (evEqU64 (evVarL h1) (EvE.cast (EvE.const (.int IntTy.i32 0)) (by rfl)) hn (by decide))
      (truthy_boolVal _)
  by_cases c0 : n = 0
  · have hs : A.alloc n = (none, A) := by simp [Arena.alloc, c0]
    rw [hs]
    exact ⟨lc, m, gseq_ret (gcond g0 c0), hA0, hrefl⟩
  -- aa1
  have ld : ∀ (o v : Nat), Fld ab o v →
      EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) o)) (.int IntTy.u64 v) :=
    fun o v F => evLoadFld (evField0 h0 hm (by have := F.1; omega)) hm F
  have g1 : EvE Gen.prog ⟨lc, m, false⟩
      (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
        (.bin .gt (some IntTy.u64) (.var 1) (.load (.int IntTy.u64) (.field (.var 0) 32))))
      (boolVal (decide (A.maxSingle ≠ 0 ∧ n > A.maxSingle))) := by
    have := evLandU64 (ld 32 _ Fx) (aevGtU64 (evVarL h1) (ld 32 _ Fx) hn Fx.2.2)
    rwa [← Bool.decide_and] at this
  by_cases c1 : A.maxSingle ≠ 0 ∧ n > A.maxSingle
  · have hs : A.alloc n = (none, A) := by simp [Arena.alloc, c0, c1]
    rw [hs]
    exact ⟨lc, m, gseq_skip (gcond' g0 c0) (gseq_ret (gcond g1 c1)), hA0, hrefl⟩
  -- aa2
  have g2 := aevGtU64 (s := ⟨lc, m, false⟩) (evVarL h1)
    (aevSubU64 (EvE.const (.int IntTy.u64 18446744073709551615)) ev7 (by decide) (by decide)
      (by decide)) hn (by decide)
  by_cases c2 : n > Arena.u64max - 7
  · have hs : A.alloc n = (none, A) := by simp [Arena.alloc, c0, c1, c2]
    rw [hs]
    exact ⟨lc, m, gseq_skip (gcond' g0 c0) (gseq_skip (gcond' g1 c1)
      (gseq_ret (gcond g2 (by simpa [Arena.u64max] using c2)))), hA0, hrefl⟩
  have c2' : n ≤ 18446744073709551608 := by simp [Arena.u64max] at c2; omega
  -- aa3: size = align8 n
  let sz := Arena.align8 n
  have hsz : sz = (n + 7) / 8 * 8 := rfl
  have hsz64 : sz < 18446744073709551616 := by omega
  have hsz8 : sz % 8 = 0 := by omega
  have g3 : EvE Gen.prog ⟨lc, m, false⟩ (.bin .band (some IntTy.u64)
      (.bin .add (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.bin .sub (some IntTy.u32)
        (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1)))))
      (.un .bnot IntTy.u64 (.cast IntTy.u64 (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 8))
        (.const (.int IntTy.u32 1)))))) (.int IntTy.u64 sz) := by
    have ha := aevAddU64 (s := ⟨lc, m, false⟩) (evVarL h1) ev7 hn (by decide) (by omega)
    have hb : EvE Gen.prog ⟨lc, m, false⟩ (.un .bnot IntTy.u64 (.cast IntTy.u64 (.bin .sub
        (some IntTy.u32) (.const (.int IntTy.u32 8)) (.const (.int IntTy.u32 1)))))
        (.int IntTy.u64 18446744073709551608) := EvE.un ev7 (by rfl)
    refine EvE.bin ha hb ?_
    have hx : n + 7 < 18446744073709551616 := by omega
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt hx]
    rw [band_align _ hx]; exact hsz.symm
  let lc1 := lc.upd 1 (.int IntTy.u64 sz)
  have e3 : ExS Gen.prog ⟨lc, m, false⟩ aa3 .normal ⟨lc1, m, false⟩ := ExS.set g3
  have k0 : lc1 0 = some (.ptr ap 0) := by
    simp only [lc1]; rw [Locals.upd_other _ _ (by decide)]; exact h0
  have k1 : lc1 1 = some (.int IntTy.u64 sz) := by simp [lc1]
  have hpre : ∀ (r : Stmt) (o : Outcome) (s' : State),
      ExS Gen.prog ⟨lc1, m, false⟩ r o s' →
      ExS Gen.prog ⟨lc, m, false⟩ (.seq aa0 (.seq aa1 (.seq aa2 (.seq aa3 r)))) o s' :=
    fun r o s' h => gseq_skip (gcond' g0 c0) (gseq_skip (gcond' g1 c1)
      (gseq_skip (gcond' g2 (by simpa [Arena.u64max] using c2)) (ExS.seq e3 h)))
  -- aa4: the current block
  have hcur := evLoadFldPtr (evField0 (rr := false) (lc := lc1) k0 hm (o := 8) (by omega)) hm Fc
    (by intro c hc
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hc
        have := (hids L (List.mem_of_getLast? hL)).1; omega)
  let lc2 := lc1.upd 2 (optPtr (A.blocks.getLast?.map ABlock.id))
  have e4 : ExS Gen.prog ⟨lc1, m, false⟩ aa4 .normal ⟨lc2, m, false⟩ := ExS.set hcur
  have l0 : lc2 0 = some (.ptr ap 0) := by
    simp only [lc2]; rw [Locals.upd_other _ _ (by decide)]; exact k0
  have l1 : lc2 1 = some (.int IntTy.u64 sz) := by
    simp only [lc2]; rw [Locals.upd_other _ _ (by decide)]; exact k1
  -- the new-block path, shared by "no block" and "no room"
  have newPath : ∀ (cond : Expr), EvE Gen.prog ⟨lc2, m, false⟩ cond (boolVal true) →
      (A.alloc n = match A.newBlock sz with
        | none => (none, A)
        | some (id, A1) => (some (id, 32), { A1 with blocks := Arena.bumpLast A1.blocks sz })) →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ (.seq aa0 (.seq aa1 (.seq aa2 (.seq aa3 (.seq aa4
          (.seq (.ite cond (.seq (.call (some 2) 69 [(.var 0), (.var 1)])
            (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)) .skip)
          (.seq aa6 (.seq aa7 aa8))))))))
          (.ret (some (resVal (A.alloc n).1))) ⟨lc', m', false⟩ ∧
        ArenaAt m' ap (A.alloc n).2 ∧ ArenaFrame m m' ap A (A.alloc n).2 := by
    intro cond hc hs
    rw [hs]
    have hargs : EvArgs Gen.prog ⟨lc2, m, false⟩ [.var 0, .var 1] [.ptr ap 0, .int IntTy.u64 sz] :=
      EvArgs.cons (evVarL l0) (EvArgs.cons (evVarL l1) EvArgs.nil)
    have hcall := new_block_call lc2 m 2 _ ap sz A hA0 hargs hsz64
    have hv : ∀ v, (lc2.upd 2 v) 2 = some v := fun v => Locals.upd_same _ _ _
    cases hnb : A.newBlock sz with
    | none =>
      rw [hnb] at hcall
      exact ⟨lc2.upd 2 .null, m, hpre _ _ _ (ExS.seq e4 (ExS.seq_ret (ExS.ite (bc := true) hc
        (truthy_boolVal true) (ExS.seq hcall (gite_ret (evLnotNull (evVarL (hv _)))))))),
        hA0, hrefl⟩
    | some p =>
      obtain ⟨id, A1⟩ := p
      rw [hnb] at hcall
      obtain ⟨m1, hx1, hA1, hF1⟩ := hcall
      have q0 : (lc2.upd 2 (.ptr id 0)) 0 = some (.ptr ap 0) := by
        rw [Locals.upd_other _ _ (by decide)]; exact l0
      have q1 : (lc2.upd 2 (.ptr id 0)) 1 = some (.int IntTy.u64 sz) := by
        rw [Locals.upd_other _ _ (by decide)]; exact l1
      obtain ⟨lc', m', hx, hA', hF'⟩ := aa_after_new m ap A A1 (lc2.upd 2 (.ptr id 0)) sz id m1
        hA1 hF1 hnb q0 q1 (hv _) hsz8
      exact ⟨lc', m', hpre _ _ _ (ExS.seq e4 (ExS.seq (ExS.ite (bc := true) hc
        (truthy_boolVal true) (ExS.seq hx1 (gite_skip (evLnotPtr (evVarL (hv _))))))
        hx)), hA', hF'⟩
  cases hL : A.blocks.getLast? with
  | none =>
    have hv2 : lc2 2 = some .null := by simp [lc2, hL, optPtr]
    have hc : EvE Gen.prog ⟨lc2, m, false⟩ (.lor (.lor (.un .lnot IntTy.i32 (.var 2))
        (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.var 2) 24))))
        (.bin .gt (some IntTy.u64) (.var 1) (.bin .sub (some IntTy.u64)
          (.load (.int IntTy.u64) (.field (.var 2) 24))
          (.load (.int IntTy.u64) (.field (.var 2) 16))))) (boolVal true) :=
      EvE.lor_true (EvE.lor_true (evLnotNull (evVarL hv2)) (truthy_boolVal true))
        (truthy_boolVal true)
    have hs : A.alloc n = match A.newBlock sz with
        | none => (none, A)
        | some (id, A1) => (some (id, 32), { A1 with blocks := Arena.bumpLast A1.blocks sz }) := by
      simp only [Arena.alloc, c0, c1, c2, if_false, hL]; rfl
    exact newPath _ hc hs
  | some L =>
    have hLmem : L ∈ A.blocks := List.mem_of_getLast? hL
    have hv2 : lc2 2 = some (.ptr L.id 0) := by simp [lc2, hL, optPtr]
    have hsplit := blocks_split hL
    have hpos := List.length_pos_of_mem hLmem
    have hLB : BlockAt m L none := by
      have := hch (A.blocks.length - 1) (by omega)
      have e1 : A.blocks[A.blocks.length - 1] = L := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hL
        exact Option.some.inj hL
      rw [e1, show A.blocks.length - 1 + 1 = A.blocks.length by omega,
        List.getElem?_eq_none (Nat.le_refl _)] at this
      exact this
    obtain ⟨lb, hlb, hll, G0, G8, G16, G24, hu, hu8⟩ := hLB
    have lu := evLoadFld (evField0 (rr := false) (lc := lc2) (m := m) hv2 hlb (o := 16) (by omega))
      hlb G16
    have lcap := evLoadFld (evField0 (rr := false) (lc := lc2) (m := m) hv2 hlb (o := 24) (by omega))
      hlb G24
    have gA := aevGtU64 lu lcap G16.2.2 G24.2.2
    have hcap64 := G24.2.2
    have gB := aevGtU64 (evVarL l1) (aevSubU64 lcap lu G24.2.2 G16.2.2 hu) hsz64 (by omega)
    have hc : EvE Gen.prog ⟨lc2, m, false⟩ (.lor (.lor (.un .lnot IntTy.i32 (.var 2))
        (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.var 2) 24))))
        (.bin .gt (some IntTy.u64) (.var 1) (.bin .sub (some IntTy.u64)
          (.load (.int IntTy.u64) (.field (.var 2) 24))
          (.load (.int IntTy.u64) (.field (.var 2) 16))))) (boolVal (decide (sz > L.cap - L.used))) :=
      EvE.lor_false (EvE.lor_false (evLnotPtr (evVarL hv2)) (truthy_boolVal false)
        (gcond' gA (by omega)) (truthy_boolVal false)) (truthy_boolVal false) gB (truthy_boolVal _)
    by_cases cf : sz > L.cap - L.used
    · have hs : A.alloc n = match A.newBlock sz with
          | none => (none, A)
          | some (id, A1) => (some (id, 32), { A1 with blocks := Arena.bumpLast A1.blocks sz }) := by
        have : ¬ (L.used ≤ L.cap ∧ sz ≤ L.cap - L.used) := by omega
        simp only [Arena.alloc, c0, c1, c2, if_false, hL, decide_eq_true_eq]
        rw [if_neg this]; rfl
      exact newPath _ (gcond hc cf) hs
    · have hs : A.alloc n = (some (L.id, 32 + L.used), { A with blocks := Arena.bumpLast A.blocks sz }) := by
        have : L.used ≤ L.cap ∧ sz ≤ L.cap - L.used := ⟨hu, by omega⟩
        simp only [Arena.alloc, c0, c1, c2, if_false, hL, decide_eq_true_eq]
        rw [if_pos this]; rfl
      rw [hs]
      obtain ⟨lc', m', hx, hA', hF'⟩ := aa_bump m ap A lc2 sz L hA0 hL l0 l1 hv2 (by omega) hsz8
      exact ⟨lc', m', hpre _ _ _ (ExS.seq e4 (ExS.seq (ExS.ite (bc := false) (gcond' hc cf)
        (truthy_boolVal false) ExS.skip) hx)), hA', hF'⟩

/-- Statement call `d = tg3__arena_alloc(arena, n)`. -/
theorem arena_alloc_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr) (ap n : Nat)
    (A : Arena) (hA : ArenaAt m ap A)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr ap 0, .int IntTy.u64 n])
    (hn : n < 18446744073709551616) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 70 args) .normal
        ⟨lc.upd d (resVal (A.alloc n).1), m', false⟩ ∧
      ArenaAt m' ap (A.alloc n).2 ∧ ArenaFrame m m' ap A (A.alloc n).2 := by
  obtain ⟨lc', m', hx, hA', hF⟩ := aa_body m ap A (frameLocals [0, 1] [.ptr ap 0, .int IntTy.u64 n])
    n hA rfl rfl hn
  exact ⟨m', ExS.call_dst (fn := Gen.tg3__arena_alloc) hargs rfl rfl hx, hA', hF⟩


/-! ## Facts about allocation results, for callers -/

theorem ChainAt.last {m : Mem} {bs : List ABlock} {L : ABlock} (hch : ChainAt m bs)
    (hL : bs.getLast? = some L) : BlockAt m L none := by
  have hLmem : L ∈ bs := List.mem_of_getLast? hL
  have hpos := List.length_pos_of_mem hLmem
  have := hch (bs.length - 1) (by omega)
  have e1 : bs[bs.length - 1] = L := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hL
    exact Option.some.inj hL
  rw [e1, show bs.length - 1 + 1 = bs.length by omega,
    List.getElem?_eq_none (Nat.le_refl _)] at this
  exact this

theorem ChainAt.frame_ids {m m' : Mem} {bs : List ABlock} (hch : ChainAt m bs)
    (h : ∀ b ∈ bs, m' b.id = m b.id) : ChainAt m' bs :=
  fun i hi => (hch i hi).frame (h _ (List.getElem_mem hi))

theorem bumpLast_ids (bs : List ABlock) (k : Nat) :
    (Arena.bumpLast bs k).map ABlock.id = bs.map ABlock.id := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      show (x :: Arena.bumpLast (y :: ys) k).map ABlock.id = _
      rw [List.map_cons, ih]; rfl

theorem alloc_none_state {A : Arena} {n : Nat} (h : (A.alloc n).1 = none) : (A.alloc n).2 = A := by
  unfold Arena.alloc at h ⊢
  by_cases c0 : n = 0
  · simp [c0]
  by_cases c1 : A.maxSingle ≠ 0 ∧ n > A.maxSingle
  · simp [c0, c1]
  by_cases c2 : n > Arena.u64max - 7
  · simp [c0, c1, c2]
  simp only [c0, c1, c2, if_false] at h ⊢
  cases hL : A.blocks.getLast? with
  | none =>
    simp only [hL] at h ⊢
    cases hn : A.newBlock (Arena.align8 n) with
    | none => rfl
    | some p => rw [hn] at h; cases h
  | some L =>
    simp only [hL] at h ⊢
    by_cases hf : L.used ≤ L.cap ∧ Arena.align8 n ≤ L.cap - L.used
    · simp [hf] at h
    · simp only [decide_eq_true_eq, hf, decide_false, Bool.false_eq_true, if_false] at h ⊢
      cases hn : A.newBlock (Arena.align8 n) with
      | none => rfl
      | some p => rw [hn] at h; cases h

theorem getLast_snoc {α} {l : List α} {a : α} : (l ++ [a]).getLast? = some a := by simp

/-- Shape of a successful allocation in the spec. -/
theorem alloc_some_spec {A : Arena} {n b o : Nat} (h : (A.alloc n).1 = some (b, o)) :
    ∃ L, (A.alloc n).2.blocks.getLast? = some L ∧ L.id = b ∧
      Arena.align8 n ≤ L.used ∧ o = 32 + (L.used - Arena.align8 n) ∧
      (∀ x ∈ ids (A.alloc n).2, x ∈ ids A ∨ x = A.next) := by
  unfold Arena.alloc at h ⊢
  by_cases c0 : n = 0
  · simp [c0] at h
  by_cases c1 : A.maxSingle ≠ 0 ∧ n > A.maxSingle
  · simp [c0, c1] at h
  by_cases c2 : n > Arena.u64max - 7
  · simp [c0, c1, c2] at h
  simp only [c0, c1, c2, if_false] at h ⊢
  have newCase : ∀ id A1, A.newBlock (Arena.align8 n) = some (id, A1) →
      (some (id, Arena.hdr) : Option (Nat × Nat)) = some (b, o) →
      ∃ L, (Arena.bumpLast A1.blocks (Arena.align8 n)).getLast? = some L ∧ L.id = b ∧
        Arena.align8 n ≤ L.used ∧ o = 32 + (L.used - Arena.align8 n) ∧
        (∀ x ∈ (Arena.bumpLast A1.blocks (Arena.align8 n)).map ABlock.id,
          x ∈ ids A ∨ x = A.next) := by
    intro id A1 hnb heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hid, -, hbl, -⟩ := newBlock_some hnb
    rw [hbl, bumpLast_append]
    refine ⟨_, getLast_snoc, rfl, by simp, by simp [Arena.hdr], ?_⟩
    intro x hx
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by rw [hx, hid])
  cases hL : A.blocks.getLast? with
  | none =>
    simp only [hL] at h ⊢
    cases hn : A.newBlock (Arena.align8 n) with
    | none => rw [hn] at h; cases h
    | some p =>
      obtain ⟨id, A1⟩ := p
      rw [hn] at h
      simp only [Bool.false_eq_true, if_false] at h ⊢
      exact newCase id A1 hn h
  | some L =>
    simp only [hL] at h ⊢
    by_cases hf : L.used ≤ L.cap ∧ Arena.align8 n ≤ L.cap - L.used
    · simp only [hf, decide_true, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      have hb := bumpLast_append A.blocks.dropLast L (Arena.align8 n)
      rw [← blocks_split hL] at hb
      refine ⟨{ L with used := L.used + Arena.align8 n }, by rw [hb]; exact getLast_snoc, rfl,
        by simp, by simp [Arena.hdr], fun x hx => Or.inl ?_⟩
      have : x ∈ (Arena.bumpLast A.blocks (Arena.align8 n)).map ABlock.id := hx
      rwa [bumpLast_ids] at this
    · simp only [decide_eq_true_eq, hf, decide_false, Bool.false_eq_true, if_false] at h ⊢
      cases hn : A.newBlock (Arena.align8 n) with
      | none => rw [hn] at h; cases h
      | some p =>
        obtain ⟨id, A1⟩ := p
        rw [hn] at h
        exact newCase id A1 hn h

/-- The region handed out by a successful allocation. -/
theorem alloc_region {m' : Mem} {ap : Nat} {A : Arena} {n b o : Nat}
    (hA' : ArenaAt m' ap (A.alloc n).2) (h : (A.alloc n).1 = some (b, o)) :
    ∃ blk, m' b = some blk ∧ 32 ≤ o ∧ o + n ≤ blk.length ∧ o % 8 = 0 ∧
      b ∈ ids (A.alloc n).2 ∧ b ≠ ap ∧ b ≠ allocMetaBlockId := by
  obtain ⟨L, hL, hid, hle, ho, -⟩ := alloc_some_spec h
  obtain ⟨_, _, _, hmeta, _, _, _, _, _, _, hch, _, hids, _, _, hnx, _⟩ := hA'
  obtain ⟨blk, hm, hl, -, -, -, -, hu, hu8⟩ := hch.last hL
  have hLmem := List.mem_of_getLast? hL
  have hn8 : n ≤ Arena.align8 n := by rw [align8_eq]; omega
  have ha8 : Arena.align8 n % 8 = 0 := by rw [align8_eq]; omega
  refine ⟨blk, hid ▸ hm, by omega, by omega, by omega, hid ▸ List.mem_map_of_mem hLmem,
    hid ▸ (hids L hLmem).2, ?_⟩
  have := (hids L hLmem).1
  rw [← hid]; simp [allocMetaBlockId]; omega

/-- A block outside the arena stays outside after an allocation. -/
theorem alloc_foreign {m : Mem} {ap : Nat} {A : Arena} {n x : Nat} {blk : Block}
    (hA : ArenaAt m ap A) (hm : m x = some blk) (hx : x ∉ ids A) (hxm : x ≠ allocMetaBlockId) :
    x ∉ ids (A.alloc n).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr, _⟩ := hA
  intro hin
  cases hr : (A.alloc n).1 with
  | none => rw [alloc_none_state hr] at hin; exact hx hin
  | some p =>
    obtain ⟨b, o⟩ := p
    obtain ⟨-, -, -, -, -, hsub⟩ := alloc_some_spec hr
    rcases hsub x hin with h | h
    · exact hx h
    · rw [hfr x (by omega) hxm] at hm; cases hm

/-- Writing a block outside the arena keeps the arena. -/
theorem ArenaAt.upd_foreign {m : Mem} {ap : Nat} {A : Arena} {x : Nat} {blk blk' : Block}
    (hA : ArenaAt m ap A) (hm : m x = some blk) (hxa : x ≠ ap) (hxm : x ≠ allocMetaBlockId)
    (hx : x ∉ ids A) : ArenaAt (m.upd x blk') ap A := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  have hxn : x < A.next := by
    refine Nat.lt_of_not_le (fun hc => ?_)
    rw [hfr x hc hxm] at hm; cases hm
  refine ⟨ab, by simp [Mem.upd, Ne.symm hxa, hab], hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs,
    hch.frame_ids (fun b hb => ?_), hnd, hids, by rw [readAllocMeta_upd hxm]; exact hal,
    fun k hk hkm => ?_, hnx, htot, hle⟩
  · have : b.id ≠ x := fun e => hx (e ▸ List.mem_map_of_mem hb)
    simp [Mem.upd, this]
  · have : k ≠ x := by omega
    simp [Mem.upd, this]; exact hfr k hk hkm

/-- Writing into the payload (offset ≥ 32) of an arena block keeps the arena. -/
theorem ArenaAt.upd_payload {m : Mem} {ap : Nat} {A : Arena} {b : Nat} {blk : Block}
    {o : Nat} {bs : Block} (hA : ArenaAt m ap A) (hb : b ∈ ids A) (hm : m b = some blk)
    (ho : 32 ≤ o) (hl : o + bs.length ≤ blk.length) : ArenaAt (m.upd b (splice blk o bs)) ap A := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
  have hBa := (hids B hB).2
  have hBm : B.id ≠ allocMetaBlockId := by
    have := (hids B hB).1; simp [allocMetaBlockId]; omega
  refine ⟨ab, by simp [Mem.upd, Ne.symm hBa, hab], hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs,
    fun i hi => ?_, hnd, hids, by rw [readAllocMeta_upd hBm]; exact hal,
    fun k hk hkm => ?_, hnx, htot, hle⟩
  · by_cases he : A.blocks[i].id = B.id
    · obtain ⟨blk0, hm0, hl0, G0, G8, G16, G24, hu, hu8⟩ := hch i hi
      rw [he, hm] at hm0; cases hm0
      refine ⟨splice blk o bs, by simp [Mem.upd, he], by rw [splice_length _ _ _ hl]; exact hl0,
        G0.splice_other hl (by omega), G8.splice_other hl (by omega),
        G16.splice_other hl (by omega), G24.splice_other hl (by omega), hu, hu8⟩
    · exact (hch i hi).frame (by simp [Mem.upd, he])
  · have : k ≠ B.id := by have := (hids B hB).1; omega
    simp [Mem.upd, this]; exact hfr k hk hkm


/-! ## Allocated payload is preserved -/

/-- Every byte that was handed out from an old block (`[32, 32 + used)`) is unchanged. -/
def ArenaKeep (m m' : Mem) (A : Arena) : Prop :=
  ∀ B ∈ A.blocks, ∀ blk, m B.id = some blk → ∃ blk', m' B.id = some blk' ∧
    blk'.length = blk.length ∧ ∀ i, 32 ≤ i → i < 32 + B.used → blk'[i]? = blk[i]?

theorem ArenaKeep.refl (m : Mem) (A : Arena) : ArenaKeep m m A :=
  fun _ _ blk h => ⟨blk, h, rfl, fun _ _ _ => rfl⟩

theorem ArenaFrame.keep {m m' : Mem} {ap : Nat} {A A' : Arena} (h : ArenaFrame m m' ap A A') :
    ArenaKeep m m' A := by
  intro B hB blk hm
  obtain ⟨b0, b1, h0, h1, hl, hd⟩ := h.2 B hB
  rw [hm] at h0; cases h0
  refine ⟨b1, h1, hl, fun i hi _ => ?_⟩
  have := congrArg (fun l => l[i - 32]?) hd
  simp only [List.getElem?_drop] at this
  rwa [show 32 + (i - 32) = i by omega] at this

theorem ArenaKeep.trans {m1 m2 m3 : Mem} {A A2 : Arena} (h1 : ArenaKeep m1 m2 A)
    (h2 : ArenaKeep m2 m3 A2) (hsub : ∀ B ∈ A.blocks, ∃ C ∈ A2.blocks, C.id = B.id ∧ B.used ≤ C.used) :
    ArenaKeep m1 m3 A := by
  intro B hB blk hm
  obtain ⟨blk2, hm2, hl2, he2⟩ := h1 B hB blk hm
  obtain ⟨C, hC, hid, hu⟩ := hsub B hB
  obtain ⟨blk3, hm3, hl3, he3⟩ := h2 C hC blk2 (hid ▸ hm2)
  rw [hid] at hm3
  exact ⟨blk3, hm3, by rw [hl3, hl2], fun i a b => by rw [he3 i a (by omega), he2 i a b]⟩

theorem ArenaKeep.of_eq {m1 m2 m3 : Mem} {A : Arena} (h1 : ArenaKeep m1 m2 A)
    (h : ∀ B ∈ A.blocks, m3 B.id = m2 B.id) : ArenaKeep m1 m3 A := by
  intro B hB blk hm
  obtain ⟨blk2, hm2, hl2, he2⟩ := h1 B hB blk hm
  exact ⟨blk2, by rw [h B hB]; exact hm2, hl2, he2⟩

/-- Writing past `32 + used` of the block being written keeps the old payload. -/
theorem ArenaKeep.splice_after {m : Mem} {A : Arena} {b o : Nat} {blk : Block} {bs : Block}
    (hm : m b = some blk) (hl : o + bs.length ≤ blk.length)
    (ho : ∀ B ∈ A.blocks, B.id = b → 32 + B.used ≤ o) :
    ArenaKeep m (m.upd b (splice blk o bs)) A := by
  intro B hB blk0 hm0
  by_cases he : B.id = b
  · rw [he, hm] at hm0; cases hm0
    refine ⟨splice blk o bs, by simp [Mem.upd, he], splice_length _ _ _ hl, fun i hi hi2 => ?_⟩
    rw [splice_getElem? _ _ _ hl, if_pos (by have := ho B hB he; omega)]
  · exact ⟨blk0, by simp [Mem.upd, he, hm0], rfl, fun _ _ _ => rfl⟩

theorem ids_nodup_eq {A : Arena} {B C : ABlock} (hnd : (ids A).Nodup) (hB : B ∈ A.blocks)
    (hC : C ∈ A.blocks) (h : B.id = C.id) : B = C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
  by_cases hij : i = j
  · subst hij; rfl
  · exact absurd h (ids_nodup_ne hnd hi hj hij)

/-- The slice handed out lies past every old allocation in its block. -/
theorem alloc_fresh_slice {m : Mem} {ap : Nat} {A : Arena} {n b o : Nat} (hA : ArenaAt m ap A)
    (h : (A.alloc n).1 = some (b, o)) : ∀ B ∈ A.blocks, B.id = b → 32 + B.used ≤ o := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnd, hids, _⟩ := hA
  intro B hB hBb
  unfold Arena.alloc at h
  by_cases c0 : n = 0
  · simp [c0] at h
  by_cases c1 : A.maxSingle ≠ 0 ∧ n > A.maxSingle
  · simp [c0, c1] at h
  by_cases c2 : n > Arena.u64max - 7
  · simp [c0, c1, c2] at h
  simp only [c0, c1, c2, if_false] at h
  have newCase : ∀ id A1, A.newBlock (Arena.align8 n) = some (id, A1) →
      (some (id, Arena.hdr) : Option (Nat × Nat)) = some (b, o) → False := by
    intro id A1 hnb heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨hid, -, -, -⟩ := newBlock_some hnb
    have := (hids B hB).1; omega
  cases hL : A.blocks.getLast? with
  | none =>
    simp only [hL] at h
    cases hn : A.newBlock (Arena.align8 n) with
    | none => rw [hn] at h; cases h
    | some p =>
      obtain ⟨id, A1⟩ := p
      rw [hn] at h
      simp only [Bool.false_eq_true, if_false] at h
      exact (newCase id A1 hn h).elim
  | some L =>
    simp only [hL] at h
    by_cases hf : L.used ≤ L.cap ∧ Arena.align8 n ≤ L.cap - L.used
    · simp only [hf, decide_true, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := ids_nodup_eq hnd hB (List.mem_of_getLast? hL) hBb
      subst this; simp [Arena.hdr]
    · simp only [decide_eq_true_eq, hf, decide_false, Bool.false_eq_true, if_false] at h
      cases hn : A.newBlock (Arena.align8 n) with
      | none => rw [hn] at h; cases h
      | some p =>
        obtain ⟨id, A1⟩ := p
        rw [hn] at h
        exact (newCase id A1 hn h).elim

/-- Old blocks survive an allocation with `used` not decreasing. -/
theorem alloc_sub (A : Arena) (n : Nat) :
    ∀ B ∈ A.blocks, ∃ C ∈ (A.alloc n).2.blocks, C.id = B.id ∧ B.used ≤ C.used := by
  have bump : ∀ (bs : List ABlock) k, ∀ B ∈ bs, ∃ C ∈ Arena.bumpLast bs k, C.id = B.id ∧ B.used ≤ C.used := by
    intro bs k
    induction bs with
    | nil => intro B hB; cases hB
    | cons x xs ih =>
      intro B hB
      cases xs with
      | nil =>
        simp at hB; subst hB
        exact ⟨_, List.mem_singleton_self _, rfl, by simp⟩
      | cons y ys =>
        rcases List.mem_cons.mp hB with h | h
        · subst h; exact ⟨B, List.mem_cons_self .., rfl, Nat.le_refl _⟩
        · obtain ⟨C, hC, h1, h2⟩ := ih B h
          exact ⟨C, List.mem_cons_of_mem _ hC, h1, h2⟩
  intro B hB
  cases hr : (A.alloc n).1 with
  | none => rw [alloc_none_state hr]; exact ⟨B, hB, rfl, Nat.le_refl _⟩
  | some p =>
    unfold Arena.alloc at hr ⊢
    by_cases c0 : n = 0
    · simp [c0] at hr
    by_cases c1 : A.maxSingle ≠ 0 ∧ n > A.maxSingle
    · simp [c0, c1] at hr
    by_cases c2 : n > Arena.u64max - 7
    · simp [c0, c1, c2] at hr
    simp only [c0, c1, c2, if_false] at hr ⊢
    have newCase : ∀ id A1, A.newBlock (Arena.align8 n) = some (id, A1) →
        ∃ C ∈ Arena.bumpLast A1.blocks (Arena.align8 n), C.id = B.id ∧ B.used ≤ C.used := by
      intro id A1 hnb
      obtain ⟨-, -, hbl, -⟩ := newBlock_some hnb
      exact bump _ _ B (by rw [hbl]; exact List.mem_append_left _ hB)
    cases hL : A.blocks.getLast? with
    | none =>
      simp only [hL, Bool.false_eq_true, if_false]
      cases hn : A.newBlock (Arena.align8 n) with
      | none => exact ⟨B, hB, rfl, Nat.le_refl _⟩
      | some q => obtain ⟨id, A1⟩ := q; exact newCase id A1 hn
    | some L =>
      simp only [hL]
      by_cases hf : L.used ≤ L.cap ∧ Arena.align8 n ≤ L.cap - L.used
      · simp only [hf, decide_true, if_true]
        exact bump _ _ B hB
      · simp only [decide_eq_true_eq, hf, decide_false, Bool.false_eq_true, if_false]
        cases hn : A.newBlock (Arena.align8 n) with
        | none => exact ⟨B, hB, rfl, Nat.le_refl _⟩
        | some q => obtain ⟨id, A1⟩ := q; exact newCase id A1 hn


/-! ## Rewriting a block above a given offset -/

/-- `blk'` has the length of `blk` and the same bytes below `k`. -/
def Agree (blk blk' : Block) (k : Nat) : Prop :=
  blk'.length = blk.length ∧ ∀ i, i < k → blk'[i]? = blk[i]?

theorem Agree.refl (blk : Block) (k : Nat) : Agree blk blk k := ⟨rfl, fun _ _ => rfl⟩

theorem Agree.trans {a b c : Block} {k : Nat} (h1 : Agree a b k) (h2 : Agree b c k) : Agree a c k :=
  ⟨by rw [h2.1, h1.1], fun i hi => by rw [h2.2 i hi, h1.2 i hi]⟩

theorem Agree.mono {a b : Block} {k k' : Nat} (h : Agree a b k) (hk : k' ≤ k) : Agree a b k' :=
  ⟨h.1, fun i hi => h.2 i (by omega)⟩

theorem Agree.splice {blk bs : Block} {o k : Nat} (hl : o + bs.length ≤ blk.length) (hk : k ≤ o) :
    Agree blk (splice blk o bs) k :=
  ⟨splice_length _ _ _ hl, fun i hi => by rw [splice_getElem? _ _ _ hl, if_pos (by omega)]⟩

theorem Fld.agree {blk blk' : Block} {o v : Nat} (hf : Fld blk o v) (h : Agree blk blk' (o + 8)) :
    Fld blk' o v := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨by rw [h.1]; exact h1, ?_, h3⟩
  rw [← h2]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 _ (by omega)
  · rfl

/-- Changing an arena block only above its header keeps the arena. -/
theorem ArenaAt.upd_agree {m : Mem} {ap : Nat} {A : Arena} {b : Nat} {blk blk' : Block}
    (hA : ArenaAt m ap A) (hb : b ∈ ids A) (hm : m b = some blk) (hag : Agree blk blk' 32) :
    ArenaAt (m.upd b blk') ap A := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
  have hBa := (hids B hB).2
  have hBm : B.id ≠ allocMetaBlockId := by
    have := (hids B hB).1; simp [allocMetaBlockId]; omega
  refine ⟨ab, by simp [Mem.upd, Ne.symm hBa, hab], hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs,
    fun i hi => ?_, hnd, hids, by rw [readAllocMeta_upd hBm]; exact hal,
    fun k hk hkm => ?_, hnx, htot, hle⟩
  · by_cases he : A.blocks[i].id = B.id
    · obtain ⟨blk0, hm0, hl0, G0, G8, G16, G24, hu, hu8⟩ := hch i hi
      rw [he, hm] at hm0; cases hm0
      refine ⟨blk', by simp [Mem.upd, he], by rw [hag.1]; exact hl0,
        G0.agree (hag.mono (by omega)), G8.agree (hag.mono (by omega)),
        G16.agree (hag.mono (by omega)), G24.agree (hag.mono (by omega)), hu, hu8⟩
    · exact (hch i hi).frame (by simp [Mem.upd, he])
  · have : k ≠ B.id := by have := (hids B hB).1; omega
    simp [Mem.upd, this]; exact hfr k hk hkm

/-- Changing a block only at or above `o`, past every old allocation in it,
    keeps the old payload. -/
theorem ArenaKeep.upd_agree {m : Mem} {A : Arena} {b o : Nat} {blk blk' : Block}
    (hm : m b = some blk) (hag : Agree blk blk' o)
    (ho : ∀ B ∈ A.blocks, B.id = b → 32 + B.used ≤ o) :
    ArenaKeep m (m.upd b blk') A := by
  intro B hB blk0 hm0
  by_cases he : B.id = b
  · rw [he, hm] at hm0; cases hm0
    exact ⟨blk', by simp [Mem.upd, he], hag.1, fun i _ hi2 =>
      hag.2 i (by have := ho B hB he; omega)⟩
  · exact ⟨blk0, by simp [Mem.upd, he, hm0], rfl, fun _ _ _ => rfl⟩

/-- Writing a block outside the arena keeps the old payload. -/
theorem ArenaKeep.upd_foreign {m : Mem} {A : Arena} {x : Nat} {blk' : Block} (hx : x ∉ ids A) :
    ArenaKeep m (m.upd x blk') A := by
  intro B hB blk0 hm0
  have : B.id ≠ x := fun e => hx (e ▸ List.mem_map_of_mem hB)
  exact ⟨blk0, by simp [Mem.upd, this, hm0], rfl, fun _ _ _ => rfl⟩

theorem ArenaKeep.comp {m1 m2 m3 : Mem} {A : Arena} (h1 : ArenaKeep m1 m2 A)
    (h2 : ArenaKeep m2 m3 A) : ArenaKeep m1 m3 A :=
  h1.trans h2 (fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩)


end GlTF.C.Proofs
