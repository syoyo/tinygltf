/-
  T3: `tg3__arena_strdup` and `tg3__arena_destroy` over the arena invariant
  of `GlTF.C.Proofs.T3Arena`.

  * `strdup_body`: copying `len` bytes plus a NUL into a fresh
    `Arena.alloc (len + 1)` slice; nothing outside the arena changes and
    bytes already handed out are kept.
  * `destroy_body`: every block of the chain and then the arena struct are
    given back to the user allocator (`free`); nothing else changes.
-/
import GlTF.C.Proofs.T3DataUriGlue

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## `tg3__arena_strdup` -/

theorem strdup_body_eq : Gen.tg3__arena_strdup.body =
    .seq (.ite (.un .lnot IntTy.i32 (.var 1)) (.ret (some (.const .null))) .skip)
      (.seq (.call (some 3) 70 [(.var 0), (.bin .add (some IntTy.u64) (.var 2)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1))))])
        (.seq (.ite (.un .lnot IntTy.i32 (.var 3)) (.ret (some (.const .null))) .skip)
          (.seq (.ite (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.memcpy (.var 3) (.var 1) (.var 2)) .skip)
            (.seq (.store (.int IntTy.i8) (.index (.var 3) (.var 2) 1)
                (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
              (.ret (some (.var 3))))))) := rfl

/-- `tg3__arena_strdup(arena, NULL, len)` returns `NULL` and changes nothing. -/
theorem strdup_null (m : Mem) (lc : Locals) (h1 : lc 1 = some .null) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_strdup.body (.ret (some .null)) ⟨lc, m, false⟩ := by
  rw [strdup_body_eq]
  exact gseq_ret (evLnotNull (evVarL h1))

/-- **`tg3__arena_strdup` refines `Arena.alloc (len + 1)`** and the slice holds
    the `len` source bytes followed by a NUL. -/
theorem strdup_body (m : Mem) (ap : Nat) (A : Arena) (lc : Locals) (sb so len : Nat)
    (sblk : Block) (hA : ArenaAt m ap A)
    (h0 : lc 0 = some (.ptr ap 0)) (h1 : lc 1 = some (.ptr sb so))
    (h2 : lc 2 = some (.int IntTy.u64 len))
    (hs : m sb = some sblk) (hsl : so + len ≤ sblk.length)
    (hlen : len + 1 < 18446744073709551616)
    (hsf : sb ≠ ap ∧ sb ≠ allocMetaBlockId ∧ sb ∉ ids A) :
    let r := A.alloc (len + 1)
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_strdup.body
        (.ret (some (resVal r.1))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap r.2 ∧ ArenaKeep m m' A ∧
      (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids r.2 → m' x = m x) ∧
      (∀ b o, r.1 = some (b, o) → ∃ ob, m' b = some ob ∧ o + (len + 1) ≤ ob.length ∧
        (ob.drop o).take (len + 1) = (sblk.drop so).take len ++ [0]) := by
  intro r
  rw [strdup_body_eq]
  have hc1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
      (.int IntTy.u64 1) := EvE.cast (EvE.const _) (by rfl)
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0), (.bin .add (some IntTy.u64) (.var 2)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))))] [.ptr ap 0, .int IntTy.u64 (len + 1)] :=
    EvArgs.cons (evVarL h0) (EvArgs.cons (aevAddU64 (evVarL h2) hc1 (by omega) (by decide) hlen)
      EvArgs.nil)
  obtain ⟨m1, hx1, hA1, hF1⟩ := arena_alloc_call lc m 3 _ ap (len + 1) A hA hargs hlen
  have hsb1 : sb ∉ ids r.2 := alloc_foreign hA hs hsf.2.2 hsf.2.1
  have hm1_s : m1 sb = some sblk := by rw [hF1.1 sb hsf.1 hsf.2.1 hsb1]; exact hs
  have hite1 : ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 1)) (.ret (some (.const .null))) .skip) .normal
      ⟨lc, m, false⟩ := gite_skip (evLnotPtr (evVarL h1))
  let l3 := lc.upd 3 (resVal r.1)
  have k1 : l3 1 = some (.ptr sb so) := by simp [l3, Locals.upd, h1]
  have k2 : l3 2 = some (.int IntTy.u64 len) := by simp [l3, Locals.upd, h2]
  cases hr : r.1 with
  | none =>
    have hst : r.2 = A := alloc_none_state hr
    have k3 : l3 3 = some .null := by simp [l3, Locals.upd, hr, resVal]
    refine ⟨l3, m1, ExS.seq hite1 (ExS.seq hx1 (gseq_ret (evLnotNull (evVarL k3)))), hA1,
      hF1.keep, fun x a b c => hF1.1 x a b c, fun b o h => by cases h⟩
  | some p =>
    obtain ⟨b, o⟩ := p
    obtain ⟨ob, hm1_b, ho32, hol, -, hb_ids, hb_ap, hb_meta⟩ := alloc_region hA1 hr
    have hsb_b : sb ≠ b := fun e => hsb1 (e ▸ hb_ids)
    have k3 : l3 3 = some (.ptr b o) := by simp [l3, Locals.upd, hr, resVal]
    let bytes := (sblk.drop so).take len
    have hbl : bytes.length = len := by simp [bytes]; omega
    have hrd : readBytes m1 sb so len = .ok bytes := by
      simp only [readBytes, hm1_s, if_pos hsl]; rfl
    let m2 := m1.upd b (splice ob o bytes)
    have hl1 : o + bytes.length ≤ ob.length := by omega
    have hmc : ExS Gen.prog ⟨l3, m1, false⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.memcpy (.var 3) (.var 1) (.var 2)) .skip) .normal ⟨l3, m2, false⟩ := by
      have hgt := aevGtU64 (s := ⟨l3, m1, false⟩) (evVarL k2)
        (EvE.cast (EvE.const _) evalCast_u64_i32_zero) (by omega) (by decide)
      by_cases hl0 : len > 0
      · refine ExS.ite (bc := true) hgt (by simp [truthy_boolVal, hl0]) ?_
        refine ExS.memcpy (evVarL k3) (evVarL k1) (evVarL k2) rfl ?_
        simp only [memcpyMem, hsb_b.symm, false_and, if_false, hrd]
        exact writeBytes_eq m1 b o ob hm1_b bytes hl1
      · have h0' : len = 0 := by omega
        refine ExS.ite (bc := false) hgt (by simp [truthy_boolVal, hl0]) ?_
        have : bytes = [] := by simp [bytes, h0']
        have hsp : splice ob o bytes = ob := by
          rw [this]; simp [splice]
        have : m2 = m1 := by simp only [m2, hsp]; exact mem_upd_of_eq m1 b ob hm1_b
        rw [this]; exact ExS.skip
    have hm2_b : m2 b = some (splice ob o bytes) := by simp [m2, Mem.upd]
    have hsl2 : (splice ob o bytes).length = ob.length := splice_length _ _ _ hl1
    have hidx : EvE Gen.prog ⟨l3, m2, false⟩ (.index (.var 3) (.var 2) 1) (.ptr b (o + len)) := by
      refine EvE.index (evVarL k3) (evVarL k2) ?_
      simp [IntTy.u64, ptrAddN, hm2_b, hsl2]; omega
    have hst : C.store m2 (.int IntTy.i8) (.ptr b (o + len)) (.int IntTy.i8 0) =
        .ok (m2.upd b (splice (splice ob o bytes) (o + len) [(0 : Nat).toUInt8])) :=
      store_i8_byte m2 b (o + len) _ hm2_b 0 (by omega) (by decide)
    have hfin : splice (splice ob o bytes) (o + len) [(0 : Nat).toUInt8] =
        splice ob o (bytes ++ [0]) := by
      have h0u : ((0 : Nat).toUInt8) = (0 : UInt8) := by simp
      rw [h0u, ← hbl]
      exact splice_append ob o bytes [0] (by simp; omega)
    rw [hfin, show m2.upd b (splice ob o (bytes ++ [0])) = m1.upd b (splice ob o (bytes ++ [0])) by
      simp only [m2, Mem.upd_upd]] at hst
    let m3 := m1.upd b (splice ob o (bytes ++ [0]))
    have hstore : ExS Gen.prog ⟨l3, m2, false⟩ (.store (.int IntTy.i8) (.index (.var 3) (.var 2) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal ⟨l3, m3, false⟩ :=
      ExS.store hidx (EvE.cast (EvE.const _) evalCast_i8_i32_zero) rfl hst
    have hl3 : o + (bytes ++ [0]).length ≤ ob.length := by simp; omega
    refine ⟨l3, m3, ExS.seq hite1 (ExS.seq hx1 (ExS.seq (gite_skip (evLnotPtr (evVarL k3)))
        (ExS.seq hmc (ExS.seq hstore (by simpa [resVal] using ExS.ret (evVarL k3)))))), ?_, ?_, ?_, ?_⟩
    · exact hA1.upd_payload hb_ids hm1_b ho32 hl3
    · exact hF1.keep.comp (ArenaKeep.splice_after hm1_b hl3 (alloc_fresh_slice hA hr))
    · intro x a c d
      have : x ≠ b := fun e => d (e ▸ hb_ids)
      simp only [m3, Mem.upd, this, if_false]; exact hF1.1 x a c d
    · intro b' o' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨splice ob o (bytes ++ [0]), by simp [m3, Mem.upd], by
        rw [splice_length _ _ _ hl3]; omega, ?_⟩
      have := splice_inside ob o (bytes ++ [0]) hl3
      simpa [hbl] using this

/-! ## `tg3__arena_destroy` -/

theorem destroy_body_eq : Gen.tg3__arena_destroy.body =
    .seq (.ite (.un .lnot IntTy.i32 (.var 0)) (.ret none) .skip)
      (.seq (.set 1 (.load .ptr (.field (.var 0) 0)))
        (.seq Gen.tg3__arena_destroy_loop0 (.free (.var 0) (.const (.int IntTy.u64 80))))) := rfl

theorem destroy_loop_eq : Gen.tg3__arena_destroy_loop0 =
    .loop (.ite (.var 1) (.seq (.set 2 (.load .ptr (.field (.var 1) 0)))
      (.seq (.free (.var 1) (.bin .add (some IntTy.u64) (.const (.int IntTy.u64 32))
          (.load (.int IntTy.u64) (.field (.var 1) 24))))
        (.set 1 (.var 2)))) .brk) .skip := rfl

/-- Memory `mm` with the blocks `xs` freed. -/
def memEraseAll (mm : Mem) (xs : List Nat) : Mem := fun x => if x ∈ xs then none else mm x

theorem nat_le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h; simp
    · have := ih h; simp; omega

theorem ChainAt.tail {mm : Mem} {b : ABlock} {bs : List ABlock} (h : ChainAt mm (b :: bs)) :
    ChainAt mm bs := fun i hi => by
  have := h (i + 1) (by simp; omega)
  simpa using this

theorem ChainAt.head {mm : Mem} {b : ABlock} {bs : List ABlock} (h : ChainAt mm (b :: bs)) :
    BlockAt mm b (bs.head?.map ABlock.id) := by
  have := h 0 (by simp)
  cases bs <;> simpa using this

/-- The `while (block)` loop frees the rest of the chain. -/
theorem destroy_loop (bs : List ABlock) : ∀ (lc : Locals) (mm : Mem),
    ChainAt mm bs → (bs.map ABlock.id).Nodup →
    (∀ b ∈ bs, b.id < 4294967295 ∧ 32 + b.cap < 18446744073709551616) →
    lc 1 = some (optPtr (bs.head?.map ABlock.id)) →
    ∃ lc', ExS Gen.prog ⟨lc, mm, false⟩ Gen.tg3__arena_destroy_loop0 .normal
      ⟨lc', memEraseAll mm (bs.map ABlock.id), false⟩ ∧ lc' 0 = lc 0 := by
  induction bs with
  | nil =>
    intro lc mm _ _ _ h1
    refine ⟨lc, ?_, rfl⟩
    have he : memEraseAll mm [] = mm := by funext x; simp [memEraseAll]
    rw [List.map_nil, he, destroy_loop_eq]
    refine ExS.loop_brk (ExS.ite (bc := false) (EvE.var (by simpa [optPtr] using h1)) rfl ExS.brk)
  | cons b rest ih =>
    intro lc mm hch hnd hb h1
    obtain ⟨blk, hm, hl, G0, -, -, G24, -, -⟩ := hch.head
    obtain ⟨hbid, hbcap⟩ := hb b (List.mem_cons_self ..)
    have hnd' : (rest.map ABlock.id).Nodup := (List.nodup_cons.mp hnd).2
    have hbn : b.id ∉ rest.map ABlock.id := (List.nodup_cons.mp hnd).1
    have h1' : lc 1 = some (.ptr b.id 0) := by simpa [optPtr] using h1
    have hnx : EvE Gen.prog ⟨lc, mm, false⟩ (.load .ptr (.field (.var 1) 0))
        (optPtr (rest.head?.map ABlock.id)) := by
      refine evLoadFldPtr (evField0 h1' hm (by omega)) hm G0 ?_
      intro c hc
      cases rest with
      | nil => cases hc
      | cons y ys =>
        simp at hc; subst hc
        exact (hb y (by simp)).1
    let l2 := lc.upd 2 (optPtr (rest.head?.map ABlock.id))
    have k1 : l2 1 = some (.ptr b.id 0) := by simp [l2, Locals.upd, h1']
    have hsz : EvE Gen.prog ⟨l2, mm, false⟩ (.bin .add (some IntTy.u64) (.const (.int IntTy.u64 32))
        (.load (.int IntTy.u64) (.field (.var 1) 24))) (.int IntTy.u64 (32 + b.cap)) :=
      aevAddU64 (EvE.const _) (evLoadFld (evField0 k1 hm (by omega)) hm G24) (by decide)
        G24.2.2 hbcap
    have hfree : ExS Gen.prog ⟨l2, mm, false⟩ (.free (.var 1) (.bin .add (some IntTy.u64)
        (.const (.int IntTy.u64 32)) (.load (.int IntTy.u64) (.field (.var 1) 24)))) .normal
        ⟨l2, mm.erase b.id, false⟩ :=
      ExS.free (evVarL k1) hsz rfl (by simp [allocMetaBlockId]; omega) hm hl
    let l3 := l2.upd 1 (optPtr (rest.head?.map ABlock.id))
    have hset1 : ExS Gen.prog ⟨l2, mm.erase b.id, false⟩ (.set 1 (.var 2)) .normal
        ⟨l3, mm.erase b.id, false⟩ := ExS.set (EvE.var (by simp [l2, Locals.upd]))
    have hch' : ChainAt (mm.erase b.id) rest :=
      hch.tail.frame_ids (fun c hc => by
        have : c.id ≠ b.id := fun e => hbn (e ▸ List.mem_map_of_mem hc)
        simp [Mem.erase, this])
    obtain ⟨lc', hrest, hl0⟩ := ih l3 (mm.erase b.id) hch' hnd'
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (by simp [l3, Locals.upd])
    have heq : memEraseAll (mm.erase b.id) (rest.map ABlock.id) =
        memEraseAll mm ((b :: rest).map ABlock.id) := by
      funext x
      by_cases hx : x = b.id
      · subst hx; simp [memEraseAll, Mem.erase]
      · simp [memEraseAll, Mem.erase, hx]
    rw [heq] at hrest
    refine ⟨lc', ?_, by rw [hl0]; simp [l3, l2, Locals.upd]⟩
    have hrest' := hrest
    rw [destroy_loop_eq] at hrest' ⊢
    refine ExS.loop_next (ExS.ite (bc := true) (EvE.var h1') rfl
      (ExS.seq (ExS.set hnx) (ExS.seq hfree hset1))) (Or.inl rfl) ExS.skip hrest'

/-- **`tg3__arena_destroy`** gives every block of the chain, then the arena
    struct, back to the allocator; no other block changes. -/
theorem destroy_body (m : Mem) (ap : Nat) (A : Arena) (lc : Locals) (hA : ArenaAt m ap A)
    (h0 : lc 0 = some (.ptr ap 0)) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__arena_destroy.body .normal
      ⟨lc', fun x => if x = ap ∨ x ∈ ids A then none else m x, false⟩ := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := hA
  rw [destroy_body_eq]
  have hhd : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 0) 0))
      (optPtr (A.blocks.head?.map ABlock.id)) :=
    evLoadFldPtr (evField0 h0 hab (by omega)) hab Fh (by
      intro c hc
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hc
      have := (hids B (List.mem_of_mem_head? hB)).1; omega)
  let l1 := lc.upd 1 (optPtr (A.blocks.head?.map ABlock.id))
  have hcap : ∀ b ∈ A.blocks, b.id < 4294967295 ∧ 32 + b.cap < 18446744073709551616 := by
    intro b hb
    refine ⟨by have := (hids b hb).1; omega, ?_⟩
    have hsum : Arena.hdr + b.cap ≤ (A.blocks.map (fun b => Arena.hdr + b.cap)).sum :=
      nat_le_sum_of_mem (List.mem_map_of_mem (f := fun b => Arena.hdr + b.cap) hb)
    have := Fb.2.2
    simp only [Arena.hdr] at hsum htot
    omega
  obtain ⟨lc', hloop, hl0⟩ := destroy_loop A.blocks l1 m hch hnd hcap (by simp [l1, Locals.upd])
  have hap : ap ∉ ids A := fun h => by
    obtain ⟨B, hB, e⟩ := List.mem_map.mp h
    exact (hids B hB).2 e
  have hmab : memEraseAll m (ids A) ap = some ab := by simp [memEraseAll, hap, hab]
  have k0 : lc' 0 = some (.ptr ap 0) := by rw [hl0]; simp [l1, Locals.upd, h0]
  have hfree : ExS Gen.prog ⟨lc', memEraseAll m (ids A), false⟩ (.free (.var 0)
      (.const (.int IntTy.u64 80))) .normal ⟨lc', (memEraseAll m (ids A)).erase ap, false⟩ :=
    ExS.free (evVarL k0) (EvE.const _) rfl hmeta hmab hlen
  have hfin : (memEraseAll m (ids A)).erase ap = fun x => if x = ap ∨ x ∈ ids A then none else m x := by
    funext x
    by_cases hx : x = ap
    · subst hx; simp [Mem.erase]
    · simp [Mem.erase, memEraseAll, hx]
  refine ⟨lc', ExS.seq (ExS.ite (bc := false) (evLnotPtr (evVarL h0)) (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.set hhd) (ExS.seq hloop (hfin ▸ hfree)))⟩

end GlTF.C.Proofs
