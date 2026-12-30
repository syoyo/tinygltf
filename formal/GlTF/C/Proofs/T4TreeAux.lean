/-
  T4 JSON tree parser: shared helper functions used by the tree proofs.

  - `tg3json__init_value` (102): initialise a 24-byte value cell as null.
  - `tg3json__parser_alloc` (103): bounded allocation through the parser.
  - `tg3json__grow_cap` (104): capacity growth loop.
  - `tg3json__grow_parser` (105): realloc-with-copy through the parser.

  The statements below match the generated bodies in `GlTF/C/Gen.lean`
  exactly (including store types and return values).
-/
import GlTF.C.Proofs.T4TreeCtx
import GlTF.C.Proofs.T4ValueFree

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Small shared helpers -/

/-- Field offset from an arbitrary pointer expression. -/
theorem evFieldShift {lc : Locals} {m : Mem} {rr : Bool} {e : Expr}
    {b q off : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b q)) (hm : m b = some blk)
    (ho : q + off ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field e off) (.ptr b (q + off)) := by
  refine EvE.field he ?_
  simp only [ptrAddN, hm]
  rw [if_pos ho]

/-- Load a 64-bit field at offset `o` through local 0 = `ptr pp 0`. -/
theorem evLoadU64Field0 {lc : Locals} {m : Mem} {rr : Bool} {pp : Nat} {V : PV}
    {o v : Nat} (h0 : lc 0 = some (.ptr pp 0)) (hm : m pp = some V.enc)
    (hf : Fld V.enc o v) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load (.int IntTy.u64) (.field (.var 0) o))
      (.int IntTy.u64 v) := by
  have hfe : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) o) (.ptr pp (0 + o)) :=
    evFieldShift (he := EvE.var (s := ⟨lc, m, rr⟩) (i := 0) h0) hm (by
      have hlen : V.enc.length = 104 := PV.enc_length V
      have := hf.1; omega)
  rw [Nat.zero_add] at hfe
  exact evLoadFld hfe hm hf

/-- `value->u.string.ptr` (offset 8) in the generated `init_value` body:
    two zero-offset member selections through the union. -/
theorem evField8Chain {lc : Locals} {m : Mem} {rr : Bool} {ob oo o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (ho : oo + 8 + o ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.field (.field (.var 0) 8) 0) o)
      (.ptr ob (oo + 8 + o)) := by
  have h1 : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) 8) (.ptr ob (oo + 8)) :=
    evFieldShift (he := EvE.var (s := ⟨lc, m, rr⟩) (i := 0) h0) hm (by omega)
  have h2 : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.field (.var 0) 8) 0)
      (.ptr ob (oo + 8 + 0)) :=
    evFieldShift (he := h1) hm (by omega)
  have h2' : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.field (.var 0) 8) 0)
      (.ptr ob (oo + 8)) := by simpa using h2
  exact evFieldShift (he := h2') hm (by omega)

/-- Store a 64-bit integer at an arbitrary pointer expression. -/
theorem exsStoreU64At {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {v : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.u64 v))
    (hro : ro = false) (hm : m b = some blk) (hq : q + 8 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store (.int IntTy.u64) addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 8 v)), ro⟩ := by
  refine ExS.store ha hv hro ?_
  exact store_u64_fld hm hq v

/-- Store a pointer at an arbitrary pointer expression. -/
theorem exsStorePtrAt {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {p : Val}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE p)
    (hro : ro = false) (hm : m b = some blk) (hq : q + 8 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store .ptr addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 8 (ptrPack p))), ro⟩ := by
  refine ExS.store ha hv hro ?_
  exact store_ptr_fld hm hq p

/-- A constant zero cast to `u32`. -/
theorem evConstCastU32Zero (s : State) :
    EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int IntTy.u32 0) :=
  EvE.cast (EvE.const _) evalCast_u32_i32_zero

/-- A constant zero cast to `u64`. -/
theorem evConstCastU64Zero (s : State) :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int IntTy.u64 0) :=
  EvE.cast (EvE.const _) evalCast_u64_i32_zero

/-- A small constant cast to `u64`. -/
theorem evConstCastU64Small (s : State) (n : Nat) (hn : n < 2147483648) :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ n)))
      (.int IntTy.u64 n) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_small n hn)

/-! ### `tg3json__init_value` (102) -/

def ivG0 : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 0)) (.ret none) .skip
def ivS1 : Stmt := .store (.int ⟨32, false⟩) (.field (.var 0) 0)
  (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
def ivS2 : Stmt := .store .ptr (.field (.field (.field (.var 0) 8) 0) 0) (.const .null)
def ivS3 : Stmt := .store (.int ⟨64, false⟩) (.field (.field (.field (.var 0) 8) 0) 8)
  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))

theorem init_value_body_eq : Gen.tg3json__init_value.body =
    .seq ivG0 (.seq ivS1 (.seq ivS2 ivS3)) := rfl

/-- Post-call memory of `init_value`. -/
def initValueMem (m : Mem) (ob oo : Nat) (blk : Block) : Mem :=
  m.upd ob (splice (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0))
    (oo + 16) (encodeLE 8 0))

/-- **`tg3json__init_value`** writes `type = 0`, `u.string.ptr = NULL`,
    `u.string.len = 0` into the 24-byte value cell at `(ob, oo)` and returns
    normally (void).  Only block `ob` changes, by exactly those three stores. -/
theorem init_value_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) (hmeta : ob ≠ allocMetaBlockId) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__init_value.body .normal
      ⟨lc', initValueMem m ob oo blk, false⟩ ∧ lc' = lc := by
  let blk1 : Block := splice blk oo (encodeLE 4 0)
  let blk2 : Block := splice blk1 (oo + 8) (encodeLE 8 0)
  let blk3 : Block := splice blk2 (oo + 16) (encodeLE 8 0)
  let m1 : Mem := m.upd ob blk1
  let m2 : Mem := m.upd ob blk2
  let m3 : Mem := m.upd ob blk3
  have hlen1 : blk1.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]
  have hlen2 : blk2.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega), hlen1]
  have hlen3 : blk3.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega), hlen2]
  have hm1 : m1 ob = some blk1 := by simp [m1, Mem.upd]
  have hm2 : m2 ob = some blk2 := by simp [m2, Mem.upd]
  have hm3 : m3 ob = some blk3 := by simp [m3, Mem.upd]
  have g0 : ExS Gen.prog ⟨lc, m, false⟩ ivG0 .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var (s := ⟨lc, m, false⟩) (i := 0) h0))
      (truthy_boolVal false) ExS.skip
  have haddr1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr ob oo) :=
    evFieldShift (he := EvE.var (s := ⟨lc, m, false⟩) (i := 0) h0) hm (by omega)
  have s1 : ExS Gen.prog ⟨lc, m, false⟩ ivS1 .normal ⟨lc, m1, false⟩ :=
    exsStoreU32At haddr1 (evConstCastU32Zero ⟨lc, m, false⟩) rfl hm (by omega)
  have haddr2 : EvE Gen.prog ⟨lc, m1, false⟩
      (.field (.field (.field (.var 0) 8) 0) 0) (.ptr ob (oo + 8)) := by
    have h := evField8Chain (rr := false) (o := 0) h0 hm1 (by omega)
    simpa using h
  have s2 : ExS Gen.prog ⟨lc, m1, false⟩ ivS2 .normal ⟨lc, m2, false⟩ := by
    have hs := exsStorePtrAt (lc := lc) (m := m1) (ro := false)
      (addrE := (.field (.field (.field (.var 0) 8) 0) 0)) (valE := (.const .null))
      haddr2 (EvE.const (s := ⟨lc, m1, false⟩) .null) rfl hm1 (by omega)
    simpa [ivS2, m2, m1, blk2, ptrPack] using hs
  have haddr3 : EvE Gen.prog ⟨lc, m2, false⟩
      (.field (.field (.field (.var 0) 8) 0) 8) (.ptr ob (oo + 16)) := by
    have h := evField8Chain (rr := false) (o := 8) h0 hm2 (by omega)
    rw [show oo + 8 + 8 = oo + 16 by omega] at h
    exact h
  have s3 : ExS Gen.prog ⟨lc, m2, false⟩ ivS3 .normal ⟨lc, m3, false⟩ := by
    have hs := exsStoreU64At (lc := lc) (m := m2) (ro := false)
      (addrE := (.field (.field (.field (.var 0) 8) 0) 8))
      (valE := (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      haddr3 (evConstCastU64Zero ⟨lc, m2, false⟩) rfl hm2 (by omega)
    simpa [ivS3, m3, m2, m1, blk3, IntTy.u64] using hs
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__init_value.body .normal
      ⟨lc, m3, false⟩ := by
    rw [init_value_body_eq]
    exact ExS.seq g0 (ExS.seq s1 (ExS.seq s2 s3))
  exact ⟨lc, by simpa [m3, m2, m1, blk3, blk2, blk1, initValueMem] using hbody, rfl⟩

/-- After `init_value` the cell holds a null value. -/
theorem init_value_ValAt_null {m : Mem} {ob oo : Nat} {blk : Block}
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hmeta : ob ≠ allocMetaBlockId) :
    ValAt (initValueMem m ob oo blk) ob oo .null [] := by
  let blk1 : Block := splice blk oo (encodeLE 4 0)
  let blk2 : Block := splice blk1 (oo + 8) (encodeLE 8 0)
  let blk3 : Block := splice blk2 (oo + 16) (encodeLE 8 0)
  have hlen1 : blk1.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]
  have hlen2 : blk2.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega), hlen1]
  have hlen3 : blk3.length = blk.length := by
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega), hlen2]
  have hmem : initValueMem m ob oo blk ob = some blk3 := by
    simp [initValueMem, Mem.upd, blk1, blk2, blk3]
  have hf1 : Fld32 blk1 oo 0 :=
    Fld32.splice_same (blk := blk) (o := oo) (v := 0) (by omega) (by decide)
  have hf2 : Fld32 blk2 oo 0 := by
    refine Fld32.splice_other (o := oo + 8) (o' := oo) (w := 0)
      (bs := encodeLE 8 0) hf1 ?_ ?_
    · simp [encodeLE_length]; omega
    · left; omega
  have hf3 : Fld32 blk3 oo 0 := by
    refine Fld32.splice_other (o := oo + 16) (o' := oo) (w := 0)
      (bs := encodeLE 8 0) hf2 ?_ ?_
    · simp [encodeLE_length]; omega
    · left; omega
  exact ValAt.null hmem hmeta (by omega) hf3

/-- `init_value` changes no block other than the value block itself. -/
theorem init_value_mem_other {m : Mem} {ob oo : Nat} {blk : Block} {x : Nat}
    (hx : x ≠ ob) : initValueMem m ob oo blk x = m x := by
  simp [initValueMem, Mem.upd, hx]

/-! ### `tg3json__grow_cap` (104) -/

def gcStart : Stmt := .set 2 (.cond
  (.bin .gt (some ⟨64, false⟩) (.var 0) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.var 0) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 8))))

def gcLBody : Stmt := (.ite (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
  (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) sbA_div)
      (.seq (.set 2 (.var 1)) .brk) .skip)
    (.set 2 (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))))))
  .brk)

theorem gc_loop_eq : Gen.tg3json__grow_cap_loop0 = .loop gcLBody .skip := rfl

theorem grow_cap_body_eq : Gen.tg3json__grow_cap.body =
    .seq gcStart (.seq Gen.tg3json__grow_cap_loop0 (.ret (some (.var 2)))) := rfl

/-- The capacity growth loop terminates; starting from a positive `nc < 2^64`
    it returns a `nc' ≥ nc` with `needed ≤ nc'`, and it does not change a
    `nc` that is already ≥ `needed`. -/
theorem gc_loop (m : Mem) (lc : Locals) (needed nc : Nat)
    (hn : needed < 18446744073709551616)
    (hnc : nc < 18446744073709551616) (hpos : 0 < nc)
    (h1 : lc 1 = some (.int IntTy.u64 needed))
    (h2 : lc 2 = some (.int IntTy.u64 nc)) :
    ∃ nc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_cap_loop0 .normal
        ⟨lc.upd 2 (.int IntTy.u64 nc'), m, false⟩ ∧
      needed ≤ nc' ∧ nc ≤ nc' ∧ nc' < 18446744073709551616 ∧
      (needed ≤ nc → nc' = nc) ∧ nc' ≤ max nc (2 * needed) := by
  have aux : ∀ k (needed nc : Nat) (lc : Locals), needed - nc ≤ k →
      needed < 18446744073709551616 → nc < 18446744073709551616 → 0 < nc →
      lc 1 = some (.int IntTy.u64 needed) →
      lc 2 = some (.int IntTy.u64 nc) →
      ∃ nc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_cap_loop0 .normal
          ⟨lc.upd 2 (.int IntTy.u64 nc'), m, false⟩ ∧
        needed ≤ nc' ∧ nc ≤ nc' ∧ nc' < 18446744073709551616 ∧
        (needed ≤ nc → nc' = nc) ∧ nc' ≤ max nc (2 * needed) := by
    intro k
    induction k with
    | zero =>
      intro needed nc lc hk hn hnc hpos h1 h2
      have hle : needed ≤ nc := by omega
      have hltcond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
          (boolVal (decide (nc < needed))) :=
        aevLtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 2) h2)
          (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hnc hn
      have hbody : ExS Gen.prog ⟨lc, m, false⟩ gcLBody .brk ⟨lc, m, false⟩ :=
        ExS.ite (bc := false) (gcond' hltcond (by omega)) (truthy_boolVal false) ExS.brk
      refine ⟨nc, ?_, hle, Nat.le_refl _, hnc, fun _ => rfl, by omega⟩
      have hupd : lc.upd 2 (.int IntTy.u64 nc) = lc := sbA_upd_self lc 2 _ h2
      rw [gc_loop_eq, hupd]
      exact ExS.loop_brk hbody
    | succ k ih =>
      intro needed nc lc hk hn hnc hpos h1 h2
      have hltcond : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
          (boolVal (decide (nc < needed))) :=
        aevLtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 2) h2)
          (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hnc hn
      by_cases hge : needed ≤ nc
      · have hbody : ExS Gen.prog ⟨lc, m, false⟩ gcLBody .brk ⟨lc, m, false⟩ :=
          ExS.ite (bc := false) (gcond' hltcond (by omega)) (truthy_boolVal false) ExS.brk
        refine ⟨nc, ?_, hge, Nat.le_refl _, hnc, fun _ => rfl, by omega⟩
        have hupd : lc.upd 2 (.int IntTy.u64 nc) = lc := sbA_upd_self lc 2 _ h2
        rw [gc_loop_eq, hupd]
        exact ExS.loop_brk hbody
      · have hltcondT : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1)) (boolVal true) :=
          gcond hltcond (by omega)
        have hgtcond : EvE Gen.prog ⟨lc, m, false⟩
            (.bin .gt (some ⟨64, false⟩) (.var 2) sbA_div)
            (boolVal (decide (nc > 9223372036854775807))) :=
          aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 2) h2)
            (sbA_evdiv ⟨lc, m, false⟩) hnc (by decide)
        by_cases hbig : nc > 9223372036854775807
        · have hinner : ExS Gen.prog ⟨lc, m, false⟩
              (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) sbA_div)
                (.seq (.set 2 (.var 1)) .brk) .skip)
              .brk ⟨lc.upd 2 (.int IntTy.u64 needed), m, false⟩ :=
            ExS.ite (bc := true) (gcond hgtcond hbig) (truthy_boolVal true)
              (ExS.seq (ExS.set (i := 2) (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1)) ExS.brk)
          have hbody : ExS Gen.prog ⟨lc, m, false⟩ gcLBody .brk
              ⟨lc.upd 2 (.int IntTy.u64 needed), m, false⟩ :=
            ExS.ite (bc := true) hltcondT (truthy_boolVal true) (ExS.seq_brk hinner)
          refine ⟨needed, ?_, Nat.le_refl _, by omega, hn, fun hle => by omega, by omega⟩
          rw [gc_loop_eq]
          exact ExS.loop_brk hbody
        · have hsmall : ¬ nc > 9223372036854775807 := hbig
          have hnc2lt : nc * 2 < 18446744073709551616 := by omega
          have hvc : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.var 2))
              (.int IntTy.u64 nc) := aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 2) h2) hnc
          have hc1 : EvE Gen.prog ⟨lc, m, false⟩
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))) (.int IntTy.u64 2) :=
            evConstCastU64Small ⟨lc, m, false⟩ 2 (by decide)
          have hc2 : EvE Gen.prog ⟨lc, m, false⟩
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))
              (.int IntTy.u64 2) := aevCastU64 hc1 (by decide)
          have hmulbin : EvE Gen.prog ⟨lc, m, false⟩
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
                (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2)))))
              (.int IntTy.u64 ((nc * 2) % 18446744073709551616)) :=
            EvE.bin hvc hc2 (evalBin_mul_u64 nc 2 hnc (by decide))
          rw [Nat.mod_eq_of_lt hnc2lt] at hmulbin
          have hmul : EvE Gen.prog ⟨lc, m, false⟩
              (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
                (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))))
              (.int IntTy.u64 (nc * 2)) := aevCastU64 hmulbin hnc2lt
          have hinner : ExS Gen.prog ⟨lc, m, false⟩
              (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) sbA_div)
                (.seq (.set 2 (.var 1)) .brk) .skip) .normal ⟨lc, m, false⟩ :=
            ExS.ite (bc := false) (gcond' hgtcond hsmall) (truthy_boolVal false) ExS.skip
          have hset : ExS Gen.prog ⟨lc, m, false⟩ (.set 2
              (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
                (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2)))))))
              .normal ⟨lc.upd 2 (.int IntTy.u64 (nc * 2)), m, false⟩ := ExS.set hmul
          have hbody : ExS Gen.prog ⟨lc, m, false⟩ gcLBody .normal
              ⟨lc.upd 2 (.int IntTy.u64 (nc * 2)), m, false⟩ :=
            ExS.ite (bc := true) hltcondT (truthy_boolVal true) (ExS.seq hinner hset)
          have hdiff : needed - nc * 2 ≤ k := by omega
          have h1' : (lc.upd 2 (.int IntTy.u64 (nc * 2))) 1 =
              some (.int IntTy.u64 needed) := by simp [Locals.upd, h1]
          have h2' : (lc.upd 2 (.int IntTy.u64 (nc * 2))) 2 =
              some (.int IntTy.u64 (nc * 2)) := by simp [Locals.upd]
          obtain ⟨nc', hx, hnn, hle2, hlt2, hsame, hub⟩ :=
            ih needed (nc * 2) (lc.upd 2 (.int IntTy.u64 (nc * 2))) hdiff hn hnc2lt
              (by omega) h1' h2'
          refine ⟨nc', ?_, hnn, by omega, hlt2, fun hle => by omega, by omega⟩
          rw [gc_loop_eq]
          refine ExS.loop_next hbody (Or.inl rfl) ExS.skip ?_
          rw [← gc_loop_eq]
          simpa [Locals.upd_upd_same] using hx
  exact aux (needed - nc) needed nc lc (Nat.le_refl _) hn hnc hpos h1 h2

/-- **`tg3json__grow_cap`** computes a capacity `nc ≥ needed` without
    overflow.  If `cap` already covers `needed` (and is positive), it is
    returned unchanged; a zero `cap` starts at 8; otherwise growth at least
    passes the old capacity.  Memory is untouched. -/
theorem grow_cap_correct (lc : Locals) (m : Mem) (cap needed : Nat)
    (hcap : cap < 18446744073709551616) (hneeded : needed < 18446744073709551616)
    (h0 : lc 0 = some (.int IntTy.u64 cap))
    (h1 : lc 1 = some (.int IntTy.u64 needed)) :
    ∃ nc lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_cap.body
        (.ret (some (.int IntTy.u64 nc))) ⟨lc', m, false⟩ ∧
      lc' = lc.upd 2 (.int IntTy.u64 nc) ∧
      needed ≤ nc ∧ nc < 18446744073709551616 ∧
      (cap < needed → cap < nc) ∧
      (needed ≤ cap → 0 < cap → nc = cap) ∧
      (cap = 0 → needed ≤ 8 → nc = 8) ∧ nc ≤ max (max cap 8) (2 * needed) := by
  let nc0 : Nat := if cap > 0 then cap else 8
  have hgt0 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some ⟨64, false⟩) (.var 0) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (boolVal (decide (cap > 0))) :=
    aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 0) h0)
      (evConstCastU64Zero ⟨lc, m, false⟩) hcap (by decide)
  have hcond : EvE Gen.prog ⟨lc, m, false⟩
      (.cond (.bin .gt (some ⟨64, false⟩) (.var 0)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.var 0) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 8))))
      (.int IntTy.u64 nc0) := by
    by_cases hc : cap > 0
    · have hg := gcond hgt0 hc
      have hbr : EvE Gen.prog ⟨lc, m, false⟩ (.var 0) (.int IntTy.u64 cap) := EvE.var h0
      have hn0 : nc0 = cap := by simp [nc0, hc]
      rw [hn0]
      exact EvE.cond (bc := true) hg (truthy_boolVal true) hbr
    · have hg := gcond' hgt0 hc
      have hbr := evConstCastU64Small (s := ⟨lc, m, false⟩) 8 (by decide)
      have hn0 : nc0 = 8 := by simp [nc0, hc]
      rw [hn0]
      exact EvE.cond (bc := false) hg (truthy_boolVal false) hbr
  have hset : ExS Gen.prog ⟨lc, m, false⟩ gcStart .normal
      ⟨lc.upd 2 (.int IntTy.u64 nc0), m, false⟩ := ExS.set hcond
  have hpos0 : 0 < nc0 := by dsimp [nc0]; split <;> omega
  have hlt0 : nc0 < 18446744073709551616 := by dsimp [nc0]; split <;> omega
  have hlc1 : (lc.upd 2 (.int IntTy.u64 nc0)) 1 = some (.int IntTy.u64 needed) := by
    simp [Locals.upd, h1]
  have hlc2 : (lc.upd 2 (.int IntTy.u64 nc0)) 2 = some (.int IntTy.u64 nc0) := by
    simp [Locals.upd]
  obtain ⟨nc, hloop, hneed, hge0, hnclt, hsame, hub⟩ :=
    gc_loop m (lc.upd 2 (.int IntTy.u64 nc0)) needed nc0 hneeded hlt0 hpos0 hlc1 hlc2
  let lcf : Locals := (lc.upd 2 (.int IntTy.u64 nc0)).upd 2 (.int IntTy.u64 nc)
  have hret : ExS Gen.prog ⟨lcf, m, false⟩ (.ret (some (.var 2)))
      (.ret (some (.int IntTy.u64 nc))) ⟨lcf, m, false⟩ :=
    ExS.ret (EvE.var (s := ⟨lcf, m, false⟩) (i := 2) (by simp [lcf, Locals.upd]))
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_cap.body
      (.ret (some (.int IntTy.u64 nc))) ⟨lcf, m, false⟩ := by
    rw [grow_cap_body_eq]
    exact ExS.seq hset (ExS.seq hloop hret)
  have hbody' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_cap.body
      (.ret (some (.int IntTy.u64 nc))) ⟨lc.upd 2 (.int IntTy.u64 nc), m, false⟩ := by
    simpa [lcf] using hbody
  refine ⟨nc, lc.upd 2 (.int IntTy.u64 nc), hbody', rfl, hneed, hnclt, ?_, ?_, ?_, ?_⟩
  · intro hcn
    by_cases hc : 0 < cap
    · have hn0 : nc0 = cap := by simp [nc0, hc]
      omega
    · have hcap0 : cap = 0 := by omega
      have hn0 : nc0 = 8 := by simp [nc0, hc]
      omega
  · intro hle hcp
    have hn0 : nc0 = cap := by simp [nc0, hcp]
    have h := hsame (by rw [hn0]; exact hle)
    omega
  · intro hcap0 hle8
    have hn0 : nc0 = 8 := by simp [nc0]; omega
    have h := hsame (by rw [hn0]; exact hle8)
    omega
  · have hn0 : nc0 ≤ max cap 8 := by simp only [nc0]; split <;> omega
    omega

/-! ### Allocator step specification -/

/-- A successful `allocStep` returns the allocator's next id, advances the
    metadata by one block, writes `size` zero bytes into a fresh block, and
    changes no other block. -/
theorem allocStep_some_spec {m : Mem} {size nx : Nat} {m1 : Mem}
    (h : allocStep m size = .ok (some nx, m1)) :
    ∃ rm, readAllocMeta m = some (nx, rm) ∧
      m nx = none ∧ nx < 4294967295 ∧
      m1 = (writeAllocMeta m (nx + 1) (rm - size)).upd nx (List.replicate size 0) ∧
      readAllocMeta m1 = some (nx + 1, rm - size) ∧
      (∀ x, x ≠ nx → x ≠ allocMetaBlockId → m1 x = m x) := by
  unfold allocStep at h
  rcases hm : readAllocMeta m with _ | ⟨next, rem⟩
  · rw [hm] at h; simp at h
  · rw [hm] at h
    dsimp only at h
    by_cases hc : size > rem ∨ 4294967296 ≤ next ∨ next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨
        (m next).isSome
    · rw [if_pos hc] at h; simp at h
    · rw [if_neg hc] at h
      simp only [Res.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hrem : ¬ size > rem := fun hh => hc (Or.inl hh)
      have hnextlt : ¬ 4294967296 ≤ next := fun hh => hc (Or.inr (Or.inl hh))
      have hneM : next ≠ allocMetaBlockId := fun hh => hc (Or.inr (Or.inr (Or.inl hh)))
      have hnone : ¬ (m next).isSome := fun hh => hc (Or.inr (Or.inr (Or.inr (Or.inr hh))))
      have hmnext : m next = none := by
        cases hmn : m next with
        | none => rfl
        | some _ => exact absurd (by simp [hmn]) hnone
      have hnlt : next < 4294967295 := by
        have hne : next ≠ 4294967295 := by simpa [allocMetaBlockId] using hneM
        omega
      have hmlt := readAllocMeta_lt hm
      have hremlt : rem < 18446744073709551616 := hmlt.2
      have hnlt64 : next < 18446744073709551616 := by omega
      refine ⟨rem, rfl, hmnext, hnlt, rfl, ?_, ?_⟩
      · rw [readAllocMeta_upd hneM, readAllocMeta_write (by omega) (by omega)]
      · intro x hx hxM
        simp only [Mem.upd, if_neg hx, writeAllocMeta, if_neg hxM]

/-- Accounting for a block of `size` bytes of which `d` are counted. -/
theorem AllocV.take {m m1 : Mem} {V V' : PV} {nx rm size d : Nat} (h : AllocV m V)
    (h0 : readAllocMeta m = some (nx, rm)) (hs : size ≤ rm) (hd : d ≤ size)
    (h1 : readAllocMeta m1 = some (nx + 1, rm - size)) (hI : AllocInv m1)
    (ha : V'.alloc = (V.alloc + d) % 18446744073709551616) (ht : V'.tot = V.tot := by rfl) :
    AllocV m1 V' := by
  refine ⟨hI, fun nx' rm' h2 => ?_⟩
  have := h.2 nx rm h0
  rw [h1] at h2; cases h2
  rw [ha, ht]; omega

/-! ### `tg3json__parser_alloc` (103) -/

def paLd64 (o : Nat) : Expr := .load (.int ⟨64, false⟩) (.field (.var 0) o)

def paC1 : Expr := .land (paLd64 40) (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 40))

def paC2 : Expr := .land (paLd64 32)
  (.lor (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 32))
    (.bin .gt (some ⟨64, false⟩) (paLd64 56)
      (.bin .sub (some ⟨64, false⟩) (paLd64 32) (.var 1))))

def paC3 : Expr := .un .lnot ⟨32, true⟩ (.var 2)

def paG0 : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 0)) (.ret (some (.const .null))) .skip
def paG1 : Stmt := .ite paC1 (.ret (some (.const .null))) .skip
def paG2 : Stmt := .ite paC2 (.ret (some (.const .null))) .skip
def paAlloc : Stmt := .alloc (some 2) (.var 1)
def paG3 : Stmt := .ite paC3 (.ret (some (.const .null))) .skip
def paStore : Stmt := .store (.int ⟨64, false⟩) (.field (.var 0) 56)
  (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (paLd64 56))
    (.cast ⟨64, false⟩ (.var 1))))
def paRet : Stmt := .ret (some (.var 2))

theorem parser_alloc_body_eq : Gen.tg3json__parser_alloc.body =
    .seq paG0 (.seq paG1 (.seq paG2 (.seq paAlloc (.seq paG3 (.seq paStore paRet))))) := rfl

/-- Outcome of a failed `parser_alloc` call. -/
def ParserAllocFailProps (m m' : Mem) (pp : Nat) (V V' : PV) (size : Nat)
    (res : Val) : Prop :=
  res = .null ∧ m' = m ∧ V' = V ∧ m' pp = some V'.enc ∧ ∀ N, size ≤ reqMax N → Low m V N

/-- Outcome of a successful `parser_alloc` call. -/
def ParserAllocOkProps (m m' : Mem) (pp : Nat) (V V' : PV) (size : Nat) (res : Val) : Prop :=
  ∃ nb nblk, res = .ptr nb 0 ∧ nb < 4294967295 ∧ nb ≠ pp ∧ nb ≠ allocMetaBlockId ∧
    m nb = none ∧ m' nb = some nblk ∧ nblk = List.replicate size 0 ∧
    m' pp = some V'.enc ∧
    V' = { V with alloc := (V.alloc + size) % 18446744073709551616 } ∧
    AllocV m' V' ∧
    (∀ x, x ≠ pp → x ≠ nb → x ≠ allocMetaBlockId → m' x = m x) ∧
    (V.maxs = 0 ∨ size ≤ V.maxs) ∧
    (V.bud = 0 ∨ (size ≤ V.bud ∧ V.alloc ≤ V.bud - size))

/-- Postcondition of `parser_alloc`: either nothing changed and the result is
    null, or a fresh block of `size` zero bytes was returned, the parser's
    `allocated` was incremented by `size` modulo 2^64, and only those two
    blocks changed. -/
def ParserAllocPost (m m' : Mem) (pp : Nat) (V V' : PV) (size : Nat) (res : Val) : Prop :=
  ParserAllocFailProps m m' pp V V' size res ∨ ParserAllocOkProps m m' pp V V' size res

/-- **`tg3json__parser_alloc`** enforces `max_single_alloc` and `memory_budget`
    before allocating; on success it bumps `allocated` and returns the fresh
    block pointer, on any failure it returns NULL with memory untouched. -/
theorem parser_alloc_correct (lc : Locals) (m : Mem) (pp : Nat) (V : PV) (size : Nat)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.int IntTy.u64 size))
    (hsize : size < 18446744073709551616)
    (hm : m pp = some V.enc) (hmeta : pp ≠ allocMetaBlockId)
    (hAV : AllocV m V) (hW : V.WF) :
    ∃ lc' m' V' res,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parser_alloc.body (.ret (some res))
        ⟨lc', m', false⟩ ∧
      ParserAllocPost m m' pp V V' size res := by
  have hAI := hAV.1
  have hW0 := hW
  obtain ⟨wcur, wendp, werr, wdl, wbud, wmaxs, wmaxstr, walloc, wpf, wsbuf, wslen,
    wscap, wucp, wpad⟩ := hW0
  have wbudN : V.bud < 18446744073709551616 := wbud
  have wmaxsN : V.maxs < 18446744073709551616 := wmaxs
  have wallocN : V.alloc < 18446744073709551616 := walloc
  -- parser non-null
  have g0 : ExS Gen.prog ⟨lc, m, false⟩ paG0 .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var (s := ⟨lc, m, false⟩) (i := 0) h0))
      (truthy_boolVal false) ExS.skip
  -- max_single_alloc guard
  have hmaxL : EvE Gen.prog ⟨lc, m, false⟩ (paLd64 40) (.int IntTy.u64 V.maxs) :=
    evLoadU64Field0 (rr := false) (o := 40) (v := V.maxs) h0 hm (PV.fld_maxs hW)
  have hmaxgt : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 40))
      (boolVal (decide (size > V.maxs))) :=
    aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hmaxL hsize wmaxs
  have hC1 : EvE Gen.prog ⟨lc, m, false⟩ paC1
      (boolVal (decide (V.maxs ≠ 0) && decide (size > V.maxs))) :=
    evLandU64 hmaxL hmaxgt
  cases hb1 : (decide (V.maxs ≠ 0) && decide (size > V.maxs)) with
  | true =>
    rw [hb1] at hC1
    have g1ret : ExS Gen.prog ⟨lc, m, false⟩ paG1 (.ret (some .null))
        ⟨lc, m, false⟩ :=
      ExS.ite (bc := true) hC1 (truthy_boolVal true)
        (ExS.ret (EvE.const (s := ⟨lc, m, false⟩) .null))
    have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parser_alloc.body
        (.ret (some .null)) ⟨lc, m, false⟩ := by
      rw [parser_alloc_body_eq]
      exact ExS.seq g0 (ExS.seq_ret g1ret)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
    exact ⟨lc, m, V, .null, hbody, Or.inl ⟨rfl, rfl, rfl, hm, fun N hN => Low.of_max hAV hN hb1.1 hb1.2⟩⟩
  | false =>
    rw [hb1] at hC1
    have g1skip : ExS Gen.prog ⟨lc, m, false⟩ paG1 .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hC1 (truthy_boolVal false) ExS.skip
    -- memory_budget guard
    let subval : Nat := if size ≤ V.bud then V.bud - size
      else V.bud + 18446744073709551616 - size
    have hbudL : EvE Gen.prog ⟨lc, m, false⟩ (paLd64 32) (.int IntTy.u64 V.bud) :=
      evLoadU64Field0 (rr := false) (o := 32) (v := V.bud) h0 hm (PV.fld_bud hW)
    have hallocL : EvE Gen.prog ⟨lc, m, false⟩ (paLd64 56) (.int IntTy.u64 V.alloc) :=
      evLoadU64Field0 (rr := false) (o := 56) (v := V.alloc) h0 hm (PV.fld_alloc hW)
    have hsubE : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .sub (some ⟨64, false⟩) (paLd64 32) (.var 1)) (.int IntTy.u64 subval) := by
      have h := EvE.bin hbudL (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1)
        (evalBin_sub_u64 V.bud size wbud hsize)
      simpa [subval, IntTy.u64] using h
    have hsubv : subval < 18446744073709551616 := by
      by_cases hle : size ≤ V.bud
      · have hs : subval = V.bud - size := by dsimp [subval]; rw [if_pos hle]
        rw [hs]; omega
      · have hs : subval = V.bud + 18446744073709551616 - size := by
          dsimp [subval]; rw [if_neg hle]
        rw [hs]
        have hgtb : V.bud < size := Nat.lt_of_not_le hle
        have heq : V.bud + 18446744073709551616 - size =
            18446744073709551616 - (size - V.bud) := by omega
        rw [heq]
        omega
    have hgt1 : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 32))
        (boolVal (decide (size > V.bud))) :=
      aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hbudL hsize wbud
    have hgt2 : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some ⟨64, false⟩) (paLd64 56)
          (.bin .sub (some ⟨64, false⟩) (paLd64 32) (.var 1)))
        (boolVal (decide (V.alloc > subval))) :=
      aevGtU64 hallocL hsubE walloc hsubv
    have hlorE : EvE Gen.prog ⟨lc, m, false⟩
        (.lor (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 32))
          (.bin .gt (some ⟨64, false⟩) (paLd64 56)
            (.bin .sub (some ⟨64, false⟩) (paLd64 32) (.var 1))))
        (boolVal (decide (size > V.bud) || decide (V.alloc > subval))) :=
      EvE.lor_bool hgt1 hgt2
    have hC2 : EvE Gen.prog ⟨lc, m, false⟩ paC2
        (boolVal (decide (V.bud ≠ 0) &&
          (decide (size > V.bud) || decide (V.alloc > subval)))) :=
      evLandU64 hbudL hlorE
    cases hb2 : (decide (V.bud ≠ 0) &&
        (decide (size > V.bud) || decide (V.alloc > subval))) with
    | true =>
      rw [hb2] at hC2
      have g2ret : ExS Gen.prog ⟨lc, m, false⟩ paG2 (.ret (some .null))
          ⟨lc, m, false⟩ :=
        ExS.ite (bc := true) hC2 (truthy_boolVal true)
          (ExS.ret (EvE.const (s := ⟨lc, m, false⟩) .null))
      have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parser_alloc.body
          (.ret (some .null)) ⟨lc, m, false⟩ := by
        rw [parser_alloc_body_eq]
        exact ExS.seq g0 (ExS.seq g1skip (ExS.seq_ret g2ret))
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb2
      exact ⟨lc, m, V, .null, hbody, Or.inl ⟨rfl, rfl, rfl, hm, fun N hN => Low.of_bud hAV hN hb2.1 (by
        rcases hb2.2 with h | h
        · exact Or.inl h
        · by_cases hle : size ≤ V.bud
          · right; simpa only [subval, if_pos hle] using h
          · left; omega)⟩⟩
    | false =>
      rw [hb2] at hC2
      have g2skip : ExS Gen.prog ⟨lc, m, false⟩ paG2 .normal ⟨lc, m, false⟩ :=
        ExS.ite (bc := false) hC2 (truthy_boolVal false) ExS.skip
      -- parser checks passed
      have hchk1 : V.maxs = 0 ∨ size ≤ V.maxs := by
        by_cases hle : size ≤ V.maxs
        · exact Or.inr hle
        · have hgt : size > V.maxs := Nat.lt_of_not_le hle
          left
          by_cases hm0 : V.maxs = 0
          · exact hm0
          · exfalso
            have htrue : (decide (V.maxs ≠ 0) && decide (size > V.maxs)) = true := by
              simp [hm0, hgt]
            rw [hb1] at htrue; simp at htrue
      have hchk2 : V.bud = 0 ∨ (size ≤ V.bud ∧ V.alloc ≤ V.bud - size) := by
        by_cases hb0 : V.bud = 0
        · exact Or.inl hb0
        · right
          by_cases hszle : size ≤ V.bud
          · constructor; exact hszle
            by_cases hleA : V.alloc ≤ V.bud - size
            · exact hleA
            · exfalso
              have hgtA : V.alloc > V.bud - size := Nat.lt_of_not_le hleA
              have hsub : subval = V.bud - size := by
                dsimp [subval]; rw [if_pos hszle]
              have hgtA' : V.alloc > subval := by omega
              have htrue : (decide (V.bud ≠ 0) &&
                  (decide (size > V.bud) || decide (V.alloc > subval))) = true := by
                simp [hb0, show ¬ size > V.bud by omega, hgtA']
              rw [hb2] at htrue; simp at htrue
          · exfalso
            have hgt : size > V.bud := Nat.lt_of_not_le hszle
            have htrue : (decide (V.bud ≠ 0) &&
                (decide (size > V.bud) || decide (V.alloc > subval))) = true := by
              simp [hb0, hgt]
            rw [hb2] at htrue; simp at htrue
      -- allocation step
      have hAI0 := hAI
      obtain ⟨nx, rm, hal, hnxle, hfr⟩ := hAI0
      have hstep := allocStep_meta (size := size) hal hfr
      by_cases hf : size > rm ∨ stackBlockBase ≤ nx
      · rw [if_pos hf] at hstep
        have ha : ExS Gen.prog ⟨lc, m, false⟩ paAlloc .normal
            ⟨lc.upd 2 .null, m, false⟩ :=
          exs_alloc_dst (d := 2) (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hstep
        have hg3 : ExS Gen.prog ⟨lc.upd 2 .null, m, false⟩ paG3
            (.ret (some .null)) ⟨lc.upd 2 .null, m, false⟩ :=
          ExS.ite (bc := true)
            (evLnotNull (EvE.var (s := ⟨lc.upd 2 .null, m, false⟩) (i := 2)
              (by simp [Locals.upd])))
            (truthy_boolVal true)
            (ExS.ret (EvE.const (s := ⟨lc.upd 2 .null, m, false⟩) .null))
        have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parser_alloc.body
            (.ret (some .null)) ⟨lc.upd 2 .null, m, false⟩ := by
          rw [parser_alloc_body_eq]
          exact ExS.seq g0 (ExS.seq g1skip (ExS.seq g2skip
            (ExS.seq ha (ExS.seq_ret hg3))))
        exact ⟨lc.upd 2 .null, m, V, .null, hbody, Or.inl ⟨rfl, rfl, rfl, hm, fun N hN =>
          Low.of_alloc hal hN hf⟩⟩
      · rw [if_neg hf] at hstep
        have hstack : stackBlockBase < 4294967295 := by decide
        have hszrm : size ≤ rm := by omega
        have hnxlt : nx < 4294967295 := by omega
        have hnxM : nx ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
        have hmnx : m nx = none := hfr nx (Nat.le_refl _) hnxM
        have hppnx : pp ≠ nx := by
          intro he; rw [he, hmnx] at hm; cases hm
        have hnp : nx ≠ pp := fun he => hppnx he.symm
        let m1 : Mem := (writeAllocMeta m (nx + 1) (rm - size)).upd nx
          (List.replicate size 0)
        have hstep1 : allocStep m size = .ok (some nx, m1) := hstep
        have hm1nx : m1 nx = some (List.replicate size 0) := by simp [m1, Mem.upd]
        have hm1o : ∀ x, x ≠ nx → x ≠ allocMetaBlockId → m1 x = m x := by
          intro x hx hxM
          simp only [m1, Mem.upd, if_neg hx, writeAllocMeta, if_neg hxM]
        have hm1pp : m1 pp = some V.enc := by
          rw [hm1o pp hppnx hmeta]; exact hm
        have hremlt : rm < 18446744073709551616 := (readAllocMeta_lt hal).2
        have hm1meta : readAllocMeta m1 = some (nx + 1, rm - size) := by
          simp only [m1]
          rw [readAllocMeta_upd hnxM, readAllocMeta_write (by omega) (by omega)]
        have ha : ExS Gen.prog ⟨lc, m, false⟩ paAlloc .normal
            ⟨lc.upd 2 (.ptr nx 0), m1, false⟩ :=
          exs_alloc_dst (d := 2) (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hstep1
        let lc2 : Locals := lc.upd 2 (.ptr nx 0)
        have hlc2_2 : lc2 2 = some (.ptr nx 0) := by simp [lc2, Locals.upd]
        have h0' : lc2 0 = some (.ptr pp 0) := by simp [lc2, Locals.upd, h0]
        have h1' : lc2 1 = some (.int IntTy.u64 size) := by simp [lc2, Locals.upd, h1]
        have hg3skip : ExS Gen.prog ⟨lc2, m1, false⟩ paG3 .normal
            ⟨lc2, m1, false⟩ :=
          ExS.ite (bc := false) (evLnotPtr (EvE.var (s := ⟨lc2, m1, false⟩) (i := 2)
              hlc2_2)) (truthy_boolVal false) ExS.skip
        let V' : PV := { V with alloc := (V.alloc + size) % 18446744073709551616 }
        let m2 : Mem := m1.upd pp V'.enc
        have hloadA : EvE Gen.prog ⟨lc2, m1, false⟩ (paLd64 56)
            (.int IntTy.u64 V.alloc) :=
          evLoadU64Field0 (rr := false) (o := 56) (v := V.alloc) h0' hm1pp
            (PV.fld_alloc hW)
        have hcastA : EvE Gen.prog ⟨lc2, m1, false⟩
            (.cast ⟨64, false⟩ (paLd64 56)) (.int IntTy.u64 V.alloc) :=
          aevCastU64 hloadA walloc
        have hcastB : EvE Gen.prog ⟨lc2, m1, false⟩
            (.cast ⟨64, false⟩ (.var 1)) (.int IntTy.u64 size) :=
          aevCastU64 (EvE.var (s := ⟨lc2, m1, false⟩) (i := 1) h1') hsize
        have haddE : EvE Gen.prog ⟨lc2, m1, false⟩
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (paLd64 56))
              (.cast ⟨64, false⟩ (.var 1)))
            (.int IntTy.u64 ((V.alloc + size) % 18446744073709551616)) :=
          EvE.bin hcastA hcastB (evalBin_add_u64' V.alloc size walloc hsize)
        have hvnew : EvE Gen.prog ⟨lc2, m1, false⟩
            (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (paLd64 56)) (.cast ⟨64, false⟩ (.var 1))))
            (.int IntTy.u64 ((V.alloc + size) % 18446744073709551616)) :=
          aevCastU64 haddE (Nat.mod_lt _ (by decide))
        have hstore : ExS Gen.prog ⟨lc2, m1, false⟩ paStore .normal ⟨lc2, m2, false⟩ := by
          have hs := exs_store_u64 (lc := lc2) (m := m1) (o := 56) h0' hm1pp
            (by simp) hvnew
          rw [PV.splice_alloc] at hs
          simpa [paStore, m2, V', IntTy.u64] using hs
        have hret2 : ExS Gen.prog ⟨lc2, m2, false⟩ paRet
            (.ret (some (.ptr nx 0))) ⟨lc2, m2, false⟩ :=
          ExS.ret (EvE.var (s := ⟨lc2, m2, false⟩) (i := 2)
            (by simp [lc2, Locals.upd]))
        have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parser_alloc.body
            (.ret (some (.ptr nx 0))) ⟨lc2, m2, false⟩ := by
          rw [parser_alloc_body_eq]
          exact ExS.seq g0 (ExS.seq g1skip (ExS.seq g2skip
            (ExS.seq ha (ExS.seq hg3skip (ExS.seq hstore hret2)))))
        -- postcondition
        have hpplt : pp < nx := by
          by_cases hlt : pp < nx
          · exact hlt
          · exfalso
            have hge : nx ≤ pp := Nat.le_of_not_lt hlt
            rw [hfr pp hge hmeta] at hm; cases hm
        have hm2nx : m2 nx = some (List.replicate size 0) := by
          simp only [m2, Mem.upd, if_neg hnp]
          exact hm1nx
        have hm2pp : m2 pp = some V'.enc := by simp [m2, Mem.upd]
        have hAI' : AllocInv m2 := by
          refine ⟨nx + 1, rm - size, ?_, by omega, ?_⟩
          · simp only [m2]
            rw [readAllocMeta_upd hmeta, hm1meta]
          · intro k hk hkM
            have hknx : k ≠ nx := by omega
            have hkpp : k ≠ pp := by omega
            simp only [m2, Mem.upd, if_neg hkpp]
            rw [hm1o k hknx hkM]
            exact hfr k (by omega) hkM
        have hkeep : ∀ x, x ≠ pp → x ≠ nx → x ≠ allocMetaBlockId → m2 x = m x := by
          intro x hxpp hxnx hxM
          simp only [m2, Mem.upd, if_neg hxpp]
          exact hm1o x hxnx hxM
        refine ⟨lc2, m2, V', .ptr nx 0, hbody, Or.inr ?_⟩
        exact ⟨nx, List.replicate size 0, rfl, hnxlt, hnp, hnxM, hmnx, hm2nx, rfl,
          hm2pp, rfl, hAV.take hal hszrm (Nat.le_refl _) (by simp only [m2]; rw [readAllocMeta_upd hmeta, hm1meta])
            hAI' rfl, hkeep, hchk1, hchk2⟩

/-! ### `tg3json__grow_parser` (105) -/

def gpLd64 (o : Nat) : Expr := .load (.int ⟨64, false⟩) (.field (.var 0) o)
def gpZero64 : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))
def gpDelta : Expr := .cond
  (.bin .gt (some ⟨64, false⟩) (.var 3) (.var 2))
  (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2)) gpZero64
def gpCmax : Expr := .land (gpLd64 40)
  (.bin .gt (some ⟨64, false⟩) (.var 3) (gpLd64 40))
def gpCbud : Expr := .land
  (.land (gpLd64 32) (.bin .gt (some ⟨64, false⟩) (.var 5) gpZero64))
  (.lor (.bin .gt (some ⟨64, false⟩) (.var 5) (gpLd64 32))
    (.bin .gt (some ⟨64, false⟩) (gpLd64 56)
      (.bin .sub (some ⟨64, false⟩) (gpLd64 32) (.var 5))))
def gpCcopy : Expr := .land (.var 1)
  (.bin .gt (some ⟨64, false⟩) (.var 2) gpZero64)
def gpCupd : Expr := .land (.var 0)
  (.bin .gt (some ⟨64, false⟩) (.var 5) gpZero64)
def gpUpdVal : Expr := .cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
  (.cast ⟨64, false⟩ (gpLd64 56)) (.cast ⟨64, false⟩ (.var 5)))

def gpGmax : Stmt := .ite gpCmax (.ret (some (.const .null))) .skip
def gpGbud : Stmt := .ite gpCbud (.ret (some (.const .null))) .skip
def gpGuard : Stmt := .ite (.var 0) (.seq gpGmax gpGbud) .skip
def gpAlloc : Stmt := .alloc (some 4) (.var 3)
def gpGnull : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 4))
  (.ret (some (.const .null))) .skip
def gpCopy : Stmt := .ite gpCcopy (.memcpy (.var 4) (.var 1) (.var 2)) .skip
def gpFree : Stmt := .ite (.var 1) (.free (.var 1) (.var 2)) .skip
def gpUpd : Stmt := .ite gpCupd
  (.store (.int ⟨64, false⟩) (.field (.var 0) 56) gpUpdVal) .skip
def gpRet : Stmt := .ret (some (.var 4))

theorem grow_parser_body_eq : Gen.tg3json__grow_parser.body =
    .seq (.set 5 gpDelta) (.seq gpGuard (.seq gpAlloc
      (.seq gpGnull (.seq gpCopy (.seq gpFree (.seq gpUpd gpRet)))))) := rfl

/-- The old block, if any, that `grow_parser` may free. -/
def gpOldIds (old_ptr : Val) : List Nat :=
  match old_ptr with
  | .ptr ob 0 => [ob]
  | _ => []

/-- Postcondition of `grow_parser`: either failure with memory unchanged and
    NULL returned, or a fresh block `nb` of `new_bytes` bytes was returned.
    For a null `old_ptr` the block is zero-filled; for a pointer `ob` the old
    bytes are copied at the front and the rest zero-filled, `ob` is freed, and
    the parser's `allocated` is bumped by `delta` (mod 2^64).  Only `pp`, the
    freed old block, `nb` and the allocator metadata change. -/
def GrowParserPost (m m' : Mem) (pp : Nat) (V V' : PV) (old_ptr : Val)
    (old_bytes new_bytes : Nat) (res : Val) : Prop :=
  let delta := if new_bytes > old_bytes then new_bytes - old_bytes else 0
  (res = .null ∧ m' = m ∧ V' = V ∧ m' pp = some V'.enc ∧
    ∀ N, new_bytes ≤ reqMax N → Low m V N) ∨
  (∃ nb newblk, res = .ptr nb 0 ∧ nb < 4294967295 ∧ nb ≠ pp ∧ nb ≠ allocMetaBlockId ∧
     m nb = none ∧ m' nb = some newblk ∧ newblk.length = new_bytes ∧
     (old_ptr = .null → newblk = List.replicate new_bytes 0) ∧
     (∀ ob oblk, old_ptr = .ptr ob 0 → m ob = some oblk → oblk.length = old_bytes →
        m' ob = none ∧ newblk = oblk ++ List.replicate (new_bytes - old_bytes) 0) ∧
     m' pp = some V'.enc ∧
     V' = { V with alloc := (V.alloc + delta) % 18446744073709551616 } ∧
     AllocV m' V' ∧
     (∀ x, x ≠ pp → x ≠ nb → x ∉ gpOldIds old_ptr → x ≠ allocMetaBlockId → m' x = m x))

/-- The final `if (parser && delta > 0)` store step of `grow_parser`. -/
theorem gp_upd_step (lc : Locals) (m : Mem) (pp : Nat) (V : PV) (delta : Nat)
    (h0 : lc 0 = some (.ptr pp 0)) (h5 : lc 5 = some (.int IntTy.u64 delta))
    (hmpp : m pp = some V.enc) (hW : V.WF) (wdelta : delta < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ gpUpd .normal
      ⟨lc, m.upd pp { V with alloc := (V.alloc + delta) % 18446744073709551616 }.enc,
        false⟩ := by
  have hW0 := hW
  obtain ⟨wcur, wendp, werr, wdl, wbud, wmaxs, wmaxstr, walloc, wpf, wsbuf, wslen,
    wscap, wucp, wpad⟩ := hW0
  have wallocN : V.alloc < 18446744073709551616 := walloc
  have hgtE : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some ⟨64, false⟩) (.var 5) gpZero64)
      (boolVal (decide (delta > 0))) :=
    aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 5) h5)
      (evConstCastU64Zero ⟨lc, m, false⟩) wdelta (by decide)
  have hC : EvE Gen.prog ⟨lc, m, false⟩ gpCupd
      (boolVal (decide (delta > 0))) :=
    EvE.land_true (EvE.var (s := ⟨lc, m, false⟩) (i := 0) h0) (by rfl) hgtE
      (truthy_boolVal _)
  by_cases hpos : delta > 0
  · have hCt : EvE Gen.prog ⟨lc, m, false⟩ gpCupd (boolVal true) := gcond hC hpos
    have hload : EvE Gen.prog ⟨lc, m, false⟩ (gpLd64 56) (.int IntTy.u64 V.alloc) :=
      evLoadU64Field0 (rr := false) (o := 56) (v := V.alloc) h0 hmpp (PV.fld_alloc hW)
    have hcastA : EvE Gen.prog ⟨lc, m, false⟩
        (.cast ⟨64, false⟩ (gpLd64 56)) (.int IntTy.u64 V.alloc) :=
      aevCastU64 hload walloc
    have hcastB : EvE Gen.prog ⟨lc, m, false⟩
        (.cast ⟨64, false⟩ (.var 5)) (.int IntTy.u64 delta) :=
      aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 5) h5) wdelta
    have haddE : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (gpLd64 56))
          (.cast ⟨64, false⟩ (.var 5)))
        (.int IntTy.u64 ((V.alloc + delta) % 18446744073709551616)) :=
      EvE.bin hcastA hcastB (evalBin_add_u64' V.alloc delta walloc wdelta)
    have hvnew : EvE Gen.prog ⟨lc, m, false⟩ gpUpdVal
        (.int IntTy.u64 ((V.alloc + delta) % 18446744073709551616)) :=
      aevCastU64 haddE (Nat.mod_lt _ (by decide))
    have hst := exs_store_u64 (lc := lc) (m := m) (o := 56) h0 hmpp (by simp) hvnew
    rw [PV.splice_alloc] at hst
    have hst' : ExS Gen.prog ⟨lc, m, false⟩ gpUpd .normal
        ⟨lc, m.upd pp { V with alloc := (V.alloc + delta) % 18446744073709551616 }.enc,
          false⟩ := by
      simpa [gpUpd, gpCupd, gpUpdVal, IntTy.u64] using
        (ExS.ite (bc := true) hCt (truthy_boolVal true) hst)
    exact hst'
  · have hCf : EvE Gen.prog ⟨lc, m, false⟩ gpCupd (boolVal false) := gcond' hC hpos
    have hd0 : delta = 0 := by omega
    have hmod : (V.alloc + delta) % 18446744073709551616 = V.alloc := by
      rw [hd0, Nat.add_zero]; exact Nat.mod_eq_of_lt wallocN
    have hV : ({ V with alloc := (V.alloc + delta) % 18446744073709551616 } : PV) = V := by
      cases V; simp [hmod]
    have hmem : m = m.upd pp { V with alloc := (V.alloc + delta) % 18446744073709551616 }.enc := by
      rw [hV]; exact (Mem.upd_same_val m pp V.enc hmpp).symm
    have hskip : ExS Gen.prog ⟨lc, m, false⟩ gpUpd .normal ⟨lc, m, false⟩ := by
      simpa [gpUpd, gpCupd] using
        (ExS.ite (bc := false) hCf (truthy_boolVal false) ExS.skip)
    rw [← hmem]
    exact hskip

/-- One allocation step: either it fails and memory is unchanged, or a fresh
    zero-filled block appears and only the allocator metadata also changes. -/
theorem allocStep_cases {m : Mem} (hAI : AllocInv m) (size : Nat) :
    (allocStep m size = .ok (none, m) ∧ ∃ nx rm, readAllocMeta m = some (nx, rm) ∧
      (size > rm ∨ stackBlockBase ≤ nx)) ∨
    ∃ nx m1, allocStep m size = .ok (some nx, m1) ∧ nx < 4294967295 ∧
      nx ≠ allocMetaBlockId ∧ m nx = none ∧ m1 nx = some (List.replicate size 0) ∧
      (∀ x, x ≠ nx → x ≠ allocMetaBlockId → m1 x = m x) ∧ AllocInv m1 ∧
      ∃ n0 rm, readAllocMeta m = some (n0, rm) ∧ size ≤ rm ∧
        readAllocMeta m1 = some (n0 + 1, rm - size) := by
  obtain ⟨nx, rm, hal, hnxle, hfr⟩ := hAI
  have hstep := allocStep_meta (size := size) hal hfr
  by_cases hf : size > rm ∨ stackBlockBase ≤ nx
  · rw [if_pos hf] at hstep; exact Or.inl ⟨hstep, nx, rm, hal, hf⟩
  · rw [if_neg hf] at hstep
    have hstack : stackBlockBase < 4294967295 := by decide
    have hnxM : nx ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
    have hrm := (readAllocMeta_lt hal).2
    have ho : ∀ x, x ≠ nx → x ≠ allocMetaBlockId →
        ((writeAllocMeta m (nx + 1) (rm - size)).upd nx (List.replicate size 0)) x = m x := by
      intro x hx hxM
      simp only [Mem.upd, if_neg hx, writeAllocMeta, if_neg hxM]
    refine Or.inr ⟨nx, _, hstep, by omega, hnxM, hfr nx (Nat.le_refl _) hnxM,
      by simp [Mem.upd], ho, ⟨nx + 1, rm - size, ?_, by omega, ?_⟩, nx, rm, hal, by omega, ?_⟩
    · rw [readAllocMeta_upd hnxM, readAllocMeta_write (by omega) (by omega)]
    rotate_left
    · rw [readAllocMeta_upd hnxM, readAllocMeta_write (by omega) (by omega)]
    · intro k hk hkM
      rw [ho k (by omega) hkM]; exact hfr k (by omega) hkM

theorem gp_delta_ev {s : State} {old new : Nat} (h2 : s.locals 2 = some (.int IntTy.u64 old))
    (h3 : s.locals 3 = some (.int IntTy.u64 new)) (ho : old < 18446744073709551616)
    (hn : new < 18446744073709551616) :
    EvE Gen.prog s gpDelta (.int IntTy.u64 (if new > old then new - old else 0)) := by
  have hc := aevGtU64 (EvE.var h3) (EvE.var h2) hn ho
  by_cases h : new > old
  · rw [if_pos h]
    refine EvE.cond (bc := true) (gcond hc h) (truthy_boolVal true) ?_
    have hs := EvE.bin (p := Gen.prog) (EvE.var h3) (EvE.var h2) (evalBin_sub_u64 new old hn ho)
    rw [if_pos (by omega)] at hs
    exact hs
  · rw [if_neg h]
    exact EvE.cond (bc := false) (gcond' hc h) (truthy_boolVal false) (evConstCastU64Zero s)

/-- The limit checks: either both pass, or NULL is returned. -/
theorem gp_guard_step {lc : Locals} {m : Mem} {pp : Nat} {V : PV} {new delta : Nat}
    (h0 : lc 0 = some (.ptr pp 0)) (h3 : lc 3 = some (.int IntTy.u64 new))
    (h5 : lc 5 = some (.int IntTy.u64 delta)) (hm : m pp = some V.enc) (hW : V.WF)
    (hn : new < 18446744073709551616) (hd : delta < 18446744073709551616) :
    (ExS Gen.prog ⟨lc, m, false⟩ gpGuard (.ret (some .null)) ⟨lc, m, false⟩ ∧
      ((V.maxs ≠ 0 ∧ new > V.maxs) ∨ (V.bud ≠ 0 ∧ (delta > V.bud ∨ V.alloc > V.bud - delta)))) ∨
    ExS Gen.prog ⟨lc, m, false⟩ gpGuard .normal ⟨lc, m, false⟩ := by
  have wbud : V.bud < 18446744073709551616 := hW.2.2.2.2.1
  have wmaxs : V.maxs < 18446744073709551616 := hW.2.2.2.2.2.1
  have walloc : V.alloc < 18446744073709551616 := hW.2.2.2.2.2.2.2.1
  have v3 := EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3) h3
  have v5 := EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 5) h5
  have hmaxL := evLoadU64Field0 (rr := false) (o := 40) h0 hm (PV.fld_maxs hW)
  have hbudL := evLoadU64Field0 (rr := false) (o := 32) h0 hm (PV.fld_bud hW)
  have halL := evLoadU64Field0 (rr := false) (o := 56) h0 hm (PV.fld_alloc hW)
  have hcmax := evLandU64 hmaxL (aevGtU64 v3 hmaxL hn wmaxs)
  have hsub := EvE.bin hbudL v5 (evalBin_sub_u64 V.bud delta wbud hd)
  have hsublt : (if delta ≤ V.bud then V.bud - delta
      else V.bud + 18446744073709551616 - delta) < 18446744073709551616 := by
    split <;> omega
  have hcbud := EvE.land_bool
    (evLandU64 hbudL (aevGtU64 v5 (evConstCastU64Zero ⟨lc, m, false⟩) hd (by decide)))
    (EvE.lor_bool (aevGtU64 v5 hbudL hd wbud) (aevGtU64 halL hsub walloc hsublt))
  have v0 := EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 0) h0
  have retN : ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const .null))) (.ret (some .null))
      ⟨lc, m, false⟩ := ExS.ret (EvE.const _)
  have key : ∀ (c1 c2 : Bool), EvE Gen.prog ⟨lc, m, false⟩ gpCmax (boolVal c1) →
      EvE Gen.prog ⟨lc, m, false⟩ gpCbud (boolVal c2) →
      (ExS Gen.prog ⟨lc, m, false⟩ gpGuard (.ret (some .null)) ⟨lc, m, false⟩ ∧ (c1 = true ∨ c2 = true)) ∨
      ExS Gen.prog ⟨lc, m, false⟩ gpGuard .normal ⟨lc, m, false⟩ := by
    intro c1 c2 e1 e2
    cases c1 with
    | true =>
      exact Or.inl ⟨ExS.ite (bc := true) v0 rfl
        (ExS.seq_ret (ExS.ite (bc := true) e1 (truthy_boolVal true) retN)), Or.inl rfl⟩
    | false =>
      have g1 : ExS Gen.prog ⟨lc, m, false⟩ gpGmax .normal ⟨lc, m, false⟩ :=
        ExS.ite (bc := false) e1 (truthy_boolVal false) ExS.skip
      cases c2 with
      | true =>
        exact Or.inl ⟨ExS.ite (bc := true) v0 rfl
          (ExS.seq g1 (ExS.ite (bc := true) e2 (truthy_boolVal true) retN)), Or.inr rfl⟩
      | false =>
        exact Or.inr (ExS.ite (bc := true) v0 rfl
          (ExS.seq g1 (ExS.ite (bc := false) e2 (truthy_boolVal false) ExS.skip)))
  rcases key _ _ hcmax hcbud with ⟨h, hw⟩ | h
  · refine Or.inl ⟨h, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hw | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl hw
    · refine Or.inr ⟨h1, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · by_cases hle : delta ≤ V.bud
        · right; simpa only [if_pos hle] using h3
        · left; omega
  · exact Or.inr h

/-- **`tg3json__grow_parser`**: `realloc` built from alloc, copy and free,
    under the parser's limits. `old_ptr` is null or a whole live block of
    `old_bytes` bytes. -/
theorem grow_parser_correct (lc : Locals) (m : Mem) (pp : Nat) (V : PV) (old_ptr : Val)
    (old new : Nat)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some old_ptr)
    (h2 : lc 2 = some (.int IntTy.u64 old)) (h3 : lc 3 = some (.int IntTy.u64 new))
    (hn : new < 18446744073709551616) (hle : old ≤ new)
    (hold : (old_ptr = .null ∧ old = 0) ∨
      ∃ ob oblk, old_ptr = .ptr ob 0 ∧ m ob = some oblk ∧ oblk.length = old ∧
        ob ≠ pp ∧ ob ≠ allocMetaBlockId)
    (hm : m pp = some V.enc) (hmeta : pp ≠ allocMetaBlockId)
    (hAV : AllocV m V) (hW : V.WF) :
    ∃ lc' m' V' res,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__grow_parser.body (.ret (some res))
        ⟨lc', m', false⟩ ∧ GrowParserPost m m' pp V V' old_ptr old new res := by
  have hAI := hAV.1
  have ho : old < 18446744073709551616 := by omega
  generalize hdel : (if new > old then new - old else 0) = delta
  have hdlt : delta < 18446744073709551616 := by rw [← hdel]; split <;> omega
  let l5 : Locals := lc.upd 5 (.int IntTy.u64 delta)
  have hset : ExS Gen.prog ⟨lc, m, false⟩ (.set 5 gpDelta) .normal ⟨l5, m, false⟩ := by
    have := gp_delta_ev (s := ⟨lc, m, false⟩) h2 h3 ho hn
    rw [hdel] at this; exact ExS.set this
  have k0 : l5 0 = some (.ptr pp 0) := by simp [l5, Locals.upd, h0]
  have k3 : l5 3 = some (.int IntTy.u64 new) := by simp [l5, Locals.upd, h3]
  have k5 : l5 5 = some (.int IntTy.u64 delta) := by simp [l5, Locals.upd]
  have hdle : delta ≤ new := by rw [← hdel]; split <;> omega
  have failP : (∀ N, new ≤ reqMax N → Low m V N) → GrowParserPost m m pp V V old_ptr old new .null :=
    fun h => Or.inl ⟨rfl, rfl, rfl, hm, h⟩
  rw [grow_parser_body_eq]
  rcases gp_guard_step k0 k3 k5 hm hW hn hdlt with ⟨hg, hw⟩ | hg
  · refine ⟨l5, m, V, .null, ExS.seq hset (ExS.seq_ret hg), failP fun N hN => ?_⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Low.of_max hAV hN h1 h2
    · exact Low.of_bud hAV (Nat.le_trans hdle hN) h1 h2
  rcases allocStep_cases hAI new with ⟨hst, nx, rm, hal, hf⟩ |
    ⟨nx, m1, hst, hnx, hnxM, hmnx, hm1nx, hm1o, hAI1, n0, rm, hal, hszrm, hmeta1⟩
  · have ha : ExS Gen.prog ⟨l5, m, false⟩ gpAlloc .normal ⟨l5.upd 4 .null, m, false⟩ :=
      exs_alloc_dst (d := 4) (EvE.var (s := ⟨l5, m, false⟩) (i := 3) k3) hst
    have hnl : ExS Gen.prog ⟨l5.upd 4 .null, m, false⟩ gpGnull (.ret (some .null))
        ⟨l5.upd 4 .null, m, false⟩ :=
      ExS.ite (bc := true) (evLnotNull (EvE.var (by simp [Locals.upd]))) (truthy_boolVal true)
        (ExS.ret (EvE.const _))
    exact ⟨_, m, V, .null, ExS.seq hset (ExS.seq hg (ExS.seq ha (ExS.seq_ret hnl))), failP fun N hN =>
      Low.of_alloc hal hN hf⟩
  have ha : ExS Gen.prog ⟨l5, m, false⟩ gpAlloc .normal ⟨l5.upd 4 (.ptr nx 0), m1, false⟩ :=
    exs_alloc_dst (d := 4) (EvE.var (s := ⟨l5, m, false⟩) (i := 3) k3) hst
  generalize hl4 : l5.upd 4 (.ptr nx 0) = l4 at ha
  have j0 : l4 0 = some (.ptr pp 0) := by subst hl4; simp [Locals.upd, k0]
  have j1 : l4 1 = some old_ptr := by subst hl4; simp [l5, Locals.upd, h1]
  have j2 : l4 2 = some (.int IntTy.u64 old) := by subst hl4; simp [l5, Locals.upd, h2]
  have j4 : l4 4 = some (.ptr nx 0) := by subst hl4; simp [Locals.upd]
  have j5 : l4 5 = some (.int IntTy.u64 delta) := by subst hl4; simp [Locals.upd, k5]
  have hnl : ExS Gen.prog ⟨l4, m1, false⟩ gpGnull .normal ⟨l4, m1, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var j4)) (truthy_boolVal false) ExS.skip
  have hppnx : pp ≠ nx := by intro e; rw [e, hmnx] at hm; cases hm
  have hm1pp : m1 pp = some V.enc := by rw [hm1o pp hppnx hmeta]; exact hm
  have hgt : ∀ mm, EvE Gen.prog ⟨l4, mm, false⟩ (.bin .gt (some ⟨64, false⟩) (.var 2) gpZero64)
      (boolVal (decide (old > 0))) := fun mm =>
    aevGtU64 (EvE.var j2) (evConstCastU64Zero _) ho (by decide)
  have hret : ∀ mm, ExS Gen.prog ⟨l4, mm, false⟩ gpRet (.ret (some (.ptr nx 0))) ⟨l4, mm, false⟩ :=
    fun mm => ExS.ret (EvE.var j4)
  rcases hold with ⟨hnull, hold0⟩ | ⟨ob, oblk, hop, hmob, hobl, hobpp, hobM⟩
  · subst hnull; subst hold0
    have hC : ExS Gen.prog ⟨l4, m1, false⟩ gpCopy .normal ⟨l4, m1, false⟩ :=
      ExS.ite (bc := false) (vc := boolVal false) (EvE.land_false (EvE.var j1) rfl)
        (truthy_boolVal false) ExS.skip
    have hF : ExS Gen.prog ⟨l4, m1, false⟩ gpFree .normal ⟨l4, m1, false⟩ :=
      ExS.ite (bc := false) (EvE.var j1) rfl ExS.skip
    have hU := gp_upd_step l4 m1 pp V delta j0 j5 hm1pp hW hdlt
    refine ⟨l4, _, { V with alloc := (V.alloc + delta) % 18446744073709551616 }, _, ExS.seq hset (ExS.seq hg (ExS.seq ha (ExS.seq hnl (ExS.seq hC
      (ExS.seq hF (ExS.seq hU (hret _))))))), Or.inr ⟨nx, List.replicate new 0, rfl, hnx,
      hppnx.symm, hnxM, hmnx, ?_, by simp, fun _ => rfl, ?_, by simp [Mem.upd], ?_, ?_, ?_⟩⟩
    · simp [Mem.upd, hppnx.symm, hm1nx]
    · intro ob oblk h; cases h
    · simp only [hdel]
    · exact hAV.take hal hszrm hdle ((readAllocMeta_upd hmeta).trans hmeta1)
        (sbA_AI_upd hAI1 (by simp [hm1pp]) hmeta) rfl
    · intro x hx hxn _ hxM
      simp only [Mem.upd, if_neg hx]; exact hm1o x hxn hxM
  · subst hop
    have hobnx : ob ≠ nx := by intro e; rw [e, hmnx] at hmob; cases hmob
    have hm1ob : m1 ob = some oblk := by rw [hm1o ob hobnx hobM]; exact hmob
    generalize hnb : oblk ++ List.replicate (new - old) 0 = nb
    have hnbl : nb.length = new := by subst hnb; simp; omega
    have hC : ExS Gen.prog ⟨l4, m1, false⟩ gpCopy .normal ⟨l4, m1.upd nx nb, false⟩ := by
      have hcond := EvE.land_true (EvE.var (p := Gen.prog) (s := ⟨l4, m1, false⟩) j1) rfl (hgt m1)
        (truthy_boolVal _)
      by_cases hpos : old > 0
      · refine ExS.ite (bc := true) (gcond hcond hpos) (truthy_boolVal true) ?_
        refine ExS.memcpy (EvE.var j4) (EvE.var j1) (EvE.var j2) rfl ?_
        have hrd : readBytes m1 ob 0 old = .ok oblk := by
          simp only [readBytes, hm1ob]; rw [if_pos (by omega)]; simp [← hobl]
        have hsp : splice (List.replicate new 0) 0 oblk = nb := by
          subst hnb; simp [splice, List.drop_replicate, hobl]
        simp only [memcpyMem, hobnx.symm, false_and, if_false, hrd]
        rw [writeBytes_eq m1 nx 0 _ hm1nx oblk (by simp; omega), hsp]
      · have hob0 : oblk = [] := by apply List.eq_nil_of_length_eq_zero; omega
        have : m1.upd nx nb = m1 := by
          apply Mem.upd_same_val; rw [hm1nx, ← hnb, hob0]; simp; omega
        rw [this]
        exact ExS.ite (bc := false) (gcond' hcond hpos) (truthy_boolVal false) ExS.skip
    have hm2ob : (m1.upd nx nb) ob = some oblk := by simp [Mem.upd, hobnx, hm1ob]
    have hF : ExS Gen.prog ⟨l4, m1.upd nx nb, false⟩ gpFree .normal
        ⟨l4, (m1.upd nx nb).erase ob, false⟩ :=
      ExS.ite (bc := true) (EvE.var j1) rfl
        (ExS.free (EvE.var j1) (EvE.var j2) rfl hobM hm2ob hobl)
    have hm3pp : ((m1.upd nx nb).erase ob) pp = some V.enc := by
      simp [Mem.erase, Mem.upd, Ne.symm hobpp, hppnx, hm1pp]
    have hU := gp_upd_step l4 _ pp V delta j0 j5 hm3pp hW hdlt
    refine ⟨l4, _, { V with alloc := (V.alloc + delta) % 18446744073709551616 }, _, ExS.seq hset (ExS.seq hg (ExS.seq ha (ExS.seq hnl (ExS.seq hC
      (ExS.seq hF (ExS.seq hU (hret _))))))), Or.inr ⟨nx, nb, rfl, hnx,
      hppnx.symm, hnxM, hmnx, ?_, hnbl, by simp, ?_, by simp [Mem.upd], ?_, ?_, ?_⟩⟩
    · simp [Mem.upd, Mem.erase, hppnx.symm, hobnx.symm]
    · intro ob' oblk' h hmo' _
      injection h with h1 h2; subst h1
      rw [hmob] at hmo'; injection hmo' with hmo'; subst hmo'
      exact ⟨by simp [Mem.upd, Mem.erase, hobpp], hnb.symm⟩
    · simp only [hdel]
    · refine hAV.take hal hszrm hdle ?_ (sbA_AI_upd (vfree_AllocInv_erase
        (sbA_AI_upd hAI1 (by simp [hm1nx]) hnxM) hobM) (by simp [hm3pp]) hmeta) rfl
      rw [readAllocMeta_upd hmeta, sbA_meta_erase hobM, readAllocMeta_upd hnxM]; exact hmeta1
    · intro x hx hxn hxo hxM
      have hxob : x ≠ ob := by simpa [gpOldIds] using hxo
      simp only [Mem.upd, Mem.erase, if_neg hx, if_neg hxob, if_neg hxn]; exact hm1o x hxn hxM

end GlTF.C.Proofs
