/- 
  T2Spec: refinement of the glTF spec validation masks (`tg3__spec_*_mask`)
  against `GlTF.Validate`.
-/
import GlTF.C.Proofs.T2Masks

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem mask3_toNat (c0 c1 c2 : Bool) :
    (Validate.flag c0 0 ||| Validate.flag c1 1 ||| Validate.flag c2 2).toNat =
      (if c0 then (1 : Nat) else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) := by
  cases c0 <;> cases c1 <;> cases c2 <;> decide

theorem evLandBool (loc : Locals) (m : Mem) (ro : Bool) (aE bE : Expr) (a b : Bool)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (boolVal a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (boolVal b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.land aE bE) (boolVal (a && b)) := by
  by_cases h : a = true
  · have := EvE.land_true (b := bE) ha (by rw [truthy_boolVal, h]) hb (truthy_boolVal b)
    simpa [h] using this
  · have hf : a = false := Bool.eq_false_iff.mpr h
    have := EvE.land_false (b := bE) ha (by rw [truthy_boolVal, hf])
    simpa [hf] using this

theorem evLorBool (loc : Locals) (m : Mem) (ro : Bool) (aE bE : Expr) (a b : Bool)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (boolVal a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (boolVal b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.lor aE bE) (boolVal (a || b)) := by
  by_cases h : a = true
  · have := EvE.lor_true (b := bE) ha (by rw [truthy_boolVal, h])
    simpa [h] using this
  · have hf : a = false := Bool.eq_false_iff.mpr h
    have := EvE.lor_false (b := bE) ha (by rw [truthy_boolVal, hf]) hb (truthy_boolVal b)
    simpa [hf] using this

theorem pow2_lt32 (bit : Nat) (hbit : bit < 32) : 2 ^ bit < 4294967296 := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : bit < 32)
  simpa using this

/-- The `r |= 1u << bit` expression. -/
def flagExpr (bit : Nat) : Expr :=
  .cast IntTy.u32 (.bin .bor (some IntTy.u32)
    (.cast IntTy.u32 (.var 1))
    (.cast IntTy.u32 (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1))
      (.const (.int IntTy.i32 bit)))))

/-- Evaluate the `r |= 1u << bit` expression. -/
theorem evFlagExpr (loc : Locals) (m : Mem) (ro : Bool) (bit r : Nat)
    (h1 : loc 1 = some (.int IntTy.u32 r))
    (hr : r < 4294967296) (hbit : bit < 32) :
    EvE Gen.prog ⟨loc, m, ro⟩ (flagExpr bit) (.int IntTy.u32 (r ||| 2 ^ bit)) := by
  have h2lt := pow2_lt32 bit hbit
  have hshl0 := evShlU32 loc m ro 1 bit (.const (.int IntTy.u32 1))
    (.const (.int IntTy.i32 bit)) (EvE.const _) (EvE.const _) (by omega) hbit
  have hshl1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 bit)))
      (.int IntTy.u32 (2 ^ bit)) := by
    simpa [Nat.one_mul, Nat.mod_eq_of_lt h2lt] using hshl0
  have hshl := evCastU32 loc m ro (2 ^ bit) _ h2lt hshl1
  have hv := evCastU32 loc m ro r _ hr (EvE.var h1)
  have hor := evOrU32 loc m ro r (2 ^ bit) _ _ hv hshl
  have hlt32 : r ||| 2 ^ bit < 4294967296 := by
    have h1' : r < 2 ^ 32 := by simpa using hr
    have h2' : 2 ^ bit < 2 ^ 32 := by simpa using h2lt
    have := Nat.or_lt_two_pow h1' h2'
    simpa using this
  exact evCastU32 loc m ro (r ||| 2 ^ bit) _ hlt32 hor

/-- The `r |= 1u << bit` statement. -/
def flagStmt (bit : Nat) : Stmt := .set 1 (flagExpr bit)

theorem ExS.change_end {p : Prog} {s s' s2 : State} {st : Stmt} {r : Outcome}
    (h : ExS p s st r s') (hs : s' = s2) : ExS p s st r s2 := by
  cases hs
  exact h

theorem exs_set_flag (loc : Locals) (m : Mem) (ro : Bool) (bit : Nat) (C : Bool)
    (cond : Expr)
    (hcond : EvE Gen.prog ⟨loc, m, ro⟩ cond (boolVal C))
    (r : Nat) (h1 : loc 1 = some (.int IntTy.u32 r))
    (hr : r < 4294967296) (hbit : bit < 32) (hpow : r < 2 ^ bit) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite cond (flagStmt bit) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (r + (if C then 2 ^ bit else 0))), m, ro⟩ := by
  have hflag := evFlagExpr loc m ro bit r h1 hr hbit
  by_cases hct : C = true
  · have hadd : r ||| 2 ^ bit = r + (if C then 2 ^ bit else 0) := by
      rw [if_pos hct]; exact Nat.or_two_pow_eq_add_of_lt hpow
    have hset : ExS Gen.prog ⟨loc, m, ro⟩ (flagStmt bit) .normal
        ⟨loc.upd 1 (.int IntTy.u32 (r + (if C then 2 ^ bit else 0))), m, ro⟩ := by
      have h := ExS.set (i := 1) hflag
      simpa [flagStmt, hadd] using h
    refine ExS.ite (bc := true) hcond ?_ hset
    simp [truthy_boolVal, hct]
  · have hcf : C = false := Bool.eq_false_iff.mpr hct
    have hupd : loc.upd 1 (.int IntTy.u32 r) = loc := by
      funext j; by_cases hj : j = 1
      · subst hj; simp [Locals.upd, h1]
      · simp [Locals.upd, hj]
    have hskip : ExS Gen.prog ⟨loc, m, ro⟩ (.ite cond (flagStmt bit) .skip) .normal
        ⟨loc.upd 1 (.int IntTy.u32 (r + (if C then 2 ^ bit else 0))), m, ro⟩ := by
      have h := ExS.ite (bc := false) hcond (by simp [truthy_boolVal, hcf]) (a := flagStmt bit)
        (b := .skip) ExS.skip
      have hif : (if C then (2 ^ bit : Nat) else 0) = 0 := by rw [if_neg hct]
      have hs : (⟨loc, m, ro⟩ : State) =
          ⟨loc.upd 1 (.int IntTy.u32 (r + (if C then 2 ^ bit else 0))), m, ro⟩ := by
        rw [hif, Nat.add_zero, hupd]
      exact ExS.change_end h hs
    exact hskip

/-! ## `tg3__spec_buffer_view_mask` -/

theorem bufferViewMask_toNat (bv : BufferView) :
    (Validate.bufferViewMask bv).toNat =
      (if decide (bv.byteLength.toNat < 1) then (1 : Nat) else 0)
      + (if (bv.byteStride.toNat != 0 && (decide (bv.byteStride.toNat < 4) ||
            decide (bv.byteStride.toNat > 252) || (bv.byteStride.toNat &&& 3 != 0)))
          then 2 else 0)
      + (if (GlTF.wrap32 bv.target != 0 && GlTF.wrap32 bv.target != 34962 &&
            GlTF.wrap32 bv.target != 34963) then 4 else 0) := by
  rw [Validate.bufferViewMask]
  have e0 : decide (bv.byteLength < 1) = decide (bv.byteLength.toNat < 1) :=
    decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  have e1 : (bv.byteStride != 0 && (decide (bv.byteStride < 4) ||
      decide (bv.byteStride > 252) || (bv.byteStride &&& 3 != 0)))
      = (bv.byteStride.toNat != 0 && (decide (bv.byteStride.toNat < 4) ||
      decide (bv.byteStride.toNat > 252) || (bv.byteStride.toNat &&& 3 != 0))) := by
    have hne := u32_bne_zero bv.byteStride
    have hlt : decide (bv.byteStride < 4) = decide (bv.byteStride.toNat < 4) :=
      decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
    have hgt : decide (bv.byteStride > 252) = decide (bv.byteStride.toNat > 252) := by
      apply decide_eq_decide.mpr
      simp only [GT.gt, UInt32.lt_iff_toNat_lt]
      rfl
    have hand : (bv.byteStride &&& 3 != 0) = (bv.byteStride.toNat &&& 3 != 0) := by
      have h : (bv.byteStride &&& 3).toNat = bv.byteStride.toNat &&& 3 :=
        UInt32.toNat_and _ _
      rw [u32_bne_zero, h]
    rw [hne, hlt, hgt, hand]
  have e2 : (bv.target != 0 && bv.target != 34962 && bv.target != 34963)
      = (GlTF.wrap32 bv.target != 0 && GlTF.wrap32 bv.target != 34962 &&
         GlTF.wrap32 bv.target != 34963) := by
    have h0 : (bv.target != (0 : Int32)) = (GlTF.wrap32 bv.target != 0) := by
      simpa using i32_bne_ofNat bv.target 0 (by decide)
    have h1 : (bv.target != (34962 : Int32)) = (GlTF.wrap32 bv.target != 34962) := by
      simpa using i32_bne_ofNat bv.target 34962 (by decide)
    have h2 : (bv.target != (34963 : Int32)) = (GlTF.wrap32 bv.target != 34963) := by
      simpa using i32_bne_ofNat bv.target 34963 (by decide)
    rw [h0, h1, h2]
  rw [e0, e1, e2]
  exact mask3_toNat _ _ _

theorem buffer_view_mask_correct (loc : Locals) (m : Mem) (bp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (bv : BufferView)
    (h0 : loc 0 = some (.ptr bp q)) (hm : m bp = some blk)
    (hblk : q + 48 ≤ blk.length)
    (hlen : List.take 8 (List.drop (q + 32) blk) = encodeLE 8 bv.byteLength.toNat)
    (hstride : List.take 4 (List.drop (q + 40) blk) = encodeLE 4 bv.byteStride.toNat)
    (htarget : List.take 4 (List.drop (q + 44) blk) = encodeLE 4 (GlTF.wrap32 bv.target)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_buffer_view_mask.body
      (.ret (some (.int IntTy.u32 (Validate.bufferViewMask bv).toNat)))
      ⟨loc.upd 1 (.int IntTy.u32 (Validate.bufferViewMask bv).toNat), m, ro⟩ := by
  let CNat0 : Bool := decide (bv.byteLength.toNat < 1)
  let CNat1 : Bool := bv.byteStride.toNat != 0 && (decide (bv.byteStride.toNat < 4) ||
    decide (bv.byteStride.toNat > 252) || (bv.byteStride.toNat &&& 3 != 0))
  let CNat2 : Bool := GlTF.wrap32 bv.target != 0 && GlTF.wrap32 bv.target != 34962 &&
    GlTF.wrap32 bv.target != 34963
  have hspecval : (Validate.bufferViewMask bv).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) := bufferViewMask_toNat bv
  -- `r = 0`
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- loads and conditions
  have hload_len : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.load (Ty.int IntTy.u64) (.field (.var 0) 32)) (.int IntTy.u64 bv.byteLength.toNat) :=
    varLoad (loc.upd 1 (.int IntTy.u32 0)) m ro 0 bp q blk (by simp [h0]) hm 32 IntTy.u64 8
      (by rfl) (by omega) bv.byteLength.toNat
      (by simpa using UInt64.toNat_lt bv.byteLength) hlen
  have hcond0 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.bin .lt (some IntTy.u64) (.load (Ty.int IntTy.u64) (.field (.var 0) 32))
        (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (boolVal CNat0) :=
    evLtU64 (loc.upd 1 (.int IntTy.u32 0)) m ro bv.byteLength.toNat 1 _ _
      hload_len (evCastU64U32 (loc.upd 1 (.int IntTy.u32 0)) m ro 1 (by decide))
  -- step 0
  have hstep0 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.ite (.bin .lt (some IntTy.u64) (.load (Ty.int IntTy.u64) (.field (.var 0) 32))
          (.cast IntTy.u64 (.const (.int IntTy.u32 1)))) (flagStmt 0) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩ := by
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 0)) m ro 0 CNat0 _
      hcond0 0 (Locals.upd_same _ _ _) (by decide) (by decide) (by decide)
    simpa [Locals.upd_upd] using h
  -- step 1
  have hload_stride : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 40)) (.int IntTy.u32 bv.byteStride.toNat) :=
    varLoad _ m ro 0 bp q blk (by simp [Locals.upd, Locals.upd_ne, h0]) hm 40 IntTy.u32 4
      (by rfl) (by omega) bv.byteStride.toNat
      (by simpa using bv.byteStride.toNat_lt) hstride
  have hs_lt : bv.byteStride.toNat < 4294967296 := bv.byteStride.toNat_lt
  have hne0 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 0)))
      (boolVal (bv.byteStride.toNat != 0)) :=
    EvE.bin hload_stride (EvE.const _) (evalBin_ne_u32 _ 0 hs_lt (by decide))
  have hlt4 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 4)))
      (boolVal (decide (bv.byteStride.toNat < 4))) :=
    EvE.bin hload_stride (EvE.const _) (evalBin_lt_u32 _ 4 hs_lt (by decide))
  have hgt252 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 252)))
      (boolVal (decide (bv.byteStride.toNat > 252))) :=
    EvE.bin hload_stride (EvE.const _) (evalBin_gt_u32 _ 252 hs_lt (by decide))
  have hband : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 3)))
      (.int IntTy.u32 (bv.byteStride.toNat &&& 3)) :=
    EvE.bin hload_stride (EvE.const _) (evalBin_band_u32 _ 3)
  have hand_lt : bv.byteStride.toNat &&& 3 < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.and_le_left (n := bv.byteStride.toNat) (m := 3)) hs_lt
  have hne0b : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.bin .ne (some IntTy.u32) (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 3))) (.const (.int IntTy.u32 0)))
      (boolVal (bv.byteStride.toNat &&& 3 != 0)) :=
    EvE.bin hband (EvE.const _) (evalBin_ne_u32 _ 0 hand_lt (by decide))
  have hlor1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.lor (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 4)))
        (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 252))))
      (boolVal (decide (bv.byteStride.toNat < 4) || decide (bv.byteStride.toNat > 252))) :=
    evLorBool _ m ro _ _ _ _ hlt4 hgt252
  have hlor2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.lor (.lor (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 4)))
        (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 252))))
        (.bin .ne (some IntTy.u32) (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 3))) (.const (.int IntTy.u32 0))))
      (boolVal (decide (bv.byteStride.toNat < 4) || decide (bv.byteStride.toNat > 252) ||
        (bv.byteStride.toNat &&& 3 != 0))) :=
    evLorBool _ m ro _ _ _ _ hlor1 hne0b
  have hcond1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 0)))
        (.lor (.lor (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 4)))
          (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 252))))
          (.bin .ne (some IntTy.u32) (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 3))) (.const (.int IntTy.u32 0)))))
      (boolVal CNat1) :=
    evLandBool _ m ro _ _ _ _ hne0 hlor2
  have hstep1 : ExS Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩
      (.ite (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
          (.const (.int IntTy.u32 0)))
        (.lor (.lor (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 4)))
          (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 252))))
          (.bin .ne (some IntTy.u32) (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
            (.const (.int IntTy.u32 3))) (.const (.int IntTy.u32 0))))) (flagStmt 1) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩ := by
    have h1' : (loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0)))) 1
        = some (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))) := Locals.upd_same _ _ _
    have hpow : 0 + (if CNat0 then 2 ^ 0 else 0) < 2 ^ 1 := by
      cases CNat0 <;> decide
    have hr : 0 + (if CNat0 then 2 ^ 0 else 0) < 4294967296 := by
      cases CNat0 <;> decide
    have h := exs_set_flag _ m ro 1 CNat1 _ hcond1 _ h1' hr (by decide) hpow
    simpa [Locals.upd_upd] using h
  -- step 2
  have hload_target : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 44)) (.int IntTy.i32 (GlTF.wrap32 bv.target)) :=
    varLoad _ m ro 0 bp q blk (by simp [Locals.upd, Locals.upd_ne, h0]) hm 44 IntTy.i32 4
      (by rfl) (by omega) (GlTF.wrap32 bv.target)
      (by simpa [GlTF.wrap32] using bv.target.toBitVec.isLt) htarget
  have htw : GlTF.wrap32 bv.target < 4294967296 := by
    simpa [GlTF.wrap32] using bv.target.toBitVec.isLt
  have hne_t0 : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
        (.const (.int IntTy.i32 0)))
      (boolVal (GlTF.wrap32 bv.target != 0)) :=
    EvE.bin hload_target (EvE.const _) (evalBin_ne_i32 _ 0 htw (by decide))
  have hne_t1 : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
        (.const (.int IntTy.i32 34962)))
      (boolVal (GlTF.wrap32 bv.target != 34962)) :=
    EvE.bin hload_target (EvE.const _) (evalBin_ne_i32 _ 34962 htw (by decide))
  have hne_t2 : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
        (.const (.int IntTy.i32 34963)))
      (boolVal (GlTF.wrap32 bv.target != 34963)) :=
    EvE.bin hload_target (EvE.const _) (evalBin_ne_i32 _ 34963 htw (by decide))
  have hland_t1 : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 0)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 34962))))
      (boolVal (GlTF.wrap32 bv.target != 0 && GlTF.wrap32 bv.target != 34962)) :=
    evLandBool _ m ro _ _ _ _ hne_t0 hne_t1
  have hcond2 : EvE Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 0)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 34962))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 34963))))
      (boolVal CNat2) :=
    evLandBool _ m ro _ _ _ _ hland_t1 hne_t2
  have hstep2 : ExS Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩
      (.ite (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 0)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 34962))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
          (.const (.int IntTy.i32 34963)))) (flagStmt 2) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (((0 + (if CNat0 then 2 ^ 0 else 0))
        + (if CNat1 then 2 ^ 1 else 0)) + (if CNat2 then 2 ^ 2 else 0))), m, ro⟩ := by
    have h2' : (loc.upd 1 (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
          + (if CNat1 then 2 ^ 1 else 0)))) 1
        = some (.int IntTy.u32 ((0 + (if CNat0 then 2 ^ 0 else 0))
          + (if CNat1 then 2 ^ 1 else 0))) := Locals.upd_same _ _ _
    have hpow : (0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0) < 2 ^ 2 := by
      cases CNat0 <;> cases CNat1 <;> decide
    have hr : (0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0) < 4294967296 := by
      cases CNat0 <;> cases CNat1 <;> decide
    have h := exs_set_flag _ m ro 2 CNat2 _ hcond2 _ h2' hr (by decide) hpow
    simpa [Locals.upd_upd] using h
  -- return
  have hv2 : ((0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0))
      + (if CNat2 then 2 ^ 2 else 0) = (Validate.bufferViewMask bv).toNat := by
    have h1 : 2 ^ 0 = (1 : Nat) := rfl
    have h2 : 2 ^ 1 = (2 : Nat) := rfl
    have h4 : 2 ^ 2 = (4 : Nat) := rfl
    rw [h1, h2, h4, hspecval]
    simp [CNat0, CNat1, CNat2]
  let v2 : Nat := ((0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0))
    + (if CNat2 then 2 ^ 2 else 0)
  have hret : ExS Gen.prog
      ⟨loc.upd 1 (.int IntTy.u32 v2), m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 v2)))
      ⟨loc.upd 1 (.int IntTy.u32 v2), m, ro⟩ :=
    ExS.ret (EvE.var (show (loc.upd 1 (.int IntTy.u32 v2)) 1
      = some (.int IntTy.u32 v2) from Locals.upd_same _ _ _))
  have hbody := ExS.seq hset0 (ExS.seq hstep0 (ExS.seq hstep1 (ExS.seq hstep2 hret)))
  have hbody2 : ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.seq
          (.ite (.bin .lt (some IntTy.u64) (.load (Ty.int IntTy.u64) (.field (.var 0) 32))
            (.cast IntTy.u64 (.const (.int IntTy.u32 1)))) (flagStmt 0) .skip)
          (.seq
            (.ite (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
              (.const (.int IntTy.u32 0)))
              (.lor (.lor (.bin .lt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
                  (.const (.int IntTy.u32 4)))
                (.bin .gt (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
                  (.const (.int IntTy.u32 252))))
                (.bin .ne (some IntTy.u32)
                  (.bin .band (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
                    (.const (.int IntTy.u32 3))) (.const (.int IntTy.u32 0))))) (flagStmt 1) .skip)
            (.seq
              (.ite (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
                (.const (.int IntTy.i32 0)))
                (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
                  (.const (.int IntTy.i32 34962))))
                (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 44))
                  (.const (.int IntTy.i32 34963)))) (flagStmt 2) .skip)
              (.ret (some (.var 1)))))))
      (.ret (some (.int IntTy.u32 v2)))
      ⟨loc.upd 1 (.int IntTy.u32 v2), m, ro⟩ := hbody
  have hv2' : v2 = (Validate.bufferViewMask bv).toNat := hv2
  rw [hv2'] at hbody2
  simpa [Gen.tg3__spec_buffer_view_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32, IntTy.u64]
    using hbody2


theorem int32_lt_iff_toInt (x y : Int32) : (x < y) ↔ (x.toInt < y.toInt) := by
  have h := BitVec.slt_iff_toInt_lt (x := x.toBitVec) (y := y.toBitVec)
  show (x.toBitVec.slt y.toBitVec = true) ↔ (x.toInt < y.toInt)
  rw [h]
  rfl

theorem int32_gt_iff_toInt (x y : Int32) : (x > y) ↔ (x.toInt > y.toInt) := by
  rw [show (x > y) ↔ (y < x) from Iff.rfl, int32_lt_iff_toInt]

theorem evalBin_lt_i32_toInt (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a < IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_gt_i32_toInt (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a > IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem toInt_lit (c : Nat) (hc : c < 2147483648) :
    IntTy.toInt IntTy.i32 c = (c : Int) := by
  rw [toInt_i32_eq c (by omega), if_pos hc]

theorem samplerMask_toNat (s : Sampler) :
    (Validate.samplerMask s).toNat =
      (if (GlTF.wrap32 s.magFilter != 4294967295 && GlTF.wrap32 s.magFilter != 9728 &&
           GlTF.wrap32 s.magFilter != 9729) then (1 : Nat) else 0)
      + (if (GlTF.wrap32 s.minFilter != 4294967295 &&
            (decide (s.minFilter.toInt < 9728) ||
             (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984)) ||
             decide (s.minFilter.toInt > 9987))) then 2 else 0)
      + (if (((GlTF.wrap32 s.wrapS != 10497 && GlTF.wrap32 s.wrapS != 33071 &&
              GlTF.wrap32 s.wrapS != 33648) ||
             (GlTF.wrap32 s.wrapT != 10497 && GlTF.wrap32 s.wrapT != 33071 &&
              GlTF.wrap32 s.wrapT != 33648))) then 4 else 0) := by
  unfold Validate.samplerMask Validate.wrapBad
  rw [mask3_toNat]
  have hnegm : (s.magFilter != (-1 : Int32)) = (GlTF.wrap32 s.magFilter != 4294967295) := by
    simpa using i32_bne_ofNat s.magFilter 4294967295 (by decide)
  have hm9728 : (s.magFilter != (9728 : Int32)) = (GlTF.wrap32 s.magFilter != 9728) := by
    simpa using i32_bne_ofNat s.magFilter 9728 (by decide)
  have hm9729 : (s.magFilter != (9729 : Int32)) = (GlTF.wrap32 s.magFilter != 9729) := by
    simpa using i32_bne_ofNat s.magFilter 9729 (by decide)
  have e0 : (s.magFilter != -1 && s.magFilter != 9728 && s.magFilter != 9729)
      = (GlTF.wrap32 s.magFilter != 4294967295 && GlTF.wrap32 s.magFilter != 9728 &&
         GlTF.wrap32 s.magFilter != 9729) := by
    rw [hnegm, hm9728, hm9729]
  have hnegn : (s.minFilter != (-1 : Int32)) = (GlTF.wrap32 s.minFilter != 4294967295) := by
    simpa using i32_bne_ofNat s.minFilter 4294967295 (by decide)
  have dl1 : decide (s.minFilter < (9728 : Int32)) = decide (s.minFilter.toInt < 9728) := by
    apply decide_eq_decide.mpr
    rw [int32_lt_iff_toInt]
    have : (9728 : Int32).toInt = 9728 := by decide
    rw [this]
  have dg1 : decide (s.minFilter > (9729 : Int32)) = decide (s.minFilter.toInt > 9729) := by
    apply decide_eq_decide.mpr
    rw [int32_gt_iff_toInt]
    have : (9729 : Int32).toInt = 9729 := by decide
    rw [this]
  have dl2 : decide (s.minFilter < (9984 : Int32)) = decide (s.minFilter.toInt < 9984) := by
    apply decide_eq_decide.mpr
    rw [int32_lt_iff_toInt]
    have : (9984 : Int32).toInt = 9984 := by decide
    rw [this]
  have dg2 : decide (s.minFilter > (9987 : Int32)) = decide (s.minFilter.toInt > 9987) := by
    apply decide_eq_decide.mpr
    rw [int32_gt_iff_toInt]
    have : (9987 : Int32).toInt = 9987 := by decide
    rw [this]
  have e1 : (s.minFilter != -1 &&
        (decide (s.minFilter < 9728) ||
         (decide (s.minFilter > 9729) && decide (s.minFilter < 9984)) ||
         decide (s.minFilter > 9987)))
      = (GlTF.wrap32 s.minFilter != 4294967295 &&
        (decide (s.minFilter.toInt < 9728) ||
         (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984)) ||
         decide (s.minFilter.toInt > 9987))) := by
    rw [hnegn, dl1, dg1, dl2, dg2]
  have hws1 : (s.wrapS != (10497 : Int32)) = (GlTF.wrap32 s.wrapS != 10497) := by
    simpa using i32_bne_ofNat s.wrapS 10497 (by decide)
  have hws2 : (s.wrapS != (33071 : Int32)) = (GlTF.wrap32 s.wrapS != 33071) := by
    simpa using i32_bne_ofNat s.wrapS 33071 (by decide)
  have hws3 : (s.wrapS != (33648 : Int32)) = (GlTF.wrap32 s.wrapS != 33648) := by
    simpa using i32_bne_ofNat s.wrapS 33648 (by decide)
  have hwt1 : (s.wrapT != (10497 : Int32)) = (GlTF.wrap32 s.wrapT != 10497) := by
    simpa using i32_bne_ofNat s.wrapT 10497 (by decide)
  have hwt2 : (s.wrapT != (33071 : Int32)) = (GlTF.wrap32 s.wrapT != 33071) := by
    simpa using i32_bne_ofNat s.wrapT 33071 (by decide)
  have hwt3 : (s.wrapT != (33648 : Int32)) = (GlTF.wrap32 s.wrapT != 33648) := by
    simpa using i32_bne_ofNat s.wrapT 33648 (by decide)
  have e2 : ((s.wrapS != 10497 && s.wrapS != 33071 && s.wrapS != 33648) ||
        (s.wrapT != 10497 && s.wrapT != 33071 && s.wrapT != 33648))
      = ((GlTF.wrap32 s.wrapS != 10497 && GlTF.wrap32 s.wrapS != 33071 &&
          GlTF.wrap32 s.wrapS != 33648) ||
         (GlTF.wrap32 s.wrapT != 10497 && GlTF.wrap32 s.wrapT != 33071 &&
          GlTF.wrap32 s.wrapT != 33648)) := by
    rw [hws1, hws2, hws3, hwt1, hwt2, hwt3]
  rw [e0, e1, e2]

theorem int32_toInt_eq_nat (x : Int32) (c : Nat) (hc : c < 2147483648) :
    (x.toInt = (c : Int)) ↔ (GlTF.wrap32 x = c) := by
  have hw := w32 x
  rw [int32_toInt_eq x]
  by_cases h1 : GlTF.wrap32 x < 2147483648
  · rw [if_pos h1]
    constructor
    · intro h; omega
    · intro h; rw [h]
  · rw [if_neg h1]
    constructor
    · intro h; omega
    · intro h; omega

theorem toInt_bne_neg_one (x : Int32) :
    decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 x) ≠ IntTy.toInt IntTy.i32 4294967295)
      = (GlTF.wrap32 x != 4294967295) := by
  rw [Bool.eq_iff_iff]
  have hneg1 : IntTy.toInt IntTy.i32 4294967295 = -1 := by decide
  simp only [toInt_i32_wrap32', hneg1, bne_iff_ne, decide_eq_true_eq]
  show ¬(x.toInt = -1) ↔ ¬(GlTF.wrap32 x = 4294967295)
  rw [int32_toInt_neg_one x, wrap32_eq_max x]

theorem decide_ne_eq_bne (a c : Nat) : decide (a ≠ c) = (a != c) := by
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

theorem evalBin_ne_i32_gen (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a ≠ IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem sampler_mask_correct (loc : Locals) (m : Mem) (sp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (s : Sampler)
    (h0 : loc 0 = some (.ptr sp q)) (hm : m sp = some blk)
    (hblk : q + 32 ≤ blk.length)
    (hmag : List.take 4 (List.drop (q + 20) blk) = encodeLE 4 (GlTF.wrap32 s.magFilter))
    (hmin : List.take 4 (List.drop (q + 16) blk) = encodeLE 4 (GlTF.wrap32 s.minFilter))
    (hws : List.take 4 (List.drop (q + 24) blk) = encodeLE 4 (GlTF.wrap32 s.wrapS))
    (hwt : List.take 4 (List.drop (q + 28) blk) = encodeLE 4 (GlTF.wrap32 s.wrapT)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_sampler_mask.body
      (.ret (some (.int IntTy.u32 (Validate.samplerMask s).toNat)))
      ⟨loc.upd 1 (.int IntTy.u32 (Validate.samplerMask s).toNat), m, ro⟩ := by
  let CNat0 : Bool := GlTF.wrap32 s.magFilter != 4294967295 && GlTF.wrap32 s.magFilter != 9728 &&
    GlTF.wrap32 s.magFilter != 9729
  let CNat1 : Bool := GlTF.wrap32 s.minFilter != 4294967295 &&
    (decide (s.minFilter.toInt < 9728) ||
     (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984)) ||
     decide (s.minFilter.toInt > 9987))
  let CNat2 : Bool := (GlTF.wrap32 s.wrapS != 10497 && GlTF.wrap32 s.wrapS != 33071 &&
    GlTF.wrap32 s.wrapS != 33648) ||
    (GlTF.wrap32 s.wrapT != 10497 && GlTF.wrap32 s.wrapT != 33071 &&
     GlTF.wrap32 s.wrapT != 33648)
  have hspecval : (Validate.samplerMask s).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) := samplerMask_toNat s
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- step 0: magFilter
  have hm20 : ∀ (r : Nat), EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r), m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 20)) (.int IntTy.i32 (GlTF.wrap32 s.magFilter)) := by
    intro r
    exact varLoad _ m ro 0 sp q blk (by simp [Locals.upd_ne, h0]) hm 20 IntTy.i32 4
      (by rfl) (by omega) _ (w32 _) hmag
  have hneg : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))) (.int IntTy.i32 4294967295) :=
    EvE.un (EvE.const _) evalUn_neg_i32_one
  have hne_m1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
        (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (boolVal (GlTF.wrap32 s.magFilter != 4294967295)) := by
    have hb := EvE.bin (hm20 0) hneg
      (evalBin_ne_i32_gen _ 4294967295 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.magFilter) ≠
        IntTy.toInt IntTy.i32 4294967295) =
        boolVal (GlTF.wrap32 s.magFilter != 4294967295) :=
      congrArg boolVal (toInt_bne_neg_one s.magFilter)
    rw [hv] at hb
    exact hb
  have hne_m2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
        (.const (.int IntTy.i32 9728)))
      (boolVal (GlTF.wrap32 s.magFilter != 9728)) := by
    have hb := EvE.bin (hm20 0) (EvE.const _) (evalBin_ne_i32 _ 9728 (w32 _) (by decide))
    have hv : boolVal (GlTF.wrap32 s.magFilter ≠ 9728) =
        boolVal (GlTF.wrap32 s.magFilter != 9728) :=
      congrArg boolVal (decide_ne_eq_bne _ _)
    rw [hv] at hb
    exact hb
  have hne_m3 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
        (.const (.int IntTy.i32 9729)))
      (boolVal (GlTF.wrap32 s.magFilter != 9729)) := by
    have hb := EvE.bin (hm20 0) (EvE.const _) (evalBin_ne_i32 _ 9729 (w32 _) (by decide))
    have hv : boolVal (GlTF.wrap32 s.magFilter ≠ 9729) =
        boolVal (GlTF.wrap32 s.magFilter != 9729) :=
      congrArg boolVal (decide_ne_eq_bne _ _)
    rw [hv] at hb
    exact hb
  have hcond0 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.const (.int IntTy.i32 9728))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.const (.int IntTy.i32 9729))))
      (boolVal CNat0) :=
    evLandBool _ m ro _ _ _ _ (evLandBool _ m ro _ _ _ _ hne_m1 hne_m2) hne_m3
  have hstep0 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.ite (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.const (.int IntTy.i32 9728))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 20))
          (.const (.int IntTy.i32 9729)))) (flagStmt 0) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩ := by
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 0)) m ro 0 CNat0 _ hcond0 0
      (Locals.upd_same _ _ _) (by decide) (by decide) (by decide)
    simpa [Locals.upd_upd] using h
  -- step 1: minFilter
  let r1 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  have hload_min : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 16)) (.int IntTy.i32 (GlTF.wrap32 s.minFilter)) :=
    varLoad _ m ro 0 sp q blk (by simp [Locals.upd_ne, h0]) hm 16 IntTy.i32 4
      (by rfl) (by omega) _ (w32 _) hmin
  have hne_n1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
        (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (boolVal (GlTF.wrap32 s.minFilter != 4294967295)) := by
    have hb := EvE.bin hload_min (EvE.un (EvE.const _) evalUn_neg_i32_one)
      (evalBin_ne_i32_gen _ 4294967295 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.minFilter) ≠
        IntTy.toInt IntTy.i32 4294967295) =
        boolVal (GlTF.wrap32 s.minFilter != 4294967295) :=
      congrArg boolVal (toInt_bne_neg_one s.minFilter)
    rw [hv] at hb
    exact hb
  have hlt_9728 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
        (.const (.int IntTy.i32 9728)))
      (boolVal (decide (s.minFilter.toInt < 9728))) := by
    have hb := EvE.bin hload_min (EvE.const _) (evalBin_lt_i32_toInt _ 9728 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.minFilter) <
        IntTy.toInt IntTy.i32 9728) = boolVal (s.minFilter.toInt < 9728) := by
      congr 1
      apply decide_eq_decide.mpr
      rw [toInt_i32_wrap32', toInt_lit 9728 (by decide)]
      simp
    rw [hv] at hb
    exact hb
  have hgt_9729 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
        (.const (.int IntTy.i32 9729)))
      (boolVal (decide (s.minFilter.toInt > 9729))) := by
    have hb := EvE.bin hload_min (EvE.const _) (evalBin_gt_i32_toInt _ 9729 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.minFilter) >
        IntTy.toInt IntTy.i32 9729) = boolVal (s.minFilter.toInt > 9729) := by
      congr 1
      apply decide_eq_decide.mpr
      rw [toInt_i32_wrap32', toInt_lit 9729 (by decide)]
      simp
    rw [hv] at hb
    exact hb
  have hlt_9984 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
        (.const (.int IntTy.i32 9984)))
      (boolVal (decide (s.minFilter.toInt < 9984))) := by
    have hb := EvE.bin hload_min (EvE.const _) (evalBin_lt_i32_toInt _ 9984 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.minFilter) <
        IntTy.toInt IntTy.i32 9984) = boolVal (s.minFilter.toInt < 9984) := by
      congr 1
      apply decide_eq_decide.mpr
      rw [toInt_i32_wrap32', toInt_lit 9984 (by decide)]
      simp
    rw [hv] at hb
    exact hb
  have hgt_9987 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
        (.const (.int IntTy.i32 9987)))
      (boolVal (decide (s.minFilter.toInt > 9987))) := by
    have hb := EvE.bin hload_min (EvE.const _) (evalBin_gt_i32_toInt _ 9987 (w32 _) (by decide))
    have hv : boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 s.minFilter) >
        IntTy.toInt IntTy.i32 9987) = boolVal (s.minFilter.toInt > 9987) := by
      congr 1
      apply decide_eq_decide.mpr
      rw [toInt_i32_wrap32', toInt_lit 9987 (by decide)]
      simp
    rw [hv] at hb
    exact hb
  have hland_n : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.land (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.const (.int IntTy.i32 9729)))
        (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.const (.int IntTy.i32 9984))))
      (boolVal (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984))) :=
    evLandBool _ m ro _ _ _ _ hgt_9729 hlt_9984
  have hlor_n1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.lor (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.const (.int IntTy.i32 9728)))
        (.land (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9729)))
          (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9984)))))
      (boolVal (decide (s.minFilter.toInt < 9728) ||
        (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984)))) :=
    evLorBool _ m ro _ _ _ _ hlt_9728 hland_n
  have hlor_n2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.lor (.lor (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.const (.int IntTy.i32 9728)))
        (.land (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9729)))
          (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9984)))))
        (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.const (.int IntTy.i32 9987))))
      (boolVal (decide (s.minFilter.toInt < 9728) ||
        (decide (s.minFilter.toInt > 9729) && decide (s.minFilter.toInt < 9984)) ||
        decide (s.minFilter.toInt > 9987))) :=
    evLorBool _ m ro _ _ _ _ hlor_n1 hgt_9987
  have hcond1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.lor (.lor (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9728)))
          (.land (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
              (.const (.int IntTy.i32 9729)))
            (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
              (.const (.int IntTy.i32 9984)))))
          (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9987)))))
      (boolVal CNat1) :=
    evLandBool _ m ro _ _ _ _ hne_n1 hlor_n2
  have hstep1 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.ite (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.lor (.lor (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9728)))
          (.land (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
              (.const (.int IntTy.i32 9729)))
            (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
              (.const (.int IntTy.i32 9984)))))
          (.bin .gt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 16))
            (.const (.int IntTy.i32 9987))))) (flagStmt 1) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (r1 + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩ := by
    have hpow : r1 < 2 ^ 1 := by
      show 0 + (if CNat0 then 2 ^ 0 else 0) < 2 ^ 1
      by_cases h : CNat0 = true <;> simp [h]
    have hr : r1 < 4294967296 := by
      show 0 + (if CNat0 then 2 ^ 0 else 0) < 4294967296
      by_cases h : CNat0 = true <;> simp [h]
    have h1' : (loc.upd 1 (.int IntTy.u32 r1)) 1 = some (.int IntTy.u32 r1) :=
      Locals.upd_same _ _ _
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 r1)) m ro 1 CNat1 _ hcond1 r1 h1' hr
      (by decide) hpow
    simpa [Locals.upd_upd] using h
  -- step 2: wrapS / wrapT
  let r2 : Nat := r1 + (if CNat1 then 2 ^ 1 else 0)
  have hload_ws : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 24)) (.int IntTy.i32 (GlTF.wrap32 s.wrapS)) :=
    varLoad _ m ro 0 sp q blk (by simp [Locals.upd_ne, h0]) hm 24 IntTy.i32 4
      (by rfl) (by omega) _ (w32 _) hws
  have hload_wt : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 28)) (.int IntTy.i32 (GlTF.wrap32 s.wrapT)) :=
    varLoad _ m ro 0 sp q blk (by simp [Locals.upd_ne, h0]) hm 28 IntTy.i32 4
      (by rfl) (by omega) _ (w32 _) hwt
  have hwS : ∀ (c : Nat), c < 2147483648 →
      EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 c)))
        (boolVal (GlTF.wrap32 s.wrapS != c)) := by
    intro c hc
    have hb := EvE.bin hload_ws (EvE.const _) (evalBin_ne_i32 _ c (w32 _) hc)
    have hv : boolVal (GlTF.wrap32 s.wrapS ≠ c) = boolVal (GlTF.wrap32 s.wrapS != c) :=
      congrArg boolVal (decide_ne_eq_bne _ _)
    rw [hv] at hb
    exact hb
  have hwT : ∀ (c : Nat), c < 2147483648 →
      EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 c)))
        (boolVal (GlTF.wrap32 s.wrapT != c)) := by
    intro c hc
    have hb := EvE.bin hload_wt (EvE.const _) (evalBin_ne_i32 _ c (w32 _) hc)
    have hv : boolVal (GlTF.wrap32 s.wrapT ≠ c) = boolVal (GlTF.wrap32 s.wrapT != c) :=
      congrArg boolVal (decide_ne_eq_bne _ _)
    rw [hv] at hb
    exact hb
  have hScond : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33648))))
      (boolVal (GlTF.wrap32 s.wrapS != 10497 && GlTF.wrap32 s.wrapS != 33071 &&
        GlTF.wrap32 s.wrapS != 33648)) :=
    evLandBool _ m ro _ _ _ _
      (evLandBool _ m ro _ _ _ _ (hwS 10497 (by decide)) (hwS 33071 (by decide)))
      (hwS 33648 (by decide))
  have hTcond : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33648))))
      (boolVal (GlTF.wrap32 s.wrapT != 10497 && GlTF.wrap32 s.wrapT != 33071 &&
        GlTF.wrap32 s.wrapT != 33648)) :=
    evLandBool _ m ro _ _ _ _
      (evLandBool _ m ro _ _ _ _ (hwT 10497 (by decide)) (hwT 33071 (by decide)))
      (hwT 33648 (by decide))
  have hcond2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.lor (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33648))))
        (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33648)))))
      (boolVal CNat2) :=
    evLorBool _ m ro _ _ _ _ hScond hTcond
  have hstep2 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r2), m, ro⟩
      (.ite (.lor (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 24))
          (.const (.int IntTy.i32 33648))))
        (.land (.land (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 10497)))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33071))))
        (.bin .ne (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 28))
          (.const (.int IntTy.i32 33648))))) (flagStmt 2) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (r2 + (if CNat2 then 2 ^ 2 else 0))), m, ro⟩ := by
    have hpow : r2 < 2 ^ 2 := by
      show (0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0) < 2 ^ 2
      by_cases h0 : CNat0 = true <;> by_cases h1 : CNat1 = true <;> simp [h0, h1]
    have hr : r2 < 4294967296 := by
      show (0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0) < 4294967296
      by_cases h0 : CNat0 = true <;> by_cases h1 : CNat1 = true <;> simp [h0, h1]
    have h1' : (loc.upd 1 (.int IntTy.u32 r2)) 1 = some (.int IntTy.u32 r2) :=
      Locals.upd_same _ _ _
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 r2)) m ro 2 CNat2 _ hcond2 r2 h1' hr
      (by decide) hpow
    simpa [Locals.upd_upd] using h
  -- return
  have hv2 : r2 + (if CNat2 then 2 ^ 2 else 0) = (Validate.samplerMask s).toNat := by
    have h1 : 2 ^ 0 = (1 : Nat) := rfl
    have h2 : 2 ^ 1 = (2 : Nat) := rfl
    have h4 : 2 ^ 2 = (4 : Nat) := rfl
    show r2 + (if CNat2 then 2 ^ 2 else 0) = _
    simp only [r2, r1, h1, h2, h4]
    rw [hspecval]
    simp
  let v2 : Nat := r2 + (if CNat2 then 2 ^ 2 else 0)
  have hret : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 v2), m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 v2)))
      ⟨loc.upd 1 (.int IntTy.u32 v2), m, ro⟩ :=
    ExS.ret (EvE.var (show (loc.upd 1 (.int IntTy.u32 v2)) 1 = some (.int IntTy.u32 v2)
      from Locals.upd_same _ _ _))
  have hbody := ExS.seq hset0 (ExS.seq hstep0 (ExS.seq hstep1 (ExS.seq hstep2 hret)))
  have hv2' : v2 = (Validate.samplerMask s).toNat := hv2
  rw [hv2'] at hbody
  simpa [Gen.tg3__spec_sampler_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32] using hbody

/-! ## Embedded `tg3_str` fields (nonzero pointer offsets) -/

theorem varLoadAt (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (fblk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some fblk)
    (o : Nat) (t : IntTy) (w : Nat) (hw : t.width / 8 = w) (hq : q + o + w ≤ fblk.length)
    (v : Nat) (hv : v < 256 ^ w)
    (he : List.take w (List.drop (q + o) fblk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load (Ty.int t) (.field (.var i) o)) (.int t v) := by
  refine EvE.of_eq 25 (fun n => ?_)
  simp [Gen.prog, evalExpr, evalBin, evalBinInt, binInt, load, readBytes, ptrAddN,
    decodeLE_encodeLE, IntTy.toInt, IntTy.bytes, Ty.size, Nat.mod_eq_of_lt, isPtr, ptrEq,
    C.guard, hp, hm, show q + o ≤ fblk.length by omega, hq, hw, hv, Nat.mod_eq_of_lt hv, he]

theorem evStrDataPtrAt (loc : Locals) (m : Mem) (ro : Bool) (pa q : Nat) (da : Loc) (i : Nat)
    (ablk : Block)
    (h0 : loc i = some (.ptr pa q)) (hma : m pa = some ablk)
    (hab : q + 16 ≤ ablk.length)
    (hda : List.take 8 (List.drop q ablk) = encodeLE 8 (ptrPack (.ptr da.b da.o)))
    (hda_lt : da.Ok) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var i) 0)) (.ptr da.b da.o) := by
  have hf : EvE Gen.prog ⟨loc, m, ro⟩ (.field (.var i) 0) (.ptr pa q) := by
    refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) h0) ?_
    simp [ptrAddN, hma, show q ≤ ablk.length by omega]
  have hpval : ptrPack (.ptr da.b da.o) < 256 ^ 8 := Loc.pack_lt hda_lt
  have hload : load m .ptr (.ptr pa q) = .ok (.ptr da.b da.o) := by
    have h := load_ptr_of_block m pa ablk q (ptrPack (.ptr da.b da.o)) hma (by omega) hpval hda
    rw [ptrUnpack_pack da.b da.o hda_lt.1 (by have := hda_lt.2; omega)] at h
    exact h
  exact EvE.load hf hload

theorem evStrLenAt (loc : Locals) (m : Mem) (ro : Bool) (pa q : Nat) (ablk : Block) (x : Bytes)
    (i : Nat) (h0 : loc i = some (.ptr pa q)) (hma : m pa = some ablk)
    (hab : q + 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop (q + 8) ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var i) 8)) (.int IntTy.u32 x.length) :=
  varLoadAt loc m ro i pa q ablk h0 hma 8 IntTy.u32 4 (by rfl) (by omega)
    x.length (by simpa using hxlen) halen

theorem evStrLenZeroAt (loc : Locals) (m : Mem) (ro : Bool) (pa q : Nat) (ablk : Block)
    (x : Bytes) (h0 : loc 0 = some (.ptr pa q)) (hma : m pa = some ablk)
    (hab : q + 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop (q + 8) ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
        (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (boolVal (x.length = 0)) := by
  have hla := evStrLenAt loc m ro pa q ablk x 0 h0 hma hab hxlen halen
  have hzcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  exact EvE.bin hla hzcast (evalBin_eq_u32 x.length 0 hxlen (by decide))

theorem evStrLen64At (loc : Locals) (m : Mem) (ro : Bool) (pa q : Nat) (ablk : Block)
    (x : Bytes) (h0 : loc 0 = some (.ptr pa q)) (hma : m pa = some ablk)
    (hab : q + 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop (q + 8) ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8)))
      (.int IntTy.u64 x.length) :=
  evCastU32ToU64 loc m ro x.length _ hxlen (evStrLenAt loc m ro pa q ablk x 0 h0 hma hab hxlen halen)

theorem evStrCmpCstrRo (loc : Locals) (m : Mem) (ro : Bool) (da : Loc) (cb ob : Nat)
    (adblk cblk : Block) (x cs : Bytes)
    (hda_blk : m da.b = some adblk) (hcb_blk : m cb = some cblk)
    (hx_le : da.o + x.length ≤ adblk.length)
    (hobn : ob + x.length ≤ cblk.length)
    (hx_take : (adblk.drop da.o).take x.length = x)
    (hcs_take : (cblk.drop ob).take x.length = cs)
    (hdata_a : EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var 0) 0)) (.ptr da.b da.o))
    (hd1 : loc 1 = some (.ptr cb ob))
    (hlen64 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8)))
      (.int IntTy.u64 x.length)) :
    EvE Gen.prog ⟨loc, m, ro⟩ strEqCstrCmpExpr
      (.int IntTy.i32 (if x = cs then 1 else 0)) := by
  obtain ⟨v, hmc, hv32⟩ := memcmpAt_result_lt (m := m) (ba := da.b) (bb := cb)
    (oa := da.o) (ob := ob) (n := x.length) hda_blk hcb_blk (by omega) (by omega)
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.int IntTy.i32 v) :=
    EvE.memcmp hdata_a (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hd1)
      hlen64 hmc
  have hcmpzero : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.i32)
        (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
          (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
        (.const (.int IntTy.i32 0)))
      (boolVal (v = 0)) :=
    EvE.bin hcmp (EvE.const _) (evalBin_eq_i32_zero v hv32)
  have hveq : (v = 0) ↔ x = cs := by
    have hm := memcmpAt_zero_iff hda_blk hcb_blk (by omega) (by omega) hmc
    rw [hm, hx_take, hcs_take]
  show EvE Gen.prog ⟨loc, m, ro⟩
    (.cond (.bin .eq (some IntTy.i32)
      (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.const (.int IntTy.i32 0)))
      (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
    (.int IntTy.i32 (if x = cs then 1 else 0))
  by_cases hv0 : v = 0
  · have ht : truthy (boolVal (decide (v = 0))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hv0)
    have hxy' : x = cs := hveq.mp hv0
    have h : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.i32)
          (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
          (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))) (.int IntTy.i32 1) :=
      EvE.cond (bc := true) hcmpzero ht (EvE.const _)
    have hv1 : (if x = cs then (1 : Nat) else 0) = 1 := if_pos hxy'
    rw [hv1]
    exact h
  · have hf : truthy (boolVal (decide (v = 0))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hv0)
    have hxy' : ¬ x = cs := fun h => hv0 (hveq.mpr h)
    have h : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.i32)
          (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
          (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))) (.int IntTy.i32 0) :=
      EvE.cond (bc := false) hcmpzero hf (EvE.const _)
    have hv1 : (if x = cs then (1 : Nat) else 0) = 0 := if_neg hxy'
    rw [hv1]
    exact h

theorem strEqCstrPtrAt (loc : Locals) (m : Mem) (ro : Bool) (pa q cb ob : Nat) (da : Loc)
    (ablk cblk adblk : Block) (a cs : Bytes)
    (h0 : loc 0 = some (.ptr pa q)) (h1 : loc 1 = some (.ptr cb ob))
    (hma : m pa = some ablk) (hcb : m cb = some cblk)
    (hab : q + 16 ≤ ablk.length)
    (halen : List.take 4 (List.drop (q + 8) ablk) = encodeLE 4 a.length)
    (ha_lt : a.length < 4294967296)
    (hda : 0 < a.length → List.take 8 (List.drop q ablk) = encodeLE 8 (ptrPack (.ptr da.b da.o)))
    (hda_lt : da.Ok) (hda_blk : m da.b = some adblk)
    (ha_le : da.o + a.length ≤ adblk.length) (ha_take : (adblk.drop da.o).take a.length = a)
    (hcs_take : (cblk.drop ob).take cs.length = cs)
    (hnul : cblk[ob + cs.length]? = some 0)
    (hnonul : ∀ i < cs.length, cs[i]? ≠ some 0)
    (hcs_lt : cs.length < 4294967296) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__str_eq_cstr.body
      (.ret (some (.int IntTy.i32 (if a = cs then 1 else 0))))
      ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, ro⟩ := by
  show ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.ite (.un .lnot IntTy.i32 (.var 1))
          (.ret (some strEqCstrNullExpr)) .skip)
        (.seq (.set 2 (.cast IntTy.u32 (.strlen (.var 1))))
          (.seq (.ite (.bin .ne (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.seq (.ite (.bin .eq (some IntTy.u32)
                  (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                  (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              (.ret (some strEqCstrCmpExpr))))))
      (.ret (some (.int IntTy.i32 (if a = cs then 1 else 0))))
      ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, ro⟩
  -- the NULL test takes the else branch
  have hptr : truthy (.ptr cb ob : Val) = .ok true := rfl
  have hnot := evLnotTrue loc m ro (.var 1) (.ptr cb ob)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1) hptr
  have hf : truthy (boolVal false) = .ok false := truthy_boolVal false
  have hskip1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.var 1)) (.ret (some strEqCstrNullExpr)) .skip)
      .normal ⟨loc, m, ro⟩ :=
    ExS.ite (bc := false) hnot hf ExS.skip
  -- strlen
  have hstrlenFrom : strlenFrom cblk ob = some (ob + cs.length) := by
    refine strlenFrom_eq_of cblk cs.length ob hnul ?_
    intro i hi
    rw [getElem?_of_take_drop hcs_take i hi]
    exact hnonul i hi
  have hstrlenAt : strlenAt m (.ptr cb ob) = .ok (.int IntTy.u64 cs.length) := by
    simp only [strlenAt, hcb, hstrlenFrom]
    have hsub : ob + cs.length - ob = cs.length := by omega
    rw [hsub]
  have hstrlenE : EvE Gen.prog ⟨loc, m, ro⟩ (.strlen (.var 1)) (.int IntTy.u64 cs.length) :=
    EvE.strlen (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1) hstrlenAt
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.strlen (.var 1))) (.int IntTy.u32 cs.length) := by
    refine EvE.cast hstrlenE ?_
    simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : cs.length < 4294967296)]
  have hset : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.strlen (.var 1))))
      .normal ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, ro⟩ :=
    ExS.set hcast
  let loc2 : Locals := loc.upd 2 (.int IntTy.u32 cs.length)
  have h0' : loc2 0 = some (.ptr pa q) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 0 = some (.ptr pa q)
    simp [Locals.upd, h0]
  have h1' : loc2 1 = some (.ptr cb ob) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 1 = some (.ptr cb ob)
    simp [Locals.upd, h1]
  have h2' : loc2 2 = some (.int IntTy.u32 cs.length) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 2 = some (.int IntTy.u32 cs.length)
    simp [Locals.upd]
  -- compare lengths
  have hlen2 := evStrLenAt loc2 m ro pa q ablk a 0 h0' hma hab ha_lt halen
  have hne : EvE Gen.prog ⟨loc2, m, ro⟩
      (.bin .ne (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
      (boolVal (a.length ≠ cs.length)) :=
    EvE.bin hlen2 (EvE.var (p := Gen.prog) (s := ⟨loc2, m, ro⟩) (i := 2) h2')
      (evalBin_ne_u32 a.length cs.length ha_lt hcs_lt)
  have heq0 := evStrLenZeroAt loc2 m ro pa q ablk a h0' hma hab ha_lt halen
  by_cases hxy : a.length = cs.length
  · have hnt : truthy (boolVal (decide (a.length ≠ cs.length))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr (by omega))
    have hskipne : ExS Gen.prog ⟨loc2, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc2, m, ro⟩ :=
      ExS.ite (bc := false) hne hnt ExS.skip
    by_cases hz : a.length = 0
    · have hcsz : cs.length = 0 := by omega
      have hac : a = cs := by
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero hz
        have hc0 : cs = [] := List.eq_nil_of_length_eq_zero hcsz
        rw [ha0, hc0]
      have htt : truthy (boolVal (decide (a.length = 0))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hz)
      have hite_eq0 : ExS Gen.prog ⟨loc2, m, ro⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          (.ret (some (.int IntTy.i32 1))) ⟨loc2, m, ro⟩ :=
        ExS.ite (bc := true) heq0 htt (ExS.ret (EvE.const _))
      have hval : (if a = cs then (1 : Nat) else 0) = 1 := if_pos hac
      rw [hval]
      exact ExS.seq hskip1 (ExS.seq hset (ExS.seq hskipne (ExS.seq_ret hite_eq0)))
    · have hft : truthy (boolVal (decide (a.length = 0))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hz)
      have hskip0 : ExS Gen.prog ⟨loc2, m, ro⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .normal ⟨loc2, m, ro⟩ :=
        ExS.ite (bc := false) heq0 hft ExS.skip
      have hdata_a := evStrDataPtrAt loc2 m ro pa q da 0 ablk h0' hma hab (hda (by omega)) hda_lt
      have hlen64 := evStrLen64At loc2 m ro pa q ablk a h0' hma hab ha_lt halen
      have hcs_take_x : (cblk.drop ob).take a.length = cs := by
        rw [hxy]; exact hcs_take
      have hobn : ob + a.length ≤ cblk.length := by
        have := List.getElem?_eq_some_iff.mp hnul
        obtain ⟨h, _⟩ := this
        omega
      have hcmp := evStrCmpCstrRo loc2 m ro da cb ob adblk cblk a cs hda_blk hcb
        ha_le hobn ha_take hcs_take_x hdata_a h1' hlen64
      exact ExS.seq hskip1 (ExS.seq hset (ExS.seq hskipne (ExS.seq hskip0 (ExS.ret hcmp))))
  · have htt : truthy (boolVal (decide (a.length ≠ cs.length))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hxy)
    have hite_ne : ExS Gen.prog ⟨loc2, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc2, m, ro⟩ :=
      ExS.ite (bc := true) hne htt (ExS.ret (EvE.const _))
    have hneq : ¬ a = cs := fun h => hxy (by rw [h])
    have hval : (if a = cs then (1 : Nat) else 0) = 0 := if_neg hneq
    rw [hval]
    exact ExS.seq hskip1 (ExS.seq hset (ExS.seq_ret hite_ne))

theorem evStrEqCstr (loc : Locals) (m : Mem) (ro : Bool) (pa q cb ob : Nat) (da : Loc)
    (ablk cblk adblk : Block) (a cs : Bytes) (a1 : Expr)
    (ha1 : EvE Gen.prog ⟨loc, m, ro⟩ a1 (.ptr pa q))
    (hma : m pa = some ablk) (hcb : m cb = some cblk)
    (hab : q + 16 ≤ ablk.length)
    (halen : List.take 4 (List.drop (q + 8) ablk) = encodeLE 4 a.length)
    (ha_lt : a.length < 4294967296)
    (hda : 0 < a.length → List.take 8 (List.drop q ablk) = encodeLE 8 (ptrPack (.ptr da.b da.o)))
    (hda_lt : da.Ok) (hda_blk : m da.b = some adblk)
    (ha_le : da.o + a.length ≤ adblk.length) (ha_take : (adblk.drop da.o).take a.length = a)
    (hcs_take : (cblk.drop ob).take cs.length = cs)
    (hnul : cblk[ob + cs.length]? = some 0)
    (hnonul : ∀ i < cs.length, cs[i]? ≠ some 0)
    (hcs_lt : cs.length < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 26 [a1, .const (.ptr cb ob)])
      (.int IntTy.i32 (if a = cs then 1 else 0)) := by
  have hfl0 : frameLocals Gen.tg3__str_eq_cstr.params [.ptr pa q, .ptr cb ob] 0
      = some (.ptr pa q) := by
    show (match List.idxOf? 0 [0, 1] with
      | some k => [Val.ptr pa q, Val.ptr cb ob][k]? | none => none) = _
    rfl
  have hfl1 : frameLocals Gen.tg3__str_eq_cstr.params [.ptr pa q, .ptr cb ob] 1
      = some (.ptr cb ob) := by
    show (match List.idxOf? 1 [0, 1] with
      | some k => [Val.ptr pa q, Val.ptr cb ob][k]? | none => none) = _
    rfl
  have hbody := strEqCstrPtrAt
    (loc := frameLocals Gen.tg3__str_eq_cstr.params [.ptr pa q, .ptr cb ob])
    (m := m) (ro := true) pa q cb ob da ablk cblk adblk a cs hfl0 hfl1 hma hcb hab halen
    ha_lt hda hda_lt hda_blk ha_le ha_take hcs_take hnul hnonul hcs_lt
  refine EvE.call ?_ ?_ ?_ hbody
  · exact EvArgs.cons ha1 (EvArgs.cons (EvE.const (.ptr cb ob)) EvArgs.nil)
  · show Gen.prog 26 = some Gen.tg3__str_eq_cstr; rfl
  · rfl

theorem u64_beq_lit (a : UInt64) (c : Nat) (hc : c < 18446744073709551616) :
    (a == OfNat.ofNat c) = decide (a.toNat = c) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h' : a = OfNat.ofNat c := beq_iff_eq.mp h
    rw [h']
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hc]
  · intro h
    apply beq_iff_eq.mpr
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hc]
    exact h

theorem u64_bne_lit (a : UInt64) (c : Nat) (hc : c < 18446744073709551616) :
    (a != OfNat.ofNat c) = decide (a.toNat ≠ c) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h hh
    apply h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hc]
    exact hh
  · intro h he
    apply h
    have h2 := congrArg UInt64.toNat he
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hc] at h2
    exact h2

theorem nat_bne_zero_decide (n : Nat) : (n != 0) = decide (n ≠ 0) := by
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne]

theorem f64IsNaN_bits (x : F64) : f64IsNaN x.bits.toNat = x.isNaN := by
  unfold f64IsNaN F64.isNaN F64.expBits F64.fracBits
  have h1 : x.bits.toNat / 2 ^ 52 % 2 ^ 11 =
      ((x.bits >>> 52) &&& 0x7FF).toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have hb : (52 : UInt64).toNat % 64 = 52 := by decide
    rw [hb, Nat.shiftRight_eq_div_pow]
    have h7 : (0x7FF : UInt64).toNat = 2 ^ 11 - 1 := by decide
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : x.bits.toNat % 2 ^ 52 = (x.bits &&& 0xFFFFFFFFFFFFF).toNat := by
    rw [UInt64.toNat_and]
    have hm : (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hb1 : (((x.bits >>> 52) &&& 0x7FF) == 0x7FF) =
      decide (x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2047) := by
    have := u64_beq_lit ((x.bits >>> 52) &&& 0x7FF) 2047 (by decide)
    simpa [h1] using this
  have hb2 : (((x.bits &&& 0xFFFFFFFFFFFFF) != 0)) =
      decide (x.bits.toNat % 2 ^ 52 ≠ 0) := by
    have := u64_bne_lit (x.bits &&& 0xFFFFFFFFFFFFF) 0 (by decide)
    simpa [h2] using this
  rw [hb1, hb2, nat_bne_zero_decide]

theorem f64Key_bits (x : F64) : f64Key x.bits.toNat = F64.key x := by
  unfold f64Key F64.key F64.signBit
  have hm : (x.bits &&& 0x7FFFFFFFFFFFFFFF).toNat = x.bits.toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and]
    have h : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := by decide
    rw [h, Nat.and_two_pow_sub_one_eq_mod]
  have hsign : (((x.bits >>> 63) == 1)) = decide (x.bits.toNat / 2 ^ 63 = 1) := by
    have h1 : (x.bits >>> 63).toNat = x.bits.toNat / 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight]
      have hb : (63 : UInt64).toNat % 64 = 63 := by decide
      rw [hb, Nat.shiftRight_eq_div_pow]
    have hbe : (((x.bits >>> 63) == 1)) = decide ((x.bits >>> 63).toNat = 1) := by
      have := u64_beq_lit (x.bits >>> 63) 1 (by decide)
      simpa using this
    rw [hbe, h1]
  dsimp only
  rw [hm, hsign]
  have hlt : x.bits.toNat < 2 ^ 64 := x.bits.toNat_lt
  by_cases hc : x.bits.toNat / 2 ^ 63 = 1
  · simp [hc, show x.bits.toNat / 2 ^ 63 % 2 = 1 by omega]
  · have hne : x.bits.toNat / 2 ^ 63 = 0 := by omega
    simp [hc, hne]

theorem evalBin_ge_f64_zero (x : F64) :
    evalBin .ge none (.f64 x.bits.toNat) (.f64 0)
      = .ok (boolVal (F64.le F64.zero x)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64Key_bits x]
  have hnan0 : f64IsNaN 0 = false := by decide
  have hkey0 : f64Key 0 = 0 := by decide
  rw [hnan0, hkey0]
  simp [F64.le, F64.zero, F64.key, F64.isNaN, F64.expBits, F64.fracBits, boolVal]

theorem varLoadF64 (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (fblk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some fblk)
    (o : Nat) (hq : q + o + 8 ≤ fblk.length)
    (v : Nat) (hv : v < 256 ^ 8)
    (he : List.take 8 (List.drop (q + o) fblk) = encodeLE 8 v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load .f64 (.field (.var i) o)) (.f64 v) := by
  refine EvE.of_eq 25 (fun n => ?_)
  simp [evalExpr, load, readBytes, ptrAddN,
    decodeLE_encodeLE, Ty.size, Nat.mod_eq_of_lt, isPtr, C.ptrEq,
    C.guard, hp, hm, show q + o ≤ fblk.length by omega, hq, hv, Nat.mod_eq_of_lt hv, he]

theorem evLnotBool (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (b : Bool)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (boolVal b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 e) (boolVal (!b)) := by
  cases b
  · exact evLnotFalse loc m ro e (boolVal false) h (truthy_boolVal false)
  · exact evLnotTrue loc m ro e (boolVal true) h (truthy_boolVal true)

theorem evFieldPtr (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk) (o : Nat)
    (ho : q + o ≤ blk.length) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.field (.var i) o) (.ptr bf (q + o)) := by
  refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) hp) ?_
  simp [ptrAddN, hm, ho]

/-- A `tg3_str` stored at byte offset `q` of `blk` containing `a`, whose bytes live
    in a separate block referenced by the struct's data pointer. -/
structure StrAt (m : Mem) (blk : Block) (q : Nat) (a : Bytes) where
  da : Loc
  dblk : Block
  alen : a.length < 4294967296
  hlen : List.take 4 (List.drop (q + 8) blk) = encodeLE 4 a.length
  hptr : 0 < a.length → List.take 8 (List.drop q blk) = encodeLE 8 (ptrPack (.ptr da.b da.o))
  hda : da.Ok
  hblk : m da.b = some dblk
  hle : da.o + a.length ≤ dblk.length
  htake : (dblk.drop da.o).take a.length = a

/-- A NUL-terminated C string literal stored at offset `o` of `blk`. -/
def CStrAt (blk : Block) (o : Nat) (cs : Bytes) : Prop :=
  (blk.drop o).take cs.length = cs ∧ blk[o + cs.length]? = some 0 ∧
    (∀ i < cs.length, cs[i]? ≠ some 0) ∧ cs.length < 4294967296

theorem cstrAt_literals (o : Nat) (cs : Bytes) (ho : o + cs.length < Gen.literals.length)
    (h1 : (Gen.literals.drop o).take cs.length = cs)
    (h2 : Gen.literals[o + cs.length]? = some 0)
    (h3 : ∀ i < cs.length, cs[i]? ≠ some 0) :
    CStrAt Gen.literals o cs := by
  have hl : Gen.literals.length < 4294967296 := by decide
  exact ⟨h1, h2, h3, by omega⟩


/-! ## `tg3__spec_light_mask` -/

theorem mask2_toNat (c0 c1 : Bool) :
    (Validate.flag c0 0 ||| Validate.flag c1 1).toNat =
      (if c0 then (1 : Nat) else 0) + (if c1 then 2 else 0) := by
  cases c0 <;> cases c1 <;> decide

theorem lightMask_toNat (l : Light) :
    (Validate.lightMask l).toNat =
      (if (l.type != str "directional" && l.type != str "point" && l.type != str "spot")
        then (1 : Nat) else 0)
      + (if (!(F64.le F64.zero l.range)) then 2 else 0) := by
  unfold Validate.lightMask
  rw [mask2_toNat]

theorem not_decide_eq_bne' {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (!decide (a = b)) = (a != b) := by
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne]

theorem evStrEqCstrField (loc : Locals) (m : Mem) (ro : Bool) (lp : Nat) (blk litblk : Block)
    (base q cb ob : Nat) (a cs : Bytes)
    (h0 : loc 0 = some (.ptr lp base)) (hm : m lp = some blk)
    (hq : base + q + 16 ≤ blk.length) (ha : StrAt m blk (base + q) a)
    (hml : m cb = some litblk) (hcs : CStrAt litblk ob cs) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.call 26 [(.field (.var 0) q), (.const (.ptr cb ob))])
      (.int IntTy.i32 (if a = cs then 1 else 0)) := by
  have hf : EvE Gen.prog ⟨loc, m, ro⟩ (.field (.var 0) q) (.ptr lp (base + q)) := by
    have h := evFieldPtr loc m ro 0 lp base blk h0 hm q (by omega)
    simpa using h
  exact evStrEqCstr loc m ro lp (base + q) cb ob ha.da blk litblk ha.dblk a cs
    (.field (.var 0) q) hf hm hml (by omega) ha.hlen ha.alen ha.hptr ha.hda ha.hblk
    ha.hle ha.htake hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2

theorem evStrNeField (loc : Locals) (m : Mem) (ro : Bool) (lp : Nat) (blk litblk : Block)
    (base q cb ob : Nat) (a cs : Bytes)
    (h0 : loc 0 = some (.ptr lp base)) (hm : m lp = some blk)
    (hq : base + q + 16 ≤ blk.length) (ha : StrAt m blk (base + q) a)
    (hml : m cb = some litblk) (hcs : CStrAt litblk ob cs) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) q), (.const (.ptr cb ob))]))
      (boolVal (a != cs)) := by
  have h := evStrEqCstrField loc m ro lp blk litblk base q cb ob a cs h0 hm hq ha hml hcs
  have he : EvE Gen.prog ⟨loc, m, ro⟩
      (.call 26 [(.field (.var 0) q), (.const (.ptr cb ob))])
      (boolVal (decide (a = cs))) := by
    have hb : boolVal (decide (a = cs)) = .int IntTy.i32 (if a = cs then 1 else 0) := by
      by_cases h' : a = cs <;> simp [boolVal, h']
    rwa [hb]
  have hnot := evLnotBool loc m ro _ (decide (a = cs)) he
  simpa [not_decide_eq_bne'] using hnot

theorem light_mask_correct (loc : Locals) (m : Mem) (lp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (l : Light) (litblk : Block)
    (h0 : loc 0 = some (.ptr lp q)) (hm : m lp = some blk)
    (hblk : q + 72 ≤ blk.length)
    (hmlit : m 4096 = some litblk) (hlit : litblk = Gen.literals)
    (htype : StrAt m blk (q + 48) l.type)
    (hrange : List.take 8 (List.drop (q + 64) blk) = encodeLE 8 l.range.bits.toNat) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_light_mask.body
      (.ret (some (.int IntTy.u32 (Validate.lightMask l).toNat)))
      ⟨loc.upd 1 (.int IntTy.u32 (Validate.lightMask l).toNat), m, ro⟩ := by
  subst hlit
  let CNat0 : Bool := l.type != str "directional" && l.type != str "point" &&
    l.type != str "spot"
  let CNat1 : Bool := !(F64.le F64.zero l.range)
  have hspecval : (Validate.lightMask l).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0) := lightMask_toNat l
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- flag 0: type must be directional / point / spot
  have hdir : CStrAt Gen.literals 49 (str "directional") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hpt : CStrAt Gen.literals 61 (str "point") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hsp : CStrAt Gen.literals 67 (str "spot") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hne1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 49))]))
      (boolVal (l.type != str "directional")) :=
    evStrNeField _ m ro lp blk Gen.literals q 48 4096 49 l.type (str "directional")
      (by simp [h0, Locals.upd_ne]) hm (by omega) htype hmlit hdir
  have hne2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 61))]))
      (boolVal (l.type != str "point")) :=
    evStrNeField _ m ro lp blk Gen.literals q 48 4096 61 l.type (str "point")
      (by simp [h0, Locals.upd_ne]) hm (by omega) htype hmlit hpt
  have hne3 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 67))]))
      (boolVal (l.type != str "spot")) :=
    evStrNeField _ m ro lp blk Gen.literals q 48 4096 67 l.type (str "spot")
      (by simp [h0, Locals.upd_ne]) hm (by omega) htype hmlit hsp
  have hcond0 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.land (.land
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 49))]))
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 61))])))
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 67))])))
      (boolVal CNat0) :=
    evLandBool _ m ro _ _ _ _ (evLandBool _ m ro _ _ _ _ hne1 hne2) hne3
  have hstep0 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.ite (.land (.land
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 49))]))
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 61))])))
        (.un .lnot IntTy.i32 (.call 26 [(.field (.var 0) 48), (.const (.ptr 4096 67))])))
        (flagStmt 0) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (0 + (if CNat0 then 2 ^ 0 else 0))), m, ro⟩ := by
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 0)) m ro 0 CNat0 _ hcond0 0
      (Locals.upd_same _ _ _) (by decide) (by decide) (by decide)
    simpa [Locals.upd_upd] using h
  -- flag 1: range must be >= 0
  let r1 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  have hload_range : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.load .f64 (.field (.var 0) 64)) (.f64 l.range.bits.toNat) :=
    varLoadF64 _ m ro 0 lp q blk (by simp [Locals.upd_ne, h0]) hm 64 (by omega)
      l.range.bits.toNat (by simpa using l.range.bits.toNat_lt) hrange
  have hge : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.bin .ge none (.load .f64 (.field (.var 0) 64)) (.const (.f64 0)))
      (boolVal (F64.le F64.zero l.range)) := by
    refine EvE.bin hload_range (EvE.const _) ?_
    exact evalBin_ge_f64_zero l.range
  have hcond1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.un .lnot IntTy.i32
        (.bin .ge none (.load .f64 (.field (.var 0) 64)) (.const (.f64 0))))
      (boolVal CNat1) :=
    evLnotBool _ m ro _ (F64.le F64.zero l.range) hge
  have hstep1 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 r1), m, ro⟩
      (.ite (.un .lnot IntTy.i32
        (.bin .ge none (.load .f64 (.field (.var 0) 64)) (.const (.f64 0))))
        (flagStmt 1) .skip)
      .normal ⟨loc.upd 1 (.int IntTy.u32 (r1 + (if CNat1 then 2 ^ 1 else 0))), m, ro⟩ := by
    have hpow : r1 < 2 ^ 1 := by
      show 0 + (if CNat0 then 2 ^ 0 else 0) < 2 ^ 1
      by_cases h : CNat0 = true <;> simp [h]
    have hr : r1 < 4294967296 := by
      show 0 + (if CNat0 then 2 ^ 0 else 0) < 4294967296
      by_cases h : CNat0 = true <;> simp [h]
    have h := exs_set_flag (loc.upd 1 (.int IntTy.u32 r1)) m ro 1 CNat1 _ hcond1 r1
      (Locals.upd_same _ _ _) hr (by decide) hpow
    simpa [Locals.upd_upd] using h
  -- return
  have hv1 : r1 + (if CNat1 then 2 ^ 1 else 0) = (Validate.lightMask l).toNat := by
    show (0 + (if CNat0 then 2 ^ 0 else 0)) + (if CNat1 then 2 ^ 1 else 0) = _
    have h1 : 2 ^ 0 = (1 : Nat) := rfl
    have h2 : 2 ^ 1 = (2 : Nat) := rfl
    rw [h1, h2]
    simp only [Nat.zero_add]
    rw [hspecval]
  let v1 : Nat := r1 + (if CNat1 then 2 ^ 1 else 0)
  have hret : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 v1), m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 v1)))
      ⟨loc.upd 1 (.int IntTy.u32 v1), m, ro⟩ :=
    ExS.ret (EvE.var (show (loc.upd 1 (.int IntTy.u32 v1)) 1 = some (.int IntTy.u32 v1)
      from Locals.upd_same _ _ _))
  have hbody := ExS.seq hset0 (ExS.seq hstep0 (ExS.seq hstep1 hret))
  have hv1' : v1 = (Validate.lightMask l).toNat := hv1
  rw [hv1'] at hbody
  simpa [Gen.tg3__spec_light_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32, IntTy.u64] using hbody

theorem evalBin_lt_f64 (x y : F64) :
    evalBin .lt none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.lt x y)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.lt, boolVal]

theorem evalBin_le_f64 (x y : F64) :
    evalBin .le none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.le x y)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.le, boolVal]

theorem evalBin_gt_f64 (x y : F64) :
    evalBin .gt none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.lt y x)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.lt, boolVal, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

theorem evalBin_ge_f64 (x y : F64) :
    evalBin .ge none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.le y x)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.le, boolVal, Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

theorem evalBin_eq_f64 (x y : F64) :
    evalBin .eq none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.eq x y)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.eq, boolVal, Bool.not_or, Bool.and_assoc]

theorem evalBin_ne_f64 (x y : F64) :
    evalBin .ne none (.f64 x.bits.toNat) (.f64 y.bits.toNat)
      = .ok (boolVal (F64.ne x y)) := by
  simp only [evalBin, isPtr, evalBinInt, binF64]
  rw [f64IsNaN_bits x, f64IsNaN_bits y, f64Key_bits x, f64Key_bits y]
  simp [F64.ne, F64.eq, boolVal, Bool.not_or, Bool.not_and, Bool.and_assoc, Bool.or_assoc]


/-! ## `tg3__spec_camera_mask` -/

theorem bit0_toNat : (Validate.bit 0).toNat = 1 := by decide
theorem bit1_toNat : (Validate.bit 1).toNat = 2 := by decide

def perspMaskCond (c : Camera) : Bool :=
  !(F64.lt F64.zero c.perspective.yfov) || !(F64.lt F64.zero c.perspective.znear) ||
  !(F64.eq c.perspective.zfar F64.zero ||
    F64.lt c.perspective.znear c.perspective.zfar) ||
  !(F64.le F64.zero c.perspective.aspectRatio)

def orthoMaskCond (c : Camera) : Bool :=
  !(F64.ne c.orthographic.xmag F64.zero) || !(F64.ne c.orthographic.ymag F64.zero) ||
  !(F64.le F64.zero c.orthographic.znear) || !(F64.lt c.orthographic.znear c.orthographic.zfar)

theorem flagOne_toNat (b : Bool) : (Validate.flag b 1).toNat = if b then 2 else 0 := by
  unfold Validate.flag
  cases b <;> decide

theorem cameraMask_toNat (c : Camera) :
    (Validate.cameraMask c).toNat =
      if c.type = str "perspective" then
        (if (!(F64.lt F64.zero c.perspective.yfov) || !(F64.lt F64.zero c.perspective.znear) ||
             !(F64.eq c.perspective.zfar F64.zero ||
               F64.lt c.perspective.znear c.perspective.zfar) ||
             !(F64.le F64.zero c.perspective.aspectRatio)) then 2 else 0)
      else if c.type = str "orthographic" then
        (if (!(F64.ne c.orthographic.xmag F64.zero) ||
             !(F64.ne c.orthographic.ymag F64.zero) ||
             !(F64.le F64.zero c.orthographic.znear) ||
             !(F64.lt c.orthographic.znear c.orthographic.zfar)) then 2 else 0)
      else 1 := by
  unfold Validate.cameraMask
  split
  · rw [flagOne_toNat]
  · split
    · rw [flagOne_toNat]
    · rw [bit0_toNat]

theorem cameraMask_toNat' (c : Camera) :
    (Validate.cameraMask c).toNat =
      if c.type = str "perspective" then (if perspMaskCond c then 2 else 0)
      else if c.type = str "orthographic" then (if orthoMaskCond c then 2 else 0)
      else 1 := by
  rw [cameraMask_toNat]
  unfold perspMaskCond orthoMaskCond
  rfl



def camTypePExpr : Expr :=
  .call 26 [(.field (.var 0) 16), (.const (.ptr 4096 24))]

def camTypeOExpr : Expr :=
  .call 26 [(.field (.var 0) 16), (.const (.ptr 4096 36))]

def camCondPExpr : Expr :=
  .lor (.lor (.lor
    (.un .lnot IntTy.i32 (.bin .gt none (.load .f64 (.field (.var 2) 8)) (.const (.f64 0))))
    (.un .lnot IntTy.i32 (.bin .gt none (.load .f64 (.field (.var 2) 24)) (.const (.f64 0)))))
    (.un .lnot IntTy.i32 (.lor
      (.bin .eq none (.load .f64 (.field (.var 2) 16)) (.const (.f64 0)))
      (.bin .gt none (.load .f64 (.field (.var 2) 16)) (.load .f64 (.field (.var 2) 24))))))
    (.un .lnot IntTy.i32 (.bin .ge none (.load .f64 (.field (.var 2) 0)) (.const (.f64 0))))

def camCondOExpr : Expr :=
  .lor (.lor (.lor
    (.un .lnot IntTy.i32 (.bin .ne none (.load .f64 (.field (.var 3) 0)) (.const (.f64 0))))
    (.un .lnot IntTy.i32 (.bin .ne none (.load .f64 (.field (.var 3) 8)) (.const (.f64 0)))))
    (.un .lnot IntTy.i32 (.bin .ge none (.load .f64 (.field (.var 3) 24)) (.const (.f64 0)))))
    (.un .lnot IntTy.i32 (.bin .gt none (.load .f64 (.field (.var 3) 16)) (.load .f64 (.field (.var 3) 24))))

def camPerspStmt : Stmt :=
  .seq (.set 2 (.field (.var 0) 32)) (.ite camCondPExpr (flagStmt 1) .skip)

def camOrthoStmt : Stmt :=
  .seq (.set 3 (.field (.var 0) 136)) (.ite camCondOExpr (flagStmt 1) .skip)

theorem camera_mask_correct (loc : Locals) (m : Mem) (cp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (c : Camera)
    (h0 : loc 0 = some (.ptr cp q)) (hm : m cp = some blk)
    (hblk : q + 168 ≤ blk.length)
    (hmlit : m 4096 = some Gen.literals)
    (htype : StrAt m blk (q + 16) c.type)
    (hasp : List.take 8 (List.drop (q + 32) blk) = encodeLE 8 c.perspective.aspectRatio.bits.toNat)
    (hyfov : List.take 8 (List.drop (q + 40) blk) = encodeLE 8 c.perspective.yfov.bits.toNat)
    (hzfar : List.take 8 (List.drop (q + 48) blk) = encodeLE 8 c.perspective.zfar.bits.toNat)
    (hznear : List.take 8 (List.drop (q + 56) blk) = encodeLE 8 c.perspective.znear.bits.toNat)
    (hxmag : List.take 8 (List.drop (q + 136) blk) = encodeLE 8 c.orthographic.xmag.bits.toNat)
    (hymag : List.take 8 (List.drop (q + 144) blk) = encodeLE 8 c.orthographic.ymag.bits.toNat)
    (hozfar : List.take 8 (List.drop (q + 152) blk) = encodeLE 8 c.orthographic.zfar.bits.toNat)
    (hoznear : List.take 8 (List.drop (q + 160) blk) = encodeLE 8 c.orthographic.znear.bits.toNat) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_camera_mask.body
      (.ret (some (.int IntTy.u32 (Validate.cameraMask c).toNat))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  let l1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  have hl1_0 : l1 0 = some (.ptr cp q) := by
    show (loc.upd 1 (.int IntTy.u32 0)) 0 = some (.ptr cp q)
    simp [Locals.upd, h0]
  have hl1_1 : l1 1 = some (.int IntTy.u32 0) := Locals.upd_same loc 1 _
  have hcsp : CStrAt Gen.literals 24 (str "perspective") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hcso : CStrAt Gen.literals 36 (str "orthographic") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hcallP : EvE Gen.prog ⟨l1, m, ro⟩ camTypePExpr
      (.int IntTy.i32 (if c.type = str "perspective" then 1 else 0)) :=
    evStrEqCstrField l1 m ro cp blk Gen.literals q 16 4096 24 c.type (str "perspective")
      hl1_0 hm (by omega) htype hmlit hcsp
  have hcallO : EvE Gen.prog ⟨l1, m, ro⟩ camTypeOExpr
      (.int IntTy.i32 (if c.type = str "orthographic" then 1 else 0)) :=
    evStrEqCstrField l1 m ro cp blk Gen.literals q 16 4096 36 c.type (str "orthographic")
      hl1_0 hm (by omega) htype hmlit hcso
  -- ================= perspective branch =================
  have hpersp : c.type = str "perspective" → ∃ s',
      ExS Gen.prog ⟨l1, m, ro⟩ camPerspStmt .normal s' ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.cameraMask c).toNat) ∧
      s'.mem = m ∧ s'.ro = ro := by
    intro htp
    let l2 : Locals := l1.upd 2 (.ptr cp (q + 32))
    have hl2_2 : l2 2 = some (.ptr cp (q + 32)) := Locals.upd_same l1 2 _
    have hl2_1 : l2 1 = some (.int IntTy.u32 0) := by
      show (l1.upd 2 (.ptr cp (q + 32))) 1 = some (.int IntTy.u32 0)
      rw [Locals.upd_ne l1 _ (by decide : (1 : Nat) ≠ 2)]
      exact hl1_1
    have hfield : EvE Gen.prog ⟨l1, m, ro⟩ (.field (.var 0) 32) (.ptr cp (q + 32)) := by
      have h := evFieldPtr l1 m ro 0 cp q blk hl1_0 hm 32 (by omega)
      simpa using h
    have hset2 : ExS Gen.prog ⟨l1, m, ro⟩ (.set 2 (.field (.var 0) 32)) .normal
        ⟨l2, m, ro⟩ := ExS.set hfield
    have hl_aspect : EvE Gen.prog ⟨l2, m, ro⟩
        (.load .f64 (.field (.var 2) 0)) (.f64 c.perspective.aspectRatio.bits.toNat) :=
      varLoadF64 l2 m ro 2 cp (q + 32) blk hl2_2 hm 0 (by omega)
        _ (by simpa using c.perspective.aspectRatio.bits.toNat_lt) hasp
    have hl_yfov : EvE Gen.prog ⟨l2, m, ro⟩
        (.load .f64 (.field (.var 2) 8)) (.f64 c.perspective.yfov.bits.toNat) :=
      varLoadF64 l2 m ro 2 cp (q + 32) blk hl2_2 hm 8 (by omega)
        _ (by simpa using c.perspective.yfov.bits.toNat_lt) hyfov
    have hl_zfar : EvE Gen.prog ⟨l2, m, ro⟩
        (.load .f64 (.field (.var 2) 16)) (.f64 c.perspective.zfar.bits.toNat) :=
      varLoadF64 l2 m ro 2 cp (q + 32) blk hl2_2 hm 16 (by omega)
        _ (by simpa using c.perspective.zfar.bits.toNat_lt) hzfar
    have hl_znear : EvE Gen.prog ⟨l2, m, ro⟩
        (.load .f64 (.field (.var 2) 24)) (.f64 c.perspective.znear.bits.toNat) :=
      varLoadF64 l2 m ro 2 cp (q + 32) blk hl2_2 hm 24 (by omega)
        _ (by simpa using c.perspective.znear.bits.toNat_lt) hznear
    have hgt_yfov : EvE Gen.prog ⟨l2, m, ro⟩
        (.bin .gt none (.load .f64 (.field (.var 2) 8)) (.const (.f64 0)))
        (boolVal (F64.lt F64.zero c.perspective.yfov)) :=
      EvE.bin hl_yfov (EvE.const _)
        (by simpa [F64.zero] using evalBin_gt_f64 c.perspective.yfov F64.zero)
    have hnot_yfov := evLnotBool l2 m ro _ (F64.lt F64.zero c.perspective.yfov) hgt_yfov
    have hgt_znear : EvE Gen.prog ⟨l2, m, ro⟩
        (.bin .gt none (.load .f64 (.field (.var 2) 24)) (.const (.f64 0)))
        (boolVal (F64.lt F64.zero c.perspective.znear)) :=
      EvE.bin hl_znear (EvE.const _)
        (by simpa [F64.zero] using evalBin_gt_f64 c.perspective.znear F64.zero)
    have hnot_znear := evLnotBool l2 m ro _ (F64.lt F64.zero c.perspective.znear) hgt_znear
    have heq_zfar : EvE Gen.prog ⟨l2, m, ro⟩
        (.bin .eq none (.load .f64 (.field (.var 2) 16)) (.const (.f64 0)))
        (boolVal (F64.eq c.perspective.zfar F64.zero)) :=
      EvE.bin hl_zfar (EvE.const _)
        (by simpa [F64.zero] using evalBin_eq_f64 c.perspective.zfar F64.zero)
    have hgt_zfar_znear : EvE Gen.prog ⟨l2, m, ro⟩
        (.bin .gt none (.load .f64 (.field (.var 2) 16)) (.load .f64 (.field (.var 2) 24)))
        (boolVal (F64.lt c.perspective.znear c.perspective.zfar)) :=
      EvE.bin hl_zfar hl_znear (evalBin_gt_f64 c.perspective.zfar c.perspective.znear)
    have hlor_zfar := evLorBool l2 m ro _ _ _ _ heq_zfar hgt_zfar_znear
    have hnot_zfar := evLnotBool l2 m ro _
      (F64.eq c.perspective.zfar F64.zero || F64.lt c.perspective.znear c.perspective.zfar)
      hlor_zfar
    have hge_aspect : EvE Gen.prog ⟨l2, m, ro⟩
        (.bin .ge none (.load .f64 (.field (.var 2) 0)) (.const (.f64 0)))
        (boolVal (F64.le F64.zero c.perspective.aspectRatio)) :=
      EvE.bin hl_aspect (EvE.const _)
        (by simpa [F64.zero] using evalBin_ge_f64 c.perspective.aspectRatio F64.zero)
    have hnot_aspect := evLnotBool l2 m ro _ (F64.le F64.zero c.perspective.aspectRatio)
      hge_aspect
    have hlor1 := evLorBool l2 m ro _ _ _ _ hnot_yfov hnot_znear
    have hlor2 := evLorBool l2 m ro _ _ _ _ hlor1 hnot_zfar
    have hcond : EvE Gen.prog ⟨l2, m, ro⟩ camCondPExpr (boolVal (perspMaskCond c)) :=
      evLorBool l2 m ro _ _ _ _ hlor2 hnot_aspect
    let l2' : Locals := l2.upd 1 (.int IntTy.u32 (0 + (if perspMaskCond c then 2 ^ 1 else 0)))
    have hstep : ExS Gen.prog ⟨l2, m, ro⟩ (.ite camCondPExpr (flagStmt 1) .skip)
        .normal ⟨l2', m, ro⟩ :=
      exs_set_flag l2 m ro 1 (perspMaskCond c) camCondPExpr hcond 0 hl2_1
        (by decide) (by decide) (by decide)
    have hvalP : (0 + (if perspMaskCond c then 2 ^ 1 else 0)) =
        (Validate.cameraMask c).toNat := by
      rw [cameraMask_toNat', if_pos htp]
      show (0 + (if perspMaskCond c then 2 ^ 1 else 0)) =
        (if perspMaskCond c then 2 else 0)
      have h2 : (2 : Nat) ^ 1 = 2 := rfl
      rw [h2]
      by_cases hc : perspMaskCond c = true <;> simp [hc]
    have hloc1 : (⟨l2', m, ro⟩ : State).locals 1 =
        some (.int IntTy.u32 (Validate.cameraMask c).toNat) := by
      show (l2.upd 1 _) 1 = _
      rw [Locals.upd_same, hvalP]
    refine ⟨⟨l2', m, ro⟩, ?_, hloc1, rfl, rfl⟩
    show ExS Gen.prog ⟨l1, m, ro⟩ camPerspStmt .normal ⟨l2', m, ro⟩
    exact ExS.seq hset2 hstep
  -- ================= orthographic branch =================
  have hortho : c.type = str "orthographic" → ¬ c.type = str "perspective" → ∃ s',
      ExS Gen.prog ⟨l1, m, ro⟩ camOrthoStmt .normal s' ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.cameraMask c).toNat) ∧
      s'.mem = m ∧ s'.ro = ro := by
    intro hto hnp
    let l3 : Locals := l1.upd 3 (.ptr cp (q + 136))
    have hl3_3 : l3 3 = some (.ptr cp (q + 136)) := Locals.upd_same l1 3 _
    have hl3_1 : l3 1 = some (.int IntTy.u32 0) := by
      show (l1.upd 3 (.ptr cp (q + 136))) 1 = some (.int IntTy.u32 0)
      rw [Locals.upd_ne l1 _ (by decide : (1 : Nat) ≠ 3)]
      exact hl1_1
    have hfield : EvE Gen.prog ⟨l1, m, ro⟩ (.field (.var 0) 136) (.ptr cp (q + 136)) := by
      have h := evFieldPtr l1 m ro 0 cp q blk hl1_0 hm 136 (by omega)
      simpa using h
    have hset3 : ExS Gen.prog ⟨l1, m, ro⟩ (.set 3 (.field (.var 0) 136)) .normal
        ⟨l3, m, ro⟩ := ExS.set hfield
    have hl_xmag : EvE Gen.prog ⟨l3, m, ro⟩
        (.load .f64 (.field (.var 3) 0)) (.f64 c.orthographic.xmag.bits.toNat) :=
      varLoadF64 l3 m ro 3 cp (q + 136) blk hl3_3 hm 0 (by omega)
        _ (by simpa using c.orthographic.xmag.bits.toNat_lt) hxmag
    have hl_ymag : EvE Gen.prog ⟨l3, m, ro⟩
        (.load .f64 (.field (.var 3) 8)) (.f64 c.orthographic.ymag.bits.toNat) :=
      varLoadF64 l3 m ro 3 cp (q + 136) blk hl3_3 hm 8 (by omega)
        _ (by simpa using c.orthographic.ymag.bits.toNat_lt) hymag
    have hl_zfar : EvE Gen.prog ⟨l3, m, ro⟩
        (.load .f64 (.field (.var 3) 16)) (.f64 c.orthographic.zfar.bits.toNat) :=
      varLoadF64 l3 m ro 3 cp (q + 136) blk hl3_3 hm 16 (by omega)
        _ (by simpa using c.orthographic.zfar.bits.toNat_lt) hozfar
    have hl_znear : EvE Gen.prog ⟨l3, m, ro⟩
        (.load .f64 (.field (.var 3) 24)) (.f64 c.orthographic.znear.bits.toNat) :=
      varLoadF64 l3 m ro 3 cp (q + 136) blk hl3_3 hm 24 (by omega)
        _ (by simpa using c.orthographic.znear.bits.toNat_lt) hoznear
    have hne_xmag : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .ne none (.load .f64 (.field (.var 3) 0)) (.const (.f64 0)))
        (boolVal (F64.ne c.orthographic.xmag F64.zero)) :=
      EvE.bin hl_xmag (EvE.const _)
        (by simpa [F64.zero] using evalBin_ne_f64 c.orthographic.xmag F64.zero)
    have hnot_xmag := evLnotBool l3 m ro _ (F64.ne c.orthographic.xmag F64.zero) hne_xmag
    have hne_ymag : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .ne none (.load .f64 (.field (.var 3) 8)) (.const (.f64 0)))
        (boolVal (F64.ne c.orthographic.ymag F64.zero)) :=
      EvE.bin hl_ymag (EvE.const _)
        (by simpa [F64.zero] using evalBin_ne_f64 c.orthographic.ymag F64.zero)
    have hnot_ymag := evLnotBool l3 m ro _ (F64.ne c.orthographic.ymag F64.zero) hne_ymag
    have hge_znear : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .ge none (.load .f64 (.field (.var 3) 24)) (.const (.f64 0)))
        (boolVal (F64.le F64.zero c.orthographic.znear)) :=
      EvE.bin hl_znear (EvE.const _)
        (by simpa [F64.zero] using evalBin_ge_f64 c.orthographic.znear F64.zero)
    have hnot_znear := evLnotBool l3 m ro _ (F64.le F64.zero c.orthographic.znear) hge_znear
    have hgt_zfar_znear : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .gt none (.load .f64 (.field (.var 3) 16)) (.load .f64 (.field (.var 3) 24)))
        (boolVal (F64.lt c.orthographic.znear c.orthographic.zfar)) :=
      EvE.bin hl_zfar hl_znear (evalBin_gt_f64 c.orthographic.zfar c.orthographic.znear)
    have hnot_gt := evLnotBool l3 m ro _
      (F64.lt c.orthographic.znear c.orthographic.zfar) hgt_zfar_znear
    have hlor1 := evLorBool l3 m ro _ _ _ _ hnot_xmag hnot_ymag
    have hlor2 := evLorBool l3 m ro _ _ _ _ hlor1 hnot_znear
    have hcond : EvE Gen.prog ⟨l3, m, ro⟩ camCondOExpr (boolVal (orthoMaskCond c)) :=
      evLorBool l3 m ro _ _ _ _ hlor2 hnot_gt
    let l3' : Locals := l3.upd 1 (.int IntTy.u32 (0 + (if orthoMaskCond c then 2 ^ 1 else 0)))
    have hstep : ExS Gen.prog ⟨l3, m, ro⟩ (.ite camCondOExpr (flagStmt 1) .skip)
        .normal ⟨l3', m, ro⟩ :=
      exs_set_flag l3 m ro 1 (orthoMaskCond c) camCondOExpr hcond 0 hl3_1
        (by decide) (by decide) (by decide)
    have hvalO : (0 + (if orthoMaskCond c then 2 ^ 1 else 0)) =
        (Validate.cameraMask c).toNat := by
      rw [cameraMask_toNat', if_neg hnp, if_pos hto]
      show (0 + (if orthoMaskCond c then 2 ^ 1 else 0)) =
        (if orthoMaskCond c then 2 else 0)
      have h2 : (2 : Nat) ^ 1 = 2 := rfl
      rw [h2]
      by_cases hc : orthoMaskCond c = true <;> simp [hc]
    have hloc1 : (⟨l3', m, ro⟩ : State).locals 1 =
        some (.int IntTy.u32 (Validate.cameraMask c).toNat) := by
      show (l3.upd 1 _) 1 = _
      rw [Locals.upd_same, hvalO]
    refine ⟨⟨l3', m, ro⟩, ?_, hloc1, rfl, rfl⟩
    show ExS Gen.prog ⟨l1, m, ro⟩ camOrthoStmt .normal ⟨l3', m, ro⟩
    exact ExS.seq hset3 hstep
  -- ================= else branch =================
  have helse : ¬ c.type = str "perspective" → ¬ c.type = str "orthographic" → ∃ s',
      ExS Gen.prog ⟨l1, m, ro⟩ (flagStmt 0) .normal s' ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.cameraMask c).toNat) ∧
      s'.mem = m ∧ s'.ro = ro := by
    intro hnp hno
    let lE : Locals := l1.upd 1 (.int IntTy.u32 (0 ||| 2 ^ 0))
    have hset : ExS Gen.prog ⟨l1, m, ro⟩ (flagStmt 0) .normal ⟨lE, m, ro⟩ :=
      ExS.set (i := 1) (evFlagExpr l1 m ro 0 0 hl1_1 (by decide) (by decide))
    have hvalE : (0 ||| 2 ^ 0) = (Validate.cameraMask c).toNat := by
      rw [cameraMask_toNat', if_neg hnp, if_neg hno]
      decide
    have hloc1 : (⟨lE, m, ro⟩ : State).locals 1 =
        some (.int IntTy.u32 (Validate.cameraMask c).toNat) := by
      show (l1.upd 1 _) 1 = _
      rw [Locals.upd_same, hvalE]
    exact ⟨⟨lE, m, ro⟩, hset, hloc1, rfl, rfl⟩
  -- ================= combine =================
  have hfinish : ∀ (s' : State),
      (ExS Gen.prog ⟨l1, m, ro⟩
        (.ite camTypePExpr camPerspStmt (.ite camTypeOExpr camOrthoStmt (flagStmt 0)))
        .normal s') →
      s'.locals 1 = some (.int IntTy.u32 (Validate.cameraMask c).toNat) →
      s'.mem = m → s'.ro = ro →
      ∃ s'', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_camera_mask.body
        (.ret (some (.int IntTy.u32 (Validate.cameraMask c).toNat))) s'' ∧
        s''.mem = m ∧ s''.ro = ro := by
    intro s' hite h1 hmem hro
    have hret : ExS Gen.prog s' (.ret (some (.var 1)))
        (.ret (some (.int IntTy.u32 (Validate.cameraMask c).toNat))) s' :=
      ExS.ret (EvE.var (p := Gen.prog) (s := s') (i := 1) h1)
    refine ⟨s', ?_, hmem, hro⟩
    have hbody := ExS.seq hset0 (ExS.seq hite hret)
    simpa [Gen.tg3__spec_camera_mask, camTypePExpr, camTypeOExpr, camPerspStmt,
      camOrthoStmt, camCondPExpr, camCondOExpr, flagStmt, flagExpr,
      IntTy.u32, IntTy.i32, IntTy.u64] using hbody
  by_cases htp : c.type = str "perspective"
  · obtain ⟨s', hbr, h1, hmem, hro⟩ := hpersp htp
    have htP : truthy (.int IntTy.i32 (if c.type = str "perspective" then (1 : Nat) else 0)) = .ok true := by
      rw [if_pos htp]; rfl
    have hite : ExS Gen.prog ⟨l1, m, ro⟩
        (.ite camTypePExpr camPerspStmt (.ite camTypeOExpr camOrthoStmt (flagStmt 0)))
        .normal s' := ExS.ite (bc := true) hcallP htP hbr
    exact hfinish s' hite h1 hmem hro
  · have hfP : truthy (.int IntTy.i32 (if c.type = str "perspective" then (1 : Nat) else 0)) = .ok false := by
      rw [if_neg htp]; rfl
    by_cases hto : c.type = str "orthographic"
    · obtain ⟨s', hbr, h1, hmem, hro⟩ := hortho hto htp
      have htO : truthy (.int IntTy.i32 (if c.type = str "orthographic" then (1 : Nat) else 0)) = .ok true := by
        rw [if_pos hto]; rfl
      have hite2 : ExS Gen.prog ⟨l1, m, ro⟩
          (.ite camTypeOExpr camOrthoStmt (flagStmt 0)) .normal s' :=
        ExS.ite (bc := true) hcallO htO hbr
      have hite : ExS Gen.prog ⟨l1, m, ro⟩
          (.ite camTypePExpr camPerspStmt (.ite camTypeOExpr camOrthoStmt (flagStmt 0)))
          .normal s' := ExS.ite (bc := false) hcallP hfP hite2
      exact hfinish s' hite h1 hmem hro
    · obtain ⟨s', hbr, h1, hmem, hro⟩ := helse htp hto
      have hfO : truthy (.int IntTy.i32 (if c.type = str "orthographic" then (1 : Nat) else 0)) = .ok false := by
        rw [if_neg hto]; rfl
      have hite2 : ExS Gen.prog ⟨l1, m, ro⟩
          (.ite camTypeOExpr camOrthoStmt (flagStmt 0)) .normal s' :=
        ExS.ite (bc := false) hcallO hfO hbr
      have hite : ExS Gen.prog ⟨l1, m, ro⟩
          (.ite camTypePExpr camPerspStmt (.ite camTypeOExpr camOrthoStmt (flagStmt 0)))
          .normal s' := ExS.ite (bc := false) hcallP hfP hite2
      exact hfinish s' hite h1 hmem hro


/-! ## `tg3__spec_accessor_mask` -/

theorem mask5_toNat (c0 c1 c2 c3 c4 : Bool) :
    (Validate.flag c0 0 ||| Validate.flag c1 1 ||| Validate.flag c2 2 |||
      Validate.flag c3 3 ||| Validate.flag c4 4).toNat =
      (if c0 then (1 : Nat) else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0)
      + (if c3 then 8 else 0) + (if c4 then 16 else 0) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

theorem int32_ofNat_wrap32 (x : Int32) : Int32.ofNat (GlTF.wrap32 x) = x := by
  apply Int32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [GlTF.wrap32, BitVec.toNat_ofNat]

theorem int32_neg_iff_wrap32 (x : Int32) :
    (x < 0) ↔ 2147483648 ≤ GlTF.wrap32 x := by
  have hw := w32 x
  rw [show (x < (0 : Int32)) ↔ (x.toInt < (0 : Int32).toInt) from int32_lt_iff_toInt x 0]
  have h0 : (0 : Int32).toInt = 0 := by decide
  rw [h0, ← toInt_i32_wrap32' x, toInt_i32_eq _ hw]
  by_cases h : GlTF.wrap32 x < 2147483648 <;> simp [h] <;> omega

theorem int32_ofNat_toUInt32_toNat (x : Int32) : x.toUInt32.toNat = GlTF.wrap32 x := rfl

theorem int32_pos_toInt_toNat (x : Int32) (h : 0 < x) :
    x.toInt.toNat = GlTF.wrap32 x := by
  have h' : (0 : Int32).toInt < x.toInt := (int32_lt_iff_toInt 0 x).mp h
  have h0 : (0 : Int32).toInt = 0 := by decide
  rw [h0] at h'
  have hnn : 0 ≤ x.toInt := by omega
  rw [← wrap32_eq_of_nonneg x hnn]
  exact Int.toNat_natCast _

theorem evCallNumComponents (loc : Locals) (m : Mem) (ro : Bool) (e : Expr)
    (aty : Int32) (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 aty))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 12 [e])
      (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents aty))) := by
  have hfl : frameLocals Gen.tg3_num_components.params [.int IntTy.i32 (GlTF.wrap32 aty)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 aty)) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.int IntTy.i32 (GlTF.wrap32 aty)][k]? | none => none) = _
    rfl
  have hbody := num_components_correct
    (loc := frameLocals Gen.tg3_num_components.params [.int IntTy.i32 (GlTF.wrap32 aty)])
    (m := m) (ro := true) (n := GlTF.wrap32 aty) hfl (w32 aty)
  have hval : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat (GlTF.wrap32 aty))) =
      GlTF.wrap32 (GlTF.numComponents aty) := by rw [int32_ofNat_wrap32 aty]
  exact EvE.call (f := 12) (args := [e]) (vs := [.int IntTy.i32 (GlTF.wrap32 aty)])
    (fn := Gen.tg3_num_components) (s' := _) (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_num_components.params [.int IntTy.i32 (GlTF.wrap32 aty)], m, true⟩
        Gen.tg3_num_components.body (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents aty))))) _
      rw [← hval]
      exact hbody)

theorem evCallComponentSize (loc : Locals) (m : Mem) (ro : Bool) (e : Expr)
    (ct : Int32) (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ct))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 11 [e])
      (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))) := by
  have hfl : frameLocals Gen.tg3_component_size.params [.int IntTy.i32 (GlTF.wrap32 ct)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ct)) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.int IntTy.i32 (GlTF.wrap32 ct)][k]? | none => none) = _
    rfl
  have hbody := component_size_correct
    (loc := frameLocals Gen.tg3_component_size.params [.int IntTy.i32 (GlTF.wrap32 ct)])
    (m := m) (ro := true) (n := GlTF.wrap32 ct) hfl (w32 ct)
  have hval : GlTF.wrap32 (GlTF.componentSize (Int32.ofNat (GlTF.wrap32 ct))) =
      GlTF.wrap32 (GlTF.componentSize ct) := by rw [int32_ofNat_wrap32 ct]
  exact EvE.call (f := 11) (args := [e]) (vs := [.int IntTy.i32 (GlTF.wrap32 ct)])
    (fn := Gen.tg3_component_size) (s' := _) (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_component_size.params [.int IntTy.i32 (GlTF.wrap32 ct)], m, true⟩
        Gen.tg3_component_size.body (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))))) _
      rw [← hval]
      exact hbody)


def minMaxBadN (cnt ncw : Nat) : Bool :=
  cnt != 0 && (decide (2147483648 ≤ ncw) || cnt != ncw)

theorem minMaxBad_eq (cnt : Nat) (nc : Int32) (hcnt : cnt < 4294967296) :
    Validate.minMaxBad cnt nc = minMaxBadN cnt (GlTF.wrap32 nc) := by
  unfold Validate.minMaxBad minMaxBadN
  have hneg : decide (nc < 0) = decide (2147483648 ≤ GlTF.wrap32 nc) :=
    decide_eq_decide.mpr (int32_neg_iff_wrap32 nc)
  rw [hneg]
  have hc1 : cnt.toUInt32.toNat = cnt := by simp [Nat.mod_eq_of_lt hcnt]
  have hc2 : nc.toUInt32.toNat = GlTF.wrap32 nc := int32_ofNat_toUInt32_toNat nc
  have hu : (cnt.toUInt32 != nc.toUInt32) = (cnt != GlTF.wrap32 nc) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne]
    constructor
    · intro h hh
      apply h
      apply UInt32.toNat_inj.mp
      rw [hc1, hc2]
      exact hh
    · intro h he
      apply h
      have h2 := congrArg UInt32.toNat he
      rw [hc1, hc2] at h2
      exact h2
  rw [hu]

theorem i32_beq_ofNat (t : Int32) (c : Nat) (hc : c < 4294967296) :
    (t == Int32.ofNat c) = decide (GlTF.wrap32 t = c) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; exact (wrap32_eq_iff _ _ hc).mpr rfl
  · intro h; exact (wrap32_eq_iff t c hc).mp h

theorem evalBin_mod_u64 (a b : Nat) (hb0 : b ≠ 0) :
    evalBin .mod (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a % b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, hb0]

theorem boolVal_decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    boolVal (decide p) = boolVal (decide q) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq, boolVal]
  · have hq : ¬ q := fun hc => hp (h.mpr hc)
    simp [hp, hq, boolVal]

theorem varLoadAt2 (loc : Locals) (m : Mem) (ro : Bool) (i bf base o1 o2 : Nat) (fblk : Block)
    (hp : loc i = some (.ptr bf base)) (hm : m bf = some fblk)
    (t : IntTy) (w : Nat) (hw : t.width / 8 = w) (hq : base + o1 + o2 + w ≤ fblk.length)
    (v : Nat) (hv : v < 256 ^ w)
    (he : List.take w (List.drop (base + o1 + o2) fblk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load (Ty.int t) (.field (.field (.var i) o1) o2)) (.int t v) := by
  refine EvE.of_eq 25 (fun n => ?_)
  simp [Gen.prog, evalExpr, evalBin, evalBinInt, binInt, load, readBytes, ptrAddN,
    decodeLE_encodeLE, IntTy.toInt, IntTy.bytes, Ty.size, Nat.mod_eq_of_lt, isPtr, ptrEq,
    C.guard, hp, hm, show base + o1 ≤ fblk.length by omega,
    show base + o1 + o2 ≤ fblk.length by omega, hq, hw, hv, Nat.mod_eq_of_lt hv, he]

theorem evalBin_eq_i32_lit (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (decide (a = c))) := by
  rw [show evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a = IntTy.toInt IntTy.i32 c)) from
      evalBin_eq_i32_gen a c ha hc]
  have h : (IntTy.toInt IntTy.i32 a = IntTy.toInt IntTy.i32 c) ↔ (a = c) :=
    toInt_i32_inj ha hc
  exact congrArg (fun b => Res.ok (boolVal b)) (decide_eq_decide.mpr h)

theorem evalBin_ne_u64_gen (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .ne (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a ≠ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evCastI32ToU64Pos (loc : Locals) (m : Mem) (ro : Bool) (n : Nat) (e : Expr)
    (hn : n < 4294967296) (hpos : 0 < IntTy.toInt IntTy.i32 n)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 n)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 e) (.int IntTy.u64 (IntTy.toInt IntTy.i32 n).toNat) := by
  have hwrap : ∀ (z : Int), 0 ≤ z → z < 4294967296 → IntTy.wrap IntTy.u64 z = z.toNat := by
    intro z hz hlt
    unfold IntTy.wrap IntTy.u64 IntTy.modulus
    simp only [Nat.reducePow]
    rw [Int.emod_eq_of_lt hz (by change z < (((2 ^ 64 : Nat)) : Int); omega)]
  have hz : 0 ≤ IntTy.toInt IntTy.i32 n := by omega
  have hl : IntTy.toInt IntTy.i32 n < 4294967296 := by
    rw [toInt_i32_eq n hn] at hpos ⊢
    split <;> omega
  have hev : evalCast IntTy.u64 (.int IntTy.i32 n)
      = .ok (.int IntTy.u64 (IntTy.toInt IntTy.i32 n).toNat) := by
    have hs : IntTy.i32.signed = true := rfl
    simp only [evalCast, hs]
    exact congrArg Res.ok (congrArg (Val.int IntTy.u64) (hwrap _ hz hl))
  exact EvE.cast h hev

theorem alignCond_eq (ct : Int32) (off : Nat) :
    (decide (0 < GlTF.componentSize ct) &&
      off % (GlTF.componentSize ct).toInt.toNat != 0)
    = (decide (0 < GlTF.componentSize ct) &&
      decide (off % (GlTF.wrap32 (GlTF.componentSize ct)) ≠ 0)) := by
  by_cases hpos : (0 : Int32) < GlTF.componentSize ct
  · have hdt : decide ((0 : Int32) < GlTF.componentSize ct) = true :=
      decide_eq_true_eq.mpr hpos
    rw [hdt]
    show (off % (GlTF.componentSize ct).toInt.toNat != 0) =
      decide (off % GlTF.wrap32 (GlTF.componentSize ct) ≠ 0)
    rw [int32_pos_toInt_toNat _ hpos]
    exact (decide_ne_eq_bne _ 0).symm
  · have hdec : decide ((0 : Int32) < GlTF.componentSize ct) = false := by
      rw [decide_eq_false_iff_not]; exact hpos
    rw [hdec]
    rfl

theorem accessorMask_toNat (a : Accessor) (hmin : a.minValues.length < 4294967296)
    (hmax : a.maxValues.length < 4294967296) :
    (Validate.accessorMask a).toNat =
      (if (a.count.toNat < 1) then (1 : Nat) else 0)
      + (if (minMaxBadN a.minValues.length (GlTF.wrap32 (GlTF.numComponents a.type)) ||
             minMaxBadN a.maxValues.length (GlTF.wrap32 (GlTF.numComponents a.type)))
          then 2 else 0)
      + (if (decide (0 < GlTF.componentSize a.componentType) &&
             decide (a.byteOffset.toNat %
               (GlTF.wrap32 (GlTF.componentSize a.componentType)) ≠ 0))
          then 4 else 0)
      + (if (decide (GlTF.wrap32 a.normalized ≠ 0) &&
             (decide (GlTF.wrap32 a.componentType = 5126) ||
              decide (GlTF.wrap32 a.componentType = 5125)))
          then 8 else 0)
      + (if (decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) &&
             decide (a.sparse.count.toInt < 1))
          then 16 else 0) := by
  unfold Validate.accessorMask
  rw [mask5_toNat]
  -- bridge the five conditions
  have e0 : decide (a.count < 1) = decide (a.count.toNat < 1) :=
    decide_eq_decide.mpr (by
      rw [UInt64.lt_iff_toNat_lt]
      have h1 : (1 : UInt64).toNat = 1 := by decide
      rw [h1])
  have e1 : (Validate.minMaxBad a.minValues.length (GlTF.numComponents a.type) ||
      Validate.minMaxBad a.maxValues.length (GlTF.numComponents a.type))
      = (minMaxBadN a.minValues.length (GlTF.wrap32 (GlTF.numComponents a.type)) ||
         minMaxBadN a.maxValues.length (GlTF.wrap32 (GlTF.numComponents a.type))) := by
    rw [minMaxBad_eq _ _ hmin, minMaxBad_eq _ _ hmax]
  have e2 := alignCond_eq a.componentType a.byteOffset.toNat
  have e3 : (a.normalized != 0 && (a.componentType == CT.float || a.componentType == CT.uint))
      = (decide (GlTF.wrap32 a.normalized ≠ 0) &&
         (decide (GlTF.wrap32 a.componentType = 5126) ||
          decide (GlTF.wrap32 a.componentType = 5125))) := by
    have hn : (a.normalized != (0 : Int32)) = decide (GlTF.wrap32 a.normalized ≠ 0) := by
      have h := i32_bne_ofNat a.normalized 0 (by decide)
      rw [show (a.normalized != 0) = (a.normalized != Int32.ofNat 0) from rfl, h]
      rw [Bool.eq_iff_iff]; simp [bne_iff_ne]
    have hf : (a.componentType == CT.float) = decide (GlTF.wrap32 a.componentType = 5126) := by
      have h := i32_beq_ofNat a.componentType 5126 (by decide)
      exact h
    have hu : (a.componentType == CT.uint) = decide (GlTF.wrap32 a.componentType = 5125) := by
      have h := i32_beq_ofNat a.componentType 5125 (by decide)
      exact h
    rw [hn, hf, hu]
  have e4 : (a.sparse.isSparse != 0 && decide (a.sparse.count < 1))
      = (decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) &&
         decide (a.sparse.count.toInt < 1)) := by
    have hn : (a.sparse.isSparse != (0 : Int32)) =
        decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) := by
      have h := i32_bne_ofNat a.sparse.isSparse 0 (by decide)
      rw [show (a.sparse.isSparse != 0) = (a.sparse.isSparse != Int32.ofNat 0) from rfl, h]
      rw [Bool.eq_iff_iff]; simp [bne_iff_ne]
    have hlt : decide (a.sparse.count < 1) = decide (a.sparse.count.toInt < 1) := by
      apply decide_eq_decide.mpr
      rw [int32_lt_iff_toInt]
      have h1 : (1 : Int32).toInt = 1 := by decide
      rw [h1]
    rw [hn, hlt]
  rw [e0, e1, e2, e3, e4]
  simp only [decide_eq_true_eq]


theorem accessor_mask_correct (loc : Locals) (m : Mem) (ap : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (a : Accessor) (hminlen : a.minValues.length < 4294967296)
    (hmaxlen : a.maxValues.length < 4294967296)
    (h0 : loc 0 = some (.ptr ap q)) (hm : m ap = some blk)
    (hblk : q + 96 ≤ blk.length)
    (hbo : List.take 8 (List.drop (q + 24) blk) = encodeLE 8 a.byteOffset.toNat)
    (hnorm : List.take 4 (List.drop (q + 32) blk) = encodeLE 4 (GlTF.wrap32 a.normalized))
    (hct : List.take 4 (List.drop (q + 36) blk) = encodeLE 4 (GlTF.wrap32 a.componentType))
    (hcount : List.take 8 (List.drop (q + 40) blk) = encodeLE 8 a.count.toNat)
    (htype : List.take 4 (List.drop (q + 48) blk) = encodeLE 4 (GlTF.wrap32 a.type))
    (hmcnt : List.take 4 (List.drop (q + 64) blk) = encodeLE 4 a.minValues.length)
    (hxcnt : List.take 4 (List.drop (q + 80) blk) = encodeLE 4 a.maxValues.length)
    (hspc : List.take 4 (List.drop (q + 88) blk) = encodeLE 4 (GlTF.wrap32 a.sparse.count))
    (hspi : List.take 4 (List.drop (q + 92) blk) = encodeLE 4 (GlTF.wrap32 a.sparse.isSparse)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_accessor_mask.body
      (.ret (some (.int IntTy.u32 (Validate.accessorMask a).toNat)))
      ⟨((loc.upd 1 (.int IntTy.u32 (Validate.accessorMask a).toNat)).upd 2
          (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents a.type)))).upd 3
        (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize a.componentType))), m, ro⟩ := by
  let nc : Int32 := GlTF.numComponents a.type
  let cs : Int32 := GlTF.componentSize a.componentType
  let ncw : Nat := GlTF.wrap32 nc
  let csw : Nat := GlTF.wrap32 cs
  let CNat0 : Bool := decide (a.count.toNat < 1)
  let CNat1 : Bool := minMaxBadN a.minValues.length ncw || minMaxBadN a.maxValues.length ncw
  let CNat2 : Bool := decide ((0 : Int32) < cs) && decide (a.byteOffset.toNat % csw ≠ 0)
  let CNat3 : Bool := decide (GlTF.wrap32 a.normalized ≠ 0) &&
    (decide (GlTF.wrap32 a.componentType = 5126) ||
     decide (GlTF.wrap32 a.componentType = 5125))
  let CNat4 : Bool := decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) &&
    decide (a.sparse.count.toInt < 1)
  have hspecval : (Validate.accessorMask a).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) + (if CNat3 then 8 else 0)
      + (if CNat4 then 16 else 0) := by
    have h := accessorMask_toNat a hminlen hmaxlen
    have i0 : (if (a.count.toNat < 1) then (1 : Nat) else 0) =
        (if CNat0 then (1 : Nat) else 0) := by
      by_cases hc : a.count.toNat < 1 <;> simp [CNat0, hc]
    have i1 : (if (minMaxBadN a.minValues.length (GlTF.wrap32 (GlTF.numComponents a.type)) ||
          minMaxBadN a.maxValues.length (GlTF.wrap32 (GlTF.numComponents a.type)))
          then 2 else 0) =
        (if CNat1 then 2 else 0) := by
      by_cases hc : CNat1 <;> simp [CNat1, nc, ncw, hc]
    have i2 : (if (decide (0 < GlTF.componentSize a.componentType) &&
          decide (a.byteOffset.toNat %
            (GlTF.wrap32 (GlTF.componentSize a.componentType)) ≠ 0))
          then 4 else 0) =
        (if CNat2 then 4 else 0) := by
      by_cases hc : ((0 : Int32) < cs) <;> by_cases hd : a.byteOffset.toNat % csw ≠ 0 <;>
        simp [CNat2, cs, csw, hc, hd]
    have i3 : (if (decide (GlTF.wrap32 a.normalized ≠ 0) &&
          (decide (GlTF.wrap32 a.componentType = 5126) ||
           decide (GlTF.wrap32 a.componentType = 5125)))
          then 8 else 0) =
        (if CNat3 then 8 else 0) := by
      by_cases hn : GlTF.wrap32 a.normalized ≠ 0 <;>
        by_cases hf : GlTF.wrap32 a.componentType = 5126 <;>
        by_cases hu : GlTF.wrap32 a.componentType = 5125 <;>
        simp [CNat3, hn, hf, hu]
    have i4 : (if (decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) &&
          decide (a.sparse.count.toInt < 1))
          then 16 else 0) =
        (if CNat4 then 16 else 0) := by
      by_cases hn : GlTF.wrap32 a.sparse.isSparse ≠ 0 <;>
        by_cases hc : a.sparse.count.toInt < 1 <;>
        simp [CNat4, hn, hc]
    rw [h, i0, i1, i2, i3, i4]
  -- state progression
  let L1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  let L2 : Locals := L1.upd 2 (.int IntTy.i32 ncw)
  let L3 : Locals := L2.upd 3 (.int IntTy.i32 csw)
  let v0 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  let L4 : Locals := L3.upd 1 (.int IntTy.u32 v0)
  let v1 : Nat := v0 + (if CNat1 then 2 ^ 1 else 0)
  let L5 : Locals := L4.upd 1 (.int IntTy.u32 v1)
  let v2 : Nat := v1 + (if CNat2 then 2 ^ 2 else 0)
  let L6 : Locals := L5.upd 1 (.int IntTy.u32 v2)
  let v3 : Nat := v2 + (if CNat3 then 2 ^ 3 else 0)
  let L7 : Locals := L6.upd 1 (.int IntTy.u32 v3)
  let v4 : Nat := v3 + (if CNat4 then 2 ^ 4 else 0)
  let L8 : Locals := L7.upd 1 (.int IntTy.u32 v4)
  -- helper for `loc' 0`
  have hL1_0 : L1 0 = some (.ptr ap q) := by simp [L1, Locals.upd, h0]
  have hL2_0 : L2 0 = some (.ptr ap q) := by simp [L2, L1, Locals.upd, h0]
  have hL3_0 : L3 0 = some (.ptr ap q) := by simp [L3, L2, L1, Locals.upd, h0]
  have hL4_0 : L4 0 = some (.ptr ap q) := by simp [L4, L3, L2, L1, Locals.upd, h0]
  have hL5_0 : L5 0 = some (.ptr ap q) := by simp [L5, L4, L3, L2, L1, Locals.upd, h0]
  have hL6_0 : L6 0 = some (.ptr ap q) := by simp [L6, L5, L4, L3, L2, L1, Locals.upd, h0]
  have hL7_0 : L7 0 = some (.ptr ap q) := by simp [L7, L6, L5, L4, L3, L2, L1, Locals.upd, h0]
  -- set 1: r = 0
  have hset1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨L1, m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- set 2: nc
  have hload_type : EvE Gen.prog ⟨L1, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 48))
      (.int IntTy.i32 (GlTF.wrap32 a.type)) :=
    varLoad L1 m ro 0 ap q blk hL1_0 hm 48 IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.type) (by simpa using w32 a.type) htype
  have hcall2 : EvE Gen.prog ⟨L1, m, ro⟩
      (.call 12 [(.load (Ty.int IntTy.i32) (.field (.var 0) 48))])
      (.int IntTy.i32 ncw) :=
    evCallNumComponents L1 m ro _ a.type hload_type
  have hset2 : ExS Gen.prog ⟨L1, m, ro⟩
      (.set 2 (.call 12 [(.load (Ty.int IntTy.i32) (.field (.var 0) 48))])) .normal
      ⟨L2, m, ro⟩ :=
    ExS.set (i := 2) hcall2
  -- set 3: cs
  have hload_ct3 : EvE Gen.prog ⟨L2, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
      (.int IntTy.i32 (GlTF.wrap32 a.componentType)) :=
    varLoad L2 m ro 0 ap q blk hL2_0 hm 36 IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.componentType) (by simpa using w32 a.componentType) hct
  have hcall3 : EvE Gen.prog ⟨L2, m, ro⟩
      (.call 11 [(.load (Ty.int IntTy.i32) (.field (.var 0) 36))])
      (.int IntTy.i32 csw) :=
    evCallComponentSize L2 m ro _ a.componentType hload_ct3
  have hset3 : ExS Gen.prog ⟨L2, m, ro⟩
      (.set 3 (.call 11 [(.load (Ty.int IntTy.i32) (.field (.var 0) 36))])) .normal
      ⟨L3, m, ro⟩ :=
    ExS.set (i := 3) hcall3
  -- bit 0: count < 1
  have hcond0 : EvE Gen.prog ⟨L3, m, ro⟩
      (.bin .lt (some IntTy.u64) (.load (Ty.int IntTy.u64) (.field (.var 0) 40))
        (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (boolVal CNat0) := by
    have hl : EvE Gen.prog ⟨L3, m, ro⟩
        (.load (Ty.int IntTy.u64) (.field (.var 0) 40)) (.int IntTy.u64 a.count.toNat) :=
      varLoad L3 m ro 0 ap q blk hL3_0 hm 40 IntTy.u64 8 (by rfl) (by omega)
        a.count.toNat (by simpa using UInt64.toNat_lt a.count) hcount
    exact evLtU64 L3 m ro a.count.toNat 1 _ _
      hl (evCastU64U32 L3 m ro 1 (by decide))
  have hstep0 : ExS Gen.prog ⟨L3, m, ro⟩
      (.ite (.bin .lt (some IntTy.u64) (.load (Ty.int IntTy.u64) (.field (.var 0) 40))
          (.cast IntTy.u64 (.const (.int IntTy.u32 1)))) (flagStmt 0) .skip)
      .normal ⟨L4, m, ro⟩ := by
    have h1 : L3 1 = some (.int IntTy.u32 0) := by
      simp [L3, L2, L1, Locals.upd]
    have h := exs_set_flag L3 m ro 0 CNat0 _ hcond0 0 h1 (by decide) (by decide)
      (by decide)
    simpa [L4, v0, Locals.upd_upd] using h
  -- bit 1: min/max counts
  have hvar2 : L4 2 = some (.int IntTy.i32 ncw) := by
    simp [L4, L3, L2, L1, Locals.upd]
  have hload_mc : EvE Gen.prog ⟨L4, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 64)) (.int IntTy.u32 a.minValues.length) :=
    varLoad L4 m ro 0 ap q blk hL4_0 hm 64 IntTy.u32 4 (by rfl) (by omega)
      a.minValues.length hminlen hmcnt
  have hload_xc : EvE Gen.prog ⟨L4, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 80)) (.int IntTy.u32 a.maxValues.length) :=
    varLoad L4 m ro 0 ap q blk hL4_0 hm 80 IntTy.u32 4 (by rfl) (by omega)
      a.maxValues.length hmaxlen hxcnt
  have hnc_neg : EvE Gen.prog ⟨L4, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
      (boolVal (decide (2147483648 ≤ ncw))) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨L4, m, ro⟩) (i := 2) hvar2) (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt ncw 0 (w32 nc) (by decide))
    have hiff : (IntTy.toInt IntTy.i32 ncw < IntTy.toInt IntTy.i32 0) ↔
        (2147483648 ≤ ncw) := by
      rw [toInt_i32_zero,
        show IntTy.toInt IntTy.i32 ncw = nc.toInt from toInt_i32_wrap32' nc]
      have hz : (0 : Int32).toInt = 0 := by decide
      have h1 : nc.toInt < 0 ↔ nc < 0 := by
        rw [← hz]
        exact (int32_lt_iff_toInt nc 0).symm
      exact h1.trans (int32_neg_iff_wrap32 nc)
    have hv := boolVal_decide_congr hiff
    rw [hv] at h
    exact h
  have hcast2 : EvE Gen.prog ⟨L4, m, ro⟩
      (.cast IntTy.u32 (.var 2)) (.int IntTy.u32 ncw) :=
    evCastI32ToU32 L4 m ro ncw _ (w32 nc) (EvE.var (p := Gen.prog) (s := ⟨L4, m, ro⟩) (i := 2) hvar2)
  have hne_m0 : EvE Gen.prog ⟨L4, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
        (.const (.int IntTy.u32 0)))
      (boolVal (a.minValues.length != 0)) := by
    have h := EvE.bin hload_mc (EvE.const (.int IntTy.u32 0))
      (evalBin_ne_u32 a.minValues.length 0 hminlen (by decide))
    rw [decide_ne_eq_bne] at h
    exact h
  have hne_mnc : EvE Gen.prog ⟨L4, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
        (.cast IntTy.u32 (.var 2)))
      (boolVal (a.minValues.length != ncw)) := by
    have h := EvE.bin hload_mc hcast2
      (evalBin_ne_u32 a.minValues.length ncw hminlen (w32 nc))
    rw [decide_ne_eq_bne] at h
    exact h
  have hminBad : EvE Gen.prog ⟨L4, m, ro⟩
      (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
          (.const (.int IntTy.u32 0)))
        (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
            (.cast IntTy.u32 (.var 2)))))
      (boolVal (minMaxBadN a.minValues.length ncw)) :=
    evLandBool L4 m ro _ _ _ _ hne_m0 (evLorBool L4 m ro _ _ _ _ hnc_neg hne_mnc)
  have hne_x0 : EvE Gen.prog ⟨L4, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
        (.const (.int IntTy.u32 0)))
      (boolVal (a.maxValues.length != 0)) := by
    have h := EvE.bin hload_xc (EvE.const (.int IntTy.u32 0))
      (evalBin_ne_u32 a.maxValues.length 0 hmaxlen (by decide))
    rw [decide_ne_eq_bne] at h
    exact h
  have hne_xnc : EvE Gen.prog ⟨L4, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
        (.cast IntTy.u32 (.var 2)))
      (boolVal (a.maxValues.length != ncw)) := by
    have h := EvE.bin hload_xc hcast2
      (evalBin_ne_u32 a.maxValues.length ncw hmaxlen (w32 nc))
    rw [decide_ne_eq_bne] at h
    exact h
  have hmaxBad : EvE Gen.prog ⟨L4, m, ro⟩
      (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
          (.const (.int IntTy.u32 0)))
        (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
            (.cast IntTy.u32 (.var 2)))))
      (boolVal (minMaxBadN a.maxValues.length ncw)) :=
    evLandBool L4 m ro _ _ _ _ hne_x0 (evLorBool L4 m ro _ _ _ _ hnc_neg hne_xnc)
  have hcond1 : EvE Gen.prog ⟨L4, m, ro⟩
      (.lor
        (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
            (.const (.int IntTy.u32 0)))
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
              (.cast IntTy.u32 (.var 2)))))
        (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
            (.const (.int IntTy.u32 0)))
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
              (.cast IntTy.u32 (.var 2))))))
      (boolVal CNat1) :=
    evLorBool L4 m ro _ _ _ _ hminBad hmaxBad
  have hstep1 : ExS Gen.prog ⟨L4, m, ro⟩
      (.ite (.lor
        (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
            (.const (.int IntTy.u32 0)))
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 64))
              (.cast IntTy.u32 (.var 2)))))
        (.land (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
            (.const (.int IntTy.u32 0)))
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 80))
              (.cast IntTy.u32 (.var 2)))))) (flagStmt 1) .skip)
      .normal ⟨L5, m, ro⟩ := by
    have h1 : L4 1 = some (.int IntTy.u32 v0) := by
      simp [L4, v0, Locals.upd, Locals.upd_same]
    have hpow : v0 < 2 ^ 1 := by simp [v0]; cases CNat0 <;> decide
    have hr : v0 < 4294967296 := by simp [v0]; cases CNat0 <;> decide
    have h := exs_set_flag L4 m ro 1 CNat1 _ hcond1 v0 h1 hr (by decide) hpow
    simpa [L5, v1, Locals.upd_upd] using h
  -- bit 2: alignment
  have hvar3 : L5 3 = some (.int IntTy.i32 csw) := by
    simp [L5, L4, L3, L2, L1, Locals.upd]
  have hleft2 : EvE Gen.prog ⟨L5, m, ro⟩
      (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
      (boolVal (decide ((0 : Int32) < cs))) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨L5, m, ro⟩) (i := 3) hvar3) (EvE.const (.int IntTy.i32 0))
      (evalBin_gt_i32_toInt csw 0 (w32 cs) (by decide))
    have hiff : (IntTy.toInt IntTy.i32 csw > IntTy.toInt IntTy.i32 0) ↔
        ((0 : Int32) < cs) := by
      rw [toInt_i32_zero,
        show IntTy.toInt IntTy.i32 csw = cs.toInt from toInt_i32_wrap32' cs]
      have hz : (0 : Int32).toInt = 0 := by decide
      have h1 : cs.toInt > 0 ↔ (0 : Int32) < cs := by
        rw [← hz]
        exact (int32_lt_iff_toInt 0 cs).symm
      exact h1
    have hv := boolVal_decide_congr hiff
    rw [hv] at h
    exact h
  have hcond2 : EvE Gen.prog ⟨L5, m, ro⟩
      (.land (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (.bin .ne (some IntTy.u64)
          (.bin .mod (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
            (.cast IntTy.u64 (.var 3)))
          (.cast IntTy.u64 (.const (.int IntTy.u32 0)))))
      (boolVal CNat2) := by
    by_cases hpos : (0 : Int32) < cs
    · have hposInt : 0 < IntTy.toInt IntTy.i32 csw := by
        rw [show IntTy.toInt IntTy.i32 csw = cs.toInt from toInt_i32_wrap32' cs]
        have hz : (0 : Int32).toInt = 0 := by decide
        have h1 : cs.toInt > 0 := by
          rw [← hz]
          exact (int32_gt_iff_toInt cs 0).mp (show (0 : Int32) < cs from hpos)
        exact h1
      have hpvToInt : IntTy.toInt IntTy.i32 csw = cs.toInt := toInt_i32_wrap32' cs
      have hpv : cs.toInt.toNat = csw := int32_pos_toInt_toNat cs hpos
      have hcswpos : 0 < csw := by
        have hpos' : 0 < cs.toInt := by rw [← hpvToInt]; exact hposInt
        have hnn : 0 ≤ cs.toInt := by omega
        omega
      have hload_bo : EvE Gen.prog ⟨L5, m, ro⟩
          (.load (Ty.int IntTy.u64) (.field (.var 0) 24)) (.int IntTy.u64 a.byteOffset.toNat) :=
        varLoad L5 m ro 0 ap q blk hL5_0 hm 24 IntTy.u64 8 (by rfl) (by omega)
          a.byteOffset.toNat (by simpa using UInt64.toNat_lt a.byteOffset) hbo
      have hcast3 : EvE Gen.prog ⟨L5, m, ro⟩
          (.cast IntTy.u64 (.var 3)) (.int IntTy.u64 csw) := by
        have h := evCastI32ToU64Pos L5 m ro csw _ (w32 cs) hposInt
          (EvE.var (p := Gen.prog) (s := ⟨L5, m, ro⟩) (i := 3) hvar3)
        rw [hpvToInt, hpv] at h
        exact h
      have hmod : EvE Gen.prog ⟨L5, m, ro⟩
          (.bin .mod (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
            (.cast IntTy.u64 (.var 3)))
          (.int IntTy.u64 (a.byteOffset.toNat % csw)) :=
        EvE.bin hload_bo hcast3 (evalBin_mod_u64 a.byteOffset.toNat csw (by omega))
      have hright : EvE Gen.prog ⟨L5, m, ro⟩
          (.bin .ne (some IntTy.u64)
            (.bin .mod (some IntTy.u64)
              (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
              (.cast IntTy.u64 (.var 3)))
            (.cast IntTy.u64 (.const (.int IntTy.u32 0))))
          (boolVal (decide (a.byteOffset.toNat % csw ≠ 0))) :=
        EvE.bin hmod (evCastU64U32 L5 m ro 0 (by decide))
          (evalBin_ne_u64_gen (a.byteOffset.toNat % csw) 0
            (Nat.lt_trans (Nat.mod_lt _ hcswpos)
              (by
                have hw : csw < 4294967296 := by simpa [csw] using w32 cs
                omega))
            (by decide))
      have hdt : decide ((0 : Int32) < cs) = true := decide_eq_true_eq.mpr hpos
      have h := evLandBool L5 m ro _ _ _ _ hleft2 hright
      simpa [CNat2, hdt] using h
    · have hdt : decide ((0 : Int32) < cs) = false := by
        rw [decide_eq_false_iff_not]; exact hpos
      have hfalse : EvE Gen.prog ⟨L5, m, ro⟩
          (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
          (boolVal false) := by
        have hiff : ¬ (IntTy.toInt IntTy.i32 csw > IntTy.toInt IntTy.i32 0) := by
          rw [toInt_i32_zero,
            show IntTy.toInt IntTy.i32 csw = cs.toInt from toInt_i32_wrap32' cs]
          have hz : (0 : Int32).toInt = 0 := by decide
          intro hg
          have h1 : (0 : Int32) < cs :=
            (int32_lt_iff_toInt 0 cs).mpr (by rw [hz]; exact hg)
          exact hpos h1
        -- left evaluates to boolVal (decide P) with P false, so equals boolVal false
        have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨L5, m, ro⟩) (i := 3) hvar3) (EvE.const (.int IntTy.i32 0))
          (evalBin_gt_i32_toInt csw 0 (w32 cs) (by decide))
        have hv : boolVal (decide (IntTy.toInt IntTy.i32 csw > IntTy.toInt IntTy.i32 0))
            = boolVal false := by
          rw [decide_eq_false_iff_not.mpr hiff]
        rw [hv] at h
        exact h
      have h := EvE.land_false (b := (.bin .ne (some IntTy.u64)
          (.bin .mod (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
            (.cast IntTy.u64 (.var 3)))
          (.cast IntTy.u64 (.const (.int IntTy.u32 0)))))
        hfalse (truthy_boolVal false)
      have hcf : CNat2 = false := by simp [CNat2, hdt]
      simpa [hcf] using h
  have hstep2 : ExS Gen.prog ⟨L5, m, ro⟩
      (.ite (.land (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (.bin .ne (some IntTy.u64)
          (.bin .mod (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
            (.cast IntTy.u64 (.var 3)))
          (.cast IntTy.u64 (.const (.int IntTy.u32 0))))) (flagStmt 2) .skip)
      .normal ⟨L6, m, ro⟩ := by
    have h1 : L5 1 = some (.int IntTy.u32 v1) := by
      simp [L5, v1, Locals.upd, Locals.upd_same]
    have hpow : v1 < 2 ^ 2 := by
      simp [v1, v0]; cases CNat0 <;> cases CNat1 <;> decide
    have hr : v1 < 4294967296 := by
      simp [v1, v0]; cases CNat0 <;> cases CNat1 <;> decide
    have h := exs_set_flag L5 m ro 2 CNat2 _ hcond2 v1 h1 hr (by decide) hpow
    simpa [L6, v2, Locals.upd_upd] using h
  -- bit 3: normalized && (FLOAT || UINT)
  have hload_norm : EvE Gen.prog ⟨L6, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 32))
      (.int IntTy.i32 (GlTF.wrap32 a.normalized)) :=
    varLoad L6 m ro 0 ap q blk hL6_0 hm 32 IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.normalized) (by simpa using w32 a.normalized) hnorm
  have hload_ct6 : EvE Gen.prog ⟨L6, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
      (.int IntTy.i32 (GlTF.wrap32 a.componentType)) :=
    varLoad L6 m ro 0 ap q blk hL6_0 hm 36 IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.componentType) (by simpa using w32 a.componentType) hct
  have hcond3 : EvE Gen.prog ⟨L6, m, ro⟩
      (.land (.load (Ty.int IntTy.i32) (.field (.var 0) 32))
        (.lor (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5126)))
          (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5125)))))
      (boolVal CNat3) := by
    by_cases hnorm0 : GlTF.wrap32 a.normalized ≠ 0
    · have htd : decide (GlTF.wrap32 a.normalized ≠ 0) = true :=
        decide_eq_true_eq.mpr hnorm0
      have hne : (GlTF.wrap32 a.normalized != 0) = true := by
        rw [← decide_ne_eq_bne]; exact htd
      have htr : truthy (.int IntTy.i32 (GlTF.wrap32 a.normalized)) = .ok true := by
        simp [truthy, hne]
      have hfeq : EvE Gen.prog ⟨L6, m, ro⟩
          (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5126)))
          (boolVal (decide (GlTF.wrap32 a.componentType = 5126))) :=
        EvE.bin hload_ct6 (EvE.const (.int IntTy.i32 5126))
          (evalBin_eq_i32_lit (GlTF.wrap32 a.componentType) 5126
            (w32 a.componentType) (by decide))
      have hueq : EvE Gen.prog ⟨L6, m, ro⟩
          (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5125)))
          (boolVal (decide (GlTF.wrap32 a.componentType = 5125))) :=
        EvE.bin hload_ct6 (EvE.const (.int IntTy.i32 5125))
          (evalBin_eq_i32_lit (GlTF.wrap32 a.componentType) 5125
            (w32 a.componentType) (by decide))
      have hright := evLorBool L6 m ro _ _ _ _ hfeq hueq
      have h := EvE.land_true (b := (.lor (.bin .eq (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5126)))
          (.bin .eq (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5125)))))
        hload_norm htr hright (truthy_boolVal _)
      simpa [CNat3, htd] using h
    · have htd : decide (GlTF.wrap32 a.normalized ≠ 0) = false := by
        rw [decide_eq_false_iff_not]; exact hnorm0
      have hne : (GlTF.wrap32 a.normalized != 0) = false := by
        rw [← decide_ne_eq_bne]; exact htd
      have htf : truthy (.int IntTy.i32 (GlTF.wrap32 a.normalized)) = .ok false := by
        simp [truthy, hne]
      have h := EvE.land_false (b := (.lor (.bin .eq (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5126)))
          (.bin .eq (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5125)))))
        hload_norm htf
      have hcf : CNat3 = false := by simp [CNat3, htd]
      simpa [hcf] using h
  have hstep3 : ExS Gen.prog ⟨L6, m, ro⟩
      (.ite (.land (.load (Ty.int IntTy.i32) (.field (.var 0) 32))
        (.lor (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5126)))
          (.bin .eq (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.var 0) 36))
            (.const (.int IntTy.i32 5125))))) (flagStmt 3) .skip)
      .normal ⟨L7, m, ro⟩ := by
    have h1 : L6 1 = some (.int IntTy.u32 v2) := by
      simp [L6, v2, Locals.upd, Locals.upd_same]
    have hpow : v2 < 2 ^ 3 := by
      simp [v2, v1, v0]; cases CNat0 <;> cases CNat1 <;> cases CNat2 <;> decide
    have hr : v2 < 4294967296 := by
      simp [v2, v1, v0]; cases CNat0 <;> cases CNat1 <;> cases CNat2 <;> decide
    have h := exs_set_flag L6 m ro 3 CNat3 _ hcond3 v2 h1 hr (by decide) hpow
    simpa [L7, v3, Locals.upd_upd] using h
  -- bit 4: sparse count
  have hload_spi : EvE Gen.prog ⟨L7, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 4))
      (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) :=
    varLoadAt2 L7 m ro 0 ap q 88 4 blk hL7_0 hm IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.sparse.isSparse) (by simpa using w32 a.sparse.isSparse)
      (by simpa using hspi)
  have hload_spc : EvE Gen.prog ⟨L7, m, ro⟩
      (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
      (.int IntTy.i32 (GlTF.wrap32 a.sparse.count)) :=
    varLoadAt2 L7 m ro 0 ap q 88 0 blk hL7_0 hm IntTy.i32 4 (by rfl) (by omega)
      (GlTF.wrap32 a.sparse.count) (by simpa using w32 a.sparse.count)
      (by simpa using hspc)
  have hcond4 : EvE Gen.prog ⟨L7, m, ro⟩
      (.land (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 4))
        (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
          (.const (.int IntTy.i32 1))))
      (boolVal CNat4) := by
    by_cases hsp : GlTF.wrap32 a.sparse.isSparse ≠ 0
    · have htd : decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) = true :=
        decide_eq_true_eq.mpr hsp
      have hne : (GlTF.wrap32 a.sparse.isSparse != 0) = true := by
        rw [← decide_ne_eq_bne]; exact htd
      have htr : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) = .ok true := by
        simp [truthy, hne]
      have hlt : EvE Gen.prog ⟨L7, m, ro⟩
          (.bin .lt (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
            (.const (.int IntTy.i32 1)))
          (boolVal (decide (a.sparse.count.toInt < 1))) := by
        have h := EvE.bin hload_spc (EvE.const (.int IntTy.i32 1))
          (evalBin_lt_i32_toInt (GlTF.wrap32 a.sparse.count) 1
            (w32 a.sparse.count) (by decide))
        have hiff : (IntTy.toInt IntTy.i32 (GlTF.wrap32 a.sparse.count) <
            IntTy.toInt IntTy.i32 1) ↔ (a.sparse.count.toInt < 1) := by
          rw [show IntTy.toInt IntTy.i32 (GlTF.wrap32 a.sparse.count) =
              a.sparse.count.toInt from toInt_i32_wrap32' a.sparse.count,
            toInt_lit 1 (by decide)]
          exact Iff.rfl
        have hv := boolVal_decide_congr hiff
        rw [hv] at h
        exact h
      have h := EvE.land_true (b := (.bin .lt (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
            (.const (.int IntTy.i32 1))))
        hload_spi htr hlt (truthy_boolVal _)
      simpa [CNat4, htd] using h
    · have htd : decide (GlTF.wrap32 a.sparse.isSparse ≠ 0) = false := by
        rw [decide_eq_false_iff_not]; exact hsp
      have hne : (GlTF.wrap32 a.sparse.isSparse != 0) = false := by
        rw [← decide_ne_eq_bne]; exact htd
      have htf : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) = .ok false := by
        simp [truthy, hne]
      have h := EvE.land_false (b := (.bin .lt (some IntTy.i32)
            (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
            (.const (.int IntTy.i32 1))))
        hload_spi htf
      have hcf : CNat4 = false := by simp [CNat4, htd]
      simpa [hcf] using h
  have hstep4 : ExS Gen.prog ⟨L7, m, ro⟩
      (.ite (.land (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 4))
        (.bin .lt (some IntTy.i32) (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 88) 0))
          (.const (.int IntTy.i32 1)))) (flagStmt 4) .skip)
      .normal ⟨L8, m, ro⟩ := by
    have h1 : L7 1 = some (.int IntTy.u32 v3) := by
      simp [L7, v3, Locals.upd, Locals.upd_same]
    have hpow : v3 < 2 ^ 4 := by
      simp [v3, v2, v1, v0]; cases CNat0 <;> cases CNat1 <;> cases CNat2 <;>
        cases CNat3 <;> decide
    have hr : v3 < 4294967296 := by
      simp [v3, v2, v1, v0]; cases CNat0 <;> cases CNat1 <;> cases CNat2 <;>
        cases CNat3 <;> decide
    have h := exs_set_flag L7 m ro 4 CNat4 _ hcond4 v3 h1 hr (by decide) hpow
    simpa [L8, v4, Locals.upd_upd] using h
  -- return
  have hv4 : v4 = (Validate.accessorMask a).toNat := by
    have h1 : 2 ^ 0 = (1 : Nat) := rfl
    have h2 : 2 ^ 1 = (2 : Nat) := rfl
    have h4 : 2 ^ 2 = (4 : Nat) := rfl
    have h8 : 2 ^ 3 = (8 : Nat) := rfl
    have h16 : 2 ^ 4 = (16 : Nat) := rfl
    simp only [v4, v3, v2, v1, v0, h1, h2, h4, h8, h16]
    rw [hspecval]
    simp only [Nat.zero_add]
  have hret : ExS Gen.prog ⟨L8, m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 v4)))
      ⟨L8, m, ro⟩ :=
    ExS.ret (EvE.var (show L8 1 = some (.int IntTy.u32 v4) from Locals.upd_same _ _ _))
  have hbody := ExS.seq hset1 (ExS.seq hset2 (ExS.seq hset3
    (ExS.seq hstep0 (ExS.seq hstep1 (ExS.seq hstep2 (ExS.seq hstep3 (ExS.seq hstep4 hret)))))))
  have hbody2 : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_accessor_mask.body
      (.ret (some (.int IntTy.u32 v4))) ⟨L8, m, ro⟩ := hbody
  rw [hv4] at hbody2
  have hloc_eq : (((loc.upd 1 (.int IntTy.u32 0)).upd 2
        (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents a.type)))).upd 3
        (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize a.componentType)))).upd 1
        (.int IntTy.u32 (Validate.accessorMask a).toNat)
      = ((loc.upd 1 (.int IntTy.u32 (Validate.accessorMask a).toNat)).upd 2
          (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents a.type)))).upd 3
        (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize a.componentType))) := by
    funext j
    simp only [Locals.upd]
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;>
      simp [h1, h2, h3]
  simp only [L8, L7, L6, L5, L4, L3, L2, L1, v4, v3, v2, v1, v0, Locals.upd_upd, hv4,
    ncw, csw, nc, cs] at hbody2
  rw [hloc_eq] at hbody2
  simpa [Gen.tg3__spec_accessor_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32, IntTy.u64]
    using hbody2


theorem evalBin_add_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hab : a + b < 4294967296) :
    evalBin .add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

theorem unit_interval_correct (m : Mem) (x : F64) :
    ExS Gen.prog ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩
      Gen.tg3__unit_interval.body
      (.ret (some (boolVal (F64.unitInterval x))))
      ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩ := by
  have hfl : frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat] 0
      = some (.f64 x.bits.toNat) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.f64 x.bits.toNat][k]? | none => none) = _
    rfl
  have hx : EvE Gen.prog
      ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩
      (.var 0) (Val.f64 x.bits.toNat) :=
    EvE.var (p := Gen.prog)
      (s := ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩)
      (i := 0) hfl
  have hge : EvE Gen.prog
      ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩
      (.bin .ge none (.var 0) (.const (.f64 0)))
      (boolVal (F64.le F64.zero x)) :=
    EvE.bin hx (EvE.const (.f64 0)) (evalBin_ge_f64_zero x)
  have hle : EvE Gen.prog
      ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩
      (.bin .le none (.var 0) (.const (.f64 4607182418800017408)))
      (boolVal (F64.le x F64.one)) := by
    have h1 : F64.one.bits.toNat = 4607182418800017408 := by decide
    have h := EvE.bin hx (EvE.const (.f64 4607182418800017408))
      (evalBin_le_f64 x F64.one)
    simpa [h1] using h
  have hland : EvE Gen.prog
      ⟨frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat], m, true⟩
      (.land (.bin .ge none (.var 0) (.const (.f64 0)))
        (.bin .le none (.var 0) (.const (.f64 4607182418800017408))))
      (boolVal (F64.unitInterval x)) :=
    evLandBool _ m true _ _ _ _ hge hle
  exact ExS.ret hland

theorem evCallUnitInterval (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (x : F64)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.f64 x.bits.toNat)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 27 [e]) (boolVal (F64.unitInterval x)) := by
  have hfl : frameLocals Gen.tg3__unit_interval.params [Val.f64 x.bits.toNat] 0
      = some (.f64 x.bits.toNat) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.f64 x.bits.toNat][k]? | none => none) = _
    rfl
  exact EvE.call (f := 27) (args := [e]) (vs := [Val.f64 x.bits.toNat])
    (fn := Gen.tg3__unit_interval) (s' := _) (EvArgs.cons h EvArgs.nil) rfl rfl
    (unit_interval_correct m x)

theorem evFieldPtr' (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk) (o : Nat)
    (ho : q + o ≤ blk.length) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.field (.var i) o) (.ptr bf (q + o)) := by
  refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) hp) ?_
  simp [ptrAddN, hm, ho]

theorem evLoadF64IdxAt (loc : Locals) (m : Mem) (ro : Bool) (i j bf q fieldOff : Nat) (blk : Block)
    (k : Nat) (v : Nat)
    (hi : loc i = some (.ptr bf q)) (hj : loc j = some (.int IntTy.u32 k))
    (hm : m bf = some blk)
    (hq : q + fieldOff + 8 * k + 8 ≤ blk.length)
    (hv : v < 256 ^ 8)
    (he : List.take 8 (List.drop (q + fieldOff + 8 * k) blk) = encodeLE 8 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load .f64 (.index (.field (.var i) fieldOff) (.var j) 8)) (Val.f64 v) := by
  have hfield := evFieldPtr' loc m ro i bf q blk hi hm fieldOff (by omega)
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.field (.var i) fieldOff) (.var j) 8)
      (.ptr bf (q + fieldOff + k * 8)) := by
    refine EvE.index hfield (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := j) hj) ?_
    have hk : q + fieldOff + k * 8 ≤ blk.length := by omega
    simp [ptrAddN, hm, hk, IntTy.u32]
  have hptr : (q + fieldOff + k * 8 : Nat) = q + fieldOff + 8 * k := by omega
  rw [hptr] at hidx
  refine EvE.load hidx ?_
  simp [load, readBytes, decodeLE_encodeLE, Ty.size, hm,
    show q + fieldOff + 8 * k ≤ blk.length by omega, hq, hv, Nat.mod_eq_of_lt hv, he]


theorem Locals.upd_of_eq (l : Locals) (i : Nat) (v : Val) (h : l i = some v) :
    l.upd i v = l := by
  funext j; by_cases hj : j = i
  · subst hj; simp [Locals.upd, h]
  · simp [Locals.upd, hj]

theorem or_pow2_of_lt (r0 bit : Nat) (hr : r0 < 2 ^ bit) (b : Bool) :
    (r0 + (if b then 2 ^ bit else 0)) ||| 2 ^ bit = r0 + 2 ^ bit := by
  have h := Nat.or_two_pow_eq_add_of_lt hr
  cases b
  · simp [h]
  · simp only [Bool.false_eq_true, if_true]
    rw [← h, Nat.or_assoc, Nat.or_self]

theorem exs_set_flag_or (loc : Locals) (m : Mem) (ro : Bool) (bit : Nat) (r0 : Nat)
    (b C : Bool) (cond : Expr)
    (hcond : EvE Gen.prog ⟨loc, m, ro⟩ cond (boolVal C))
    (h1 : loc 1 = some (.int IntTy.u32 (r0 + (if b then 2 ^ bit else 0))))
    (hr0 : r0 < 2 ^ bit) (hbit : bit < 32) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite cond (flagStmt bit) .skip)
      .normal
      ⟨loc.upd 1 (.int IntTy.u32 (r0 + (if (b || C) then 2 ^ bit else 0))), m, ro⟩ := by
  have h2lt := pow2_lt32 bit hbit
  have hle : 2 ^ bit ≤ 2147483648 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bit ≤ 31)
    simpa using h
  have hr : r0 + (if b then 2 ^ bit else 0) < 4294967296 := by
    cases b <;> simp <;> omega
  have hflag := evFlagExpr loc m ro bit (r0 + (if b then 2 ^ bit else 0)) h1 hr hbit
  have hor := or_pow2_of_lt r0 bit hr0 b
  have hflag' : EvE Gen.prog ⟨loc, m, ro⟩ (flagExpr bit)
      (.int IntTy.u32 (r0 + 2 ^ bit)) := by
    simpa [hor] using hflag
  by_cases hC : C = true
  · have hbC : (b || C) = true := by rw [hC]; cases b <;> rfl
    have hvt : r0 + (if (b || C) then 2 ^ bit else 0) = r0 + 2 ^ bit := by rw [hbC]; rfl
    rw [hvt]
    have hset : ExS Gen.prog ⟨loc, m, ro⟩ (flagStmt bit) .normal
        ⟨loc.upd 1 (.int IntTy.u32 (r0 + 2 ^ bit)), m, ro⟩ :=
      ExS.set (i := 1) hflag'
    refine ExS.ite (bc := true) hcond ?_ hset
    simp [truthy_boolVal, hC]
  · have hCf : C = false := Bool.eq_false_iff.mpr hC
    have hbC : (b || C) = b := by rw [hCf]; cases b <;> rfl
    have hvt : r0 + (if (b || C) then 2 ^ bit else 0) = r0 + (if b then 2 ^ bit else 0) := by
      rw [hbC]
    rw [hvt]
    have hskip : ExS Gen.prog ⟨loc, m, ro⟩ (.ite cond (flagStmt bit) .skip) .normal
        ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hcond (by simp [truthy_boolVal, hCf]) (a := flagStmt bit)
        (b := .skip) ExS.skip
    have hupd : loc.upd 1 (.int IntTy.u32 (r0 + (if b then 2 ^ bit else 0))) = loc :=
      Locals.upd_of_eq loc 1 _ h1
    simpa [hupd] using hskip

theorem factorStep_exs (loc : Locals) (m : Mem) (ro : Bool) (k : Nat)
    (h2 : loc 2 = some (.int IntTy.u32 k)) (hk : k + 1 < 4294967296) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
        (.const (.int IntTy.u32 1)))))
      .normal ⟨loc.upd 2 (.int IntTy.u32 (k + 1)), m, ro⟩ := by
  have hklt : k < 4294967296 := by omega
  have hvar := EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) h2
  have hcast := evCastU32 loc m ro k _ hklt hvar
  have hadd := EvE.bin hcast (EvE.const (.int IntTy.u32 1))
    (evalBin_add_u32 k 1 hklt (by decide) hk)
  have hcast2 := evCastU32 loc m ro (k+1) _ hk hadd
  exact ExS.set (i := 2) hcast2

theorem not_all_eq_any_not {α : Type} (p : α → Bool) : ∀ (l : List α),
    (!(l.all p)) = l.any (fun x => !p x)
  | [] => rfl
  | x :: xs => by
      simp only [List.all, List.any]
      have ih := not_all_eq_any_not p xs
      cases hpx : p x <;> simp [hpx, ih]

theorem any_take_succ {α : Type} (l : List α) (k : Nat) (hk : k < l.length) (p : α → Bool) :
    (l.take (k + 1)).any p = ((l.take k).any p || p (l[k]'hk)) := by
  rw [List.take_succ, List.any_append, List.getElem?_eq_getElem hk]
  simp

def factorLoopStmt (baseI fieldOff B : Nat) : Stmt :=
  .loop
    (.ite (.bin .lt (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 B)))
      (.ite (.un .lnot IntTy.i32
          (.call 27 [(.load .f64 (.index (.field (.var baseI) fieldOff) (.var 2) 8))]))
        (flagStmt 2) .skip)
      .brk)
    (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
      (.const (.int IntTy.u32 1)))))

theorem take_length_eq : ∀ (l : List F64), l.take l.length = l
  | [] => rfl
  | x :: xs => by
      rw [List.length_cons, List.take_succ_cons]
      exact congrArg (x :: ·) (take_length_eq xs)


theorem factorLoop_exs (loc : Locals) (m : Mem) (ro : Bool) (lp : Nat) (blk : Block)
    (baseI fieldOff q : Nat) (vals : List F64) (B r0 : Nat) (b0 : Bool)
    (h0 : loc baseI = some (.ptr lp q)) (hm : m lp = some blk)
    (hblk : q + fieldOff + 8 * vals.length ≤ blk.length)
    (henc : ∀ j (hj : j < vals.length),
      List.take 8 (List.drop (q + fieldOff + 8 * j) blk) = encodeLE 8 (vals[j]'hj).bits.toNat)
    (hlenB : vals.length = B) (hB : B < 4294967296)
    (hb1 : baseI ≠ 1) (hb2 : baseI ≠ 2)
    (h1 : loc 1 = some (.int IntTy.u32 (r0 + (if b0 then 4 else 0))))
    (h2 : loc 2 = some (.int IntTy.u32 0))
    (hr0 : r0 < 4) :
    ExS Gen.prog ⟨loc, m, ro⟩ (factorLoopStmt baseI fieldOff B) .normal
      ⟨(loc.upd 1 (.int IntTy.u32
        (r0 + (if (b0 || vals.any (fun x => !F64.unitInterval x)) then 4 else 0)))).upd 2
        (.int IntTy.u32 B), m, ro⟩ := by
  let f : F64 → Bool := fun x => !F64.unitInterval x
  let finalR : Nat := r0 + (if (b0 || vals.any f) then 4 else 0)
  have base_step : ∀ (l : Locals) (k : Nat), k = vals.length →
      l baseI = some (.ptr lp q) →
      l 1 = some (.int IntTy.u32 (r0 + (if (b0 || (vals.take k).any f) then 4 else 0))) →
      l 2 = some (.int IntTy.u32 k) →
      ExS Gen.prog ⟨l, m, ro⟩ (factorLoopStmt baseI fieldOff B) .normal
        ⟨(l.upd 1 (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B), m, ro⟩ := by
    intro l k hklen _hl hloc1 hloc2
    have hk_eq_B : k = B := hklen.trans hlenB
    have hklt : k < 4294967296 := by omega
    have hknot : ¬ (k < B) := by omega
    have hcond : EvE Gen.prog ⟨l, m, ro⟩
        (.bin .lt (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 B)))
        (boolVal (k < B)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l, m, ro⟩) (i := 2) hloc2)
        (EvE.const (.int IntTy.u32 B)) (evalBin_lt_u32 k B hklt hB)
    have htr : truthy (boolVal (k < B)) = .ok false := by
      have hdf : decide (k < B) = false := decide_eq_false_iff_not.mpr hknot
      show truthy (boolVal (decide (k < B))) = .ok false
      rw [hdf]; rfl
    have hbody := ExS.ite (bc := false) hcond htr
      (a := (.ite (.un .lnot IntTy.i32
          (.call 27 [(.load .f64 (.index (.field (.var baseI) fieldOff) (.var 2) 8))]))
        (flagStmt 2) .skip)) (b := .brk) ExS.brk
    have hloop := ExS.loop_brk
      (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
        (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
    have hfin : (l 1) = some (.int IntTy.u32 finalR) := by
      have ht : (vals.take k).any f = vals.any f := by
        rw [hklen, take_length_eq]
      rw [ht] at hloc1
      exact hloc1
    have hfin2 : l 2 = some (.int IntTy.u32 B) := by
      rw [← hk_eq_B]; exact hloc2
    have hstate : ((l.upd 1 (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B)) = l := by
      funext j
      simp only [Locals.upd]
      by_cases hj1 : j = 1
      · subst hj1
        simp [hfin]
      · by_cases hj2 : j = 2
        · subst hj2
          simp [hj1, hfin2]
        · simp [hj1, hj2]
    exact ExS.change_end hloop (by rw [hstate])
  have aux : ∀ (n : Nat) (k : Nat) (l : Locals),
      vals.length - k ≤ n → k ≤ vals.length →
      l baseI = some (.ptr lp q) →
      l 1 = some (.int IntTy.u32 (r0 + (if (b0 || (vals.take k).any f) then 4 else 0))) →
      l 2 = some (.int IntTy.u32 k) →
      ExS Gen.prog ⟨l, m, ro⟩ (factorLoopStmt baseI fieldOff B) .normal
        ⟨(l.upd 1 (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B), m, ro⟩ := by
    intro n
    induction n with
    | zero =>
      intro k l hd hk hbase hloc1 hloc2
      have hklen : k = vals.length := by omega
      exact base_step l k hklen hbase hloc1 hloc2
    | succ n ih =>
      intro k l hd hk hbase hloc1 hloc2
      by_cases hklen : k = vals.length
      · exact base_step l k hklen hbase hloc1 hloc2
      · have hklt : k < vals.length := by omega
        have hkB : k < B := by omega
        have hklt32 : k < 4294967296 := by omega
        have hk1lt : k + 1 < 4294967296 := by omega
        let xk : F64 := vals[k]'hklt
        -- outer condition
        have hcond : EvE Gen.prog ⟨l, m, ro⟩
            (.bin .lt (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 B)))
            (boolVal (k < B)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l, m, ro⟩) (i := 2) hloc2)
            (EvE.const (.int IntTy.u32 B)) (evalBin_lt_u32 k B hklt32 hB)
        have htr : truthy (boolVal (k < B)) = .ok true := by
          have hdt : decide (k < B) = true := decide_eq_true_eq.mpr hkB
          show truthy (boolVal (decide (k < B))) = .ok true
          rw [hdt]; rfl
        -- inner condition: unit_interval load
        have hqv : q + fieldOff + 8 * k + 8 ≤ blk.length := by
          have : k + 1 ≤ vals.length := by omega
          omega
        have hxv : xk.bits.toNat < 256 ^ 8 := by
          simpa using xk.bits.toNat_lt
        have hload := evLoadF64IdxAt l m ro baseI 2 lp q fieldOff blk k xk.bits.toNat
          hbase hloc2 hm hqv hxv (henc k hklt)
        have hcall := evCallUnitInterval l m ro _ xk hload
        have hinner := evLnotBool l m ro _ (F64.unitInterval xk) hcall
        let bad : Bool := b0 || (vals.take k).any f
        let C : Bool := !F64.unitInterval xk
        have hloc1' : l 1 = some (.int IntTy.u32 (r0 + (if bad then 2 ^ 2 else 0))) := by
          show l 1 = some (.int IntTy.u32 (r0 + (if bad then 4 else 0)))
          exact hloc1
        have hsetinner := exs_set_flag_or l m ro 2 r0 bad C _ hinner hloc1' hr0
          (by decide)
        let rnew : Nat := r0 + (if (bad || C) then 4 else 0)
        let l1 : Locals := l.upd 1 (.int IntTy.u32 rnew)
        have hsetinner' : ExS Gen.prog ⟨l, m, ro⟩
            (.ite (.un .lnot IntTy.i32
              (.call 27 [(.load .f64 (.index (.field (.var baseI) fieldOff) (.var 2) 8))]))
              (flagStmt 2) .skip)
            .normal ⟨l1, m, ro⟩ := hsetinner
        have hbody := ExS.ite (bc := true) hcond htr
          (a := (.ite (.un .lnot IntTy.i32
              (.call 27 [(.load .f64 (.index (.field (.var baseI) fieldOff) (.var 2) 8))]))
            (flagStmt 2) .skip)) (b := .brk) hsetinner'
        -- step
        have hl1_2 : l1 2 = some (.int IntTy.u32 k) := by
          show (l.upd 1 (.int IntTy.u32 rnew)) 2 = _
          simp [Locals.upd, hloc2]
        have hstep := factorStep_exs l1 m ro k hl1_2 hk1lt
        let l2 : Locals := l1.upd 2 (.int IntTy.u32 (k + 1))
        -- recursive call
        have hdiff : vals.length - (k + 1) ≤ n := by omega
        have hbase' : l2 baseI = some (.ptr lp q) := by
          show ((l.upd 1 (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1))) baseI = _
          simp only [Locals.upd]
          simp [hb1, hb2, hbase]
        have hany_succ : (vals.take (k + 1)).any f = ((vals.take k).any f || C) := by
          show (vals.take (k + 1)).any f = ((vals.take k).any f || !F64.unitInterval xk)
          rw [any_take_succ vals k hklt f]
        have hbool : (bad || C) = (b0 || (vals.take (k + 1)).any f) := by
          show ((b0 || (vals.take k).any f) || C) = (b0 || (vals.take (k + 1)).any f)
          rw [hany_succ]
          cases b0 <;> cases (vals.take k).any f <;> cases C <;> rfl
        have hl2_1 : l2 1 = some (.int IntTy.u32
            (r0 + (if (b0 || (vals.take (k + 1)).any f) then 4 else 0))) := by
          have hget : l2 1 = some (.int IntTy.u32 rnew) := by
            show ((l.upd 1 (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1))) 1 = _
            simp only [Locals.upd]
            simp
          have hrnew_eq : rnew = r0 + (if (b0 || (vals.take (k + 1)).any f) then 4 else 0) := by
            show r0 + (if (bad || C) then 4 else 0) =
              r0 + (if (b0 || (vals.take (k + 1)).any f) then 4 else 0)
            rw [hbool]
          rw [hget, hrnew_eq]
        have hl2_2 : l2 2 = some (.int IntTy.u32 (k + 1)) := by
          show ((l.upd 1 (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1))) 2 = _
          simp only [Locals.upd]
          simp
        have hrec := ih (k + 1) l2 hdiff (by omega) hbase' hl2_1 hl2_2
        have hcollapse : (l2.upd 1 (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B)
            = (l.upd 1 (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B) := by
          show ((((l.upd 1 (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1))).upd 1
              (.int IntTy.u32 finalR)).upd 2 (.int IntTy.u32 B)) = _
          funext j
          simp only [Locals.upd]
          by_cases hj1 : j = 1
          · subst hj1; simp
          · by_cases hj2 : j = 2
            · subst hj2; simp [hj1]
            · simp [hj1, hj2]
        rw [hcollapse] at hrec
        exact ExS.loop_next hbody (Or.inl rfl) hstep hrec
  exact aux (vals.length - 0) 0 loc (by omega) (by omega) h0
    (by simpa using h1) (by simpa using h2)


theorem varLoadF64At2 (loc : Locals) (m : Mem) (ro : Bool) (i bf base o1 o2 : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf base)) (hm : m bf = some blk)
    (hq : base + o1 + o2 + 8 ≤ blk.length)
    (v : Nat) (hv : v < 256 ^ 8)
    (he : List.take 8 (List.drop (base + o1 + o2) blk) = encodeLE 8 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load .f64 (.field (.field (.var i) o1) o2)) (.f64 v) := by
  have hf1 := evFieldPtr' loc m ro i bf base blk hp hm o1 (by omega)
  have hf2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.field (.var i) o1) o2) (.ptr bf (base + o1 + o2)) := by
    refine EvE.field hf1 ?_
    simp [ptrAddN, hm, show base + o1 + o2 ≤ blk.length by omega]
  refine EvE.load hf2 ?_
  simp [load, readBytes, decodeLE_encodeLE, Ty.size, hm,
    show base + o1 + o2 ≤ blk.length by omega, hq, hv, Nat.mod_eq_of_lt hv, he]

theorem mask4_toNat (c0 c1 c2 c3 : Bool) :
    (Validate.flag c0 0 ||| Validate.flag c1 1 ||| Validate.flag c2 2 |||
      Validate.flag c3 3).toNat =
      (if c0 then (1 : Nat) else 0) + (if c1 then 2 else 0)
      + (if c2 then 4 else 0) + (if c3 then 8 else 0) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

theorem alphaModeBad_eq (s : Bytes) :
    Validate.alphaModeBad s =
      ((s.length != 0) && (s != str "OPAQUE") && (s != str "MASK") && (s != str "BLEND")) := by
  unfold Validate.alphaModeBad
  cases s with
  | nil => rfl
  | cons a as => rfl

theorem materialMask_toNat (m : Material) :
    (Validate.materialMask m).toNat =
      (if Validate.alphaModeBad m.alphaMode then (1 : Nat) else 0)
      + (if (!(F64.le F64.zero m.alphaCutoff)) then 2 else 0)
      + (if (!(m.pbr.baseColorFactor.all F64.unitInterval) ||
            !(m.emissiveFactor.all F64.unitInterval) ||
            !(F64.unitInterval m.pbr.metallicFactor) ||
            !(F64.unitInterval m.pbr.roughnessFactor) ||
            !(F64.unitInterval m.occlusionTexture.strength)) then 4 else 0)
      + (if (decide (m.pbr.baseColorTexture.texCoord < 0) ||
            decide (m.pbr.metallicRoughnessTexture.texCoord < 0) ||
            decide (m.normalTexture.texCoord < 0) ||
            decide (m.occlusionTexture.texCoord < 0) ||
            decide (m.emissiveTexture.texCoord < 0)) then 8 else 0) := by
  unfold Validate.materialMask
  dsimp only
  rw [mask4_toNat]

theorem texCoord_neg_iff (tc : Int32) :
    (IntTy.toInt IntTy.i32 (GlTF.wrap32 tc) < IntTy.toInt IntTy.i32 0) ↔ (tc < 0) := by
  rw [toInt_i32_zero, toInt_i32_wrap32']
  have hz : (0 : Int32).toInt = 0 := by decide
  rw [← hz]
  exact (int32_lt_iff_toInt tc 0).symm


theorem material_mask_correct (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (mat : Material) (litblk : Block)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 552 ≤ blk.length)
    (hmlit : m 4096 = some litblk) (hlit : litblk = Gen.literals)
    (halpha : StrAt m blk (q + 40) mat.alphaMode)
    (hcut : List.take 8 (List.drop (q + 56) blk) = encodeLE 8 mat.alphaCutoff.bits.toNat)
    (hbcf_len : mat.pbr.baseColorFactor.length = 4)
    (hemi_len : mat.emissiveFactor.length = 3)
    (hbcf : ∀ j (hj : j < mat.pbr.baseColorFactor.length),
      List.take 8 (List.drop (q + (88 + 8 * j)) blk) =
        encodeLE 8 (mat.pbr.baseColorFactor[j]'hj).bits.toNat)
    (hemi : ∀ j (hj : j < mat.emissiveFactor.length),
      List.take 8 (List.drop (q + (16 + 8 * j)) blk) =
        encodeLE 8 (mat.emissiveFactor[j]'hj).bits.toNat)
    (hmet : List.take 8 (List.drop (q + 200) blk) = encodeLE 8 mat.pbr.metallicFactor.bits.toNat)
    (hrgh : List.take 8 (List.drop (q + 208) blk) = encodeLE 8 mat.pbr.roughnessFactor.bits.toNat)
    (hocc : List.take 8 (List.drop (q + 464) blk) = encodeLE 8 mat.occlusionTexture.strength.bits.toNat)
    (htbc : List.take 4 (List.drop (q + 124) blk) =
      encodeLE 4 (GlTF.wrap32 mat.pbr.baseColorTexture.texCoord))
    (htmr : List.take 4 (List.drop (q + 220) blk) =
      encodeLE 4 (GlTF.wrap32 mat.pbr.metallicRoughnessTexture.texCoord))
    (htn : List.take 4 (List.drop (q + 372) blk) =
      encodeLE 4 (GlTF.wrap32 mat.normalTexture.texCoord))
    (hto : List.take 4 (List.drop (q + 460) blk) =
      encodeLE 4 (GlTF.wrap32 mat.occlusionTexture.texCoord))
    (hte : List.take 4 (List.drop (q + 548) blk) =
      encodeLE 4 (GlTF.wrap32 mat.emissiveTexture.texCoord)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_material_mask.body
      (.ret (some (.int IntTy.u32 (Validate.materialMask mat).toNat)))
      ⟨((loc.upd 1 (.int IntTy.u32 (Validate.materialMask mat).toNat)).upd 2
          (.int IntTy.u32 3)).upd 3 (.ptr mp (q + 88)), m, ro⟩ := by
  subst hlit
  let f : F64 → Bool := fun x => !F64.unitInterval x
  let bc := mat.pbr.baseColorFactor
  let em := mat.emissiveFactor
  let CNat0 : Bool := (((mat.alphaMode.length != 0) && (mat.alphaMode != str "OPAQUE")) &&
    (mat.alphaMode != str "MASK")) && (mat.alphaMode != str "BLEND")
  let CNat1 : Bool := !(F64.le F64.zero mat.alphaCutoff)
  let bcBad : Bool := bc.any f
  let emBad : Bool := em.any f
  let CNatS : Bool := (!(F64.unitInterval mat.pbr.metallicFactor) ||
    !(F64.unitInterval mat.pbr.roughnessFactor)) ||
    !(F64.unitInterval mat.occlusionTexture.strength)
  let CNat2 : Bool := (bcBad || emBad) || CNatS
  let CNat3 : Bool := ((((decide (mat.pbr.baseColorTexture.texCoord < 0) ||
    decide (mat.pbr.metallicRoughnessTexture.texCoord < 0)) ||
    decide (mat.normalTexture.texCoord < 0)) ||
    decide (mat.occlusionTexture.texCoord < 0)) ||
    decide (mat.emissiveTexture.texCoord < 0))
  have hspecval : (Validate.materialMask mat).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) + (if CNat3 then 8 else 0) := by
    have h := materialMask_toNat mat
    have e0 : Validate.alphaModeBad mat.alphaMode = CNat0 := by
      rw [alphaModeBad_eq]
    have e1 : (!(F64.le F64.zero mat.alphaCutoff)) = CNat1 := rfl
    have e2 : (!(mat.pbr.baseColorFactor.all F64.unitInterval) ||
          !(mat.emissiveFactor.all F64.unitInterval) ||
          !(F64.unitInterval mat.pbr.metallicFactor) ||
          !(F64.unitInterval mat.pbr.roughnessFactor) ||
          !(F64.unitInterval mat.occlusionTexture.strength)) = CNat2 := by
      unfold CNat2 CNatS bcBad emBad f bc em
      rw [not_all_eq_any_not F64.unitInterval mat.pbr.baseColorFactor,
        not_all_eq_any_not F64.unitInterval mat.emissiveFactor]
      simp only [Bool.or_assoc]
    have e3 : (decide (mat.pbr.baseColorTexture.texCoord < 0) ||
          decide (mat.pbr.metallicRoughnessTexture.texCoord < 0) ||
          decide (mat.normalTexture.texCoord < 0) ||
          decide (mat.occlusionTexture.texCoord < 0) ||
          decide (mat.emissiveTexture.texCoord < 0)) = CNat3 := by
      unfold CNat3
      simp only [Bool.or_assoc]
    rw [h, e0, e1, e2, e3]
  -- states
  let I1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  let I3 : Locals := I1.upd 3 (.ptr mp (q + 88))
  let r1 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  let S1 : Locals := I3.upd 1 (.int IntTy.u32 r1)
  let r2 : Nat := r1 + (if CNat1 then 2 ^ 1 else 0)
  let S2 : Locals := S1.upd 1 (.int IntTy.u32 r2)
  let S2z : Locals := S2.upd 2 (.int IntTy.u32 0)
  let r3 : Nat := r2 + (if (false || bcBad) then 2 ^ 2 else 0)
  let L3 : Locals := (S2z.upd 1 (.int IntTy.u32 r3)).upd 2 (.int IntTy.u32 4)
  let L3z : Locals := L3.upd 2 (.int IntTy.u32 0)
  let r4 : Nat := r2 + (if (bcBad || emBad) then 2 ^ 2 else 0)
  let L5 : Locals := (L3z.upd 1 (.int IntTy.u32 r4)).upd 2 (.int IntTy.u32 3)
  let r5 : Nat := r2 + (if ((bcBad || emBad) || CNatS) then 2 ^ 2 else 0)
  let S6 : Locals := L5.upd 1 (.int IntTy.u32 r5)
  let r6 : Nat := r5 + (if CNat3 then 2 ^ 3 else 0)
  let S7 : Locals := S6.upd 1 (.int IntTy.u32 r6)
  -- set 1 = 0
  have hset1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨I1, m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- set 3 = &mat->pbr
  have hfield88 : EvE Gen.prog ⟨I1, m, ro⟩ (.field (.var 0) 88) (.ptr mp (q + 88)) :=
    evFieldPtr' I1 m ro 0 mp q blk (by simp [I1, Locals.upd, h0]) hm 88 (by omega)
  have hset3 : ExS Gen.prog ⟨I1, m, ro⟩
      (.set 3 (.field (.var 0) 88)) .normal ⟨I3, m, ro⟩ :=
    ExS.set (i := 3) hfield88
  -- flag 0: alpha_mode
  have hI3_0 : I3 0 = some (.ptr mp q) := by simp [I3, I1, Locals.upd, h0]
  have hlenload : EvE Gen.prog ⟨I3, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.field (.var 0) 40) 8))
      (.int IntTy.u32 mat.alphaMode.length) :=
    varLoadAt2 I3 m ro 0 mp q 40 8 blk hI3_0 hm IntTy.u32 4 (by rfl) (by omega)
      mat.alphaMode.length halpha.alen (by simpa using halpha.hlen)
  have hneLen : EvE Gen.prog ⟨I3, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.field (.var 0) 40) 8))
        (.const (.int IntTy.u32 0)))
      (boolVal (mat.alphaMode.length != 0)) := by
    have h := EvE.bin hlenload (EvE.const (.int IntTy.u32 0))
      (evalBin_ne_u32 mat.alphaMode.length 0 halpha.alen (by decide))
    rw [decide_ne_eq_bne] at h
    exact h
  have hcsO : CStrAt Gen.literals 6 (str "OPAQUE") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hcsM : CStrAt Gen.literals 13 (str "MASK") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hcsB : CStrAt Gen.literals 18 (str "BLEND") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hneO : EvE Gen.prog ⟨I3, m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 6))]))
      (boolVal (mat.alphaMode != str "OPAQUE")) :=
    evStrNeField I3 m ro mp blk Gen.literals q 40 4096 6 mat.alphaMode (str "OPAQUE")
      hI3_0 hm (by omega) halpha hmlit hcsO
  have hneM : EvE Gen.prog ⟨I3, m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 13))]))
      (boolVal (mat.alphaMode != str "MASK")) :=
    evStrNeField I3 m ro mp blk Gen.literals q 40 4096 13 mat.alphaMode (str "MASK")
      hI3_0 hm (by omega) halpha hmlit hcsM
  have hneB : EvE Gen.prog ⟨I3, m, ro⟩
      (.un .lnot IntTy.i32
        (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 18))]))
      (boolVal (mat.alphaMode != str "BLEND")) :=
    evStrNeField I3 m ro mp blk Gen.literals q 40 4096 18 mat.alphaMode (str "BLEND")
      hI3_0 hm (by omega) halpha hmlit hcsB
  have hcond0 : EvE Gen.prog ⟨I3, m, ro⟩
      (.land (.land (.land
        (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.field (.var 0) 40) 8))
          (.const (.int IntTy.u32 0)))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 6))])))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 13))])))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 18))])))
      (boolVal CNat0) :=
    evLandBool I3 m ro _ _ _ _
      (evLandBool I3 m ro _ _ _ _
        (evLandBool I3 m ro _ _ _ _ hneLen hneO) hneM) hneB
  have hstep0 : ExS Gen.prog ⟨I3, m, ro⟩
      (.ite (.land (.land (.land
        (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.field (.var 0) 40) 8))
          (.const (.int IntTy.u32 0)))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 6))])))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 13))])))
        (.un .lnot IntTy.i32
          (.call 26 [(.field (.var 0) 40), (.const (.ptr 4096 18))])))
        (flagStmt 0) .skip)
      .normal ⟨S1, m, ro⟩ := by
    have h1 : I3 1 = some (.int IntTy.u32 0) := by simp [I3, I1, Locals.upd]
    have h := exs_set_flag I3 m ro 0 CNat0 _ hcond0 0 h1 (by decide) (by decide)
      (by decide)
    simpa [S1, r1, Locals.upd_upd] using h
  -- flag 1: alpha_cutoff
  have hS1_0 : S1 0 = some (.ptr mp q) := by simp [S1, I3, I1, Locals.upd, h0]
  have hcutload : EvE Gen.prog ⟨S1, m, ro⟩
      (.load .f64 (.field (.var 0) 56)) (.f64 mat.alphaCutoff.bits.toNat) :=
    varLoadF64 S1 m ro 0 mp q blk hS1_0 hm 56 (by omega)
      mat.alphaCutoff.bits.toNat (by simpa using mat.alphaCutoff.bits.toNat_lt) hcut
  have hge : EvE Gen.prog ⟨S1, m, ro⟩
      (.bin .ge none (.load .f64 (.field (.var 0) 56)) (.const (.f64 0)))
      (boolVal (F64.le F64.zero mat.alphaCutoff)) :=
    EvE.bin hcutload (EvE.const (.f64 0)) (evalBin_ge_f64_zero mat.alphaCutoff)
  have hcond1 : EvE Gen.prog ⟨S1, m, ro⟩
      (.un .lnot IntTy.i32
        (.bin .ge none (.load .f64 (.field (.var 0) 56)) (.const (.f64 0))))
      (boolVal CNat1) :=
    evLnotBool S1 m ro _ (F64.le F64.zero mat.alphaCutoff) hge
  have hr1lt2 : r1 < 2 ^ 1 := by
    unfold r1; cases CNat0 <;> simp
  have hr1lt : r1 < 4294967296 := by unfold r1; cases CNat0 <;> simp
  have hstep1 : ExS Gen.prog ⟨S1, m, ro⟩
      (.ite (.un .lnot IntTy.i32
        (.bin .ge none (.load .f64 (.field (.var 0) 56)) (.const (.f64 0))))
        (flagStmt 1) .skip)
      .normal ⟨S2, m, ro⟩ := by
    have h1 : S1 1 = some (.int IntTy.u32 r1) := by
      simp [S1, Locals.upd, Locals.upd_same]
    have h := exs_set_flag S1 m ro 1 CNat1 _ hcond1 r1 h1 hr1lt (by decide) hr1lt2
    simpa [S2, r2, Locals.upd_upd] using h
  -- set 2 = 0 before loop0
  have hset2a : ExS Gen.prog ⟨S2, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨S2z, m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- loop 0: base_color_factor
  have hr2lt4 : r2 < 4 := by
    unfold r2 r1; cases CNat0 <;> cases CNat1 <;> simp
  have hloop0 : ExS Gen.prog ⟨S2z, m, ro⟩ (factorLoopStmt 3 0 4) .normal
      ⟨L3, m, ro⟩ := by
    have h3 : S2z 3 = some (.ptr mp (q + 88)) := by
      simp [S2z, S2, S1, I3, I1, Locals.upd]
    have h1 : S2z 1 = some (.int IntTy.u32 (r2 + (if false then 4 else 0))) := by
      simp [S2z, S2, S1, Locals.upd, r1]
    have h2 : S2z 2 = some (.int IntTy.u32 0) := by
      simp [S2z, Locals.upd]
    have hb : (q + 88) + 0 + 8 * bc.length ≤ blk.length := by
      have : bc.length = 4 := hbcf_len
      omega
    have he : ∀ j (hj : j < bc.length),
        List.take 8 (List.drop (q + 88 + 0 + 8 * j) blk) = encodeLE 8 (bc[j]'hj).bits.toNat := by
      intro j hj
      have h':= hbcf j (by simpa [bc] using hj)
      have hq : (q + 88) + 0 + 8 * j = q + (88 + 8 * j) := by omega
      rw [hq]
      simpa [bc] using h'
    have h := factorLoop_exs S2z m ro mp blk 3 0 (q + 88) bc 4 r2 false h3 hm hb he
      (by simpa [bc] using hbcf_len) (by decide) (by decide) (by decide) h1 h2 hr2lt4
    simpa [L3, r3, bc, f, bcBad, Bool.false_or] using h
  -- set 2 = 0 before loop1
  have hset2b : ExS Gen.prog ⟨L3, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨L3z, m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  -- loop 1: emissive_factor
  have hloop1 : ExS Gen.prog ⟨L3z, m, ro⟩ (factorLoopStmt 0 16 3) .normal
      ⟨L5, m, ro⟩ := by
    have h0' : L3z 0 = some (.ptr mp q) := by
      simp [L3z, L3, S2z, S2, S1, I3, I1, Locals.upd, h0]
    have h1 : L3z 1 = some (.int IntTy.u32 (r2 + (if bcBad then 4 else 0))) := by
      simp [L3z, L3, S2z, Locals.upd, r3]
    have h2 : L3z 2 = some (.int IntTy.u32 0) := by
      simp [L3z, Locals.upd]
    have hb : q + 16 + 8 * em.length ≤ blk.length := by
      have : em.length = 3 := hemi_len
      omega
    have he : ∀ j (hj : j < em.length),
        List.take 8 (List.drop (q + 16 + 8 * j) blk) = encodeLE 8 (em[j]'hj).bits.toNat := by
      intro j hj
      have h':= hemi j (by simpa [em] using hj)
      have hq : q + 16 + 8 * j = q + (16 + 8 * j) := by omega
      rw [hq]
      simpa [em] using h'
    have h := factorLoop_exs L3z m ro mp blk 0 16 q em 3 r2 bcBad h0' hm hb he
      (by simpa [em] using hemi_len) (by decide) (by decide) (by decide) h1 h2 hr2lt4
    simpa [L5, r4, em, f, bcBad, emBad] using h
  -- flag 2: scalar factors
  have hL5_3 : L5 3 = some (.ptr mp (q + 88)) := by
    simp [L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd]
  have hL5_0 : L5 0 = some (.ptr mp q) := by
    simp [L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd, h0]
  have hmetload : EvE Gen.prog ⟨L5, m, ro⟩
      (.load .f64 (.field (.var 3) 112)) (.f64 mat.pbr.metallicFactor.bits.toNat) :=
    varLoadF64 L5 m ro 3 mp (q + 88) blk hL5_3 hm 112 (by omega)
      mat.pbr.metallicFactor.bits.toNat
      (by simpa using mat.pbr.metallicFactor.bits.toNat_lt) hmet
  have hmetcall : EvE Gen.prog ⟨L5, m, ro⟩
      (.call 27 [(.load .f64 (.field (.var 3) 112))])
      (boolVal (F64.unitInterval mat.pbr.metallicFactor)) :=
    evCallUnitInterval L5 m ro _ mat.pbr.metallicFactor hmetload
  have hmetne : EvE Gen.prog ⟨L5, m, ro⟩
      (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 112))]))
      (boolVal (!(F64.unitInterval mat.pbr.metallicFactor))) :=
    evLnotBool L5 m ro _ _ hmetcall
  have hrghload : EvE Gen.prog ⟨L5, m, ro⟩
      (.load .f64 (.field (.var 3) 120)) (.f64 mat.pbr.roughnessFactor.bits.toNat) :=
    varLoadF64 L5 m ro 3 mp (q + 88) blk hL5_3 hm 120 (by omega)
      mat.pbr.roughnessFactor.bits.toNat
      (by simpa using mat.pbr.roughnessFactor.bits.toNat_lt) hrgh
  have hrghcall : EvE Gen.prog ⟨L5, m, ro⟩
      (.call 27 [(.load .f64 (.field (.var 3) 120))])
      (boolVal (F64.unitInterval mat.pbr.roughnessFactor)) :=
    evCallUnitInterval L5 m ro _ mat.pbr.roughnessFactor hrghload
  have hrghne : EvE Gen.prog ⟨L5, m, ro⟩
      (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 120))]))
      (boolVal (!(F64.unitInterval mat.pbr.roughnessFactor))) :=
    evLnotBool L5 m ro _ _ hrghcall
  have hoccload : EvE Gen.prog ⟨L5, m, ro⟩
      (.load .f64 (.field (.field (.var 0) 456) 8))
      (.f64 mat.occlusionTexture.strength.bits.toNat) :=
    varLoadF64At2 L5 m ro 0 mp q 456 8 blk hL5_0 hm (by omega)
      mat.occlusionTexture.strength.bits.toNat
      (by simpa using mat.occlusionTexture.strength.bits.toNat_lt) hocc
  have hocccall : EvE Gen.prog ⟨L5, m, ro⟩
      (.call 27 [(.load .f64 (.field (.field (.var 0) 456) 8))])
      (boolVal (F64.unitInterval mat.occlusionTexture.strength)) :=
    evCallUnitInterval L5 m ro _ mat.occlusionTexture.strength hoccload
  have hoccne : EvE Gen.prog ⟨L5, m, ro⟩
      (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.field (.var 0) 456) 8))]))
      (boolVal (!(F64.unitInterval mat.occlusionTexture.strength))) :=
    evLnotBool L5 m ro _ _ hocccall
  have hcondS : EvE Gen.prog ⟨L5, m, ro⟩
      (.lor (.lor
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 112))]))
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 120))])))
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.field (.var 0) 456) 8))])))
      (boolVal CNatS) :=
    evLorBool L5 m ro _ _ _ _ (evLorBool L5 m ro _ _ _ _ hmetne hrghne) hoccne
  have hstep2 : ExS Gen.prog ⟨L5, m, ro⟩
      (.ite (.lor (.lor
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 112))]))
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.var 3) 120))])))
        (.un .lnot IntTy.i32 (.call 27 [(.load .f64 (.field (.field (.var 0) 456) 8))])))
        (flagStmt 2) .skip)
      .normal ⟨S6, m, ro⟩ := by
    have h1 : L5 1 = some (.int IntTy.u32
        (r2 + (if (bcBad || emBad) then 2 ^ 2 else 0))) := by
      simp [L5, Locals.upd, Locals.upd_same, r4]
    have h := exs_set_flag_or L5 m ro 2 r2 (bcBad || emBad) CNatS _ hcondS h1
      hr2lt4 (by decide)
    simpa [S6, r5, Locals.upd_upd] using h
  -- flag 3: negative tex_coord
  have htc1 : EvE Gen.prog ⟨S6, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 32) 4))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (mat.pbr.baseColorTexture.texCoord < 0))) := by
    have h3 : S6 3 = some (.ptr mp (q + 88)) := by
      simp [S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd]
    have hl : EvE Gen.prog ⟨S6, m, ro⟩
        (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 32) 4))
        (.int IntTy.i32 (GlTF.wrap32 mat.pbr.baseColorTexture.texCoord)) :=
      varLoadAt2 S6 m ro 3 mp (q + 88) 32 4 blk h3 hm IntTy.i32 4 (by rfl) (by omega)
        (GlTF.wrap32 mat.pbr.baseColorTexture.texCoord)
        (by simpa using w32 mat.pbr.baseColorTexture.texCoord) (by simpa using htbc)
    have h := EvE.bin hl (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mat.pbr.baseColorTexture.texCoord) 0
        (w32 _) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mat.pbr.baseColorTexture.texCoord)
    rw [hv] at h
    exact h
  have htc2 : EvE Gen.prog ⟨S6, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 128) 4))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (mat.pbr.metallicRoughnessTexture.texCoord < 0))) := by
    have h3 : S6 3 = some (.ptr mp (q + 88)) := by
      simp [S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd]
    have hl : EvE Gen.prog ⟨S6, m, ro⟩
        (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 128) 4))
        (.int IntTy.i32 (GlTF.wrap32 mat.pbr.metallicRoughnessTexture.texCoord)) :=
      varLoadAt2 S6 m ro 3 mp (q + 88) 128 4 blk h3 hm IntTy.i32 4 (by rfl) (by omega)
        (GlTF.wrap32 mat.pbr.metallicRoughnessTexture.texCoord)
        (by simpa using w32 mat.pbr.metallicRoughnessTexture.texCoord) (by simpa using htmr)
    have h := EvE.bin hl (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mat.pbr.metallicRoughnessTexture.texCoord) 0
        (w32 _) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mat.pbr.metallicRoughnessTexture.texCoord)
    rw [hv] at h
    exact h
  have htc3 : EvE Gen.prog ⟨S6, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 368) 4))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (mat.normalTexture.texCoord < 0))) := by
    have h0' : S6 0 = some (.ptr mp q) := by
      simp [S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd, h0]
    have hl : EvE Gen.prog ⟨S6, m, ro⟩
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 368) 4))
        (.int IntTy.i32 (GlTF.wrap32 mat.normalTexture.texCoord)) :=
      varLoadAt2 S6 m ro 0 mp q 368 4 blk h0' hm IntTy.i32 4 (by rfl) (by omega)
        (GlTF.wrap32 mat.normalTexture.texCoord)
        (by simpa using w32 mat.normalTexture.texCoord) (by simpa using htn)
    have h := EvE.bin hl (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mat.normalTexture.texCoord) 0
        (w32 _) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mat.normalTexture.texCoord)
    rw [hv] at h
    exact h
  have htc4 : EvE Gen.prog ⟨S6, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 456) 4))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (mat.occlusionTexture.texCoord < 0))) := by
    have h0' : S6 0 = some (.ptr mp q) := by
      simp [S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd, h0]
    have hl : EvE Gen.prog ⟨S6, m, ro⟩
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 456) 4))
        (.int IntTy.i32 (GlTF.wrap32 mat.occlusionTexture.texCoord)) :=
      varLoadAt2 S6 m ro 0 mp q 456 4 blk h0' hm IntTy.i32 4 (by rfl) (by omega)
        (GlTF.wrap32 mat.occlusionTexture.texCoord)
        (by simpa using w32 mat.occlusionTexture.texCoord) (by simpa using hto)
    have h := EvE.bin hl (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mat.occlusionTexture.texCoord) 0
        (w32 _) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mat.occlusionTexture.texCoord)
    rw [hv] at h
    exact h
  have htc5 : EvE Gen.prog ⟨S6, m, ro⟩
      (.bin .lt (some IntTy.i32)
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 544) 4))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (mat.emissiveTexture.texCoord < 0))) := by
    have h0' : S6 0 = some (.ptr mp q) := by
      simp [S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd, h0]
    have hl : EvE Gen.prog ⟨S6, m, ro⟩
        (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 544) 4))
        (.int IntTy.i32 (GlTF.wrap32 mat.emissiveTexture.texCoord)) :=
      varLoadAt2 S6 m ro 0 mp q 544 4 blk h0' hm IntTy.i32 4 (by rfl) (by omega)
        (GlTF.wrap32 mat.emissiveTexture.texCoord)
        (by simpa using w32 mat.emissiveTexture.texCoord) (by simpa using hte)
    have h := EvE.bin hl (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mat.emissiveTexture.texCoord) 0
        (w32 _) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mat.emissiveTexture.texCoord)
    rw [hv] at h
    exact h
  have hcond3 : EvE Gen.prog ⟨S6, m, ro⟩
      (.lor (.lor (.lor (.lor
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 32) 4))
          (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 128) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 368) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 456) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 544) 4))
          (.const (.int IntTy.i32 0))))
      (boolVal CNat3) :=
    evLorBool S6 m ro _ _ _ _
      (evLorBool S6 m ro _ _ _ _
        (evLorBool S6 m ro _ _ _ _
          (evLorBool S6 m ro _ _ _ _ htc1 htc2) htc3) htc4) htc5
  have hstep3 : ExS Gen.prog ⟨S6, m, ro⟩
      (.ite (.lor (.lor (.lor (.lor
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 32) 4))
          (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 3) 128) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 368) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 456) 4))
          (.const (.int IntTy.i32 0))))
        (.bin .lt (some IntTy.i32)
          (.load (Ty.int IntTy.i32) (.field (.field (.var 0) 544) 4))
          (.const (.int IntTy.i32 0)))) (flagStmt 3) .skip)
      .normal ⟨S7, m, ro⟩ := by
    have h1 : S6 1 = some (.int IntTy.u32 r5) := by
      simp [S6, Locals.upd, Locals.upd_same]
    have hr5lt8 : r5 < 2 ^ 3 := by
      unfold r5
      cases h : ((bcBad || emBad) || CNatS) <;> simp [h] <;> omega
    have hr5lt : r5 < 4294967296 := by omega
    have h := exs_set_flag S6 m ro 3 CNat3 _ hcond3 r5 h1 hr5lt (by decide) hr5lt8
    simpa [S7, r6, Locals.upd_upd] using h
  -- return
  have hv6 : r6 = (Validate.materialMask mat).toNat := by
    have h1 : 2 ^ 0 = (1 : Nat) := rfl
    have h2 : 2 ^ 1 = (2 : Nat) := rfl
    have h4 : 2 ^ 2 = (4 : Nat) := rfl
    have h8 : 2 ^ 3 = (8 : Nat) := rfl
    simp only [r6, r5, r4, r3, r2, r1, h1, h2, h4, h8]
    rw [hspecval]
    unfold CNat2
    simp only [Nat.zero_add, Bool.or_assoc]
  have hret : ExS Gen.prog ⟨S7, m, ro⟩
      (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 r6)))
      ⟨S7, m, ro⟩ :=
    ExS.ret (EvE.var (p := Gen.prog) (s := ⟨S7, m, ro⟩) (i := 1)
      (show S7 1 = some (.int IntTy.u32 r6) from Locals.upd_same _ _ _))
  have hbody := ExS.seq hset1 <| ExS.seq hset3 <| ExS.seq hstep0 <| ExS.seq hstep1 <|
    ExS.seq (ExS.seq hset2a hloop0) <| ExS.seq (ExS.seq hset2b hloop1) <|
    ExS.seq hstep2 <| ExS.seq hstep3 hret
  rw [hv6] at hbody
  have hstate : ((loc.upd 1 (.int IntTy.u32 (Validate.materialMask mat).toNat)).upd 2
      (.int IntTy.u32 3)).upd 3 (.ptr mp (q + 88)) = S7 := by
    funext j
    simp only [S7, S6, L5, L3z, L3, S2z, S2, S1, I3, I1, Locals.upd]
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;>
      simp [h1, h2, h3, hv6]
  rw [← hstate] at hbody
  simpa [Gen.tg3__spec_material_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32, IntTy.u64,
    Gen.tg3__spec_material_mask_loop0, Gen.tg3__spec_material_mask_loop1, factorLoopStmt]
    using hbody


theorem list_isEmpty_eq_decide {α : Type} (l : List α) :
    l.isEmpty = decide (l.length = 0) := by
  cases l <;> rfl

theorem mode_ne_m1_iff (m : Int32) :
    (IntTy.toInt IntTy.i32 (GlTF.wrap32 m) ≠ IntTy.toInt IntTy.i32 4294967295) ↔
      (m ≠ -1) := by
  have heq : (IntTy.toInt IntTy.i32 (GlTF.wrap32 m) = IntTy.toInt IntTy.i32 4294967295)
      ↔ (m = (-1 : Int32)) := by
    rw [toInt_i32_inj (w32 m) (by decide), wrap32_eq_iff m 4294967295 (by decide)]
    have hneg : Int32.ofNat 4294967295 = (-1 : Int32) := by decide
    rw [hneg]
  exact not_congr heq

theorem mode_gt6_iff (m : Int32) :
    (IntTy.toInt IntTy.i32 (GlTF.wrap32 m) > IntTy.toInt IntTy.i32 6) ↔ (m > 6) := by
  rw [toInt_i32_wrap32', toInt_lit 6 (by decide)]
  have h6 : ((6 : Int32).toInt) = ((6 : Nat) : Int) := by decide
  rw [← h6]
  exact (int32_gt_iff_toInt m 6).symm

theorem meshMask_toNat (me : Mesh) :
    (Validate.meshMask me).toNat =
      (if decide (me.primitives.length = 0) then (1 : Nat) else 0)
      + (if (me.primitives.any (fun p => Validate.badMode p.mode)) then 2 else 0) := by
  rw [Validate.meshMask, mask2_toNat]
  have e0 : me.primitives.isEmpty = decide (me.primitives.length = 0) :=
    list_isEmpty_eq_decide _
  rw [e0]

theorem evLoadPtrAt (loc : Locals) (m : Mem) (ro : Bool) (i bf base o : Nat) (blk : Block) (pb : Loc)
    (hp : loc i = some (.ptr bf base)) (hm : m bf = some blk)
    (hq : base + o + 8 ≤ blk.length)
    (hpb : pb.Ok)
    (he : List.take 8 (List.drop (base + o) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var i) o)) (.ptr pb.b pb.o) := by
  have hf := evFieldPtr' loc m ro i bf base blk hp hm o (by omega)
  have hpval : ptrPack (.ptr pb.b pb.o) < 256 ^ 8 := Loc.pack_lt hpb
  have hload : load m .ptr (.ptr bf (base + o)) = .ok (.ptr pb.b pb.o) := by
    have h := load_ptr_of_block m bf blk (base + o) (ptrPack (.ptr pb.b pb.o)) hm (by omega) hpval he
    rw [ptrUnpack_pack pb.b pb.o hpb.1 (by have := hpb.2; omega)] at h
    exact h
  exact EvE.load hf hload

theorem evLoadModeAt (loc : Locals) (m : Mem) (ro : Bool) (j : Nat)
    (mp q : Nat) (blk pblk : Block) (pb : Loc) (mode : Nat)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 32 ≤ blk.length)
    (hprim : List.take 8 (List.drop (q + 16) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hpb : pb.Ok) (hmpb : m pb.b = some pblk)
    (hj : loc 2 = some (.int IntTy.u32 j))
    (hlen : pb.o + j * 120 + 20 + 4 ≤ pblk.length)
    (hmode : mode < 4294967296)
    (he : List.take 4 (List.drop (pb.o + j * 120 + 20) pblk) = encodeLE 4 mode) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.i32)
        (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20))
      (.int IntTy.i32 mode) := by
  have hptr := evLoadPtrAt loc m ro 0 mp q 16 blk pb h0 hm (by omega) hpb
    (by simpa using hprim)
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) (.ptr pb.b (pb.o + j * 120)) := by
    refine EvE.index hptr (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hj) ?_
    have hle : pb.o + j * 120 ≤ pblk.length := by omega
    simp [ptrAddN, hmpb, hle, IntTy.u32]
  have hfld : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)
      (.ptr pb.b (pb.o + j * 120 + 20)) := by
    refine EvE.field hidx ?_
    simp [ptrAddN, hmpb, show pb.o + j * 120 + 20 ≤ pblk.length by omega]
  refine EvE.load hfld ?_
  simp [load, readBytes, decodeLE_encodeLE, IntTy.toInt, IntTy.bytes, IntTy.i32, Ty.size,
    Nat.mod_eq_of_lt, hmpb, show pb.o + j * 120 + 20 + 4 ≤ pblk.length by omega,
    hmode, Nat.mod_eq_of_lt hmode, he]

theorem take_length_eq_gen {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | x :: xs => by
      rw [List.length_cons, List.take_succ_cons]
      exact congrArg (x :: ·) (take_length_eq_gen xs)

theorem decide_ne_eq_bne_gen {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    decide (a ≠ b) = (a != b) := by
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

theorem evBadModeCond (loc : Locals) (m : Mem) (ro : Bool) (mode : Int32)
    (h3 : loc 3 = some (.int IntTy.i32 (GlTF.wrap32 mode))) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.land
        (.bin .ne (some IntTy.i32) (.var 3)
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.lor
          (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
          (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
      (boolVal (Validate.badMode mode)) := by
  have hvar : EvE Gen.prog ⟨loc, m, ro⟩ (.var 3) (.int IntTy.i32 (GlTF.wrap32 mode)) :=
    EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 3) h3
  have hnegm1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))) (.int IntTy.i32 4294967295) :=
    EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
  have hne : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.i32) (.var 3)
        (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (boolVal (mode != -1)) := by
    have h := EvE.bin hvar hnegm1
      (evalBin_ne_i32_gen (GlTF.wrap32 mode) 4294967295 (w32 mode) (by decide))
    have h1 := boolVal_decide_congr (mode_ne_m1_iff mode)
    rw [show decide (mode ≠ (-1 : Int32)) = (mode != (-1 : Int32)) from
      decide_ne_eq_bne_gen _ _] at h1
    rw [← h1]
    exact h
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
      (boolVal (decide (mode < 0))) := by
    have h := EvE.bin hvar (EvE.const (.int IntTy.i32 0))
      (evalBin_lt_i32_toInt (GlTF.wrap32 mode) 0 (w32 mode) (by decide))
    have hv := boolVal_decide_congr (texCoord_neg_iff mode)
    rw [hv] at h
    exact h
  have hgt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))
      (boolVal (decide (mode > 6))) := by
    have h := EvE.bin hvar (EvE.const (.int IntTy.i32 6))
      (evalBin_gt_i32_toInt (GlTF.wrap32 mode) 6 (w32 mode) (by decide))
    have hv := boolVal_decide_congr (mode_gt6_iff mode)
    rw [hv] at h
    exact h
  have hlr := evLorBool loc m ro _ _ _ _ hlt hgt
  have h := evLandBool loc m ro _ _ _ _ hne hlr
  show EvE Gen.prog ⟨loc, m, ro⟩ _ (boolVal (Validate.badMode mode))
  simpa [Validate.badMode] using h

def meshLoopStmt : Stmt :=
  .loop
    (.ite (.bin .lt (some IntTy.u32) (.var 2)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 24)))
      (.seq
        (.set 3 (.load (Ty.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)))
        (.ite (.land
            (.bin .ne (some IntTy.i32) (.var 3)
              (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
            (.lor
              (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
              (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
          (flagStmt 1) .skip))
      .brk)
    (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
      (.const (.int IntTy.u32 1)))))

theorem meshLoop_exs (m : Mem) (mp : Nat) (q : Nat) (ro : Bool) (blk pblk : Block) (pb : Loc)
    (prims : List Primitive) (r0 : Nat) (b0 : Bool)
    (hm : m mp = some blk) (hblk : q + 32 ≤ blk.length)
    (hprim : 0 < prims.length → List.take 8 (List.drop (q + 16) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hpb : pb.Ok) (hmpb : m pb.b = some pblk)
    (hcount : List.take 4 (List.drop (q + 24) blk) = encodeLE 4 prims.length)
    (hprims : ∀ j (hj : j < prims.length),
       pb.o + j * 120 + 20 + 4 ≤ pblk.length ∧
       List.take 4 (List.drop (pb.o + j * 120 + 20) pblk) =
         encodeLE 4 (GlTF.wrap32 (prims[j]'hj).mode))
    (hlen_lt : prims.length < 4294967296)
    (hr0 : r0 < 2) :
    ∀ (k : Nat) (loc : Locals), k ≤ prims.length →
      loc 0 = some (.ptr mp q) →
      loc 1 = some (.int IntTy.u32
        (r0 + (if (b0 || (prims.take k).any (fun p => Validate.badMode p.mode)) then 2 else 0))) →
      loc 2 = some (.int IntTy.u32 k) →
      ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ meshLoopStmt .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧
        s'.locals 1 = some (.int IntTy.u32
          (r0 + (if (b0 || prims.any (fun p => Validate.badMode p.mode)) then 2 else 0))) := by
  have aux : ∀ (n : Nat) (k : Nat) (loc : Locals),
      prims.length - k ≤ n → k ≤ prims.length →
      loc 0 = some (.ptr mp q) →
      loc 1 = some (.int IntTy.u32
        (r0 + (if (b0 || (prims.take k).any (fun p => Validate.badMode p.mode)) then 2 else 0))) →
      loc 2 = some (.int IntTy.u32 k) →
      ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ meshLoopStmt .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧
        s'.locals 1 = some (.int IntTy.u32
          (r0 + (if (b0 || prims.any (fun p => Validate.badMode p.mode)) then 2 else 0))) := by
    intro n
    induction n with
    | zero =>
      intro k loc hd hk hloc0 hloc1 hloc2
      have hklen : k = prims.length := by omega
      have hklt32 : k < 4294967296 := by omega
      have hload : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
          (.int IntTy.u32 prims.length) :=
        varLoad loc m ro 0 mp q blk hloc0 hm 24 IntTy.u32 4 (by rfl) (by omega)
          prims.length hlen_lt hcount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .lt (some IntTy.u32) (.var 2)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 24)))
          (boolVal (k < prims.length)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
          hload (evalBin_lt_u32 k prims.length hklt32 hlen_lt)
      have hnot : ¬ (k < prims.length) := by omega
      have htr : truthy (boolVal (k < prims.length)) = .ok false := by
        have hdf : decide (k < prims.length) = false := decide_eq_false_iff_not.mpr hnot
        show truthy (boolVal (decide (k < prims.length))) = .ok false
        rw [hdf]; rfl
      have hbody := ExS.ite (bc := false) hcond htr
        (a := (.seq
          (.set 3 (.load (Ty.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)))
          (.ite (.land
              (.bin .ne (some IntTy.i32) (.var 3)
                (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
              (.lor
                (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
                (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
            (flagStmt 1) .skip)))
        (b := .brk) ExS.brk
      have hloop := ExS.loop_brk
        (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
      have h1f : loc 1 = some (.int IntTy.u32
          (r0 + (if (b0 || prims.any (fun p => Validate.badMode p.mode)) then 2 else 0))) := by
        have ht : (prims.take k).any (fun p => Validate.badMode p.mode) =
            prims.any (fun p => Validate.badMode p.mode) := by
          rw [hklen, take_length_eq_gen]
        rw [ht] at hloc1
        exact hloc1
      exact ⟨⟨loc, m, ro⟩, hloop, rfl, rfl, h1f⟩
    | succ n ih =>
      intro k loc hd hk hloc0 hloc1 hloc2
      by_cases hklen : k = prims.length
      · have hklt32 : k < 4294967296 := by omega
        have hload : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
            (.int IntTy.u32 prims.length) :=
          varLoad loc m ro 0 mp q blk hloc0 hm 24 IntTy.u32 4 (by rfl) (by omega)
            prims.length hlen_lt hcount
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .lt (some IntTy.u32) (.var 2)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 24)))
            (boolVal (k < prims.length)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
            hload (evalBin_lt_u32 k prims.length hklt32 hlen_lt)
        have hnot : ¬ (k < prims.length) := by omega
        have htr : truthy (boolVal (k < prims.length)) = .ok false := by
          have hdf : decide (k < prims.length) = false := decide_eq_false_iff_not.mpr hnot
          show truthy (boolVal (decide (k < prims.length))) = .ok false
          rw [hdf]; rfl
        have hbody := ExS.ite (bc := false) hcond htr
          (a := (.seq
            (.set 3 (.load (Ty.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)))
            (.ite (.land
                (.bin .ne (some IntTy.i32) (.var 3)
                  (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
                (.lor
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
                  (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
              (flagStmt 1) .skip)))
          (b := .brk) ExS.brk
        have hloop := ExS.loop_brk
          (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
            (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
        have h1f : loc 1 = some (.int IntTy.u32
            (r0 + (if (b0 || prims.any (fun p => Validate.badMode p.mode)) then 2 else 0))) := by
          have ht : (prims.take k).any (fun p => Validate.badMode p.mode) =
              prims.any (fun p => Validate.badMode p.mode) := by
            rw [hklen, take_length_eq_gen]
          rw [ht] at hloc1
          exact hloc1
        exact ⟨⟨loc, m, ro⟩, hloop, rfl, rfl, h1f⟩
      · have hklt : k < prims.length := by omega
        have hklt32 : k < 4294967296 := by omega
        have hk1lt : k + 1 < 4294967296 := by omega
        have hload : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
            (.int IntTy.u32 prims.length) :=
          varLoad loc m ro 0 mp q blk hloc0 hm 24 IntTy.u32 4 (by rfl) (by omega)
            prims.length hlen_lt hcount
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .lt (some IntTy.u32) (.var 2)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 24)))
            (boolVal (k < prims.length)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
            hload (evalBin_lt_u32 k prims.length hklt32 hlen_lt)
        have htr : truthy (boolVal (k < prims.length)) = .ok true := by
          have hdt : decide (k < prims.length) = true := decide_eq_true_eq.mpr hklt
          show truthy (boolVal (decide (k < prims.length))) = .ok true
          rw [hdt]; rfl
        let mode : Int32 := (prims[k]'hklt).mode
        have hmode := hprims k hklt
        have hloadmode : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (Ty.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20))
            (.int IntTy.i32 (GlTF.wrap32 mode)) :=
          evLoadModeAt loc m ro k mp q blk pblk pb (GlTF.wrap32 mode) hloc0 hm hblk
            (hprim (by omega)) hpb hmpb hloc2 hmode.1 (w32 mode) hmode.2
        let loc3 : Locals := loc.upd 3 (.int IntTy.i32 (GlTF.wrap32 mode))
        have hset3 : ExS Gen.prog ⟨loc, m, ro⟩
            (.set 3 (.load (Ty.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)))
            .normal ⟨loc3, m, ro⟩ :=
          ExS.set (i := 3) hloadmode
        have h3loc : loc3 3 = some (.int IntTy.i32 (GlTF.wrap32 mode)) :=
          Locals.upd_same loc 3 _
        have hcondMode := evBadModeCond loc3 m ro mode h3loc
        let bad : Bool := b0 || (prims.take k).any (fun p => Validate.badMode p.mode)
        have h1loc3 : loc3 1 = some (.int IntTy.u32 (r0 + (if bad then 2 ^ 1 else 0))) := by
          have hget : loc3 1 = loc 1 := by
            show (loc.upd 3 (.int IntTy.i32 (GlTF.wrap32 mode))) 1 = loc 1
            simp [Locals.upd]
          rw [hget]
          show loc 1 = some (.int IntTy.u32 (r0 + (if bad then 2 else 0)))
          exact hloc1
        have hsetinner := exs_set_flag_or loc3 m ro 1 r0 bad
          (Validate.badMode mode) _ hcondMode h1loc3 hr0 (by decide)
        let rnew : Nat := r0 + (if (bad || Validate.badMode mode) then 2 ^ 1 else 0)
        let loc4 : Locals := loc3.upd 1 (.int IntTy.u32 rnew)
        have hsetinner' : ExS Gen.prog ⟨loc3, m, ro⟩
            (.ite (.land
                (.bin .ne (some IntTy.i32) (.var 3)
                  (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
                (.lor
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
                  (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
              (flagStmt 1) .skip)
            .normal ⟨loc4, m, ro⟩ := hsetinner
        have hbody := ExS.ite (bc := true) hcond htr
          (a := (.seq
            (.set 3 (.load (Ty.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 120) 20)))
            (.ite (.land
                (.bin .ne (some IntTy.i32) (.var 3)
                  (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
                (.lor
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
                  (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 6)))))
              (flagStmt 1) .skip)))
          (b := .brk) (ExS.seq hset3 hsetinner')
        have hloc4_2 : loc4 2 = some (.int IntTy.u32 k) := by
          show (loc3.upd 1 (.int IntTy.u32 rnew)) 2 = _
          have h32 : loc3 2 = some (.int IntTy.u32 k) := by
            show (loc.upd 3 (.int IntTy.i32 (GlTF.wrap32 mode))) 2 = _
            simp [Locals.upd, hloc2]
          simp [Locals.upd, h32]
        have hstep := factorStep_exs loc4 m ro k hloc4_2 hk1lt
        let loc5 : Locals := loc4.upd 2 (.int IntTy.u32 (k + 1))
        have hdiff : prims.length - (k + 1) ≤ n := by omega
        have hloc5_0 : loc5 0 = some (.ptr mp q) := by
          show ((loc.upd 3 (.int IntTy.i32 (GlTF.wrap32 mode))).upd 1
            (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1)) 0 = _
          simp [Locals.upd, hloc0]
        have hany_succ : (prims.take (k + 1)).any (fun p => Validate.badMode p.mode) =
            ((prims.take k).any (fun p => Validate.badMode p.mode) ||
              Validate.badMode mode) := by
          rw [any_take_succ prims k hklt (fun p => Validate.badMode p.mode)]
        have hbool : (bad || Validate.badMode mode) =
            (b0 || (prims.take (k + 1)).any (fun p => Validate.badMode p.mode)) := by
          show ((b0 || (prims.take k).any (fun p => Validate.badMode p.mode)) ||
            Validate.badMode mode) = _
          rw [hany_succ]
          cases b0 <;> cases (prims.take k).any (fun p => Validate.badMode p.mode) <;>
            cases (Validate.badMode mode) <;> rfl
        have hloc5_1 : loc5 1 = some (.int IntTy.u32
            (r0 + (if (b0 || (prims.take (k + 1)).any
              (fun p => Validate.badMode p.mode)) then 2 else 0))) := by
          have hget : loc5 1 = some (.int IntTy.u32 rnew) := by
            show (((loc.upd 3 (.int IntTy.i32 (GlTF.wrap32 mode))).upd 1
              (.int IntTy.u32 rnew)).upd 2 (.int IntTy.u32 (k + 1))) 1 = _
            simp [Locals.upd]
          have hrnew_eq : rnew = r0 + (if (b0 || (prims.take (k + 1)).any
              (fun p => Validate.badMode p.mode)) then 2 else 0) := by
            show r0 + (if (bad || Validate.badMode mode) then 2 ^ 1 else 0) = _
            rw [hbool]
          rw [hget, hrnew_eq]
        have hloc5_2 : loc5 2 = some (.int IntTy.u32 (k + 1)) := by
          show (loc4.upd 2 (.int IntTy.u32 (k + 1))) 2 = _
          simp [Locals.upd]
        obtain ⟨s', hrec, hmem', hro', h1'⟩ :=
          ih (k + 1) loc5 hdiff (by omega) hloc5_0 hloc5_1 hloc5_2
        have hloop := ExS.loop_next hbody (Or.inl rfl) hstep hrec
        exact ⟨s', hloop, hmem', hro', h1'⟩
  intro k loc hk hloc0 hloc1 hloc2
  exact aux (prims.length - k) k loc (by omega) hk hloc0 hloc1 hloc2


theorem mesh_mask_correct (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool) (blk pblk : Block)
    (me : Mesh) (pb : Loc)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 32 ≤ blk.length)
    (hprim : 0 < me.primitives.length → List.take 8 (List.drop (q + 16) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hpb : pb.Ok) (hmpb : m pb.b = some pblk)
    (hcount : List.take 4 (List.drop (q + 24) blk) = encodeLE 4 me.primitives.length)
    (hlen_lt : me.primitives.length < 4294967296)
    (hprims : ∀ j (hj : j < me.primitives.length),
       pb.o + j * 120 + 20 + 4 ≤ pblk.length ∧
       List.take 4 (List.drop (pb.o + j * 120 + 20) pblk) =
         encodeLE 4 (GlTF.wrap32 (me.primitives[j]'hj).mode)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_mesh_mask.body
      (.ret (some (.int IntTy.u32 (Validate.meshMask me).toNat))) s' ∧
      s'.mem = m ∧ s'.ro = ro ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.meshMask me).toNat) := by
  let prims := me.primitives
  let CNat0 : Bool := decide (prims.length = 0)
  let CNat1 : Bool := prims.any (fun p => Validate.badMode p.mode)
  have hlen_lt' : prims.length < 4294967296 := by simpa [prims] using hlen_lt
  have hspecval : (Validate.meshMask me).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0) := by
    have h := meshMask_toNat me
    show (Validate.meshMask me).toNat = (if CNat0 then 1 else 0) + (if CNat1 then 2 else 0)
    rw [h]
  let I1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  let r1 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  let S1 : Locals := I1.upd 1 (.int IntTy.u32 r1)
  let S2 : Locals := S1.upd 2 (.int IntTy.u32 0)
  have hset1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨I1, m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hI1_0 : I1 0 = some (.ptr mp q) := by simp [I1, Locals.upd, h0]
  have hloadcnt : EvE Gen.prog ⟨I1, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
      (.int IntTy.u32 prims.length) :=
    varLoad I1 m ro 0 mp q blk hI1_0 hm 24 IntTy.u32 4 (by rfl) (by omega)
      prims.length hlen_lt' (by simpa [prims] using hcount)
  have hcond0 : EvE Gen.prog ⟨I1, m, ro⟩
      (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
        (.const (.int IntTy.u32 0)))
      (boolVal CNat0) :=
    EvE.bin hloadcnt (EvE.const (.int IntTy.u32 0))
      (evalBin_eq_u32 prims.length 0 hlen_lt' (by decide))
  have hstep0 : ExS Gen.prog ⟨I1, m, ro⟩
      (.ite (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
        (.const (.int IntTy.u32 0))) (flagStmt 0) .skip)
      .normal ⟨S1, m, ro⟩ := by
    have h1 : I1 1 = some (.int IntTy.u32 0) := Locals.upd_same loc 1 _
    have h := exs_set_flag I1 m ro 0 CNat0 _ hcond0 0 h1 (by decide) (by decide)
      (by decide)
    simpa [S1, r1, Locals.upd_upd] using h
  have hset2 : ExS Gen.prog ⟨S1, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨S2, m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hr1lt2 : r1 < 2 := by unfold r1; cases CNat0 <;> simp
  have hS2_0 : S2 0 = some (.ptr mp q) := by
    simp [S2, S1, I1, Locals.upd, h0]
  have hS2_1 : S2 1 = some (.int IntTy.u32
      (r1 + (if (false || (prims.take 0).any (fun p => Validate.badMode p.mode))
        then 2 else 0))) := by
    show (S1.upd 2 (.int IntTy.u32 0)) 1 = _
    rw [show (S1.upd 2 (.int IntTy.u32 0)) 1 = S1 1 from by simp [Locals.upd]]
    show S1 1 = some (.int IntTy.u32 r1)
    exact Locals.upd_same I1 1 _
  have hS2_2 : S2 2 = some (.int IntTy.u32 0) := Locals.upd_same S1 2 _
  have hloop := meshLoop_exs m mp q ro blk pblk pb prims r1 false hm hblk hprim hpb hmpb
    (by simpa [prims] using hcount)
    (by intro j hj; exact hprims j (by simpa [prims] using hj))
    hlen_lt' hr1lt2 0 S2 (by omega) hS2_0 hS2_1 hS2_2
  obtain ⟨s', hloopEx, hmem', hro', h1'⟩ := hloop
  let r2 : Nat := r1 + (if CNat1 then 2 else 0)
  have h1'' : s'.locals 1 = some (.int IntTy.u32 r2) := h1'
  have hretEv : EvE Gen.prog s' (.var 1) (.int IntTy.u32 r2) :=
    EvE.var (p := Gen.prog) (s := s') (i := 1) h1''
  have hretEx : ExS Gen.prog s' (.ret (some (.var 1)))
      (.ret (some (.int IntTy.u32 r2))) s' := ExS.ret hretEv
  have hbody := ExS.seq hset1 <| ExS.seq hstep0 <|
    ExS.seq (ExS.seq hset2 hloopEx) hretEx
  have hv2 : r2 = (Validate.meshMask me).toNat := by
    show (0 + (if CNat0 then 1 else 0)) + (if CNat1 then 2 else 0) = _
    rw [Nat.zero_add, hspecval]
  rw [hv2] at hbody
  refine ⟨s', ?_, hmem', hro', ?_⟩
  · simpa [Gen.tg3__spec_mesh_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32,
      Gen.tg3__spec_mesh_mask_loop0, meshLoopStmt] using hbody
  · rw [hv2] at h1''
    exact h1''



/-! ## `tg3__spec_animation_mask` -/

theorem not_isEmpty_eq_length_bne (s : Bytes) :
    (!s.isEmpty) = (s.length != 0) := by
  cases s <;> rfl

theorem evStrNeVar (loc : Locals) (m : Mem) (ro : Bool) (pa q cb ob : Nat)
    (blk litblk : Block) (a cs : Bytes) (i : Nat)
    (hi : loc i = some (.ptr pa q)) (hm : m pa = some blk)
    (hq : q + 16 ≤ blk.length) (ha : StrAt m blk q a)
    (hml : m cb = some litblk) (hcs : CStrAt litblk ob cs) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.un .lnot IntTy.i32 (.call 26 [(.var i), (.const (.ptr cb ob))]))
      (boolVal (a != cs)) := by
  have heq := evStrEqCstr loc m ro pa q cb ob ha.da blk litblk ha.dblk a cs (.var i)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) hi)
    hm hml (by omega) ha.hlen ha.alen ha.hptr ha.hda ha.hblk ha.hle ha.htake
    hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2
  have he : EvE Gen.prog ⟨loc, m, ro⟩
      (.call 26 [(.var i), (.const (.ptr cb ob))])
      (boolVal (decide (a = cs))) := by
    have hb : boolVal (decide (a = cs)) = .int IntTy.i32 (if a = cs then 1 else 0) := by
      by_cases h' : a = cs <;> simp [boolVal, h']
    rwa [hb]
  have hnot := evLnotBool loc m ro _ (decide (a = cs)) he
  simpa [not_decide_eq_bne'] using hnot

theorem evAnimPtr1 (loc : Locals) (m : Mem) (ro : Bool) (mp q : Nat)
    (blk eb : Block) (pb : Loc) (ptrOff elemSize f1 j : Nat)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hptr : List.take 8 (List.drop (q + ptrOff) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hptrlen : q + ptrOff + 8 ≤ blk.length)
    (hpb : pb.Ok) (hmpb : m pb.b = some eb)
    (hloc2 : loc 2 = some (.int IntTy.u32 j))
    (hlen : pb.o + j * elemSize + f1 ≤ eb.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.index (.load .ptr (.field (.var 0) ptrOff)) (.var 2) elemSize) f1)
      (.ptr pb.b (pb.o + j * elemSize + f1)) := by
  have hload := evLoadPtrAt loc m ro 0 mp q ptrOff blk pb h0 hm (by omega) hpb (by simpa using hptr)
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.load .ptr (.field (.var 0) ptrOff)) (.var 2) elemSize)
      (.ptr pb.b (pb.o + j * elemSize)) := by
    refine EvE.index hload (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2) ?_
    have hle : pb.o + j * elemSize ≤ eb.length := by omega
    simp [ptrAddN, hmpb, hle, IntTy.u32]
  refine EvE.field hidx ?_
  simp [ptrAddN, hmpb, hlen]

theorem evAnimPtr2 (loc : Locals) (m : Mem) (ro : Bool) (mp q : Nat)
    (blk eb : Block) (pb : Loc) (ptrOff elemSize f1 f2 j : Nat)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hptr : List.take 8 (List.drop (q + ptrOff) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o)))
    (hptrlen : q + ptrOff + 8 ≤ blk.length)
    (hpb : pb.Ok) (hmpb : m pb.b = some eb)
    (hloc2 : loc 2 = some (.int IntTy.u32 j))
    (hlen : pb.o + j * elemSize + f1 + f2 ≤ eb.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.field (.index (.load .ptr (.field (.var 0) ptrOff)) (.var 2) elemSize) f1) f2)
      (.ptr pb.b (pb.o + j * elemSize + f1 + f2)) := by
  have h1 := evAnimPtr1 loc m ro mp q blk eb pb ptrOff elemSize f1 j h0 hm hptr hptrlen hpb
    hmpb hloc2 (by omega)
  refine EvE.field h1 ?_
  simp [ptrAddN, hmpb, hlen]

theorem animationMask_toNat (a : Animation) :
    (Validate.animationMask a).toNat =
      (if decide (a.channels.length = 0) then (1 : Nat) else 0)
      + (if decide (a.samplers.length = 0) then 2 else 0)
      + (if a.channels.any (fun c => Validate.pathBad c.path) then 4 else 0)
      + (if a.samplers.any (fun s => Validate.interpBad s.interpolation) then 8 else 0) := by
  rw [Validate.animationMask, mask4_toNat]
  have e0 : a.channels.isEmpty = decide (a.channels.length = 0) :=
    list_isEmpty_eq_decide _
  have e1 : a.samplers.isEmpty = decide (a.samplers.length = 0) :=
    list_isEmpty_eq_decide _
  rw [e0, e1]

def animLoopStmt (slot bit countOff : Nat) (ptrExpr condExpr : Expr) : Stmt :=
  .loop
    (.ite (.bin .lt (some IntTy.u32) (.var 2)
        (.load (Ty.int IntTy.u32) (.field (.var 0) countOff)))
      (.seq
        (.set slot ptrExpr)
        (.ite condExpr (flagStmt bit) .skip))
      .brk)
    (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
      (.const (.int IntTy.u32 1)))))

theorem animLoop_exs {α : Type} (m : Mem) (mp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (pb : Loc) (elemSize strOff countOff slot bit r0 : Nat)
    (vals : List α) (pred : α → Bool)
    (ptrExpr condExpr : Expr) (b0 : Bool)
    (hm : m mp = some blk) (hcountOk : q + countOff + 4 ≤ blk.length)
    (hcount : List.take 4 (List.drop (q + countOff) blk) = encodeLE 4 vals.length)
    (hlen_lt : vals.length < 4294967296)
    (hptrEval : ∀ (loc : Locals) (j : Nat), j < vals.length →
      loc 0 = some (.ptr mp q) → loc 2 = some (.int IntTy.u32 j) →
      EvE Gen.prog ⟨loc, m, ro⟩ ptrExpr (.ptr pb.b (pb.o + j * elemSize + strOff)))
    (hcond : ∀ (loc : Locals) (j : Nat) (hj : j < vals.length),
      loc slot = some (.ptr pb.b (pb.o + j * elemSize + strOff)) →
      EvE Gen.prog ⟨loc, m, ro⟩ condExpr (boolVal (pred (vals[j]'hj))))
    (hslot0 : slot ≠ 0) (hslot1 : slot ≠ 1) (hslot2 : slot ≠ 2)
    (hr0 : r0 < 2 ^ bit) (hbit : bit < 32) :
    ∀ (k : Nat) (loc : Locals), k ≤ vals.length →
      loc 0 = some (.ptr mp q) →
      loc 1 = some (.int IntTy.u32
        (r0 + (if (b0 || (vals.take k).any pred) then 2 ^ bit else 0))) →
      loc 2 = some (.int IntTy.u32 k) →
      ∃ s', ExS Gen.prog ⟨loc, m, ro⟩
          (animLoopStmt slot bit countOff ptrExpr condExpr) .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧ s'.locals 0 = loc 0 ∧
        s'.locals 1 = some (.int IntTy.u32
          (r0 + (if (b0 || vals.any pred) then 2 ^ bit else 0))) := by
  have aux : ∀ (n : Nat) (k : Nat) (loc : Locals),
      vals.length - k ≤ n → k ≤ vals.length →
      loc 0 = some (.ptr mp q) →
      loc 1 = some (.int IntTy.u32
        (r0 + (if (b0 || (vals.take k).any pred) then 2 ^ bit else 0))) →
      loc 2 = some (.int IntTy.u32 k) →
      ∃ s', ExS Gen.prog ⟨loc, m, ro⟩
          (animLoopStmt slot bit countOff ptrExpr condExpr) .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧ s'.locals 0 = loc 0 ∧
        s'.locals 1 = some (.int IntTy.u32
          (r0 + (if (b0 || vals.any pred) then 2 ^ bit else 0))) := by
    intro n
    induction n with
    | zero =>
      intro k loc hd hk hloc0 hloc1 hloc2
      have hklen : k = vals.length := by omega
      have hklt32 : k < 4294967296 := by omega
      have hload : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) countOff))
          (.int IntTy.u32 vals.length) :=
        varLoad loc m ro 0 mp q blk hloc0 hm countOff IntTy.u32 4 (by rfl) (by omega)
          vals.length hlen_lt (by simpa using hcount)
      have hcondK : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .lt (some IntTy.u32) (.var 2)
            (.load (Ty.int IntTy.u32) (.field (.var 0) countOff)))
          (boolVal (k < vals.length)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
          hload (evalBin_lt_u32 k vals.length hklt32 hlen_lt)
      have hnot : ¬ (k < vals.length) := by omega
      have htr : truthy (boolVal (k < vals.length)) = .ok false := by
        have hdf : decide (k < vals.length) = false := decide_eq_false_iff_not.mpr hnot
        show truthy (boolVal (decide (k < vals.length))) = .ok false
        rw [hdf]; rfl
      have hbody := ExS.ite (bc := false) hcondK htr
        (a := (.seq (.set slot ptrExpr) (.ite condExpr (flagStmt bit) .skip)))
        (b := .brk) ExS.brk
      have hloop := ExS.loop_brk
        (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
      have h1f : loc 1 = some (.int IntTy.u32
          (r0 + (if (b0 || vals.any pred) then 2 ^ bit else 0))) := by
        have ht : (vals.take k).any pred = vals.any pred := by
          rw [hklen, take_length_eq_gen]
        rw [ht] at hloc1
        exact hloc1
      exact ⟨⟨loc, m, ro⟩, hloop, rfl, rfl, rfl, h1f⟩
    | succ n ih =>
      intro k loc hd hk hloc0 hloc1 hloc2
      by_cases hklen : k = vals.length
      · have hklt32 : k < 4294967296 := by omega
        have hload : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (Ty.int IntTy.u32) (.field (.var 0) countOff))
            (.int IntTy.u32 vals.length) :=
          varLoad loc m ro 0 mp q blk hloc0 hm countOff IntTy.u32 4 (by rfl) (by omega)
            vals.length hlen_lt (by simpa using hcount)
        have hcondK : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .lt (some IntTy.u32) (.var 2)
              (.load (Ty.int IntTy.u32) (.field (.var 0) countOff)))
            (boolVal (k < vals.length)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
            hload (evalBin_lt_u32 k vals.length hklt32 hlen_lt)
        have hnot : ¬ (k < vals.length) := by omega
        have htr : truthy (boolVal (k < vals.length)) = .ok false := by
          have hdf : decide (k < vals.length) = false := decide_eq_false_iff_not.mpr hnot
          show truthy (boolVal (decide (k < vals.length))) = .ok false
          rw [hdf]; rfl
        have hbody := ExS.ite (bc := false) hcondK htr
          (a := (.seq (.set slot ptrExpr) (.ite condExpr (flagStmt bit) .skip)))
          (b := .brk) ExS.brk
        have hloop := ExS.loop_brk
          (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
            (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
        have h1f : loc 1 = some (.int IntTy.u32
            (r0 + (if (b0 || vals.any pred) then 2 ^ bit else 0))) := by
          have ht : (vals.take k).any pred = vals.any pred := by
            rw [hklen, take_length_eq_gen]
          rw [ht] at hloc1
          exact hloc1
        exact ⟨⟨loc, m, ro⟩, hloop, rfl, rfl, rfl, h1f⟩
      · have hklt : k < vals.length := by omega
        have hklt32 : k < 4294967296 := by omega
        have hk1lt : k + 1 < 4294967296 := by omega
        have hload : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (Ty.int IntTy.u32) (.field (.var 0) countOff))
            (.int IntTy.u32 vals.length) :=
          varLoad loc m ro 0 mp q blk hloc0 hm countOff IntTy.u32 4 (by rfl) (by omega)
            vals.length hlen_lt (by simpa using hcount)
        have hcondK : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .lt (some IntTy.u32) (.var 2)
              (.load (Ty.int IntTy.u32) (.field (.var 0) countOff)))
            (boolVal (k < vals.length)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2)
            hload (evalBin_lt_u32 k vals.length hklt32 hlen_lt)
        have htr : truthy (boolVal (k < vals.length)) = .ok true := by
          have hdt : decide (k < vals.length) = true := decide_eq_true_eq.mpr hklt
          show truthy (boolVal (decide (k < vals.length))) = .ok true
          rw [hdt]; rfl
        have hptrE := hptrEval loc k hklt hloc0 hloc2
        let locS : Locals := loc.upd slot (.ptr pb.b (pb.o + k * elemSize + strOff))
        have hset := ExS.set (i := slot) hptrE
        have hset' : ExS Gen.prog ⟨loc, m, ro⟩ (.set slot ptrExpr) .normal
            ⟨locS, m, ro⟩ := hset
        have hslotv : locS slot = some (.ptr pb.b (pb.o + k * elemSize + strOff)) :=
          Locals.upd_same loc slot _
        have hcondv := hcond locS k hklt hslotv
        let bad : Bool := b0 || (vals.take k).any pred
        have h1locS : locS 1 = some (.int IntTy.u32
            (r0 + (if bad then 2 ^ bit else 0))) := by
          have hget : locS 1 = loc 1 := by
            show (loc.upd slot (.ptr pb.b (pb.o + k * elemSize + strOff))) 1 = loc 1
            simp [Locals.upd, Ne.symm hslot1]
          rw [hget]; exact hloc1
        have hsetinner := exs_set_flag_or locS m ro bit r0 bad
          (pred (vals[k]'hklt)) _ hcondv h1locS hr0 hbit
        let rnew : Nat := r0 + (if (bad || pred (vals[k]'hklt)) then 2 ^ bit else 0)
        let loc4 : Locals := locS.upd 1 (.int IntTy.u32 rnew)
        have hsetinner' : ExS Gen.prog ⟨locS, m, ro⟩
            (.ite condExpr (flagStmt bit) .skip) .normal ⟨loc4, m, ro⟩ :=
          hsetinner
        have hbody := ExS.ite (bc := true) hcondK htr
          (a := (.seq (.set slot ptrExpr) (.ite condExpr (flagStmt bit) .skip)))
          (b := .brk) (ExS.seq hset' hsetinner')
        have hloc4_2 : loc4 2 = some (.int IntTy.u32 k) := by
          have hS2 : locS 2 = loc 2 := by
            show (loc.upd slot (.ptr pb.b (pb.o + k * elemSize + strOff))) 2 = loc 2
            simp [Locals.upd, Ne.symm hslot2]
          have h42 : loc4 2 = locS 2 := by
            show (locS.upd 1 (.int IntTy.u32 rnew)) 2 = locS 2
            simp [Locals.upd]
          rw [h42, hS2]; exact hloc2
        have hstep := factorStep_exs loc4 m ro k hloc4_2 hk1lt
        let loc5 : Locals := loc4.upd 2 (.int IntTy.u32 (k + 1))
        have hdiff : vals.length - (k + 1) ≤ n := by omega
        have hloc5_0 : loc5 0 = some (.ptr mp q) := by
          have hS0 : locS 0 = loc 0 := by
            show (loc.upd slot (.ptr pb.b (pb.o + k * elemSize + strOff))) 0 = loc 0
            simp [Locals.upd, Ne.symm hslot0]
          have h40 : loc4 0 = locS 0 := by
            show (locS.upd 1 (.int IntTy.u32 rnew)) 0 = locS 0
            simp [Locals.upd]
          have h50 : loc5 0 = loc4 0 := by
            show (loc4.upd 2 (.int IntTy.u32 (k + 1))) 0 = loc4 0
            simp [Locals.upd]
          rw [h50, h40, hS0]; exact hloc0
        have hany_succ : (vals.take (k + 1)).any pred =
            ((vals.take k).any pred || pred (vals[k]'hklt)) := by
          rw [any_take_succ vals k hklt pred]
        have hbool : (bad || pred (vals[k]'hklt)) =
            (b0 || (vals.take (k + 1)).any pred) := by
          show ((b0 || (vals.take k).any pred) || pred (vals[k]'hklt)) = _
          rw [hany_succ]
          cases b0 <;> cases (vals.take k).any pred <;>
            cases pred (vals[k]'hklt) <;> rfl
        have hloc5_1 : loc5 1 = some (.int IntTy.u32
            (r0 + (if (b0 || (vals.take (k + 1)).any pred) then 2 ^ bit else 0))) := by
          have hget : loc5 1 = some (.int IntTy.u32 rnew) := by
            show (((locS.upd 1 (.int IntTy.u32 rnew)).upd 2
              (.int IntTy.u32 (k + 1)))) 1 = _
            simp [Locals.upd]
          have hrnew_eq : rnew = r0 + (if (b0 || (vals.take (k + 1)).any pred)
              then 2 ^ bit else 0) := by
            show r0 + (if (bad || pred (vals[k]'hklt)) then 2 ^ bit else 0) = _
            rw [hbool]
          rw [hget, hrnew_eq]
        have hloc5_2 : loc5 2 = some (.int IntTy.u32 (k + 1)) := by
          show (loc4.upd 2 (.int IntTy.u32 (k + 1))) 2 = _
          simp [Locals.upd]
        obtain ⟨s', hrec, hmem', hro', hloc0', h1'⟩ :=
          ih (k + 1) loc5 hdiff (by omega) hloc5_0 hloc5_1 hloc5_2
        have hloop := ExS.loop_next hbody (Or.inl rfl) hstep hrec
        refine ⟨s', hloop, hmem', hro', ?_, h1'⟩
        rw [hloc0']
        show loc5 0 = loc 0
        have hS0 : locS 0 = loc 0 := by
          show (loc.upd slot (.ptr pb.b (pb.o + k * elemSize + strOff))) 0 = loc 0
          simp [Locals.upd, Ne.symm hslot0]
        have h40 : loc4 0 = locS 0 := by
          show (locS.upd 1 (.int IntTy.u32 rnew)) 0 = locS 0
          simp [Locals.upd]
        have h50 : loc5 0 = loc4 0 := by
          show (loc4.upd 2 (.int IntTy.u32 (k + 1))) 0 = loc4 0
          simp [Locals.upd]
        rw [h50, h40, hS0]
  intro k loc hk hloc0 hloc1 hloc2
  exact aux (vals.length - k) k loc (by omega) hk hloc0 hloc1 hloc2

def animPtr0Expr : Expr :=
  (.field (.field (.index (.load .ptr (.field (.var 0) 16)) (.var 2) 176) 8) 8)

def animPtr1Expr : Expr :=
  (.field (.index (.load .ptr (.field (.var 0) 32)) (.var 2) 96) 8)

def animPathCond : Expr :=
  (.land (.land (.land (.land
    (.un .lnot IntTy.i32 (.call 26 [(.var 3), (.const (.ptr 4096 72))]))
    (.un .lnot IntTy.i32 (.call 26 [(.var 3), (.const (.ptr 4096 84))])))
    (.un .lnot IntTy.i32 (.call 26 [(.var 3), (.const (.ptr 4096 93))])))
    (.un .lnot IntTy.i32 (.call 26 [(.var 3), (.const (.ptr 4096 99))])))
    (.un .lnot IntTy.i32 (.call 26 [(.var 3), (.const (.ptr 4096 107))])))

def animInterpCond : Expr :=
  (.land (.land (.land
    (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 4) 8))
      (.const (.int IntTy.u32 0)))
    (.un .lnot IntTy.i32 (.call 26 [(.var 4), (.const (.ptr 4096 115))])))
    (.un .lnot IntTy.i32 (.call 26 [(.var 4), (.const (.ptr 4096 122))])))
    (.un .lnot IntTy.i32 (.call 26 [(.var 4), (.const (.ptr 4096 127))])))

theorem animPathCond_evE (loc : Locals) (m : Mem) (ro : Bool) (cb q : Nat) (chblk : Block)
    (p : Bytes) (h3 : loc 3 = some (.ptr cb q)) (hm : m cb = some chblk)
    (hq : q + 16 ≤ chblk.length) (hstr : StrAt m chblk q p)
    (hml : m 4096 = some Gen.literals) :
    EvE Gen.prog ⟨loc, m, ro⟩ animPathCond (boolVal (Validate.pathBad p)) := by
  have hT : CStrAt Gen.literals 72 (str "translation") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hR : CStrAt Gen.literals 84 (str "rotation") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hS : CStrAt Gen.literals 93 (str "scale") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hW : CStrAt Gen.literals 99 (str "weights") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hP : CStrAt Gen.literals 107 (str "pointer") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hne1 := evStrNeVar loc m ro cb q 4096 72 chblk Gen.literals p (str "translation") 3
    h3 hm hq hstr hml hT
  have hne2 := evStrNeVar loc m ro cb q 4096 84 chblk Gen.literals p (str "rotation") 3
    h3 hm hq hstr hml hR
  have hne3 := evStrNeVar loc m ro cb q 4096 93 chblk Gen.literals p (str "scale") 3
    h3 hm hq hstr hml hS
  have hne4 := evStrNeVar loc m ro cb q 4096 99 chblk Gen.literals p (str "weights") 3
    h3 hm hq hstr hml hW
  have hne5 := evStrNeVar loc m ro cb q 4096 107 chblk Gen.literals p (str "pointer") 3
    h3 hm hq hstr hml hP
  have hraw := evLandBool loc m ro _ _ _ _
    (evLandBool loc m ro _ _ _ _
      (evLandBool loc m ro _ _ _ _
        (evLandBool loc m ro _ _ _ _ hne1 hne2) hne3) hne4) hne5
  simpa [animPathCond, Validate.pathBad, Bool.and_assoc] using hraw

theorem animInterpCond_evE (loc : Locals) (m : Mem) (ro : Bool) (sb q : Nat) (smblk : Block)
    (p : Bytes) (h4 : loc 4 = some (.ptr sb q)) (hm : m sb = some smblk)
    (hq : q + 16 ≤ smblk.length) (hstr : StrAt m smblk q p)
    (hml : m 4096 = some Gen.literals) :
    EvE Gen.prog ⟨loc, m, ro⟩ animInterpCond (boolVal (Validate.interpBad p)) := by
  have hlenload : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 4) 8))
      (.int IntTy.u32 p.length) :=
    varLoadAt loc m ro 4 sb q smblk h4 hm 8 IntTy.u32 4 (by rfl) (by omega)
      p.length hstr.alen (by simpa using hstr.hlen)
  have hneLen : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 4) 8))
        (.const (.int IntTy.u32 0)))
      (boolVal (p.length != 0)) := by
    have h := EvE.bin hlenload (EvE.const (.int IntTy.u32 0))
      (evalBin_ne_u32 p.length 0 hstr.alen (by decide))
    rw [decide_ne_eq_bne] at h
    exact h
  have hL : CStrAt Gen.literals 115 (str "LINEAR") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hS : CStrAt Gen.literals 122 (str "STEP") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hC : CStrAt Gen.literals 127 (str "CUBICSPLINE") :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hne1 := evStrNeVar loc m ro sb q 4096 115 smblk Gen.literals p (str "LINEAR") 4
    h4 hm hq hstr hml hL
  have hne2 := evStrNeVar loc m ro sb q 4096 122 smblk Gen.literals p (str "STEP") 4
    h4 hm hq hstr hml hS
  have hne3 := evStrNeVar loc m ro sb q 4096 127 smblk Gen.literals p (str "CUBICSPLINE") 4
    h4 hm hq hstr hml hC
  have hraw := evLandBool loc m ro _ _ _ _
    (evLandBool loc m ro _ _ _ _
      (evLandBool loc m ro _ _ _ _ hneLen hne1) hne2) hne3
  simpa [animInterpCond, Validate.interpBad, not_isEmpty_eq_length_bne, Bool.and_assoc]
    using hraw

theorem animLoop0_eq : Gen.tg3__spec_animation_mask_loop0 =
    animLoopStmt 3 2 24 animPtr0Expr animPathCond := by rfl

theorem animLoop1_eq : Gen.tg3__spec_animation_mask_loop1 =
    animLoopStmt 4 3 40 animPtr1Expr animInterpCond := by rfl

theorem animation_mask_correct (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool)
    (blk chblk smblk : Block) (a : Animation) (cb sb : Loc)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 48 ≤ blk.length)
    (hchptr : 0 < a.channels.length → List.take 8 (List.drop (q + 16) blk) = encodeLE 8 (ptrPack (.ptr cb.b cb.o)))
    (hcb : cb.Ok) (hmcb : m cb.b = some chblk)
    (hsmptr : 0 < a.samplers.length → List.take 8 (List.drop (q + 32) blk) = encodeLE 8 (ptrPack (.ptr sb.b sb.o)))
    (hsb : sb.Ok) (hmsb : m sb.b = some smblk)
    (hchcount : List.take 4 (List.drop (q + 24) blk) = encodeLE 4 a.channels.length)
    (hsmcount : List.take 4 (List.drop (q + 40) blk) = encodeLE 4 a.samplers.length)
    (hchlen : a.channels.length < 4294967296)
    (hsmlen : a.samplers.length < 4294967296)
    (hchq : ∀ j (hj : j < a.channels.length),
       cb.o + j * 176 + 16 + 16 ≤ chblk.length)
    (hchstr : ∀ j (hj : j < a.channels.length),
       StrAt m chblk (cb.o + j * 176 + 16) (a.channels[j]'hj).path)
    (hsmq : ∀ j (hj : j < a.samplers.length),
       sb.o + j * 96 + 8 + 16 ≤ smblk.length)
    (hsmstr : ∀ j (hj : j < a.samplers.length),
       StrAt m smblk (sb.o + j * 96 + 8) (a.samplers[j]'hj).interpolation)
    (hmlit : m 4096 = some Gen.literals) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_animation_mask.body
      (.ret (some (.int IntTy.u32 (Validate.animationMask a).toNat))) s' ∧
      s'.mem = m ∧ s'.ro = ro ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.animationMask a).toNat) := by
  let CNat0 : Bool := decide (a.channels.length = 0)
  let CNat1 : Bool := decide (a.samplers.length = 0)
  let CNat2 : Bool := a.channels.any (fun c => Validate.pathBad c.path)
  let CNat3 : Bool := a.samplers.any (fun s => Validate.interpBad s.interpolation)
  have hspecval : (Validate.animationMask a).toNat =
      (if CNat0 then (1 : Nat) else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) + (if CNat3 then 8 else 0) := by
    have h := animationMask_toNat a
    show (Validate.animationMask a).toNat =
      (if CNat0 then 1 else 0) + (if CNat1 then 2 else 0)
      + (if CNat2 then 4 else 0) + (if CNat3 then 8 else 0)
    rw [h]
  let I1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  let r1 : Nat := 0 + (if CNat0 then 2 ^ 0 else 0)
  let S1 : Locals := I1.upd 1 (.int IntTy.u32 r1)
  let r2 : Nat := r1 + (if CNat1 then 2 ^ 1 else 0)
  let S2 : Locals := S1.upd 1 (.int IntTy.u32 r2)
  let S2z : Locals := S2.upd 2 (.int IntTy.u32 0)
  have hset1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨I1, m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hI1_0 : I1 0 = some (.ptr mp q) := by
    simp [I1, Locals.upd, h0]
  have hloadcnt0 : EvE Gen.prog ⟨I1, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
      (.int IntTy.u32 a.channels.length) :=
    varLoad I1 m ro 0 mp q blk hI1_0 hm 24 IntTy.u32 4 (by rfl) (by omega)
      a.channels.length hchlen hchcount
  have hcond0 : EvE Gen.prog ⟨I1, m, ro⟩
      (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
        (.const (.int IntTy.u32 0)))
      (boolVal CNat0) :=
    EvE.bin hloadcnt0 (EvE.const (.int IntTy.u32 0))
      (evalBin_eq_u32 a.channels.length 0 hchlen (by decide))
  have hstep0 : ExS Gen.prog ⟨I1, m, ro⟩
      (.ite (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 24))
        (.const (.int IntTy.u32 0))) (flagStmt 0) .skip)
      .normal ⟨S1, m, ro⟩ := by
    have h1 : I1 1 = some (.int IntTy.u32 0) := Locals.upd_same loc 1 _
    have h := exs_set_flag I1 m ro 0 CNat0 _ hcond0 0 h1 (by decide) (by decide)
      (by decide)
    simpa [S1, r1, Locals.upd_upd] using h
  have hS1_0 : S1 0 = some (.ptr mp q) := by
    simp [S1, I1, Locals.upd, h0]
  have hloadcnt1 : EvE Gen.prog ⟨S1, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
      (.int IntTy.u32 a.samplers.length) :=
    varLoad S1 m ro 0 mp q blk hS1_0 hm 40 IntTy.u32 4 (by rfl) (by omega)
      a.samplers.length hsmlen hsmcount
  have hcond1 : EvE Gen.prog ⟨S1, m, ro⟩
      (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 0)))
      (boolVal CNat1) :=
    EvE.bin hloadcnt1 (EvE.const (.int IntTy.u32 0))
      (evalBin_eq_u32 a.samplers.length 0 hsmlen (by decide))
  have hr1lt2 : r1 < 2 := by unfold r1; cases CNat0 <;> simp
  have hstep1 : ExS Gen.prog ⟨S1, m, ro⟩
      (.ite (.bin .eq (some IntTy.u32) (.load (Ty.int IntTy.u32) (.field (.var 0) 40))
        (.const (.int IntTy.u32 0))) (flagStmt 1) .skip)
      .normal ⟨S2, m, ro⟩ := by
    have h1 : S1 1 = some (.int IntTy.u32 r1) := Locals.upd_same I1 1 _
    have h := exs_set_flag S1 m ro 1 CNat1 _ hcond1 r1 h1 (by omega) (by decide)
      (by omega)
    simpa [S2, r2, Locals.upd_upd] using h
  have hS2_0 : S2 0 = some (.ptr mp q) := by
    simp [S2, S1, I1, Locals.upd, h0]
  have hset2a : ExS Gen.prog ⟨S2, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨S2z, m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hS2z_0 : S2z 0 = some (.ptr mp q) := by
    simp [S2z, S2, S1, I1, Locals.upd, h0]
  have hS2z_1 : S2z 1 = some (.int IntTy.u32
      (r2 + (if (false || (a.channels.take 0).any (fun c => Validate.pathBad c.path))
        then 2 ^ 2 else 0))) := by
    have h1 : S2z 1 = some (.int IntTy.u32 r2) := by
      show (S2.upd 2 (.int IntTy.u32 0)) 1 = _
      rw [show (S2.upd 2 (.int IntTy.u32 0)) 1 = S2 1 from by simp [Locals.upd]]
      exact Locals.upd_same S1 1 _
    simpa using h1
  have hS2z_2 : S2z 2 = some (.int IntTy.u32 0) := Locals.upd_same S2 2 _
  have hr2lt4 : r2 < 4 := by
    unfold r2
    cases CNat1 <;> simp <;> omega
  have hloop0 := animLoop_exs (α := AnimationChannel) m mp q ro blk cb 176 16 24 3 2 r2
    a.channels (fun c => Validate.pathBad c.path) animPtr0Expr animPathCond false
    hm (by omega) hchcount hchlen
    (by
      intro l j hj hl0 hl2
      have hq := hchq j hj
      have hE := evAnimPtr2 l m ro mp q blk chblk cb 16 176 8 8 j hl0 hm
        (hchptr (by omega)) (by omega) hcb hmcb hl2 (by omega)
      simpa [animPtr0Expr] using hE)
    (by
      intro l j hj hslot
      have hq := hchq j hj
      have hstr := hchstr j hj
      have h := animPathCond_evE l m ro cb.b (cb.o + j * 176 + 16) chblk
        (a.channels[j]'hj).path hslot hmcb (by omega) hstr hmlit
      simpa using h)
    (by decide) (by decide) (by decide) hr2lt4 (by decide)
    0 S2z (Nat.zero_le _) hS2z_0 hS2z_1 hS2z_2
  obtain ⟨s3, hloop0Ex, hmem3, hro3, hloc0_3, h1_3raw⟩ := hloop0
  let r3 : Nat := r2 + (if CNat2 then 2 ^ 2 else 0)
  have h1_3 : s3.locals 1 = some (.int IntTy.u32 r3) := by
    show s3.locals 1 = some (.int IntTy.u32 r3)
    simpa [r3, CNat2] using h1_3raw
  have hl0_3 : s3.locals 0 = some (.ptr mp q) := by
    rw [hloc0_3, hS2z_0]
  rcases s3 with ⟨l3, mm3, rr3⟩
  simp only at hmem3 hro3
  cases hmem3
  cases hro3
  have hset2b : ExS Gen.prog ⟨l3, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨l3.upd 2 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  let loc3 : Locals := l3.upd 2 (.int IntTy.u32 0)
  have hloc3_0 : loc3 0 = some (.ptr mp q) := by
    show (l3.upd 2 (.int IntTy.u32 0)) 0 = _
    simp only [Locals.upd]
    simpa using hl0_3
  have hloc3_1 : loc3 1 = some (.int IntTy.u32
      (r3 + (if (false || (a.samplers.take 0).any
        (fun s => Validate.interpBad s.interpolation)) then 2 ^ 3 else 0))) := by
    have h1 : loc3 1 = some (.int IntTy.u32 r3) := by
      show (l3.upd 2 (.int IntTy.u32 0)) 1 = _
      simp only [Locals.upd]
      simpa using h1_3
    simpa using h1
  have hloc3_2 : loc3 2 = some (.int IntTy.u32 0) := Locals.upd_same l3 2 _
  have hr3lt8 : r3 < 8 := by
    unfold r3
    cases CNat2 <;> simp <;> omega
  have hloop1 := animLoop_exs (α := AnimationSampler) m mp q ro blk sb 96 8 40 4 3 r3
    a.samplers (fun s => Validate.interpBad s.interpolation) animPtr1Expr animInterpCond false
    hm (by omega) hsmcount hsmlen
    (by
      intro l j hj hl0 hl2
      have hq := hsmq j hj
      have hE := evAnimPtr1 l m ro mp q blk smblk sb 32 96 8 j hl0 hm
        (hsmptr (by omega)) (by omega) hsb hmsb hl2 (by omega)
      simpa [animPtr1Expr] using hE)
    (by
      intro l j hj hslot
      have hq := hsmq j hj
      have hstr := hsmstr j hj
      have h := animInterpCond_evE l m ro sb.b (sb.o + j * 96 + 8) smblk
        (a.samplers[j]'hj).interpolation hslot hmsb (by omega) hstr hmlit
      simpa using h)
    (by decide) (by decide) (by decide) hr3lt8 (by decide)
    0 loc3 (Nat.zero_le _) hloc3_0 hloc3_1 hloc3_2
  obtain ⟨s4, hloop1Ex, hmem4, hro4, hloc0_4, h1_4raw⟩ := hloop1
  let r4 : Nat := r3 + (if CNat3 then 2 ^ 3 else 0)
  have h1_4 : s4.locals 1 = some (.int IntTy.u32 r4) := by
    show s4.locals 1 = some (.int IntTy.u32 r4)
    simpa [r4, CNat3] using h1_4raw
  have hretEv : EvE Gen.prog s4 (.var 1) (.int IntTy.u32 r4) :=
    EvE.var (p := Gen.prog) (s := s4) (i := 1) h1_4
  have hretEx : ExS Gen.prog s4 (.ret (some (.var 1)))
      (.ret (some (.int IntTy.u32 r4))) s4 := ExS.ret hretEv
  have hpair0 := ExS.seq hset2a hloop0Ex
  have hpair1 := ExS.seq hset2b hloop1Ex
  have htail := ExS.seq hpair1 hretEx
  have hbody := ExS.seq hset1 <| ExS.seq hstep0 <| ExS.seq hstep1 <|
    ExS.seq hpair0 htail
  have hv4 : r4 = (Validate.animationMask a).toNat := by
    show (((0 + (if CNat0 then 1 else 0)) + (if CNat1 then 2 else 0))
      + (if CNat2 then 4 else 0)) + (if CNat3 then 8 else 0) = _
    rw [Nat.zero_add, hspecval]
  rw [hv4] at hbody
  refine ⟨s4, ?_, hmem4, hro4, ?_⟩
  · simpa [Gen.tg3__spec_animation_mask, flagStmt, flagExpr, IntTy.u32, IntTy.i32,
      animLoop0_eq, animLoop1_eq] using hbody
  · rw [hv4] at h1_4
    exact h1_4



/-! ## `tg3__spec_model_mask` -/

theorem evStrLenNeAt (loc : Locals) (m : Mem) (ro : Bool) (pa pb qa qb : Nat)
    (ablk bblk : Block) (x y : Bytes)
    (h0 : loc 0 = some (.ptr pa qa)) (h1 : loc 1 = some (.ptr pb qb))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hqa : qa + 16 ≤ ablk.length) (hqb : qb + 16 ≤ bblk.length)
    (hx : StrAt m ablk qa x) (hy : StrAt m bblk qb y) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
        (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
      (boolVal (x.length ≠ y.length)) :=
  EvE.bin (evStrLenAt loc m ro pa qa ablk x 0 h0 hma hqa hx.alen hx.hlen)
    (evStrLenAt loc m ro pb qb bblk y 1 h1 hmb hqb hy.alen hy.hlen)
    (evalBin_ne_u32 x.length y.length hx.alen hy.alen)

theorem str_eq_at_correct (loc : Locals) (m : Mem) (ro : Bool)
    (pa pb qa qb : Nat) (ablk bblk : Block) (x y : Bytes)
    (h0 : loc 0 = some (.ptr pa qa)) (h1 : loc 1 = some (.ptr pb qb))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hqa : qa + 16 ≤ ablk.length) (hqb : qb + 16 ≤ bblk.length)
    (hx : StrAt m ablk qa x) (hy : StrAt m bblk qb y) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__str_eq.body
      (.ret (some (.int IntTy.i32 (if x = y then 1 else 0)))) ⟨loc, m, ro⟩ := by
  show ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.ite (.bin .ne (some IntTy.u32)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
            (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.seq (.ite (.bin .eq (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          (.ret (some strEqCmpExpr))))
      (.ret (some (.int IntTy.i32 (if x = y then 1 else 0)))) ⟨loc, m, ro⟩
  have hne := evStrLenNeAt loc m ro pa pb qa qb ablk bblk x y h0 h1 hma hmb
    hqa hqb hx hy
  by_cases hxy : x.length = y.length
  · have hnt : truthy (boolVal (decide (x.length ≠ y.length))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr (by omega))
    have hskip1 : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hne hnt ExS.skip
    have heq0 := evStrLenZeroAt loc m ro pa qa ablk x h0 hma hqa hx.alen hx.hlen
    by_cases hz : x.length = 0
    · have hyz : y.length = 0 := by omega
      have hxeqy : x = y := by
        have hx0 : x = [] := List.eq_nil_of_length_eq_zero hz
        have hy0 : y = [] := List.eq_nil_of_length_eq_zero hyz
        rw [hx0, hy0]
      have htt : truthy (boolVal (decide (x.length = 0))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hz)
      have hite2 : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
        ExS.ite (bc := true) heq0 htt (ExS.ret (EvE.const _))
      have hval : (if x = y then (1 : Nat) else 0) = 1 := if_pos hxeqy
      rw [hval]
      exact ExS.seq hskip1 (ExS.seq_ret hite2)
    · have hft : truthy (boolVal (decide (x.length = 0))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hz)
      have hskip2 : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .normal ⟨loc, m, ro⟩ :=
        ExS.ite (bc := false) heq0 hft ExS.skip
      have hdata_a := evStrDataPtrAt loc m ro pa qa hx.da 0 ablk h0 hma hqa (hx.hptr (by omega)) hx.hda
      have hdata_b := evStrDataPtrAt loc m ro pb qb hy.da 1 bblk h1 hmb hqb (hy.hptr (by omega)) hy.hda
      have hlen64 := evStrLen64At loc m ro pa qa ablk x h0 hma hqa hx.alen hx.hlen
      have hcond := ev_strCmp loc m ro hx.da hy.da hx.dblk hy.dblk x y
        hx.hblk hy.hblk hx.hle hy.hle hx.htake hy.htake hxy hdata_a hdata_b hlen64
      exact ExS.seq hskip1 (ExS.seq hskip2 (ExS.ret hcond))
  · have htt : truthy (boolVal (decide (x.length ≠ y.length))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hxy)
    have hite_ne : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) hne htt (ExS.ret (EvE.const _))
    have hneq : ¬ x = y := fun h => hxy (by rw [h])
    have hval : (if x = y then (1 : Nat) else 0) = 0 := if_neg hneq
    rw [hval]
    exact ExS.seq_ret hite_ne

theorem evStrEqCallAt (loc : Locals) (m : Mem) (ro : Bool)
    (pa pb qa qb : Nat) (ablk bblk : Block) (x y : Bytes)
    (a1 a2 : Expr)
    (ha1 : EvE Gen.prog ⟨loc, m, ro⟩ a1 (.ptr pa qa))
    (ha2 : EvE Gen.prog ⟨loc, m, ro⟩ a2 (.ptr pb qb))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hqa : qa + 16 ≤ ablk.length) (hqb : qb + 16 ≤ bblk.length)
    (hx : StrAt m ablk qa x) (hy : StrAt m bblk qb y) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 25 [a1, a2])
      (.int IntTy.i32 (if x = y then 1 else 0)) := by
  have hfl0 : frameLocals Gen.tg3__str_eq.params [.ptr pa qa, .ptr pb qb] 0
      = some (.ptr pa qa) := by
    show (match List.idxOf? 0 [0, 1] with
      | some k => [Val.ptr pa qa, Val.ptr pb qb][k]? | none => none) = _
    rfl
  have hfl1 : frameLocals Gen.tg3__str_eq.params [.ptr pa qa, .ptr pb qb] 1
      = some (.ptr pb qb) := by
    show (match List.idxOf? 1 [0, 1] with
      | some k => [Val.ptr pa qa, Val.ptr pb qb][k]? | none => none) = _
    rfl
  have hbody := str_eq_at_correct
    (loc := frameLocals Gen.tg3__str_eq.params [.ptr pa qa, .ptr pb qb])
    (m := m) (ro := true) pa pb qa qb ablk bblk x y hfl0 hfl1 hma hmb hqa hqb hx hy
  refine EvE.call ?_ ?_ ?_ hbody
  · exact EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil)
  · show Gen.prog 25 = some Gen.tg3__str_eq; rfl
  · rfl


theorem evLnotI32Bool (loc : Locals) (m : Mem) (ro : Bool) (i : Nat) (b : Bool)
    (hi : loc i = some (boolVal b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var i)) (boolVal (!b)) := by
  refine EvE.un (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) hi) ?_
  cases b <;> simp [evalUn, truthy_boolVal]

theorem truthyIntEqVal (x y : Bytes) :
    truthy (.int IntTy.i32 (if x = y then 1 else 0)) = .ok (decide (x = y)) := by
  by_cases h : x = y <;> simp [truthy, h]

theorem evModelStrEqAt (loc : Locals) (m : Mem) (ro : Bool)
    (mp q : Nat) (blk reqblk usedblk : Block) (reqb usedb : Loc) (i j : Nat)
    (x y : Bytes)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 324 ≤ blk.length)
    (hreqptr : List.take 8 (List.drop (q + 312) blk) = encodeLE 8 (ptrPack (.ptr reqb.b reqb.o)))
    (hreqb : reqb.Ok) (hmreqb : m reqb.b = some reqblk)
    (husedptr : List.take 8 (List.drop (q + 296) blk) = encodeLE 8 (ptrPack (.ptr usedb.b usedb.o)))
    (husedb : usedb.Ok) (hmusedb : m usedb.b = some usedblk)
    (hloc2 : loc 2 = some (.int IntTy.u32 i))
    (hloc3 : loc 3 = some (.int IntTy.u32 j))
    (hreqq : reqb.o + i * 16 + 16 ≤ reqblk.length) (hx : StrAt m reqblk (reqb.o + i * 16) x)
    (husedq : usedb.o + j * 16 + 16 ≤ usedblk.length) (hy : StrAt m usedblk (usedb.o + j * 16) y) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.call 25 [
        (.index (.load .ptr (.field (.var 0) 312)) (.var 2) 16),
        (.index (.load .ptr (.field (.var 0) 296)) (.var 3) 16)])
      (.int IntTy.i32 (if x = y then 1 else 0)) := by
  have hreqbase : EvE Gen.prog ⟨loc, m, ro⟩
      (.load .ptr (.field (.var 0) 312)) (.ptr reqb.b reqb.o) :=
    evLoadPtrAt loc m ro 0 mp q 312 blk reqb h0 hm (by omega) hreqb (by simpa using hreqptr)
  have ha1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.load .ptr (.field (.var 0) 312)) (.var 2) 16)
      (.ptr reqb.b (reqb.o + i * 16)) := by
    refine EvE.index hreqbase
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) hloc2) ?_
    have hle : reqb.o + i * 16 ≤ reqblk.length := by omega
    simp [ptrAddN, hmreqb, hle, IntTy.u32]
  have husedbase : EvE Gen.prog ⟨loc, m, ro⟩
      (.load .ptr (.field (.var 0) 296)) (.ptr usedb.b usedb.o) :=
    evLoadPtrAt loc m ro 0 mp q 296 blk usedb h0 hm (by omega) husedb (by simpa using husedptr)
  have ha2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.load .ptr (.field (.var 0) 296)) (.var 3) 16)
      (.ptr usedb.b (usedb.o + j * 16)) := by
    refine EvE.index husedbase
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 3) hloc3) ?_
    have hle : usedb.o + j * 16 ≤ usedblk.length := by omega
    simp [ptrAddN, hmusedb, hle, IntTy.u32]
  exact evStrEqCallAt loc m ro reqb.b usedb.b (reqb.o + i * 16) (usedb.o + j * 16) reqblk usedblk x y
    _ _ ha1 ha2 hmreqb hmusedb hreqq husedq hx hy

def modelStrCallExpr : Expr :=
  .call 25 [
    (.index (.load .ptr (.field (.var 0) 312)) (.var 2) 16),
    (.index (.load .ptr (.field (.var 0) 296)) (.var 3) 16)]

def modelInnerCond : Expr :=
  .land (.bin .lt (some IntTy.u32) (.var 3)
      (.load (Ty.int IntTy.u32) (.field (.var 0) 304)))
    (.un .lnot IntTy.i32 (.var 4))

def modelInnerLoop : Stmt :=
  .loop
    (.ite modelInnerCond
      (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip)
      .brk)
    (.set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
      (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1)))))

theorem modelInnerLoop_eq : Gen.tg3__spec_model_mask_loop0 = modelInnerLoop := by rfl

theorem any_take_true_of_any {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat), (l.take k).any p = true → l.any p = true := by
  intro l k h
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  rw [hsplit, List.any_append, Bool.or_eq_true]
  exact Or.inl h

theorem u32IncVar_exs (loc : Locals) (m : Mem) (ro : Bool) (i k : Nat)
    (hi : loc i = some (.int IntTy.u32 k)) (hk : k + 1 < 4294967296) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.set i (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var i))
        (.const (.int IntTy.u32 1)))))
      .normal ⟨loc.upd i (.int IntTy.u32 (k + 1)), m, ro⟩ := by
  have hklt : k < 4294967296 := by omega
  have hvar := EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) hi
  have hcast := evCastU32 loc m ro k _ hklt hvar
  have hadd := EvE.bin hcast (EvE.const (.int IntTy.u32 1))
    (evalBin_add_u32 k 1 hklt (by decide) hk)
  have hcast2 := evCastU32 loc m ro (k+1) _ hk hadd
  exact ExS.set hcast2

theorem modelInner_exs (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool)
    (blk reqblk usedblk : Block) (used : List Bytes) (x : Bytes)
    (reqb usedb : Loc) (i : Nat)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 324 ≤ blk.length)
    (hreqptr : List.take 8 (List.drop (q + 312) blk) = encodeLE 8 (ptrPack (.ptr reqb.b reqb.o)))
    (hreqb : reqb.Ok) (hmreqb : m reqb.b = some reqblk)
    (husedptr : 0 < used.length → List.take 8 (List.drop (q + 296) blk) = encodeLE 8 (ptrPack (.ptr usedb.b usedb.o)))
    (husedb : usedb.Ok) (hmusedb : m usedb.b = some usedblk)
    (husedcount : List.take 4 (List.drop (q + 304) blk) = encodeLE 4 used.length)
    (hlen_lt : used.length < 4294967296)
    (hloc2 : loc 2 = some (.int IntTy.u32 i))
    (hloc3 : loc 3 = some (.int IntTy.u32 0))
    (hloc4 : loc 4 = some (boolVal false))
    (hreqq : reqb.o + i * 16 + 16 ≤ reqblk.length) (hx : StrAt m reqblk (reqb.o + i * 16) x)
    (husedq : ∀ j (hj : j < used.length), usedb.o + j * 16 + 16 ≤ usedblk.length)
    (husedstr : ∀ j (hj : j < used.length),
       StrAt m usedblk (usedb.o + j * 16) (used[j]'hj)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_model_mask_loop0 .normal s' ∧
      s'.mem = m ∧ s'.ro = ro ∧
      s'.locals 0 = loc 0 ∧ s'.locals 1 = loc 1 ∧ s'.locals 2 = loc 2 ∧
      s'.locals 4 = some (boolVal (used.any (fun y => decide (x = y)))) := by
  let P : Bytes → Bool := fun y => decide (x = y)
  let foundAt : Nat → Bool := fun k => (used.take k).any P
  have hcondDef : modelInnerCond =
      .land (.bin .lt (some IntTy.u32) (.var 3)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 304)))
      (.un .lnot IntTy.i32 (.var 4)) := rfl
  have aux : ∀ (n k : Nat) (loc' : Locals),
      used.length - k ≤ n → k ≤ used.length →
      loc' 0 = some (.ptr mp q) →
      loc' 1 = loc 1 → loc' 2 = loc 2 →
      loc' 3 = some (.int IntTy.u32 k) →
      loc' 4 = some (boolVal (foundAt k)) →
      ∃ s', ExS Gen.prog ⟨loc', m, ro⟩ modelInnerLoop .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧
        s'.locals 0 = loc 0 ∧ s'.locals 1 = loc 1 ∧ s'.locals 2 = loc 2 ∧
        s'.locals 4 = some (boolVal (used.any P)) := by
    intro n
    induction n with
    | zero =>
      intro k loc' hd hk hl0 hl1 hl2 hl3 hl4
      have hklen : k = used.length := by omega
      have hklt32 : k < 4294967296 := by omega
      have hfoundEq : foundAt k = used.any P := by
        show (used.take k).any P = used.any P
        rw [hklen, take_length_eq_gen]
      have hloadcnt : EvE Gen.prog ⟨loc', m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) 304))
          (.int IntTy.u32 used.length) :=
        varLoad loc' m ro 0 mp q blk hl0 hm 304 IntTy.u32 4 (by rfl) (by omega)
          used.length hlen_lt husedcount
      have hcond1 : EvE Gen.prog ⟨loc', m, ro⟩
          (.bin .lt (some IntTy.u32) (.var 3)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 304)))
          (boolVal (k < used.length)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc', m, ro⟩) (i := 3) hl3)
          hloadcnt (evalBin_lt_u32 k used.length hklt32 hlen_lt)
      have hcond2 : EvE Gen.prog ⟨loc', m, ro⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal (!foundAt k)) :=
        evLnotI32Bool loc' m ro 4 (foundAt k) hl4
      have hcond : EvE Gen.prog ⟨loc', m, ro⟩ modelInnerCond
          (boolVal (decide (k < used.length) && !foundAt k)) := by
        rw [hcondDef]
        exact evLandBool loc' m ro _ _ _ _ hcond1 hcond2
      have hCfalse : (decide (k < used.length) && !foundAt k) = false := by
        rw [hklen]; simp
      have htr : truthy (boolVal (decide (k < used.length) && !foundAt k)) = .ok false := by
        rw [hCfalse]; exact truthy_boolVal false
      have hbody := ExS.ite (bc := false) hcond htr
        (a := (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip))
        (b := .brk) ExS.brk
      have hloop := ExS.loop_brk
        (step := (.set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1)))))) hbody
      refine ⟨⟨loc', m, ro⟩, hloop, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · show loc' 0 = loc 0
        rw [hl0, h0]
      · show loc' 1 = loc 1
        exact hl1
      · show loc' 2 = loc 2
        exact hl2
      · show loc' 4 = some (boolVal (used.any P))
        rw [hl4, hfoundEq]
    | succ n ih =>
      intro k loc' hd hk hl0 hl1 hl2 hl3 hl4
      have hklt32 : k < 4294967296 := by omega
      have hloadcnt : EvE Gen.prog ⟨loc', m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) 304))
          (.int IntTy.u32 used.length) :=
        varLoad loc' m ro 0 mp q blk hl0 hm 304 IntTy.u32 4 (by rfl) (by omega)
          used.length hlen_lt husedcount
      have hcond1 : EvE Gen.prog ⟨loc', m, ro⟩
          (.bin .lt (some IntTy.u32) (.var 3)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 304)))
          (boolVal (k < used.length)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc', m, ro⟩) (i := 3) hl3)
          hloadcnt (evalBin_lt_u32 k used.length hklt32 hlen_lt)
      have hcond2 : EvE Gen.prog ⟨loc', m, ro⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal (!foundAt k)) :=
        evLnotI32Bool loc' m ro 4 (foundAt k) hl4
      have hcond : EvE Gen.prog ⟨loc', m, ro⟩ modelInnerCond
          (boolVal (decide (k < used.length) && !foundAt k)) := by
        rw [hcondDef]
        exact evLandBool loc' m ro _ _ _ _ hcond1 hcond2
      by_cases hC : (decide (k < used.length) && !foundAt k) = true
      · have hparts := (Bool.and_eq_true (k < used.length) (!foundAt k)).mp hC
        have hklt : k < used.length := (decide_eq_true_eq).mp hparts.1
        have hntrue : (!foundAt k) = true := hparts.2
        have hfoundk : foundAt k = false := by simpa using hntrue
        have hk1lt : k + 1 < 4294967296 := by omega
        have htr : truthy (boolVal (decide (k < used.length) && !foundAt k)) = .ok true := by
          rw [hC]; exact truthy_boolVal true
        have hl2' : loc' 2 = some (.int IntTy.u32 i) := by rw [hl2]; exact hloc2
        have hy := husedstr k hklt
        have hcall := evModelStrEqAt loc' m ro mp q blk reqblk usedblk reqb usedb i k
          x (used[k]'hklt) hl0 hm hblk hreqptr hreqb hmreqb (husedptr (by omega)) husedb hmusedb
          hl2' hl3 hreqq hx (husedq k hklt) hy
        by_cases heq : x = (used[k]'hklt)
        · have htruth : truthy (.int IntTy.i32 (if x = (used[k]'hklt) then 1 else 0))
              = .ok true := by
            rw [if_pos heq]; rfl
          have hflagBody : ExS Gen.prog ⟨loc', m, ro⟩
              (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip)
              .normal ⟨loc'.upd 4 (.int IntTy.i32 1), m, ro⟩ :=
            ExS.ite (bc := true) hcall htruth
              (ExS.set (EvE.const (.int IntTy.i32 1)))
          have hbody := ExS.ite (bc := true) hcond htr
            (a := (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip))
            (b := .brk) hflagBody
          let loc4' : Locals := loc'.upd 4 (.int IntTy.i32 1)
          have hloc4'_3 : loc4' 3 = some (.int IntTy.u32 k) := by
            show (loc'.upd 4 (.int IntTy.i32 1)) 3 = _
            simp [Locals.upd, hl3]
          have hstep := u32IncVar_exs loc4' m ro 3 k hloc4'_3 hk1lt
          let loc5' : Locals := loc4'.upd 3 (.int IntTy.u32 (k + 1))
          have hfoundsucc : foundAt (k + 1) = true := by
            show (used.take (k + 1)).any P = true
            rw [any_take_succ used k hklt P]
            have hP : P (used[k]'hklt) = true := by
              show decide (x = (used[k]'hklt)) = true
              exact decide_eq_true_eq.mpr heq
            have hfk : (used.take k).any P = false := hfoundk
            rw [hfk, hP]; rfl
          have hloc5_4 : loc5' 4 = some (boolVal (foundAt (k + 1))) := by
            have h45 : loc4' 4 = some (.int IntTy.i32 1) := Locals.upd_same loc' 4 _
            have h54 : loc5' 4 = loc4' 4 := by
              show (loc4'.upd 3 (.int IntTy.u32 (k + 1))) 4 = loc4' 4
              simp [Locals.upd]
            rw [h54, h45, hfoundsucc]
            rfl
          have hloc5_3 : loc5' 3 = some (.int IntTy.u32 (k + 1)) :=
            Locals.upd_same loc4' 3 _
          have hloc5_0 : loc5' 0 = some (.ptr mp q) := by
            have h40 : loc4' 0 = loc' 0 := by
              show (loc'.upd 4 (.int IntTy.i32 1)) 0 = loc' 0
              simp [Locals.upd]
            have h50 : loc5' 0 = loc4' 0 := by
              show (loc4'.upd 3 (.int IntTy.u32 (k + 1))) 0 = loc4' 0
              simp [Locals.upd]
            rw [h50, h40]; exact hl0
          have hloc5_1 : loc5' 1 = loc 1 := by
            have h41 : loc4' 1 = loc' 1 := by
              show (loc'.upd 4 (.int IntTy.i32 1)) 1 = loc' 1
              simp [Locals.upd]
            have h51 : loc5' 1 = loc4' 1 := by
              show (loc4'.upd 3 (.int IntTy.u32 (k + 1))) 1 = loc4' 1
              simp [Locals.upd]
            rw [h51, h41, hl1]
          have hloc5_2 : loc5' 2 = loc 2 := by
            have h42 : loc4' 2 = loc' 2 := by
              show (loc'.upd 4 (.int IntTy.i32 1)) 2 = loc' 2
              simp [Locals.upd]
            have h52 : loc5' 2 = loc4' 2 := by
              show (loc4'.upd 3 (.int IntTy.u32 (k + 1))) 2 = loc4' 2
              simp [Locals.upd]
            rw [h52, h42, hl2]
          obtain ⟨s', hrec, hmem', hro', h0s, h1s, h2s, h4s⟩ :=
            ih (k + 1) loc5' (by omega) (by omega) hloc5_0 hloc5_1 hloc5_2
              hloc5_3 hloc5_4
          have hloop := ExS.loop_next hbody (Or.inl rfl) hstep hrec
          exact ⟨s', hloop, hmem', hro', h0s, h1s, h2s, h4s⟩
        · have hfalse : (if x = (used[k]'hklt) then (1 : Nat) else 0) = 0 :=
            if_neg heq
          have hcall0 : EvE Gen.prog ⟨loc', m, ro⟩ modelStrCallExpr
              (.int IntTy.i32 0) := by
            simpa [modelStrCallExpr, hfalse] using hcall
          have htruth : truthy (.int IntTy.i32 0) = .ok false := rfl
          have hskipBody : ExS Gen.prog ⟨loc', m, ro⟩
              (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip)
              .normal ⟨loc', m, ro⟩ :=
            ExS.ite (bc := false) hcall0 htruth ExS.skip
          have hbody := ExS.ite (bc := true) hcond htr
            (a := (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip))
            (b := .brk) hskipBody
          have hstep := u32IncVar_exs loc' m ro 3 k hl3 hk1lt
          let loc5' : Locals := loc'.upd 3 (.int IntTy.u32 (k + 1))
          have hfoundsucc : foundAt (k + 1) = false := by
            show (used.take (k + 1)).any P = false
            rw [any_take_succ used k hklt P]
            have hP : P (used[k]'hklt) = false := by
              show decide (x = (used[k]'hklt)) = false
              exact decide_eq_false_iff_not.mpr heq
            have hfk : (used.take k).any P = false := hfoundk
            rw [hfk, hP]; rfl
          have hloc5_4 : loc5' 4 = some (boolVal (foundAt (k + 1))) := by
            have h54 : loc5' 4 = loc' 4 := by
              show (loc'.upd 3 (.int IntTy.u32 (k + 1))) 4 = loc' 4
              simp [Locals.upd]
            rw [h54, hl4, hfoundsucc, hfoundk]
          have hloc5_3 : loc5' 3 = some (.int IntTy.u32 (k + 1)) :=
            Locals.upd_same loc' 3 _
          have hloc5_0 : loc5' 0 = some (.ptr mp q) := by
            have h50 : loc5' 0 = loc' 0 := by
              show (loc'.upd 3 (.int IntTy.u32 (k + 1))) 0 = loc' 0
              simp [Locals.upd]
            rw [h50]; exact hl0
          have hloc5_1 : loc5' 1 = loc 1 := by
            have h51 : loc5' 1 = loc' 1 := by
              show (loc'.upd 3 (.int IntTy.u32 (k + 1))) 1 = loc' 1
              simp [Locals.upd]
            rw [h51]; exact hl1
          have hloc5_2 : loc5' 2 = loc 2 := by
            have h52 : loc5' 2 = loc' 2 := by
              show (loc'.upd 3 (.int IntTy.u32 (k + 1))) 2 = loc' 2
              simp [Locals.upd]
            rw [h52]; exact hl2
          obtain ⟨s', hrec, hmem', hro', h0s, h1s, h2s, h4s⟩ :=
            ih (k + 1) loc5' (by omega) (by omega) hloc5_0 hloc5_1 hloc5_2
              hloc5_3 hloc5_4
          have hloop := ExS.loop_next hbody (Or.inl rfl) hstep hrec
          exact ⟨s', hloop, hmem', hro', h0s, h1s, h2s, h4s⟩
      · have hCfalse : (decide (k < used.length) && !foundAt k) = false :=
          Bool.eq_false_iff.mpr hC
        have htr : truthy (boolVal (decide (k < used.length) && !foundAt k)) = .ok false := by
          rw [hCfalse]; exact truthy_boolVal false
        have hfoundEq : foundAt k = used.any P := by
          by_cases hf : foundAt k = true
          · have hany := any_take_true_of_any P used k hf
            rw [hf, hany]
          · have hff : foundAt k = false := Bool.eq_false_iff.mpr hf
            have hnotlt : ¬ k < used.length := by
              intro hlt
              have hct : (decide (k < used.length) && !foundAt k) = true := by
                simp [hlt, hff]
              exact hC hct
            have hklen : k = used.length := by omega
            show (used.take k).any P = used.any P
            rw [hklen, take_length_eq_gen]
        have hbody := ExS.ite (bc := false) hcond htr
          (a := (.ite modelStrCallExpr (.set 4 (.const (.int IntTy.i32 1))) .skip))
          (b := .brk) ExS.brk
        have hloop := ExS.loop_brk
          (step := (.set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
            (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1)))))) hbody
        refine ⟨⟨loc', m, ro⟩, hloop, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · show loc' 0 = loc 0
          rw [hl0, h0]
        · show loc' 1 = loc 1
          exact hl1
        · show loc' 2 = loc 2
          exact hl2
        · show loc' 4 = some (boolVal (used.any P))
          rw [hl4, hfoundEq]
  have hfound0 : foundAt 0 = false := by
    show (used.take 0).any P = false
    rfl
  have hloc4' : loc 4 = some (boolVal (foundAt 0)) := by
    rw [hfound0]; exact hloc4
  obtain ⟨s', hloop, hmem', hro', h0s, h1s, h2s, h4s⟩ :=
    aux (used.length - 0) 0 loc (by omega) (by omega) h0 rfl rfl hloc3 hloc4'
  refine ⟨s', ?_, hmem', hro', h0s, h1s, h2s, h4s⟩
  simpa [modelInnerLoop_eq] using hloop


theorem any_decide_eq_contains {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (x : α) :
    l.any (fun y => decide (x = y)) = l.contains x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.contains_cons, List.any_cons]
    have hbeq : (x == a) = decide (x = a) := by
      rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
    rw [hbeq, ih]

def modelOuterCond : Expr :=
  .bin .lt (some IntTy.u32) (.var 2)
    (.load (Ty.int IntTy.u32) (.field (.var 0) 320))

def modelOuterBody : Stmt :=
  .seq (.set 4 (.const (.int IntTy.i32 0)))
    (.seq (.seq (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      Gen.tg3__spec_model_mask_loop0)
      (.ite (.un .lnot IntTy.i32 (.var 4)) (flagStmt 0) .skip))

def modelOuterLoop : Stmt :=
  .loop
    (.ite modelOuterCond modelOuterBody .brk)
    (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
      (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))

theorem modelOuterLoop_eq : Gen.tg3__spec_model_mask_loop1 = modelOuterLoop := by rfl

theorem modelOuter_exs (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool)
    (blk reqblk usedblk : Block) (req used : List Bytes) (reqb usedb : Loc)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 324 ≤ blk.length)
    (hreqptr : 0 < req.length → List.take 8 (List.drop (q + 312) blk) = encodeLE 8 (ptrPack (.ptr reqb.b reqb.o)))
    (hreqb : reqb.Ok) (hmreqb : m reqb.b = some reqblk)
    (husedptr : 0 < used.length → List.take 8 (List.drop (q + 296) blk) = encodeLE 8 (ptrPack (.ptr usedb.b usedb.o)))
    (husedb : usedb.Ok) (hmusedb : m usedb.b = some usedblk)
    (hreqcount : List.take 4 (List.drop (q + 320) blk) = encodeLE 4 req.length)
    (husedcount : List.take 4 (List.drop (q + 304) blk) = encodeLE 4 used.length)
    (hreqlen : req.length < 4294967296)
    (husedlen : used.length < 4294967296)
    (hreqq : ∀ i (hi : i < req.length), reqb.o + i * 16 + 16 ≤ reqblk.length)
    (hreqstr : ∀ i (hi : i < req.length), StrAt m reqblk (reqb.o + i * 16) (req[i]'hi))
    (husedq : ∀ j (hj : j < used.length), usedb.o + j * 16 + 16 ≤ usedblk.length)
    (husedstr : ∀ j (hj : j < used.length), StrAt m usedblk (usedb.o + j * 16) (used[j]'hj))
    (hloc2 : loc 2 = some (.int IntTy.u32 0))
    (hloc1 : loc 1 = some (.int IntTy.u32 0)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_model_mask_loop1 .normal s' ∧
      s'.mem = m ∧ s'.ro = ro ∧
      s'.locals 0 = loc 0 ∧
      s'.locals 1 = some (.int IntTy.u32
        (0 + (if req.any (fun e => !(used.contains e)) then 2 ^ 0 else 0))) := by
  let bad : Bytes → Bool := fun e => !(used.contains e)
  let prefixBad : Nat → Bool := fun k => (req.take k).any bad
  have hcondDef : modelOuterCond =
      .bin .lt (some IntTy.u32) (.var 2)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 320)) := rfl
  have aux : ∀ (n k : Nat) (loc' : Locals),
      req.length - k ≤ n → k ≤ req.length →
      loc' 0 = some (.ptr mp q) →
      loc' 1 = some (.int IntTy.u32 (0 + (if prefixBad k then 2 ^ 0 else 0))) →
      loc' 2 = some (.int IntTy.u32 k) →
      ∃ s', ExS Gen.prog ⟨loc', m, ro⟩ modelOuterLoop .normal s' ∧
        s'.mem = m ∧ s'.ro = ro ∧
        s'.locals 0 = loc 0 ∧
        s'.locals 1 = some (.int IntTy.u32
          (0 + (if req.any bad then 2 ^ 0 else 0))) := by
    intro n
    induction n with
    | zero =>
      intro k loc' hd hk hl0 hl1 hl2
      have hklen : k = req.length := by omega
      have hklt32 : k < 4294967296 := by omega
      have hprefEq : prefixBad k = req.any bad := by
        show (req.take k).any bad = req.any bad
        rw [hklen, take_length_eq_gen]
      have hloadcnt : EvE Gen.prog ⟨loc', m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) 320))
          (.int IntTy.u32 req.length) :=
        varLoad loc' m ro 0 mp q blk hl0 hm 320 IntTy.u32 4 (by rfl) (by omega)
          req.length hreqlen hreqcount
      have hcond : EvE Gen.prog ⟨loc', m, ro⟩ modelOuterCond
          (boolVal (decide (k < req.length))) := by
        rw [hcondDef]
        exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc', m, ro⟩) (i := 2) hl2)
          hloadcnt (evalBin_lt_u32 k req.length hklt32 hreqlen)
      have hCfalse : decide (k < req.length) = false := by
        rw [hklen]; simp
      have htr : truthy (boolVal (decide (k < req.length))) = .ok false := by
        rw [hCfalse]; exact truthy_boolVal false
      have hbody := ExS.ite (bc := false) hcond htr
        (a := modelOuterBody) (b := .brk) ExS.brk
      have hloop := ExS.loop_brk
        (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
      refine ⟨⟨loc', m, ro⟩, hloop, rfl, rfl, ?_, ?_⟩
      · show loc' 0 = loc 0
        rw [hl0, h0]
      · show loc' 1 = some (.int IntTy.u32
          (0 + (if req.any bad then 2 ^ 0 else 0)))
        rw [hl1, hprefEq]
    | succ n ih =>
      intro k loc' hd hk hl0 hl1 hl2
      have hklt32 : k < 4294967296 := by omega
      have hloadcnt : EvE Gen.prog ⟨loc', m, ro⟩
          (.load (Ty.int IntTy.u32) (.field (.var 0) 320))
          (.int IntTy.u32 req.length) :=
        varLoad loc' m ro 0 mp q blk hl0 hm 320 IntTy.u32 4 (by rfl) (by omega)
          req.length hreqlen hreqcount
      have hcond : EvE Gen.prog ⟨loc', m, ro⟩ modelOuterCond
          (boolVal (decide (k < req.length))) := by
        rw [hcondDef]
        exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc', m, ro⟩) (i := 2) hl2)
          hloadcnt (evalBin_lt_u32 k req.length hklt32 hreqlen)
      by_cases hC : decide (k < req.length) = true
      · have hklt : k < req.length := decide_eq_true_eq.mp hC
        have hk1lt : k + 1 < 4294967296 := by omega
        have htr : truthy (boolVal (decide (k < req.length))) = .ok true := by
          rw [hC]; exact truthy_boolVal true
        -- set found = 0
        have hset4 : ExS Gen.prog ⟨loc', m, ro⟩
            (.set 4 (.const (.int IntTy.i32 0))) .normal
            ⟨loc'.upd 4 (.int IntTy.i32 0), m, ro⟩ :=
          ExS.set (EvE.const (.int IntTy.i32 0))
        let loc41 : Locals := loc'.upd 4 (.int IntTy.i32 0)
        -- set j = 0
        have hzeroCast : evalCast IntTy.u32 (.int IntTy.i32 0) = .ok (.int IntTy.u32 0) := by
          simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
        have hset3 : ExS Gen.prog ⟨loc41, m, ro⟩
            (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
            ⟨loc41.upd 3 (.int IntTy.u32 0), m, ro⟩ :=
          ExS.set (i := 3) (EvE.cast (EvE.const (.int IntTy.i32 0)) hzeroCast)
        let loc43 : Locals := loc41.upd 3 (.int IntTy.u32 0)
        -- inner loop state facts
        have h43_0 : loc43 0 = some (.ptr mp q) := by
          have h41 : loc41 0 = loc' 0 := by
            show (loc'.upd 4 (.int IntTy.i32 0)) 0 = loc' 0
            simp [Locals.upd]
          have h43 : loc43 0 = loc41 0 := by
            show (loc41.upd 3 (.int IntTy.u32 0)) 0 = loc41 0
            simp [Locals.upd]
          rw [h43, h41]; exact hl0
        have h43_2 : loc43 2 = some (.int IntTy.u32 k) := by
          have h41 : loc41 2 = loc' 2 := by
            show (loc'.upd 4 (.int IntTy.i32 0)) 2 = loc' 2
            simp [Locals.upd]
          have h43 : loc43 2 = loc41 2 := by
            show (loc41.upd 3 (.int IntTy.u32 0)) 2 = loc41 2
            simp [Locals.upd]
          rw [h43, h41]; exact hl2
        have h43_3 : loc43 3 = some (.int IntTy.u32 0) := Locals.upd_same loc41 3 _
        have h43_4 : loc43 4 = some (boolVal false) := by
          have h3 : loc43 4 = loc41 4 := by
            show (loc41.upd 3 (.int IntTy.u32 0)) 4 = loc41 4
            simp [Locals.upd]
          have h4 : loc41 4 = some (.int IntTy.i32 0) := Locals.upd_same loc' 4 _
          rw [h3, h4]; rfl
        have hreqk := hreqstr k hklt
        have hinner := modelInner_exs loc43 m mp q ro blk reqblk usedblk used
          (req[k]'hklt) reqb usedb k h43_0 hm hblk (hreqptr (by omega)) hreqb hmreqb
          husedptr husedb hmusedb husedcount husedlen h43_2 h43_3 h43_4
          (hreqq k hklt) hreqk husedq husedstr
        obtain ⟨s3, hinnerEx, hmem3, hro3, h0_3, h1_3, h2_3, h4_3⟩ := hinner
        rcases s3 with ⟨l3, mm3, rr3⟩
        simp only at hmem3 hro3
        cases hmem3
        cases hro3
        -- evaluate the flag-if on l3
        have hfoundEq : used.any (fun y => decide ((req[k]'hklt) = y))
            = used.contains (req[k]'hklt) :=
          any_decide_eq_contains used (req[k]'hklt)
        let foundAll : Bool := used.any (fun y => decide ((req[k]'hklt) = y))
        have h4_3' : l3 4 = some (boolVal foundAll) := h4_3
        have hflagEv : EvE Gen.prog ⟨l3, m, ro⟩
            (.un .lnot IntTy.i32 (.var 4)) (boolVal (!foundAll)) :=
          evLnotI32Bool l3 m ro 4 foundAll h4_3'
        have h1_3norm : l3 1 = some (.int IntTy.u32
            (0 + (if prefixBad k then 2 ^ 0 else 0))) := by
          have h31 : l3 1 = loc43 1 := h1_3
          have h413 : loc43 1 = loc41 1 := by
            show (loc41.upd 3 (.int IntTy.u32 0)) 1 = loc41 1
            simp [Locals.upd]
          have h411 : loc41 1 = loc' 1 := by
            show (loc'.upd 4 (.int IntTy.i32 0)) 1 = loc' 1
            simp [Locals.upd]
          rw [h31, h413, h411]; exact hl1
        have hflagEx := exs_set_flag_or l3 m ro 0 0 (prefixBad k) (!foundAll)
          (.un .lnot IntTy.i32 (.var 4)) hflagEv h1_3norm (by decide) (by decide)
        let l4 : Locals := l3.upd 1 (.int IntTy.u32
          (0 + (if (prefixBad k || !foundAll) then 2 ^ 0 else 0)))
        have hflagEx' : ExS Gen.prog ⟨l3, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.var 4)) (flagStmt 0) .skip) .normal
            ⟨l4, m, ro⟩ := hflagEx
        -- step set 2
        have h42 : l4 2 = some (.int IntTy.u32 k) := by
          have h42a : l4 2 = l3 2 := by
            show (l3.upd 1 (.int IntTy.u32
              (0 + (if (prefixBad k || !foundAll) then 2 ^ 0 else 0)))) 2 = l3 2
            simp [Locals.upd]
          have h32 : l3 2 = loc43 2 := h2_3
          rw [h42a, h32]; exact h43_2
        have hstep := u32IncVar_exs l4 m ro 2 k h42 hk1lt
        let l5 : Locals := l4.upd 2 (.int IntTy.u32 (k + 1))
        -- invariant for next iteration
        have hboolstep : (prefixBad k || !foundAll) = prefixBad (k + 1) := by
          show ((req.take k).any bad || !used.any (fun y => decide ((req[k]'hklt) = y)))
            = (req.take (k + 1)).any bad
          rw [any_take_succ req k hklt bad, hfoundEq]
        have hl5_0 : l5 0 = some (.ptr mp q) := by
          have h41 : l4 0 = l3 0 := by
            show (l3.upd 1 (.int IntTy.u32
              (0 + (if (prefixBad k || !foundAll) then 2 ^ 0 else 0)))) 0 = l3 0
            simp [Locals.upd]
          have h51 : l5 0 = l4 0 := by
            show (l4.upd 2 (.int IntTy.u32 (k + 1))) 0 = l4 0
            simp [Locals.upd]
          have h30 : l3 0 = loc43 0 := h0_3
          rw [h51, h41, h30]; exact h43_0
        have hl5_1 : l5 1 = some (.int IntTy.u32
            (0 + (if prefixBad (k + 1) then 2 ^ 0 else 0))) := by
          have h51 : l5 1 = l4 1 := by
            show (l4.upd 2 (.int IntTy.u32 (k + 1))) 1 = l4 1
            simp [Locals.upd]
          have h41 : l4 1 = some (.int IntTy.u32
              (0 + (if (prefixBad k || !foundAll) then 2 ^ 0 else 0))) :=
            Locals.upd_same l3 1 _
          rw [h51, h41, hboolstep]
        have hl5_2 : l5 2 = some (.int IntTy.u32 (k + 1)) :=
          Locals.upd_same l4 2 _
        obtain ⟨s', hrec, hmem', hro', h0s, h1s⟩ :=
          ih (k + 1) l5 (by omega) (by omega) hl5_0 hl5_1 hl5_2
        have hbodyEx : ExS Gen.prog ⟨loc', m, ro⟩ modelOuterBody .normal
            ⟨l4, m, ro⟩ :=
          ExS.seq hset4 (ExS.seq (ExS.seq hset3 hinnerEx) hflagEx')
        have hloopBody := ExS.ite (bc := true) hcond htr
          (a := modelOuterBody) (b := .brk) hbodyEx
        have hloop := ExS.loop_next hloopBody (Or.inl rfl) hstep hrec
        exact ⟨s', hloop, hmem', hro', h0s, h1s⟩
      · have hCfalse : decide (k < req.length) = false := Bool.eq_false_iff.mpr hC
        have htr : truthy (boolVal (decide (k < req.length))) = .ok false := by
          rw [hCfalse]; exact truthy_boolVal false
        have hnotlt : ¬ k < req.length := fun h => hC (decide_eq_true_eq.mpr h)
        have hklen : k = req.length := by omega
        have hprefEq : prefixBad k = req.any bad := by
          show (req.take k).any bad = req.any bad
          rw [hklen, take_length_eq_gen]
        have hbody := ExS.ite (bc := false) hcond htr
          (a := modelOuterBody) (b := .brk) ExS.brk
        have hloop := ExS.loop_brk
          (step := (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
            (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1)))))) hbody
        refine ⟨⟨loc', m, ro⟩, hloop, rfl, rfl, ?_, ?_⟩
        · show loc' 0 = loc 0
          rw [hl0, h0]
        · show loc' 1 = some (.int IntTy.u32
            (0 + (if req.any bad then 2 ^ 0 else 0)))
          rw [hl1, hprefEq]
  have hpref0 : prefixBad 0 = false := by
    show (req.take 0).any bad = false
    rfl
  have hl1' : loc 1 = some (.int IntTy.u32
      (0 + (if prefixBad 0 then 2 ^ 0 else 0))) := by
    rw [hpref0]; exact hloc1
  obtain ⟨s', hloop, hmem', hro', h0s, h1s⟩ :=
    aux (req.length - 0) 0 loc (by omega) (by omega) h0 hl1' hloc2
  refine ⟨s', ?_, hmem', hro', h0s, h1s⟩
  rw [modelOuterLoop_eq]
  exact hloop


theorem modelMask_toNat (mo : Model) :
    (Validate.modelMask mo).toNat =
      if mo.extensionsRequired.any (fun e => !(mo.extensionsUsed.contains e))
        then 1 else 0 := by
  unfold Validate.modelMask
  cases h : mo.extensionsRequired.any (fun e => !(mo.extensionsUsed.contains e)) <;>
    simp [Validate.flag, h, bit0_toNat]

theorem model_mask_correct (loc : Locals) (m : Mem) (mp : Nat) (q : Nat) (ro : Bool)
    (blk reqblk usedblk : Block) (mo : Model) (reqb usedb : Loc)
    (h0 : loc 0 = some (.ptr mp q)) (hm : m mp = some blk)
    (hblk : q + 324 ≤ blk.length)
    (hreqptr : 0 < mo.extensionsRequired.length → List.take 8 (List.drop (q + 312) blk) = encodeLE 8 (ptrPack (.ptr reqb.b reqb.o)))
    (hreqb : reqb.Ok) (hmreqb : m reqb.b = some reqblk)
    (husedptr : 0 < mo.extensionsUsed.length → List.take 8 (List.drop (q + 296) blk) = encodeLE 8 (ptrPack (.ptr usedb.b usedb.o)))
    (husedb : usedb.Ok) (hmusedb : m usedb.b = some usedblk)
    (hreqcount : List.take 4 (List.drop (q + 320) blk) =
      encodeLE 4 mo.extensionsRequired.length)
    (husedcount : List.take 4 (List.drop (q + 304) blk) =
      encodeLE 4 mo.extensionsUsed.length)
    (hreqlen : mo.extensionsRequired.length < 4294967296)
    (husedlen : mo.extensionsUsed.length < 4294967296)
    (hreqq : ∀ i (hi : i < mo.extensionsRequired.length),
      reqb.o + i * 16 + 16 ≤ reqblk.length)
    (hreqstr : ∀ i (hi : i < mo.extensionsRequired.length),
      StrAt m reqblk (reqb.o + i * 16) (mo.extensionsRequired[i]'hi))
    (husedq : ∀ j (hj : j < mo.extensionsUsed.length),
      usedb.o + j * 16 + 16 ≤ usedblk.length)
    (husedstr : ∀ j (hj : j < mo.extensionsUsed.length),
      StrAt m usedblk (usedb.o + j * 16) (mo.extensionsUsed[j]'hj)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_model_mask.body
      (.ret (some (.int IntTy.u32 (Validate.modelMask mo).toNat))) s' ∧
      s'.mem = m ∧ s'.ro = ro ∧
      s'.locals 1 = some (.int IntTy.u32 (Validate.modelMask mo).toNat) := by
  let bad : Bytes → Bool := fun e => !(mo.extensionsUsed.contains e)
  let rFinal : Nat := 0 + (if mo.extensionsRequired.any bad then 2 ^ 0 else 0)
  let I1 : Locals := loc.upd 1 (.int IntTy.u32 0)
  let S2 : Locals := I1.upd 2 (.int IntTy.u32 0)
  have hset1 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨I1, m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hset2 : ExS Gen.prog ⟨I1, m, ro⟩
      (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨S2, m, ro⟩ :=
    ExS.set (i := 2) (EvE.cast (EvE.const (.int IntTy.i32 0))
      (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  have hS2_0 : S2 0 = some (.ptr mp q) := by
    simp [S2, I1, Locals.upd, h0]
  have hS2_1 : S2 1 = some (.int IntTy.u32 0) := by
    show (I1.upd 2 (.int IntTy.u32 0)) 1 = _
    rw [show (I1.upd 2 (.int IntTy.u32 0)) 1 = I1 1 from by simp [Locals.upd]]
    exact Locals.upd_same loc 1 _
  have hS2_2 : S2 2 = some (.int IntTy.u32 0) := Locals.upd_same I1 2 _
  obtain ⟨s', hloopEx, hmem', hro', h0s, h1s⟩ :=
    modelOuter_exs S2 m mp q ro blk reqblk usedblk mo.extensionsRequired mo.extensionsUsed
      reqb usedb hS2_0 hm hblk hreqptr hreqb hmreqb husedptr husedb hmusedb
      hreqcount husedcount hreqlen husedlen hreqq hreqstr husedq husedstr
      hS2_2 hS2_1
  have h1s' : s'.locals 1 = some (.int IntTy.u32 rFinal) := by
    show s'.locals 1 = some (.int IntTy.u32
      (0 + (if mo.extensionsRequired.any bad then 2 ^ 0 else 0)))
    exact h1s
  have hretEv : EvE Gen.prog s' (.var 1) (.int IntTy.u32 rFinal) :=
    EvE.var (p := Gen.prog) (s := s') (i := 1) h1s'
  have hretEx : ExS Gen.prog s' (.ret (some (.var 1)))
      (.ret (some (.int IntTy.u32 rFinal))) s' := ExS.ret hretEv
  have hbody := ExS.seq hset1 <| ExS.seq (ExS.seq hset2 hloopEx) hretEx
  have hvFinal : rFinal = (Validate.modelMask mo).toNat := by
    show 0 + (if mo.extensionsRequired.any bad then 2 ^ 0 else 0) = _
    rw [modelMask_toNat mo]
    cases h : mo.extensionsRequired.any bad <;> simp [bad, h]
  rw [hvFinal] at hbody h1s'
  refine ⟨s', ?_, hmem', hro', h1s'⟩
  simpa [Gen.tg3__spec_model_mask, IntTy.u32, IntTy.i32] using hbody

end GlTF.C.Proofs
