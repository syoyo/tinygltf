/-
  T2: validation masks and verdicts.
-/
import GlTF.C.Proofs.T3
import GlTF.Validate

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! ## Generic struct-field load -/

/-- Load an integer field through a pointer held in local `i`. -/
theorem varLoad (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (fblk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some fblk)
    (o : Nat) (t : IntTy) (w : Nat) (hw : t.width / 8 = w) (ho : q + o + w ≤ fblk.length)
    (v : Nat) (hv : v < 256 ^ w)
    (he : List.take w (List.drop (q + o) fblk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load (Ty.int t) (.field (.var i) o)) (.int t v) := by
  refine EvE.of_eq 25 (fun n => ?_)
  simp [Gen.prog, evalExpr, evalBin, evalBinInt, binInt, load, readBytes, ptrAddN, decodeLE_encodeLE,
    IntTy.toInt, IntTy.bytes, Ty.size, Nat.mod_eq_of_lt, isPtr, ptrEq, C.guard, hp, hm,
    show q + o ≤ fblk.length by omega, ho, hw, hv, Nat.mod_eq_of_lt hv, he,
    show t.width / 8 = w from hw]

/-- Unsigned 64-bit `<`. -/
theorem evLtU64 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.u64 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.u64 b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .lt (some IntTy.u64) aE bE) (boolVal (a < b)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, boolVal]

/-- `(uint32_t)x` where `x` is already a `u32`. -/
theorem evCastU32 (loc : Locals) (m : Mem) (ro : Bool) (n : Nat) (e : Expr)
    (hn : n < 4294967296) (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.u32 n)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 e) (.int IntTy.u32 n) := by
  refine EvE.cast h ?_
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hn]

/-- Unsigned 32-bit `|`. -/
theorem evOrU32 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.u32 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.u32 b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .bor (some IntTy.u32) aE bE) (.int IntTy.u32 (a ||| b)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus]

/-- Unsigned 32-bit `<<`. -/
theorem evShlU32 (loc : Locals) (m : Mem) (ro : Bool) (a k : Nat) (aE kE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.u32 a))
    (hk : EvE Gen.prog ⟨loc, m, ro⟩ kE (.int IntTy.i32 k))
    (hk31 : k < 2147483648) (hk32 : k < 32) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .shl (some IntTy.u32) aE kE)
      (.int IntTy.u32 ((a * 2 ^ k) % 4294967296)) := by
  refine EvE.bin ha hk ?_
  have hki : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31' : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hki, hk31', hk32, show (k : Int) < 32 from by omega, guard]

/-! ## `tg3__spec_buffer_mask` -/

theorem bufferMask_toNat (b : Buffer) :
    (Validate.bufferMask b).toNat = if b.byteLength < 1 then 1 else 0 := by
  unfold Validate.bufferMask Validate.flag Validate.bit
  by_cases h : b.byteLength < 1 <;> simp [h]



/-! ## `tg3__spec_buffer_mask` -/

theorem buffer_mask_correct (loc : Locals) (m : Mem) (bp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (b : Buffer)
    (h0 : loc 0 = some (.ptr bp q)) (hm : m bp = some blk)
    (hblk : q + 24 ≤ blk.length)
    (hlen : List.take 8 (List.drop (q + 16) blk) = encodeLE 8 b.byteLength.toNat) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_buffer_mask.body
      (.ret (some (.int IntTy.u32 (Validate.bufferMask b).toNat)))
      ⟨loc.upd 1 (.int IntTy.u32 (Validate.bufferMask b).toNat), m, ro⟩ := by
  have hload : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.load (Ty.int IntTy.u64) (.field (.var 0) 16)) (.int IntTy.u64 b.byteLength.toNat) :=
    varLoad (loc.upd 1 (.int IntTy.u32 0)) m ro 0 bp q blk (by simp [h0]) hm 16 IntTy.u64 8
      (by rfl) (by omega) b.byteLength.toNat (by simpa using UInt64.toNat_lt b.byteLength) hlen
  have hlt : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
      (.bin .lt (some IntTy.u64)
        (.load (Ty.int IntTy.u64) (.field (.var 0) 16))
        (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (boolVal (b.byteLength.toNat < 1)) :=
    evLtU64 (loc.upd 1 (.int IntTy.u32 0)) m ro _ 1 _ _ hload
      (evCastU64U32 (loc.upd 1 (.int IntTy.u32 0)) m ro 1 (by decide))
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  by_cases hc : b.byteLength < 1
  · have hc' : b.byteLength.toNat < 1 := UInt64.lt_iff_toNat_lt.mp hc
    have hspec : (Validate.bufferMask b).toNat = 1 := by
      rw [bufferMask_toNat]; simp [hc]
    rw [hspec]
    -- then-branch
    have hvar : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ (.var 1)
        (.int IntTy.u32 0) := EvE.var (by simp)
    have hcast1 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.cast IntTy.u32 (.var 1)) (.int IntTy.u32 0) :=
      evCastU32 (loc.upd 1 (.int IntTy.u32 0)) m ro 0 (.var 1) (by decide) hvar
    have hshl : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))
        (.int IntTy.u32 1) := by
      have h := evShlU32 (loc.upd 1 (.int IntTy.u32 0)) m ro 1 0
        (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0))
        (EvE.const _) (EvE.const _) (by decide) (by decide)
      simpa using h
    have hcast2 : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.cast IntTy.u32
          (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0))))
        (.int IntTy.u32 1) := by
      refine EvE.cast hshl ?_
      simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt (by decide : 1 < 4294967296)]
    have hor : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 1))
          (.cast IntTy.u32
            (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))))
        (.int IntTy.u32 1) := by
      have h := evOrU32 (loc.upd 1 (.int IntTy.u32 0)) m ro 0 1
        (.cast IntTy.u32 (.var 1))
        (.cast IntTy.u32
          (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0))))
        hcast1 hcast2
      simpa [show (0 ||| 1) = 1 from by decide] using h
    have hset1 : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.set 1 (.cast IntTy.u32
          (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 1))
            (.cast IntTy.u32
              (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))))))
        .normal ⟨(loc.upd 1 (.int IntTy.u32 0)).upd 1 (.int IntTy.u32 1), m, ro⟩ := by
      have hcastOut : EvE Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
          (.cast IntTy.u32
            (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 1))
              (.cast IntTy.u32
                (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0))))))
          (.int IntTy.u32 1) :=
        evCastU32 (loc.upd 1 (.int IntTy.u32 0)) m ro 1 _ (by decide) hor
      exact ExS.set hcastOut
    have hite : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.ite (.bin .lt (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 16))
            (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
          (.set 1 (.cast IntTy.u32
            (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 1))
              (.cast IntTy.u32
                (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))))))
          .skip) .normal
        ⟨(loc.upd 1 (.int IntTy.u32 0)).upd 1 (.int IntTy.u32 1), m, ro⟩ :=
      ExS.ite (bc := true) hlt (by simp [truthy, boolVal, hc']) hset1
    have hret : ExS Gen.prog ⟨(loc.upd 1 (.int IntTy.u32 0)).upd 1 (.int IntTy.u32 1), m, ro⟩
        (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 1)))
        ⟨(loc.upd 1 (.int IntTy.u32 0)).upd 1 (.int IntTy.u32 1), m, ro⟩ :=
      ExS.ret (EvE.var (by simp))
    have hbody := ExS.seq hset0 (ExS.seq hite hret)
    simpa [Gen.tg3__spec_buffer_mask, Locals.upd_upd, IntTy.u32, IntTy.i32, IntTy.u64] using hbody
  · have hc' : ¬ b.byteLength.toNat < 1 := by
      intro h; exact hc (UInt64.lt_iff_toNat_lt.mpr h)
    have hspec : (Validate.bufferMask b).toNat = 0 := by
      rw [bufferMask_toNat]; simp [hc]
    rw [hspec]
    have hite : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.ite (.bin .lt (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 16))
            (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
          (.set 1 (.cast IntTy.u32
            (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 1))
              (.cast IntTy.u32
                (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))))))
          .skip) .normal ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
      ExS.ite (bc := false) hlt (by simp [truthy, boolVal, hc']) ExS.skip
    have hret : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩
        (.ret (some (.var 1))) (.ret (some (.int IntTy.u32 0)))
        ⟨loc.upd 1 (.int IntTy.u32 0), m, ro⟩ :=
      ExS.ret (EvE.var (by simp))
    have hbody := ExS.seq hset0 (ExS.seq hite hret)
    simpa [Gen.tg3__spec_buffer_mask, IntTy.u32, IntTy.i32, IntTy.u64] using hbody

/-! ## u32 / i32 comparison helpers -/

theorem evalBin_ne_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .ne (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a ≠ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_lt_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .lt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a < c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_gt_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .gt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a > c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_band_u32 (a c : Nat) :
    evalBin .band (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (.int IntTy.u32 (a &&& c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32]

theorem evalBin_ne_i32 (a c : Nat) (ha : a < 4294967296) (hc : c < 2147483648) :
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (a ≠ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, boolVal]
  by_cases ha31 : 2147483648 ≤ a
  · have hc31 : ¬ 2147483648 ≤ c := by omega
    have hne : a ≠ c := by omega
    have hne' : (a : Int) - 4294967296 ≠ (c : Int) := by omega
    simp [ha31, hc31, hne, hne']
  · have hc31 : ¬ 2147483648 ≤ c := by omega
    by_cases h : a = c
    · subst h; simp
    · have h' : (a : Int) ≠ (c : Int) := by omega
      simp [ha31, hc31, h, h']

theorem evalBin_eq_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .eq (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a = c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem skinMask_toNat (s : Skin) :
    (Validate.skinMask s).toNat = if s.joints.isEmpty then 1 else 0 := by
  unfold Validate.skinMask Validate.flag Validate.bit
  by_cases h : s.joints.isEmpty <;> simp [h]

/-! ## `tg3__spec_skin_mask` -/

theorem skin_mask_correct (loc : Locals) (m : Mem) (sp : Nat) (q : Nat) (ro : Bool) (blk : Block)
    (s : Skin)
    (h0 : loc 0 = some (.ptr sp q)) (hm : m sp = some blk)
    (hblk : q + 36 ≤ blk.length) (hcount : s.joints.length < 4294967296)
    (hlen : List.take 4 (List.drop (q + 32) blk) = encodeLE 4 s.joints.length) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_skin_mask.body
      (.ret (some (.int IntTy.u32 (Validate.skinMask s).toNat))) ⟨loc, m, ro⟩ := by
  have hload : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var 0) 32)) (.int IntTy.u32 s.joints.length) :=
    varLoad loc m ro 0 sp q blk h0 hm 32 IntTy.u32 4 (by rfl) (by omega)
      s.joints.length (by simpa using hcount) hlen
  have heq : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 32))
        (.const (.int IntTy.u32 0))) (boolVal (s.joints.length = 0)) :=
    EvE.bin hload (EvE.const _) (evalBin_eq_u32 s.joints.length 0 hcount (by decide))
  rw [skinMask_toNat]
  by_cases h : s.joints.length = 0
  · have his : s.joints.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr h
    rw [his]
    have hshl : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))
        (.int IntTy.u32 1) := by
      have h := evShlU32 loc m ro 1 0 (.const (.int IntTy.u32 1))
        (.const (.int IntTy.i32 0)) (EvE.const _) (EvE.const _) (by decide) (by decide)
      simpa using h
    have hcond : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.u32)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 32))
            (.const (.int IntTy.u32 0)))
          (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.u32 0))) (.int IntTy.u32 1) :=
      EvE.cond (bc := true) heq (by simp [truthy, boolVal, h]) hshl
    exact ExS.ret hcond
  · have his : s.joints.isEmpty = false := by
      cases hh : s.joints.isEmpty <;> simp_all [List.isEmpty_iff_length_eq_zero]
    rw [his]
    have hcond : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.u32)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 32))
            (.const (.int IntTy.u32 0)))
          (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.u32 0))) (.int IntTy.u32 0) :=
      EvE.cond (bc := false) heq (by simp [truthy, boolVal, h]) (EvE.const _)
    exact ExS.ret hcond

/-! ## `Int32`/`UInt32` bit-pattern bridging -/

theorem wrap32_eq_iff (x : Int32) (c : Nat) (hc : c < 4294967296) :
    GlTF.wrap32 x = c ↔ x = Int32.ofNat c := by
  constructor
  · intro h
    have hb : x.toBitVec = (Int32.ofNat c).toBitVec := by
      apply BitVec.toNat_inj.mp
      simpa [GlTF.wrap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] using h
    exact Int32.toBitVec_inj.mp hb
  · intro h; subst h; simp [GlTF.wrap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem u32_bne_zero (a : UInt32) : (a != 0) = (a.toNat != 0) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne]
  constructor
  · intro h hh; exact h (UInt32.toNat_inj.mp hh)
  · intro h he; exact h (by rw [he]; rfl)

theorem u32_and3_bne (a : UInt32) : (a &&& 3 != 0) = (a.toNat &&& 3 != 0) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne]
  constructor
  · intro h hh; exact h (UInt32.toNat_inj.mp (by simpa [UInt32.toNat_and] using hh))
  · intro h he; exact h (by simpa [UInt32.toNat_and] using congrArg UInt32.toNat he)

theorem i32_bne_ofNat (t : Int32) (c : Nat) (hc : c < 4294967296) :
    (t != Int32.ofNat c) = (GlTF.wrap32 t != c) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne]
  constructor
  · intro h hw; exact h ((wrap32_eq_iff t c hc).mp hw)
  · intro h hw
    exact h (by rw [hw]; exact (wrap32_eq_iff (Int32.ofNat c) c hc).mpr rfl)

/-! #### bridge lemmas -/

theorem w32 (ix : Int32) : GlTF.wrap32 ix < 4294967296 := ix.toBitVec.isLt

theorem toInt_i32_wrap32 (n : Nat) (hn : n < 4294967296) :
    IntTy.toInt IntTy.i32 n = (BitVec.ofNat 32 n).toInt := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus, BitVec.toInt, hn]
  by_cases h : n ≥ 2 ^ (32 - 1)
  · have h2 : ¬ 2 * n < 4294967296 := by omega
    simp [h, h2, Nat.mod_eq_of_lt hn]; omega
  · have h2 : 2 * n < 4294967296 := by omega
    simp [h, h2, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 4294967296)]
    omega

theorem toInt_i32_wrap32' (ix : Int32) :
    IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = ix.toInt := by
  rw [toInt_i32_wrap32 _ (w32 ix)]
  simp [GlTF.wrap32, BitVec.ofNat_toNat]

theorem toInt_i32_zero : IntTy.toInt IntTy.i32 0 = 0 := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus]

theorem toInt_i32_eq (n : Nat) (hn : n < 4294967296) :
    IntTy.toInt IntTy.i32 n =
      if n < 2147483648 then (n : Int) else (n : Int) - 4294967296 := by
  simp only [IntTy.toInt, IntTy.i32, IntTy.modulus, Nat.reduceSub]
  by_cases h : 2147483648 ≤ n <;> simp [h] <;> omega

theorem wrap_u32_toInt_i32 (n : Nat) (hn : n < 4294967296) :
    IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i32 n) = n := by
  rw [IntTy.wrap, IntTy.modulus, toInt_i32_eq n hn]
  simp only [IntTy.u32, Nat.reducePow]
  by_cases h : n < 2147483648
  · simp only [h, ↓reduceIte]
    change ((n : Int) % (4294967296 : Int)).toNat = n
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · simp only [h, ↓reduceIte]
    change (((n : Int) - 4294967296) % (4294967296 : Int)).toNat = n
    have hmod : ((n : Int) - 4294967296) % (4294967296 : Int) = (n : Int) % (4294967296 : Int) := by
      simp
    rw [hmod, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem int32_toInt_eq (ix : Int32) :
    ix.toInt = if GlTF.wrap32 ix < 2147483648 then (GlTF.wrap32 ix : Int)
               else (GlTF.wrap32 ix : Int) - 4294967296 := by
  have h := toInt_i32_wrap32' ix
  rw [toInt_i32_eq _ (w32 ix)] at h
  exact h.symm

theorem wrap32_eq_of_nonneg (ix : Int32) (h : 0 ≤ ix.toInt) :
    (GlTF.wrap32 ix : Int) = ix.toInt := by
  have hw := w32 ix
  rw [int32_toInt_eq ix] at h ⊢
  by_cases hc : GlTF.wrap32 ix < 2147483648
  · simp [hc]
  · simp [hc]; omega

theorem wrap32_eq_max (ix : Int32) :
    (GlTF.wrap32 ix = 4294967295) ↔ (ix = -1) := by
  constructor
  · intro h
    apply Int32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [GlTF.wrap32] at h
    simp [h]
  · intro h; subst h; decide

/-! #### integer comparison / arithmetic evaluation lemmas -/

theorem evalBin_ge_i32_toInt (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a ≥ IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_eq_i32_gen (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a = IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem toInt_eq_neg_one (n : Nat) (hn : n < 4294967296) :
    (IntTy.toInt IntTy.i32 n = -1) ↔ (n = 4294967295) := by
  rw [toInt_i32_eq n hn]
  by_cases h : n < 2147483648 <;> simp [h] <;> omega

theorem int32_toInt_neg_one (ix : Int32) : ix.toInt = -1 ↔ ix = -1 := by
  rw [← toInt_i32_wrap32' ix, toInt_eq_neg_one _ (w32 ix), wrap32_eq_max]

theorem evalBin_gt_u64 (a c : Nat) (ha : a < 18446744073709551616) (hc : c < 18446744073709551616) :
    evalBin .gt (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a > c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_le_u64 (a c : Nat) (ha : a < 18446744073709551616) (hc : c < 18446744073709551616) :
    evalBin .le (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a ≤ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_sub_u64 (a b : Nat) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    evalBin .sub (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (if b ≤ a then a - b else a + 18446744073709551616 - b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalBin_add_u64' (a b : Nat) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 ((a + b) % 18446744073709551616)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalUn_neg_i32_one :
    evalUn .neg IntTy.i32 (.int IntTy.i32 1) = .ok (.int IntTy.i32 4294967295) := by
  have h1 : IntTy.toInt IntTy.i32 1 = 1 := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
  have hir : IntTy.inRange IntTy.i32 (-1) := by decide
  have hw : IntTy.wrap IntTy.i32 (-1) = 4294967295 := by decide
  simp [evalUn, arith, intOf, h1, hir, hw]

/-- Casting an i32 with pattern `n < 2^32` to u32 keeps the pattern. -/
theorem evCastI32ToU32 (loc : Locals) (m : Mem) (ro : Bool) (n : Nat) (e : Expr)
    (hn : n < 4294967296) (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 n)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 e) (.int IntTy.u32 n) := by
  refine EvE.cast h ?_
  rw [show evalCast IntTy.u32 (.int IntTy.i32 n)
        = .ok (.int IntTy.u32 (IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i32 n))) from by
      simp [evalCast, IntTy.i32]]
  rw [wrap_u32_toInt_i32 n hn]


/-! #### `tg3__idx_ok` -/

theorem evIdxOkCond (loc : Locals) (m : Mem) (ro : Bool) (ix : Int32) (cnt : Nat)
    (hcnt : cnt < 4294967296)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ix)))
    (h1 : loc 1 = some (.int IntTy.u32 cnt)) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.land (.bin .ge (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 0)) (.var 1)))
      (boolVal (GlTF.validIdx ix cnt)) := by
  have hge : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ge (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
      (boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) ≥ IntTy.toInt IntTy.i32 0)) :=
    EvE.bin (EvE.var h0) (EvE.const _) (evalBin_ge_i32_toInt _ 0 (w32 ix) (by decide))
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 (.var 0))
      (.int IntTy.u32 (GlTF.wrap32 ix)) :=
    evCastI32ToU32 loc m ro _ (.var 0) (w32 ix) (EvE.var h0)
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 0)) (.var 1))
      (boolVal (GlTF.wrap32 ix < cnt)) :=
    EvE.bin hcast (EvE.var h1) (evalBin_lt_u32 _ cnt (w32 ix) hcnt)
  by_cases hA : 0 ≤ ix.toInt
  · have hge_true : IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) ≥ IntTy.toInt IntTy.i32 0 := by
      rw [toInt_i32_wrap32' ix, toInt_i32_zero]; exact hA
    have hweq : (GlTF.wrap32 ix : Int) = ix.toInt := wrap32_eq_of_nonneg ix hA
    by_cases hB : ix.toInt < (cnt : Int)
    · have hlt_true : GlTF.wrap32 ix < cnt := by omega
      have hspec : GlTF.validIdx ix cnt = true := by
        unfold GlTF.validIdx; simp [hA, hB]
      rw [hspec]
      exact EvE.land_true hge (by simp [truthy_boolVal, hge_true])
        (by simpa [hlt_true] using hlt) (truthy_boolVal true)
    · have hlt_false : ¬ GlTF.wrap32 ix < cnt := by omega
      have hspec : GlTF.validIdx ix cnt = false := by
        unfold GlTF.validIdx; simp [hA, hB]
      rw [hspec]
      exact EvE.land_true hge (by simp [truthy_boolVal, hge_true])
        (by simpa [hlt_false] using hlt) (truthy_boolVal false)
  · have hge_false : ¬ (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) ≥ IntTy.toInt IntTy.i32 0) := by
      rw [toInt_i32_wrap32' ix, toInt_i32_zero]; omega
    have hspec : GlTF.validIdx ix cnt = false := by
      unfold GlTF.validIdx; simp [hA]
    rw [hspec]
    exact EvE.land_false hge (by simp [truthy_boolVal, hge_false])

theorem idx_ok_correct (loc : Locals) (m : Mem) (ro : Bool) (ix : Int32) (cnt : Nat)
    (hcnt : cnt < 4294967296)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ix)))
    (h1 : loc 1 = some (.int IntTy.u32 cnt)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__idx_ok.body
      (.ret (some (.int IntTy.i32 (if GlTF.validIdx ix cnt then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have h := evIdxOkCond loc m ro ix cnt hcnt h0 h1
  simp only [Gen.tg3__idx_ok]
  exact ExS.ret h

/-! #### `tg3__opt_idx_ok` -/

theorem opt_idx_ok_correct (loc : Locals) (m : Mem) (ro : Bool) (ix : Int32) (cnt : Nat)
    (hcnt : cnt < 4294967296)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ix)))
    (h1 : loc 1 = some (.int IntTy.u32 cnt)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__opt_idx_ok.body
      (.ret (some (.int IntTy.i32 (if GlTF.validOptIdx ix cnt then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hneg : EvE Gen.prog ⟨loc, m, ro⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 4294967295) := EvE.un (EvE.const _) evalUn_neg_i32_one
  have hbin := evalBin_eq_i32_gen (GlTF.wrap32 ix) 4294967295 (w32 ix) (by decide)
  have heq : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.i32) (.var 0) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = IntTy.toInt IntTy.i32 4294967295)) :=
    EvE.bin (EvE.var h0) hneg hbin
  have heq_val : (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = IntTy.toInt IntTy.i32 4294967295)
      ↔ (GlTF.wrap32 ix = 4294967295) := by
    have h2 : IntTy.toInt IntTy.i32 4294967295 = -1 := by
      rw [toInt_i32_eq _ (by decide)]
      decide
    rw [toInt_i32_wrap32' ix, h2, int32_toInt_neg_one, wrap32_eq_max]
  have hbody : Gen.tg3__opt_idx_ok.body = .ret (some (.lor
      (.bin .eq (some IntTy.i32) (.var 0) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (.land (.bin .ge (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 0)) (.var 1))))) := rfl
  rw [hbody]
  by_cases hIsNeg : ix = -1
  · have hne : GlTF.wrap32 ix = 4294967295 := (wrap32_eq_max ix).mpr hIsNeg
    have htrue : IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = IntTy.toInt IntTy.i32 4294967295 :=
      heq_val.mpr hne
    have hlor : EvE Gen.prog ⟨loc, m, ro⟩
        (.lor
          (.bin .eq (some IntTy.i32) (.var 0) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
          (.land (.bin .ge (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
            (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 0)) (.var 1))))
        (boolVal true) :=
      EvE.lor_true heq (by simp [truthy_boolVal, htrue])
    have hspec : GlTF.validOptIdx ix cnt = true := by
      unfold GlTF.validOptIdx
      simp [hIsNeg]
    rw [hspec]
    exact ExS.ret hlor
  · have hfalse : ¬ (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = IntTy.toInt IntTy.i32 4294967295) :=
      fun hh => hIsNeg ((wrap32_eq_max ix).mp (heq_val.mp hh))
    have hlor : EvE Gen.prog ⟨loc, m, ro⟩
        (.lor
          (.bin .eq (some IntTy.i32) (.var 0) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
          (.land (.bin .ge (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
            (.bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 0)) (.var 1))))
        (boolVal (GlTF.validIdx ix cnt)) :=
      EvE.lor_false heq (by simp [truthy_boolVal, hfalse])
        (evIdxOkCond loc m ro ix cnt hcnt h0 h1) (truthy_boolVal _)
    have hspec : GlTF.validOptIdx ix cnt = GlTF.validIdx ix cnt := by
      unfold GlTF.validOptIdx
      simp [hIsNeg]
    rw [hspec]
    exact ExS.ret hlor

/-! #### `tg3__range_fits` -/

theorem range_fits_correct (loc : Locals) (m : Mem) (off len cap : Nat)
    (hoff : off < 18446744073709551616) (hlen : len < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (h0 : loc 0 = some (.int IntTy.u64 off))
    (h1 : loc 1 = some (.int IntTy.u64 len))
    (h2 : loc 2 = some (.int IntTy.u64 cap)) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__range_fits.body
      (.ret (some (.int IntTy.i32 (if Validate.fits off len cap then 1 else 0))))
      ⟨loc, m, false⟩ := by
  have hsub : EvE Gen.prog ⟨loc, m, false⟩
      (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1))
      (.int IntTy.u64 (18446744073709551615 - len)) := by
    have h := EvE.bin (EvE.const _) (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) h1)
      (evalBin_sub_u64 18446744073709551615 len (by decide) hlen)
    have hv : (if len ≤ 18446744073709551615 then 18446744073709551615 - len
              else 18446744073709551615 + 18446744073709551616 - len)
        = 18446744073709551615 - len := (ite_eq_left (by omega))
    simpa [hv] using h
  have hgt : EvE Gen.prog ⟨loc, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 0)
        (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
      (boolVal (off > 18446744073709551615 - len)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) hsub (evalBin_gt_u64 off _ hoff (by omega))
  have hbody : Gen.tg3__range_fits.body =
      (.seq (.ite (.bin .gt (some IntTy.u64) (.var 0)
                    (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
                   (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.bin .le (some IntTy.u64)
              (.bin .add (some IntTy.u64) (.var 0) (.var 1)) (.var 2))))) := rfl
  rw [hbody]
  by_cases hov : off > 18446744073709551615 - len
  · have htruth : truthy (boolVal (decide (off > 18446744073709551615 - len))) = .ok true := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_true_eq.mpr hov)
    have hite : ExS Gen.prog ⟨loc, m, false⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 0)
                (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
               (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, false⟩ :=
      ExS.ite (bc := true) hgt htruth (ExS.ret (EvE.const _))
    have hnf : Validate.fits off len cap = false := by
      unfold Validate.fits
      simp only [decide_eq_false_iff_not]
      omega
    rw [hnf]
    exact ExS.seq_ret hite
  · have htruth : truthy (boolVal (decide (off > 18446744073709551615 - len))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr hov)
    have hskip : ExS Gen.prog ⟨loc, m, false⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 0)
                (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
               (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, false⟩ :=
      ExS.ite (bc := false) hgt htruth ExS.skip
    have hadd : EvE Gen.prog ⟨loc, m, false⟩
        (.bin .add (some IntTy.u64) (.var 0) (.var 1))
        (.int IntTy.u64 ((off + len) % 18446744073709551616)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) h1) (evalBin_add_u64' off len hoff hlen)
    have hsum : (off + len) % 18446744073709551616 = off + len := by
      rw [Nat.mod_eq_of_lt]; omega
    have hle : EvE Gen.prog ⟨loc, m, false⟩
        (.bin .le (some IntTy.u64)
          (.bin .add (some IntTy.u64) (.var 0) (.var 1)) (.var 2))
        (boolVal (off + len ≤ cap)) := by
      have h := EvE.bin hadd (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 2) h2) (evalBin_le_u64 _ cap (by omega) hcap)
      simpa [hsum] using h
    have hret := ExS.seq hskip (ExS.ret hle)
    have hfit : Validate.fits off len cap = decide (off + len ≤ cap) := rfl
    rw [hfit]
    exact hret

/-! #### `tg3__ct_ok_for_accessor` / `tg3__ct_ok_for_sparse_index` -/

def ctEqExpr (c : Nat) : Expr :=
  .bin .eq (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 c))

theorem toInt_i32_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    (IntTy.toInt IntTy.i32 a = IntTy.toInt IntTy.i32 b) ↔ (a = b) := by
  rw [toInt_i32_eq a ha, toInt_i32_eq b hb]
  by_cases h1 : a < 2147483648 <;> by_cases h2 : b < 2147483648 <;>
    simp [h1, h2] <;> omega

theorem decide_toInt_beq (v c : Nat) (hv : v < 4294967296) (hc : c < 4294967296) :
    decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c) = (v == c) := by
  have h : decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c) = decide (v = c) :=
    decide_eq_decide.mpr (toInt_i32_inj hv hc)
  rw [h]
  rfl

theorem nat_beq_wrap32 (ct : Int32) (c : Nat) (hc : c < 4294967296) :
    (GlTF.wrap32 ct == c) = (ct == Int32.ofNat c) := by
  show decide (GlTF.wrap32 ct = c) = decide (ct = Int32.ofNat c)
  exact decide_eq_decide.mpr (wrap32_eq_iff ct c hc)

theorem evCtChainStep (loc : Locals) (m : Mem) (v : Nat) (hv : v < 4294967296)
    (h0 : loc 0 = some (.int IntTy.i32 v)) :
    ∀ (cs : List Nat), (∀ c ∈ cs, c < 4294967296) →
      ∀ (e : Expr) (b : Bool),
        EvE Gen.prog ⟨loc, m, false⟩ e (boolVal b) →
        EvE Gen.prog ⟨loc, m, false⟩ (cs.foldl (fun e c => .lor e (ctEqExpr c)) e)
          (boolVal (cs.foldl
            (fun b c => b || decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c)) b)) := by
  intro cs
  induction cs with
  | nil => intro _ e b he; simpa using he
  | cons c rest ih =>
    intro hc e b he
    have hc' : c < 4294967296 := hc c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 4294967296 := fun x hx => hc x (List.mem_cons_of_mem c hx)
    have heq : EvE Gen.prog ⟨loc, m, false⟩ (ctEqExpr c)
        (boolVal (decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) (EvE.const _)
        (evalBin_eq_i32_gen v c hv hc')
    have hlor : EvE Gen.prog ⟨loc, m, false⟩ (.lor e (ctEqExpr c))
        (boolVal (b || decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c))) := by
      cases b
      · simp only [Bool.false_or]
        exact EvE.lor_false he (truthy_boolVal false) heq (truthy_boolVal _)
      · simp only [Bool.true_or]
        exact EvE.lor_true he (truthy_boolVal true)
    simpa [List.foldl_cons] using ih hrest _ _ hlor

theorem ct_ok_for_accessor_correct (loc : Locals) (m : Mem) (ct : Int32)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ct))) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__ct_ok_for_accessor.body
      (.ret (some (.int IntTy.i32 (if Validate.validAccessorCT ct then 1 else 0))))
      ⟨loc, m, false⟩ := by
  have hbody : Gen.tg3__ct_ok_for_accessor.body = .ret (some (.lor (.lor (.lor (.lor (.lor
      (ctEqExpr 5120) (ctEqExpr 5121)) (ctEqExpr 5122)) (ctEqExpr 5123)) (ctEqExpr 5125))
      (ctEqExpr 5126))) := rfl
  rw [hbody]
  have hinit : EvE Gen.prog ⟨loc, m, false⟩ (ctEqExpr 5120)
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 5120))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) (EvE.const _)
      (evalBin_eq_i32_gen _ 5120 (w32 ct) (by decide))
  have h := evCtChainStep loc m (GlTF.wrap32 ct) (w32 ct) h0 [5121, 5122, 5123, 5125, 5126]
    (by decide) (ctEqExpr 5120) _ hinit
  have hfold : [5121, 5122, 5123, 5125, 5126].foldl
      (fun b c => b || decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 c))
      (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct) = IntTy.toInt IntTy.i32 5120))
      = Validate.validAccessorCT ct := by
    simp only [List.foldl]
    rw [decide_toInt_beq _ 5120 (w32 ct) (by decide),
      decide_toInt_beq _ 5121 (w32 ct) (by decide),
      decide_toInt_beq _ 5122 (w32 ct) (by decide),
      decide_toInt_beq _ 5123 (w32 ct) (by decide),
      decide_toInt_beq _ 5125 (w32 ct) (by decide),
      decide_toInt_beq _ 5126 (w32 ct) (by decide),
      nat_beq_wrap32 ct 5120 (by decide), nat_beq_wrap32 ct 5121 (by decide),
      nat_beq_wrap32 ct 5122 (by decide), nat_beq_wrap32 ct 5123 (by decide),
      nat_beq_wrap32 ct 5125 (by decide), nat_beq_wrap32 ct 5126 (by decide)]
    simp [Validate.validAccessorCT, CT.byte, CT.ubyte, CT.short, CT.ushort, CT.uint,
      CT.float]
  simp only [hfold] at h
  exact ExS.ret h

theorem ct_ok_for_sparse_index_correct (loc : Locals) (m : Mem) (ct : Int32)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ct))) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__ct_ok_for_sparse_index.body
      (.ret (some (.int IntTy.i32 (if Validate.validSparseIndexCT ct then 1 else 0))))
      ⟨loc, m, false⟩ := by
  have hbody : Gen.tg3__ct_ok_for_sparse_index.body = .ret (some (.lor (.lor
      (ctEqExpr 5121) (ctEqExpr 5123)) (ctEqExpr 5125))) := rfl
  rw [hbody]
  have hinit : EvE Gen.prog ⟨loc, m, false⟩ (ctEqExpr 5121)
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 5121))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) (EvE.const _)
      (evalBin_eq_i32_gen _ 5121 (w32 ct) (by decide))
  have h := evCtChainStep loc m (GlTF.wrap32 ct) (w32 ct) h0 [5123, 5125]
    (by decide) (ctEqExpr 5121) _ hinit
  have hfold : [5123, 5125].foldl
      (fun b c => b || decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 c))
      (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct) = IntTy.toInt IntTy.i32 5121))
      = Validate.validSparseIndexCT ct := by
    simp only [List.foldl]
    rw [decide_toInt_beq _ 5121 (w32 ct) (by decide),
      decide_toInt_beq _ 5123 (w32 ct) (by decide),
      decide_toInt_beq _ 5125 (w32 ct) (by decide),
      nat_beq_wrap32 ct 5121 (by decide), nat_beq_wrap32 ct 5123 (by decide),
      nat_beq_wrap32 ct 5125 (by decide)]
    simp [Validate.validSparseIndexCT, CT.ubyte, CT.ushort, CT.uint]
  simp only [hfold] at h
  exact ExS.ret h

end GlTF.C.Proofs
