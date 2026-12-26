import GlTF.C.Proofs.T3
import GlTF.C.Proofs.T4BignumDiv

/-!
# T7: binary64 classification and JSON real-token non-finite checks

`tg3json__is_nan_bits` (function id 278) and `tg3json__is_inf_bits` (id 279)
classify raw IEEE-754 binary64 bit patterns used by `tg3json__dtoa_c`.
`tg3json__real_token_is_nonfinite` (id 280, extracted from the `TG3JSON_REAL`
case of `tg3json__stringify_value_ex`) checks whether a formatted real token
starts with a non-finite marker (`'n'`, `'N'`, `'i'`, `'I'`), optionally
preceded by `'-'`.

`is_nan_bits_correct` / `is_inf_bits_correct` / `real_token_is_nonfinite_correct`
prove the body contracts (`boolVal b` is the C `int` return `0` or `1`), and
the `_call_dst` corollaries lift them to `.call (some d) ...` statements.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Bitmask predicate for an IEEE-754 binary64 NaN pattern. -/
def isNanBits (bits : Nat) : Bool :=
  decide (bits &&& 0x7ff0000000000000 = 0x7ff0000000000000) &&
  decide (bits &&& 0x000fffffffffffff ≠ 0)

/-- Bitmask predicate for an IEEE-754 binary64 infinity pattern. -/
def isInfBits (bits : Nat) : Bool :=
  decide (bits &&& 0x7fffffffffffffff = 0x7ff0000000000000)

/-- Predicate on the selected first non-sign byte of a formatted real token. -/
def realTokenNonfiniteByte (c : Nat) : Bool :=
  decide (c = 110) || decide (c = 78) || decide (c = 105) || decide (c = 73)

/-- Selected byte (`numbuf[1]` after `'-'`, otherwise `numbuf[0]`). -/
def realTokenByte (b0 b1 : Nat) : Nat := if b0 = 45 then b1 else b0

private theorem truthyBoolVal (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> rfl

private theorem evLorB {s : State} {e1 e2 : Expr} {b1 b2 : Bool}
    (he1 : EvE Gen.prog s e1 (boolVal b1)) (he2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.lor e1 e2) (boolVal (b1 || b2)) := by
  cases b1
  · exact EvE.lor_false he1 (truthyBoolVal false) he2 (truthyBoolVal b2)
  · exact EvE.lor_true he1 (truthyBoolVal true)

private theorem evLandB {s : State} {e1 e2 : Expr} {b1 b2 : Bool}
    (he1 : EvE Gen.prog s e1 (boolVal b1)) (he2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.land e1 e2) (boolVal (b1 && b2)) := by
  cases b1
  · exact EvE.land_false he1 (truthyBoolVal false)
  · exact EvE.land_true he1 (truthyBoolVal true) he2 (truthyBoolVal b2)

private theorem evalCastU64U64 (bits : Nat) (hbits : bits < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 bits) = .ok (.int IntTy.u64 bits) := by
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hbits]

private theorem evalBinEqU64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .eq (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (boolVal (decide (a = b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolVal]

private theorem evalBinNeU64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .ne (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolVal]

private theorem bandMaskEv {s : State} {e : Expr} {bits mask : Nat}
    (hbits : bits < 18446744073709551616) (hmask : mask < 18446744073709551616)
    (he : EvE Gen.prog s e (.int IntTy.u64 bits)) :
    EvE Gen.prog s (.bin .band (some IntTy.u64) e (.const (.int IntTy.u64 mask)))
      (.int IntTy.u64 (bits &&& mask)) :=
  EvE.bin he (EvE.const _) (td_evalBin_band_u64 bits mask hbits hmask)

private theorem castU64OfU64Var {lc : Locals} {m : Mem} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.var 0)) (.int IntTy.u64 bits) :=
  EvE.cast (EvE.var h0) (evalCastU64U64 bits hbits)

theorem is_nan_bits_correct {lc : Locals} {m : Mem} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__is_nan_bits.body
      (.ret (some (boolVal (isNanBits bits)))) ⟨lc, m, false⟩ := by
  have hM1 : (0x7ff0000000000000 : Nat) < 18446744073709551616 := by decide
  have hM2 : (0x000fffffffffffff : Nat) < 18446744073709551616 := by decide
  have hc := castU64OfU64Var (m := m) h0 hbits
  have e1b := bandMaskEv hbits hM1 hc
  have e1 := EvE.bin e1b (EvE.const _)
    (evalBinEqU64 (bits &&& 0x7ff0000000000000) 0x7ff0000000000000
      (by have hle : bits &&& 0x7ff0000000000000 ≤ bits := Nat.and_le_left; omega) hM1)
  have e2b := bandMaskEv hbits hM2 hc
  have z64 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) (by rfl)
  have e2 := EvE.bin e2b z64
    (evalBinNeU64 (bits &&& 0x000fffffffffffff) 0
      (by have hle : bits &&& 0x000fffffffffffff ≤ bits := Nat.and_le_left; omega) (by decide))
  exact ExS.ret (evLandB e1 e2)

theorem is_inf_bits_correct {lc : Locals} {m : Mem} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__is_inf_bits.body
      (.ret (some (boolVal (isInfBits bits)))) ⟨lc, m, false⟩ := by
  have hM : (0x7fffffffffffffff : Nat) < 18446744073709551616 := by decide
  have e1b := bandMaskEv hbits hM (castU64OfU64Var (m := m) h0 hbits)
  have e1 := EvE.bin e1b (EvE.const _)
    (evalBinEqU64 (bits &&& 0x7fffffffffffffff) 0x7ff0000000000000
      (by have hle : bits &&& 0x7fffffffffffffff ≤ bits := Nat.and_le_left; omega) (by decide))
  exact ExS.ret e1

private theorem toInt32Small (k : Nat) (hk : k < 2147483648) :
    IntTy.i32.toInt k = (k : Int) := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
  omega

private theorem byteIdx {lc : Locals} {m : Mem} {ob oo k : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hk : oo + k < blk.length)
    (idxE : Expr) (hidx : EvE Gen.prog ⟨lc, m, false⟩ idxE (.int IntTy.i32 k))
    (hkN : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 0) idxE 1) (.ptr ob (oo + k)) := by
  refine EvE.index (EvE.var h0) hidx ?_
  change ptrAdd m (.ptr ob oo) (IntTy.i32.toInt k * 1) = .ok (.ptr ob (oo + k))
  rw [toInt32Small k hkN]
  simp only [ptrAdd, hm, Int.mul_one]
  split
  · rename_i h
    rw [show ((oo : Int) + (k : Int)) = ((oo + k : Nat) : Int) from by omega, Int.toNat_natCast]
  · rename_i h
    exfalso
    apply h
    omega

private theorem loadByteEv {lc : Locals} {m : Mem} {ob oo k : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hk : oo + k < blk.length)
    (hkN : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 k)) 1))
      (.int IntTy.i8 (blk[oo + k]).toNat) :=
  EvE.load (byteIdx h0 hm hk _ (EvE.const _) hkN)
    (load_i8_byte m ob blk (oo + k) (blk[oo + k]) hm hk (List.getElem?_eq_getElem hk))

/-- Cast of an `i8` byte to `i32`, back to `i8`, and `i32` comparison with `K < 128`. -/
private theorem castI32ByteSpec (v : Nat) (hv : v < 256) :
    ∃ w, w < 4294967296 ∧
      evalCast IntTy.i32 (.int IntTy.i8 v) = .ok (.int IntTy.i32 w) ∧
      evalCast IntTy.i8 (.int IntTy.i32 w) = .ok (.int IntTy.i8 v) ∧
      (∀ K : Nat, K < 128 → (IntTy.i32.toInt w = (K : Int) ↔ v = K)) := by
  refine ⟨IntTy.i32.wrap (IntTy.i8.toInt v), ?_, ?_, ?_, ?_⟩
  · unfold IntTy.wrap
    have hlt : (IntTy.i8.toInt v) % (IntTy.i32.modulus : Int) < 4294967296 := by
      apply Int.emod_lt_of_pos; decide
    have hge : 0 ≤ (IntTy.i8.toInt v) % (IntTy.i32.modulus : Int) := by
      apply Int.emod_nonneg; decide
    omega
  · simp [evalCast, IntTy.i8, IntTy.i32]
  · simp only [evalCast, IntTy.i8, IntTy.i32, ite_true]
    simp [IntTy.toInt, IntTy.wrap, IntTy.modulus]
    omega
  · intro K hK
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.i8]
    omega

private theorem evalBinEqI32Int (w K : Nat) (hw : w < 4294967296) (hK : K < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 w) (.int IntTy.i32 K)
      = .ok (boolVal (decide (IntTy.i32.toInt w = IntTy.i32.toInt K))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt hw, boolVal]

private theorem cmpByteEq {s : State} {e : Expr} {v K : Nat} (hv : v < 256) (hK : K < 128)
    (he : EvE Gen.prog s e (.int IntTy.i8 v)) :
    EvE Gen.prog s (.bin .eq (some IntTy.i32) (.cast IntTy.i32 e) (.const (.int IntTy.i32 K)))
      (boolVal (decide (v = K))) := by
  obtain ⟨w, hw, hcast, _, hiff⟩ := castI32ByteSpec v hv
  have heq := evalBinEqI32Int w K hw (by omega)
  have hb : (decide (IntTy.i32.toInt w = IntTy.i32.toInt K)) = decide (v = K) := by
    have htoK : IntTy.i32.toInt K = (K : Int) := by
      simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
      omega
    rw [htoK]
    simp [hiff K hK]
  rw [hb] at heq
  exact EvE.bin (EvE.cast he hcast) (EvE.const _) heq

private theorem nonfiniteCmpEv {lc : Locals} {m : Mem} {v : Nat}
    (hv : v < 256) (hlc : lc 1 = some (.int IntTy.i8 v)) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.lor (.lor (.lor
        (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 110)))
        (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 78))))
        (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 105))))
        (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 73))))
      (boolVal (realTokenNonfiniteByte v)) := by
  exact evLorB (evLorB (evLorB (cmpByteEq hv (by decide) (EvE.var hlc))
    (cmpByteEq hv (by decide) (EvE.var hlc))) (cmpByteEq hv (by decide) (EvE.var hlc)))
    (cmpByteEq hv (by decide) (EvE.var hlc))

@[reducible] private def rtCondE : Expr :=
  .bin .eq (some IntTy.i32)
    (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1)))
    (.const (.int IntTy.i32 45))

@[reducible] private def rtThenE : Expr :=
  .cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1))

@[reducible] private def rtElseE : Expr :=
  .cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1))

theorem real_token_is_nonfinite_correct {lc : Locals} {m : Mem} {ob oo : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hroom : oo + 2 ≤ blk.length) :
    ∃ vret, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__real_token_is_nonfinite.body
      (.ret (some (boolVal (realTokenNonfiniteByte vret))))
      ⟨lc.upd 1 (.int IntTy.i8 vret), m, false⟩ ∧
      vret = realTokenByte (blk[oo]).toNat (blk[oo + 1]).toNat := by
  have hk0 : oo + 0 < blk.length := by omega
  have hk1 : oo + 1 < blk.length := by omega
  have hv0 : (blk[oo + 0]).toNat < 256 := UInt8.toNat_lt _
  have hv1 : (blk[oo + 1]).toNat < 256 := UInt8.toNat_lt _
  obtain ⟨w0, hw0, hc0, _, hiff0⟩ := castI32ByteSpec (blk[oo + 0]).toNat hv0
  have hcondEv : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some IntTy.i32)
        (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1)))
        (.const (.int IntTy.i32 45)))
      (boolVal (decide ((blk[oo]).toNat = 45))) := by
    have e0 := EvE.cast (loadByteEv (k := 0) h0 hm hk0 (by omega)) hc0
    have heq := EvE.bin e0 (EvE.const _) (evalBinEqI32Int w0 45 hw0 (by decide))
    have hb : (decide (IntTy.i32.toInt w0 = IntTy.i32.toInt 45)) =
        decide ((blk[oo]).toNat = 45) := by
      have hto45 : IntTy.i32.toInt 45 = (45 : Int) := by
        simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
      rw [hto45]
      have hiff := hiff0 45 (by decide)
      by_cases hA : IntTy.i32.toInt w0 = 45 <;> by_cases hB : (blk[oo]).toNat = 45 <;> simp_all
    rw [hb] at heq
    exact heq
  by_cases h : (blk[oo]).toNat = 45
  · obtain ⟨w1, hw1, hc32_1, hc8_1, _⟩ := castI32ByteSpec (blk[oo + 1]).toNat hv1
    have eb : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1)))
        (.int IntTy.i32 w1) := EvE.cast (loadByteEv (k := 1) h0 hm hk1 (by omega)) hc32_1
    have hcnd : EvE Gen.prog ⟨lc, m, false⟩ (.cond rtCondE rtThenE rtElseE) (.int IntTy.i32 w1) :=
      EvE.cond (bc := true) (by simpa [h] using hcondEv) (truthyBoolVal true) eb
    have hcast8 := EvE.cast hcnd hc8_1
    have hset := ExS.set (i := 1) hcast8
    have hvar1 : (lc.upd 1 (.int IntTy.i8 (blk[oo + 1]).toNat)) 1
        = some (.int IntTy.i8 (blk[oo + 1]).toNat) := by simp [Locals.upd]
    have hret := ExS.ret (nonfiniteCmpEv (m := m) hv1 hvar1)
    refine ⟨(blk[oo + 1]).toNat, ?_, by simp [realTokenByte, h]⟩
    exact ExS.seq hset hret
  · obtain ⟨w, hw, hc32_0, hc8_0, _⟩ := castI32ByteSpec (blk[oo]).toNat hv0
    have eb : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1)))
        (.int IntTy.i32 w) := by
      exact EvE.cast (loadByteEv (k := 0) h0 hm hk0 (by omega)) hc32_0
    have hcnd : EvE Gen.prog ⟨lc, m, false⟩ (.cond rtCondE rtThenE rtElseE) (.int IntTy.i32 w) :=
      EvE.cond (bc := false) (by simpa [h] using hcondEv) (truthyBoolVal false) eb
    have hcast8 := EvE.cast hcnd hc8_0
    have hset := ExS.set (i := 1) hcast8
    have hvar1 : (lc.upd 1 (.int IntTy.i8 (blk[oo]).toNat)) 1
        = some (.int IntTy.i8 (blk[oo]).toNat) := by simp [Locals.upd]
    have hret := ExS.ret (nonfiniteCmpEv (m := m) hv0 hvar1)
    refine ⟨(blk[oo]).toNat, ?_, by simp [realTokenByte, h]⟩
    exact ExS.seq hset hret

theorem is_nan_bits_call_dst {lc : Locals} {m : Mem} {bits d : Nat} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.int IntTy.u64 bits))
    (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 278 [a]) .normal
      ⟨lc.upd d (boolVal (isNanBits bits)), m, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a] [.int IntTy.u64 bits] :=
    EvArgs.cons ha EvArgs.nil
  have hf : Gen.prog 278 = some Gen.tg3json__is_nan_bits := rfl
  have f0 : frameLocals [0] [.int IntTy.u64 bits] 0 = some (.int IntTy.u64 bits) := rfl
  have hbody := is_nan_bits_correct (m := m) (lc := frameLocals [0] [.int IntTy.u64 bits]) f0 hbits
  exact ExS.call_dst hargs hf rfl hbody

theorem is_inf_bits_call_dst {lc : Locals} {m : Mem} {bits d : Nat} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.int IntTy.u64 bits))
    (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 279 [a]) .normal
      ⟨lc.upd d (boolVal (isInfBits bits)), m, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a] [.int IntTy.u64 bits] :=
    EvArgs.cons ha EvArgs.nil
  have hf : Gen.prog 279 = some Gen.tg3json__is_inf_bits := rfl
  have f0 : frameLocals [0] [.int IntTy.u64 bits] 0 = some (.int IntTy.u64 bits) := rfl
  have hbody := is_inf_bits_correct (m := m) (lc := frameLocals [0] [.int IntTy.u64 bits]) f0 hbits
  exact ExS.call_dst hargs hf rfl hbody

theorem real_token_is_nonfinite_call_dst {lc : Locals} {m : Mem} {ob oo d : Nat} {blk : Block}
    {a : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.ptr ob oo))
    (hm : m ob = some blk) (hroom : oo + 2 ≤ blk.length) :
    ∃ vret, ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 280 [a]) .normal
      ⟨lc.upd d (boolVal (realTokenNonfiniteByte vret)), m, false⟩ ∧
      vret = realTokenByte (blk[oo]).toNat (blk[oo + 1]).toNat := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a] [.ptr ob oo] := EvArgs.cons ha EvArgs.nil
  have hf : Gen.prog 280 = some Gen.tg3json__real_token_is_nonfinite := rfl
  have f0 : frameLocals [0] [.ptr ob oo] 0 = some (.ptr ob oo) := rfl
  obtain ⟨vret, hbody, hv⟩ := real_token_is_nonfinite_correct
    (lc := frameLocals [0] [.ptr ob oo]) f0 hm hroom
  exact ⟨vret, ExS.call_dst hargs hf rfl hbody, hv⟩

end GlTF.C.Proofs
