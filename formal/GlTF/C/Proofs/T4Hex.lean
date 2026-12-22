import GlTF.C.Proofs.T3DataUriGlue
import GlTF.Json

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Arithmetic helpers for `tg3json__hex4` -/

theorem evalCast_i32_u8 (n : Nat) (hn : n < 256) :
    evalCast IntTy.i32 (.int IntTy.u8 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem toInt_i32_small (n : Nat) (hn : n < 256) :
    IntTy.toInt IntTy.i32 n = (n : Int) := by
  rw [toInt_i32_eq n (by omega)]
  have : n < 2147483648 := by omega
  simp [this]

theorem evalSubC (c k : Nat) (hc : c < 256) (hk : k < 256) (hge : k ≤ c) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 c) (.int IntTy.i32 k) =
      .ok (.int IntTy.i32 (c - k)) := by
  have hci := toInt_i32_small c hc
  have hki := toInt_i32_small k hk
  have hz : (c : Int) - (k : Int) = ((c - k : Nat) : Int) := by omega
  have hrange : IntTy.inRange ⟨32, true⟩ ((c : Int) - (k : Int)) = true := by
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus
    simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true]
  simp only [Res.bind_eq, Res.bind_ok]
  rw [hci, hki]
  simp only [arith, IntTy.i32, IntTy.wrap, IntTy.modulus, Int.reducePow]
  simp only [hrange, if_true]
  rw [hz, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (by
      have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
      omega)]

theorem evalAddC (c k : Nat) (hc : c < 256) (hk : k < 256) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 c) (.int IntTy.i32 k) =
      .ok (.int IntTy.i32 (c + k)) := by
  have hci := toInt_i32_small c hc
  have hki := toInt_i32_small k hk
  have hz : (c : Int) + (k : Int) = ((c + k : Nat) : Int) := by omega
  have hrange : IntTy.inRange ⟨32, true⟩ ((c : Int) + (k : Int)) = true := by
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus
    simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true]
  simp only [Res.bind_eq, Res.bind_ok]
  rw [hci, hki]
  simp only [arith, IntTy.i32, IntTy.wrap, IntTy.modulus, Int.reducePow]
  simp only [hrange, if_true]
  rw [hz, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (by
      have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
      omega)]

theorem evalCast_u32_i32_small (n : Nat) (hn : n < 256) :
    evalCast IntTy.u32 (.int IntTy.i32 n) = .ok (.int IntTy.u32 n) := by
  simp only [evalCast, toInt_i32_small n hn, IntTy.wrap, IntTy.u32, IntTy.modulus]
  rw [Int.emod_eq_of_lt (by omega)
      (by
        have h2 : (2 : Int) ^ 32 = 4294967296 := by decide
        omega),
    Int.toNat_natCast]
  rw [show IntTy.i32.signed = true from rfl, if_pos rfl]

theorem evalBin_shl_u32_4 (a : Nat) (ha : a < 4294967296) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 4)
      = .ok (.int IntTy.u32 (a * 16 % 4294967296)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.toInt,
    IntTy.modulus, IntTy.width, Nat.mod_eq_of_lt ha, C.guard]

theorem or_mul16 (x d : Nat) (hd : d < 16) : x * 16 ||| d = x * 16 + d := by
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  rw [h16, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (by simpa using hd) x).symm

theorem hexVal_range {c : UInt8} {d : Nat} (h : hexVal c = some d) :
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 ∧ d = c.toNat - 0x30) ∨
    (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66 ∧ d = 10 + c.toNat - 0x61) ∨
    (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46 ∧ d = 10 + c.toNat - 0x41) := by
  unfold hexVal at h
  split at h
  · rename_i h1
    left
    injection h with hd
    exact ⟨h1.1, h1.2, hd.symm⟩
  · split at h
    · rename_i h2
      right; left
      injection h with hd
      exact ⟨h2.1, h2.2, hd.symm⟩
    · split at h
      · rename_i h3
        right; right
        injection h with hd
        exact ⟨h3.1, h3.2, hd.symm⟩
      · cases h

theorem hexVal_none {c : UInt8} (h : hexVal c = none) :
    ¬(0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∧
    ¬(0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66) ∧
    ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46) := by
  unfold hexVal at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2 h3
        exact ⟨h1, h2, h3⟩


namespace T4Hex

open GlTF GlTF.C GlTF.Json

def hxCond : Expr :=
  .bin .lt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 4)))
def hxSetC : Stmt :=
  .set 4 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 3) 1)))
def hxSetShl : Stmt :=
  .set 2 (.cast ⟨32, false⟩ (.bin .shl (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 2))
    (.const (.int ⟨32, true⟩ 4))))
def hxRange (lo hi : Nat) : Expr :=
  .land (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ lo)))
    (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ hi)))
def hxSub (k : Nat) : Expr :=
  .cast ⟨32, false⟩
    (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ k)))
def hxAddSub (k : Nat) : Expr :=
  .cast ⟨32, false⟩
    (.bin .sub (some ⟨32, true⟩)
      (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 10)) (.cast ⟨32, true⟩ (.var 4)))
      (.const (.int ⟨32, true⟩ k)))
def hxOrSet (e : Expr) : Stmt :=
  .set 2 (.cast ⟨32, false⟩ (.bin .bor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 2))
    (.cast ⟨32, false⟩ e)))
def hxRet0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def hxBody : Stmt :=
  .ite hxCond
    (.seq hxSetC
      (.seq hxSetShl
        (.ite (hxRange 48 57) (hxOrSet (hxSub 48))
          (.ite (hxRange 97 102) (hxOrSet (hxAddSub 97))
            (.ite (hxRange 65 70) (hxOrSet (hxAddSub 65)) hxRet0)))))
    .brk

def hxStep : Stmt :=
  .set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3))
    (.const (.int ⟨64, false⟩ 1))))

theorem hx_loop_eq : Gen.tg3json__hex4_loop0 = .loop hxBody hxStep := by
  simp only [Gen.tg3json__hex4_loop0, hxBody, hxStep, hxCond, hxSetC, hxSetShl,
    hxRange, hxSub, hxAddSub, hxOrSet, hxRet0]

theorem evalCast_u32_u32_lt (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u32 v) = .ok (.int IntTy.u32 v) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem hxIter
    (loc : Locals) (m : Mem) (pb ob o : Nat) (oo : Nat) (pblk : Block) (c : UInt8)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr ob oo))
    (hm : m pb = some pblk) (hbound : o + 4 ≤ pblk.length)
    (i v : Nat) (hi : i < 4)
    (hcget : pblk[o + i]? = some c)
    (h3 : loc 3 = some (.int IntTy.u64 i))
    (h2 : loc 2 = some (.int IntTy.u32 v))
    (hv : v < 65536) :
    (∀ d, hexVal c = some d →
      ∃ l', ExS Gen.prog ⟨loc, m, false⟩ hxBody .normal ⟨l', m, false⟩ ∧
        l' 2 = some (.int IntTy.u32 (v * 16 + d)) ∧
        l' 0 = loc 0 ∧ l' 1 = loc 1 ∧ l' 3 = loc 3) ∧
    (hexVal c = none →
      ∃ s', ExS Gen.prog ⟨loc, m, false⟩ hxBody (.ret (some (.int IntTy.i32 0))) s' ∧
        s'.mem = m) := by
  unfold hxBody
  have hc256 : c.toNat < 256 := UInt8.toNat_lt c
  have hv32 : v < 4294967296 := by omega
  have hv16 : v * 16 < 4294967296 := by omega
  have hc4 : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 4))) (.int IntTy.u64 4) :=
    EvE.cast (EvE.const _) (by
      simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus])
  have hcondLoop : EvE Gen.prog ⟨loc, m, false⟩ hxCond (boolVal true) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 3) h3) hc4
      (evalBin_lt_u64 i 4 (by omega) (by decide))
    simpa [hxCond, IntTy.u64, IntTy.i32, hi] using h
  have hidx : EvE Gen.prog ⟨loc, m, false⟩ (.index (.var 0) (.var 3) 1) (.ptr pb (o + i)) := by
    refine EvE.index (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0)
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 3) h3) ?_
    simp [ptrAddN, hm, IntTy.u64, Nat.mul_one, show o + i ≤ pblk.length by omega]
  have hload : EvE Gen.prog ⟨loc, m, false⟩
      (.load (.int IntTy.i8) (.index (.var 0) (.var 3) 1)) (.int IntTy.i8 c.toNat) :=
    EvE.load hidx (load_i8_byte m pb pblk (o + i) c hm (by omega) hcget)
  have hcastC : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u8 (.load (.int IntTy.i8) (.index (.var 0) (.var 3) 1)))
      (.int IntTy.u8 c.toNat) :=
    EvE.cast hload (evalCast_u8_i8_byte c.toNat hc256)
  have hsetC : ExS Gen.prog ⟨loc, m, false⟩ hxSetC .normal
      ⟨loc.upd 4 (.int IntTy.u8 c.toNat), m, false⟩ := ExS.set hcastC
  let l4 := loc.upd 4 (.int IntTy.u8 c.toNat)
  have h2l4 : l4 2 = some (.int IntTy.u32 v) := by simp [l4, Locals.upd, h2]
  have hcastV : EvE Gen.prog ⟨l4, m, false⟩ (.cast IntTy.u32 (.var 2)) (.int IntTy.u32 v) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l4, m, false⟩) (i := 2) h2l4)
      (evalCast_u32_u32_lt v hv32)
  have hshl := EvE.bin hcastV (EvE.const _) (evalBin_shl_u32_4 v hv32)
  have hmodv : v * 16 % 4294967296 = v * 16 := Nat.mod_eq_of_lt hv16
  have hcastShl : EvE Gen.prog ⟨l4, m, false⟩
      (.cast IntTy.u32 (.bin .shl (some IntTy.u32) (.cast IntTy.u32 (.var 2))
        (.const (.int IntTy.i32 4)))) (.int IntTy.u32 (v * 16)) := by
    have h := EvE.cast hshl (evalCast_u32_u32_lt (v * 16 % 4294967296) (by omega))
    simpa [hmodv] using h
  have hsetShl : ExS Gen.prog ⟨l4, m, false⟩ hxSetShl .normal
      ⟨l4.upd 2 (.int IntTy.u32 (v * 16)), m, false⟩ := ExS.set hcastShl
  let lS := l4.upd 2 (.int IntTy.u32 (v * 16))
  have h4S : lS 4 = some (.int IntTy.u8 c.toNat) := by simp [lS, l4, Locals.upd]
  have h0S : lS 0 = loc 0 := by simp [lS, l4, Locals.upd]
  have h1S : lS 1 = loc 1 := by simp [lS, l4, Locals.upd]
  have h3S : lS 3 = loc 3 := by simp [lS, l4, Locals.upd]
  have hcast4 : EvE Gen.prog ⟨lS, m, false⟩ (.cast IntTy.i32 (.var 4)) (.int IntTy.i32 c.toNat) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lS, m, false⟩) (i := 4) h4S)
      (evalCast_i32_u8 c.toNat hc256)
  have hrangeE : ∀ lo hi, lo < 2147483648 → hi < 2147483648 →
      EvE Gen.prog ⟨lS, m, false⟩ (hxRange lo hi)
        (boolVal (decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi))) := by
    intro lo hi hlo hhi
    have hge : EvE Gen.prog ⟨lS, m, false⟩
        (.bin .ge (some IntTy.i32) (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 lo)))
        (boolVal (c.toNat ≥ lo)) :=
      EvE.bin hcast4 (EvE.const _) (evalBin_ge_i32 c.toNat lo (by omega) (by omega))
    have hle : EvE Gen.prog ⟨lS, m, false⟩
        (.bin .le (some IntTy.i32) (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 hi)))
        (boolVal (c.toNat ≤ hi)) :=
      EvE.bin hcast4 (EvE.const _) (evalBin_le_i32 c.toNat hi (by omega) (by omega))
    by_cases hg : lo ≤ c.toNat
    · have ht : truthy (boolVal (c.toNat ≥ lo)) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hg)
      have := EvE.land_true hge ht hle (truthy_boolVal _)
      simpa [hxRange, IntTy.i32, hg] using this
    · have hf : truthy (boolVal (c.toNat ≥ lo)) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hg)
      have hlf : EvE Gen.prog ⟨lS, m, false⟩ (hxRange lo hi) (boolVal false) :=
        EvE.land_false hge hf
      simpa [hxRange, IntTy.i32, hg] using hlf
  have hOrDigitU : ∀ (e : Expr) (d : Nat),
      EvE Gen.prog ⟨lS, m, false⟩ e (.int IntTy.u32 d) → d < 16 →
      ExS Gen.prog ⟨lS, m, false⟩ (hxOrSet e) .normal
        ⟨lS.upd 2 (.int IntTy.u32 (v * 16 + d)), m, false⟩ := by
    intro e d he hd
    have hcast2 : EvE Gen.prog ⟨lS, m, false⟩ (.cast IntTy.u32 (.var 2))
        (.int IntTy.u32 (v * 16)) :=
      EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lS, m, false⟩) (i := 2) (by simp [lS, Locals.upd]))
        (evalCast_u32_u32_lt (v * 16) hv16)
    have hcastD : EvE Gen.prog ⟨lS, m, false⟩ (.cast IntTy.u32 e) (.int IntTy.u32 d) :=
      EvE.cast he (evalCast_u32_u32_lt d (by omega))
    have hbor := EvE.bin hcast2 hcastD (evalBin_bor_u32 (v * 16) d hv16 (by omega))
    have hval : EvE Gen.prog ⟨lS, m, false⟩
        (.cast IntTy.u32 (.bin .bor (some IntTy.u32) (.cast IntTy.u32 (.var 2)) (.cast IntTy.u32 e)))
        (.int IntTy.u32 (v * 16 + d)) := by
      have horb : (v * 16) ||| d < 4294967296 := by
        have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
        rw [← h2]
        exact Nat.or_lt_two_pow (by omega) (by omega)
      have h := EvE.cast hbor (evalCast_u32_u32_lt ((v * 16) ||| d) horb)
      simpa [or_mul16 v d hd] using h
    exact ExS.set hval
  constructor
  · intro d hd
    rcases hexVal_range hd with ⟨h1a, h2a, hv⟩ | ⟨h1a, h2a, hv⟩ | ⟨h1a, h2a, hv⟩
    · have hcond : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 48 57) (boolVal true) := by
        have := hrangeE 48 57 (by decide) (by decide)
        simpa [hxRange, IntTy.i32, decide_eq_true h1a, decide_eq_true h2a] using this
      have hsub : EvE Gen.prog ⟨lS, m, false⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 48)))
          (.int IntTy.i32 (c.toNat - 48)) :=
        EvE.bin hcast4 (EvE.const _) (evalSubC c.toNat 48 hc256 (by decide) h1a)
      have hsubU : EvE Gen.prog ⟨lS, m, false⟩ (hxSub 48) (.int IntTy.u32 (c.toNat - 48)) :=
        EvE.cast hsub (evalCast_u32_i32_small (c.toNat - 48) (by omega))
      have hA := hOrDigitU (hxSub 48) (c.toNat - 48) hsubU (by omega)
      have hbr := ExS.ite (a := hxOrSet (hxSub 48))
        (b := .ite (hxRange 97 102) (hxOrSet (hxAddSub 97))
          (.ite (hxRange 65 70) (hxOrSet (hxAddSub 65)) hxRet0))
        (bc := true) hcond (truthy_boolVal true) hA
      have hfull : ExS Gen.prog ⟨loc, m, false⟩ hxBody .normal _ :=
        ExS.ite (b := .brk) (bc := true) hcondLoop (truthy_boolVal true)
          (ExS.seq hsetC (ExS.seq hsetShl hbr))
      refine ⟨_, hfull, ?_, ?_, ?_, ?_⟩
      all_goals simp [lS, l4, Locals.upd, hv]
    · have hcond1 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 48 57) (boolVal false) := by
        have := hrangeE 48 57 (by decide) (by decide)
        have h48 : decide (48 ≤ c.toNat) = true := decide_eq_true (by omega)
        have h57 : decide (c.toNat ≤ 57) = false := decide_eq_false (by omega)
        simpa [hxRange, IntTy.i32, h48, h57] using this
      have hcond2 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 97 102) (boolVal true) := by
        have := hrangeE 97 102 (by decide) (by decide)
        simpa [hxRange, IntTy.i32, decide_eq_true h1a, decide_eq_true h2a] using this
      have hadd : EvE Gen.prog ⟨lS, m, false⟩
          (.bin .add (some IntTy.i32) (.const (.int IntTy.i32 10)) (.cast IntTy.i32 (.var 4)))
          (.int IntTy.i32 (10 + c.toNat)) :=
        EvE.bin (EvE.const _) hcast4 (evalAddC 10 c.toNat (by decide) hc256)
      have hsub : EvE Gen.prog ⟨lS, m, false⟩
          (.bin .sub (some IntTy.i32)
            (.bin .add (some IntTy.i32) (.const (.int IntTy.i32 10)) (.cast IntTy.i32 (.var 4)))
            (.const (.int IntTy.i32 97)))
          (.int IntTy.i32 (10 + c.toNat - 97)) :=
        EvE.bin hadd (EvE.const _) (evalSubC (10 + c.toNat) 97 (by omega) (by decide) (by omega))
      have hsubU : EvE Gen.prog ⟨lS, m, false⟩ (hxAddSub 97) (.int IntTy.u32 (10 + c.toNat - 97)) :=
        EvE.cast hsub (evalCast_u32_i32_small (10 + c.toNat - 97) (by omega))
      have hB := hOrDigitU (hxAddSub 97) (10 + c.toNat - 97) hsubU (by omega)
      have hite2 := ExS.ite (a := hxOrSet (hxAddSub 97))
        (b := .ite (hxRange 65 70) (hxOrSet (hxAddSub 65)) hxRet0)
        (bc := true) hcond2 (truthy_boolVal true) hB
      have hbr := ExS.ite (a := hxOrSet (hxSub 48)) (bc := false) hcond1 (truthy_boolVal false) hite2
      have hfull : ExS Gen.prog ⟨loc, m, false⟩ hxBody .normal _ :=
        ExS.ite (b := .brk) (bc := true) hcondLoop (truthy_boolVal true)
          (ExS.seq hsetC (ExS.seq hsetShl hbr))
      refine ⟨_, hfull, ?_, ?_, ?_, ?_⟩
      all_goals simp [lS, l4, Locals.upd, hv]
    · have hcond1 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 48 57) (boolVal false) := by
        have := hrangeE 48 57 (by decide) (by decide)
        have h48 : decide (48 ≤ c.toNat) = true := decide_eq_true (by omega)
        have h57 : decide (c.toNat ≤ 57) = false := decide_eq_false (by omega)
        simpa [hxRange, IntTy.i32, h48, h57] using this
      have hcond2 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 97 102) (boolVal false) := by
        have := hrangeE 97 102 (by decide) (by decide)
        have h97 : decide (97 ≤ c.toNat) = false := decide_eq_false (by omega)
        have h102 : decide (c.toNat ≤ 102) = true := decide_eq_true (by omega)
        simpa [hxRange, IntTy.i32, h97, h102] using this
      have hcond3 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 65 70) (boolVal true) := by
        have := hrangeE 65 70 (by decide) (by decide)
        simpa [hxRange, IntTy.i32, decide_eq_true h1a, decide_eq_true h2a] using this
      have hadd : EvE Gen.prog ⟨lS, m, false⟩
          (.bin .add (some IntTy.i32) (.const (.int IntTy.i32 10)) (.cast IntTy.i32 (.var 4)))
          (.int IntTy.i32 (10 + c.toNat)) :=
        EvE.bin (EvE.const _) hcast4 (evalAddC 10 c.toNat (by decide) hc256)
      have hsub : EvE Gen.prog ⟨lS, m, false⟩
          (.bin .sub (some IntTy.i32)
            (.bin .add (some IntTy.i32) (.const (.int IntTy.i32 10)) (.cast IntTy.i32 (.var 4)))
            (.const (.int IntTy.i32 65)))
          (.int IntTy.i32 (10 + c.toNat - 65)) :=
        EvE.bin hadd (EvE.const _) (evalSubC (10 + c.toNat) 65 (by omega) (by decide) (by omega))
      have hsubU : EvE Gen.prog ⟨lS, m, false⟩ (hxAddSub 65) (.int IntTy.u32 (10 + c.toNat - 65)) :=
        EvE.cast hsub (evalCast_u32_i32_small (10 + c.toNat - 65) (by omega))
      have hC := hOrDigitU (hxAddSub 65) (10 + c.toNat - 65) hsubU (by omega)
      have hite3 := ExS.ite (a := hxOrSet (hxAddSub 65)) (b := hxRet0)
        (bc := true) hcond3 (truthy_boolVal true) hC
      have hite2 := ExS.ite (a := hxOrSet (hxAddSub 97)) (bc := false) hcond2 (truthy_boolVal false) hite3
      have hbr := ExS.ite (a := hxOrSet (hxSub 48)) (bc := false) hcond1 (truthy_boolVal false) hite2
      have hfull : ExS Gen.prog ⟨loc, m, false⟩ hxBody .normal _ :=
        ExS.ite (b := .brk) (bc := true) hcondLoop (truthy_boolVal true)
          (ExS.seq hsetC (ExS.seq hsetShl hbr))
      refine ⟨_, hfull, ?_, ?_, ?_, ?_⟩
      all_goals simp [lS, l4, Locals.upd, hv]
  · intro hnone
    have hfmt := hexVal_none hnone
    obtain ⟨hn1, hn2, hn3⟩ := hfmt
    have hf1 : (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) = false := by
      by_cases h : 48 ≤ c.toNat
      · have h2 : ¬ c.toNat ≤ 57 := fun h2 => hn1 ⟨h, h2⟩
        rw [decide_eq_true h, decide_eq_false h2]; rfl
      · rw [decide_eq_false h]; rfl
    have hf2 : (decide (97 ≤ c.toNat) && decide (c.toNat ≤ 102)) = false := by
      by_cases h : 97 ≤ c.toNat
      · have h2 : ¬ c.toNat ≤ 102 := fun h2 => hn2 ⟨h, h2⟩
        rw [decide_eq_true h, decide_eq_false h2]; rfl
      · rw [decide_eq_false h]; rfl
    have hf3 : (decide (65 ≤ c.toNat) && decide (c.toNat ≤ 70)) = false := by
      by_cases h : 65 ≤ c.toNat
      · have h2 : ¬ c.toNat ≤ 70 := fun h2 => hn3 ⟨h, h2⟩
        rw [decide_eq_true h, decide_eq_false h2]; rfl
      · rw [decide_eq_false h]; rfl
    have hcond1 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 48 57) (boolVal false) := by
      have := hrangeE 48 57 (by decide) (by decide)
      simpa [hxRange, IntTy.i32, hf1] using this
    have hcond2 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 97 102) (boolVal false) := by
      have := hrangeE 97 102 (by decide) (by decide)
      simpa [hxRange, IntTy.i32, hf2] using this
    have hcond3 : EvE Gen.prog ⟨lS, m, false⟩ (hxRange 65 70) (boolVal false) := by
      have := hrangeE 65 70 (by decide) (by decide)
      simpa [hxRange, IntTy.i32, hf3] using this
    have hret : ExS Gen.prog ⟨lS, m, false⟩ hxRet0 (.ret (some (.int IntTy.i32 0)))
        ⟨lS, m, false⟩ := ExS.ret (EvE.const _)
    have hite3 := ExS.ite (a := hxOrSet (hxAddSub 65)) (b := hxRet0) (bc := false)
      hcond3 (truthy_boolVal false) hret
    have hite2 := ExS.ite (a := hxOrSet (hxAddSub 97)) (bc := false) hcond2 (truthy_boolVal false) hite3
    have hbr := ExS.ite (a := hxOrSet (hxSub 48)) (bc := false) hcond1 (truthy_boolVal false) hite2
    have hfull : ExS Gen.prog ⟨loc, m, false⟩ hxBody (.ret (some (.int IntTy.i32 0))) _ :=
      ExS.ite (b := .brk) (bc := true) hcondLoop (truthy_boolVal true)
        (ExS.seq hsetC (ExS.seq hsetShl hbr))
    exact ⟨_, hfull, rfl⟩


theorem hexLoop_exs
    (loc : Locals) (m : Mem) (pb ob o : Nat) (oo : Nat) (pblk : Block)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr ob oo))
    (hm : m pb = some pblk) (hbound : o + 4 ≤ pblk.length) :
    ∀ (i v : Nat), i ≤ 4 →
      loc 3 = some (.int IntTy.u64 i) →
      loc 2 = some (.int IntTy.u32 v) →
      hexFold 0 (List.take i (List.drop o pblk)) = some v →
      (∀ v4, hexFold 0 (List.take 4 (List.drop o pblk)) = some v4 →
        ∃ l', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4_loop0 .normal
            ⟨l', m, false⟩ ∧ l' 2 = some (.int IntTy.u32 v4) ∧ l' 1 = loc 1) ∧
      (hexFold 0 (List.take 4 (List.drop o pblk)) = none →
        ∃ s', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4_loop0
            (.ret (some (.int IntTy.i32 0))) s' ∧ s'.mem = m) := by
  have aux : ∀ k, ∀ (i v : Nat) (loc : Locals), k = 4 - i → i ≤ 4 →
      loc 0 = some (.ptr pb o) →
      loc 1 = some (.ptr ob oo) →
      loc 3 = some (.int IntTy.u64 i) →
      loc 2 = some (.int IntTy.u32 v) →
      hexFold 0 (List.take i (List.drop o pblk)) = some v →
      (∀ v4, hexFold 0 (List.take 4 (List.drop o pblk)) = some v4 →
        ∃ l', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4_loop0 .normal
            ⟨l', m, false⟩ ∧ l' 2 = some (.int IntTy.u32 v4) ∧ l' 1 = loc 1) ∧
      (hexFold 0 (List.take 4 (List.drop o pblk)) = none →
        ∃ s', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4_loop0
            (.ret (some (.int IntTy.i32 0))) s' ∧ s'.mem = m) := by
    intro k
    induction k with
    | zero =>
      intro i v loc hk hi h0 h1 h3 h2 hfold
      have hi4 : i = 4 := by omega
      subst hi4
      have hlen4 : (List.take 4 (List.drop o pblk)).length = 4 := by
        rw [List.length_take, List.length_drop]
        omega
      have hv : v < 65536 := by
        have hvp := hexFold_lt_pow 0 (List.take 4 (List.drop o pblk)) v hfold
        have h16 : (16 : Nat) ^ 4 = 65536 := by decide
        simp only [Nat.zero_add, Nat.one_mul, hlen4, h16] at hvp
        omega
      have hcondF : EvE Gen.prog ⟨loc, m, false⟩ hxCond (boolVal false) := by
        have hc4 : EvE Gen.prog ⟨loc, m, false⟩
            (.cast IntTy.u64 (.const (.int IntTy.i32 4))) (.int IntTy.u64 4) :=
          EvE.cast (EvE.const _) (by
            simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus])
        have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 3) h3) hc4
          (evalBin_lt_u64 4 4 (by decide) (by decide))
        simpa [hxCond, IntTy.u64, IntTy.i32] using h
      have hb : ExS Gen.prog ⟨loc, m, false⟩ hxBody .brk ⟨loc, m, false⟩ := by
        unfold hxBody
        exact ExS.ite (a := _) (b := .brk) (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop := ExS.loop_brk (body := hxBody) (step := hxStep) hb
      constructor
      · intro v4 h4
        have hv4 : v4 = v := by
          rw [hfold] at h4
          exact (Option.some.inj h4).symm
        subst hv4
        exact ⟨loc, by rw [hx_loop_eq]; exact hloop, h2, rfl⟩
      · intro hnone
        rw [hfold] at hnone
        cases hnone
    | succ k ih =>
      intro i v loc hk hi h0 h1 h3 h2 hfold
      have hilt : i < 4 := by omega
      have hlen_i : (List.take i (List.drop o pblk)).length = i := by
        rw [List.length_take, List.length_drop]
        omega
      have hv : v < 65536 := by
        have hvp := hexFold_lt_pow 0 (List.take i (List.drop o pblk)) v hfold
        have hi4 : 16 ^ i ≤ 16 ^ 4 := Nat.pow_le_pow_right (n := 16) (by decide) hi
        have h16 : (16 : Nat) ^ 4 = 65536 := by decide
        simp only [Nat.zero_add, Nat.one_mul, hlen_i] at hvp
        omega
      have hcge : pblk[o + i]? = some (pblk[o + i]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      let c := pblk[o + i]'(by omega)
      have hsplit := hxIter loc m pb ob o oo pblk c h0 h1 hm hbound i v hilt hcge h3 h2 hv
      have hpref_succ : List.take (i + 1) (List.drop o pblk) =
          List.take i (List.drop o pblk) ++ [c] := by
        rw [List.take_add_one, List.getElem?_drop]
        simp only [hcge, Option.toList]
        rfl
      have hpref4 : List.take 4 (List.drop o pblk) =
          List.take (i + 1) (List.drop o pblk) ++
            List.take (4 - (i + 1)) (List.drop (i + 1) (List.drop o pblk)) := by
        have h := List.take_add (l := List.drop o pblk) (i := i + 1) (j := 4 - (i + 1))
        rwa [show (i + 1) + (4 - (i + 1)) = 4 from by omega] at h
      obtain ⟨hnormal, hfail⟩ := hsplit
      constructor
      · intro v4 h4
        -- determine hexVal c
        cases hhex : hexVal c with
        | none =>
          have hfail' := hfail hhex
          have hnone : hexFold 0 (List.take 4 (List.drop o pblk)) = none := by
            rw [hpref4, hexFold_append]
            have hsucc : hexFold 0 (List.take (i + 1) (List.drop o pblk)) = none := by
              rw [hpref_succ, hexFold_append, hfold]
              simp [hexFold, hhex]
            rw [hsucc]
          rw [hnone] at h4
          cases h4
        | some d =>
          obtain ⟨l', hbody, hl2, hl0, hl1, hl3⟩ := hnormal d hhex
          have hstep' : ExS Gen.prog ⟨l', m, false⟩ hxStep .normal
              ⟨l'.upd 3 (.int IntTy.u64 (i + 1)), m, false⟩ :=
            ExS.set (evIncU64Var l' m false 3 i (by omega) (by rw [hl3]; exact h3))
          have hnext : hexFold 0 (List.take (i + 1) (List.drop o pblk)) = some (v * 16 + d) := by
            rw [hpref_succ, hexFold_append, hfold]
            simp [hexFold, hhex]
          have hrec := ih (i + 1) (v * 16 + d) (l'.upd 3 (.int IntTy.u64 (i + 1)))
            (by omega) (by omega)
            (by simpa [Locals.upd, hl0] using h0)
            (by simpa [Locals.upd, hl1] using h1)
            (by simp [Locals.upd])
            (by simpa [Locals.upd, hl2])
            hnext
          obtain ⟨hrecN, hrecF⟩ := hrec
          have hrecN' := hrecN v4 h4
          rw [hx_loop_eq] at hrecN'
          have hloop := ExS.loop_next (body := hxBody) (step := hxStep) hbody
            (Or.inl rfl) hstep' hrecN'.choose_spec.1
          have hlast : hrecN'.choose 1 = loc 1 := by
            rw [hrecN'.choose_spec.2.2]
            simpa [Locals.upd] using hl1
          exact ⟨_, hloop, hrecN'.choose_spec.2.1, hlast⟩
      · intro hnone
        cases hhex : hexVal c with
        | none =>
          have hfail' := hfail hhex
          obtain ⟨s', hs', hmem⟩ := hfail'
          exact ⟨s', by rw [hx_loop_eq]; exact ExS.loop_ret (body := hxBody) (step := hxStep) hs', hmem⟩
        | some d =>
          obtain ⟨l', hbody, hl2, hl0, hl1, hl3⟩ := hnormal d hhex
          have hstep' : ExS Gen.prog ⟨l', m, false⟩ hxStep .normal
              ⟨l'.upd 3 (.int IntTy.u64 (i + 1)), m, false⟩ :=
            ExS.set (evIncU64Var l' m false 3 i (by omega) (by rw [hl3]; exact h3))
          have hnext : hexFold 0 (List.take (i + 1) (List.drop o pblk)) = some (v * 16 + d) := by
            rw [hpref_succ, hexFold_append, hfold]
            simp [hexFold, hhex]
          have hrec := ih (i + 1) (v * 16 + d) (l'.upd 3 (.int IntTy.u64 (i + 1)))
            (by omega) (by omega)
            (by simpa [Locals.upd, hl0] using h0)
            (by simpa [Locals.upd, hl1] using h1)
            (by simp [Locals.upd])
            (by simpa [Locals.upd, hl2])
            hnext
          obtain ⟨hrecN, hrecF⟩ := hrec
          obtain ⟨sF, hF, hmF⟩ := hrecF hnone
          rw [hx_loop_eq] at hF
          have hloop := ExS.loop_next (body := hxBody) (step := hxStep) hbody
            (Or.inl rfl) hstep' hF
          exact ⟨sF, hloop, hmF⟩
  intro i v hi h3 h2 hfold
  exact aux (4 - i) i v loc rfl hi h0 h1 h3 h2 hfold


def hxInit2 : Stmt := .set 2 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
def hxInit3 : Stmt := .set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))
def hxStore : Stmt := .store (.int ⟨32, false⟩) (.var 1) (.var 2)
def hxRet1 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 1)))
def hx4Body : Stmt :=
  .seq hxInit2 (.seq (.seq hxInit3 Gen.tg3json__hex4_loop0) (.seq hxStore hxRet1))

theorem hex4_body_eq : Gen.tg3json__hex4.body = hx4Body := by
  simp only [Gen.tg3json__hex4, hx4Body, hxInit2, hxInit3, hxStore, hxRet1,
    IntTy.i32, IntTy.u64]

theorem hex4_take_length (o : Nat) (pblk : Block) (hbound : o + 4 ≤ pblk.length) :
    (List.take 4 (List.drop o pblk)).length = 4 := by
  rw [List.length_take, List.length_drop]
  omega

theorem hex4_correct
    (loc : Locals) (m : Mem) (pb ob o : Nat) (oo : Nat) (pblk oblk : Block)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr ob oo))
    (hm : m pb = some pblk) (hmo : m ob = some oblk)
    (hbound : o + 4 ≤ pblk.length) (ho : oo + 4 ≤ oblk.length) :
    (hex4 (List.take 4 (List.drop o pblk)) = none →
      ∃ s', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4.body
        (.ret (some (.int IntTy.i32 0))) s' ∧ s'.mem = m) ∧
    (∀ v, hex4 (List.take 4 (List.drop o pblk)) = some v →
      ∃ l', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__hex4.body
        (.ret (some (.int IntTy.i32 1)))
        ⟨l', m.upd ob (splice oblk oo (encodeLE 4 v)), false⟩) := by
  have hbound4 : 4 ≤ (List.take 4 (List.drop o pblk)).length := by
    rw [hex4_take_length o pblk hbound]
    exact Nat.le_refl 4
  have hinit2 : ExS Gen.prog ⟨loc, m, false⟩ hxInit2 .normal
      ⟨loc.upd 2 (.int IntTy.u32 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  have hinit3 : ExS Gen.prog ⟨loc.upd 2 (.int IntTy.u32 0), m, false⟩ hxInit3 .normal
      ⟨(loc.upd 2 (.int IntTy.u32 0)).upd 3 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let l0 := (loc.upd 2 (.int IntTy.u32 0)).upd 3 (.int IntTy.u64 0)
  have hl00 : l0 0 = some (.ptr pb o) := by simp [l0, Locals.upd, h0]
  have hl01 : l0 1 = some (.ptr ob oo) := by simp [l0, Locals.upd, h1]
  have hl03 : l0 3 = some (.int IntTy.u64 0) := by simp [l0, Locals.upd]
  have hl02 : l0 2 = some (.int IntTy.u32 0) := by simp [l0, Locals.upd]
  have hloop := hexLoop_exs l0 m pb ob o oo pblk hl00 hl01 hm hbound 0 0 (by omega)
    hl03 hl02 (by simp [hexFold])
  obtain ⟨hloopN, hloopF⟩ := hloop
  constructor
  · intro hnone
    have heq : hex4 (List.take 4 (List.drop o pblk)) =
        hexFold 0 (List.take 4 (List.drop o pblk)) := by
      rw [hex4_eq_hexFold _ hbound4, List.take_take, Nat.min_eq_left (by omega : 4 ≤ 4)]
    have hfoldNone : hexFold 0 (List.take 4 (List.drop o pblk)) = none := by
      rw [← heq]
      exact hnone
    obtain ⟨s', hs', hmem⟩ := hloopF hfoldNone
    refine ⟨s', ?_, hmem⟩
    have hA : ExS Gen.prog ⟨loc.upd 2 (.int IntTy.u32 0), m, false⟩
        (.seq hxInit3 Gen.tg3json__hex4_loop0) (.ret (some (.int IntTy.i32 0))) s' :=
      ExS.seq hinit3 hs'
    have hB : ExS Gen.prog ⟨loc.upd 2 (.int IntTy.u32 0), m, false⟩
        (.seq (.seq hxInit3 Gen.tg3json__hex4_loop0) (.seq hxStore hxRet1))
        (.ret (some (.int IntTy.i32 0))) s' :=
      ExS.seq_ret hA
    have hC : ExS Gen.prog ⟨loc, m, false⟩ hx4Body
        (.ret (some (.int IntTy.i32 0))) s' :=
      ExS.seq hinit2 hB
    rw [hex4_body_eq]
    exact hC
  · intro v hv
    have heq : hex4 (List.take 4 (List.drop o pblk)) =
        hexFold 0 (List.take 4 (List.drop o pblk)) := by
      rw [hex4_eq_hexFold _ hbound4, List.take_take, Nat.min_eq_left (by omega : 4 ≤ 4)]
    have hfoldSome : hexFold 0 (List.take 4 (List.drop o pblk)) = some v := by
      rw [← heq]
      exact hv
    have hvlt : v < 4294967296 := by
      have := hex4_lt hv
      omega
    obtain ⟨l', hl', hl'2, hl'1⟩ := hloopN v hfoldSome
    have hstore : ExS Gen.prog ⟨l', m, false⟩ hxStore .normal
        ⟨l', m.upd ob (splice oblk oo (encodeLE 4 v)), false⟩ :=
      ExS.store (EvE.var (p := Gen.prog) (s := ⟨l', m, false⟩) (i := 1) (by change l' 1 = some (Val.ptr ob oo); rw [hl'1]; exact hl01))
        (EvE.var (p := Gen.prog) (s := ⟨l', m, false⟩) (i := 2) hl'2) rfl
        (store_int m ob oo oblk hmo IntTy.u32 v (by
          simpa [IntTy.u32, IntTy.bytes] using ho))
    have hret1 : ExS Gen.prog
        ⟨l', m.upd ob (splice oblk oo (encodeLE 4 v)), false⟩
        hxRet1 (.ret (some (.int IntTy.i32 1)))
        ⟨l', m.upd ob (splice oblk oo (encodeLE 4 v)), false⟩ :=
      ExS.ret (EvE.const _)
    refine ⟨l', ?_⟩
    rw [hex4_body_eq]
    exact ExS.seq hinit2 (ExS.seq (ExS.seq hinit3 hl') (ExS.seq hstore hret1))



end T4Hex

end GlTF.C.Proofs
