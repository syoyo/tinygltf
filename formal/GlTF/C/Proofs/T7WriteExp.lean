import GlTF.C.Proofs.T7Utoa

/-!
# T7: Exponent writer (`tg3json__write_exp`)

`tg3json__write_exp` (function id 274) writes `'e'`, an optional `'-'` when the
`int` exponent `exp10` is negative, and then the unsigned decimal digits of
`|exp10|` via `tg3json__utoa` (id 273), writing in place at `&p[k]` instead of
a temporary `char tmp[16]` buffer plus `memcpy`. It returns a pointer to the
byte just past the last digit written (where `utoa` also leaves a NUL).

`write_exp_correct` proves the body contract and `write_exp_call_dst` lifts it
to a `.call (some d) 274 [a0, a1]` statement.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def wCondE : Expr := .bin .lt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))

private def wNegStmt : Stmt :=
  .seq
    (.store (.int IntTy.i8) (.index (.var 0) (.var 2) 1)
      (.cast IntTy.i8 (.const (.int IntTy.i32 45))))
    (.seq
      (.set 2 (.bin .add (some IntTy.u64) (.var 2)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
      (.set 1 (.un .neg IntTy.i32 (.var 1))))

private theorem write_exp_body_eq : Gen.tg3json__write_exp.body =
    .seq (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 2) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 101))))
        (.seq (.set 2 (.bin .add (some IntTy.u64) (.var 2)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          (.seq (.ite wCondE wNegStmt .skip)
            (.seq (.call (some 3) 273
                [(.cast IntTy.u64 (.var 1)), (.index (.var 0) (.var 2) 1)])
              (.ret (some (.index (.var 0)
                (.bin .add (some IntTy.u64) (.var 2) (.var 3)) 1))))))) := rfl

private theorem evIdx0 {lc : Locals} {m : Mem} {ro : Bool} {ob oo idx : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (idxE : Expr) (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.u64 idx)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index (.var 0) idxE 1) (.ptr ob (oo + idx)) := by
  refine EvE.index (evVarAt h0) hi ?_
  simp [IntTy.u64, ptrAddN, hm, show oo + idx ≤ blk.length by omega]

private theorem storeB0 {lc : Locals} {m : Mem} {ob oo idx v : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (hv : v < 256) (idxE valE : Expr)
    (hi : EvE Gen.prog ⟨lc, m, false⟩ idxE (.int IntTy.u64 idx))
    (he : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i8) (.index (.var 0) idxE 1) valE)
      .normal ⟨lc, m.upd ob (splice blk (oo + idx) [v.toUInt8]), false⟩ :=
  ExS.store (evIdx0 h0 hm hidx idxE hi) he rfl
    (store_i8_byte m ob (oo + idx) blk hm v (by omega) hv)

private theorem evCastI8 {s : State} (v : Nat) (hv : v < 128) :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 v)))
      (.int IntTy.i8 v) :=
  EvE.cast (EvE.const _) (by
    simp [evalCast, IntTy.i8, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
    rw [if_neg (by omega)]
    omega)

private theorem evalLtI32Zero (u : Nat) (hu : u < 4294967296) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 u) (.int IntTy.i32 0) =
      .ok (boolVal (decide (IntTy.toInt IntTy.i32 u < 0))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    boolVal]

private theorem evalNegI32 (u : Nat) (hu : u < 4294967296)
    (hneg : IntTy.toInt IntTy.i32 u < 0) (hmin : u ≠ 2147483648) :
    evalUn .neg IntTy.i32 (.int IntTy.i32 u) =
      .ok (.int IntTy.i32 (4294967296 - u)) := by
  have h2 : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
  by_cases hu214 : 2147483648 ≤ u
  · have hto : IntTy.toInt IntTy.i32 u = (u : Int) - 4294967296 := by
      have hge : u ≥ 2 ^ (32 - 1) := by rw [h2]; exact hu214
      simp [IntTy.toInt, IntTy.i32, IntTy.modulus, hge]
    have hin : IntTy.i32.inRange (-IntTy.i32.toInt u) = true := by
      rw [hto]
      simp [IntTy.inRange, IntTy.i32, IntTy.minVal, IntTy.maxVal]
      omega
    have hwrap : IntTy.i32.wrap (-IntTy.i32.toInt u) = 4294967296 - u := by
      rw [hto]
      change (-((u : Int) - 4294967296) % (4294967296 : Int)).toNat = 4294967296 - u
      have hmod : (-((u : Int) - 4294967296)) % (4294967296 : Int) =
          (4294967296 : Int) - (u : Int) := by omega
      rw [hmod]
      omega
    change arith IntTy.i32 (-IntTy.i32.toInt u) = _
    unfold arith
    rw [if_pos (show IntTy.i32.signed = true from rfl), if_pos hin, hwrap]
  · have hcl : u < 2147483648 := by omega
    exfalso
    have hlt : ¬ (u ≥ 2 ^ (32 - 1)) := by rw [h2]; omega
    have hto0 : IntTy.toInt IntTy.i32 u = (u : Int) := by
      simp [IntTy.toInt, IntTy.i32, hlt]
    rw [hto0] at hneg
    omega

private theorem merge_pre (m : Mem) (ob : Nat) (blk pre tail : Block) (oo : Nat)
    (hroom : oo + pre.length + tail.length ≤ blk.length) :
    (m.upd ob (splice blk oo pre)).upd ob
        (splice (splice blk oo pre) (oo + pre.length) tail) =
      m.upd ob (splice blk oo (pre ++ tail)) := by
  rw [Mem.upd_upd]
  congr 1
  apply splice_append
  omega

private theorem decDigits_len_le_10 (v : Nat) (hv : v < 2147483648) :
    (decDigits v).length ≤ 10 := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [decDigits_zero]
    simp
  · have hl := lsdDigits_len_lt_10pow 10 v (by omega)
    rw [← lsdDigits_reverse_eq v (by omega)]
    simpa using hl

private theorem exp_call_tail {lc : Locals} {mC : Mem} {u ob oo kp : Nat} {blk cb : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.int IntTy.i32 u))
    (h2 : lc 2 = some (.int IntTy.u64 kp)) (hu : u < 2147483648)
    (hcb : mC ob = some cb) (hcblen : cb.length = blk.length)
    (hroom : oo + 24 ≤ blk.length) (hkp : kp ≤ 2) :
    ∃ lc' m', ExS Gen.prog ⟨lc, mC, false⟩
      (.seq (.call (some 3) 273 [(.cast IntTy.u64 (.var 1)), (.index (.var 0) (.var 2) 1)])
        (.ret (some (.index (.var 0) (.bin .add (some IntTy.u64) (.var 2) (.var 3)) 1))))
      (.ret (some (.ptr ob (oo + (kp + (decDigits u).length))))) ⟨lc', m', false⟩ ∧
      m' = mC.upd ob (splice cb (oo + kp) (decDigits u ++ [(0 : UInt8)])) := by
  have hcallA0 : EvE Gen.prog ⟨lc, mC, false⟩ (.cast IntTy.u64 (.var 1))
      (.int IntTy.u64 u) :=
    EvE.cast (evVarAt (m := mC) (ro := false) h1) (evalCast_u64_i32_small u hu)
  have hcallA1 : EvE Gen.prog ⟨lc, mC, false⟩ (.index (.var 0) (.var 2) 1)
      (.ptr ob (oo + kp)) :=
    evIdx0 h0 hcb (by rw [hcblen]; omega) (.var 2) (evVarAt h2)
  obtain ⟨mU, hcallU, hmemU⟩ :=
    utoa_call_dst (d := 3) hcallA0 hcallA1 (v := u) (by omega)
      (by rw [hcblen]; omega) hcb
  let lcU := lc.upd 3 (.int IntTy.u64 (decDigits u).length)
  have h0U : lcU 0 = some (.ptr ob oo) := by simp [lcU, h0]
  have h2U : lcU 2 = some (.int IntTy.u64 kp) := by simp [lcU, h2]
  have h3U : lcU 3 = some (.int IntTy.u64 (decDigits u).length) := by simp [lcU]
  have hmU_ob : mU ob = some (splice cb (oo + kp) (decDigits u ++ [(0 : UInt8)])) := by
    rw [hmemU]
    exact Mem.upd_same _ _ _
  have h10 := decDigits_len_le_10 u hu
  have hblkUlen : (splice cb (oo + kp) (decDigits u ++ [(0 : UInt8)])).length =
      blk.length := by
    have hl : (decDigits u ++ [(0 : UInt8)]).length ≤ 11 := by
      rw [List.length_append]
      have h10 := decDigits_len_le_10 u hu
      have h1l : ([(0 : UInt8)] : Block).length = 1 := rfl
      omega
    have hs := splice_length cb (oo + kp) (decDigits u ++ [(0 : UInt8)]) (by omega)
    omega
  have hidxE : EvE Gen.prog ⟨lcU, mU, false⟩
      (.bin .add (some IntTy.u64) (.var 2) (.var 3))
      (.int IntTy.u64 (kp + (decDigits u).length)) :=
    EvE.bin (evVarAt (m := mU) (ro := false) h2U) (evVarAt (m := mU) (ro := false) h3U)
      (evalAddU64 kp (decDigits u).length (by omega))
  have hretE : EvE Gen.prog ⟨lcU, mU, false⟩
      (.index (.var 0) (.bin .add (some IntTy.u64) (.var 2) (.var 3)) 1)
      (.ptr ob (oo + (kp + (decDigits u).length))) :=
    evIdx0 h0U hmU_ob (by rw [hblkUlen]; omega) _ hidxE
  exact ⟨lcU, mU, ExS.seq hcallU (ExS.ret hretE), hmemU⟩

/-- `tg3json__write_exp` (function id 274) writes `'e'`, then `'-'` if the
    signed `int` value of `u` in local 1 is negative, then the decimal digits
    of `|exp10|`, and returns the pointer to the byte just past the last digit
    (where `utoa` leaves a NUL byte). Requires `u ≠ 2147483648` (no `INT_MIN`
    negation) and `oo + 24 ≤ blk.length`. -/
theorem write_exp_correct {lc : Locals} {m : Mem} {u ob oo : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.int IntTy.i32 u))
    (hm : m ob = some blk) (hu : u < 4294967296) (hmin : u ≠ 2147483648)
    (hroom : oo + 24 ≤ blk.length) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_exp.body
      (.ret (some (.ptr ob
        (oo + ((if IntTy.toInt IntTy.i32 u < 0 then 2 else 1) +
          (decDigits (if IntTy.toInt IntTy.i32 u < 0 then 4294967296 - u else u)).length)))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo
        ([(101 : UInt8)] ++
          (if IntTy.toInt IntTy.i32 u < 0 then [(45 : UInt8)] else []) ++
          decDigits (if IntTy.toInt IntTy.i32 u < 0 then 4294967296 - u else u) ++
          [(0 : UInt8)])) := by
  have hevalLt : evalBin .lt (some IntTy.i32) (.int IntTy.i32 u) (.int IntTy.i32 0) =
      .ok (boolVal (decide (IntTy.toInt IntTy.i32 u < 0))) := evalLtI32Zero u hu
  have hset2a : ExS Gen.prog ⟨lc, m, false⟩
      (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lc.upd 2 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set (EvE.cast (t := IntTy.u64) (EvE.const _) (by rfl))
  let lcA := lc.upd 2 (.int IntTy.u64 0)
  have h0A : lcA 0 = some (.ptr ob oo) := by simp [lcA, h0]
  have h1A : lcA 1 = some (.int IntTy.i32 u) := by simp [lcA, h1]
  have h2A : lcA 2 = some (.int IntTy.u64 0) := by simp [lcA]
  have hstE := storeB0 h0A hm (by omega : oo + 0 < blk.length) (by omega : 101 < 256)
    (.var 2) (.cast IntTy.i8 (.const (.int IntTy.i32 101)))
    (evVarAt (m := m) (ro := false) h2A) (evCastI8 101 (by omega))
  have hm1_ob : (m.upd ob (splice blk (oo + 0) [(101 : UInt8)])) ob =
      some (splice blk (oo + 0) [(101 : UInt8)]) := Mem.upd_same _ _ _
  have hblk1len : (splice blk (oo + 0) [(101 : UInt8)]).length = blk.length :=
    splice_length blk (oo + 0) [(101 : UInt8)] (by
      have hl : ([(101 : UInt8)] : Block).length = 1 := rfl
      omega)
  have hadd1 : EvE Gen.prog ⟨lcA, m.upd ob (splice blk (oo + 0) [(101 : UInt8)]), false⟩
      (.bin .add (some IntTy.u64) (.var 2)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) (.int IntTy.u64 1) :=
    EvE.bin (evVarAt (m := _) (ro := false) h2A)
      (EvE.cast (t := IntTy.u64) (EvE.const _) (by rfl))
      (by rw [show (1 : Nat) = 0 + 1 from rfl]; exact evalAddU64 0 1 (by omega))
  have hset2b := ExS.set (i := 2) hadd1
  let lcB := lcA.upd 2 (.int IntTy.u64 1)
  have h0B : lcB 0 = some (.ptr ob oo) := by simp [lcB, h0A]
  have h1B : lcB 1 = some (.int IntTy.i32 u) := by simp [lcB, h1A]
  have h2B : lcB 2 = some (.int IntTy.u64 1) := by simp [lcB]
  by_cases hneg : IntTy.toInt IntTy.i32 u < 0
  · simp only [if_pos hneg]
    have hcondE : EvE Gen.prog ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩
        wCondE (boolVal true) := by
      rw [wCondE]
      refine EvE.bin (evVarAt (m := m.upd ob (splice blk (oo + 0) [(101 : UInt8)]))
        (ro := false) h1B) (EvE.const _) ?_
      rw [hevalLt]
      congr 1
      simp [hneg]
    have hstMinus := storeB0 h0B hm1_ob (by rw [hblk1len]; omega)
      (by omega : 45 < 256) (.var 2)
      (.cast IntTy.i8 (.const (.int IntTy.i32 45)))
      (evVarAt (m := _) (ro := false) h2B) (evCastI8 45 (by omega))
    let m2 := (m.upd ob (splice blk (oo + 0) [(101 : UInt8)])).upd ob
      (splice (splice blk (oo + 0) [101]) (oo + 1) [45])
    have hm2_clean : m2 = m.upd ob (splice blk oo ([101, 45] : Block)) :=
      merge_pre m ob blk [101] [45] oo (by simp; omega)
    have hadd2 : EvE Gen.prog ⟨lcB, m2, false⟩
        (.bin .add (some IntTy.u64) (.var 2)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) (.int IntTy.u64 2) :=
      EvE.bin (evVarAt (m := m2) (ro := false) h2B)
        (EvE.cast (t := IntTy.u64) (EvE.const _) (by rfl))
        (by rw [show (2 : Nat) = 1 + 1 from rfl]; exact evalAddU64 1 1 (by omega))
    have hset2c := ExS.set (i := 2) hadd2
    let lcC := lcB.upd 2 (.int IntTy.u64 2)
    have hnegE : EvE Gen.prog ⟨lcC, m2, false⟩ (.un .neg IntTy.i32 (.var 1))
        (.int IntTy.i32 (4294967296 - u)) :=
      EvE.un (evVarAt (m := m2) (ro := false) (by simp [lcC, h1B]))
        (evalNegI32 u hu hneg hmin)
    have hset1 := ExS.set (i := 1) hnegE
    let lcD := lcC.upd 1 (.int IntTy.i32 (4294967296 - u))
    have hnegBody : ExS Gen.prog ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩
        wNegStmt .normal ⟨lcD, m2, false⟩ := by
      rw [wNegStmt]
      exact ExS.seq hstMinus (ExS.seq hset2c hset1)
    have hite : ExS Gen.prog ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩
        (.ite wCondE wNegStmt .skip) .normal ⟨lcD, m2, false⟩ :=
      ExS.ite (bc := true) (b := .skip) hcondE (truthy_boolVal true) hnegBody
    have huMagN : 4294967296 - u < 2147483648 := by
      have hge : 2147483648 ≤ u := by
        by_cases hc : 2147483648 ≤ u
        · exact hc
        · simp [IntTy.toInt, IntTy.i32, IntTy.modulus,
            show ¬ u ≥ 2 ^ (32 - 1) by rw [show (2:Nat)^(32-1) = 2147483648 from by decide]; omega] at hneg
          omega
      omega
    have h10n := decDigits_len_le_10 (4294967296 - u) huMagN
    have h0D : lcD 0 = some (.ptr ob oo) := by simp [lcD, lcC, lcB, h0B, lcA, h0]
    have h1D : lcD 1 = some (.int IntTy.i32 (4294967296 - u)) := by simp [lcD]
    have h2D : lcD 2 = some (.int IntTy.u64 2) := by simp [lcD, lcC]
    have hcb : m2 ob = some (splice blk oo ([101, 45] : Block)) := by
      rw [hm2_clean]
      exact Mem.upd_same _ _ _
    have hcblen : (splice blk oo ([101, 45] : Block)).length = blk.length :=
      splice_length blk oo ([101, 45] : Block) (by simp; omega)
    obtain ⟨lcEnd, mEnd, htail, hmemEnd⟩ :=
      exp_call_tail h0D h1D h2D huMagN hcb hcblen hroom (by omega)
    have hmemFinal : mEnd = m.upd ob (splice blk oo
        ([101] ++ ([45] ++ (decDigits (4294967296 - u) ++ [0])))) := by
      rw [hmemEnd, hm2_clean]
      exact merge_pre m ob blk [101, 45] (decDigits (4294967296 - u) ++ [0]) oo
        (by simp; omega)
    refine ⟨lcEnd, mEnd, ?_, hmemFinal⟩
    rw [write_exp_body_eq]
    apply ExS.seq hset2a
    apply ExS.seq hstE
    apply ExS.seq hset2b
    apply ExS.seq hite
    exact htail
  · simp only [if_neg hneg]
    have huMag : u < 2147483648 := by
      simp [IntTy.toInt, IntTy.i32, IntTy.modulus] at hneg
      omega
    have h10p := decDigits_len_le_10 u huMag
    have hcondE : EvE Gen.prog ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩
        wCondE (boolVal false) := by
      rw [wCondE]
      refine EvE.bin (evVarAt (m := m.upd ob (splice blk (oo + 0) [(101 : UInt8)]))
        (ro := false) h1B) (EvE.const _) ?_
      rw [hevalLt]
      congr 1
      simp [hneg]
    have hite : ExS Gen.prog ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩
        (.ite wCondE wNegStmt .skip) .normal
        ⟨lcB, m.upd ob (splice blk (oo + 0) [101]), false⟩ :=
      ExS.ite (bc := false) (a := wNegStmt) (b := .skip) hcondE
        (truthy_boolVal false) ExS.skip
    have hcb : (m.upd ob (splice blk (oo + 0) [(101 : UInt8)])) ob =
        some (splice blk oo ([101] : Block)) := by
      exact Mem.upd_same _ _ _
    have hcblen : (splice blk oo ([101] : Block)).length = blk.length :=
      splice_length blk oo ([101] : Block) (by simp; omega)
    obtain ⟨lcEnd, mEnd, htail, hmemEnd⟩ :=
      exp_call_tail h0B h1B h2B huMag hcb hcblen hroom (by omega)
    have hmemFinal : mEnd = m.upd ob (splice blk oo
        ([101] ++ ([] : Block) ++ (decDigits u ++ [0]))) := by
      rw [hmemEnd]
      have hm' := merge_pre m ob blk [101] (decDigits u ++ [0]) oo
        (by simp; omega)
      simpa using hm'
    refine ⟨lcEnd, mEnd, ?_, hmemFinal⟩
    rw [write_exp_body_eq]
    apply ExS.seq hset2a
    apply ExS.seq hstE
    apply ExS.seq hset2b
    apply ExS.seq hite
    exact htail

/-- Call-statement form of `write_exp_correct` for function id 274 with
    destination local `d`. -/
theorem write_exp_call_dst {lc : Locals} {m : Mem} {u ob oo d : Nat} {blk : Block} {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr ob oo))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i32 u))
    (hu : u < 4294967296) (hmin : u ≠ 2147483648)
    (hroom : oo + 24 ≤ blk.length) (hm : m ob = some blk) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 274 [a0, a1]) .normal
      ⟨lc.upd d (.ptr ob
        (oo + ((if IntTy.toInt IntTy.i32 u < 0 then 2 else 1) +
          (decDigits (if IntTy.toInt IntTy.i32 u < 0 then 4294967296 - u else u)).length))),
        m', false⟩ ∧
      m' = m.upd ob (splice blk oo
        ([(101 : UInt8)] ++
          (if IntTy.toInt IntTy.i32 u < 0 then [(45 : UInt8)] else []) ++
          decDigits (if IntTy.toInt IntTy.i32 u < 0 then 4294967296 - u else u) ++
          [(0 : UInt8)])) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.ptr ob oo, .int IntTy.i32 u] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 274 = some Gen.tg3json__write_exp := rfl
  have f0 : frameLocals [0, 1] [.ptr ob oo, .int IntTy.i32 u] 0 = some (.ptr ob oo) := rfl
  have f1 : frameLocals [0, 1] [.ptr ob oo, .int IntTy.i32 u] 1 =
      some (.int IntTy.i32 u) := rfl
  obtain ⟨lc', m', hbody, hmem'⟩ :=
    write_exp_correct (lc := frameLocals [0, 1] [.ptr ob oo, .int IntTy.i32 u])
      f0 f1 hm hu hmin hroom
  refine ⟨m', ?_, hmem'⟩
  exact ExS.call_dst hargs hf rfl hbody

end GlTF.C.Proofs
