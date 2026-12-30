import GlTF.C.Proofs.T7Itoa

/-!
# T7: Unsigned integer formatting writer (`tg3json__utoa`)

`tg3json__utoa` (function id 273) formats a `uint64_t` as decimal ASCII and
writes a trailing NUL byte. Like `tg3json__itoa`, it is written with index
locals (`i`, `lo`, `hi`) and in-place reversal rather than a temporary array:
`tg3json__utoa_loop0` writes least-significant digits first and
`tg3json__utoa_loop1` reverses them. Because the loop bodies and local indices
(`val` = 2, `i` = 3, `lo` = 4, `hi` = 5, `t` = 6) match `tg3json__itoa`, the
loop ASTs are definitionally equal and reuse `itoa_loop0_lemma` and
`itoa_loop1_lemma` directly.

`utoa_correct` proves that starting from locals 0 and 1 holding the
`uint64_t` value and output pointer, `tg3json__utoa` writes `decDigits v`
followed by a NUL byte and returns `(decDigits v).length` (1 for `0`, at most
20 in general). `utoa_call_dst` lifts this to a `.call (some d) 273` statement.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def uZeroStmt : Stmt :=
  (.seq (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))))

private def uCondE : Expr :=
  .bin .eq (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))

private theorem utoa_body_eq : Gen.tg3json__utoa.body =
    (.seq (.set 2 (.var 0)) (.seq (.ite (.bin .eq (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.seq (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) .skip) (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.seq (.set 3 (.var 4)) (.seq tg3json__utoa_loop0 (.seq (.set 5 (.bin .sub (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq tg3json__utoa_loop1 (.seq (.store (.int IntTy.i8) (.index (.var 1) (.var 3) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) (.ret (some (.var 3))))))))))) := rfl

private theorem utoa_loop0_eq : tg3json__utoa_loop0 = tg3json__itoa_loop0 := rfl
private theorem utoa_loop1_eq : tg3json__utoa_loop1 = tg3json__itoa_loop1 := rfl

private theorem evByteIdxConst1 {lc : Locals} {m : Mem} {ro : Bool} {ob oo : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + 1 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.var 1) (.const (.int IntTy.i32 1)) 1) (.ptr ob (oo + 1)) := by
  refine EvE.index (evVarAt h1) (EvE.const _) ?_
  simp [IntTy.toInt, IntTy.i32, ptrAdd, hm]
  omega

private theorem evByteIdxConst0 {lc : Locals} {m : Mem} {ro : Bool} {ob oo : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.var 1) (.const (.int IntTy.i32 0)) 1) (.ptr ob oo) := by
  refine EvE.index (evVarAt h1) (EvE.const _) ?_
  simp [IntTy.toInt, IntTy.i32, ptrAdd, hm]
  omega

private theorem merge_seg_u (blk pre mid : Block) (oo lo : Nat) (b : UInt8)
    (hpre : pre.length = lo) (hroom : oo + pre.length + mid.length + 1 ≤ blk.length) :
    splice (splice (splice blk oo pre) (oo + lo) mid) (oo + (lo + mid.length)) [b] =
      splice blk oo (pre ++ mid ++ [b]) := by
  have e1 : splice (splice blk oo pre) (oo + lo) mid = splice blk oo (pre ++ mid) := by
    rw [← hpre]
    exact splice_append blk oo pre mid (by omega)
  have e2 : oo + (lo + mid.length) = oo + (pre ++ mid).length := by
    rw [← hpre]
    simp only [List.length_append]
  rw [e1, e2]
  apply splice_append
  have hl : ([b] : Block).length = 1 := rfl
  simp only [List.length_append, hl]
  omega

private theorem decDigits_len_le_20 (v : Nat) (hv : v < 18446744073709551616) :
    (decDigits v).length ≤ 20 := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [decDigits_zero]
    simp
  · have h10 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide
    have hl := lsdDigits_len_lt_10pow 20 v (by omega)
    rw [← lsdDigits_reverse_eq v (by omega)]
    simpa using hl

/-- `tg3json__utoa` (function id 273) writes the decimal ASCII digits of the
    `uint64_t` value `v` (or `'0'` when `v = 0`) followed by a NUL byte at
    `buf + oo` and returns the digit count. Requires space for the digits and a single NUL. -/
theorem utoa_correct_sized {lc : Locals} {m : Mem} {v ob oo : Nat} {blk : Block}
    (h0 : lc 0 = some (.int IntTy.u64 v)) (h1 : lc 1 = some (.ptr ob oo))
    (hm : m ob = some blk) (hv : v < 18446744073709551616) (hroom : oo + (decDigits v).length + 1 ≤ blk.length) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__utoa.body
      (.ret (some (.int IntTy.u64 (decDigits v).length))) ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo (decDigits v ++ [(0 : UInt8)])) := by
  have hset2 : ExS Gen.prog ⟨lc, m, false⟩ (.set 2 (.var 0)) .normal
      ⟨lc.upd 2 (.int IntTy.u64 v), m, false⟩ := ExS.set (evVarAt h0)
  let lcV := lc.upd 2 (.int IntTy.u64 v)
  have hl1V : lcV 1 = some (.ptr ob oo) := by simp [lcV, h1]
  have hl2V : lcV 2 = some (.int IntTy.u64 v) := by simp [lcV]
  by_cases hv0 : v = 0
  · subst v
    simp [decDigits_zero] at hroom
    have hcond : EvE Gen.prog ⟨lcV, m, false⟩ uCondE (boolVal true) := by
      have h := EvE.bin (evVarAt (m := m) (ro := false) hl2V) evCast0_u64
        (evalBin_eq_u64_lit 0 0 (by omega) (by omega))
      rw [uCondE]
      simpa using h
    have hm0len : oo ≤ blk.length := by omega
    have hst1 : ExS Gen.prog ⟨lcV, m, false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) .normal
        ⟨lcV, m.upd ob (splice blk oo [(48 : UInt8)]), false⟩ :=
      ExS.store (evByteIdxConst0 hl1V hm hm0len)
        (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 48)) (by rfl)) rfl
        (store_i8_byte m ob oo blk hm 48 (by omega) (by omega))
    have hm1ob : (m.upd ob (splice blk oo [(48 : UInt8)])) ob =
        some (splice blk oo [(48 : UInt8)]) := Mem.upd_same _ _ _
    have hblk1len : (splice blk oo [(48 : UInt8)]).length = blk.length :=
      splice_length blk oo [(48 : UInt8)] (by
        have hl : ([(48 : UInt8)] : Block).length = 1 := rfl
        omega)
    have hst2 : ExS Gen.prog
        ⟨lcV, m.upd ob (splice blk oo [(48 : UInt8)]), false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 1)) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal
        ⟨lcV, (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
          (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]), false⟩ :=
      ExS.store (evByteIdxConst1 hl1V hm1ob (by rw [hblk1len]; omega))
        (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 0)) (by rfl)) rfl
        (store_i8_byte _ ob (oo + 1) _ hm1ob 0 (by rw [hblk1len]; omega) (by omega))
    have hret := ExS.ret (evCast1_u64 (s := ⟨lcV, (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
      (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]), false⟩))
    have hzb : ExS Gen.prog ⟨lcV, m, false⟩ uZeroStmt
        (.ret (some (.int IntTy.u64 1)))
        ⟨lcV, (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
          (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]), false⟩ := by
      rw [uZeroStmt]
      exact ExS.seq hst1 (ExS.seq hst2 hret)
    have hite : ExS Gen.prog ⟨lcV, m, false⟩ (.ite uCondE uZeroStmt .skip)
        (.ret (some (.int IntTy.u64 1)))
        ⟨lcV, (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
          (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]), false⟩ :=
      ExS.ite (bc := true) (b := .skip) hcond (truthy_boolVal true) hzb
    have hstate : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__utoa.body
        (.ret (some (.int IntTy.u64 (decDigits 0).length)))
        ⟨lcV, (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
          (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]), false⟩ := by
      rw [utoa_body_eq, decDigits_zero]
      apply ExS.seq hset2
      apply ExS.seq_ret
      exact hite
    have hmem : (m.upd ob (splice blk oo [(48 : UInt8)])).upd ob
          (splice (splice blk oo [(48 : UInt8)]) (oo + 1) [(0 : UInt8)]) =
        m.upd ob (splice blk oo (decDigits 0 ++ [(0 : UInt8)])) := by
      rw [Mem.upd_upd]
      congr 1
      have hl : ([(48 : UInt8)] : Block).length = 1 := rfl
      have hm := merge_seg_u blk [] [48] oo 0 (0 : UInt8) rfl (by simp; omega)
      simpa [decDigits_zero, splice, List.take_zero] using hm
    exact ⟨_, _, hstate, hmem⟩
  · have hlenD := decDigits_len_le_20 v hv
    have hlenL : (lsdDigits v).length ≤ 20 := by
      rw [← lsdDigits_reverse_eq v (by omega)] at hlenD
      simpa using hlenD
    rw [← lsdDigits_reverse_eq v (by omega),List.length_reverse] at hroom
    have hcond : EvE Gen.prog ⟨lcV, m, false⟩ uCondE (boolVal false) := by
      have h := EvE.bin (evVarAt (m := m) (ro := false) hl2V) evCast0_u64
        (evalBin_eq_u64_lit v 0 (by omega) (by omega))
      rw [uCondE]
      simpa [hv0] using h
    have hite := ExS.ite (bc := false) (a := uZeroStmt) (b := .skip) hcond
      (truthy_boolVal false) ExS.skip
    have hset4 := ExS.set (i := 4) (evCast0_u64 (s := ⟨lcV, m, false⟩))
    let lcL := lcV.upd 4 (.int IntTy.u64 0)
    have hset4' : ExS Gen.prog ⟨lcV, m, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcL, m, false⟩ := hset4
    have hl4L : lcL 4 = some (.int IntTy.u64 0) := by simp [lcL]
    have hset3 := ExS.set (i := 3) (evVarAt (m := m) (ro := false) hl4L)
    let lcS := lcL.upd 3 (.int IntTy.u64 0)
    have hset3' : ExS Gen.prog ⟨lcL, m, false⟩ (.set 3 (.var 4)) .normal ⟨lcS, m, false⟩ := hset3
    have hl1S : lcS 1 = some (.ptr ob oo) := by simp [lcS, lcL, hl1V]
    have hl2S : lcS 2 = some (.int IntTy.u64 v) := by simp [lcS, lcL, hl2V]
    have hl3S : lcS 3 = some (.int IntTy.u64 0) := by simp [lcS]
    have hl4S : lcS 4 = some (.int IntTy.u64 0) := by simp [lcS, lcL]
    have hroom0 : oo + 0 + (lsdDigits v).length + 1 ≤ blk.length := by omega
    have hposB0 : 0 + (lsdDigits v).length + 2 ≤ 18446744073709551616 := by omega
    obtain ⟨lcA, mA, hl0, hmA_eq, hl2A, hl3A, hframe0⟩ :=
      itoa_loop0_lemma v hv ob oo 0 blk lcS m hroom0 hposB0 hl1S hl2S hl3S hm
    have h4A : lcA 4 = some (.int IntTy.u64 0) := by
      rw [hframe0 4 (by omega) (by omega)]
      exact hl4S
    have h1A : lcA 1 = some (.ptr ob oo) := by
      rw [hframe0 1 (by omega) (by omega)]
      exact hl1S
    have hl3A' : lcA 3 = some (.int IntTy.u64 ((lsdDigits v).length)) := by
      rw [hl3A]
      simp
    have hlenpos : 0 < (lsdDigits v).length := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      have he : lsdDigits v = [] := List.length_eq_zero_iff.mp hz
      rw [lsdDigits_cons v hv0] at he
      simp at he
    have hiE : EvE Gen.prog ⟨lcA, mA, false⟩
        (.bin .sub (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
        (.int IntTy.u64 ((lsdDigits v).length - 1)) :=
      EvE.bin (evVarAt (m := mA) (ro := false) hl3A') evCast1_u64
        (evalSubU64 ((lsdDigits v).length) 1 (by omega) (by omega))
    have hset5 := ExS.set (i := 5) hiE
    let lcB := lcA.upd 5 (.int IntTy.u64 ((lsdDigits v).length - 1))
    have hset5' : ExS Gen.prog ⟨lcA, mA, false⟩
        (.set 5 (.bin .sub (some IntTy.u64) (.var 3)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) .normal ⟨lcB, mA, false⟩ := hset5
    have h1B : lcB 1 = some (.ptr ob oo) := by simp [lcB, h1A]
    have h4B : lcB 4 = some (.int IntTy.u64 0) := by simp [lcB, Locals.upd, h4A]
    have h5B : lcB 5 = some (.int IntTy.u64 ((lsdDigits v).length - 1)) := by simp [lcB]
    have hmA_ob : mA ob = some
        (splice blk (oo + 0) ([] ++ lsdDigits v ++ [])) := by
      rw [hmA_eq]
      simp only [List.nil_append, List.append_nil]
      exact Mem.upd_same _ ob _
    have hR1 : (lsdDigits v).reverse = [] ++ (lsdDigits v).reverse ++ [] := by simp
    have hlo1 : 0 = 0 + ([] : Block).length := by simp
    have hhi1 : ((lsdDigits v).length - 1) + 1 = 0 + (lsdDigits v).length := by
      have h := hlenpos
      omega
    have hroom1 : oo + 0 + (([] : Block).length + (lsdDigits v).length + ([] : Block).length) ≤
        blk.length := by
      have h := hlenL
      simp
      omega
    have hpos64_1 : ((lsdDigits v).length - 1) + 1 < 18446744073709551616 := by omega
    have hcn1 : (lsdDigits v).length ≤ (lsdDigits v).length := Nat.le_refl _
    obtain ⟨lcC, mB, hl1loop, hmB_eq, hframe1⟩ :=
      itoa_loop1_lemma (lsdDigits v).length 0 ob oo blk (lsdDigits v).reverse
        [] (lsdDigits v) (lsdDigits v).reverse [] 0 ((lsdDigits v).length - 1)
        lcB mA hcn1 hR1 rfl hlo1 hhi1 hroom1 hpos64_1 h1B h4B h5B hmA_ob
    have h1C : lcC 1 = some (.ptr ob oo) := by
      rw [hframe1 1 (by omega) (by omega) (by omega)]
      exact h1B
    have h3C : lcC 3 = some (.int IntTy.u64 ((lsdDigits v).length)) := by
      rw [hframe1 3 (by omega) (by omega) (by omega)]
      exact hl3A'
    have hmB_ob : mB ob = some (splice blk (oo + 0) (lsdDigits v).reverse) := by
      rw [hmB_eq]
      exact Mem.upd_same _ ob _
    have hblkBlen : (splice blk (oo + 0) (lsdDigits v).reverse).length = blk.length :=
      splice_length blk (oo + 0) (lsdDigits v).reverse (by
        rw [List.length_reverse]
        omega)
    have hposEnd : oo + (lsdDigits v).length <
        (splice blk (oo + 0) (lsdDigits v).reverse).length := by
      rw [hblkBlen]
      omega
    have hstoreN := itoaStoreByte h1C hmB_ob hposEnd (by omega : 0 < 256)
      (.var 3) (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (evVarAt (m := mB) (ro := false) h3C)
      (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 0)) (by rfl))
    have hstoreN' : ExS Gen.prog ⟨lcC, mB, false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.var 3) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal
        ⟨lcC, mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]), false⟩ := by
      simpa using hstoreN
    have hretE : EvE Gen.prog ⟨lcC, mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]), false⟩
        (.var 3) (.int IntTy.u64 ((lsdDigits v).length)) := evVarAt h3C
    have hret := ExS.ret hretE
    have hbodyTail : ExS Gen.prog ⟨lcV, m, false⟩
        (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.seq (.set 3 (.var 4))
            (.seq tg3json__utoa_loop0
              (.seq (.set 5 (.bin .sub (some IntTy.u64) (.var 3)
                (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
                (.seq tg3json__utoa_loop1
                  (.seq (.store (.int IntTy.i8) (.index (.var 1) (.var 3) 1)
                    (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
                    (.ret (some (.var 3)))))))))
        (.ret (some (.int IntTy.u64 ((lsdDigits v).length))))
        ⟨lcC, mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]), false⟩ := by
      apply ExS.seq hset4'
      apply ExS.seq hset3'
      rw [utoa_loop0_eq]
      apply ExS.seq hl0
      apply ExS.seq hset5'
      rw [utoa_loop1_eq]
      apply ExS.seq hl1loop
      exact ExS.seq hstoreN' hret
    have hiteFull : ExS Gen.prog ⟨lcV, m, false⟩ (.seq (.ite uCondE uZeroStmt .skip)
        (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.seq (.set 3 (.var 4))
            (.seq tg3json__utoa_loop0
              (.seq (.set 5 (.bin .sub (some IntTy.u64) (.var 3)
                (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
                (.seq tg3json__utoa_loop1
                  (.seq (.store (.int IntTy.i8) (.index (.var 1) (.var 3) 1)
                    (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
                    (.ret (some (.var 3))))))))))
        (.ret (some (.int IntTy.u64 ((lsdDigits v).length))))
        ⟨lcC, mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]), false⟩ :=
      ExS.seq hite hbodyTail
    have hlenEq : (lsdDigits v).length = (decDigits v).length := by
      rw [← lsdDigits_reverse_eq v (by omega), List.length_reverse]
    have hstate : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__utoa.body
        (.ret (some (.int IntTy.u64 (decDigits v).length)))
        ⟨lcC, mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]), false⟩ := by
      rw [utoa_body_eq, ← hlenEq]
      exact ExS.seq hset2 hiteFull
    have hmem : mB.upd ob (splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)]) =
        m.upd ob (splice blk oo (decDigits v ++ [(0 : UInt8)])) := by
      rw [hmB_eq, hmA_eq, Mem.upd_upd, Mem.upd_upd]
      congr 1
      show splice (splice blk (oo + 0) (lsdDigits v).reverse)
          (oo + (lsdDigits v).length) [(0 : UInt8)] = splice blk oo (decDigits v ++ [(0 : UInt8)])
      have hleft : (oo + 0) = oo := by omega
      rw [hleft]
      rw [lsdDigits_reverse_eq v (by omega), hlenEq]
      exact splice_append blk oo (decDigits v) [(0 : UInt8)] (by simp; omega)

    exact ⟨_, _, hstate, hmem⟩

theorem utoa_correct {lc : Locals} {m : Mem} {v ob oo : Nat} {blk : Block}
    (h0 : lc 0 = some (.int IntTy.u64 v)) (h1 : lc 1 = some (.ptr ob oo))
    (hm : m ob = some blk) (hv : v < 18446744073709551616) (hroom : oo + 22 ≤ blk.length) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__utoa.body
      (.ret (some (.int IntTy.u64 (decDigits v).length))) ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo (decDigits v ++ [(0 : UInt8)])) :=
  utoa_correct_sized h0 h1 hm hv (by have := decDigits_len_le_20 v hv; omega)


/-- Call-statement form of `utoa_correct_sized` for function id 273 with
    destination local `d`. -/
theorem utoa_call_dst_sized {lc : Locals} {m : Mem} {v ob oo d : Nat} {blk : Block} {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.int IntTy.u64 v))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr ob oo))
    (hv : v < 18446744073709551616) (hroom : oo + (decDigits v).length + 1 ≤ blk.length)
    (hm : m ob = some blk) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 273 [a0, a1]) .normal
      ⟨lc.upd d (.int IntTy.u64 (decDigits v).length), m', false⟩ ∧
      m' = m.upd ob (splice blk oo (decDigits v ++ [(0 : UInt8)])) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.int IntTy.u64 v, .ptr ob oo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 273 = some Gen.tg3json__utoa := rfl
  have f0 : frameLocals [0, 1] [.int IntTy.u64 v, .ptr ob oo] 0 = some (.int IntTy.u64 v) := rfl
  have f1 : frameLocals [0, 1] [.int IntTy.u64 v, .ptr ob oo] 1 = some (.ptr ob oo) := rfl
  obtain ⟨lc', m', hbody, hmem'⟩ :=
    utoa_correct_sized (lc := frameLocals [0, 1] [.int IntTy.u64 v, .ptr ob oo]) f0 f1 hm hv hroom
  refine ⟨m', ?_, hmem'⟩
  exact ExS.call_dst hargs hf rfl hbody


theorem utoa_call_dst {lc : Locals} {m : Mem} {v ob oo d : Nat} {blk : Block} {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.int IntTy.u64 v))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr ob oo))
    (hv : v < 18446744073709551616) (hroom : oo + 22 ≤ blk.length)
    (hm : m ob = some blk) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 273 [a0, a1]) .normal
      ⟨lc.upd d (.int IntTy.u64 (decDigits v).length), m', false⟩ ∧
      m' = m.upd ob (splice blk oo (decDigits v ++ [(0 : UInt8)])) :=
  utoa_call_dst_sized ha0 ha1 hv (by have := decDigits_len_le_20 v hv; omega) hm

end GlTF.C.Proofs
