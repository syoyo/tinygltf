import GlTF.C.Proofs.T7FpClass
import GlTF.C.Proofs.T7Escape

/-!
# T7: dtoa special-value token writer

`tg3json__dtoa_special_bits` (function id 282, extracted from the prefix of
`tg3json__dtoa_c`) writes the JSON token for binary64 NaN (`nan`), infinities
(`inf`, `-inf`), signed zeros (`0`, `-0.0`) and exact `±1` (`1`, `-1`) at
`buf` (without NUL terminator) and returns its byte length, or returns `0`
and leaves memory untouched when ordinary decimal formatting is required.

`dtoa_special_bits_correct` proves the body contract and
`dtoa_special_bits_call_dst` lifts it to `.call (some d) 282 [bits, buf]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Non-finite / exact zero / exact one token bytes (without NUL), or `[]`
    when the value needs ordinary decimal formatting. -/
def specialToken (bits : Nat) : List UInt8 :=
  if isNanBits bits then [110, 97, 110]
  else if isInfBits bits then
    if bits < 9223372036854775808 then [105, 110, 102] else [45, 105, 110, 102]
  else if bits &&& 0x7fffffffffffffff = 0 then
    if bits < 9223372036854775808 then [48] else [45, 48, 46, 48]
  else if bits = 0x3ff0000000000000 then [49]
  else if bits = 0xbff0000000000000 then [45, 49]
  else []

private theorem upd_self_of_mem {m : Mem} {ob : Nat} {blk : Block}
    (hm : m ob = some blk) : m.upd ob blk = m := by
  funext b'
  by_cases h : b' = ob
  · subst h
    simp [Mem.upd, hm]
  · simp [Mem.upd, h]

private theorem splice_len_eq (blk : Block) (o : Nat) (bs : List UInt8)
    (ho : o + bs.length ≤ blk.length) :
    (splice blk o bs).length = blk.length :=
  splice_length blk o bs (by simpa using ho)

private theorem castU64toI32Small {s : State} {e : Expr} {k : Nat}
    (he : EvE Gen.prog s e (.int IntTy.u64 k)) (hk : k < 2147483648) :
    EvE Gen.prog s (.cast IntTy.i32 e) (.int IntTy.i32 k) := by
  refine EvE.cast he ?_
  simp [evalCast, IntTy.i32, IntTy.u64, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  omega

private theorem castU64Self {s : State} {e : Expr} {v : Nat}
    (he : EvE Gen.prog s e (.int IntTy.u64 v)) (hv : v < 18446744073709551616) :
    EvE Gen.prog s (.cast IntTy.u64 e) (.int IntTy.u64 v) :=
  EvE.cast he (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hv])

private theorem constByteCast {s : State} (v : Nat) (hv : v < 128) :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 v))) (.int IntTy.i8 v) := by
  refine EvE.cast (EvE.const _) ?_
  simp [evalCast, IntTy.i8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  omega

private theorem retU64Const {lc : Locals} {m : Mem} {v : Nat} (hv : v < 100) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 v)))))
      (.ret (some (.int IntTy.u64 v))) ⟨lc, m, false⟩ := by
  apply ExS.ret
  refine EvE.cast (EvE.const _) ?_
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  omega

private def bStore (k v : Nat) : Stmt :=
  .store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 k)) 1)
    (.cast IntTy.i8 (.const (.int IntTy.i32 v)))

private theorem stByte {lc : Locals} {m : Mem} {ob oo k : Nat}
    {orig : Block} {ws : List UInt8}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some orig)
    (hws : ws.length = k) (hroom : oo + k + 1 ≤ orig.length)
    (hkN : k < 2147483648) (v : Nat) (hv : v < 128) :
    ExS Gen.prog ⟨lc, m.upd ob (splice orig oo ws), false⟩
      (bStore k v) .normal
      ⟨lc, m.upd ob (splice orig oo (ws ++ [v.toUInt8])), false⟩ := by
  have hv256 : v < 256 := by omega
  have hlenCur := splice_len_eq orig oo ws (by rw [hws]; omega)
  have hmCur : (m.upd ob (splice orig oo ws)) ob = some (splice orig oo ws) :=
    Mem.upd_same _ _ _
  have hptr : EvE Gen.prog ⟨lc, m.upd ob (splice orig oo ws), false⟩
      (.index (.var 1) (.const (.int IntTy.i32 k)) 1) (.ptr ob (oo + k)) := by
    refine EvE.index (EvE.var h1) (EvE.const _) ?_
    change ptrAdd (m.upd ob (splice orig oo ws)) (.ptr ob oo)
      (IntTy.i32.toInt k * 1) = .ok (.ptr ob (oo + k))
    have hto : IntTy.i32.toInt k = (k : Int) := by
      simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
      omega
    rw [hto]
    simp only [ptrAdd, hmCur, Int.mul_one]
    split
    · rename_i h
      rw [show ((oo : Int) + (k : Int)) = ((oo + k : Nat) : Int) from by omega,
        Int.toNat_natCast]
    · rename_i h
      exfalso
      apply h
      omega
  have hst := ExS.store hptr (constByteCast v hv) (s := ⟨lc, m.upd ob (splice orig oo ws), false⟩) rfl
    (store_i8_byte _ ob (oo + k) (splice orig oo ws) hmCur v (by rw [hlenCur]; omega) hv256)
  have hmeq : ((m.upd ob (splice orig oo ws)).upd ob
      (splice (splice orig oo ws) (oo + k) [((v : Nat).toUInt8)]))
      = m.upd ob (splice orig oo (ws ++ [((v : Nat).toUInt8)])) := by
    rw [Mem.upd_upd]
    congr 1
    rw [← hws]
    exact splice_append orig oo ws [((v : Nat).toUInt8)] (by simp [hws]; omega)
  rw [hmeq] at hst
  exact hst

private theorem evLandB2 {s : State} {e1 e2 : Expr} {b1 b2 : Bool}
    (he1 : EvE Gen.prog s e1 (boolVal b1)) (he2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.land e1 e2) (boolVal (b1 && b2)) := by
  cases b1
  · exact EvE.land_false he1 (truthy_boolVal false)
  · exact EvE.land_true he1 (truthy_boolVal true) he2 (truthy_boolVal b2)

private theorem isNanBodyRo {lc : Locals} {m : Mem} {ro : Bool} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__is_nan_bits.body
      (.ret (some (boolVal (isNanBits bits)))) ⟨lc, m, ro⟩ := by
  have hM1 : (0x7ff0000000000000 : Nat) < 18446744073709551616 := by decide
  have hM2 : (0x000fffffffffffff : Nat) < 18446744073709551616 := by decide
  have hc : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.var 0)) (.int IntTy.u64 bits) :=
    castU64Self (evVarAt h0) hbits
  have e1b := EvE.bin hc (EvE.const _) (td_evalBin_band_u64 bits 0x7ff0000000000000 hbits hM1)
  have e1 := EvE.bin e1b (EvE.const _)
    (evalBin_eq_u64_lit (bits &&& 0x7ff0000000000000) 0x7ff0000000000000
      (by have := Nat.and_le_left (n := bits) (m := 0x7ff0000000000000); omega) hM1)
  have e2b := EvE.bin hc (EvE.const _) (td_evalBin_band_u64 bits 0x000fffffffffffff hbits hM2)
  have z64 : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) (by rfl)
  have e2 := EvE.bin e2b z64
    (evalBin_ne_u64 (bits &&& 0x000fffffffffffff) 0
      (by have := Nat.and_le_left (n := bits) (m := 0x000fffffffffffff); omega) (by decide))
  exact ExS.ret (evLandB2 e1 e2)

private theorem isInfBodyRo {lc : Locals} {m : Mem} {ro : Bool} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__is_inf_bits.body
      (.ret (some (boolVal (isInfBits bits)))) ⟨lc, m, ro⟩ := by
  have hM : (0x7fffffffffffffff : Nat) < 18446744073709551616 := by decide
  have hc : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.var 0)) (.int IntTy.u64 bits) :=
    castU64Self (evVarAt h0) hbits
  have e1b := EvE.bin hc (EvE.const _) (td_evalBin_band_u64 bits 0x7fffffffffffffff hbits hM)
  have e1 := EvE.bin e1b (EvE.const _)
    (evalBin_eq_u64_lit (bits &&& 0x7fffffffffffffff) 0x7ff0000000000000
      (by have := Nat.and_le_left (n := bits) (m := 0x7fffffffffffffff); omega) (by decide))
  exact ExS.ret e1

private theorem callNanCond {lc : Locals} {m : Mem} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 278 [.var 0]) (boolVal (isNanBits bits)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0] [.int IntTy.u64 bits] :=
    EvArgs.cons (evVarAt h0) EvArgs.nil
  refine EvE.call (s' := ⟨frameLocals [0] [.int IntTy.u64 bits], m, true⟩) hargs (fn := Gen.tg3json__is_nan_bits) rfl rfl ?_
  exact isNanBodyRo (lc := frameLocals [0] [.int IntTy.u64 bits]) rfl hbits

private theorem callInfCond {lc : Locals} {m : Mem} {bits : Nat}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (hbits : bits < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 279 [.var 0]) (boolVal (isInfBits bits)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0] [.int IntTy.u64 bits] :=
    EvArgs.cons (evVarAt h0) EvArgs.nil
  refine EvE.call (s' := ⟨frameLocals [0] [.int IntTy.u64 bits], m, true⟩) hargs (fn := Gen.tg3json__is_inf_bits) rfl rfl ?_
  exact isInfBodyRo (lc := frameLocals [0] [.int IntTy.u64 bits]) rfl hbits

private def retS (n : Nat) : Stmt :=
  .ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 n))))

private def st1B (a n : Nat) : Stmt := .seq (bStore 0 a) (retS n)
private def st2B (a b n : Nat) : Stmt := .seq (bStore 0 a) (.seq (bStore 1 b) (retS n))
private def st3B (a b c n : Nat) : Stmt := .seq (bStore 0 a) (.seq (bStore 1 b) (.seq (bStore 2 c) (retS n)))
private def st4B (a b c d n : Nat) : Stmt := .seq (bStore 0 a) (.seq (bStore 1 b) (.seq (bStore 2 c) (.seq (bStore 3 d) (retS n))))

private theorem storeB1 {lc : Locals} {m : Mem} {ob oo : Nat}
    {orig : Block} (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some orig)
    (hroom : oo + 4 ≤ orig.length) (a n : Nat) (ha : a < 128) (hn : n < 100) :
    ExS Gen.prog ⟨lc, m, false⟩ (st1B a n) (.ret (some (.int IntTy.u64 n)))
      ⟨lc, m.upd ob (splice orig oo [a.toUInt8]), false⟩ := by
  have h0 := stByte (k := 0) (ws := []) (by simpa using h1) hm rfl (by omega) (by omega) a ha
  rw [List.nil_append, splice_nil, upd_self_of_mem hm] at h0
  exact ExS.seq h0 (retU64Const hn)

private theorem storeB2 {lc : Locals} {m : Mem} {ob oo : Nat}
    {orig : Block} (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some orig)
    (hroom : oo + 4 ≤ orig.length) (a b n : Nat) (ha : a < 128) (hb : b < 128)
    (hn : n < 100) :
    ExS Gen.prog ⟨lc, m, false⟩ (st2B a b n) (.ret (some (.int IntTy.u64 n)))
      ⟨lc, m.upd ob (splice orig oo [a.toUInt8, b.toUInt8]), false⟩ := by
  have h0 := stByte (k := 0) (ws := []) (by simpa using h1) hm rfl (by omega) (by omega) a ha
  rw [List.nil_append, splice_nil, upd_self_of_mem hm] at h0
  have h1s := stByte (m := m) (k := 1) (ws := [a.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) b hb
  exact ExS.seq h0 (ExS.seq h1s (retU64Const hn))

private theorem storeB3 {lc : Locals} {m : Mem} {ob oo : Nat}
    {orig : Block} (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some orig)
    (hroom : oo + 4 ≤ orig.length) (a b c n : Nat) (ha : a < 128) (hb : b < 128)
    (hc : c < 128) (hn : n < 100) :
    ExS Gen.prog ⟨lc, m, false⟩ (st3B a b c n) (.ret (some (.int IntTy.u64 n)))
      ⟨lc, m.upd ob (splice orig oo [a.toUInt8, b.toUInt8, c.toUInt8]), false⟩ := by
  have h0 := stByte (k := 0) (ws := []) (by simpa using h1) hm rfl (by omega) (by omega) a ha
  rw [List.nil_append, splice_nil, upd_self_of_mem hm] at h0
  have h1s := stByte (m := m) (k := 1) (ws := [a.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) b hb
  have h2s := stByte (m := m) (k := 2) (ws := [a.toUInt8, b.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) c hc
  exact ExS.seq h0 (ExS.seq h1s (ExS.seq h2s (retU64Const hn)))

private theorem storeB4 {lc : Locals} {m : Mem} {ob oo : Nat}
    {orig : Block} (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some orig)
    (hroom : oo + 4 ≤ orig.length) (a b c d n : Nat) (ha : a < 128) (hb : b < 128)
    (hc : c < 128) (hd : d < 128) (hn : n < 100) :
    ExS Gen.prog ⟨lc, m, false⟩ (st4B a b c d n) (.ret (some (.int IntTy.u64 n)))
      ⟨lc, m.upd ob (splice orig oo
        [a.toUInt8, b.toUInt8, c.toUInt8, d.toUInt8]), false⟩ := by
  have h0 := stByte (k := 0) (ws := []) (by simpa using h1) hm rfl (by omega) (by omega) a ha
  rw [List.nil_append, splice_nil, upd_self_of_mem hm] at h0
  have h1s := stByte (m := m) (k := 1) (ws := [a.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) b hb
  have h2s := stByte (m := m) (k := 2) (ws := [a.toUInt8, b.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) c hc
  have h3s := stByte (m := m) (k := 3) (ws := [a.toUInt8, b.toUInt8, c.toUInt8])
    (by simpa using h1) hm rfl (by omega) (by omega) d hd
  exact ExS.seq h0 (ExS.seq h1s (ExS.seq h2s (ExS.seq h3s (retU64Const hn))))

private def set2S : Stmt :=
  .set 2 (.cast IntTy.i32 (.bin .shr (some IntTy.u64) (.var 0) (.const (.int IntTy.i32 63))))

private def set3S : Stmt :=
  .set 3 (.cast IntTy.u64 (.bin .band (some IntTy.u64) (.cast IntTy.u64 (.var 0))
    (.const (.int IntTy.u64 9223372036854775807))))

private def tailS : Stmt :=
  (.seq (.ite (.call 278 [.var 0]) (st3B 110 97 110 3) .skip)
    (.seq (.ite (.call 279 [.var 0])
          (.seq (.ite (.var 2) (st4B 45 105 110 102 4) .skip) (st3B 105 110 102 3)) .skip)
      (.seq (.ite (.bin .eq (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1)) .skip)
        (.seq (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
              (.const (.int IntTy.u64 4607182418800017408))) (st1B 49 1) .skip)
          (.seq (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
              (.const (.int IntTy.u64 13830554455654793216))) (st2B 45 49 2) .skip)
            (retS 0))))))

private theorem bodyEq : Gen.tg3json__dtoa_special_bits.body =
    .seq set2S (.seq set3S tailS) := rfl

/-- Functional correctness of `tg3json__dtoa_special_bits` (id 282): writes
    `specialToken bits` at `buf` (or nothing when it is `[]`) and returns its
    length as a `u64` `size_t`. -/
theorem dtoa_special_bits_correct {lc : Locals} {m : Mem} {ob oo bits : Nat} {blk : Block}
    (h0 : lc 0 = some (.int IntTy.u64 bits)) (h1 : lc 1 = some (.ptr ob oo))
    (hbits : bits < 18446744073709551616) (hm : m ob = some blk)
    (hroom : oo + 4 ≤ blk.length) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__dtoa_special_bits.body
      (.ret (some (.int IntTy.u64 (specialToken bits).length))) ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo (specialToken bits)) := by
  let negB : Nat := if bits < 9223372036854775808 then 0 else 1
  let abits : Nat := bits &&& 0x7fffffffffffffff
  have hbit63 : bits / 2 ^ 63 = negB := by
    simp only [negB]
    split <;> omega
  have hnegB : negB < 2147483648 := by simp [negB]; split <;> omega
  have habits : abits < 18446744073709551616 := by
    have hle : abits ≤ bits := Nat.and_le_left
    omega
  have hset2 : ExS Gen.prog ⟨lc, m, false⟩ set2S .normal
      ⟨lc.upd 2 (.int IntTy.i32 negB), m, false⟩ := by
    apply ExS.set
    refine castU64toI32Small (k := negB) (EvE.bin (evVarAt h0) (EvE.const _) ?_) hnegB
    have hs := td_evalBin_shr_u64 bits 63 hbits (by decide)
    rw [hbit63] at hs
    exact hs
  have lc1_0 : (lc.upd 2 (.int IntTy.i32 negB)) 0 = some (.int IntTy.u64 bits) := by simp [h0]
  have hset3 : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 negB), m, false⟩ set3S .normal
      ⟨(lc.upd 2 (.int IntTy.i32 negB)).upd 3 (.int IntTy.u64 abits), m, false⟩ := by
    apply ExS.set
    exact castU64Self (EvE.bin (castU64Self (evVarAt lc1_0) hbits) (EvE.const _)
      (td_evalBin_band_u64 bits 9223372036854775807 hbits (by decide))) habits
  let lcF := (lc.upd 2 (.int IntTy.i32 negB)).upd 3 (.int IntTy.u64 abits)
  have f0 : lcF 0 = some (.int IntTy.u64 bits) := by simp [lcF, h0]
  have f1 : lcF 1 = some (.ptr ob oo) := by simp [lcF, h1]
  have f2 : lcF 2 = some (.int IntTy.i32 negB) := by simp [lcF]
  have f3 : lcF 3 = some (.int IntTy.u64 abits) := by simp [lcF]
  have hv2zero : (bits < 9223372036854775808 →
      EvE Gen.prog ⟨lcF, m, false⟩ (.var 2) (.int IntTy.i32 0)) := by
    intro hlt
    have hn0 : negB = 0 := by simp [negB, hlt]
    exact evVarAt (by rw [hn0] at f2; exact f2)
  have hv2one : (bits ≥ 9223372036854775808 →
      EvE Gen.prog ⟨lcF, m, false⟩ (.var 2) (.int IntTy.i32 1)) := by
    intro hge
    have hn1 : negB = 1 := by simp [negB]; omega
    exact evVarAt (by rw [hn1] at f2; exact f2)
  have abEq0 : EvE Gen.prog ⟨lcF, m, false⟩
      (.bin .eq (some IntTy.u64) (.var 3)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal (abits = 0)) := by
    have z64 : EvE Gen.prog ⟨lcF, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) (by rfl)
    exact EvE.bin (evVarAt f3) z64 (evalBin_eq_u64_lit abits 0 habits (by decide))
  have eq1E : EvE Gen.prog ⟨lcF, m, false⟩
      (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
        (.const (.int IntTy.u64 4607182418800017408))) (boolVal (bits = 0x3ff0000000000000)) :=
    EvE.bin (castU64Self (evVarAt f0) hbits) (EvE.const _)
      (evalBin_eq_u64_lit bits 4607182418800017408 hbits (by decide))
  have eqM1E : EvE Gen.prog ⟨lcF, m, false⟩
      (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
        (.const (.int IntTy.u64 13830554455654793216))) (boolVal (bits = 0xbff0000000000000)) :=
    EvE.bin (castU64Self (evVarAt f0) hbits) (EvE.const _)
      (evalBin_eq_u64_lit bits 13830554455654793216 hbits (by decide))
  have nanEv := callNanCond (m := m) (lc := lcF) f0 hbits
  have infEv := callInfCond (m := m) (lc := lcF) f0 hbits
  rw [bodyEq]
  by_cases hNan : isNanBits bits = true
  · have hlen : (specialToken bits).length = 3 := by simp [specialToken, hNan]
    have htok : specialToken bits = [((110 : Nat).toUInt8), ((97 : Nat).toUInt8), ((110 : Nat).toUInt8)] := by
      simp [specialToken, hNan]
    rw [hlen, htok]
    refine ⟨lcF, m.upd ob (splice blk oo [(110 : Nat).toUInt8, (97 : Nat).toUInt8, (110 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
    exact ExS.seq_ret (ExS.ite (bc := true) nanEv (by rw [hNan]; exact truthy_boolVal true)
      (storeB3 f1 hm hroom 110 97 110 3 (by decide) (by decide) (by decide) (by omega)))
  · have hNanF : isNanBits bits = false := by simp [hNan]
    have hnanT : truthy (boolVal (isNanBits bits)) = .ok false := by
      rw [hNanF]; exact truthy_boolVal false
    by_cases hInf : isInfBits bits = true
    · have hInfT : isInfBits bits = true := hInf
      by_cases hlt : bits < 9223372036854775808
      · have hlen : (specialToken bits).length = 3 := by simp [specialToken, hNanF, hInf, hlt]
        have htok : specialToken bits = [((105 : Nat).toUInt8), ((110 : Nat).toUInt8), ((102 : Nat).toUInt8)] := by
          simp [specialToken, hNanF, hInf, hlt]
        rw [hlen, htok]
        refine ⟨lcF, m.upd ob (splice blk oo [(105 : Nat).toUInt8, (110 : Nat).toUInt8, (102 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
        have hInfBody : ExS Gen.prog ⟨lcF, m, false⟩
            (.seq (.ite (.var 2) (st4B 45 105 110 102 4) .skip) (st3B 105 110 102 3))
            _ _ :=
          ExS.seq (ExS.ite (bc := false) (hv2zero hlt) (by rfl) ExS.skip)
            (storeB3 f1 hm hroom 105 110 102 3 (by decide) (by decide) (by decide) (by omega))
        refine ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip) ?_
        exact ExS.seq_ret (ExS.ite (bc := true) infEv (by rw [hInf]; exact truthy_boolVal true) hInfBody)
      · have hge : bits ≥ 9223372036854775808 := by omega
        have hlen : (specialToken bits).length = 4 := by
          simp [specialToken, hNanF, hInf, hlt]
        have htok : specialToken bits =
            [((45 : Nat).toUInt8), ((105 : Nat).toUInt8), ((110 : Nat).toUInt8), ((102 : Nat).toUInt8)] := by
          simp [specialToken, hNanF, hInf, hlt]
        rw [hlen, htok]
        refine ⟨lcF, m.upd ob (splice blk oo [(45 : Nat).toUInt8, (105 : Nat).toUInt8, (110 : Nat).toUInt8, (102 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
        have hInfBody : ExS Gen.prog ⟨lcF, m, false⟩
            (.seq (.ite (.var 2) (st4B 45 105 110 102 4) .skip) (st3B 105 110 102 3))
            _ _ :=
          ExS.seq_ret (ExS.ite (bc := true) (hv2one hge) (by rfl)
            (storeB4 f1 hm hroom 45 105 110 102 4 (by decide) (by decide) (by decide) (by decide) (by omega)))
        refine ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip) ?_
        exact ExS.seq_ret (ExS.ite (bc := true) infEv (by rw [hInf]; exact truthy_boolVal true) hInfBody)
    · have hInfF : isInfBits bits = false := by simp [hInf]
      have hinfT : truthy (boolVal (isInfBits bits)) = .ok false := by
        rw [hInfF]; exact truthy_boolVal false
      have hskipInf : ExS Gen.prog ⟨lcF, m, false⟩
          (.ite (.call 279 [.var 0])
            (.seq (.ite (.var 2) (st4B 45 105 110 102 4) .skip) (st3B 105 110 102 3)) .skip)
          .normal ⟨lcF, m, false⟩ :=
        ExS.ite (bc := false) infEv hinfT ExS.skip
      by_cases hab0 : abits = 0
      · by_cases hlt : bits < 9223372036854775808
        · have hab : bits &&& 0x7fffffffffffffff = 0 := hab0
          have hlen : (specialToken bits).length = 1 := by simp [specialToken, hNanF, hInf, hab, hlt]
          have htok : specialToken bits = [((48 : Nat).toUInt8)] := by
            simp [specialToken, hNanF, hInf, hab, hlt]
          rw [hlen, htok]
          refine ⟨lcF, m.upd ob (splice blk oo [(48 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
          have hZBody : ExS Gen.prog ⟨lcF, m, false⟩
              (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1))
              _ _ :=
            ExS.seq (ExS.ite (bc := false) (hv2zero hlt) (by rfl) ExS.skip)
              (storeB1 f1 hm hroom 48 1 (by decide) (by omega))
          have hZeroIf : ExS Gen.prog ⟨lcF, m, false⟩
              (.ite (.bin .eq (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
                (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1)) .skip)
              _ _ :=
            ExS.ite (bc := true) abEq0 (by rw [hab0]; exact truthy_boolVal true) hZBody
          exact ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip)
            (ExS.seq hskipInf (ExS.seq_ret hZeroIf))
        · have hge : bits ≥ 9223372036854775808 := by omega
          have hab : bits &&& 0x7fffffffffffffff = 0 := hab0
          have hlen : (specialToken bits).length = 4 := by simp [specialToken, hNanF, hInf, hab, hlt]
          have htok : specialToken bits =
              [((45 : Nat).toUInt8), ((48 : Nat).toUInt8), ((46 : Nat).toUInt8), ((48 : Nat).toUInt8)] := by
            simp [specialToken, hNanF, hInf, hab, hlt]
          rw [hlen, htok]
          refine ⟨lcF, m.upd ob (splice blk oo [(45 : Nat).toUInt8, (48 : Nat).toUInt8, (46 : Nat).toUInt8, (48 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
          have hZBody : ExS Gen.prog ⟨lcF, m, false⟩
              (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1))
              _ _ :=
            ExS.seq_ret (ExS.ite (bc := true) (hv2one hge) (by rfl)
              (storeB4 f1 hm hroom 45 48 46 48 4 (by decide) (by decide) (by decide) (by decide) (by omega)))
          have hZeroIf : ExS Gen.prog ⟨lcF, m, false⟩
              (.ite (.bin .eq (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
                (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1)) .skip)
              _ _ :=
            ExS.ite (bc := true) abEq0 (by rw [hab0]; exact truthy_boolVal true) hZBody
          exact ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip)
            (ExS.seq hskipInf (ExS.seq_ret hZeroIf))
      · have habF : ¬ abits = 0 := hab0
        have habTruth : truthy (boolVal (decide (abits = 0))) = .ok false := by
          simp [hab0, truthy_boolVal]
        have hskipAb : ExS Gen.prog ⟨lcF, m, false⟩
            (.ite (.bin .eq (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.seq (.ite (.var 2) (st4B 45 48 46 48 4) .skip) (st1B 48 1)) .skip) .normal ⟨lcF, m, false⟩ :=
          ExS.ite (bc := false) abEq0 habTruth ExS.skip
        by_cases h1b : bits = 0x3ff0000000000000
        · have h1bD : bits = 4607182418800017408 := h1b
          have hab : ¬ bits &&& 0x7fffffffffffffff = 0 := fun h => hab0 h
          have htok : specialToken bits = [((49 : Nat).toUInt8)] := by
            unfold specialToken
            rw [ite_eq_right (by simp [hNanF]), ite_eq_right (by simp [hInfF]), ite_eq_right hab, ite_eq_left h1b]
            rfl
          rw [htok]
          refine ⟨lcF, m.upd ob (splice blk oo [(49 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
          have h1If : ExS Gen.prog ⟨lcF, m, false⟩
              (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
                  (.const (.int IntTy.u64 4607182418800017408))) (st1B 49 1) .skip)
              _ _ :=
            ExS.ite (bc := true) eq1E (by rw [show decide (bits = 4607182418800017408) = true from decide_eq_true h1bD]; exact truthy_boolVal true)
              (storeB1 f1 hm hroom 49 1 (by decide) (by omega))
          exact ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip)
            (ExS.seq hskipInf (ExS.seq hskipAb (ExS.seq_ret h1If)))
        · by_cases hm1 : bits = 0xbff0000000000000
          · have hm1D : bits = 13830554455654793216 := hm1
            have h1bF : bits ≠ 4607182418800017408 := h1b
            have hab : ¬ bits &&& 0x7fffffffffffffff = 0 := fun h => hab0 h
            have htok : specialToken bits = [((45 : Nat).toUInt8), ((49 : Nat).toUInt8)] := by
              unfold specialToken
              rw [ite_eq_right (by simp [hNanF]), ite_eq_right (by simp [hInfF]), ite_eq_right hab, ite_eq_right h1b, ite_eq_left hm1]
              rfl
            rw [htok]
            refine ⟨lcF, m.upd ob (splice blk oo [(45 : Nat).toUInt8, (49 : Nat).toUInt8]), ExS.seq hset2 (ExS.seq hset3 ?_), rfl⟩
            have hm1If : ExS Gen.prog ⟨lcF, m, false⟩
                (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
                    (.const (.int IntTy.u64 13830554455654793216))) (st2B 45 49 2) .skip)
                _ _ :=
              ExS.ite (bc := true) eqM1E (by rw [show decide (bits = 13830554455654793216) = true from decide_eq_true hm1D]; exact truthy_boolVal true)
                (storeB2 f1 hm hroom 45 49 2 (by decide) (by decide) (by omega))
            have hskip1 : ExS Gen.prog ⟨lcF, m, false⟩
                (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
                  (.const (.int IntTy.u64 4607182418800017408))) (st1B 49 1) .skip) .normal ⟨lcF, m, false⟩ :=
              ExS.ite (bc := false) eq1E (by rw [show decide (bits = 4607182418800017408) = false from decide_eq_false h1bF]; exact truthy_boolVal false) ExS.skip
            exact ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip)
              (ExS.seq hskipInf (ExS.seq hskipAb (ExS.seq hskip1 (ExS.seq_ret hm1If))))
          · have h1bF : bits ≠ 4607182418800017408 := h1b
            have hm1F : bits ≠ 13830554455654793216 := hm1
            have hab : ¬ bits &&& 0x7fffffffffffffff = 0 := fun h => hab0 h
            have htok : specialToken bits = [] := by
              unfold specialToken
              rw [ite_eq_right (by simp [hNanF]), ite_eq_right (by simp [hInfF]), ite_eq_right hab, ite_eq_right h1b, ite_eq_right hm1]
            have hlen : (specialToken bits).length = 0 := by simp [htok]
            have hsZero : ExS Gen.prog ⟨lcF, m, false⟩ (retS 0)
                (.ret (some (.int IntTy.u64 0))) ⟨lcF, m, false⟩ := retU64Const (by omega)
            have hskip1 : ExS Gen.prog ⟨lcF, m, false⟩
                (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
                  (.const (.int IntTy.u64 4607182418800017408))) (st1B 49 1) .skip) .normal ⟨lcF, m, false⟩ :=
              ExS.ite (bc := false) eq1E (by rw [show decide (bits = 4607182418800017408) = false from decide_eq_false h1bF]; exact truthy_boolVal false) ExS.skip
            have hskipM1 : ExS Gen.prog ⟨lcF, m, false⟩
                (.ite (.bin .eq (some IntTy.u64) (.cast IntTy.u64 (.var 0))
                  (.const (.int IntTy.u64 13830554455654793216))) (st2B 45 49 2) .skip) .normal ⟨lcF, m, false⟩ :=
              ExS.ite (bc := false) eqM1E (by rw [show decide (bits = 13830554455654793216) = false from decide_eq_false hm1F]; exact truthy_boolVal false) ExS.skip
            refine ⟨lcF, m, ?_, ?_⟩
            · rw [hlen]
              exact ExS.seq hset2 (ExS.seq hset3
                (ExS.seq (ExS.ite (bc := false) nanEv hnanT ExS.skip)
                  (ExS.seq hskipInf (ExS.seq hskipAb (ExS.seq hskip1 (ExS.seq hskipM1 hsZero))))))
            · rw [htok, splice_nil, upd_self_of_mem hm]

/-- Lifted statement-level contract for `.call (some d) 282 [bitsExpr, bufExpr]`. -/
theorem dtoa_special_bits_call_dst {lc : Locals} {m : Mem} {ob oo bits d : Nat} {blk : Block}
    {ab aa : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.int IntTy.u64 bits))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ aa (.ptr ob oo))
    (hbits : bits < 18446744073709551616) (hm : m ob = some blk)
    (hroom : oo + 4 ≤ blk.length) :
    ∃ (out : Mem), ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 282 [ab, aa]) .normal
      ⟨lc.upd d (.int IntTy.u64 (specialToken bits).length), out, false⟩ ∧
      out = m.upd ob (splice blk oo (specialToken bits)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, aa]
      [.int IntTy.u64 bits, .ptr ob oo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 282 = some Gen.tg3json__dtoa_special_bits := rfl
  obtain ⟨lcB, out, hbody, hout⟩ := dtoa_special_bits_correct (lc := frameLocals [0, 1]
    [.int IntTy.u64 bits, .ptr ob oo]) rfl rfl hbits hm hroom
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 282)
    (fn := Gen.tg3json__dtoa_special_bits) hargs hf rfl hbody
  exact ⟨out, hcall, hout⟩

end GlTF.C.Proofs
