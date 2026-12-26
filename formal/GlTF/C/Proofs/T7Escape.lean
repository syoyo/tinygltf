import GlTF.C.Proofs.T7Fdd
import GlTF.C.Proofs.T7B64

/-!
# T7: JSON hex digit and string escape writers

`tg3json__hex_lower` (function id 276) maps a small unsigned value to its
lowercase hexadecimal ASCII character (`'0'`..`'9'`, `'a'`..`'f'`).
`tg3json__json_escape_byte` (function id 277) writes the JSON escape sequence
for an input byte into `esc` and returns its byte length (2 or 6), or returns
0 without writing when the byte needs no escaping. Together they replace the
inline string-escaping `switch` in `tg3json__stringify_value_ex`.

`hex_lower_correct` / `json_escape_byte_correct` prove the body contracts and
`hex_lower_call_dst` / `json_escape_byte_call_dst` lift them to
`.call (some d) ...` statements.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def hexLowByte (v : Nat) : Nat := if v < 10 then 48 + v else 97 + (v - 10)

def escBytes (c : Nat) : List UInt8 :=
  if c = 34 ∨ c = 92 then [(92 : UInt8), c.toUInt8]
  else if c = 8 then [(92 : UInt8), 98]
  else if c = 12 then [(92 : UInt8), 102]
  else if c = 10 then [(92 : UInt8), 110]
  else if c = 13 then [(92 : UInt8), 114]
  else if c = 9 then [(92 : UInt8), 116]
  else if c < 32 then
    [(92 : UInt8), 117, 48, 48, (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8]
  else []

private theorem escToInt32 (k : Nat) (hk : k < 2147483648) :
    IntTy.i32.toInt k = (k : Int) := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
  omega

private theorem escByteIdx {lc : Locals} {m : Mem} {ro : Bool} {ob oo k : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hk : oo + k < blk.length)
    (idxE : Expr) (hidx : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 k))
    (hkN : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index (.var 0) idxE 1) (.ptr ob (oo + k)) := by
  refine EvE.index (EvE.var h0) hidx ?_
  change ptrAdd m (.ptr ob oo) (IntTy.i32.toInt k * 1) = .ok (.ptr ob (oo + k))
  rw [escToInt32 k hkN]
  simp only [ptrAdd, hm, Int.mul_one]
  split
  · rename_i h
    rw [show ((oo : Int) + (k : Int)) = ((oo + k : Nat) : Int) from by omega, Int.toNat_natCast]
  · rename_i h
    exfalso
    apply h
    omega

private theorem escStoreByte {lc : Locals} {m : Mem} {ob oo k v : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hk : oo + k < blk.length)
    (hkN : k < 2147483648) (hv : v < 256) (valE : Expr)
    (hval : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 k)) 1) valE)
      .normal ⟨lc, m.upd ob (splice blk (oo + k) [v.toUInt8]), false⟩ := by
  exact ExS.store (escByteIdx h0 hm hk _ (EvE.const _) hkN) hval rfl
    (store_i8_byte m ob (oo + k) blk hm v hk hv)

private theorem hexCastI8 (v : Nat) (hv : v < 128) :
    evalCast IntTy.i8 (.int IntTy.u32 v) = .ok (.int IntTy.i8 v) := by
  simp [evalCast, IntTy.u32, IntTy.i8, IntTy.modulus, Nat.mod_eq_of_lt (show v < 256 by omega)]

theorem hex_low_byte_lt (v : Nat) (hv : v < 16) : hexLowByte v < 128 := by
  unfold hexLowByte
  split <;> omega

theorem hexLowerBody {lc : Locals} {m : Mem} {ro : Bool} {v : Nat}
    (h0 : lc 0 = some (.int IntTy.u32 v)) (hv : v < 16) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__hex_lower.body
      (.ret (some (.int IntTy.i8 (hexLowByte v)))) ⟨lc, m, ro⟩ := by
  have h0E : EvE Gen.prog ⟨lc, m, ro⟩ (.var 0) (.int IntTy.u32 v) := EvE.var h0
  have hcond : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 10)))
      (boolVal (v < 10)) :=
    EvE.bin h0E (EvE.const _) (evalBinLtU32 v 10 (by omega) (by decide))
  by_cases hlt : v < 10
  · have hexpr : EvE Gen.prog ⟨lc, m, ro⟩
        (.cast IntTy.i8
          (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 48))) (.var 0)))
        (.int IntTy.i8 (hexLowByte v)) := by
      have hc : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 48)))
          (.int IntTy.u32 48) := EvE.cast (EvE.const _) (by rfl)
      have hadd := EvE.bin hc h0E (evalBinAddU32 48 v (by decide) (by omega) (by omega))
      rw [show hexLowByte v = 48 + v by simp [hexLowByte, hlt]]
      exact EvE.cast hadd (hexCastI8 (48 + v) (by omega))
    exact ExS.seq_ret (ExS.ite (bc := true) hcond (by simp [hlt, truthy, boolVal]) (ExS.ret hexpr))
  · have hexpr : EvE Gen.prog ⟨lc, m, ro⟩
        (.cast IntTy.i8
          (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 97)))
            (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 10)))))
        (.int IntTy.i8 (hexLowByte v)) := by
      have hc : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 97)))
          (.int IntTy.u32 97) := EvE.cast (EvE.const _) (by rfl)
      have hsub := EvE.bin h0E (EvE.const _)
        (evalBinSubU32 v 10 (by omega) (by decide) (by omega))
      have hadd := EvE.bin hc hsub
        (evalBinAddU32 97 (v - 10) (by decide) (by omega) (by omega))
      have hvval : hexLowByte v = 97 + (v - 10) := by simp [hexLowByte, hlt]
      rw [hvval]
      exact EvE.cast hadd (hexCastI8 (97 + (v - 10)) (by omega))
    exact ExS.seq (ExS.ite (bc := false) hcond (by simp [hlt, truthy, boolVal]) ExS.skip) (ExS.ret hexpr)

theorem hex_lower_correct {lc : Locals} {m : Mem} {v : Nat} (h0 : lc 0 = some (.int IntTy.u32 v))
    (hv : v < 16) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__hex_lower.body
      (.ret (some (.int IntTy.i8 (hexLowByte v)))) ⟨lc, m, false⟩ :=
  hexLowerBody h0 hv

theorem hex_lower_call_dst {lc : Locals} {m : Mem} {v d : Nat} {a0 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.int IntTy.u32 v)) (hv : v < 16) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 276 [a0])
      .normal ⟨lc.upd d (.int IntTy.i8 (hexLowByte v)), m, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0] [.int IntTy.u32 v] :=
    EvArgs.cons ha0 EvArgs.nil
  have hf : Gen.prog 276 = some Gen.tg3json__hex_lower := rfl
  have f0 : frameLocals [0] [.int IntTy.u32 v] 0 = some (.int IntTy.u32 v) := rfl
  exact ExS.call_dst hargs hf rfl
    (hexLowerBody (lc := frameLocals [0] [.int IntTy.u32 v]) (m := m) (ro := false) f0 hv)

private theorem truthyBool (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> rfl

private theorem escLorBool {s : State} {e1 e2 : Expr} {b1 b2 : Bool}
    (he1 : EvE Gen.prog s e1 (boolVal b1)) (he2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.lor e1 e2) (boolVal (b1 || b2)) := by
  cases b1
  · exact EvE.lor_false he1 (truthyBool false) he2 (truthyBool b2)
  · exact EvE.lor_true he1 (truthyBool true)

@[reducible] private def escEqC (K : Nat) : Expr :=
  .bin .eq (some IntTy.i32) (.cast IntTy.i32 (.var 1)) (.const (.int IntTy.i32 K))

@[reducible] private def escCond1 : Expr := .lor (escEqC 34) (escEqC 92)
@[reducible] private def escCond7 : Expr :=
  .bin .lt (some IntTy.u32) (.cast IntTy.u32 (.var 1)) (.const (.int IntTy.u32 32))

@[reducible] private def escTwoB (val1E : Expr) : Stmt :=
  .seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 92))))
       (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) val1E)
             (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2))))))

@[reducible] private def escCall4 : Expr :=
  .call 276 [(.bin .shr (some IntTy.u32) (.cast IntTy.u32 (.var 1)) (.const (.int IntTy.i32 4)))]

@[reducible] private def escCall5 : Expr :=
  .call 276 [(.bin .mod (some IntTy.u32) (.cast IntTy.u32 (.var 1)) (.const (.int IntTy.u32 16)))]

@[reducible] private def escCtrlB : Stmt :=
  ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 117)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 2)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 3)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 4)) 1) escCall4) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 5)) 1) escCall5) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 6))))))))))))

@[reducible] private def escBody : Stmt :=
  ((.seq (.ite escCond1 ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.var 1))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 8) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 98)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 12) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 102)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 10) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 110)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 13) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 114)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 117)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 2)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 3)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 4)) 1) escCall4) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 5)) 1) escCall5) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 6)))))))))))) .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))))))))))

private theorem jsonEscapeBodyEq :
    Gen.tg3json__json_escape_byte.body = escBody := rfl

private theorem memUpdId (m : Mem) (ob : Nat) (blk : Block) (hm : m ob = some blk) :
    m.upd ob blk = m := by
  funext b
  by_cases h : b = ob
  · subst h; simp [Mem.upd, hm]
  · simp [Mem.upd, h]

private theorem escStoreAppend {lc : Locals} {m : Mem} {ob oo k v : Nat} {blk : Block}
    {ws : List UInt8}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hws : ws.length = k) (hroom : oo + k < blk.length) (hkN : k < 2147483648)
    (hv : v < 256) (valE : Expr)
    (hval : ∀ mcur, EvE Gen.prog ⟨lc, mcur, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m.upd ob (splice blk oo ws), false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 k)) 1) valE)
      .normal ⟨lc, m.upd ob (splice blk oo (ws ++ [v.toUInt8])), false⟩ := by
  have hlenCur : (splice blk oo ws).length = blk.length :=
    splice_length blk oo ws (by rw [hws]; omega)
  have hmCur : (m.upd ob (splice blk oo ws)) ob = some (splice blk oo ws) := Mem.upd_same _ _ _
  have hstep := escStoreByte (lc := lc) (m := m.upd ob (splice blk oo ws))
    (blk := splice blk oo ws) (k := k) h0 hmCur (by rw [hlenCur]; omega) hkN hv valE (hval _)
  have hmeq : ((m.upd ob (splice blk oo ws)).upd ob (splice (splice blk oo ws) (oo + k) [v.toUInt8]))
      = m.upd ob (splice blk oo (ws ++ [v.toUInt8])) := by
    rw [Mem.upd_upd]
    congr 1
    rw [← hws]
    exact splice_append blk oo ws [v.toUInt8] (by simp [hws]; omega)
  rw [hmeq] at hstep
  exact hstep

private theorem twoStoreExS {lc : Locals} {m : Mem} {ob oo v : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hroom : oo + 6 ≤ blk.length)
    (hv : v < 256) (val1E : Expr)
    (hval1 : ∀ mcur, EvE Gen.prog ⟨lc, mcur, false⟩ val1E (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (escTwoB val1E)
      (.ret (some (.int IntTy.u64 2)))
      ⟨lc, m.upd ob (splice blk oo [(92 : Nat).toUInt8, v.toUInt8]), false⟩ := by
  have hst0 := escStoreByte (lc := lc) (m := m) (blk := blk) (k := 0) (v := 92) h0 hm
    (by omega) (by decide) (by omega)
    (.cast IntTy.i8 (.const (.int IntTy.i32 92)))
    (EvE.cast (EvE.const _) (by rfl))
  have hst1 := escStoreAppend (lc := lc) (m := m) (k := 1) (ws := [(92 : Nat).toUInt8]) h0 hm
    (by rfl) (by omega) (by omega) hv val1E hval1
  have hret : ExS Gen.prog
      ⟨lc, m.upd ob (splice blk oo [(92 : Nat).toUInt8, v.toUInt8]), false⟩
      (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))
      (.ret (some (.int IntTy.u64 2)))
      ⟨lc, m.upd ob (splice blk oo [(92 : Nat).toUInt8, v.toUInt8]), false⟩ :=
    ExS.ret (EvE.cast (EvE.const _) (by rfl))
  exact ExS.seq hst0 (ExS.seq hst1 hret)

private theorem hexCallE {s : State} {v : Nat} {e : Expr} (hv : v < 16)
    (he : EvE Gen.prog s e (.int IntTy.u32 v)) :
    EvE Gen.prog s (.call 276 [e]) (.int IntTy.i8 (hexLowByte v)) := by
  have hargs : EvArgs Gen.prog s [e] [.int IntTy.u32 v] := EvArgs.cons he EvArgs.nil
  have hf : Gen.prog 276 = some Gen.tg3json__hex_lower := rfl
  have f0 : frameLocals [0] [.int IntTy.u32 v] 0 = some (.int IntTy.u32 v) := rfl
  exact EvE.call hargs hf rfl
    (hexLowerBody (lc := frameLocals [0] [.int IntTy.u32 v]) (m := s.mem) (ro := true) f0 hv)

private theorem constStoreEv (s : State) (b : Nat) (hb : b < 128) :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 b))) (.int IntTy.i8 b) := by
  refine EvE.cast (EvE.const _) ?_
  simp [evalCast, IntTy.i8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  omega

private theorem ctrlExS {lc : Locals} {m : Mem} {ob oo c : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.int IntTy.u8 c))
    (hc : c < 256) (hc32 : c < 32) (hm : m ob = some blk) (hroom : oo + 6 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ escCtrlB (.ret (some (.int IntTy.u64 6)))
      ⟨lc, m.upd ob (splice blk oo
        [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8,
          (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8]), false⟩ := by
  have hv4 : hexLowByte (c / 16) < 128 := hex_low_byte_lt _ (by omega)
  have hv5 : hexLowByte (c % 16) < 128 := hex_low_byte_lt _ (by omega)
  have hst0 := escStoreByte (lc := lc) (m := m) (blk := blk) (k := 0) (v := 92) h0 hm
    (by omega) (by decide) (by omega)
    (.cast IntTy.i8 (.const (.int IntTy.i32 92)))
    (constStoreEv _ 92 (by omega))
  have hst1 := escStoreAppend (lc := lc) (m := m) (k := 1) (ws := [(92 : Nat).toUInt8]) h0 hm
    (by rfl) (by omega) (by omega) (by omega : (117 : Nat) < 256)
    (.cast IntTy.i8 (.const (.int IntTy.i32 117))) (fun mcur => constStoreEv _ 117 (by omega))
  have hst2 := escStoreAppend (lc := lc) (m := m) (k := 2) (ws := [(92 : Nat).toUInt8, (117 : Nat).toUInt8])
    h0 hm (by rfl) (by omega) (by omega) (by omega : (48 : Nat) < 256)
    (.cast IntTy.i8 (.const (.int IntTy.i32 48))) (fun mcur => constStoreEv _ 48 (by omega))
  have hst3 := escStoreAppend (lc := lc) (m := m) (k := 3)
    (ws := [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8])
    h0 hm (by rfl) (by omega) (by omega) (by omega : (48 : Nat) < 256)
    (.cast IntTy.i8 (.const (.int IntTy.i32 48))) (fun mcur => constStoreEv _ 48 (by omega))
  have hval4 : ∀ mcur, EvE Gen.prog ⟨lc, mcur, false⟩ escCall4
      (.int IntTy.i8 (hexLowByte (c / 16))) := by
    intro mcur
    refine hexCallE (by omega) (EvE.bin ?_ (EvE.const _)
      (evalBin_shr_u32_i32 c 4 (by omega) (by decide)))
    exact EvE.cast (EvE.var h1) (evalCastU32U8Val c hc)
  have hval5 : ∀ mcur, EvE Gen.prog ⟨lc, mcur, false⟩ escCall5
      (.int IntTy.i8 (hexLowByte (c % 16))) := by
    intro mcur
    exact hexCallE (by omega)
      (EvE.bin (EvE.cast (EvE.var h1) (evalCastU32U8Val c hc)) (EvE.const (.int IntTy.u32 16))
        (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32]))
  have hst4 := escStoreAppend (lc := lc) (m := m) (k := 4)
    (ws := [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8])
    h0 hm (by rfl) (by omega) (by omega) (by omega) escCall4 hval4
  have hst5 := escStoreAppend (lc := lc) (m := m) (k := 5)
    (ws := [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8,
      (hexLowByte (c / 16)).toUInt8])
    h0 hm (by rfl) (by omega) (by omega) (by omega) escCall5 hval5
  have hret : ExS Gen.prog
      ⟨lc, m.upd ob (splice blk oo
        [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8,
          (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8]), false⟩
      (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 6)))))
      (.ret (some (.int IntTy.u64 6)))
      ⟨lc, m.upd ob (splice blk oo
        [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8,
          (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8]), false⟩ :=
    ExS.ret (EvE.cast (EvE.const _) (by rfl))
  exact ExS.seq hst0 (ExS.seq hst1 (ExS.seq hst2 (ExS.seq hst3 (ExS.seq hst4 (ExS.seq hst5 hret)))))

private theorem evEqByte {lc : Locals} {m : Mem} {c : Nat} (h1 : lc 1 = some (.int IntTy.u8 c))
    (hc : c < 256) (K : Nat) (hK : K < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (escEqC K) (boolVal (decide (c = K))) := by
  have hc32 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.i32 (.var 1)) (.int IntTy.i32 c) := by
    refine EvE.cast (EvE.var h1) ?_
    simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt (show c < 4294967296 by omega)]
  exact EvE.bin hc32 (EvE.const _) (evalBin_eq_i32 c K (by omega) hK)

private theorem evCond1 {lc : Locals} {m : Mem} {c : Nat} (h1 : lc 1 = some (.int IntTy.u8 c))
    (hc : c < 256) :
    EvE Gen.prog ⟨lc, m, false⟩ escCond1 (boolVal (decide (c = 34 ∨ c = 92))) := by
  have e : EvE Gen.prog ⟨lc, m, false⟩ escCond1
      (boolVal (decide (c = 34) || decide (c = 92))) :=
    escLorBool (evEqByte (m := m) h1 hc 34 (by decide)) (evEqByte (m := m) h1 hc 92 (by decide))
  rwa [show (decide (c = 34) || decide (c = 92)) = decide (c = 34 ∨ c = 92) by simp] at e

private theorem evCond7 {lc : Locals} {m : Mem} {c : Nat} (h1 : lc 1 = some (.int IntTy.u8 c))
    (hc : c < 256) :
    EvE Gen.prog ⟨lc, m, false⟩ escCond7 (boolVal (decide (c < 32))) :=
  EvE.bin (EvE.cast (EvE.var h1) (evalCastU32U8Val c hc)) (EvE.const _)
    (evalBinLtU32 c 32 (by omega) (by decide))

theorem json_escape_byte_correct {lc : Locals} {m : Mem} {ob oo c : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.int IntTy.u8 c))
    (hc : c < 256) (hm : m ob = some blk) (hroom : oo + 6 ≤ blk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__json_escape_byte.body
      (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
      m' = m.upd ob (splice blk oo (escBytes c)) := by
  rw [jsonEscapeBodyEq]
  by_cases hP0 : c = 34 ∨ c = 92
  · have hbytes0 : escBytes c = [(92 : Nat).toUInt8, (c : Nat).toUInt8] := by simp [escBytes, hP0]
    have hlen0 : (escBytes c).length = 2 := by rw [hbytes0]; rfl
    refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (c : Nat).toUInt8])), ?_, ?_⟩
    · rw [hlen0]
      exact ExS.seq_ret (ExS.ite (bc := true) (evCond1 h1 hc) (by simp [truthy, boolVal, hP0]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom hc (.cast IntTy.i8 (.var 1)) (fun _ => EvE.cast (EvE.var h1) (by simp [evalCast, IntTy.i8, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt hc]))))
    · rw [hbytes0]
  · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite (escEqC 8) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 98)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 12) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 102)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 10) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 110)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 13) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 114)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))))))))
        (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
        m' = m.upd ob (splice blk oo (escBytes c)) := by
      by_cases hP1 : c = 8
      · have hbytes1 : escBytes c = [(92 : Nat).toUInt8, (98 : Nat).toUInt8] := by simp [escBytes, hP0, hP1]
        have hlen1 : (escBytes c).length = 2 := by rw [hbytes1]; rfl
        refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (98 : Nat).toUInt8])), ?_, ?_⟩
        · rw [hlen1]
          exact ExS.seq_ret (ExS.ite (bc := true) (evEqByte h1 hc 8 (by decide)) (by simp [truthy, boolVal, hP1]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom (by omega : (98 : Nat) < 256) (.cast IntTy.i8 (.const (.int IntTy.i32 98))) (fun _ => constStoreEv _ 98 (by omega))))
        · rw [hbytes1]
      · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite (escEqC 12) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 102)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 10) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 110)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 13) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 114)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))))))))
            (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
            m' = m.upd ob (splice blk oo (escBytes c)) := by
          by_cases hP2 : c = 12
          · have hbytes2 : escBytes c = [(92 : Nat).toUInt8, (102 : Nat).toUInt8] := by simp [escBytes, hP0, hP1, hP2]
            have hlen2 : (escBytes c).length = 2 := by rw [hbytes2]; rfl
            refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (102 : Nat).toUInt8])), ?_, ?_⟩
            · rw [hlen2]
              exact ExS.seq_ret (ExS.ite (bc := true) (evEqByte h1 hc 12 (by decide)) (by simp [truthy, boolVal, hP2]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom (by omega : (102 : Nat) < 256) (.cast IntTy.i8 (.const (.int IntTy.i32 102))) (fun _ => constStoreEv _ 102 (by omega))))
            · rw [hbytes2]
          · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite (escEqC 10) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 110)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 13) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 114)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))))))
                (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
                m' = m.upd ob (splice blk oo (escBytes c)) := by
              by_cases hP3 : c = 10
              · have hbytes3 : escBytes c = [(92 : Nat).toUInt8, (110 : Nat).toUInt8] := by simp [escBytes, hP0, hP1, hP2, hP3]
                have hlen3 : (escBytes c).length = 2 := by rw [hbytes3]; rfl
                refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (110 : Nat).toUInt8])), ?_, ?_⟩
                · rw [hlen3]
                  exact ExS.seq_ret (ExS.ite (bc := true) (evEqByte h1 hc 10 (by decide)) (by simp [truthy, boolVal, hP3]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom (by omega : (110 : Nat) < 256) (.cast IntTy.i8 (.const (.int IntTy.i32 110))) (fun _ => constStoreEv _ 110 (by omega))))
                · rw [hbytes3]
              · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite (escEqC 13) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 114)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))))))
                    (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
                    m' = m.upd ob (splice blk oo (escBytes c)) := by
                  by_cases hP4 : c = 13
                  · have hbytes4 : escBytes c = [(92 : Nat).toUInt8, (114 : Nat).toUInt8] := by simp [escBytes, hP0, hP1, hP2, hP3, hP4]
                    have hlen4 : (escBytes c).length = 2 := by rw [hbytes4]; rfl
                    refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (114 : Nat).toUInt8])), ?_, ?_⟩
                    · rw [hlen4]
                      exact ExS.seq_ret (ExS.ite (bc := true) (evEqByte h1 hc 13 (by decide)) (by simp [truthy, boolVal, hP4]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom (by omega : (114 : Nat) < 256) (.cast IntTy.i8 (.const (.int IntTy.i32 114))) (fun _ => constStoreEv _ 114 (by omega))))
                    · rw [hbytes4]
                  · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite (escEqC 9) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 0)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.const (.int IntTy.i32 1)) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 116)))) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))))) .skip) (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))))
                        (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
                        m' = m.upd ob (splice blk oo (escBytes c)) := by
                      by_cases hP5 : c = 9
                      · have hbytes5 : escBytes c = [(92 : Nat).toUInt8, (116 : Nat).toUInt8] := by simp [escBytes, hP0, hP1, hP2, hP3, hP4, hP5]
                        have hlen5 : (escBytes c).length = 2 := by rw [hbytes5]; rfl
                        refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (116 : Nat).toUInt8])), ?_, ?_⟩
                        · rw [hlen5]
                          exact ExS.seq_ret (ExS.ite (bc := true) (evEqByte h1 hc 9 (by decide)) (by simp [truthy, boolVal, hP5]) (twoStoreExS (lc := lc) (m := m) h0 hm hroom (by omega : (116 : Nat) < 256) (.cast IntTy.i8 (.const (.int IntTy.i32 116))) (fun _ => constStoreEv _ 116 (by omega))))
                        · rw [hbytes5]
                      · obtain ⟨m', htail, hmeq'⟩ : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite escCond7 escCtrlB .skip) (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))))
                            (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m', false⟩ ∧
                            m' = m.upd ob (splice blk oo (escBytes c)) := by
                          by_cases hP6 : c < 32
                          · have hbytes6 : escBytes c = [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8, (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8] := by simp [escBytes, hP0, hP1, hP2, hP3, hP4, hP5, hP6]
                            have hlen6 : (escBytes c).length = 6 := by rw [hbytes6]; rfl
                            refine ⟨(m.upd ob (splice blk oo [(92 : Nat).toUInt8, (117 : Nat).toUInt8, (48 : Nat).toUInt8, (48 : Nat).toUInt8, (hexLowByte (c / 16)).toUInt8, (hexLowByte (c % 16)).toUInt8])), ?_, ?_⟩
                            · rw [hlen6]
                              exact ExS.seq_ret (ExS.ite (bc := true) (evCond7 h1 hc) (by simp [truthy, boolVal, hP6]) (ctrlExS h0 h1 hc hP6 hm hroom))
                            · rw [hbytes6]
                          · have hge : 32 ≤ c := by omega
                            have hbytes_none : escBytes c = ([] : List UInt8) := by simp [escBytes, hP0, hP1, hP2, hP3, hP4, hP5, hge]
                            refine ⟨m, ?_, ?_⟩
                            · have hret : ExS Gen.prog ⟨lc, m, false⟩
                                  (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
                                  (.ret (some (.int IntTy.u64 (escBytes c).length))) ⟨lc, m, false⟩ := by
                                rw [hbytes_none]
                                exact ExS.ret (EvE.cast (EvE.const _) (by rfl))
                              exact ExS.seq (ExS.ite (bc := false) (evCond7 h1 hc) (by simp [truthy, boolVal, hP6]) ExS.skip) hret
                            · rw [hbytes_none, splice_nil]
                              exact (memUpdId m ob blk hm).symm
                        exact ⟨m', ExS.seq (ExS.ite (bc := false) (evEqByte h1 hc 9 (by decide)) (by simp [truthy, boolVal, hP5]) ExS.skip) htail, hmeq'⟩
                    exact ⟨m', ExS.seq (ExS.ite (bc := false) (evEqByte h1 hc 13 (by decide)) (by simp [truthy, boolVal, hP4]) ExS.skip) htail, hmeq'⟩
                exact ⟨m', ExS.seq (ExS.ite (bc := false) (evEqByte h1 hc 10 (by decide)) (by simp [truthy, boolVal, hP3]) ExS.skip) htail, hmeq'⟩
            exact ⟨m', ExS.seq (ExS.ite (bc := false) (evEqByte h1 hc 12 (by decide)) (by simp [truthy, boolVal, hP2]) ExS.skip) htail, hmeq'⟩
        exact ⟨m', ExS.seq (ExS.ite (bc := false) (evEqByte h1 hc 8 (by decide)) (by simp [truthy, boolVal, hP1]) ExS.skip) htail, hmeq'⟩
    exact ⟨m', ExS.seq (ExS.ite (bc := false) (evCond1 h1 hc) (by simp [truthy, boolVal, hP0]) ExS.skip) htail, hmeq'⟩
theorem json_escape_byte_call_dst {lc : Locals} {m : Mem} {ob oo c d : Nat} {blk : Block}
    {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr ob oo))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.u8 c))
    (hc : c < 256) (hm : m ob = some blk) (hroom : oo + 6 ≤ blk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 277 [a0, a1]) .normal
      ⟨lc.upd d (.int IntTy.u64 (escBytes c).length), m', false⟩ ∧
      m' = m.upd ob (splice blk oo (escBytes c)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.ptr ob oo, .int IntTy.u8 c] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 277 = some Gen.tg3json__json_escape_byte := rfl
  have f0 : frameLocals [0, 1] [.ptr ob oo, .int IntTy.u8 c] 0 = some (.ptr ob oo) := rfl
  have f1 : frameLocals [0, 1] [.ptr ob oo, .int IntTy.u8 c] 1 = some (.int IntTy.u8 c) := rfl
  obtain ⟨m', hbody, hmem'⟩ := json_escape_byte_correct
    (lc := frameLocals [0, 1] [.ptr ob oo, .int IntTy.u8 c]) f0 f1 hc hm hroom
  refine ⟨m', ?_, hmem'⟩
  exact ExS.call_dst hargs hf rfl hbody

end GlTF.C.Proofs
