import GlTF.C.Proofs.T7Close

/-!
# T7: Object key/value colon separator writer

`tg3json__write_colon_sep` (function id 288, extracted from the `TG3JSON_OBJECT`
loop of `tg3json__stringify_value_ex`) writes `:` and, when `indent > 0`, a
single space byte after it.

`write_colon_sep_correct` proves the body contract and
`write_colon_sep_call_dst` lifts it to `.call (some d) 288 [buf, indent]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Bytes written after an object member key. -/
def colonSepBytes (ind : Nat) : Block :=
  if ind > 0 then [58, 32] else [58]

private theorem evalBin_gt_i32_small (a c : Nat) (ha : a < 2147483648)
    (hc : c < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c) =
      .ok (boolVal (a > c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : a < 4294967296), Nat.mod_eq_of_lt (by omega : c < 4294967296),
    boolVal]
  by_cases h : a > c
  · have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h, ha', hc']
  · have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h, ha', hc']

private theorem retI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.const (.int IntTy.i32 n)))) (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

private def colonCall1 : Stmt :=
  .call (some 2) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 58))]

private def colonIf1 : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const (.int IntTy.i32 0)))) .skip

private def spaceCall : Stmt :=
  .call (some 2) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 32))]

private def spaceIf : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const (.int IntTy.i32 0)))) .skip

private def spaceThenS : Stmt := .seq spaceCall spaceIf

private def indIfS : Stmt :=
  .ite (.bin .gt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) spaceThenS .skip

private def retOneS : Stmt := .ret (some (.const (.int IntTy.i32 1)))

private theorem bodyEq : Gen.tg3json__write_colon_sep.body =
    .seq colonCall1 (.seq colonIf1 (.seq indIfS retOneS)) := rfl

/-- One `buf_putc` call writing byte `ch` into caller local 2 (`ok`). -/
private theorem putcColonCall {lc : Locals} {m : Mem} {b o ch : Nat}
    {text : Block} {argE : Expr}
    (hbuf : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (harg : EvE Gen.prog ⟨lc, m, false⟩ argE (.int IntTy.i8 ch))
    (hc : ch < 256) (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some 2) 257 [.var 0, argE]) .normal
        ⟨lc.upd 2 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [ch.toUInt8]))) := by
  obtain ⟨blk, ptr, cap, hw, ht⟩ := hbuf
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, argE] [.ptr b o, .int IntTy.i8 ch] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons harg EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b o, .int IntTy.i8 ch])
      (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 2) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

/-- Functional correctness of `tg3json__write_colon_sep` (id 288). -/
theorem write_colon_sep_correct {lc : Locals} {m : Mem} {b o ind cap : Nat}
    {text blk : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i32 ind))
    (hind : ind < 2147483648)
    (hn : text.length + 8 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_colon_sep.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ colonSepBytes ind)) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ colonSepBytes ind = outText ++ rest)) := by
  rw [bodyEq]
  have hbuf : BufferHolds m b o text := ⟨blk, ptr, cap, hw, ht⟩
  have hv58 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.i8 (.const (.int IntTy.i32 58)))
      (.int IntTy.i8 58) := EvE.cast (EvE.const _) (by rfl)
  obtain ⟨r1, out1, hC1raw, hp1⟩ := putcColonCall hbuf h0 hv58 (by decide) (by omega)
  have hC1 : ExS Gen.prog ⟨lc, m, false⟩ colonCall1 .normal
      ⟨lc.upd 2 r1, out1, false⟩ := by rw [colonCall1]; exact hC1raw
  by_cases hr1z : r1 = .int IntTy.i32 0
  · subst r1
    rcases hp1 with ⟨hr0, hout0⟩ | ⟨hr1i, _⟩
    · subst out1
      have hok2z : (lc.upd 2 (.int IntTy.i32 0)) 2 = some (.int IntTy.i32 0) := by simp
      have hnot1 : EvE Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩
          (.un .lnot IntTy.i32 (.var 2)) (boolVal true) :=
        EvE.un (evVarAt hok2z) (by rfl)
      have hI1 : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩ colonIf1
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩ := by
        rw [colonIf1]
        exact ExS.ite (bc := true) hnot1 (truthy_boolVal true) (retI32Const 0)
      refine ⟨lc.upd 2 (.int IntTy.i32 0), m, .int IntTy.i32 0,
        ExS.seq hC1 (ExS.seq_ret hI1), Or.inr ?_⟩
      refine ⟨rfl, text, hbuf, colonSepBytes ind, ?_⟩
      simp only [List.append_assoc]
    · simp at hr1i
  · rcases hp1 with ⟨hr0, _⟩ | ⟨hr1s, hbuf1⟩
    · exact absurd hr0 hr1z
    · subst r1
      have hok2o : (lc.upd 2 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 1) := by simp
      have hnot1F : EvE Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩
          (.un .lnot IntTy.i32 (.var 2)) (boolVal false) :=
        EvE.un (evVarAt hok2o) (by rfl)
      have hI1F : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩ colonIf1 .normal
          ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩ := by
        rw [colonIf1]
        exact ExS.ite (bc := false) hnot1F (truthy_boolVal false) ExS.skip
      let lc1 := lc.upd 2 (.int IntTy.i32 1)
      have hk0 : lc1 0 = some (.ptr b o) := by simp [lc1, h0]
      have hk1 : lc1 1 = some (.int IntTy.i32 ind) := by simp [lc1, h1]
      have hcondE : EvE Gen.prog ⟨lc1, out1, false⟩
          (.bin .gt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (boolVal (ind > 0)) :=
        EvE.bin (evVarAt hk1) (EvE.const _) (evalBin_gt_i32_small ind 0 hind (by decide))
      have hbuf1' : BufferHolds out1 b o (text ++ [(58 : UInt8)]) := by
        simpa using hbuf1
      by_cases hInd : ind > 0
      · have hcondT : truthy (boolVal (ind > 0)) = .ok true := by
          have hb : decide (ind > 0) = true := decide_eq_true hInd
          simp [truthy, boolVal, hb]
        have hv32 : EvE Gen.prog ⟨lc1, out1, false⟩ (.cast IntTy.i8 (.const (.int IntTy.i32 32)))
            (.int IntTy.i8 32) := EvE.cast (EvE.const _) (by rfl)
        obtain ⟨r2, out2, hC2raw, hp2⟩ := putcColonCall (text := text ++ [(58 : UInt8)])
          hbuf1' hk0 hv32 (by decide) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        have hC2 : ExS Gen.prog ⟨lc1, out1, false⟩ spaceCall .normal
            ⟨lc1.upd 2 r2, out2, false⟩ := by rw [spaceCall]; exact hC2raw
        rcases hp2 with ⟨hr20, hout20⟩ | ⟨hr21, hbuf2⟩
        · subst r2
          subst out2
          have hok2z : (lc1.upd 2 (.int IntTy.i32 0)) 2 = some (.int IntTy.i32 0) := by simp
          have hnot2 : EvE Gen.prog ⟨lc1.upd 2 (.int IntTy.i32 0), out1, false⟩
              (.un .lnot IntTy.i32 (.var 2)) (boolVal true) :=
            EvE.un (evVarAt hok2z) (by rfl)
          have hIF : ExS Gen.prog ⟨lc1.upd 2 (.int IntTy.i32 0), out1, false⟩ spaceIf
              (.ret (some (.int IntTy.i32 0))) ⟨lc1.upd 2 (.int IntTy.i32 0), out1, false⟩ := by
            rw [spaceIf]
            exact ExS.ite (bc := true) hnot2 (truthy_boolVal true) (retI32Const 0)
          have hThen : ExS Gen.prog ⟨lc1, out1, false⟩ spaceThenS
              (.ret (some (.int IntTy.i32 0))) ⟨lc1.upd 2 (.int IntTy.i32 0), out1, false⟩ := by
            rw [spaceThenS]
            exact ExS.seq hC2 hIF
          have hIndIf : ExS Gen.prog ⟨lc1, out1, false⟩ indIfS
              (.ret (some (.int IntTy.i32 0))) ⟨lc1.upd 2 (.int IntTy.i32 0), out1, false⟩ := by
            rw [indIfS]
            exact ExS.ite (bc := true) hcondE hcondT hThen
          refine ⟨lc1.upd 2 (.int IntTy.i32 0), out1, .int IntTy.i32 0,
            ExS.seq hC1 (ExS.seq hI1F (ExS.seq_ret hIndIf)), Or.inr ⟨rfl, text ++ [58], hbuf1', [32], ?_⟩⟩
          simp [colonSepBytes, hInd, List.append_assoc]
        · subst r2
          have hok2o : (lc1.upd 2 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 1) := by simp
          have hnot2F : EvE Gen.prog ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩
              (.un .lnot IntTy.i32 (.var 2)) (boolVal false) :=
            EvE.un (evVarAt hok2o) (by rfl)
          have hIF : ExS Gen.prog ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ spaceIf .normal
              ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ := by
            rw [spaceIf]
            exact ExS.ite (bc := false) hnot2F (truthy_boolVal false) ExS.skip
          have hThen : ExS Gen.prog ⟨lc1, out1, false⟩ spaceThenS .normal
              ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ := by
            rw [spaceThenS]
            exact ExS.seq hC2 hIF
          have hIndIf : ExS Gen.prog ⟨lc1, out1, false⟩ indIfS .normal
              ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ := by
            rw [indIfS]
            exact ExS.ite (bc := true) hcondE hcondT hThen
          have hR1 : ExS Gen.prog ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ retOneS
              (.ret (some (.int IntTy.i32 1))) ⟨lc1.upd 2 (.int IntTy.i32 1), out2, false⟩ := by
            rw [retOneS]; exact retI32Const 1
          have hbuf2' : BufferHolds out2 b o (text ++ colonSepBytes ind) := by
            have hb : BufferHolds out2 b o ((text ++ [(58 : UInt8)]) ++ [(32 : UInt8)]) := by
              simpa using hbuf2
            have he : text ++ colonSepBytes ind = (text ++ [(58 : UInt8)]) ++ [(32 : UInt8)] := by
              simp [colonSepBytes, hInd, List.append_assoc]
            rw [he]
            exact hb
          exact ⟨_, _, .int IntTy.i32 1,
            ExS.seq hC1 (ExS.seq hI1F (ExS.seq hIndIf hR1)), Or.inl ⟨rfl, hbuf2'⟩⟩
      · have hcondF : truthy (boolVal (ind > 0)) = .ok false := by
          have hb : decide (ind > 0) = false := decide_eq_false hInd
          simp [truthy, boolVal, hb]
        have hIndIf : ExS Gen.prog ⟨lc1, out1, false⟩ indIfS .normal ⟨lc1, out1, false⟩ := by
          rw [indIfS]
          exact ExS.ite (bc := false) hcondE hcondF ExS.skip
        have hR1 : ExS Gen.prog ⟨lc1, out1, false⟩ retOneS
            (.ret (some (.int IntTy.i32 1))) ⟨lc1, out1, false⟩ := by
          rw [retOneS]; exact retI32Const 1
        refine ⟨_, _, .int IntTy.i32 1,
          ExS.seq hC1 (ExS.seq hI1F (ExS.seq hIndIf hR1)), Or.inl ⟨rfl, ?_⟩⟩
        have he : text ++ colonSepBytes ind = text ++ [(58 : UInt8)] := by
          simp [colonSepBytes, hInd]
        rw [he]
        exact hbuf1'

/-- Lifted statement-level contract for `.call (some d) 288 [buf, indent]`. -/
theorem write_colon_sep_call_dst {lc : Locals} {m : Mem} {b o ind d cap : Nat}
    {text blk : Block} {ptr : Val} {ab ai : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ ai (.int IntTy.i32 ind))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hind : ind < 2147483648)
    (hn : text.length + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 288 [ab, ai]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ colonSepBytes ind)) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ colonSepBytes ind = outText ++ rest)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, ai] [.ptr b o, .int IntTy.i32 ind] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 288 = some Gen.tg3json__write_colon_sep := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_colon_sep_correct
    (lc := frameLocals [0, 1] [.ptr b o, .int IntTy.i32 ind])
    hw ht (by rfl) (by rfl) hind hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 288)
    (fn := Gen.tg3json__write_colon_sep) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
