import GlTF.C.Proofs.T7Indent

/-!
# T7: Array/object closing bracket writer

`tg3json__close_container` (function id 284, extracted from the array and
object cases of `tg3json__stringify_value_ex`) writes the closing newline and
`indent * depth` spaces when `indent > 0 && count > 0`, followed by the closing
bracket byte `close_ch`.

`close_container_correct` proves the body contract (`1` and exact appended
bytes on success; `0` on buffer growth failure with a prefix of the target
text present), and `close_container_call_dst` lifts it to
`.call (some d) 284 [buf, ch, indent, count, depth]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Indentation bytes before the closing bracket (empty unless both
    `indent > 0` and `count > 0`). -/
def closeInner (ind count depth : Nat) : Block :=
  if ind > 0 ∧ count > 0 then [10] ++ List.replicate (ind * depth) 32 else []

private theorem replicate_split {α : Type _} (a : α) (n j : Nat) (hj : j ≤ n) :
    List.replicate n a = List.replicate j a ++ List.replicate (n - j) a := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hjn : j ≤ n := by omega
      have hsub : n + 1 - (j + 1) = n - j := by omega
      simp only [List.replicate_succ, hsub, ih n hjn, List.cons_append]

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

private theorem evLandB2 {s : State} {e1 e2 : Expr} {b1 b2 : Bool}
    (he1 : EvE Gen.prog s e1 (boolVal b1)) (he2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.land e1 e2) (boolVal (b1 && b2)) := by
  cases b1
  · exact EvE.land_false he1 (truthy_boolVal false)
  · exact EvE.land_true he1 (truthy_boolVal true) he2 (truthy_boolVal b2)

private theorem retI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const (.int IntTy.i32 n))))
      (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

private def landCondE : Expr :=
  .land (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
    (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))

private def indIfS : Stmt :=
  .ite landCondE
    (.seq (.call (some 5) 271 [.var 0, .var 2, .var 4])
      (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
    .skip

private def putcTailS : Stmt :=
  .seq (.call (some 5) 257 [.var 0, .var 1]) (.ret (some (.var 5)))

private theorem bodyEq : Gen.tg3json__close_container.body =
    .seq indIfS putcTailS := rfl

private theorem condEv {lc : Locals} {m : Mem} {ind count : Nat}
    (h2 : lc 2 = some (.int IntTy.i32 ind)) (hind : ind < 2147483648)
    (h3 : lc 3 = some (.int IntTy.u64 count)) (hcnt : count < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ landCondE
      (boolVal (decide (ind > 0 ∧ count > 0))) := by
  have b1 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))) (boolVal (ind > 0)) :=
    EvE.bin (evVarAt h2) (EvE.const _)
      (evalBin_gt_i32_small ind 0 hind (by decide))
  have z64 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) (by rfl)
  have b2 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 3)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal (count > 0)) :=
    EvE.bin (evVarAt h3) z64 (evalBin_gt_u64 count 0 hcnt (by decide))
  have hland := evLandB2 b1 b2
  have heq : (decide (ind > 0) && decide (count > 0)) = decide (ind > 0 ∧ count > 0) := by
    by_cases h1 : ind > 0 <;> by_cases h2 : count > 0 <;> simp [h1, h2]
  rw [heq] at hland
  exact hland

private theorem putcCloseCall {lc : Locals} {m : Mem} {b o ch : Nat} {text : Block}
    (hbuf : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i8 ch)) (hc : ch < 256)
    (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some 5) 257 [.var 0, .var 1]) .normal
        ⟨lc.upd 5 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [ch.toUInt8]))) := by
  obtain ⟨blk, ptr, cap, hw, ht⟩ := hbuf
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, .var 1] [.ptr b o, .int IntTy.i8 ch] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b o, .int IntTy.i8 ch])
      (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 5) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

/-- Run `putcTailS` (`ok = buf_putc(buf, ch); return ok;`) starting from
    buffer text `text0`, producing `fullTarget = text0 ++ [ch]`. -/
private theorem putcStage {lc : Locals} {m : Mem} {b o ch : Nat}
    {text0 fullTarget : Block}
    (hbuf : BufferHolds m b o text0) (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i8 ch)) (hc : ch < 256)
    (hn : text0.length + 2 < 18446744073709551616)
    (ht0 : text0 ++ [ch.toUInt8] = fullTarget) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ putcTailS (.ret (some r)) ⟨lc.upd 5 r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o fullTarget) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, fullTarget = outText ++ rest)) := by
  obtain ⟨rP, outP, hPCall, hpP⟩ := putcCloseCall hbuf h0 h1 hc hn
  have hret := ExS.ret (EvE.var (s := ⟨lc.upd 5 rP, outP, false⟩) (p := Gen.prog)
    (i := 5) (v := rP) (by simp))
  have htail : ExS Gen.prog ⟨lc, m, false⟩ putcTailS (.ret (some rP))
      ⟨lc.upd 5 rP, outP, false⟩ := ExS.seq hPCall hret
  refine ⟨rP, outP, htail, ?_⟩
  rcases hpP with ⟨hr0, hout0⟩ | ⟨hr1, hbufP⟩
  · subst rP
    right
    exact ⟨rfl, text0, by rw [hout0]; exact hbuf, [ch.toUInt8], by rw [← ht0]⟩
  · subst rP
    left
    exact ⟨rfl, by rw [← ht0]; exact hbufP⟩

/-- Functional correctness of `tg3json__close_container` (id 284). -/
theorem close_container_correct {lc : Locals} {m : Mem} {b o ch ind count depth : Nat}
    {text : Block}
    (hbuf : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i8 ch)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.u64 count)) (h4 : lc 4 = some (.int IntTy.i32 depth))
    (hc : ch < 256) (hind : ind < 2147483648) (hcnt : count < 18446744073709551616)
    (hdep : depth < 2147483648) (hprod : ind * depth < 2147483648)
    (hn : text.length + (ind * depth + 1) + 8 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__close_container.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ closeInner ind count depth ++ [ch.toUInt8])) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ closeInner ind count depth ++ [ch.toUInt8] = outText ++ rest)) := by
  rw [bodyEq]
  have hcondE := condEv (m := m) h2 hind h3 hcnt
  by_cases hD : decide (ind > 0 ∧ count > 0) = true
  · have hC : ind > 0 ∧ count > 0 := of_decide_eq_true hD
    have hcondT : truthy (boolVal (decide (ind > 0 ∧ count > 0))) = .ok true := by
      rw [hD]; exact truthy_boolVal true
    have hcallArgs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, .var 2, .var 4]
        [.ptr b o, .int IntTy.i32 ind, .int IntTy.i32 depth] :=
      EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h2) (EvArgs.cons (evVarAt h4) EvArgs.nil))
    obtain ⟨lcI, outI, rI, hexsI, hpostI⟩ :=
      indent_correct (lc := frameLocals Gen.tg3json__indent.params
        [.ptr b o, .int IntTy.i32 ind, .int IntTy.i32 depth]) (m := m) hbuf (by rfl) ind depth
        hind hdep hprod (by rfl) (by rfl) (by omega)
    have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 5) (f := 271)
      (fn := Gen.tg3json__indent) hcallArgs rfl rfl hexsI
    rcases hpostI with ⟨hr1, hok⟩ | ⟨hr0, outText, houtBuf, hpref⟩
    · subst rI
      rcases hok with ⟨h0z, _⟩ | ⟨_, hbufOk⟩
      · omega
      · have hok5 : (lc.upd 5 (.int IntTy.i32 1)) 5 = some (.int IntTy.i32 1) := by simp
        have hnot : EvE Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩
            (.un .lnot IntTy.i32 (.var 5)) (boolVal false) := EvE.un (evVarAt hok5) (by rfl)
        have hIte : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩
            (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .normal ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩ :=
          ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
        have hcall' : ExS Gen.prog ⟨lc, m, false⟩
            (.call (some 5) 271 [.var 0, .var 2, .var 4]) .normal
            ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩ := hcall
        have hIndBody : ExS Gen.prog ⟨lc, m, false⟩
            (.seq (.call (some 5) 271 [.var 0, .var 2, .var 4])
              (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
            .normal ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩ := ExS.seq hcall' hIte
        have hIfOk : ExS Gen.prog ⟨lc, m, false⟩ indIfS .normal
            ⟨lc.upd 5 (.int IntTy.i32 1), outI, false⟩ :=
          ExS.ite (bc := true) hcondE hcondT hIndBody
        let lcA := lc.upd 5 (.int IntTy.i32 1)
        have k0 : lcA 0 = some (.ptr b o) := by simp [lcA, h0]
        have k1 : lcA 1 = some (.int IntTy.i8 ch) := by simp [lcA, h1]
        have hbufA : BufferHolds outI b o (text ++ closeInner ind count depth) := by
          have he : text ++ closeInner ind count depth =
              text ++ [10] ++ List.replicate (ind * depth) 32 := by
            simp [closeInner, hC, List.append_assoc]
          rw [he]
          exact hbufOk
        have hclen : (closeInner ind count depth).length ≤ 1 + ind * depth := by
          simp only [closeInner]
          split <;> simp <;> omega
        obtain ⟨rP, outP, hTail, hpostP⟩ :=
          putcStage (fullTarget := text ++ closeInner ind count depth ++ [ch.toUInt8])
            hbufA k0 k1 hc (by simp only [List.length_append]; omega) rfl
        exact ⟨lcA.upd 5 rP, outP, rP, ExS.seq hIfOk hTail, hpostP⟩
    · subst rI
      have hok5 : (lc.upd 5 (.int IntTy.i32 0)) 5 = some (.int IntTy.i32 0) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩
          (.un .lnot IntTy.i32 (.var 5)) (boolVal true) := EvE.un (evVarAt hok5) (by rfl)
      have hIte : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (retI32Const 0)
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 5) 271 [.var 0, .var 2, .var 4]) .normal
          ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩ := hcall
      have hIndBody : ExS Gen.prog ⟨lc, m, false⟩
          (.seq (.call (some 5) 271 [.var 0, .var 2, .var 4])
            (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.seq hcall' hIte
      have hIf : ExS Gen.prog ⟨lc, m, false⟩ indIfS
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 5 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.ite (bc := true) hcondE hcondT hIndBody
      refine ⟨_, _, .int IntTy.i32 0, ExS.seq_ret hIf, Or.inr ⟨rfl, outText, houtBuf, ?_⟩⟩
      have hInEq : closeInner ind count depth =
          [10] ++ List.replicate (ind * depth) 32 := by simp [closeInner, hC]
      rcases hpref with hEq | ⟨j, hj, hEq⟩
      · refine ⟨closeInner ind count depth ++ [ch.toUInt8], ?_⟩
        subst hEq
        rw [← List.append_assoc]
      · refine ⟨List.replicate (ind * depth - j) 32 ++ [ch.toUInt8], ?_⟩
        rw [hEq, hInEq]
        have hsplit := replicate_split (32 : UInt8) (ind * depth) j hj
        have hpre : text ++ [10] ++ List.replicate (ind * depth) 32 =
            (text ++ [10] ++ List.replicate j 32) ++ List.replicate (ind * depth - j) 32 := by
          rw [hsplit]
          simp only [List.append_assoc]
        rw [show text ++ ([10] ++ List.replicate (ind * depth) 32) =
            text ++ [10] ++ List.replicate (ind * depth) 32 from by simp only [List.append_assoc],
          hpre]
        simp only [List.append_assoc]
  · have hNot : ¬ (ind > 0 ∧ count > 0) := fun hc => hD (decide_eq_true hc)
    have hcondF : truthy (boolVal (decide (ind > 0 ∧ count > 0))) = .ok false := by
      rw [decide_eq_false hNot]; exact truthy_boolVal false
    have hSkip : ExS Gen.prog ⟨lc, m, false⟩ indIfS .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hcondE hcondF ExS.skip
    have hClNil : closeInner ind count depth = [] := by simp [closeInner, hNot]
    obtain ⟨rP, outP, hTail, hpostP⟩ :=
      putcStage (fullTarget := text ++ closeInner ind count depth ++ [ch.toUInt8])
        hbuf h0 h1 hc (by omega) (by simp [hClNil])
    exact ⟨lc.upd 5 rP, outP, rP, ExS.seq hSkip hTail, hpostP⟩

/-- Lifted statement-level contract for `.call (some d) 284 [buf, ch, ind, cnt, dep]`. -/
theorem close_container_call_dst {lc : Locals} {m : Mem} {b o ch ind count depth d : Nat}
    {text : Block} {ab ach aind acnt adep : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ ach (.int IntTy.i8 ch))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ aind (.int IntTy.i32 ind))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ acnt (.int IntTy.u64 count))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ adep (.int IntTy.i32 depth))
    (hbuf : BufferHolds m b o text) (hc : ch < 256)
    (hind : ind < 2147483648) (hcnt : count < 18446744073709551616)
    (hdep : depth < 2147483648) (hprod : ind * depth < 2147483648)
    (hn : text.length + (ind * depth + 1) + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 284 [ab, ach, aind, acnt, adep]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ closeInner ind count depth ++ [ch.toUInt8])) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ closeInner ind count depth ++ [ch.toUInt8] = outText ++ rest)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, ach, aind, acnt, adep]
      [.ptr b o, .int IntTy.i8 ch, .int IntTy.i32 ind, .int IntTy.u64 count, .int IntTy.i32 depth] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hf : Gen.prog 284 = some Gen.tg3json__close_container := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := close_container_correct (lc := frameLocals [0, 1, 2, 3, 4]
    [.ptr b o, .int IntTy.i8 ch, .int IntTy.i32 ind, .int IntTy.u64 count, .int IntTy.i32 depth])
    hbuf rfl rfl rfl rfl rfl hc hind hcnt hdep hprod hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 284)
    (fn := Gen.tg3json__close_container) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
