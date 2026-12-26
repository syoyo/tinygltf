import GlTF.C.Proofs.T7Indent

/-!
# T7: Array/object separator and indentation writer

`tg3json__write_sep_indent` (function id 283, extracted from the array and
object element loops of `tg3json__stringify_value_ex`) writes the comma
separator when `i > 0` and the pretty-print newline plus `indent * (depth + 1)`
spaces when `indent > 0`.

`write_sep_indent_correct` proves the body contract (`1` and exact appended
bytes on success; `0` on buffer growth failure with an output text that is a
prefix of the full target text), and `write_sep_indent_call_dst` lifts it to
`.call (some d) 283 [buf, i, indent, depth]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Bytes appended by `write_sep_indent`: comma (if `i ≠ 0`) followed by
    newline and `indent * (depth + 1)` spaces (if `ind ≠ 0`). -/
def sepSuffix (i ind depth : Nat) : Block :=
  (if i = 0 then [] else [44]) ++
    (if ind = 0 then [] else [10] ++ List.replicate (ind * (depth + 1)) 32)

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

private theorem evalBin_add_i32_next (a : Nat) (ha : a + 1 < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 1) =
      .ok (.int IntTy.i32 (a + 1)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1]
  have hm : ((a : Int) + 1) % 4294967296 = (a : Int) + 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [ite_eq_left (by omega), hm]
  have he : ((a : Int) + 1) = ((a + 1 : Nat) : Int) := by omega
  rw [he]
  rfl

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

private theorem retI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const (.int IntTy.i32 n))))
      (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

private theorem castI8Const44 {s : State} :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 44))) (.int IntTy.i8 44) := by
  refine EvE.cast (EvE.const _) ?_
  rfl

private theorem iGtZeroEv {lc : Locals} {m : Mem} {i : Nat}
    (h1 : lc 1 = some (.int IntTy.u64 i)) (hi : i < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal (i > 0)) := by
  have z64 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) (by rfl)
  exact EvE.bin (evVarAt h1) z64 (evalBin_gt_u64 i 0 hi (by decide))

private theorem indGtZeroEv {lc : Locals} {m : Mem} {ind : Nat}
    (h2 : lc 2 = some (.int IntTy.i32 ind)) (hind : ind < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))) (boolVal (ind > 0)) :=
  EvE.bin (evVarAt h2) (EvE.const _) (evalBin_gt_i32_small ind 0 hind (by decide))

private theorem depthSuccEv {lc : Locals} {m : Mem} {depth : Nat}
    (h3 : lc 3 = some (.int IntTy.i32 depth)) (hdep : depth + 1 < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (depth + 1)) :=
  EvE.bin (evVarAt h3) (EvE.const _) (evalBin_add_i32_next depth hdep)

private def commaIfS : Stmt :=
  .ite
    (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.seq (.call (some 4) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))])
      (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
    .skip

private def indentIfS : Stmt :=
  .ite
    (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
    (.seq (.call (some 4) 271
        [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))])
      (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
    .skip

private theorem bodyEq : Gen.tg3json__write_sep_indent.body =
    .seq commaIfS (.seq indentIfS (.ret (some (.const (.int IntTy.i32 1))))) := rfl

private theorem putcCommaCall {lc : Locals} {m : Mem} {b o : Nat} {text : Block}
    (hbuf : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (hn : text.length + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.call (some 4) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))])
        .normal ⟨lc.upd 4 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [44]))) := by
  obtain ⟨blk, ptr, cap, hw, ht⟩ := hbuf
  have hce : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 44))) (.int IntTy.i8 44) := castI8Const44
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))] [.ptr b o, .int IntTy.i8 44] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons hce EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b o, .int IntTy.i8 44])
      (by rfl) (by rfl) (by decide : 44 < 256) (by omega)
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 4) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

/-- Remainder after the comma `if`: `indentIfS` followed by `return 1`.
    `ht0` states that `text0` already includes the comma (when `i ≠ 0`), so
    `text0` plus the indentation bytes equals `fullText`. -/
private theorem indentStage {lc : Locals} {m : Mem} {b o : Nat}
    {text0 fullText : Block}
    (hbuf : BufferHolds m b o text0) (h0 : lc 0 = some (.ptr b o))
    (ind depth : Nat) (hind : ind < 2147483648) (hdep : depth + 1 < 2147483648)
    (hprod : ind * (depth + 1) < 2147483648)
    (h2 : lc 2 = some (.int IntTy.i32 ind)) (h3 : lc 3 = some (.int IntTy.i32 depth))
    (hb64 : text0.length + (ind * (depth + 1) + 1) + 4 < 18446744073709551616)
    (ht0 : text0 ++ (if ind = 0 then [] else [10] ++ List.replicate (ind * (depth + 1)) 32) = fullText) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩
      (.seq indentIfS (.ret (some (.const (.int IntTy.i32 1)))))
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o fullText) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, fullText = outText ++ rest)) := by
  by_cases hIndPos : ind > 0
  · have hIndNe : ind ≠ 0 := by omega
    simp only [ite_eq_right hIndNe] at ht0
    have hcondT : truthy (boolVal (ind > 0)) = .ok true := by
      rw [show decide (ind > 0) = true from decide_eq_true hIndPos]
      exact truthy_boolVal true
    have hcondE := indGtZeroEv (m := m) h2 hind
    have hcallArgs : EvArgs Gen.prog ⟨lc, m, false⟩
        [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))]
        [.ptr b o, .int IntTy.i32 ind, .int IntTy.i32 (depth + 1)] :=
      EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h2) (EvArgs.cons (depthSuccEv h3 hdep) EvArgs.nil))
    obtain ⟨lcI, outI, rI, hexsI, hpostI⟩ :=
      indent_correct (lc := frameLocals Gen.tg3json__indent.params
        [.ptr b o, .int IntTy.i32 ind, .int IntTy.i32 (depth + 1)]) (m := m) hbuf (by rfl) ind (depth + 1)
        hind (by omega) hprod (by rfl) (by rfl) (by omega)
    have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 4) (f := 271)
      (fn := Gen.tg3json__indent) hcallArgs rfl rfl hexsI
    rcases hpostI with ⟨hr1, hok⟩ | ⟨hr0, outText, houtBuf, hpref⟩
    · subst rI
      rcases hok with ⟨h0z, _⟩ | ⟨_, hbufOk⟩
      · omega
      have hok4 : (lc.upd 4 (.int IntTy.i32 1)) 4 = some (.int IntTy.i32 1) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal false) := EvE.un (evVarAt hok4) (by rfl)
      have hIte : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 4) 271
            [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))])
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩ := hcall
      have hIndBody : ExS Gen.prog ⟨lc, m, false⟩
          (.seq (.call (some 4) 271
              [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))])
            (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩ :=
        ExS.seq hcall' hIte
      have hIfOk : ExS Gen.prog ⟨lc, m, false⟩ indentIfS .normal
          ⟨lc.upd 4 (.int IntTy.i32 1), outI, false⟩ :=
        ExS.ite (bc := true) hcondE hcondT hIndBody
      refine ⟨lc.upd 4 (.int IntTy.i32 1), outI, .int IntTy.i32 1,
        ExS.seq hIfOk (retI32Const 1), Or.inl ⟨rfl, ?_⟩⟩
      rw [← ht0, ← List.append_assoc]
      exact hbufOk
    · subst rI
      have hok4 : (lc.upd 4 (.int IntTy.i32 0)) 4 = some (.int IntTy.i32 0) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal true) := EvE.un (evVarAt hok4) (by rfl)
      have hIte : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (retI32Const 0)
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 4) 271
            [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))])
          .normal ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩ := hcall
      have hIndBody : ExS Gen.prog ⟨lc, m, false⟩
          (.seq (.call (some 4) 271
              [.var 0, .var 2, .bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))])
            (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.seq hcall' hIte
      have hIf : ExS Gen.prog ⟨lc, m, false⟩ indentIfS
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outI, false⟩ :=
        ExS.ite (bc := true) hcondE hcondT hIndBody
      refine ⟨_, _, .int IntTy.i32 0, ExS.seq_ret hIf, Or.inr ⟨rfl, outText, houtBuf, ?_⟩⟩
      rcases hpref with rfl | ⟨j, hj, rfl⟩
      · refine ⟨[10] ++ List.replicate (ind * (depth + 1)) 32, ?_⟩
        rw [← ht0]
      · refine ⟨List.replicate (ind * (depth + 1) - j) 32, ?_⟩
        rw [← ht0]
        have hsplit := replicate_split (32 : UInt8) (ind * (depth + 1)) j (by omega)
        rw [hsplit]
        simp [List.append_assoc]
  · have hIndZ : ind = 0 := by omega
    subst hIndZ
    have hcondE := indGtZeroEv (m := m) h2 hind
    have hcondF : truthy (boolVal (0 > 0)) = .ok false := truthy_boolVal false
    have hSkip : ExS Gen.prog ⟨lc, m, false⟩ indentIfS .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hcondE hcondF ExS.skip
    refine ⟨lc, m, .int IntTy.i32 1, ExS.seq hSkip (retI32Const 1), Or.inl ⟨rfl, ?_⟩⟩
    rw [ite_eq_left (by omega : (0 : Nat) = 0), List.append_nil] at ht0
    rwa [← ht0]

/-- Functional correctness of `tg3json__write_sep_indent` (id 283). -/
theorem write_sep_indent_correct {lc : Locals} {m : Mem} {b o i ind depth : Nat}
    {text : Block}
    (hbuf : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u64 i)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.i32 depth))
    (hi : i < 18446744073709551616) (hind : ind < 2147483648)
    (hdep : depth + 1 < 2147483648) (hprod : ind * (depth + 1) < 2147483648)
    (hn : text.length + (ind * (depth + 1) + 1) + 8 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_sep_indent.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ sepSuffix i ind depth)) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ sepSuffix i ind depth = outText ++ rest)) := by
  rw [bodyEq]
  have hcondIE := iGtZeroEv (m := m) h1 hi
  by_cases hIPos : i > 0
  · have hINe : i ≠ 0 := by omega
    have hcondIT : truthy (boolVal (i > 0)) = .ok true := by
      rw [show decide (i > 0) = true from decide_eq_true hIPos]
      exact truthy_boolVal true
    obtain ⟨rP, outP, hCall, hpost⟩ := putcCommaCall hbuf h0 (by omega)
    rcases hpost with ⟨hr0, hout0⟩ | ⟨hr1, hbufP⟩
    · subst rP
      have hok4 : (lc.upd 4 (.int IntTy.i32 0)) 4 = some (.int IntTy.i32 0) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal true) := EvE.un (evVarAt hok4) (by rfl)
      have hIte : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (retI32Const 0)
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 4) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))])
          .normal ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩ := hCall
      have hSeq : ExS Gen.prog ⟨lc, m, false⟩
          (.seq (.call (some 4) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))])
            (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩ :=
        ExS.seq hcall' hIte
      have hIf : ExS Gen.prog ⟨lc, m, false⟩ commaIfS
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), outP, false⟩ :=
        ExS.ite (bc := true) hcondIE hcondIT hSeq
      refine ⟨_, _, .int IntTy.i32 0, ExS.seq_ret hIf,
        Or.inr ⟨rfl, text, by rw [hout0]; exact hbuf, ?_⟩⟩
      exact ⟨[44] ++ (if ind = 0 then [] else [10] ++ List.replicate (ind * (depth + 1)) 32),
        by simp [sepSuffix, hINe]⟩
    · subst rP
      have hok4 : (lc.upd 4 (.int IntTy.i32 1)) 4 = some (.int IntTy.i32 1) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), outP, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal false) := EvE.un (evVarAt hok4) (by rfl)
      have hIte : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), outP, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), outP, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hcall' : ExS Gen.prog ⟨lc, m, false⟩
          (.call (some 4) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 44))])
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), outP, false⟩ := hCall
      have hCommaBody : ExS Gen.prog ⟨lc, m, false⟩ commaIfS .normal
          ⟨lc.upd 4 (.int IntTy.i32 1), outP, false⟩ :=
        ExS.ite (bc := true) hcondIE hcondIT (ExS.seq hcall' hIte)
      have k0 : (lc.upd 4 (.int IntTy.i32 1)) 0 = some (.ptr b o) := by simp [h0]
      have k2 : (lc.upd 4 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 ind) := by simp [h2]
      have k3 : (lc.upd 4 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 depth) := by simp [h3]
      obtain ⟨lc', out, r, hexsT, hpostT⟩ :=
        indentStage (text0 := text ++ [44]) (fullText := text ++ sepSuffix i ind depth) hbufP k0 ind depth hind hdep hprod k2 k3
          (by simp; omega) (by simp [sepSuffix, hINe, List.append_assoc])
      exact ⟨lc', out, r, ExS.seq hCommaBody hexsT, hpostT⟩
  · have hi0 : i = 0 := by omega
    have hcondIF : truthy (boolVal (i > 0)) = .ok false := by
      rw [show decide (i > 0) = false from decide_eq_false hIPos]
      exact truthy_boolVal false
    have hCommaSkip : ExS Gen.prog ⟨lc, m, false⟩ commaIfS .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hcondIE hcondIF ExS.skip
    obtain ⟨lc', out, r, hexsT, hpostT⟩ :=
      indentStage (text0 := text) (fullText := text ++ sepSuffix i ind depth) hbuf h0 ind depth hind hdep hprod h2 h3
        (by omega) (by simp [sepSuffix, hi0, List.append_assoc])
    exact ⟨lc', out, r, ExS.seq hCommaSkip hexsT, hpostT⟩

/-- Lifted statement-level contract for `.call (some d) 283 [bufExpr, iExpr, indExpr, depExpr]`. -/
theorem write_sep_indent_call_dst {lc : Locals} {m : Mem} {b o i ind depth d : Nat}
    {text : Block} {ab ai aind adep : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ ai (.int IntTy.u64 i))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ aind (.int IntTy.i32 ind))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ adep (.int IntTy.i32 depth))
    (hbuf : BufferHolds m b o text)
    (hi : i < 18446744073709551616) (hind : ind < 2147483648)
    (hdep : depth + 1 < 2147483648) (hprod : ind * (depth + 1) < 2147483648)
    (hn : text.length + (ind * (depth + 1) + 1) + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 283 [ab, ai, aind, adep]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ sepSuffix i ind depth)) ∨
       (r = .int IntTy.i32 0 ∧ ∃ outText, BufferHolds out b o outText ∧
         ∃ rest, text ++ sepSuffix i ind depth = outText ++ rest)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, ai, aind, adep]
      [.ptr b o, .int IntTy.u64 i, .int IntTy.i32 ind, .int IntTy.i32 depth] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  have hf : Gen.prog 283 = some Gen.tg3json__write_sep_indent := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_sep_indent_correct (lc := frameLocals [0, 1, 2, 3]
    [.ptr b o, .int IntTy.u64 i, .int IntTy.i32 ind, .int IntTy.i32 depth]) hbuf rfl rfl rfl rfl hi hind hdep hprod hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 283)
    (fn := Gen.tg3json__write_sep_indent) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
