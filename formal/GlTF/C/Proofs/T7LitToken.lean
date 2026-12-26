import GlTF.C.Proofs.T7RealToken

/-!
# T7: `null` / `bool` JSON literal writer

`tg3json__write_lit_token` (function id 287, extracted from the `TG3JSON_NULL`
and `TG3JSON_BOOL` cases of `tg3json__stringify_value_ex`) appends `"null"`
for non-boolean `type`, `"true"` when `bval != 0`, and `"false"` otherwise.

`write_lit_token_correct` proves the body contract and
`write_lit_token_call_dst` lifts it to `.call (some d) 287 [buf, type, bval]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Literal bytes appended by `write_lit_token`. -/
def litTokenBytes (ty bv : Nat) : Block :=
  if ty = 1 then
    if bv != 0 then [116, 114, 117, 101] else [102, 97, 108, 115, 101]
  else
    [110, 117, 108, 108]

private theorem evalBin_eq_i32_small (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (boolVal (decide (a = b))) := by
  by_cases hab : a = b
  · subst b
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
      show ¬ (2147483648 ≤ a) by omega, boolVal]
  · simp only [evalBin, isPtr, Bool.false_eq_true, Bool.false_and, ↓reduceIte, evalBinInt, binInt]
    simp [intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
      show ¬ (2147483648 ≤ a) by omega, show ¬ (2147483648 ≤ b) by omega, boolVal, hab]
    omega

private def litTrueCall : Stmt :=
  .call (some 3) 256
    [.var 0, .const (.ptr 4096 3864), .cast IntTy.u64 (.const (.int IntTy.i32 4))]

private def litFalseCall : Stmt :=
  .call (some 3) 256
    [.var 0, .const (.ptr 4096 3869), .cast IntTy.u64 (.const (.int IntTy.i32 5))]

private def litNullCall : Stmt :=
  .call (some 3) 256
    [.var 0, .const (.ptr 4096 3859), .cast IntTy.u64 (.const (.int IntTy.i32 4))]

private def litIfS : Stmt :=
  .ite (.bin .eq (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1)))
    (.ite (.var 2) litTrueCall litFalseCall)
    litNullCall

private theorem bodyEq : Gen.tg3json__write_lit_token.body =
    .seq litIfS (.ret (some (.var 3))) := rfl

/-- One literal `buf_append` leaf statement (local 3 receives `ok`). -/
private theorem litLeafCall {lc : Locals} {m : Mem} {b o s off n cap : Nat}
    {text src blk xBytes : Block} {ptr : Val} {e1 e2 : Expr}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o))
    (hv1 : EvE Gen.prog ⟨lc, m, false⟩ e1 (.ptr s off))
    (hv2 : EvE Gen.prog ⟨lc, m, false⟩ e2 (.int IntTy.u64 n))
    (hnz : n ≠ 0) (hn : text.length + n + 1 < 18446744073709551616)
    (hsrc : m s = some src) (hsb : s ≠ b) (hsm : s ≠ allocMetaBlockId)
    (hso : s ∉ reserveOldIds ptr) (hsize : off + n ≤ src.length)
    (hxs : (src.drop off).take n = xBytes) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some 3) 256 [.var 0, e1, e2]) .normal
        ⟨lc.upd 3 r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ xBytes)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  subst hxs
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, e1, e2]
      [.ptr b o, .ptr s off, .int IntTy.u64 n] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons hv1 (EvArgs.cons hv2 EvArgs.nil))
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_append_correct hw (frameLocals Gen.tg3json__buf_append.params
      [.ptr b o, .ptr s off, .int IntTy.u64 n]) (by rfl) (by rfl) (by rfl) hnz hsrc hsb hsm hso hsize hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 3) (f := 256)
    (fn := Gen.tg3json__buf_append) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · refine ⟨r, out, hcall, Or.inr ?_⟩
    subst hr0
    subst hout0
    exact ⟨rfl, rfl, ⟨blk, ptr, cap, hw, ht⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inl ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

/-- Functional correctness of `tg3json__write_lit_token` (id 287). -/
theorem write_lit_token_correct {lc : Locals} {m : Mem} {b o ty bv cap : Nat}
    {text blk : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i32 ty))
    (h2 : lc 2 = some (.int IntTy.i32 bv)) (hty : ty < 2147483648)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hnText : text.length + 32 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_lit_token.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ litTokenBytes ty bv)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  rw [bodyEq]
  have hcondE : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1)))
      (boolVal (decide (ty = 1))) :=
    EvE.bin (evVarAt h1) (EvE.const _) (evalBin_eq_i32_small ty 1 hty (by decide))
  have hbvE : truthy (.int IntTy.i32 bv) = .ok (bv != 0) := rfl
  have hcast4 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 4))) (.int IntTy.u64 4) :=
    EvE.cast (EvE.const _) (by rfl)
  have hcast5 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 5))) (.int IntTy.u64 5) :=
    EvE.cast (EvE.const _) (by rfl)
  by_cases hty1 : ty = 1
  · have hct : truthy (boolVal (decide (ty = 1))) = .ok true := by
      rw [decide_eq_true hty1]
      exact truthy_boolVal true
    by_cases hbv : bv = 0
    · subst hbv
      obtain ⟨rA, outA, hCall, hpostA⟩ := litLeafCall
        (s := 4096) (off := 3869) (n := 5) (src := Gen.literals)
        (xBytes := [102, 97, 108, 115, 101]) (e1 := .const (.ptr 4096 3869))
        (e2 := .cast IntTy.u64 (.const (.int IntTy.i32 5)))
        hw ht h0 (EvE.const _) hcast5 (by decide) (by omega) hlit hLsb
        (by decide) hLso (by decide) (by rfl)
      have hFalseLeaf : ExS Gen.prog ⟨lc, m, false⟩ litFalseCall .normal
          ⟨lc.upd 3 rA, outA, false⟩ := by rw [litFalseCall]; exact hCall
      have hInner : ExS Gen.prog ⟨lc, m, false⟩ (.ite (.var 2) litTrueCall litFalseCall) .normal
          ⟨lc.upd 3 rA, outA, false⟩ :=
        ExS.ite (bc := false) (evVarAt h2) hbvE hFalseLeaf
      have hIf : ExS Gen.prog ⟨lc, m, false⟩ litIfS .normal
          ⟨lc.upd 3 rA, outA, false⟩ := by
        rw [litIfS]
        exact ExS.ite (bc := true) hcondE hct hInner
      refine ⟨lc.upd 3 rA, outA, rA, ExS.seq hIf (ExS.ret (EvE.var (by simp))), ?_⟩
      have hsuf : litTokenBytes ty 0 = [102, 97, 108, 115, 101] := by
        simp [litTokenBytes, hty1]
      rw [hsuf]
      exact hpostA
    · have hbvne : (bv != 0) = true := by simp [hbv]
      have hbT : truthy (.int IntTy.i32 bv) = .ok true := by rw [hbvE, hbvne]
      obtain ⟨rA, outA, hCall, hpostA⟩ := litLeafCall
        (s := 4096) (off := 3864) (n := 4) (src := Gen.literals)
        (xBytes := [116, 114, 117, 101]) (e1 := .const (.ptr 4096 3864))
        (e2 := .cast IntTy.u64 (.const (.int IntTy.i32 4)))
        hw ht h0 (EvE.const _) hcast4 (by decide) (by omega) hlit hLsb
        (by decide) hLso (by decide) (by rfl)
      have hTrueLeaf : ExS Gen.prog ⟨lc, m, false⟩ litTrueCall .normal
          ⟨lc.upd 3 rA, outA, false⟩ := by rw [litTrueCall]; exact hCall
      have hInner : ExS Gen.prog ⟨lc, m, false⟩ (.ite (.var 2) litTrueCall litFalseCall) .normal
          ⟨lc.upd 3 rA, outA, false⟩ :=
        ExS.ite (bc := true) (evVarAt h2) hbT hTrueLeaf
      have hIf : ExS Gen.prog ⟨lc, m, false⟩ litIfS .normal
          ⟨lc.upd 3 rA, outA, false⟩ := by
        rw [litIfS]
        exact ExS.ite (bc := true) hcondE hct hInner
      refine ⟨lc.upd 3 rA, outA, rA, ExS.seq hIf (ExS.ret (EvE.var (by simp))), ?_⟩
      have hsuf : litTokenBytes ty bv = [116, 114, 117, 101] := by
        simp [litTokenBytes, hty1, hbv]
      rw [hsuf]
      exact hpostA
  · have hcf : truthy (boolVal (decide (ty = 1))) = .ok false := by
      rw [decide_eq_false hty1]
      exact truthy_boolVal false
    obtain ⟨rA, outA, hCall, hpostA⟩ := litLeafCall
      (s := 4096) (off := 3859) (n := 4) (src := Gen.literals)
      (xBytes := [110, 117, 108, 108]) (e1 := .const (.ptr 4096 3859))
      (e2 := .cast IntTy.u64 (.const (.int IntTy.i32 4)))
      hw ht h0 (EvE.const _) hcast4 (by decide) (by omega) hlit hLsb
      (by decide) hLso (by decide) (by rfl)
    have hNullLeaf : ExS Gen.prog ⟨lc, m, false⟩ litNullCall .normal
        ⟨lc.upd 3 rA, outA, false⟩ := by rw [litNullCall]; exact hCall
    have hIf : ExS Gen.prog ⟨lc, m, false⟩ litIfS .normal
        ⟨lc.upd 3 rA, outA, false⟩ := by
      rw [litIfS]
      exact ExS.ite (bc := false) hcondE hcf hNullLeaf
    refine ⟨lc.upd 3 rA, outA, rA, ExS.seq hIf (ExS.ret (EvE.var (by simp))), ?_⟩
    have hsuf : litTokenBytes ty bv = [110, 117, 108, 108] := by
      simp [litTokenBytes, hty1]
    rw [hsuf]
    exact hpostA

/-- Lifted statement-level contract for `.call (some d) 287 [buf, type, bval]`. -/
theorem write_lit_token_call_dst {lc : Locals} {m : Mem} {b o ty bv d cap : Nat}
    {text blk : Block} {ptr : Val} {ab aty av : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ aty (.int IntTy.i32 ty))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ av (.int IntTy.i32 bv))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hty : ty < 2147483648)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hnText : text.length + 32 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 287 [ab, aty, av]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ litTokenBytes ty bv)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, aty, av]
      [.ptr b o, .int IntTy.i32 ty, .int IntTy.i32 bv] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hf : Gen.prog 287 = some Gen.tg3json__write_lit_token := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_lit_token_correct
    (lc := frameLocals [0, 1, 2] [.ptr b o, .int IntTy.i32 ty, .int IntTy.i32 bv])
    hw ht (by rfl) (by rfl) (by rfl) hty hlit hLsb hLso hnText
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 287)
    (fn := Gen.tg3json__write_lit_token) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
