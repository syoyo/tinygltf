import GlTF.C.Proofs.T7Quote
import GlTF.C.Proofs.T7FpClass

/-!
# T7: Non-finite-aware real token writer

`tg3json__write_real_token` (function id 285, extracted from the `TG3JSON_REAL`
case of `tg3json__stringify_value_ex` after `dtoa_c` formats the token into
`numbuf`) checks `real_token_is_nonfinite(numbuf)` and appends `"null"` when
non-finite, otherwise the `strlen(numbuf)` bytes of `numbuf`.

`write_real_token_correct` proves the body contract and
`write_real_token_call_dst` lifts it to `.call (some d) 285 [buf, numbuf]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Byte at index `i` (as `Nat`) or `0` out of bounds. -/
def byteAtNat (src : Block) (i : Nat) : Nat :=
  match src[i]? with | some b => b.toNat | none => 0

/-- Bytes appended by `write_real_token`: `"null"` when the token is
    non-finite, otherwise the `n` token bytes starting at `so`. -/
def realTokSuffix (src : Block) (so n : Nat) : Block :=
  if realTokenNonfiniteByte (realTokenByte (byteAtNat src so) (byteAtNat src (so + 1))) then
    [110, 117, 108, 108]
  else
    (src.drop so).take n

private theorem byteAtNat_eq (src : Block) (i : Nat) (hi : i < src.length) :
    byteAtNat src i = (src[i]'hi).toNat := by
  simp [byteAtNat, hi]

private theorem strlenFrom_at (src : Block) (so n : Nat) (hroom : so + n < src.length)
    (hnul : src[so + n] = 0) (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0) :
    strlenFrom src so = some (so + n) := by
  induction n generalizing so with
  | zero =>
    simp only [Nat.add_zero] at hroom hnul ⊢
    rw [strlenFrom]
    simp only [hroom, dite_eq_left, hnul, ite_eq_left]
  | succ n ih =>
    have hso : so < src.length := by omega
    have hne : src[so] ≠ 0 := by
      have h := hno 0 (by omega)
      simpa using h
    have hroom1 : so + 1 + n < src.length := by omega
    have hnul1 : src[so + 1 + n] = 0 := by
      have : src[so + 1 + n] = src[so + (n + 1)] := by congr 1; omega
      rw [this]; exact hnul
    have hno1 : ∀ (k : Nat) (hk : k < n), src[so + 1 + k]'(by omega) ≠ 0 := by
      intro k hk
      have h := hno (k + 1) (by omega)
      have he : src[so + 1 + k] = src[so + (k + 1)] := by congr 1; omega
      rw [he]
      exact h
    have hstep := ih (so + 1) hroom1 hnul1 hno1
    rw [strlenFrom]
    simp only [hso, dite_eq_left, hne, ite_eq_right]
    rw [show so + (n + 1) = so + 1 + n from by omega]
    exact hstep

private theorem strlenAt_of_bytes {m : Mem} {sb so n : Nat} {src : Block}
    (hms : m sb = some src) (hroom : so + n < src.length)
    (hnul : src[so + n] = 0) (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0) :
    strlenAt m (.ptr sb so) = .ok (.int IntTy.u64 n) := by
  have hsf := strlenFrom_at src so n hroom hnul hno
  simp only [strlenAt, hms]
  rw [hsf]
  simp

private theorem bufAppendSliceCall {lc : Locals} {m : Mem} {b o s off n len cap : Nat}
    {text src xs blk : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr len cap) (ht : BufferText m ptr text)
    (hlen : len = text.length)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s off))
    (arg1 arg2 : Expr) (hv1 : EvE Gen.prog ⟨lc, m, false⟩ arg1 (.ptr s off))
    (hv2 : EvE Gen.prog ⟨lc, m, false⟩ arg2 (.int IntTy.u64 n))
    (hnz : n ≠ 0) (hn : len + n + 1 < 18446744073709551616)
    (hsrc : m s = some src) (hsb : s ≠ b) (hsm : s ≠ allocMetaBlockId)
    (hso : s ∉ reserveOldIds ptr) (hsize : off + n ≤ src.length) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some 3) 256 [.var 0, arg1, arg2]) .normal
        ⟨lc.upd 3 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ (src.drop off).take n))) := by
  subst hlen
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, arg1, arg2]
      [.ptr b o, .ptr s off, .int IntTy.u64 n] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons hv1 (EvArgs.cons hv2 EvArgs.nil))
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_append_correct hw (frameLocals Gen.tg3json__buf_append.params
      [.ptr b o, .ptr s off, .int IntTy.u64 n]) (by rfl) (by rfl) (by rfl) hnz hsrc hsb hsm hso hsize hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 3) (f := 256)
    (fn := Gen.tg3json__buf_append) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

private def realThenS : Stmt :=
  .seq (.call (some 3) 256
      [.var 0, .const (.ptr 4096 3859), .cast IntTy.u64 (.const (.int IntTy.i32 4))])
    (.ret (some (.var 3)))

private def realElseS : Stmt :=
  .seq (.call (some 3) 256 [.var 0, .var 1, .strlen (.var 1)]) (.ret (some (.var 3)))

private def nonfiniteIfS : Stmt := .ite (.var 2) realThenS .skip

private theorem bodyEq : Gen.tg3json__write_real_token.body =
    .seq (.call (some 2) 280 [(.var 1)])
      (.seq nonfiniteIfS realElseS) := rfl

/-- Compose one `.call (some 3) 256 [.var 0, e1, e2]; return ok;` tail. -/
private theorem appendBranchBody {lc : Locals} {m : Mem} {b o s off n len cap : Nat}
    {text src xBytes blk : Block} {ptr : Val} {e1 e2 : Expr}
    (hw : WriterBuffer m b o blk ptr len cap) (ht : BufferText m ptr text)
    (hlen : len = text.length)
    (h0 : lc 0 = some (.ptr b o))
    (hv1 : EvE Gen.prog ⟨lc, m, false⟩ e1 (.ptr s off))
    (hv2 : EvE Gen.prog ⟨lc, m, false⟩ e2 (.int IntTy.u64 n))
    (hnz : n ≠ 0) (hn : len + n + 1 < 18446744073709551616)
    (hsrc : m s = some src) (hsb : s ≠ b) (hsm : s ≠ allocMetaBlockId)
    (hso : s ∉ reserveOldIds ptr) (hsize : off + n ≤ src.length)
    (hxs : (src.drop off).take n = xBytes) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 3) 256 [.var 0, e1, e2]) (.ret (some (.var 3))))
        (.ret (some r)) ⟨lc.upd 3 r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ xBytes)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  subst hlen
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
  have hbody : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.call (some 3) 256 [.var 0, e1, e2]) (.ret (some (.var 3))))
      (.ret (some r)) ⟨lc.upd 3 r, out, false⟩ :=
    ExS.seq hcall (ExS.ret (EvE.var (by simp)))
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · refine ⟨r, out, hbody, Or.inr ?_⟩
    subst hr0
    subst hout0
    exact ⟨rfl, rfl, ⟨blk, ptr, cap, hw, ht⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨.int IntTy.i32 1, out, hbody, Or.inl ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

/-- Functional correctness of `tg3json__write_real_token` (id 285). -/
theorem write_real_token_correct {lc : Locals} {m : Mem} {b o sb so n : Nat}
    {text src blk : Block} {ptr : Val} {cap : Nat}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr sb so))
    (hms : m sb = some src) (hroom2 : so + 2 ≤ src.length)
    (hnpos : 0 < n) (hroomN : so + n < src.length) (hnul : src[so + n] = 0)
    (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hsb : sb ≠ b) (hsbm : sb ≠ allocMetaBlockId) (hso : sb ∉ reserveOldIds ptr)
    (hnText : text.length + n + 16 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_real_token.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ realTokSuffix src so n)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  rw [bodyEq]
  have hbuf : BufferHolds m b o text := ⟨blk, ptr, cap, hw, ht⟩
  have hstrAt := strlenAt_of_bytes hms hroomN hnul hno
  obtain ⟨vret, hCall280, hvret⟩ :=
    real_token_is_nonfinite_call_dst (d := 2) (a := .var 1) (evVarAt h1) hms hroom2
  let bnf := realTokenNonfiniteByte vret
  let lc2 := lc.upd 2 (boolVal bnf)
  have hCall280' : ExS Gen.prog ⟨lc, m, false⟩ (.call (some 2) 280 [(.var 1)])
      .normal ⟨lc2, m, false⟩ := hCall280
  have hbnfEq : bnf = realTokenNonfiniteByte
      (realTokenByte (byteAtNat src so) (byteAtNat src (so + 1))) := by
    simp only [bnf, hvret]
    rw [← byteAtNat_eq src so (by omega), ← byteAtNat_eq src (so + 1) (by omega)]
  have hcondE : EvE Gen.prog ⟨lc2, m, false⟩ (.var 2) (boolVal bnf) :=
    evVarAt (by simp [lc2])
  have hk0 : lc2 0 = some (.ptr b o) := by simp [lc2, h0]
  have hk1 : lc2 1 = some (.ptr sb so) := by simp [lc2, h1]
  by_cases hbn : bnf = true
  · rw [hbn] at hcondE
    have hcondT : truthy (boolVal true) = .ok true := truthy_boolVal true
    have hcast4 : EvE Gen.prog ⟨lc2, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 4))) (.int IntTy.u64 4) :=
      EvE.cast (EvE.const _) (by rfl)
    obtain ⟨rA, outA, hThen, hpostA⟩ := appendBranchBody
      (s := 4096) (off := 3859) (n := 4) (src := Gen.literals)
      (xBytes := [110, 117, 108, 108]) (e1 := .const (.ptr 4096 3859))
      (e2 := .cast IntTy.u64 (.const (.int IntTy.i32 4)))
      hw ht rfl hk0 (EvE.const _) hcast4 (by decide) (by omega) hlit hLsb
      (by decide) hLso (by decide) (by rfl)
    have hIf : ExS Gen.prog ⟨lc2, m, false⟩ nonfiniteIfS (.ret (some rA))
        ⟨lc2.upd 3 rA, outA, false⟩ :=
      ExS.ite (bc := true) hcondE hcondT hThen
    refine ⟨lc2.upd 3 rA, outA, rA, ExS.seq hCall280' (ExS.seq_ret hIf), ?_⟩
    have hsuf : realTokSuffix src so n = [110, 117, 108, 108] := by
      simp [realTokSuffix, ← hbnfEq, hbn]
    rw [hsuf]
    exact hpostA
  · have hbnfF : bnf = false := Bool.eq_false_iff.mpr hbn
    rw [hbnfF] at hcondE
    have hcondF : truthy (boolVal false) = .ok false := truthy_boolVal false
    have hSkip : ExS Gen.prog ⟨lc2, m, false⟩ nonfiniteIfS .normal ⟨lc2, m, false⟩ :=
      ExS.ite (bc := false) hcondE hcondF ExS.skip
    have hstrEv : EvE Gen.prog ⟨lc2, m, false⟩ (.strlen (.var 1)) (.int IntTy.u64 n) :=
      EvE.strlen (evVarAt hk1) hstrAt
    obtain ⟨rA, outA, hElse, hpostA⟩ := appendBranchBody
      (s := sb) (off := so) (n := n) (src := src) (xBytes := (src.drop so).take n)
      (e1 := .var 1) (e2 := .strlen (.var 1)) hw ht rfl hk0 (evVarAt hk1) hstrEv
      (by omega) (by omega) hms hsb hsbm hso (by omega) rfl
    have hskip' : ExS Gen.prog ⟨lc2, m, false⟩ nonfiniteIfS .normal ⟨lc2, m, false⟩ := hSkip
    refine ⟨lc2.upd 3 rA, outA, rA, ExS.seq hCall280' (ExS.seq hskip' hElse), ?_⟩
    have hsuf : realTokSuffix src so n = (src.drop so).take n := by
      simp [realTokSuffix, ← hbnfEq, hbnfF]
    rw [hsuf]
    exact hpostA

/-- Lifted statement-level contract for `.call (some d) 285 [buf, numbuf]`. -/
theorem write_real_token_call_dst {lc : Locals} {m : Mem} {b o sb so n d : Nat}
    {text src blk : Block} {ptr : Val} {cap : Nat} {ab an : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ an (.ptr sb so))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hms : m sb = some src) (hroom2 : so + 2 ≤ src.length)
    (hnpos : 0 < n) (hroomN : so + n < src.length) (hnul : src[so + n] = 0)
    (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hsb : sb ≠ b) (hsbm : sb ≠ allocMetaBlockId) (hso : sb ∉ reserveOldIds ptr)
    (hnText : text.length + n + 16 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 285 [ab, an]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ realTokSuffix src so n)) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, an] [.ptr b o, .ptr sb so] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 285 = some Gen.tg3json__write_real_token := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_real_token_correct (lc := frameLocals [0, 1]
    [.ptr b o, .ptr sb so]) hw ht (by rfl) (by rfl) hms hroom2 hnpos hroomN hnul hno hlit hLsb hLso hsb hsbm hso hnText
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 285)
    (fn := Gen.tg3json__write_real_token) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
