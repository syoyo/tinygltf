import GlTF.C.Proofs.T7Append

/-!
# T7: Pretty-print indentation writer (`tg3json__indent`)

`tg3json__indent` (function id 271) appends a newline byte (`10`) and then
`indent * depth` space bytes (`32`) when `indent > 0`, delegating to
`tg3json__buf_putc` (id 257). In `tinygltf_json_c.h` the `buf_putc` results
are assigned to a local `ok` before testing so MiniC (`c2lean.py`) accepts
the calls. `indent_correct` proves return 1 on full success (with the exact
appended byte sequence, or unchanged memory when `indent = 0`), and return 0
on allocation failure with the partial bytes written so far (either just the
original text if the newline append failed, or `text ++ [10]` plus `j` spaces
with `j ≤ indent * depth` if a space append failed).

The theorem assumes `indent < 2^31`, `depth < 2^31` and `indent * depth < 2^31`
so that the signed 32-bit `indent * depth` product and loop counter `i + 1` do
not overflow (C signed overflow is UB).
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- A writer buffer at `b + o` holds exactly the byte sequence `text`
    (some capacity `cap` and buffer data pointer, `BufferText` contents). -/
def BufferHolds (m : Mem) (b o : Nat) (text : Block) : Prop :=
  ∃ blk ptr cap, WriterBuffer m b o blk ptr text.length cap ∧ BufferText m ptr text

private theorem evalBin_mul_i32_small (a b : Nat) (ha : a < 2147483648)
    (hb : b < 2147483648) (hab : a * b < 2147483648) :
    evalBin .mul (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (a * b)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  have h2 : ¬ (2147483648 ≤ b) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1, h2]
  have hm : ((a : Int) * (b : Int)) % 4294967296 = (a : Int) * (b : Int) :=
    Int.emod_eq_of_lt (Int.mul_nonneg (by omega) (by omega)) (by rw [← Int.natCast_mul]; omega)
  rw [if_pos (by omega), hm]
  have he : ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) := by omega
  rw [he]
  rfl

private theorem evalBin_add_i32_next (a : Nat) (ha : a + 1 < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 1) =
      .ok (.int IntTy.i32 (a + 1)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1]
  have hm : ((a : Int) + 1) % 4294967296 = (a : Int) + 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [if_pos (by omega), hm]
  have he : ((a : Int) + 1) = ((a + 1 : Nat) : Int) := by omega
  rw [he]
  rfl

private theorem evalCast_i32_self (a : Nat) (ha : a < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 a) = .ok (.int IntTy.i32 a) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  have hm : (a : Int) % 4294967296 = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1, hm]

private theorem evalUn_lnot_one :
    evalUn .lnot IntTy.i32 (.int IntTy.i32 1) = .ok (.int IntTy.i32 0) := by
  rfl

private theorem evalUn_lnot_zero :
    evalUn .lnot IntTy.i32 (.int IntTy.i32 0) = .ok (.int IntTy.i32 1) := by
  rfl

private theorem replicate_succ_append (n : Nat) (x : UInt8) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show x :: List.replicate (n + 1) x = x :: List.replicate n x ++ [x]
    rw [ih]
    rfl

private theorem indent_putc_step {m : Mem} {b o : Nat} {text : Block} {lc : Locals}
    (hb : BufferHolds m b o text) (h0 : lc 0 = some (.ptr b o))
    (c : Nat) (hc : c < 256) (hn : text.length + 2 < 18446744073709551616)
    (ce : Expr) (hce : EvE Gen.prog ⟨lc, m, false⟩ ce (.int IntTy.i8 c)) :
    ∃ out r, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 4) 257 [.var 0, ce]) .normal
        ⟨lc.upd 4 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [c.toUInt8]))) := by
  obtain ⟨blk, ptr, cap, hw, ht⟩ := hb
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, ce]
      [.ptr b o, .int IntTy.i8 c] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons hce EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct (c := c) hw (frameLocals Gen.tg3json__buf_putc.params
      [.ptr b o, .int IntTy.i8 c]) (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 4) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨_, hout, _⟩ | ⟨hr, _⟩
  · subst r
    exact ⟨out, _, hcall, Or.inl ⟨rfl, hout⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact ⟨out, _, hcall, Or.inr ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩⟩

private theorem indent_loop_at
    (N : Nat) (hN : N < 2147483648)
    (b off indent depth : Nat) (hind : indent < 2147483648) (hdep : depth < 2147483648)
    (hprod : indent * depth = N)
    (base : Block) (hb64 : base.length + N + 2 < 18446744073709551616) :
    ∀ k i, i + k = N →
    ∀ (m : Mem) (lc : Locals), lc 0 = some (.ptr b off) →
      lc 1 = some (.int IntTy.i32 indent) → lc 2 = some (.int IntTy.i32 depth) →
      lc 3 = some (.int IntTy.i32 i) →
      BufferHolds m b off (base ++ List.replicate i 32) →
      ∃ lc' out outc,
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent_loop0 outc ⟨lc', out, false⟩ ∧
        ((outc = .normal ∧ BufferHolds out b off (base ++ List.replicate N 32)) ∨
         (outc = .ret (some (.int IntTy.i32 0)) ∧
           ∃ j, j ≤ N ∧ BufferHolds out b off (base ++ List.replicate j 32))) := by
  intro k
  induction k with
  | zero =>
    intro i hik m lc h0 h1 h2 h3 hbuf
    have hiN : i = N := by omega
    subst i
    have hmul : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .mul (some IntTy.i32) (.var 1) (.var 2)) (.int IntTy.i32 N) :=
      EvE.bin (evVarAt h1) (evVarAt h2) (by rw [← hprod]; exact evalBin_mul_i32_small indent depth hind hdep (by omega))
    have hltE : evalBin .lt (some IntTy.i32) (.int IntTy.i32 N) (.int IntTy.i32 N) = .ok (boolVal false) := by
      simpa using evalBin_lt_i32_small N N (by omega) hN
    have hlt : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 3)
          (.bin .mul (some IntTy.i32) (.var 1) (.var 2))) (boolVal false) :=
      EvE.bin (evVarAt h3) hmul hltE
    have hbodyN : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent_loop0 .normal ⟨lc, m, false⟩ := by
      apply ExS.loop_brk
      apply ExS.ite (bc := false) hlt (truthy_boolVal false)
      exact ExS.brk
    refine ⟨lc, m, .normal, hbodyN, Or.inl ⟨rfl, ?_⟩⟩
    exact hbuf
  | succ k ih =>
    intro i hik m lc h0 h1 h2 h3 hbuf
    have hiN : i < N := by omega
    have hmul : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .mul (some IntTy.i32) (.var 1) (.var 2)) (.int IntTy.i32 N) :=
      EvE.bin (evVarAt h1) (evVarAt h2) (by rw [← hprod]; exact evalBin_mul_i32_small indent depth hind hdep (by omega))
    have hltE : evalBin .lt (some IntTy.i32) (.int IntTy.i32 i) (.int IntTy.i32 N) = .ok (boolVal true) := by
      simpa [hiN] using evalBin_lt_i32_small i N (by omega) hN
    have hcondT : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 3)
          (.bin .mul (some IntTy.i32) (.var 1) (.var 2))) (boolVal true) :=
      EvE.bin (evVarAt h3) hmul hltE
    have hce : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.i8 (.const (.int IntTy.i32 32))) (.int IntTy.i8 32) :=
      EvE.cast (EvE.const _) (by rfl)
    obtain ⟨out1, r, hcall, hpost⟩ := indent_putc_step hbuf h0 32 (by decide)
      (by simp; omega) _ hce
    rcases hpost with ⟨hr, hout1⟩ | ⟨hr, hbuf1⟩
    · subst r
      have h4 : (lc.upd 4 (.int IntTy.i32 0)) 4 = some (.int IntTy.i32 0) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal true) :=
        EvE.un (evVarAt h4) evalUn_lnot_zero
      have hite2 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hbody := ExS.seq hcall hite2
      have hiteB := ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hbody
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent_loop0 _ _ := ExS.loop_ret hiteB
      refine ⟨lc.upd 4 (.int IntTy.i32 0), out1, _, hloop, Or.inr ⟨rfl, i, by omega, ?_⟩⟩
      rw [hout1]
      exact hbuf
    · subst r
      have h4 : (lc.upd 4 (.int IntTy.i32 1)) 4 = some (.int IntTy.i32 1) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal false) :=
        EvE.un (evVarAt h4) evalUn_lnot_one
      have hite2 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hbody := ExS.seq hcall hite2
      have h0' : (lc.upd 4 (.int IntTy.i32 1)) 0 = some (.ptr b off) := by simp [h0]
      have h1' : (lc.upd 4 (.int IntTy.i32 1)) 1 = some (.int IntTy.i32 indent) := by simp [h1]
      have h2' : (lc.upd 4 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 depth) := by simp [h2]
      have h3' : (lc.upd 4 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 i) := by simp [h3]
      have haddE : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 3)) (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (i + 1)) :=
        EvE.bin (EvE.cast (evVarAt h3') (evalCast_i32_self i (by omega))) (EvE.const _)
          (evalBin_add_i32_next i (by omega))
      have hcastE : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 3))
            (.const (.int IntTy.i32 1)))) (.int IntTy.i32 (i + 1)) :=
        EvE.cast haddE (evalCast_i32_self (i + 1) (by omega))
      have hset : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.set 3 (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 3))
            (.const (.int IntTy.i32 1))))) .normal
          ⟨lc.upd 4 (.int IntTy.i32 1) |>.upd 3 (.int IntTy.i32 (i + 1)), out1, false⟩ :=
        ExS.set hcastE
      let lc2 := (lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))
      have k0 : lc2 0 = some (.ptr b off) := by simp [lc2, h0]
      have k1 : lc2 1 = some (.int IntTy.i32 indent) := by simp [lc2, h1]
      have k2 : lc2 2 = some (.int IntTy.i32 depth) := by simp [lc2, h2]
      have k3 : lc2 3 = some (.int IntTy.i32 (i + 1)) := by simp [lc2]
      have hrep := replicate_succ_append i (32 : UInt8)
      have hbufNext : BufferHolds out1 b off (base ++ List.replicate (i + 1) 32) := by
        have heq : base ++ List.replicate (i + 1) (32 : UInt8) =
            (base ++ List.replicate i 32) ++ [(32 : Nat).toUInt8] := by
          rw [hrep, List.append_assoc]
          rfl
        rw [heq]
        exact hbuf1
      obtain ⟨lc', out', outc, hl, hpost2⟩ := ih (i + 1) (by omega) out1 lc2 k0 k1 k2 k3 hbufNext
      have hiteB := ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hbody
      have hl' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent_loop0 outc ⟨lc', out', false⟩ :=
        ExS.loop_next hiteB (Or.inl rfl) hset hl
      exact ⟨lc', out', outc, hl', hpost2⟩

theorem indent_correct {lc : Locals} {m : Mem} {b off : Nat} {text : Block}
    (hbuf : BufferHolds m b off text) (h0 : lc 0 = some (.ptr b off))
    (ind depth : Nat) (hind : ind < 2147483648) (hdep : depth < 2147483648)
    (hprod : ind * depth < 2147483648)
    (h1 : lc 1 = some (.int IntTy.i32 ind))
    (h2 : lc 2 = some (.int IntTy.i32 depth))
    (hb64 : text.length + (ind * depth + 1) + 2 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent.body (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
          ((ind = 0 ∧ out = m) ∨
           (0 < ind ∧ BufferHolds out b off (text ++ [10] ++ List.replicate (ind * depth) 32)))) ∨
       (r = .int IntTy.i32 0 ∧
          ∃ outText, BufferHolds out b off outText ∧
            (outText = text ∨ ∃ j, j ≤ ind * depth ∧
              outText = text ++ [10] ++ List.replicate j 32))) := by
  have hleE : evalBin .le (some IntTy.i32) (.int IntTy.i32 ind) (.int IntTy.i32 0) =
      .ok (boolVal (ind ≤ 0)) := evalBin_le_i32 ind 0 (by omega) (by decide)
  have hle : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal (ind ≤ 0)) :=
    EvE.bin (evVarAt h1) (EvE.const _) hleE
  by_cases hz : ind = 0
  · subst hz
    have hle' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal true) := by
      simpa using hle
    refine ⟨lc, m, .int IntTy.i32 1, ?_, ?_⟩
    · exact ExS.seq_ret (ExS.ite (bc := true) (b := _) hle' (truthy_boolVal true) (ExS.ret (EvE.const _)))
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have hpos : 0 < ind := by omega
    have hle' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal false) := by
      simpa [show ¬ (ind ≤ 0) by omega] using hle
    have hceNl : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.i8 (.const (.int IntTy.i32 10))) (.int IntTy.i8 10) :=
      EvE.cast (EvE.const _) (by rfl)
    obtain ⟨out1, r1, hcall1, hpost1⟩ := indent_putc_step hbuf h0 10 (by decide)
      (by omega) _ hceNl
    rcases hpost1 with ⟨hr1, hout1⟩ | ⟨hr1, hbuf1⟩
    · subst r1
      have h4z : (lc.upd 4 (.int IntTy.i32 0)) 4 = some (.int IntTy.i32 0) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal true) :=
        EvE.un (evVarAt h4z) evalUn_lnot_zero
      have hite2 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
      refine ⟨lc.upd 4 (.int IntTy.i32 0), out1, .int IntTy.i32 0, ?_, ?_⟩
      · refine ExS.seq (ExS.ite (bc := false) (b := _) hle' (truthy_boolVal false) ExS.skip) ?_
        refine ExS.seq hcall1 ?_
        apply ExS.seq_ret
        exact hite2
      · exact Or.inr ⟨rfl, text, hout1 ▸ hbuf, Or.inl rfl⟩
    · subst r1
      have h4o : (lc.upd 4 (.int IntTy.i32 1)) 4 = some (.int IntTy.i32 1) := by simp
      have hnot : EvE Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.un .lnot IntTy.i32 (.var 4)) (boolVal false) :=
        EvE.un (evVarAt h4o) evalUn_lnot_one
      have hite2 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hset0 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.set 3 (.const (.int IntTy.i32 0))) .normal
          ⟨(lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0), out1, false⟩ :=
        ExS.set (EvE.const _)
      let lcInit := (lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0)
      have k0 : lcInit 0 = some (.ptr b off) := by simp [lcInit, h0]
      have k1 : lcInit 1 = some (.int IntTy.i32 ind) := by simp [lcInit, h1]
      have k2 : lcInit 2 = some (.int IntTy.i32 depth) := by simp [lcInit, h2]
      have k3 : lcInit 3 = some (.int IntTy.i32 0) := by simp [lcInit]
      have hbaseBuf : BufferHolds out1 b off ((text ++ [10]) ++ List.replicate 0 32) := by
        simpa using hbuf1
      obtain ⟨lc', out', outc, hl, hpostL⟩ := indent_loop_at (ind * depth) hprod b off ind depth
        hind hdep rfl (text ++ [10]) (by simp; omega) (ind * depth) 0 (by omega)
        out1 lcInit k0 k1 k2 k3 hbaseBuf
      rcases hpostL with ⟨outcEq, hbufN⟩ | ⟨outcEq, j, hj, hbufJ⟩
      · subst outcEq
        refine ⟨lc', out', .int IntTy.i32 1, ?_, ?_⟩
        · refine ExS.seq (ExS.ite (bc := false) (b := _) hle' (truthy_boolVal false) ExS.skip) ?_
          refine ExS.seq hcall1 (ExS.seq hite2 ?_)
          exact ExS.seq (ExS.seq hset0 hl) (ExS.ret (EvE.const _))
        · exact Or.inl ⟨rfl, Or.inr ⟨hpos, by simpa using hbufN⟩⟩
      · subst outcEq
        refine ⟨lc', out', .int IntTy.i32 0, ?_, ?_⟩
        · refine ExS.seq (ExS.ite (bc := false) (b := _) hle' (truthy_boolVal false) ExS.skip) ?_
          refine ExS.seq hcall1 (ExS.seq hite2 ?_)
          apply ExS.seq_ret
          exact ExS.seq hset0 hl
        · exact Or.inr ⟨rfl, _, hbufJ, Or.inr ⟨j, hj, rfl⟩⟩
