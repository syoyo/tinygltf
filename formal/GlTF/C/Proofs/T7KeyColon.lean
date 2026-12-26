import GlTF.C.Proofs.T7StringToken
import GlTF.C.Proofs.T7Colon

/-!
# T7: Object member key and colon separator writer

`tg3json__write_key_colon` (function id 292, extracted from the `TG3JSON_OBJECT`
loop of `tg3json__stringify_value_ex`) writes a quoted/escaped member key via
`tg3json__write_string_token` (id 289) and, only if that succeeds, appends the
colon separator via `tg3json__write_colon_sep` (id 288).

`write_key_colon_correct` proves the body contract and
`write_key_colon_call_dst` lifts it to `.call (some d) 292 [buf, key, len, esc, ind]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem retI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.const (.int IntTy.i32 n)))) (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

private def keyColonIfS : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip

private def keyColonTail : Stmt :=
  .seq keyColonIfS (.seq (.call (some 6) 288 [(.var 0), (.var 4)]) (.ret (some (.var 6))))

def keyColonSuffix (sblk : Block) (so len ind : Nat) : Block :=
  ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) ++ colonSepBytes ind

/-- Functional correctness of `tg3json__write_key_colon` (id 292). -/
theorem write_key_colon_correct {lc : Locals} {m : Mem} {b o sb so eb eo len ind cap : Nat}
    {blk : Block} {ptr : Val} {sblk eblk text : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr sb so))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.ptr eb eo))
    (h4 : lc 4 = some (.int IntTy.i32 ind))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hsbEb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 8 <
      18446744073709551616)
    (hind : ind < 2147483648) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_key_colon.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ keyColonSuffix sblk so len ind)) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         (∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))) ∨
         ∃ outText, BufferHolds out b o outText ∧
           ∃ rest, text ++ keyColonSuffix sblk so len ind = outText ++ rest))) := by
  obtain ⟨r1, out1, hC1, hp1⟩ := write_string_token_call_dst (d := 5)
    (a0 := .var 0) (a1 := .var 1) (a2 := .var 2) (a3 := .var 3)
    (evVarAt h0) (evVarAt h1) (evVarAt h2) (evVarAt h3)
    hw ht hlen hso hms hme heo heb hsb hsbEb hebm hsbm hxe hxs
    (by simp only [List.length_append, List.length_singleton] at hbnd ⊢; omega)
  have hkeyBody : Gen.tg3json__write_key_colon.body =
      .seq (.call (some 5) 289 [(.var 0), (.var 1), (.var 2), (.var 3)]) keyColonTail := rfl
  rw [hkeyBody]
  rcases hp1 with ⟨hr1, hbuf1⟩ | ⟨hr0, hfb⟩
  · subst r1
    obtain ⟨blk1, ptr1, cap1, hw1, ht1⟩ := hbuf1
    have hok5o : (lc.upd 5 (.int IntTy.i32 1)) 5 = some (.int IntTy.i32 1) := by simp
    have hnotF : EvE Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩
        (.un .lnot IntTy.i32 (.var 5)) (boolVal false) :=
      EvE.un (evVarAt hok5o) (by rfl)
    have hIf : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩ keyColonIfS .normal
        ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩ := by
      rw [keyColonIfS]
      exact ExS.ite (bc := false) hnotF (truthy_boolVal false) ExS.skip
    have htextLen : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 8 <
        18446744073709551616 := hbnd
    obtain ⟨r2, out2, hC2, hp2⟩ := write_colon_sep_call_dst
      (lc := lc.upd 5 (.int IntTy.i32 1)) (m := out1) (d := 6)
      (ab := .var 0) (ai := .var 4)
      (evVarAt (by simp [h0])) (evVarAt (by simp [h4])) hw1 ht1 hind htextLen
    have hTail : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩ keyColonTail
        (.ret (some r2)) ⟨(lc.upd 5 (.int IntTy.i32 1)).upd 6 r2, out2, false⟩ := by
      rw [keyColonTail]
      exact ExS.seq hIf (ExS.seq hC2 (ExS.ret (EvE.var (by simp))))
    refine ⟨_, _, r2, ExS.seq hC1 hTail, ?_⟩
    have heq : text ++ keyColonSuffix sblk so len ind =
        text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34] ++ colonSepBytes ind := by
      simp [keyColonSuffix, List.append_assoc]
    rcases hp2 with ⟨hr2, hbuf2⟩ | ⟨hr2, outT, hbT, rest, hrest⟩
    · exact Or.inl ⟨hr2, by rw [heq]; exact hbuf2⟩
    · exact Or.inr ⟨hr2, Or.inr (Or.inr ⟨outT, hbT, rest, by rw [heq]; exact hrest⟩)⟩
  · subst r1
    have hok5z : (lc.upd 5 (.int IntTy.i32 0)) 5 = some (.int IntTy.i32 0) := by simp
    have hnotT : EvE Gen.prog ⟨lc.upd 5 (.int IntTy.i32 0), out1, false⟩
        (.un .lnot IntTy.i32 (.var 5)) (boolVal true) :=
      EvE.un (evVarAt hok5z) (by rfl)
    have hIf : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 0), out1, false⟩ keyColonIfS
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 5 (.int IntTy.i32 0), out1, false⟩ := by
      rw [keyColonIfS]
      exact ExS.ite (bc := true) hnotT (truthy_boolVal true) (retI32Const 0)
    refine ⟨_, _, .int IntTy.i32 0, ExS.seq hC1 (ExS.seq_ret hIf), Or.inr ⟨rfl, ?_⟩⟩
    rcases hfb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Lifted statement-level contract for `.call (some d) 292 [buf, key, len, esc, ind]`. -/
theorem write_key_colon_call_dst {lc : Locals} {m : Mem}
    {b o sb so eb eo len ind d cap : Nat}
    {blk : Block} {ptr : Val} {sblk eblk text : Block} {a0 a1 a2 a3 a4 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr sb so))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr eb eo))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.int IntTy.i32 ind))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hsbEb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 8 <
      18446744073709551616)
    (hind : ind < 2147483648) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 292 [a0, a1, a2, a3, a4]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ keyColonSuffix sblk so len ind)) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         (∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))) ∨
         ∃ outText, BufferHolds out b o outText ∧
           ∃ rest, text ++ keyColonSuffix sblk so len ind = outText ++ rest))) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3, a4]
      [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo, .int IntTy.i32 ind] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hf : Gen.prog 292 = some Gen.tg3json__write_key_colon := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_key_colon_correct
    (lc := frameLocals [0, 1, 2, 3, 4]
      [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo, .int IntTy.i32 ind])
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hw ht hlen hso hms hme heo heb hsb hsbEb hebm hsbm hxe hxs hbnd hind
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 292)
    (fn := Gen.tg3json__write_key_colon) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs

