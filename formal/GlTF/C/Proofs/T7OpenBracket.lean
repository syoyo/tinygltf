import GlTF.C.Proofs.T7Close

/-!
# T7: Container opening bracket writer

`tg3json__write_open_bracket` (function id 290, extracted from the `TG3JSON_ARRAY`
and `TG3JSON_OBJECT` cases of `tg3json__stringify_value_ex`) writes the opening
bracket byte `open_ch` (`[` or `{`) via `tg3json__buf_putc`.

`write_open_bracket_correct` proves the body contract and
`write_open_bracket_call_dst` lifts it to `.call (some d) 290 [buf, ch]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Functional correctness of `tg3json__write_open_bracket` (id 290). -/
theorem write_open_bracket_correct {lc : Locals} {m : Mem} {b o ch cap : Nat}
    {text blk : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i8 ch))
    (hc : ch < 256) (hn : text.length + 2 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_open_bracket.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [ch.toUInt8])) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, .var 1]
      [.ptr b o, .int IntTy.i8 ch] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b o, .int IntTy.i8 ch])
      (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 2) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hret : ExS Gen.prog ⟨lc.upd 2 r, out, false⟩ (.ret (some (.var 2)))
      (.ret (some r)) ⟨lc.upd 2 r, out, false⟩ :=
    ExS.ret (EvE.var (by simp))
  refine ⟨lc.upd 2 r, out, r, ExS.seq hcall hret, ?_⟩
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · subst hr0
    subst hout0
    exact Or.inr ⟨rfl, rfl, ⟨blk, ptr, cap, hw, ht⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    exact Or.inl ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩

/-- Lifted statement-level contract for `.call (some d) 290 [buf, ch]`. -/
theorem write_open_bracket_call_dst {lc : Locals} {m : Mem} {b o ch d cap : Nat}
    {text blk : Block} {ptr : Val} {ab ac : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ ac (.int IntTy.i8 ch))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hc : ch < 256) (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 290 [ab, ac]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ [ch.toUInt8])) ∨
       (r = .int IntTy.i32 0 ∧ out = m ∧ BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, ac] [.ptr b o, .int IntTy.i8 ch] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 290 = some Gen.tg3json__write_open_bracket := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_open_bracket_correct
    (lc := frameLocals [0, 1] [.ptr b o, .int IntTy.i8 ch])
    hw ht (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 290)
    (fn := Gen.tg3json__write_open_bracket) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
