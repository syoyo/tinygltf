import GlTF.C.Proofs.T7Quote

/-!
# T7: JSON string token writer

`tg3json__write_string_token` (function id 289, extracted from the
`TG3JSON_STRING` case and the object member key emission of
`tg3json__stringify_value_ex`) delegates to `tg3json__stringify_quoted`,
quoting and escaping the `len` raw bytes at `s` with `escbuf` as scratch.

`write_string_token_correct` proves the body contract and
`write_string_token_call_dst` lifts it to `.call (some d) 289 [buf, s, len, esc]`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Functional correctness of `tg3json__write_string_token` (id 289). -/
theorem write_string_token_correct {lc : Locals} {m : Mem} {b o sb so eb eo len cap : Nat}
    {blk : Block} {ptr : Val} {sblk eblk text : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr sb so))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.ptr eb eo))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hsbEb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
      18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_string_token.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34])) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         ∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))))) := by
  obtain ⟨r, out, hcall, hpost⟩ := stringify_quoted_call_dst (d := 4)
    (a0 := .var 0) (a1 := .var 1) (a2 := .var 2) (a3 := .var 3)
    (evVarAt h0) (evVarAt h1) (evVarAt h2) (evVarAt h3)
    hw ht hlen hso hms hme heo heb hsb hsbEb hebm hsbm hxe hxs hbnd
  refine ⟨lc.upd 4 r, out, r, ?_, hpost⟩
  exact ExS.seq hcall (ExS.ret (EvE.var (by simp)))

/-- Lifted statement-level contract for `.call (some d) 289 [buf, s, len, esc]`. -/
theorem write_string_token_call_dst {lc : Locals} {m : Mem} {b o sb so eb eo len d cap : Nat}
    {blk : Block} {ptr : Val} {sblk eblk text : Block} {a0 a1 a2 a3 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr sb so))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr eb eo))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hsbEb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
      18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 289 [a0, a1, a2, a3]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34])) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         ∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))))) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3]
      [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  have hf : Gen.prog 289 = some Gen.tg3json__write_string_token := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_string_token_correct
    (lc := frameLocals [0, 1, 2, 3] [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo])
    (by rfl) (by rfl) (by rfl) (by rfl) hw ht hlen hso hms hme heo heb hsb hsbEb hebm hsbm hxe hxs hbnd
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 289)
    (fn := Gen.tg3json__write_string_token) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
