import GlTF.C.Proofs.T7Itoa
import GlTF.C.Proofs.T7Quote

/-!
# T7: Signed integer token writer

`tg3json__write_int_token` (function id 286, extracted from the `TG3JSON_INT`
case of `tg3json__stringify_value_ex`) formats `value` into `numbuf` with
`tg3json__itoa` and appends the resulting `itoaBytes` token to the writer
buffer via `tg3json__buf_append`.

`write_int_token_correct` proves the body contract and
`write_int_token_call_dst` lifts it to `.call (some d) 286 [buf, val, numbuf]`.
On allocation failure inside `buf_append` the output buffer still holds
`text`, while `numbuf` holds the bytes written by `itoa`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem intAbsMag_le (u : Nat) (hu : u < 18446744073709551616) :
    (-(IntTy.toInt IntTy.i64 u)).toNat ≤ 9223372036854775808 := by
  by_cases h : u < 9223372036854775808
  · have h1 : IntTy.toInt IntTy.i64 u = (u : Int) := by
      simp [IntTy.toInt, IntTy.i64, IntTy.modulus, show ¬ (9223372036854775808 ≤ u) by omega]
    rw [h1]
    omega
  · have h1 : IntTy.toInt IntTy.i64 u = (u : Int) - 18446744073709551616 := by
      simp [IntTy.toInt, IntTy.i64, IntTy.modulus, show (9223372036854775808 ≤ u) by omega]
    rw [h1]
    omega

private theorem decDigits_len_bounds (v : Nat) (hv : v ≤ 9223372036854775808) :
    0 < (decDigits v).length ∧ (decDigits v).length ≤ 20 := by
  by_cases h0 : v = 0
  · subst h0
    rw [decDigits_zero]
    simp
  · have hpos : v > 0 := by omega
    have hrev := lsdDigits_reverse_eq v hpos
    have hl : (decDigits v).length = (lsdDigits v).length := by
      rw [← hrev]; exact List.length_reverse
    rw [hl]
    constructor
    · rw [lsdDigits]
      simp [h0]
    · exact lsdDigits_length_le_20 v hv

private theorem itoaBytes_len_bounds (u : Nat) (hu : u < 18446744073709551616) :
    0 < (itoaBytes u).length ∧ (itoaBytes u).length ≤ 21 := by
  have hmag := intAbsMag_le u hu
  unfold itoaBytes
  split
  · have hb := decDigits_len_bounds u (by omega)
    omega
  · have hb := decDigits_len_bounds _ hmag
    simp only [List.length_cons]
    omega

private theorem splice_drop_take_le (blk bs : Block) (oo n : Nat)
    (h1 : oo ≤ blk.length) (hn : n ≤ bs.length) :
    ((splice blk oo bs).drop oo).take n = bs.take n := by
  simp only [splice]
  have hl : (blk.take oo).length = oo := by rw [List.length_take]; omega
  have hdrop := @List.drop_left UInt8 (blk.take oo) (bs ++ blk.drop (oo + bs.length))
  rw [hl] at hdrop
  rw [List.append_assoc, hdrop]
  exact List.take_append_of_le_length (by simpa using hn)

private theorem writerBuffer_upd_other {m : Mem} {b o len cap eb : Nat} {blk : Block}
    {ptr : Val} (hw : WriterBuffer m b o blk ptr len cap) (heb : eb ≠ b)
    (hxo : eb ∉ reserveOldIds ptr) (eb' : Block) :
    WriterBuffer (m.upd eb eb') b o blk ptr len cap := by
  refine ⟨by simpa [Mem.upd, heb, Ne.symm heb] using hw.live, hw.nonmeta, hw.size, hw.parser,
    hw.data, hw.length, hw.capacity, hw.bound, hw.fits, ?_⟩
  rcases hw.storage with ⟨hn, hc⟩ | ⟨db, bytes, hp, hdb, hmdb, hcap, hbd, hmeta⟩
  · exact Or.inl ⟨hn, hc⟩
  · right
    have hde : db ≠ eb := by
      intro heq
      apply hxo
      simp [hp, heq, reserveOldIds]
    exact ⟨db, bytes, hp, hdb, by simpa [Mem.upd, hde] using hmdb, hcap, hbd, hmeta⟩

private theorem bufferText_upd_other {m : Mem} {ptr : Val} {text : Block}
    {eb : Block} {ebId : Nat} (ht : BufferText m ptr text)
    (hxo : ebId ∉ reserveOldIds ptr) : BufferText (m.upd ebId eb) ptr text := by
  rcases ht with ⟨hn, rfl⟩ | ⟨d, bytes, hp, hmd, htk⟩
  · exact Or.inl ⟨hn, rfl⟩
  · right
    have hde : d ≠ ebId := by
      intro heq
      apply hxo
      simp [hp, heq, reserveOldIds]
    exact ⟨d, bytes, hp, by simpa [Mem.upd, hde] using hmd, htk⟩

private def writeIntTailS : Stmt :=
  .seq (.call (some 4) 256 [(.var 0), (.var 2), (.var 3)]) (.ret (some (.var 4)))

private theorem bodyEq : Gen.tg3json__write_int_token.body =
    .seq (.call (some 3) 272 [(.var 1), (.var 2)]) writeIntTailS := rfl

/-- Functional correctness of `tg3json__write_int_token` (id 286). -/
theorem write_int_token_correct {lc : Locals} {m : Mem} {b o ob oo u : Nat}
    {text blk : Block} {ptr : Val} {cap : Nat}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i64 u))
    (h2 : lc 2 = some (.ptr ob oo)) (hu : u < 18446744073709551616)
    (hmb : m ob = some blk) (hroom : oo + 22 ≤ blk.length)
    (hobB : ob ≠ b) (hobM : ob ≠ allocMetaBlockId)
    (hobR : ob ∉ reserveOldIds ptr)
    (hnText : text.length + 64 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_int_token.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ itoaBytes u)) ∨
       (r = .int IntTy.i32 0 ∧
        out = m.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) ∧
        BufferHolds out b o text)) := by
  rw [bodyEq]
  have hlenB := itoaBytes_len_bounds u hu
  obtain ⟨m1, hCall272, hm1⟩ := itoa_call_dst (d := 3) (a0 := .var 1) (a1 := .var 2)
    (evVarAt h1) (evVarAt h2) hu hroom hmb
  let lc1 := lc.upd 3 (.int IntTy.u64 (itoaBytes u).length)
  let bs : Block := itoaBytes u ++ [(0 : UInt8)]
  have hbsLen : bs.length = (itoaBytes u).length + 1 := by simp [bs]
  have hblkRoom : oo + bs.length ≤ blk.length := by omega
  have hbsLenSplice : (splice blk oo bs).length = blk.length :=
    splice_length blk oo bs hblkRoom
  have hk0 : lc1 0 = some (.ptr b o) := by simp [lc1, h0]
  have hk2 : lc1 2 = some (.ptr ob oo) := by simp [lc1, h2]
  have hk3 : lc1 3 = some (.int IntTy.u64 (itoaBytes u).length) := by simp [lc1]
  have hw1 : WriterBuffer m1 b o blk ptr text.length cap := by
    rw [hm1]
    exact writerBuffer_upd_other hw hobB hobR _
  have ht1 : BufferText m1 ptr text := by
    rw [hm1]
    exact bufferText_upd_other ht hobR
  have hsrc1 : m1 ob = some (splice blk oo bs) := by
    rw [hm1]
    exact Mem.upd_same _ _ _
  have hargs : EvArgs Gen.prog ⟨lc1, m1, false⟩ [.var 0, .var 2, .var 3]
      [.ptr b o, .ptr ob oo, .int IntTy.u64 (itoaBytes u).length] :=
    EvArgs.cons (evVarAt hk0) (EvArgs.cons (evVarAt hk2) (EvArgs.cons (evVarAt hk3) EvArgs.nil))
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_append_correct hw1 (frameLocals Gen.tg3json__buf_append.params
      [.ptr b o, .ptr ob oo, .int IntTy.u64 (itoaBytes u).length])
      (by rfl) (by rfl) (by rfl) (by omega) hsrc1 hobB hobM hobR
      (by rw [hbsLenSplice]; omega) (by omega)
  have hcall256 := ExS.call_dst (p := Gen.prog) (s := ⟨lc1, m1, false⟩) (d := 4) (f := 256)
    (fn := Gen.tg3json__buf_append) hargs rfl rfl hexs
  have hTail : ExS Gen.prog ⟨lc1, m1, false⟩ writeIntTailS (.ret (some r))
      ⟨lc1.upd 4 r, out, false⟩ := by
    rw [writeIntTailS]
    exact ExS.seq hcall256 (ExS.ret (EvE.var (by simp)))
  have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_int_token.body
      (.ret (some r)) ⟨lc1.upd 4 r, out, false⟩ :=
    ExS.seq hCall272 hTail
  have hslice : ((splice blk oo bs).drop oo).take (itoaBytes u).length = itoaBytes u := by
    have hd := splice_drop_take_le blk bs oo (itoaBytes u).length (by omega) (by omega)
    rw [hd]
    exact List.take_left
  refine ⟨lc1.upd 4 r, out, r, hBody, ?_⟩
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · subst hr0
    subst hout0
    refine Or.inr ⟨rfl, ?_, ⟨blk, ptr, cap, hw1, ht1⟩⟩
    rw [hm1]
  · subst r
    obtain ⟨t, d, nc, bs', hw', ht', _, _⟩ := hpc.success hw1 ht1
    rw [hslice] at hw' ht'
    exact Or.inl ⟨rfl, t, .ptr d 0, nc, hw', ht'⟩

/-- Lifted statement-level contract for `.call (some d) 286 [buf, val, numbuf]`. -/
theorem write_int_token_call_dst {lc : Locals} {m : Mem} {b o ob oo u d : Nat}
    {text blk : Block} {ptr : Val} {cap : Nat} {ab av an : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ av (.int IntTy.i64 u))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ an (.ptr ob oo))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hu : u < 18446744073709551616)
    (hmb : m ob = some blk) (hroom : oo + 22 ≤ blk.length)
    (hobB : ob ≠ b) (hobM : ob ≠ allocMetaBlockId)
    (hobR : ob ∉ reserveOldIds ptr)
    (hnText : text.length + 64 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 286 [ab, av, an]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ itoaBytes u)) ∨
       (r = .int IntTy.i32 0 ∧
        out = m.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) ∧
        BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, av, an]
      [.ptr b o, .int IntTy.i64 u, .ptr ob oo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hf : Gen.prog 286 = some Gen.tg3json__write_int_token := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_int_token_correct
    (lc := frameLocals [0, 1, 2] [.ptr b o, .int IntTy.i64 u, .ptr ob oo])
    hw ht (by rfl) (by rfl) (by rfl) hu hmb hroom hobB hobM hobR hnText
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 286)
    (fn := Gen.tg3json__write_int_token) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
