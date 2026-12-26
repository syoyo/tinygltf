import GlTF.C.Proofs.T7RealToken

/-!
# T7: NUL-terminated real token writer

`tg3json__write_real_token_at` (function id 291, extracted from the
`TG3JSON_REAL` case of `tg3json__stringify_value_ex`) stores `'\0'` at
`numbuf[n]` (where `n` is the length given by `dtoa_c`'s end pointer)
and delegates to `tg3json__write_real_token` (id 285).

`write_real_token_at_correct` proves the body contract and
`write_real_token_at_call_dst` lifts it to `.call (some d) 291 [buf, numbuf, n]`.
The `numbuf` block receives the NUL byte at `so + n` in both success and
failure outcomes; the writer buffer is unchanged on failure.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem writerBuffer_upd_other {m : Mem} {b o sb cap : Nat}
    {blk src' text : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hsb : sb ≠ b) (hsdb : ∀ (d : Nat), ptr = .ptr d 0 → sb ≠ d) :
    WriterBuffer (m.upd sb src') b o blk ptr text.length cap ∧
      BufferText (m.upd sb src') ptr text := by
  constructor
  · refine ⟨?_, hw.nonmeta, hw.size, hw.parser, hw.data, hw.length,
      hw.capacity, hw.bound, hw.fits, ?_⟩
    · simpa [Mem.upd, hsb.symm] using hw.live
    · rcases hw.storage with ⟨hnull, hc0⟩ | ⟨db, bytes, hptr, hdbLt, hmDb, hcap, hbDb, hmetaDb⟩
      · exact Or.inl ⟨hnull, hc0⟩
      · refine Or.inr ⟨db, bytes, hptr, hdbLt, ?_, hcap, hbDb, hmetaDb⟩
        have hne : db ≠ sb := (hsdb db hptr).symm
        simpa [Mem.upd, hne] using hmDb
  · rcases ht with ⟨hnull, hte⟩ | ⟨d, bytes, hptr, hmDb, htake⟩
    · exact Or.inl ⟨hnull, hte⟩
    · refine Or.inr ⟨d, bytes, hptr, ?_, htake⟩
      have hne : d ≠ sb := (hsdb d hptr).symm
      simpa [Mem.upd, hne] using hmDb

private theorem byteAtNat_eq_get {src : Block} {i : Nat} (hi : i < src.length) :
    byteAtNat src i = (src[i]'hi).toNat := by
  simp [byteAtNat, List.getElem?_eq_getElem hi]

private theorem splice_at_byte {src : Block} {pos : Nat} {b : UInt8}
    (hroom : pos + 1 ≤ src.length) : (splice src pos [b])[pos]? = some b := by
  rw [splice_getElem? src pos [b] (by simp; omega) pos]
  simp

private theorem splice_before_byte {src : Block} {pos : Nat} {b : UInt8}
    (hroom : pos + 1 ≤ src.length) {k : Nat} (hk : k < pos) :
    (splice src pos [b])[k]? = src[k]? := by
  rw [splice_getElem? src pos [b] (by simp; omega) k]
  simp [hk]

private theorem splice_get_at {src : Block} {pos : Nat} {b : UInt8}
    (hroom : pos + 1 ≤ src.length) :
    (splice src pos [b])[pos]'(by rw [splice_length src pos [b] (by simp; omega)]; omega) = b := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem]
  exact splice_at_byte hroom

private theorem splice_get_before {src : Block} {pos : Nat} {b : UInt8}
    (hroom : pos + 1 ≤ src.length) {k : Nat} (hk : k < pos) (hk' : k < src.length) :
    (splice src pos [b])[k]'(by rw [splice_length src pos [b] (by simp; omega)]; omega) = src[k]'hk' := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  exact splice_before_byte hroom hk

/-- Suffix written after replacing `numbuf[so + n]` with NUL is unchanged. -/
private theorem realTokSuffix_splice_nul {src : Block} {so n : Nat}
    (hnpos : 0 < n) (hroomN : so + n < src.length)
    (hno : ∀ (k : Nat) (hk : k < n), byteAtNat src (so + k) ≠ 0)
    (hn1 : n = 1 → byteAtNat src so ≠ 45) :
    realTokSuffix (splice src (so + n) [0]) so n = realTokSuffix src so n := by
  have hroom : so + n + 1 ≤ src.length := by omega
  have hlen := splice_length src (so + n) [0] (by simp; omega)
  have hso0 : byteAtNat (splice src (so + n) [0]) so = byteAtNat src so := by
    rw [byteAtNat_eq_get (by rw [hlen]; omega), byteAtNat_eq_get (show so < src.length by omega)]
    exact congrArg UInt8.toNat (splice_get_before hroom (show so < so + n by omega) (show so < src.length by omega))
  have hb1 : realTokenByte (byteAtNat (splice src (so + n) [0]) so)
      (byteAtNat (splice src (so + n) [0]) (so + 1)) =
      realTokenByte (byteAtNat src so) (byteAtNat src (so + 1)) := by
    simp only [realTokenByte, hso0]
    by_cases h45 : byteAtNat src so = 45
    · simp only [h45, ite_true]
      have hn2 : 2 ≤ n := by
        by_cases h1eq : n = 1
        · subst h1eq
          exact absurd h45 (hn1 rfl)
        · omega
      have hb1' : byteAtNat (splice src (so + n) [0]) (so + 1) = byteAtNat src (so + 1) := by
        rw [byteAtNat_eq_get (by rw [hlen]; omega), byteAtNat_eq_get (show so + 1 < src.length by omega)]
        exact congrArg UInt8.toNat (splice_get_before hroom (show so + 1 < so + n by omega) (show so + 1 < src.length by omega))
      rw [hb1']
    · simp only [h45, ite_false]
  have hbytes : ((splice src (so + n) [0]).drop so).take n = (src.drop so).take n := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hidx : i < n := by
        simp only [List.length_take, List.length_drop, hlen] at hi1
        omega
      have hlt : so + i < so + n := by omega
      have hget := splice_get_before (b := 0) hroom hlt (show so + i < src.length by omega)
      simp only [List.getElem_take, List.getElem_drop]
      exact hget
  simp only [realTokSuffix, hb1, hbytes]

private def nulStoreS : Stmt :=
  .store (.int IntTy.i8) (.index (.var 1) (.var 2) 1)
    (.cast IntTy.i8 (.const (.int IntTy.i32 0)))

/-- Functional correctness of `tg3json__write_real_token_at` (id 291). -/
theorem write_real_token_at_correct {lc : Locals} {m : Mem} {b o sb so n cap : Nat}
    {src blk text : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr sb so))
    (h2 : lc 2 = some (.int IntTy.u64 n))
    (hms : m sb = some src) (hroom2 : so + 2 ≤ src.length)
    (hnpos : 0 < n) (hroomN : so + n < src.length)
    (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0)
    (hn1 : n = 1 → src[so]'(by omega) ≠ 45)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hsb : sb ≠ b) (hsbm : sb ≠ allocMetaBlockId) (hso : sb ∉ reserveOldIds ptr)
    (hsdb : ∀ (d : Nat), ptr = .ptr d 0 → sb ≠ d) (hLsb2 : 4096 ≠ sb)
    (hnText : text.length + n + 16 < 18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_real_token_at.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ realTokSuffix src so n)) ∨
       (r = .int IntTy.i32 0 ∧
         out = m.upd sb (splice src (so + n) [0]) ∧
         BufferHolds out b o text)) := by
  have hroom : so + n + 1 ≤ src.length := by omega
  let src' := splice src (so + n) [0]
  let m1 := m.upd sb src'
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 1) (.var 2) 1)
      (.ptr sb (so + n)) := by
    apply EvE.index (evVarAt h1) (evVarAt h2)
    simp [IntTy.u64, ptrAddN, hms, Nat.mul_one, show so + n ≤ src.length by omega]
  have hval : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
    EvE.cast (EvE.const _) (by rfl)
  have hstM : store m (.int IntTy.i8) (.ptr sb (so + n)) (.int IntTy.i8 0) = .ok m1 := by
    have h := store_int m sb (so + n) src hms IntTy.i8 0 (show so + n + 1 ≤ src.length by omega)
    have he : encodeLE IntTy.i8.bytes 0 = [0] := rfl
    rw [he] at h
    exact h
  have hStore : ExS Gen.prog ⟨lc, m, false⟩ nulStoreS .normal ⟨lc, m1, false⟩ :=
    ExS.store haddr hval (by rfl) hstM
  have hw1 : WriterBuffer m1 b o blk ptr text.length cap :=
    (writerBuffer_upd_other hw ht hsb hsdb).1
  have ht1 : BufferText m1 ptr text :=
    (writerBuffer_upd_other hw ht hsb hsdb).2
  have hms1 : m1 sb = some src' := by simp [m1, Mem.upd]
  have hlen1 : src'.length = src.length := splice_length src (so + n) [0] (by simp; omega)
  have hroom2_1 : so + 2 ≤ src'.length := by rw [hlen1]; exact hroom2
  have hroomN1 : so + n < src'.length := by rw [hlen1]; exact hroomN
  have hnul1 : src'[so + n]'hroomN1 = 0 := splice_get_at hroom
  have hno' : ∀ (k : Nat) (hk : k < n), byteAtNat src (so + k) ≠ 0 := by
    intro k hk
    rw [byteAtNat_eq_get (show so + k < src.length by omega)]
    exact fun hz => hno k hk (UInt8.toNat_inj.mp (by simpa using hz))
  have hn1' : n = 1 → byteAtNat src so ≠ 45 := by
    intro hnEq
    rw [byteAtNat_eq_get (show so < src.length by omega)]
    exact fun hz => hn1 hnEq (UInt8.toNat_inj.mp (by simpa using hz))
  have hno1 : ∀ (k : Nat) (hk : k < n), src'[so + k]'(by omega) ≠ 0 := by
    intro k hk
    have hget : src'[so + k]'(by omega) = src[so + k]'(by omega) :=
      splice_get_before hroom (show so + k < so + n by omega) (show so + k < src.length by omega)
    rw [hget]
    exact hno k hk
  have hlit1 : m1 4096 = some Gen.literals := by
    simpa [m1, Mem.upd, hLsb2] using hlit
  obtain ⟨r, out, hcall, hpost⟩ := write_real_token_call_dst (lc := lc) (m := m1) (d := 3)
    (ab := .var 0) (an := .var 1) (evVarAt h0) (evVarAt h1)
    hw1 ht1 hms1 hroom2_1 hnpos hroomN1 hnul1 hno1 hlit1 hLsb hLso hsb hsbm hso hnText
  have hRet : ExS Gen.prog ⟨lc.upd 3 r, out, false⟩ (.ret (some (.var 3)))
      (.ret (some r)) ⟨lc.upd 3 r, out, false⟩ :=
    ExS.ret (EvE.var (by simp))
  have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_real_token_at.body
      (.ret (some r)) ⟨lc.upd 3 r, out, false⟩ := by
    rw [show Gen.tg3json__write_real_token_at.body =
      .seq nulStoreS (.seq (.call (some 3) 285 [(.var 0), (.var 1)]) (.ret (some (.var 3)))) from rfl]
    exact ExS.seq hStore (ExS.seq hcall hRet)
  refine ⟨lc.upd 3 r, out, r, hBody, ?_⟩
  have hsuf : realTokSuffix src' so n = realTokSuffix src so n :=
    realTokSuffix_splice_nul hnpos hroomN hno' hn1'
  rcases hpost with ⟨hr1, hbuf⟩ | ⟨hr0, hout, hbuf⟩
  · exact Or.inl ⟨hr1, by rw [← hsuf]; exact hbuf⟩
  · exact Or.inr ⟨hr0, hout, hbuf⟩

/-- Lifted statement-level contract for `.call (some d) 291 [buf, numbuf, n]`. -/
theorem write_real_token_at_call_dst {lc : Locals} {m : Mem} {b o sb so n d cap : Nat}
    {src blk text : Block} {ptr : Val} {a0 a1 a2 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr sb so))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 n))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hms : m sb = some src) (hroom2 : so + 2 ≤ src.length)
    (hnpos : 0 < n) (hroomN : so + n < src.length)
    (hno : ∀ (k : Nat) (hk : k < n), src[so + k]'(by omega) ≠ 0)
    (hn1 : n = 1 → src[so]'(by omega) ≠ 45)
    (hlit : m 4096 = some Gen.literals)
    (hLsb : 4096 ≠ b) (hLso : 4096 ∉ reserveOldIds ptr)
    (hsb : sb ≠ b) (hsbm : sb ≠ allocMetaBlockId) (hso : sb ∉ reserveOldIds ptr)
    (hsdb : ∀ (d : Nat), ptr = .ptr d 0 → sb ≠ d) (hLsb2 : 4096 ≠ sb)
    (hnText : text.length + n + 16 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 291 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufferHolds out b o (text ++ realTokSuffix src so n)) ∨
       (r = .int IntTy.i32 0 ∧
         out = m.upd sb (splice src (so + n) [0]) ∧
         BufferHolds out b o text)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.ptr b o, .ptr sb so, .int IntTy.u64 n] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hf : Gen.prog 291 = some Gen.tg3json__write_real_token_at := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := write_real_token_at_correct
    (lc := frameLocals [0, 1, 2] [.ptr b o, .ptr sb so, .int IntTy.u64 n])
    hw ht (by rfl) (by rfl) (by rfl) hms hroom2 hnpos hroomN hno hn1 hlit hLsb hLso hsb hsbm hso hsdb hLsb2 hnText
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 291)
    (fn := Gen.tg3json__write_real_token_at) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
