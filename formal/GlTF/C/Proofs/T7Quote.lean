import GlTF.C.Proofs.T7Indent
import GlTF.C.Proofs.T7Escape

/-!
# T7: JSON quoted string writer (`tg3json__stringify_quoted`)

`tg3json__stringify_quoted` (function id 281) writes an opening double quote
(`34`), the JSON-escaped bytes of `ptr[0..len)` (using the 6-byte scratch
buffer `esc` and `tg3json__json_escape_byte`, id 277, plus `buf_append`,
id 256, or `buf_putc`, id 257), and a closing double quote. It returns 1 on
full success and 0 on the first allocation failure. In `tinygltf_json_c.h`
it was extracted verbatim from the `TG3JSON_STRING` case of
`tg3json__stringify_value_ex` (byte-identical behavior); `esc` is passed in
as a parameter and buffer calls are assigned to `ok` before testing so that
`c2lean.py` accepts them.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Escaped representation of one byte `c` in a quoted JSON string. -/
def quoteByte (c : Nat) : List UInt8 :=
  if escBytes c = [] then [c.toUInt8] else escBytes c

/-- Escaped representation of a byte sequence in a quoted JSON string. -/
def quoteBytes (xs : List UInt8) : List UInt8 :=
  xs.flatMap (fun b => quoteByte b.toNat)

private theorem escBytes_len_le (c : Nat) (hc : c < 256) : (escBytes c).length ≤ 6 := by
  unfold escBytes
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  · simp

private theorem escBytes_len_lt64 (c : Nat) (hc : c < 256) :
    (escBytes c).length < 18446744073709551616 := by
  have := escBytes_len_le c hc
  omega

private theorem quoteByte_len_le (c : Nat) (hc : c < 256) :
    (quoteByte c).length ≤ 6 := by
  unfold quoteByte
  split
  · simp
  · exact escBytes_len_le c hc

private theorem splice_slice_eq (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) :
    ((splice blk o bs).drop o).take bs.length = bs := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_drop, splice_getElem? _ _ _ h]
  by_cases hj : j < bs.length
  · rw [if_pos hj, if_neg (by omega), if_pos (by omega)]
    rw [show o + j - o = j by omega]
  · rw [if_neg hj]
    exact (List.getElem?_eq_none_iff.mpr (by omega)).symm

private theorem byteIdxU64 {lc : Locals} {m : Mem} {ob oo k : Nat} {blk : Block}
    (h0 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hk : oo + k < blk.length)
    (idxE : Expr) (hidx : EvE Gen.prog ⟨lc, m, false⟩ idxE (.int IntTy.u64 k))
    (hkN : k < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 1) idxE 1) (.ptr ob (oo + k)) := by
  refine EvE.index (EvE.var h0) hidx ?_
  show ptrAddN m (.ptr ob oo) (k * 1) = .ok (.ptr ob (oo + k))
  simp only [ptrAddN, hm, Nat.mul_one, if_pos (by omega : oo + k ≤ blk.length)]

private theorem evalCast_u8_of_u64byte (cv : Nat) (hcv : cv < 256) :
    evalCast IntTy.u8 (.int IntTy.i8 cv) = .ok (.int IntTy.u8 cv) := by
  simp [evalCast, IntTy.toInt, IntTy.i8, IntTy.u8, IntTy.modulus, IntTy.wrap]
  omega

private theorem evalCast_i8_of_u8byte (cv : Nat) (hcv : cv < 256) :
    evalCast IntTy.i8 (.int IntTy.u8 cv) = .ok (.int IntTy.i8 cv) := by
  simp [evalCast, IntTy.toInt, IntTy.i8, IntTy.u8, IntTy.modulus, IntTy.wrap]
  omega

private theorem dataPtr_eq {m : Mem} {b o len cap len' cap' : Nat} {blk t : Block} {p q : Val}
    (h : WriterBuffer m b o blk p len cap) (h' : WriterBuffer m b o t q len' cap') : p = q := by
  have heq : blk = t := Option.some.inj (h.live.symm.trans h'.live)
  subst t
  have hp : ptrPack p = ptrPack q := World.Fld.inj h.data h'.data
  rcases h.storage with ⟨hnull, _⟩ | ⟨db, _, hdb, _, _, _, _, _⟩
  · rw [hnull] at hp
    rcases h'.storage with ⟨hnull', _⟩ | ⟨db', _, hdb', _, _, _, _, _⟩
    · rw [hnull, hnull']
    · rw [hdb'] at hp; simp only [ptrPack] at hp; omega
  · rw [hdb] at hp
    rcases h'.storage with ⟨hnull', _⟩ | ⟨db', _, hdb', _, _, _, _, _⟩
    · rw [hnull'] at hp; simp only [ptrPack] at hp; omega
    · rw [hdb'] at hp
      have hdd : db = db' := (ptrPack_inj (by decide) (by decide) hp).1
      rw [hdb, hdb', hdd]

private theorem wb_struct_ne_data {m : Mem} {b o len cap d : Nat} {blk : Block}
    (h : WriterBuffer m b o blk (.ptr d 0) len cap) : b ≠ d := by
  rcases h.storage with ⟨hnull, _⟩ | ⟨db, bytes, heq, _, _, _, hbd, _⟩
  · simp at hnull
  · have hdeq : d = db := (by simpa using heq : (d : Nat) = db)
    subst d
    exact hbd

private theorem ext_block_of_post {m out : Mem} {b o len cap x len' cap' : Nat}
    {blk xs src t' : Block} {ptr ptr' r : Val}
    (post : AppendPost m out b o len cap ptr xs r)
    (hW : WriterBuffer m b o blk ptr len cap)
    (hwOut : WriterBuffer out b o t' ptr' len' cap')
    (hx : m x = some src) (hxb : x ≠ b) (hxm : x ≠ allocMetaBlockId)
    (hxo : x ∉ reserveOldIds ptr) :
    out x = some src ∧ x ∉ reserveOldIds ptr' := by
  have hkeep := post.frame hW hx hxb hxm hxo
  refine ⟨hkeep, ?_⟩
  rcases post with ⟨rfl, hout, _⟩ | ⟨rfl, mid, t, d, bytes, nc, hw, hm, hs, hg, houtEq⟩
  · rw [hout] at hwOut
    have he : ptr = ptr' := dataPtr_eq hW hwOut
    rw [← he]
    exact hxo
  · have hd : d ≠ x := by
      rcases hg with ⟨hmeq, hp, _⟩ | ⟨hlt, hpost⟩
      · rw [hp] at hxo
        simp [reserveOldIds] at hxo
        exact Ne.symm hxo
      obtain ⟨nb, t2, _, hb2, hfresh, _, _, _⟩ := hW.grown hlt hw.bound hpost
      have he := hb2.live
      rw [hw.live] at he
      cases he
      have hdn := (ptrPack_inj (by decide) (by decide) (World.Fld.inj hw.data hb2.data)).1
      subst nb
      intro hxd
      rw [← hxd] at hx
      rw [hx] at hfresh
      contradiction
    have hbd : b ≠ d := wb_struct_ne_data hw
    have hbval : out b = some (splice t (o+16) (encodeLE 8 (len + xs.length))) := by
      rw [houtEq]
      simp [bufResult, Mem.upd, hbd, Ne.symm hbd]
    have hbeq : t' = splice t (o+16) (encodeLE 8 (len + xs.length)) :=
      Option.some.inj (hwOut.live.symm.trans hbval)
    rw [hbeq] at hwOut
    have hdFld : Fld (splice t (o+16) (encodeLE 8 (len + xs.length))) (o+8) (ptrPack (.ptr d 0)) :=
      Fld.splice_other (o := o + 16) hw.data (by have := hw.size; rw [encodeLE_length]; omega) (.inl (by omega))
    have hp' : ptrPack ptr' = ptrPack (.ptr d 0) := World.Fld.inj hwOut.data hdFld
    have hpeq : ptr' = .ptr d 0 := by
      cases ptr' with
      | ptr db doff =>
        have hdo : doff = 0 := by
          rcases hwOut.storage with ⟨hn, _⟩ | ⟨_, _, heq, _, _, _, _, _⟩
          · simp at hn
          · simp_all
        subst doff
        have hp2 : ptrPack (.ptr db 0) = ptrPack (.ptr d 0) := hp'
        have hdd : db = d := (ptrPack_inj (by decide) (by decide) hp2).1
        rw [hdd]
      | _ => simp only [ptrPack] at hp'; omega
    rw [hpeq]
    simp only [reserveOldIds, List.mem_singleton]
    exact Ne.symm hd


private def QInv (m : Mem) (b o eb eo sb : Nat) (eblk sblk text : Block) : Prop :=
  ∃ blk ptr cap, WriterBuffer m b o blk ptr text.length cap ∧
    BufferText m ptr text ∧ m eb = some eblk ∧ eo + 6 ≤ eblk.length ∧
    m sb = some sblk ∧ eb ∉ reserveOldIds ptr ∧ sb ∉ reserveOldIds ptr

private theorem QInv.holds {m : Mem} {b o eb eo sb : Nat} {eblk sblk text : Block}
    (h : QInv m b o eb eo sb eblk sblk text) : BufferHolds m b o text := by
  obtain ⟨blk, ptr, cap, hw, ht, _⟩ := h
  exact ⟨blk, ptr, cap, hw, ht⟩

private theorem WriterBuffer.upd_eb {m : Mem} {b o len cap eb : Nat} {blk : Block} {ptr : Val}
    (hw : WriterBuffer m b o blk ptr len cap) (heb : eb ≠ b)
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

private theorem BufferText.upd_eb {m : Mem} {ptr : Val} {text eb : Block} {ebId : Nat}
    (ht : BufferText m ptr text) (hxo : ebId ∉ reserveOldIds ptr) :
    BufferText (m.upd ebId eb) ptr text := by
  rcases ht with ⟨hn, rfl⟩ | ⟨d, bytes, hp, hmd, htk⟩
  · exact Or.inl ⟨hn, rfl⟩
  · right
    have hde : d ≠ ebId := by
      intro heq
      apply hxo
      simp [hp, heq, reserveOldIds]
    exact ⟨d, bytes, hp, by simpa [Mem.upd, hde] using hmd, htk⟩

private theorem QInv.upd_esc {m : Mem} {b o eb eo sb : Nat} {eblk sblk text : Block}
    (h : QInv m b o eb eo sb eblk sblk text) (heb : eb ≠ b) (hsb : sb ≠ eb)
    (cs : Block) (hcs : eo + 6 ≤ cs.length) :
    QInv (m.upd eb cs) b o eb eo sb cs sblk text := by
  obtain ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩ := h
  refine ⟨blk, ptr, cap, hw.upd_eb heb hxe cs, ht.upd_eb hxe, by simp [Mem.upd],
    hcs, ?_, hxe, hxs⟩
  simpa [Mem.upd, hsb] using hms

private theorem QInv.putc_call {m : Mem} {b o eb eo sb cv : Nat}
    {eblk sblk text : Block} {lc : Locals} {ce : Expr}
    (h : QInv m b o eb eo sb eblk sblk text)
    (h0 : lc 0 = some (.ptr b o))
    (heb : eb ≠ b) (hsb : sb ≠ b) (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hcv : cv < 256) (hn : text.length + 2 < 18446744073709551616)
    (hce : EvE Gen.prog ⟨lc, m, false⟩ ce (.int IntTy.i8 cv)) :
    ∃ r out, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 7) 257 [.var 0, ce]) .normal
      ⟨lc.upd 7 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ QInv out b o eb eo sb eblk sblk (text ++ [cv.toUInt8]))) := by
  obtain ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩ := h
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, ce] [.ptr b o, .int IntTy.i8 cv] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons hce EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b o, .int IntTy.i8 cv])
      (by rfl) (by rfl) hcv hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 7) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    obtain ⟨hme', hxe'⟩ := ext_block_of_post hpc hw hw' hme heb hebm hxe
    obtain ⟨hms', hxs'⟩ := ext_block_of_post hpc hw hw' hms hsb hsbm hxs
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl,
      t, .ptr d 0, nc, hw', ht', hme', heo, hms', hxe', hxs'⟩⟩

private theorem escape_call {m : Mem} {eb eo cv : Nat} {eblk : Block} {lc : Locals}
    (h3 : lc 3 = some (.ptr eb eo)) (h6 : lc 6 = some (.int IntTy.u8 cv)) (hcv : cv < 256)
    (hm : m eb = some eblk) (hroom : eo + 6 ≤ eblk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some 5) 277 [.var 3, .var 6]) .normal
      ⟨lc.upd 5 (.int IntTy.u64 (escBytes cv).length), m', false⟩ ∧
      m' = m.upd eb (splice eblk eo (escBytes cv)) :=
  json_escape_byte_call_dst (evVarAt h3) (evVarAt h6) hcv hm hroom

private theorem QInv.append_esc_call {m : Mem} {b o eb eo sb cv : Nat}
    {esrc sblk text : Block} {lc : Locals}
    (h : QInv m b o eb eo sb esrc sblk text)
    (h0 : lc 0 = some (.ptr b o)) (h3 : lc 3 = some (.ptr eb eo))
    (h5 : lc 5 = some (.int IntTy.u64 (escBytes cv).length))
    (heb : eb ≠ b) (hsb : sb ≠ b) (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hcv : cv < 256) (hne : escBytes cv ≠ [])
    (hesrc : ((esrc.drop eo).take (escBytes cv).length) = escBytes cv)
    (hsize : eo + (escBytes cv).length ≤ esrc.length)
    (hn : text.length + (escBytes cv).length + 1 < 18446744073709551616) :
    ∃ r out, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 7) 256 [.var 0, .var 3, .var 5]) .normal
      ⟨lc.upd 7 r, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ QInv out b o eb eo sb esrc sblk (text ++ escBytes cv))) := by
  obtain ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩ := h
  have hnz : (escBytes cv).length ≠ 0 := by
    intro hz
    apply hne
    exact List.eq_nil_of_length_eq_zero hz
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, .var 3, .var 5]
      [.ptr b o, .ptr eb eo, .int IntTy.u64 (escBytes cv).length] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h3) (EvArgs.cons (evVarAt h5) EvArgs.nil))
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_append_correct hw (frameLocals Gen.tg3json__buf_append.params
      [.ptr b o, .ptr eb eo, .int IntTy.u64 (escBytes cv).length]) (by rfl) (by rfl) (by rfl)
      hnz hme heb hebm hxe hsize hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 7) (f := 256)
    (fn := Gen.tg3json__buf_append) hargs rfl rfl hexs
  rw [hesrc] at hpost
  have hpc := hpost
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · exact ⟨r, out, hcall, Or.inl ⟨hr0, hout0⟩⟩
  · subst r
    obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := hpc.success hw ht
    obtain ⟨hme', hxe'⟩ := ext_block_of_post hpc hw hw' hme heb hebm hxe
    obtain ⟨hms', hxs'⟩ := ext_block_of_post hpc hw hw' hms hsb hsbm hxs
    exact ⟨.int IntTy.i32 1, out, hcall, Or.inr ⟨rfl,
      t, .ptr d 0, nc, hw', ht', hme', heo, hms', hxe', hxs'⟩⟩

private theorem take_one_drop (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_singleton]
  by_cases hj : j = 0
  · subst hj
    simp [List.getElem?_eq_getElem h]
  · simp [hj]

private theorem quoteBytes_take_succ (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    quoteBytes (xs.take (i + 1)) = quoteBytes (xs.take i) ++ quoteByte (xs[i]).toNat := by
  unfold quoteBytes
  rw [List.take_add, take_one_drop xs i h, List.flatMap_append]
  simp

private theorem quoteBytes_take_add (xs : List UInt8) (i k : Nat) :
    quoteBytes (xs.take (i + k)) = quoteBytes (xs.take i) ++ quoteBytes ((xs.drop i).take k) := by
  unfold quoteBytes
  rw [List.take_add, List.flatMap_append]

private theorem quoteBytes_take_len_le (xs : List UInt8) {i len : Nat} (h : i ≤ len) :
    (quoteBytes (xs.take i)).length ≤ (quoteBytes (xs.take len)).length := by
  have e : len = i + (len - i) := by omega
  rw [e, quoteBytes_take_add]
  simp

private theorem step_cast_add_u64 {lc : Locals} {m : Mem} {i : Nat}
    (h4 : lc 4 = some (.int IntTy.u64 i)) (hi1 : i + 1 < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.bin .add (some IntTy.u64)
        (.cast IntTy.u64 (.var 4)) (.const (.int IntTy.u64 1))))
      (.int IntTy.u64 (i + 1)) := by
  have hi : i < 18446744073709551616 := by omega
  have c1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.var 4)) (.int IntTy.u64 i) :=
    EvE.cast (evVarAt h4) (evalCast_u64_u64_lt i hi)
  have add1 : evalBin .add (some IntTy.u64) (.int IntTy.u64 i) (.int IntTy.u64 1) =
      .ok (.int IntTy.u64 (i + 1)) :=
    evalBinAddU64NZ i 1 hi (by decide) (by omega)
  have b1 := EvE.bin c1 (EvE.const _) add1
  exact EvE.cast b1 (evalCast_u64_u64_lt (i + 1) (by omega))

private theorem quote_loop_at
    (len : Nat) (hlen : len < 18446744073709551616)
    (b o sb so eb eo : Nat) (sblk base : Block)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hebsb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hso : so + len ≤ sblk.length)
    (hbnd : (base ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
      18446744073709551616) :
    ∀ k i, i + k = len →
    ∀ (m : Mem) (lc : Locals) (eblk : Block),
      lc 0 = some (.ptr b o) → lc 1 = some (.ptr sb so) →
      lc 2 = some (.int IntTy.u64 len) → lc 3 = some (.ptr eb eo) →
      lc 4 = some (.int IntTy.u64 i) →
      QInv m b o eb eo sb eblk sblk (base ++ quoteBytes ((sblk.drop so).take i)) →
      ∃ lc' out outc,
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0 outc
          ⟨lc', out, false⟩ ∧ lc' 0 = some (.ptr b o) ∧
        ((outc = .normal ∧
          ∃ eblk', QInv out b o eb eo sb eblk' sblk
            (base ++ quoteBytes ((sblk.drop so).take len))) ∨
         (outc = .ret (some (.int IntTy.i32 0)) ∧
          ∃ j, j ≤ len ∧ BufferHolds out b o
            (base ++ quoteBytes ((sblk.drop so).take j)))) := by
  intro k
  induction k with
  | zero =>
    intro i hik m lc eblk h0 h1 h2 h3 h4 hQ
    have hiN : i = len := by omega
    subst i
    have hltE : evalBin .lt (some IntTy.u64) (.int IntTy.u64 len) (.int IntTy.u64 len) =
        .ok (boolVal false) := by
      simpa using evalBin_lt_u64 len len hlen hlen
    have hlt : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var 4) (.var 2)) (boolVal false) :=
      EvE.bin (evVarAt h4) (evVarAt h2) hltE
    have hbodyN : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0
        .normal ⟨lc, m, false⟩ := by
      apply ExS.loop_brk
      apply ExS.ite (bc := false) hlt (truthy_boolVal false)
      exact ExS.brk
    exact ⟨lc, m, .normal, hbodyN, h0, Or.inl ⟨rfl, eblk, hQ⟩⟩
  | succ k ih =>
    intro i hik m lc eblk h0 h1 h2 h3 h4 hQ
    have hiN : i < len := by omega
    have hltE : evalBin .lt (some IntTy.u64) (.int IntTy.u64 i) (.int IntTy.u64 len) =
        .ok (boolVal true) := by
      simpa [hiN] using evalBin_lt_u64 i len (by omega) hlen
    have hcondT : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var 4) (.var 2)) (boolVal true) :=
      EvE.bin (evVarAt h4) (evVarAt h2) hltE
    obtain ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩ := hQ
    have hQ : QInv m b o eb eo sb eblk sblk (base ++ quoteBytes ((sblk.drop so).take i)) :=
      ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩
    have hiDrop : i < (sblk.drop so).length := by
      rw [List.length_drop]
      omega
    let cv : Nat := sblk[so + i].toNat
    have hcv : cv < 256 := UInt8.toNat_lt _
    have hidx : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 1) (.var 4) 1)
        (.ptr sb (so + i)) :=
      byteIdxU64 h1 hms (by omega) (.var 4) (evVarAt h4) (by omega)
    have hload : EvE Gen.prog ⟨lc, m, false⟩
        (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1)) (.int IntTy.i8 cv) :=
      EvE.load hidx (load_i8_byte m sb sblk (so + i) sblk[so + i] hms (by omega)
        (List.getElem?_eq_getElem (by omega)))
    have hcastC : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u8 (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1)))
        (.int IntTy.u8 cv) :=
      EvE.cast hload (evalCast_u8_of_u64byte cv hcv)
    have hset6 : ExS Gen.prog ⟨lc, m, false⟩
        (.set 6 (.cast IntTy.u8 (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1))))
        .normal ⟨lc.upd 6 (.int IntTy.u8 cv), m, false⟩ := ExS.set hcastC
    have k3a : (lc.upd 6 (.int IntTy.u8 cv)) 3 = some (.ptr eb eo) := by simp [h3]
    have k6a : (lc.upd 6 (.int IntTy.u8 cv)) 6 = some (.int IntTy.u8 cv) := by simp
    obtain ⟨mEsc, hEscS, hmEsc⟩ := escape_call k3a k6a hcv hme heo
    have hcsLen : eo + 6 ≤ (splice eblk eo (escBytes cv)).length := by
      have hblkE : eo + (escBytes cv).length ≤ eblk.length := by
        have := escBytes_len_le cv hcv
        omega
      rw [splice_length eblk eo (escBytes cv) hblkE]
      exact heo
    have hQE : QInv mEsc b o eb eo sb (splice eblk eo (escBytes cv)) sblk
        (base ++ quoteBytes ((sblk.drop so).take i)) := by
      rw [hmEsc]
      exact QInv.upd_esc hQ heb hebsb _ hcsLen
    have hcurLe : (base ++ quoteBytes ((sblk.drop so).take i)).length ≤
        (base ++ quoteBytes ((sblk.drop so).take len)).length := by
      have hle := quoteBytes_take_len_le (sblk.drop so) (show i ≤ len by omega)
      simp only [List.length_append]
      omega
    -- Expression values and locals in `lcE` after `json_escape_byte`
    have lcE0 : ((lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length)) 0 = some (.ptr b o) := by simp [h0]
    have lcE3 : ((lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length)) 3 = some (.ptr eb eo) := by simp [h3]
    have lcE5 : ((lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length)) 5 =
        some (.int IntTy.u64 (escBytes cv).length) := by simp
    have lcE6 : ((lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length)) 6 = some (.int IntTy.u8 cv) := by simp [k6a]
    have lcE4 : ((lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length)) 4 = some (.int IntTy.u64 i) := by simp [h4]
    have z64 : EvE Gen.prog ⟨(lc.upd 6 (.int IntTy.u8 cv)).upd 5
        (.int IntTy.u64 (escBytes cv).length), mEsc, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) (by rfl)
    have hneEv := EvE.bin (evVarAt lcE5) z64
      (evalBin_ne_u64 (escBytes cv).length 0 (escBytes_len_lt64 cv hcv) (by decide))
    -- Text at i+1 for both branches
    have hdropGet : (sblk.drop so)[i] = sblk[so + i] := by
      simp [List.getElem_drop]
    have hqbStep : base ++ quoteBytes ((sblk.drop so).take (i + 1)) =
        (base ++ quoteBytes ((sblk.drop so).take i)) ++ quoteByte cv := by
      rw [quoteBytes_take_succ (sblk.drop so) i hiDrop, hdropGet, List.append_assoc]
    have hBr : ∃ r out1, ExS Gen.prog
        ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩
        (.ite (.bin .ne (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.call (some 7) 256 [.var 0, .var 3, .var 5])
          (.call (some 7) 257 [.var 0, .cast IntTy.i8 (.var 6)])) .normal
        ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)).upd 7 r, out1, false⟩ ∧
        ((r = .int IntTy.i32 0 ∧ out1 = mEsc ∧ BufferHolds mEsc b o
            (base ++ quoteBytes ((sblk.drop so).take i))) ∨
         (r = .int IntTy.i32 1 ∧ ∃ eblk1, QInv out1 b o eb eo sb eblk1 sblk
            (base ++ quoteBytes ((sblk.drop so).take (i + 1))))) := by
      by_cases hesc : escBytes cv = []
      · have hen0 : (escBytes cv).length = 0 := by simp [hesc]
        have hneEvF : EvE Gen.prog ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩
            (.bin .ne (some IntTy.u64) (.var 5)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) := by
          have h1 := hneEv
          simpa [hen0] using h1
        have hcastI8 : EvE Gen.prog ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩ (.cast IntTy.i8 (.var 6))
            (.int IntTy.i8 cv) :=
          EvE.cast (evVarAt lcE6) (evalCast_i8_of_u8byte cv hcv)
        have hlen2 : (base ++ quoteBytes ((sblk.drop so).take i)).length + 2 <
            18446744073709551616 := by omega
        obtain ⟨r, out1, hPutcS, hPost⟩ := QInv.putc_call hQE lcE0 heb hsb hebm hsbm hcv
          hlen2 hcastI8
        have hiteBr : ExS Gen.prog ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩
            (.ite (.bin .ne (some IntTy.u64) (.var 5)
                (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.call (some 7) 256 [.var 0, .var 3, .var 5])
              (.call (some 7) 257 [.var 0, .cast IntTy.i8 (.var 6)])) .normal
            ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)).upd 7 r, out1, false⟩ :=
          ExS.ite (bc := false) hneEvF (truthy_boolVal false) hPutcS
        refine ⟨r, out1, hiteBr, ?_⟩
        rcases hPost with ⟨hr0, hout0⟩ | ⟨hr1, hQ1⟩
        · exact Or.inl ⟨hr0, hout0, hQE.holds⟩
        · refine Or.inr ⟨hr1, ?_⟩
          rw [hqbStep, show quoteByte cv = [cv.toUInt8] by simp [quoteByte, hesc]]
          exact ⟨_, hQ1⟩
      · have hneEvT : EvE Gen.prog ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩
            (.bin .ne (some IntTy.u64) (.var 5)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) := by
          have h1 := hneEv
          have hpos : (escBytes cv).length ≠ 0 := by
            intro hz
            apply hesc
            exact List.eq_nil_of_length_eq_zero hz
          simpa [hpos] using h1
        have hblkE : eo + (escBytes cv).length ≤ eblk.length := by
          have := escBytes_len_le cv hcv
          omega
        have hsize : eo + (escBytes cv).length ≤
            (splice eblk eo (escBytes cv)).length := by
          rw [splice_length eblk eo (escBytes cv) hblkE]
          exact hblkE
        have hesEq := splice_slice_eq eblk eo (escBytes cv) hblkE
        have hlenLe : (base ++ quoteBytes ((sblk.drop so).take i)).length +
            (escBytes cv).length + 1 < 18446744073709551616 := by
          have h6 := escBytes_len_le cv hcv
          omega
        obtain ⟨r, out1, hAppS, hPost⟩ := QInv.append_esc_call hQE lcE0 lcE3 lcE5 heb hsb
            hebm hsbm hcv hesc hesEq hsize hlenLe
        have hiteBr : ExS Gen.prog ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)), mEsc, false⟩
            (.ite (.bin .ne (some IntTy.u64) (.var 5)
                (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.call (some 7) 256 [.var 0, .var 3, .var 5])
              (.call (some 7) 257 [.var 0, .cast IntTy.i8 (.var 6)])) .normal
            ⟨((lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)).upd 7 r, out1, false⟩ :=
          ExS.ite (bc := true) hneEvT (truthy_boolVal true) hAppS
        refine ⟨r, out1, hiteBr, ?_⟩
        rcases hPost with ⟨hr0, hout0⟩ | ⟨hr1, hQ1⟩
        · exact Or.inl ⟨hr0, hout0, hQE.holds⟩
        · refine Or.inr ⟨hr1, ?_⟩
          rw [hqbStep, show quoteByte cv = escBytes cv by simp [quoteByte, hesc]]
          exact ⟨_, hQ1⟩

    obtain ⟨r, out1, hBrS, hBrPost⟩ := hBr
    let lcE := (lc.upd 6 (.int IntTy.u8 cv)).upd 5 (.int IntTy.u64 (escBytes cv).length)
    have h4post : (lcE.upd 7 r) 4 = some (.int IntTy.u64 i) := by
      simpa [lcE] using h4
    have h0post : (lcE.upd 7 r) 0 = some (.ptr b o) := by
      simpa [lcE] using h0
    have h1post : (lcE.upd 7 r) 1 = some (.ptr sb so) := by
      simpa [lcE] using h1
    have h2post : (lcE.upd 7 r) 2 = some (.int IntTy.u64 len) := by
      simpa [lcE] using h2
    have h3post : (lcE.upd 7 r) 3 = some (.ptr eb eo) := by
      simpa [lcE] using h3
    rcases hBrPost with ⟨hr0, hout1, hbuf0⟩ | ⟨hr1, eblk1, hQ1⟩
    · have hok0 : (lcE.upd 7 r) 7 = some (.int IntTy.i32 0) := by simp [hr0]
      have hnot : EvE Gen.prog ⟨lcE.upd 7 r, out1, false⟩
          (.un .lnot IntTy.i32 (.var 7)) (boolVal true) :=
        EvE.un (evVarAt hok0) (by rfl)
      have hiteOk : ExS Gen.prog ⟨lcE.upd 7 r, out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 7))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lcE.upd 7 r, out1, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hseqBrOk := ExS.seq hBrS hiteOk
      have hseqEsc := ExS.seq hEscS hseqBrOk
      have hseqBody := ExS.seq hset6 hseqEsc
      have hiteB := ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hseqBody
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0
          (.ret (some (.int IntTy.i32 0))) ⟨lcE.upd 7 r, out1, false⟩ := ExS.loop_ret hiteB
      have h0f : (lcE.upd 7 r) 0 = some (.ptr b o) := by simpa [lcE] using h0
      refine ⟨lcE.upd 7 r, out1, _, hloop, h0f, Or.inr ⟨rfl, i, by omega, ?_⟩⟩
      rw [hout1]
      exact hbuf0
    · have hok1 : (lcE.upd 7 r) 7 = some (.int IntTy.i32 1) := by simp [hr1]
      have hnot : EvE Gen.prog ⟨lcE.upd 7 r, out1, false⟩
          (.un .lnot IntTy.i32 (.var 7)) (boolVal false) :=
        EvE.un (evVarAt hok1) (by rfl)
      have hiteOk : ExS Gen.prog ⟨lcE.upd 7 r, out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 7))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lcE.upd 7 r, out1, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hseqBrOk := ExS.seq hBrS hiteOk
      have hseqEsc := ExS.seq hEscS hseqBrOk
      have hseqBody := ExS.seq hset6 hseqEsc
      have hiteB := ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hseqBody
      have hstep : ExS Gen.prog ⟨lcE.upd 7 r, out1, false⟩
          (.set 4 (.cast IntTy.u64 (.bin .add (some IntTy.u64)
            (.cast IntTy.u64 (.var 4)) (.const (.int IntTy.u64 1)))))
          .normal ⟨(lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1)), out1, false⟩ :=
        ExS.set (step_cast_add_u64 h4post (by omega))
      have k0 : ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) 0 = some (.ptr b o) := by
        simpa using h0post
      have k1 : ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) 1 = some (.ptr sb so) := by
        simpa using h1post
      have k2 : ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) 2 = some (.int IntTy.u64 len) := by
        simpa using h2post
      have k3 : ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) 3 = some (.ptr eb eo) := by
        simpa using h3post
      have k4 : ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) 4 =
          some (.int IntTy.u64 (i + 1)) := by simp
      obtain ⟨lc', out', outc, hl, h0lc, hpost2⟩ :=
        ih (i + 1) (by omega) out1 ((lcE.upd 7 r).upd 4 (.int IntTy.u64 (i + 1))) eblk1
          k0 k1 k2 k3 k4 hQ1
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0 outc
          ⟨lc', out', false⟩ := ExS.loop_next hiteB (Or.inl rfl) hstep hl
      exact ⟨lc', out', outc, hloop, h0lc, hpost2⟩

/-- Functional correctness of `tg3json__stringify_quoted` (id 281):
    returns 1 and appends `text ++ [34] ++ quoteBytes input ++ [34]` on success,
    or 0 on the first buffer allocation failure (leaving `text` unchanged if
    the opening quote failed, or a prefix of the escaped text written). -/
theorem stringify_quoted_correct {m : Mem} {b o sb so eb eo len : Nat}
    {blk : Block} {ptr : Val} {cap : Nat} {sblk eblk text : Block} {lc : Locals}
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr sb so))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.ptr eb eo))
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hebsb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
      18446744073709551616) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34])) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         ∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))))) := by
  have hQ0 : QInv m b o eb eo sb eblk sblk text := ⟨blk, ptr, cap, hw, ht, hme, heo, hms, hxe, hxs⟩
  have hce34 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 34))) (.int IntTy.i8 34) :=
    EvE.cast (EvE.const _) (by rfl)
  have hopenN : text.length + 2 < 18446744073709551616 := by
    simp only [List.length_append] at hbnd
    omega
  obtain ⟨rO, outO, hOpenS, hOpenPost⟩ := QInv.putc_call hQ0 h0 heb hsb hebm hsbm
    (by decide : 34 < 256) hopenN hce34
  have hOpenS' : ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 7) 257 [.var 0, (.cast IntTy.i8 (.const (.int IntTy.i32 34)))])
      .normal ⟨lc.upd 7 rO, outO, false⟩ := hOpenS
  rcases hOpenPost with ⟨hr0, hout0⟩ | ⟨hr1, hQO⟩
  · subst rO
    have hok0 : (lc.upd 7 (.int IntTy.i32 0)) 7 = some (.int IntTy.i32 0) := by simp
    have hnot : EvE Gen.prog ⟨lc.upd 7 (.int IntTy.i32 0), outO, false⟩
        (.un .lnot IntTy.i32 (.var 7)) (boolVal true) := EvE.un (evVarAt hok0) (by rfl)
    have hOpenIte : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 0), outO, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 7))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 7 (.int IntTy.i32 0), outO, false⟩ :=
      ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 7 (.int IntTy.i32 0), outO, false⟩ := by
      exact ExS.seq hOpenS' (ExS.seq_ret hOpenIte)
    refine ⟨lc.upd 7 (.int IntTy.i32 0), outO, .int IntTy.i32 0, hBody, Or.inr ⟨rfl, Or.inl ?_⟩⟩
    rw [hout0]
    exact ⟨blk, ptr, cap, hw, ht⟩
  · subst rO
    have hQO' : QInv outO b o eb eo sb eblk sblk (text ++ [34]) := by
      have heq : text ++ [(34 : Nat).toUInt8] = text ++ [34] := rfl
      rwa [heq] at hQO
    have hok1 : (lc.upd 7 (.int IntTy.i32 1)) 7 = some (.int IntTy.i32 1) := by simp
    have hnot : EvE Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
        (.un .lnot IntTy.i32 (.var 7)) (boolVal false) := EvE.un (evVarAt hok1) (by rfl)
    have hOpenIte : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 7))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩ :=
      ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
    have hset4E : EvE Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) (by rfl)
    have hset4 : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
        ⟨(lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0), outO, false⟩ := ExS.set hset4E
    let lcI := (lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)
    have k0 : lcI 0 = some (.ptr b o) := by simp [lcI, h0]
    have k1 : lcI 1 = some (.ptr sb so) := by simp [lcI, h1]
    have k2 : lcI 2 = some (.int IntTy.u64 len) := by simp [lcI, h2]
    have k3 : lcI 3 = some (.ptr eb eo) := by simp [lcI, h3]
    have k4 : lcI 4 = some (.int IntTy.u64 0) := by simp [lcI]
    have hQinit : QInv outO b o eb eo sb eblk sblk
        ((text ++ [34]) ++ quoteBytes ((sblk.drop so).take 0)) := by
      have heq : (text ++ [34]) ++ quoteBytes ((sblk.drop so).take 0) = text ++ [34] := by
        simp [quoteBytes]
      rw [heq]
      exact hQO'
    have hbndL : ((text ++ [34]) ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
        18446744073709551616 := by
      have heq : (text ++ [34]) ++ quoteBytes ((sblk.drop so).take len) =
          text ++ [34] ++ quoteBytes ((sblk.drop so).take len) := by simp [List.append_assoc]
      rw [heq]
      exact hbnd
    obtain ⟨lcL, outL, outc, hLoopExs, h0L, hLoopPost⟩ := quote_loop_at len hlen b o sb so eb eo
      sblk (text ++ [34]) heb hsb hebsb hebm hsbm hso hbndL len 0 (by omega) outO lcI eblk
      k0 k1 k2 k3 k4 hQinit
    have hset4' : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
        ⟨lcI, outO, false⟩ := hset4
    rcases hLoopPost with ⟨hcOut, eblkEnd, hQEnd⟩ | ⟨hcRet, j, hj, hbufJ⟩
    · subst outc
      have hce34L : EvE Gen.prog ⟨lcL, outL, false⟩
          (.cast IntTy.i8 (.const (.int IntTy.i32 34))) (.int IntTy.i8 34) :=
        EvE.cast (EvE.const _) (by rfl)
      have hnC : ((text ++ [34]) ++ quoteBytes ((sblk.drop so).take len)).length + 2 <
          18446744073709551616 := by omega
      obtain ⟨rC, outC, hCloseS, hClosePost⟩ := QInv.putc_call hQEnd h0L heb hsb hebm hsbm
        (by decide : 34 < 256) hnC hce34L
      have h7C : (lcL.upd 7 rC) 7 = some rC := by simp
      have hRet : ExS Gen.prog ⟨lcL.upd 7 rC, outC, false⟩
          (.ret (some (.var 7))) (.ret (some rC)) ⟨lcL.upd 7 rC, outC, false⟩ :=
        ExS.ret (evVarAt h7C)
      have hCloseSeq : ExS Gen.prog ⟨lcL, outL, false⟩
          (.seq (.call (some 7) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 34))])
            (.ret (some (.var 7)))) (.ret (some rC)) ⟨lcL.upd 7 rC, outC, false⟩ :=
        ExS.seq hCloseS hRet
      have hInitLoop : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
          (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            Gen.tg3json__stringify_quoted_loop0) .normal ⟨lcL, outL, false⟩ :=
        ExS.seq hset4' hLoopExs
      have hRest := ExS.seq hInitLoop hCloseSeq
      have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted.body
          (.ret (some rC)) ⟨lcL.upd 7 rC, outC, false⟩ :=
        ExS.seq hOpenS' (ExS.seq hOpenIte hRest)
      refine ⟨lcL.upd 7 rC, outC, rC, hBody, ?_⟩
      rcases hClosePost with ⟨hr0, hout0⟩ | ⟨hr1, hQC⟩
      · refine Or.inr ⟨hr0, Or.inr ⟨len, Nat.le_refl len, ?_⟩⟩
        rw [hout0]
        simpa [List.append_assoc] using hQEnd.holds
      · refine Or.inl ⟨hr1, ?_⟩
        have h34 : (34 : Nat).toUInt8 = (34 : UInt8) := by decide
        rw [h34] at hQC
        simpa [List.append_assoc] using hQC.holds
    · subst outc
      have hInitLoop : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
          (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            Gen.tg3json__stringify_quoted_loop0)
          (.ret (some (.int IntTy.i32 0))) ⟨lcL, outL, false⟩ :=
        ExS.seq hset4' hLoopExs
      have hRestF : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), outO, false⟩
          (.seq (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              Gen.tg3json__stringify_quoted_loop0)
            (.seq (.call (some 7) 257 [.var 0, .cast IntTy.i8 (.const (.int IntTy.i32 34))])
              (.ret (some (.var 7)))))
          (.ret (some (.int IntTy.i32 0))) ⟨lcL, outL, false⟩ := ExS.seq_ret hInitLoop
      have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted.body
          (.ret (some (.int IntTy.i32 0))) ⟨lcL, outL, false⟩ :=
        ExS.seq hOpenS' (ExS.seq hOpenIte hRestF)
      refine ⟨lcL, outL, .int IntTy.i32 0, hBody, Or.inr ⟨rfl, Or.inr ⟨j, hj, ?_⟩⟩⟩
      simpa [List.append_assoc] using hbufJ

/-- Lifted statement-level contract for `.call (some d) 281 [buf, ptr, len, esc]`. -/
theorem stringify_quoted_call_dst {lc : Locals} {m : Mem} {b o sb so eb eo len d : Nat}
    {blk : Block} {ptr : Val} {cap : Nat} {sblk eblk text : Block}
    {a0 a1 a2 a3 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr sb so))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr eb eo))
    (hw : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hms : m sb = some sblk) (hme : m eb = some eblk) (heo : eo + 6 ≤ eblk.length)
    (heb : eb ≠ b) (hsb : sb ≠ b) (hebsb : sb ≠ eb)
    (hebm : eb ≠ allocMetaBlockId) (hsbm : sb ≠ allocMetaBlockId)
    (hxe : eb ∉ reserveOldIds ptr) (hxs : sb ∉ reserveOldIds ptr)
    (hbnd : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)).length + 8 <
      18446744073709551616) :
    ∃ (r : Val) (out : Mem), ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 281 [a0, a1, a2, a3])
      .normal ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧
        BufferHolds out b o (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34])) ∨
       (r = .int IntTy.i32 0 ∧
        (BufferHolds out b o text ∨
         ∃ i, i ≤ len ∧ BufferHolds out b o
           (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))))) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3]
      [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  have hf : Gen.prog 281 = some Gen.tg3json__stringify_quoted := rfl
  let f0 : Locals := frameLocals Gen.tg3json__stringify_quoted.params
    [.ptr b o, .ptr sb so, .int IntTy.u64 len, .ptr eb eo]
  obtain ⟨lc', out, r, hbody, hpost⟩ := stringify_quoted_correct (lc := f0)
    hw ht (by rfl) (by rfl) (by rfl) (by rfl) hlen hso hms hme heo heb hsb hebsb hebm hsbm hxe hxs hbnd
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 281)
    (fn := Gen.tg3json__stringify_quoted) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
