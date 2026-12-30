/-
  T4 string lexer, shared base: the parser struct as an exact byte image,
  the string scratch-buffer invariant, the allocator invariant, and the
  field load/store steps every lexer proof uses.

  Layout (LP64) of `tg3json__parser`, 104 bytes:
    cur@0 end@8 error@16 depth_limit@24 memory_budget@32 max_single_alloc@40
    max_string_length@48 allocated@56 parse_float32@64 (int + 4 pad)
    sbuf@72 slen@80 scap@88 ucp@96 (uint32_t + 4 pad).
  `PV` lists the raw slot values (pointers as `ptrPack` values), so the block
  is exactly `PV.enc V` and every store is a record update.
-/
import GlTF.C.Proofs.T4Int64
import GlTF.C.Proofs.T3Arena

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Raw slot values of a `tg3json__parser`. -/
structure PV where
  cur : Nat
  endp : Nat
  err : Nat
  dl : Nat
  bud : Nat
  maxs : Nat
  maxstr : Nat
  alloc : Nat
  pf : Nat
  sbuf : Nat
  slen : Nat
  scap : Nat
  ucp : Nat
  pad : Nat
  /-- Ghost (not in memory): `allocated` plus the allocator's remaining bytes
      never exceeds this. -/
  tot : Nat

def PV.enc (V : PV) : Block :=
  encodeLE 8 V.cur ++ encodeLE 8 V.endp ++ encodeLE 8 V.err ++ encodeLE 8 V.dl ++
  encodeLE 8 V.bud ++ encodeLE 8 V.maxs ++ encodeLE 8 V.maxstr ++ encodeLE 8 V.alloc ++
  encodeLE 8 V.pf ++ encodeLE 8 V.sbuf ++ encodeLE 8 V.slen ++ encodeLE 8 V.scap ++
  encodeLE 4 V.ucp ++ encodeLE 4 V.pad

def W64 (v : Nat) : Prop := v < 18446744073709551616

/-- Every slot value fits its width. -/
def PV.WF (V : PV) : Prop :=
  W64 V.cur ∧ W64 V.endp ∧ W64 V.err ∧ W64 V.dl ∧ W64 V.bud ∧ W64 V.maxs ∧ W64 V.maxstr ∧
  W64 V.alloc ∧ W64 V.pf ∧ W64 V.sbuf ∧ W64 V.slen ∧ W64 V.scap ∧
  V.ucp < 4294967296 ∧ V.pad < 4294967296

@[simp] theorem PV.enc_length (V : PV) : V.enc.length = 104 := by
  simp [PV.enc]

/-! ### Reading slots -/

theorem PV.drop_enc (V : PV) :
    V.enc.drop 0 = V.enc ∧
    V.enc.drop 8 = encodeLE 8 V.endp ++ encodeLE 8 V.err ++ encodeLE 8 V.dl ++
      encodeLE 8 V.bud ++ encodeLE 8 V.maxs ++ encodeLE 8 V.maxstr ++ encodeLE 8 V.alloc ++
      encodeLE 8 V.pf ++ encodeLE 8 V.sbuf ++ encodeLE 8 V.slen ++ encodeLE 8 V.scap ++
      encodeLE 4 V.ucp ++ encodeLE 4 V.pad := by
  constructor
  · rfl
  · simp [PV.enc, List.drop_append_of_le_length]

/-- `take 8 (drop o enc)` for each 8-byte slot. -/
theorem PV.slot (V : PV) :
    (V.enc.drop 0).take 8 = encodeLE 8 V.cur ∧
    (V.enc.drop 8).take 8 = encodeLE 8 V.endp ∧
    (V.enc.drop 16).take 8 = encodeLE 8 V.err ∧
    (V.enc.drop 24).take 8 = encodeLE 8 V.dl ∧
    (V.enc.drop 32).take 8 = encodeLE 8 V.bud ∧
    (V.enc.drop 40).take 8 = encodeLE 8 V.maxs ∧
    (V.enc.drop 48).take 8 = encodeLE 8 V.maxstr ∧
    (V.enc.drop 56).take 8 = encodeLE 8 V.alloc ∧
    (V.enc.drop 64).take 8 = encodeLE 8 V.pf ∧
    (V.enc.drop 72).take 8 = encodeLE 8 V.sbuf ∧
    (V.enc.drop 80).take 8 = encodeLE 8 V.slen ∧
    (V.enc.drop 88).take 8 = encodeLE 8 V.scap ∧
    (V.enc.drop 96).take 4 = encodeLE 4 V.ucp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PV.enc, List.drop_append, List.take_append]

theorem PV.fld_cur {V : PV} (h : V.WF) : Fld V.enc 0 V.cur := ⟨by simp, V.slot.1, h.1⟩
theorem PV.fld_endp {V : PV} (h : V.WF) : Fld V.enc 8 V.endp := ⟨by simp, V.slot.2.1, h.2.1⟩
theorem PV.fld_err {V : PV} (h : V.WF) : Fld V.enc 16 V.err := ⟨by simp, V.slot.2.2.1, h.2.2.1⟩
theorem PV.fld_bud {V : PV} (h : V.WF) : Fld V.enc 32 V.bud :=
  ⟨by simp, V.slot.2.2.2.2.1, h.2.2.2.2.1⟩
theorem PV.fld_maxs {V : PV} (h : V.WF) : Fld V.enc 40 V.maxs :=
  ⟨by simp, V.slot.2.2.2.2.2.1, h.2.2.2.2.2.1⟩
theorem PV.fld_maxstr {V : PV} (h : V.WF) : Fld V.enc 48 V.maxstr :=
  ⟨by simp, V.slot.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
theorem PV.fld_alloc {V : PV} (h : V.WF) : Fld V.enc 56 V.alloc :=
  ⟨by simp, V.slot.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
theorem PV.fld_sbuf {V : PV} (h : V.WF) : Fld V.enc 72 V.sbuf :=
  ⟨by simp, V.slot.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
theorem PV.fld_slen {V : PV} (h : V.WF) : Fld V.enc 80 V.slen :=
  ⟨by simp, V.slot.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
theorem PV.fld_scap {V : PV} (h : V.WF) : Fld V.enc 88 V.scap :=
  ⟨by simp, V.slot.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ### Writing slots: a store is a record update -/

theorem PV.splice_cur (V : PV) (v : Nat) :
    splice V.enc 0 (encodeLE 8 v) = { V with cur := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_err (V : PV) (v : Nat) :
    splice V.enc 16 (encodeLE 8 v) = { V with err := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_alloc (V : PV) (v : Nat) :
    splice V.enc 56 (encodeLE 8 v) = { V with alloc := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_sbuf (V : PV) (v : Nat) :
    splice V.enc 72 (encodeLE 8 v) = { V with sbuf := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_slen (V : PV) (v : Nat) :
    splice V.enc 80 (encodeLE 8 v) = { V with slen := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_scap (V : PV) (v : Nat) :
    splice V.enc 88 (encodeLE 8 v) = { V with scap := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]
theorem PV.splice_ucp (V : PV) (v : Nat) :
    splice V.enc 96 (encodeLE 4 v) = { V with ucp := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

/-! ### Pointers -/

/-- Block id of a packed pointer value (meaningful when it is non-null). -/
def pkBlock (v : Nat) : Nat := (v - 1) / 4294967296

/-- Packed `ptr b o` with `b`, `o` in range. -/
theorem ptrPack_lt2 {b o : Nat} (hb : b < 4294967295) (ho : o < 4294967296) :
    ptrPack (.ptr b o) < 18446744073709551616 := by
  simp [ptrPack]; omega

theorem ptrPack_ne_zero (b o : Nat) : ptrPack (.ptr b o) ≠ 0 := by
  simp [ptrPack]

theorem ptrPack_inj {b o b' o' : Nat} (ho : o < 4294967296) (ho' : o' < 4294967296)
    (h : ptrPack (.ptr b o) = ptrPack (.ptr b' o')) : b = b' ∧ o = o' := by
  simp only [ptrPack] at h
  omega

theorem evLoadPtrK {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b o : Nat} {blk : Block}
    {pb k : Nat} (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b o)) (hm : m b = some blk)
    (hf : Fld blk o (ptrPack (.ptr pb k))) (hpb : pb < 4294967295) (hk : k < 4294967296) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) (.ptr pb k) := by
  refine EvE.load he ?_
  have h8 : o + 8 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt (by simpa using hf.2.2),
    ptrUnpack_pack pb k (by omega) hk]
  rfl

theorem evLoadNullAt {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b o : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b o)) (hm : m b = some blk) (hf : Fld blk o 0) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) .null := by
  refine EvE.load he ?_
  have h8 : o + 8 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE]
  rfl

/-! ### The allocator and the scratch buffer -/

/-- MiniC's allocator metadata is valid and every id from `next` on is free. -/
def AllocInv (m : Mem) : Prop :=
  ∃ nx rm, readAllocMeta m = some (nx, rm) ∧ nx ≤ 4294967295 ∧
    ∀ k, nx ≤ k → k ≠ allocMetaBlockId → m k = none

/-- Accounting: what the parser counted as allocated came out of the
    allocator's budget. -/
def AccV (m : Mem) (V : PV) : Prop :=
  ∀ nx rm, readAllocMeta m = some (nx, rm) → V.alloc + rm ≤ V.tot ∧ V.tot < 18446744073709551616

def AllocV (m : Mem) (V : PV) : Prop := AllocInv m ∧ AccV m V

theorem AllocV.congr {m m' : Mem} {V V' : PV} (h : AllocV m V) (hI : AllocInv m')
    (hm : readAllocMeta m' = readAllocMeta m) (ha : V'.alloc = V.alloc := by rfl)
    (ht : V'.tot = V.tot := by rfl) : AllocV m' V' :=
  ⟨hI, fun nx rm h1 => by rw [ha, ht]; exact h.2 nx rm (hm ▸ h1)⟩

/-- Size of the largest single request made for an input of `N` bytes. -/
def reqMax (N : Nat) : Nat := 48 * N + 192

/-- Some resource is used up for an input of `N` bytes: the allocator has
    less than one largest request left (or no block ids), a request may exceed
    `max_single_alloc`, the bytes taken from the allocator since the start
    plus one largest request exceed `memory_budget`, or a string may exceed
    `max_string_length`. -/
def Low (m : Mem) (V : PV) (N : Nat) : Prop :=
  ∃ nx rm, readAllocMeta m = some (nx, rm) ∧
    (rm < reqMax N ∨ stackBlockBase ≤ nx ∨ (V.maxs ≠ 0 ∧ V.maxs < reqMax N) ∨
     (V.bud ≠ 0 ∧ V.bud + rm < V.tot + reqMax N) ∨ (V.maxstr ≠ 0 ∧ V.maxstr < N))

theorem Low.congr {m m' : Mem} {V V' : PV} {N : Nat} (h : Low m V N)
    (hm : readAllocMeta m' = readAllocMeta m) (h1 : V'.maxs = V.maxs := by rfl)
    (h2 : V'.bud = V.bud := by rfl) (h3 : V'.maxstr = V.maxstr := by rfl)
    (h4 : V'.tot = V.tot := by rfl) : Low m' V' N := by
  obtain ⟨nx, rm, a, b⟩ := h
  exact ⟨nx, rm, hm.trans a, by rw [h1, h2, h3, h4]; exact b⟩

/-- A refused limit check or a failed allocation of `sz` bytes. -/
theorem Low.of_alloc {m : Mem} {V : PV} {N nx rm sz : Nat} (ha : readAllocMeta m = some (nx, rm))
    (hsz : sz ≤ reqMax N) (h : sz > rm ∨ stackBlockBase ≤ nx) : Low m V N :=
  ⟨nx, rm, ha, by omega⟩

theorem Low.of_max {m : Mem} {V : PV} {N sz : Nat} (hA : AllocV m V) (hsz : sz ≤ reqMax N)
    (h0 : V.maxs ≠ 0) (h : sz > V.maxs) : Low m V N := by
  obtain ⟨⟨nx, rm, ha, _⟩, _⟩ := hA
  exact ⟨nx, rm, ha, by omega⟩

theorem Low.of_bud {m : Mem} {V : PV} {N sz : Nat} (hA : AllocV m V) (hsz : sz ≤ reqMax N)
    (h0 : V.bud ≠ 0) (h : sz > V.bud ∨ V.alloc > V.bud - sz) : Low m V N := by
  obtain ⟨⟨nx, rm, ha, _⟩, hB⟩ := hA
  have := (hB nx rm ha).1
  exact ⟨nx, rm, ha, by omega⟩

theorem Low.of_str {m : Mem} {V : PV} {N : Nat} (hA : AllocV m V) (h0 : V.maxstr ≠ 0)
    (h : V.maxstr < N) : Low m V N := by
  obtain ⟨⟨nx, rm, ha, _⟩, hB⟩ := hA
  exact ⟨nx, rm, ha, by omega⟩

/-- The string scratch buffer of `V` holds `acc` (NUL-terminated), in a block
    distinct from the parser block `pp` and the input block `pb`. -/
def BufAt (m : Mem) (pp pb : Nat) (V : PV) (acc : Bytes) : Prop :=
  (V.sbuf = 0 ∧ V.slen = 0 ∧ V.scap = 0 ∧ acc = []) ∨
  (∃ sb sblk, V.sbuf = ptrPack (.ptr sb 0) ∧ sb < 4294967295 ∧ m sb = some sblk ∧
    sb ≠ pp ∧ sb ≠ pb ∧ sb ≠ allocMetaBlockId ∧
    sblk.length = V.scap ∧ V.slen = acc.length ∧
    List.take (acc.length + 1) sblk = acc ++ [0])

/-- The block holding the scratch buffer, if any. -/
def sbId (V : PV) : List Nat := if V.sbuf = 0 then [] else [pkBlock V.sbuf]

/-- Blocks live in `m`, other than `xs` and the allocator metadata, are
    unchanged in `m'`. -/
def Keep (m m' : Mem) (xs : List Nat) : Prop :=
  ∀ x, x ∉ xs → x ≠ allocMetaBlockId → (m x).isSome → m' x = m x

/-- Blocks dead in `m` stay dead in `m'`, except `ys`. -/
def NoNew (m m' : Mem) (ys : List Nat) : Prop :=
  ∀ x, m x = none → x ≠ allocMetaBlockId → x ∉ ys → m' x = none

/-- The fixed context of a lexer call: parser block `pp` holding `V`, input
    block `pb` (read only) holding `inp`, and the allocator. -/
def LexCtx (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) : Prop :=
  m pp = some V.enc ∧ V.WF ∧ m pb = some inp ∧ pp ≠ pb ∧
  pp ≠ allocMetaBlockId ∧ pb ≠ allocMetaBlockId ∧ pb < 4294967295 ∧
  inp.length < 4294967296 ∧ AllocV m V

/-- The parser's `end` slot is `ptr pb e`. -/
def EndAt (V : PV) (pb e : Nat) : Prop := V.endp = ptrPack (.ptr pb e)

/-- The parser's `cur` slot is `ptr pb k`. -/
def CurAt (V : PV) (pb k : Nat) : Prop := V.cur = ptrPack (.ptr pb k)

/-- `error` is null or a pointer into the input block `pb` (so `!parser->error` is defined). -/
def ErrOK (pb : Nat) (V : PV) : Prop :=
  V.err = 0 ∨ ∃ o, V.err = ptrPack (.ptr pb o) ∧ pb < 4294967295 ∧ o < 4294967296

/-! ### Frame relations of the lexer calls -/

/-- `V'` differs from `V` only in the scratch buffer slots and `allocated`. -/
def BufOnly (V V' : PV) : Prop :=
  V' = { V with sbuf := V'.sbuf, slen := V'.slen, scap := V'.scap, alloc := V'.alloc }

/-- `V'` differs from `V` only in `cur`, `ucp`, the buffer slots and `allocated`. -/
def EscOnly (V V' : PV) : Prop :=
  V' = { V with cur := V'.cur, ucp := V'.ucp, sbuf := V'.sbuf, slen := V'.slen,
                scap := V'.scap, alloc := V'.alloc }

/-- What a successful call returns through `*out_str`: null for an empty
    string, otherwise a fresh NUL-terminated block holding `dec`. -/
def OutStr (m m' : Mem) (dec : Bytes) (p : Nat) : Prop :=
  (dec = [] ∧ p = 0 ∧ NoNew m m' []) ∨
  (∃ sb sblk, p = ptrPack (.ptr sb 0) ∧ sb < 4294967295 ∧ m sb = none ∧ sb ≠ allocMetaBlockId ∧
    m' sb = some sblk ∧ List.take (dec.length + 1) sblk = dec ++ [0] ∧ NoNew m m' [sb])

/-- A new buffer block was dead before the call, and an abandoned old buffer
    block is dead after it. -/
def BufFresh (m m' : Mem) (V V' : PV) : Prop :=
  (∀ x ∈ sbId V', x ∉ sbId V → m x = none) ∧ (∀ x ∈ sbId V, x ∉ sbId V' → m' x = none)

end GlTF.C.Proofs
