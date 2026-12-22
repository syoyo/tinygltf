/-
  T4 JSON tree parser: common parser-state, output-block and memory-frame
  vocabulary used by the value/array/object/number correctness proofs.
-/
import GlTF.C.Proofs.T4TreeBase

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Parser slot updates -/

theorem PV.splice_endp (V : PV) (v : Nat) :
    splice V.enc 8 (encodeLE 8 v) = { V with endp := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

theorem PV.splice_dl (V : PV) (v : Nat) :
    splice V.enc 24 (encodeLE 8 v) = { V with dl := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

theorem PV.splice_bud (V : PV) (v : Nat) :
    splice V.enc 32 (encodeLE 8 v) = { V with bud := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

theorem PV.splice_maxs (V : PV) (v : Nat) :
    splice V.enc 40 (encodeLE 8 v) = { V with maxs := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

theorem PV.splice_maxstr (V : PV) (v : Nat) :
    splice V.enc 48 (encodeLE 8 v) = { V with maxstr := v }.enc := by
  simp [splice, PV.enc, List.drop_append, List.take_append]

theorem splice_mid {A B C bs : Block} (hlen : bs.length ≤ B.length) :
    splice (A ++ (B ++ C)) A.length bs = A ++ bs ++ B.drop bs.length ++ C := by
  unfold splice
  have htake : (A ++ (B ++ C)).take A.length = A := by
    rw [List.take_left]
  have hdrop : (A ++ (B ++ C)).drop (A.length + bs.length) = B.drop bs.length ++ C := by
    rw [List.drop_append]
    have hsub : A.length + bs.length - A.length = bs.length := by omega
    rw [hsub]
    have hzero : A.drop (A.length + bs.length) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hzero, List.nil_append]
    rw [List.drop_append_of_le_length hlen]
  rw [htake, hdrop]
  simp [List.append_assoc]

/-- A 32-bit store to the `parse_float32` slot (offset 64) preserves the
    zero high half of the 8-byte slot image. -/
theorem PV.splice_pf32 {V : PV} (v : Nat) (hv : v < 4294967296) (hpf : V.pf < 4294967296) :
    splice V.enc 64 (encodeLE 4 v) = { V with pf := v }.enc := by
  let P : Block := encodeLE 8 V.cur ++ encodeLE 8 V.endp ++ encodeLE 8 V.err ++ encodeLE 8 V.dl ++
    encodeLE 8 V.bud ++ encodeLE 8 V.maxs ++ encodeLE 8 V.maxstr ++ encodeLE 8 V.alloc
  let S : Block := encodeLE 8 V.sbuf ++ encodeLE 8 V.slen ++ encodeLE 8 V.scap ++
    encodeLE 4 V.ucp ++ encodeLE 4 V.pad
  have hP : P.length = 64 := by simp [P]
  have hV : V.enc = P ++ (encodeLE 8 V.pf ++ S) := by simp [PV.enc, P, S, List.append_assoc]
  have hV' : ({ V with pf := v } : PV).enc = P ++ (encodeLE 8 v ++ S) := by
    simp [PV.enc, P, S, List.append_assoc]
  rw [hV, hV', ← hP]
  rw [splice_mid (A := P) (B := encodeLE 8 V.pf) (C := S) (bs := encodeLE 4 v)
    (by simp [encodeLE_length])]
  have e1 : encodeLE 8 V.pf = encodeLE 4 V.pf ++ encodeLE 4 0 := by
    rw [encodeLE8_eq, Nat.mod_eq_of_lt hpf, Nat.div_eq_of_lt hpf]
  have e2 : encodeLE 8 v = encodeLE 4 v ++ encodeLE 4 0 := by
    rw [encodeLE8_eq, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv]
  have hdrop : (encodeLE 8 V.pf).drop (encodeLE 4 v).length = encodeLE 4 0 := by
    rw [e1]
    simp [encodeLE_length]
  rw [hdrop]
  rw [show P ++ encodeLE 4 v ++ encodeLE 4 0 ++ S =
      P ++ ((encodeLE 4 v ++ encodeLE 4 0) ++ S) by simp [List.append_assoc]]
  rw [← e2]

/-! ### Parser state and tree-call frames -/

/-- The string scratch slots are empty between calls. -/
def ParserBufZero (V : PV) : Prop :=
  V.sbuf = 0 ∧ V.slen = 0 ∧ V.scap = 0

/-- Parser fields that no tree-parsing path changes. -/
def ParserFixed (V V' : PV) : Prop :=
  V'.endp = V.endp ∧ V'.dl = V.dl ∧ V'.bud = V.bud ∧ V'.maxs = V.maxs ∧
  V'.maxstr = V.maxstr ∧ V'.pf = V.pf ∧ V'.tot = V.tot

theorem Low.of_fixed {m m' : Mem} {V V' : PV} {N : Nat} (h : Low m V' N) (hf : ParserFixed V V')
    (hm : readAllocMeta m' = readAllocMeta m := by rfl) : Low m' V N :=
  h.congr hm hf.2.2.2.1.symm hf.2.2.1.symm hf.2.2.2.2.1.symm hf.2.2.2.2.2.2.symm

/-- Parser fields after a successful value/array/object call. -/
def ParserSuccess (V V' : PV) : Prop :=
  ParserFixed V V' ∧ V'.err = V.err ∧ ParserBufZero V'

/-- Parser fields after a failed value/array/object call. -/
def ParserFail (V V' : PV) : Prop :=
  ParserFixed V V' ∧ ParserBufZero V' ∧ V'.err ≠ 0 ∧ (V.err ≠ 0 → V'.err = V.err)

/-- Blocks owned by a freshly produced value were unused before the call. -/
def FreshIds (m : Mem) (ids : List Nat) : Prop :=
  ∀ x ∈ ids, x ≠ allocMetaBlockId ∧ m x = none

/-- Input block plus parser output slot for a tree-parsing call. -/
def TreeCtx (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV)
    (k0 e oo : Nat) (f32 : Bool) : Prop :=
  LexCtx m pp pb inp V ∧ ErrOK pb V ∧ ParserBufZero V ∧
  V.pf = (if f32 then 1 else 0) ∧ CurAt V pb k0 ∧ EndAt V pb e ∧
  k0 ≤ e ∧ e ≤ inp.length ∧
  (∃ sblk : Block, m sp = some sblk ∧ sblk.length = 3064) ∧
  (∃ oblk : Block, m ob = some oblk ∧ oo + 24 ≤ oblk.length) ∧
  pp ≠ sp ∧ pb ≠ sp ∧ ob ≠ sp ∧ sp ≠ allocMetaBlockId ∧
  pp ≠ ob ∧ pb ≠ ob ∧ ob ≠ allocMetaBlockId ∧
  m 4096 = some Gen.literals ∧
  4096 ≠ pp ∧ 4096 ≠ pb ∧ 4096 ≠ sp ∧ 4096 ≠ ob

/-- Frame after a successful parse call producing value `v` with owned blocks
    `ids` in output block `ob` at offset `oo`. -/
def TreeOutFrame (m m' : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V V' : PV)
    (oo : Nat) (v : Value) (ids : List Nat) : Prop :=
  LexCtx m' pp pb inp V' ∧ ParserSuccess V V' ∧
  m' pb = m pb ∧
  (∃ sblk' : Block, m' sp = some sblk' ∧ sblk'.length = 3064) ∧
  ValAt m' ob oo v ids ∧ FreshIds m ids ∧
  Keep m m' (pp :: pb :: sp :: ob :: ids) ∧ NoNew m m' ids ∧
  m' 4096 = some Gen.literals ∧
  (∃ blk blk' : Block, m ob = some blk ∧ m' ob = some blk' ∧ blk'.length = blk.length ∧
    blk'.take oo = blk.take oo)

/-- Frame after a failed parse call: all call allocations are gone, output and
    input are unchanged, and the scratch block still has its fixed size. -/
def TreeFailFrame (m m' : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V V' : PV) : Prop :=
  LexCtx m' pp pb inp V' ∧ ParserFail V V' ∧ m' pb = m pb ∧ m' ob = m ob ∧
  (∃ sblk' : Block, m' sp = some sblk' ∧ sblk'.length = 3064) ∧
  Keep m m' [pp, pb, sp, ob] ∧ NoNew m m' [] ∧
  m' 4096 = some Gen.literals ∧ ErrOK pb V' ∧ (∃ k, k ≤ inp.length ∧ CurAt V' pb k)

theorem TreeCtx.lex {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : LexCtx m pp pb inp V := h.1
theorem TreeCtx.cur {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : CurAt V pb k0 := h.2.2.2.2.1
theorem TreeCtx.endp {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : EndAt V pb e := h.2.2.2.2.2.1
theorem TreeCtx.pf {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : V.pf = (if f32 then 1 else 0) :=
  h.2.2.2.1
theorem TreeCtx.lit {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : m 4096 = some Gen.literals := by
  rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,hlit,a19,a20,a21,a22⟩
  exact hlit
theorem TreeCtx.lit_ne {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) :
    4096 ≠ pp ∧ 4096 ≠ pb ∧ 4096 ≠ sp ∧ 4096 ≠ ob := by
  rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,hlit,a19,a20,a21,a22⟩
  exact ⟨a19,a20,a21,a22⟩

theorem ParserSuccess.refl (V : PV) (hbuf : ParserBufZero V) : ParserSuccess V V :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hbuf⟩

/-- Every non-metadata block live in `m` is still live in `m'`. -/
def LiveSub (m m' : Mem) : Prop :=
  ∀ x, x ≠ allocMetaBlockId → (m x).isSome → (m' x).isSome

theorem FreshIds.trans_live {m0 m1 : Mem} {ids : List Nat}
    (hsub : LiveSub m0 m1) (hfresh : FreshIds m1 ids) : FreshIds m0 ids := by
  intro x hx
  obtain ⟨hm, hnone⟩ := hfresh x hx
  refine ⟨hm, ?_⟩
  cases h0 : m0 x with
  | none => rfl
  | some blk =>
      have := hsub x hm (by simp [h0])
      simp [hnone] at this

/-- A value representation always implies that its containing block is live. -/
theorem ValAt_root_live {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValAt m b o v ids) : (m b).isSome := by
  cases h <;> simp_all

theorem TreeOutFrame.live {m m' : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V V' : PV}
    {oo : Nat} {v : Value} {ids : List Nat}
    (h : TreeOutFrame m m' pp pb sp ob inp V V' oo v ids) : LiveSub m m' := by
  obtain ⟨hlex, hps, hpb, hsp, hval, hfr, hkeep, hno, hlit, _⟩ := h
  intro x hxmeta hx
  by_cases hxpp : x = pp
  · subst x; have : m' pp = some V'.enc := hlex.1; rw [this]; simp
  by_cases hxpb : x = pb
  · subst x; have : m' pb = m pb := hpb; rw [this]; exact hx
  by_cases hxsp : x = sp
  · subst x; obtain ⟨b, hb, _⟩ := hsp; rw [hb]; simp
  by_cases hxob : x = ob
  · subst x
    cases hval with
    | null h => rw [h]; simp
    | bool h => rw [h]; simp
    | int h => rw [h]; simp
    | real h => rw [h]; simp
    | string h => rw [h]; simp
    | array_nil h => rw [h]; simp
    | array_cons h => rw [h]; simp
    | object_nil h => rw [h]; simp
    | object_cons h => rw [h]; simp
  by_cases hxids : x ∈ ids
  · have := hfr x hxids
    rw [this.2] at hx; simp at hx
  · have hnot : x ∉ pp :: pb :: sp :: ob :: ids := by
      simp [hxpp, hxpb, hxsp, hxob, hxids]
    have hmx : m' x = m x := hkeep x hnot hxmeta hx
    rw [hmx]; exact hx

theorem TreeFailFrame.live {m m' : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V V' : PV}
    (h : TreeFailFrame m m' pp pb sp ob inp V V') : LiveSub m m' := by
  obtain ⟨hlex, hpf, hpb, hob, hsp, hkeep, hno, hlit, _⟩ := h
  intro x hxmeta hx
  by_cases hxpp : x = pp
  · subst x; have : m' pp = some V'.enc := hlex.1; rw [this]; simp
  by_cases hxpb : x = pb
  · subst x; rw [hpb]; exact hx
  by_cases hxsp : x = sp
  · subst x; obtain ⟨b, hb, _⟩ := hsp; rw [hb]; simp
  by_cases hxob : x = ob
  · subst x; rw [hob]; exact hx
  have hnot : x ∉ [pp, pb, sp, ob] := by simp [hxpp, hxpb, hxsp, hxob]
  have hmx : m' x = m x := hkeep x hnot hxmeta hx
  rw [hmx]; exact hx

end GlTF.C.Proofs
