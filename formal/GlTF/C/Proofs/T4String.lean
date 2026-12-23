/-
  T4: `tg3json__parse_string_raw` (fid 81) refines `Json.parseStringRaw`.
-/
import GlTF.C.Proofs.T4StrEsc
import GlTF.C.Proofs.T4StrFail

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Invariants -/

/-- The fields `parse_string_raw` never writes (besides `cur`/buffer/`ucp`/`alloc`). -/
def PSame (V W : PV) : Prop :=
  W.err = V.err ∧ W.endp = V.endp ∧ W.dl = V.dl ∧ W.bud = V.bud ∧ W.maxs = V.maxs ∧
  W.maxstr = V.maxstr ∧ W.pf = V.pf ∧ W.tot = V.tot

theorem PSame.trans {U V W : PV} (h1 : PSame U V) (h2 : PSame V W) : PSame U W := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8⟩

theorem PSame.refl (V : PV) : PSame V V := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem psr_same_bufOnly {V V' : PV} (h : BufOnly V V') : PSame V V' := by
  unfold BufOnly at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]

theorem psr_same_escOnly {V V' : PV} (h : EscOnly V V') : PSame V V' := by
  unfold EscOnly at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]

theorem psr_cur_bufOnly {V V' : PV} (h : BufOnly V V') : V'.cur = V.cur := by
  unfold BufOnly at h; rw [h]

/-- The loop invariant on memory, relative to the call's entry memory `m`. -/
def PInv (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (mi : Mem) (Vi : PV) (acc : Bytes) :
    Prop :=
  LexCtx mi pp pb inp Vi ∧ BufAt mi pp pb Vi acc ∧ PSame V Vi ∧ Keep m mi [pp] ∧
  NoNew m mi (sbId Vi) ∧ (∀ x ∈ sbId Vi, m x = none)

/-- The two out-parameter stores, allowing `ob1 = ob2` at disjoint offsets. -/
def OutWrites (m' : Mem) (ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block) (p len : Nat) : Prop :=
  if h : ob1 = ob2 then
    ∃ blk', m' ob1 = some (splice (splice blk' o1 (encodeLE 8 p)) o2 (encodeLE 8 len)) ∧ blk' = blk1
  else
    m' ob1 = some (splice blk1 o1 (encodeLE 8 p)) ∧
    m' ob2 = some (splice blk2 o2 (encodeLE 8 len))

/-- The call's postcondition (everything but the execution). -/
def PPost (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (blk1 blk2 : Block) (r : Nat) (m' : Mem) (V' : PV) : Prop :=
  LexCtx m' pp pb inp V' ∧ ErrOK pb V' ∧
      V'.sbuf = 0 ∧ V'.slen = 0 ∧ V'.scap = 0 ∧
      V'.endp = V.endp ∧ V'.dl = V.dl ∧ V'.bud = V.bud ∧ V'.maxs = V.maxs ∧
      V'.maxstr = V.maxstr ∧ (V'.pf = V.pf ∧ V'.tot = V.tot) ∧
      Keep m m' [pp, ob1, ob2] ∧
      (parseStringRaw (List.drop k0 (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (parseStringRaw (List.drop k0 (List.take e inp)) = none ∨ Low m' V' inp.length) ∧
          V'.err ≠ 0 ∧ (V.err ≠ 0 → V'.err = V.err) ∧ NoNew m m' [] ∧
          m' ob1 = m ob1 ∧ m' ob2 = m ob2 ∧ (∃ k, k ≤ inp.length ∧ CurAt V' pb k)) ∨
       (r = 1 ∧ V'.err = V.err ∧ ∃ dec rest p,
          parseStringRaw (List.drop k0 (List.take e inp)) = some (dec, rest) ∧
          CurAt V' pb (e - rest.length) ∧
          OutWrites m' ob1 o1 ob2 o2 blk1 blk2 p dec.length ∧
          OutStr m m' dec p))

/-! ### Small facts -/

theorem psr_slen {m : Mem} {pp pb : Nat} {V : PV} {acc : Bytes} (h : BufAt m pp pb V acc) :
    V.slen = acc.length := by
  rcases h with ⟨_, h2, _, rfl⟩ | ⟨sb, sblk, _, _, _, _, _, _, _, h, _⟩
  · simpa using h2
  · exact h

theorem psr_sbId_mem {V : PV} {x : Nat} (h : x ∈ sbId V) : V.sbuf ≠ 0 ∧ x = pkBlock V.sbuf := by
  unfold sbId at h
  split at h
  · simp at h
  · simp at h; exact ⟨by assumption, h⟩

theorem pkBlock_pack (sb : Nat) : pkBlock (ptrPack (.ptr sb 0)) = sb := by
  show (1 + sb * 4294967296 + 0 - 1) / 4294967296 = sb
  omega

/-- A buffer block is never `pp`, `pb` or the metadata block. -/
theorem psr_sb_ne {m : Mem} {pp pb : Nat} {V : PV} {acc : Bytes} (h : BufAt m pp pb V acc)
    {x : Nat} (hx : x ∈ sbId V) :
    x ≠ pp ∧ x ≠ pb ∧ x ≠ allocMetaBlockId ∧ (m x).isSome := by
  obtain ⟨hs, rfl⟩ := psr_sbId_mem hx
  rcases h with ⟨h0, _⟩ | ⟨sb, sblk, h1, _, h3, h4, h5, h6, _⟩
  · exact absurd h0 hs
  · rw [h1, pkBlock_pack]; exact ⟨h4, h5, h6, by simp [h3]⟩

theorem psr_allocInv_upd {m : Mem} {b : Nat} {blk : Block} (hA : AllocInv m)
    (hb : (m b).isSome) (hm : b ≠ allocMetaBlockId) : AllocInv (m.upd b blk) := by
  obtain ⟨nx, rm, h1, h2, h3⟩ := hA
  refine ⟨nx, rm, ?_, h2, ?_⟩
  · have : (m.upd b blk) allocMetaBlockId = m allocMetaBlockId :=
      Mem.upd_ne _ _ (Ne.symm hm)
    simp only [readAllocMeta, this]; exact h1
  · intro k hk hkm
    by_cases hkb : k = b
    · subst hkb; have := h3 k hk hkm; simp [this] at hb
    · rw [Mem.upd_ne _ _ hkb]; exact h3 k hk hkm

/-! ### Composition -/

theorem psr_step {m mi mi' : Mem} {pp pb : Nat} {inp : Bytes} {V Vi Vi' : PV} {acc acc' : Bytes}
    (hI : PInv m pp pb inp V mi Vi acc) (hC : LexCtx mi' pp pb inp Vi')
    (hB : BufAt mi' pp pb Vi' acc') (hS : PSame Vi Vi') (hK : Keep mi mi' (pp :: sbId Vi))
    (hN : NoNew mi mi' (sbId Vi')) (hF : BufFresh mi mi' Vi Vi') :
    PInv m pp pb inp V mi' Vi' acc' := by
  obtain ⟨_, _, hS0, hK0, hN0, hF0⟩ := hI
  refine ⟨hC, hB, hS0.trans hS, ?_, ?_, ?_⟩
  · intro x hx hxm hxs
    have hxp : x ≠ pp := by simpa using hx
    have hxi : x ∉ sbId Vi := by
      intro h; have := hF0 x h; rw [this] at hxs; simp at hxs
    have e1 := hK0 x hx hxm hxs
    rw [← e1] at hxs
    rw [hK x (by simp [hxp, hxi]) hxm hxs, e1]
  · intro x hx hxm hxs
    by_cases hxi : x ∈ sbId Vi
    · exact hF.2 x hxi hxs
    · exact hN x (hN0 x hx hxm hxi) hxm hxs
  · intro x hx
    by_cases hxi : x ∈ sbId Vi
    · exact hF0 x hxi
    · have h1 := hF.1 x hx hxi
      obtain ⟨hxp, _, hxm, _⟩ := psr_sb_ne hB hx
      cases hmx : m x with
      | none => rfl
      | some b =>
        have := hK0 x (by simp [hxp]) hxm (by simp [hmx])
        rw [h1, hmx] at this; cases this

/-- Writing the parser block keeps the invariant. -/
theorem psr_inv_upd {m mi : Mem} {pp pb : Nat} {inp : Bytes} {V Vi W : PV} {acc : Bytes}
    (hI : PInv m pp pb inp V mi Vi acc) (hW : W.WF) (hS : PSame Vi W) (h1 : W.sbuf = Vi.sbuf)
    (h2 : W.slen = Vi.slen) (h3 : W.scap = Vi.scap)
    (h4 : W.alloc = Vi.alloc := by rfl) :
    PInv m pp pb inp V (mi.upd pp W.enc) W acc := by
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, hB, hS0, hK0, hN0, hF0⟩ := hI
  have hsb : sbId W = sbId Vi := by simp [sbId, h1]
  refine ⟨⟨by simp, hW, by rw [Mem.upd_ne _ _ (Ne.symm c4)]; exact c3, c4, c5, c6, c7, c8,
    sbA_AV_upd c9 (by simp [c1]) c5 h4 hS.2.2.2.2.2.2.2⟩, ?_, hS0.trans hS, ?_, ?_, ?_⟩
  · rcases hB with ⟨b1, b2, b3, b4⟩ | ⟨sb, sblk, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    · exact Or.inl ⟨h1 ▸ b1, h2 ▸ b2, h3 ▸ b3, b4⟩
    · refine Or.inr ⟨sb, sblk, h1 ▸ b1, b2, by rw [Mem.upd_ne _ _ b4]; exact b3, b4, b5, b6,
        h3 ▸ b7, h2 ▸ b8, b9⟩
  · intro x hx hxm hxs
    have hxp : x ≠ pp := by simpa using hx
    rw [Mem.upd_ne _ _ hxp]; exact hK0 x hx hxm hxs
  · intro x hx hxm hxs
    rw [hsb] at hxs
    have := hN0 x hx hxm hxs
    by_cases hxp : x = pp
    · subst hxp; rw [c1] at this; cases this
    · rw [Mem.upd_ne _ _ hxp]; exact this
  · rw [hsb]; exact hF0

/-! ### Code pieces -/

def psFAIL : Stmt := .seq (.call none 80 [(.var 0)]) (.ret (some (.const (.int ⟨32, true⟩ 0))))
def psCUR : Expr := .load .ptr (.field (.var 0) 0)
def psEND : Expr := .load .ptr (.field (.var 0) 8)
def psADV : Stmt := .store .ptr (.field (.var 0) 0) (.index psCUR (.const (.int ⟨32, true⟩ 1)) 1)
def psIsQ : Expr :=
  .bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5)) (.const (.int ⟨32, true⟩ 34))
def psIsB : Expr :=
  .bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5)) (.const (.int ⟨32, true⟩ 92))
def psMAXC : Expr :=
  .land (.load (.int ⟨64, false⟩) (.field (.var 0) 48))
    (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 80)) (.var 6))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 48)))
def psMAX : Stmt := .ite psMAXC psFAIL .skip
def psOK : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 4)) psFAIL .skip
def psQRET : Stmt :=
  .seq (.store .ptr (.var 1) (.load .ptr (.field (.var 0) 72)))
  (.seq (.store (.int ⟨64, false⟩) (.var 2) (.load (.int ⟨64, false⟩) (.field (.var 0) 80)))
  (.seq (.store .ptr (.field (.var 0) 72) (.const .null))
  (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.ret (some (.const (.int ⟨32, true⟩ 1))))))))
def psQUOTE : Stmt := .ite psIsQ psQRET .skip
def psENDCHK : Stmt := .ite (.bin .ge none psCUR psEND) psFAIL .skip
def psESC : Stmt :=
  .seq (.call (some 4) 79 [(.var 0)]) (.seq psOK (.seq psADV (.seq (.set 3 psCUR) .cont)))
def psPEND : Expr := .cast ⟨64, false⟩ (.bin .sub none psCUR (.var 3))
def psQB : Stmt :=
  .seq (.set 6 psPEND) (.seq psMAX (.seq (.call (some 4) 76 [(.var 0), (.var 3), (.var 6)])
    (.seq psOK (.seq psADV (.seq psQUOTE (.seq psENDCHK psESC))))))
def psCTRL : Stmt :=
  .ite (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 32)))
    psFAIL .skip
def psREST : Stmt := .seq (.ite (.lor psIsQ psIsB) psQB .skip) (.seq psCTRL psADV)
def psBODY : Stmt :=
  .ite (.bin .lt none psCUR psEND)
    (.seq (.set 5 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) psCUR))) psREST) .brk

theorem psr_loop_eq : Gen.tg3json__parse_string_raw_loop0 = .loop psBODY .skip := rfl

theorem psr_body_eq : Gen.tg3json__parse_string_raw.body =
    .seq (.store .ptr (.field (.var 0) 72) (.const .null))
    (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
    (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
    (.seq (.ite (.lor (.bin .ge none psCUR psEND)
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) psCUR))
          (.const (.int ⟨32, true⟩ 34))))
      (.seq (.call none 74 [(.var 0), psCUR]) (.ret (some (.const (.int ⟨32, true⟩ 0))))) .skip)
    (.seq psADV (.seq (.set 3 psCUR)
    (.seq Gen.tg3json__parse_string_raw_loop0 psFAIL)))))) := rfl

/-! ### Expression steps -/

theorem psr_evF {lc : Locals} {m : Mem} {rr : Bool} {pp : Nat} {V : PV} (o : Nat)
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (ho : o ≤ 104) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) o) (.ptr pp o) :=
  evField0 h0 hpp (by simp; omega)

theorem psr_evCur {lc : Locals} {m : Mem} {rr : Bool} {pp pb k : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (hW : V.WF) (hc : CurAt V pb k)
    (hpb : pb < 4294967295) (hk : k < 4294967296) :
    EvE Gen.prog ⟨lc, m, rr⟩ psCUR (.ptr pb k) :=
  evLoadPtrK (psr_evF 0 h0 hpp (by omega)) hpp (by rw [← hc]; exact PV.fld_cur hW) hpb hk

theorem psr_evEnd {lc : Locals} {m : Mem} {rr : Bool} {pp pb e : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (hW : V.WF) (hc : EndAt V pb e)
    (hpb : pb < 4294967295) (hk : e < 4294967296) :
    EvE Gen.prog ⟨lc, m, rr⟩ psEND (.ptr pb e) :=
  evLoadPtrK (psr_evF 8 h0 hpp (by omega)) hpp (by rw [← hc]; exact PV.fld_endp hW) hpb hk

theorem psr_castU8 (n : Nat) (hn : n < 256) :
    evalCast ⟨8, false⟩ (.int IntTy.i8 n) = .ok (.int ⟨8, false⟩ n) := by
  simp only [evalCast, IntTy.i8, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  split <;> simp <;> omega

theorem psr_evByte {lc : Locals} {m : Mem} {pp pb k : Nat} {V : PV} {inp : Bytes} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (hW : V.WF) (hc : CurAt V pb k)
    (hpb : pb < 4294967295) (hmb : m pb = some inp) (hk : k < inp.length)
    (hlen : inp.length < 4294967296) (hck : inp[k]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) psCUR))
      (.int ⟨8, false⟩ c.toNat) :=
  EvE.cast (EvE.load (psr_evCur h0 hpp hW hc hpb (by omega)) (load_i8_byte m pb inp k c hmb hk hck))
    (psr_castU8 _ (UInt8.toNat_lt c))

theorem psr_evEqC {lc : Locals} {m : Mem} {n : Nat} (K : Nat) (h5 : lc 5 = some (.int ⟨8, false⟩ n))
    (hn : n < 256) (hK : K < 256) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5)) (.const (.int ⟨32, true⟩ K)))
      (boolVal (decide (n = K))) := by
  refine EvE.bin (EvE.cast (va := .int ⟨8, false⟩ n) (v := .int ⟨32, true⟩ n) (EvE.var h5)
    (by simp [evalCast, IntTy.modulus]; omega)) (EvE.const _) ?_
  have e1 : IntTy.toInt ⟨32, true⟩ n = n := by simp [IntTy.toInt]; omega
  have e2 : IntTy.toInt ⟨32, true⟩ K = K := by simp [IntTy.toInt]; omega
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
  simp [e1, e2, Int.natCast_inj]

theorem psr_evLtC {lc : Locals} {m : Mem} {n : Nat} (h5 : lc 5 = some (.int ⟨8, false⟩ n))
    (hn : n < 256) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 32)))
      (boolVal (decide (n < 32))) :=
  EvE.bin (EvE.cast (va := .int ⟨8, false⟩ n) (v := .int IntTy.u32 n) (EvE.var h5)
    (by simp [evalCast, IntTy.modulus, IntTy.u32]; omega)) (EvE.const _)
    (evalBin_lt_u32 n 32 (by omega) (by decide))

theorem psr_evLnot {lc : Locals} {m : Mem} {r : Nat} (h4 : lc 4 = some (.int IntTy.i32 r)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal (decide (r = 0))) :=
  EvE.un (EvE.var h4) (by
    by_cases hr : r = 0
    · simp [evalUn, truthy, hr]
    · have : (r != 0) = true := by simpa using hr
      simp [evalUn, truthy, hr, this])

theorem psr_evPend {s : State} {pb k st : Nat} (hc : EvE Gen.prog s psCUR (.ptr pb k))
    (h3 : s.locals 3 = some (.ptr pb st)) (hle : st ≤ k) (hk : k < 4294967296) :
    EvE Gen.prog s psPEND (.int IntTy.u64 (k - st)) := by
  refine EvE.cast (EvE.bin hc (EvE.var h3) (by simp [evalBin, isPtr, ptrDiff]; rfl)) ?_
  have hw : IntTy.i64.wrap ((k : Int) - (st : Int)) = k - st := by
    simp only [IntTy.wrap, IntTy.i64, IntTy.modulus]; omega
  rw [hw]
  simp only [evalCast, IntTy.i64, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u64]
  simp; omega

theorem psr_adv {lc : Locals} {m : Mem} {pp pb k : Nat} {V : PV} {inp : Bytes}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (hW : V.WF) (hc : CurAt V pb k)
    (hpb : pb < 4294967295) (hmb : m pb = some inp) (hk : k + 1 ≤ inp.length)
    (hlen : inp.length < 4294967296) :
    ExS Gen.prog ⟨lc, m, false⟩ psADV .normal
      ⟨lc, m.upd pp { V with cur := ptrPack (.ptr pb (k + 1)) }.enc, false⟩ := by
  have hi : EvE Gen.prog ⟨lc, m, false⟩ (.index psCUR (.const (.int ⟨32, true⟩ 1)) 1)
      (.ptr pb (k + 1)) := by
    refine EvE.index (psr_evCur h0 hpp hW hc hpb (by omega)) (EvE.const _) ?_
    simp [ptrAdd, hmb, IntTy.toInt]
    refine ⟨by omega, by omega⟩
  have := exs_store_ptr (o := 0) h0 hpp (by simp) hi
  rwa [PV.splice_cur] at this

theorem psr_WF_cur {V : PV} (hW : V.WF) {pb k : Nat} (hpb : pb < 4294967295) (hk : k < 4294967296) :
    ({ V with cur := ptrPack (.ptr pb k) } : PV).WF := by
  obtain ⟨_, h⟩ := hW
  exact ⟨ptrPack_lt2 hpb hk, h⟩

/-! ### Black boxes, strengthened -/

/-- `sbuf_append_call` plus `BufFresh`. -/
def AppendSpecS : Prop :=
  ∀ (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (s len : Nat),
    LexCtx m pp pb inp V → BufAt m pp pb V acc →
    s + len ≤ inp.length → acc.length + len ≤ inp.length →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .ptr pb s, .int IntTy.u64 len] →
    ∃ r m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 76 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ List.take len (List.drop s inp)))

/-- `str_escape_call` plus `BufFresh`. -/
def EscSpecS : Prop :=
  ∀ (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (k e : Nat),
    LexCtx m pp pb inp V → BufAt m pp pb V acc →
    CurAt V pb k → EndAt V pb e → k < e → e ≤ inp.length →
    acc.length ≤ inp.length →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0] →
    ∃ r m' V' acc' k', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 79 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ EscOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      CurAt V' pb k' ∧ k ≤ k' ∧ k' < e ∧
      (escDecode (List.drop k (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (escDecode (List.drop k (List.take e inp)) = none ∨ Low m' V' inp.length)) ∨
       (r = 1 ∧ ∃ out, escDecode (List.drop k (List.take e inp)) =
          some (out, List.drop (k' + 1) (List.take e inp)) ∧ acc' = acc ++ out ∧
          out.length ≤ k' + 1 - k))

/-! ### The failure exit `str_fail(parser); return 0;` -/

theorem psr_keep_pp {m mi m' : Mem} {pp : Nat} {Vi : PV} (hK : Keep m mi [pp])
    (hF : ∀ x ∈ sbId Vi, m x = none) (hK' : Keep mi m' (pp :: sbId Vi)) : Keep m m' [pp] := by
  intro x hx hxm hxs
  have hxp : x ≠ pp := by simpa using hx
  have hxi : x ∉ sbId Vi := by
    intro h; have := hF x h; rw [this] at hxs; simp at hxs
  have e1 := hK x hx hxm hxs
  rw [← e1] at hxs
  rw [hK' x (by simp [hxp, hxi]) hxm hxs, e1]

theorem psr_keep3 {m m' : Mem} {pp ob1 ob2 : Nat} (hK : Keep m m' [pp]) :
    Keep m m' [pp, ob1, ob2] := by
  intro x hx hxm hxs
  exact hK x (by simp at hx ⊢; exact hx.1) hxm hxs

theorem psr_errOK_same {pb : Nat} {V Vi : PV} (hE : ErrOK pb V) (hS : PSame V Vi) : ErrOK pb Vi := by
  unfold ErrOK; rw [hS.1]; exact hE

theorem psr_fail (lc : Locals) (m mi : Mem) (pp pb : Nat) (inp : Bytes) (V Vi : PV) (acc : Bytes)
    (k k0 e ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block)
    (hI : PInv m pp pb inp V mi Vi acc) (hE : ErrOK pb V) (hcur : CurAt Vi pb k)
    (hk : k ≤ inp.length) (h0 : lc 0 = some (.ptr pp 0))
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId)
    (hbad : parseStringRaw (List.drop k0 (List.take e inp)) = none ∨ Low mi Vi inp.length) :
    ∃ m' V', ExS Gen.prog ⟨lc, mi, false⟩ psFAIL (.ret (some (.int IntTy.i32 0))) ⟨lc, m', false⟩ ∧
      PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 0 m' V' := by
  obtain ⟨hC, hB, hS, hK, hN, hF⟩ := hI
  have hEi := psr_errOK_same hE hS
  obtain ⟨m', hx, hC', hK', hN', hfree, hmt⟩ := str_fail_call lc mi [.var 0] pp pb inp Vi acc k hC hB
    hEi hcur hk (EvArgs.cons (EvE.var h0) EvArgs.nil)
  have hKp := psr_keep_pp hK hF hK'
  have hpbL : pb < 4294967295 := hC.2.2.2.2.2.2.1
  have hlen : inp.length < 4294967296 := hC.2.2.2.2.2.2.2.1
  refine ⟨m', _, ExS.seq hx (ExS.ret (EvE.const _)), hC', ?_, rfl, rfl, rfl, hS.2.1, hS.2.2.1,
    hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, psr_keep3 hKp, fun _ => rfl,
    Or.inl ⟨rfl, hbad.imp id fun h => h.congr hmt, ?_, ?_, ?_, ?_, ?_, k, hk, hcur⟩⟩
  · unfold ErrOK; dsimp only
    by_cases h : Vi.err = 0
    · simp only [h, if_true]
      exact Or.inr ⟨k, hcur, hpbL, by omega⟩
    · simp only [h, if_false]; unfold ErrOK at hEi; simpa [h] using hEi
  · dsimp only
    by_cases h : Vi.err = 0
    · simp only [h, if_true]; rw [hcur]; exact ptrPack_ne_zero _ _
    · simp only [h, if_false]; exact h
  · intro hv
    dsimp only
    rw [hS.1]; simp [hv]
  · intro x hx hxm _
    by_cases hxi : x ∈ sbId Vi
    · exact hfree x hxi
    · exact hN' x (hN x hx hxm hxi) hxm (by simp)
  · exact hKp ob1 (by simp [hd1.1]) hd1.2.2 (by simp [h1])
  · exact hKp ob2 (by simp [hd2.1]) hd2.2.2 (by simp [h2])

/-! ### Slices -/

theorem psr_slice {inp : Bytes} {k e : Nat} {c : UInt8} (hk : k < e) (he : e ≤ inp.length)
    (hc : inp[k]? = some c) :
    List.drop k (List.take e inp) = c :: List.drop (k + 1) (List.take e inp) := by
  have hl : k < (List.take e inp).length := by simp; omega
  have hc' : (List.take e inp)[k] = c := by
    have : (List.take e inp)[k]? = some c := by rw [List.getElem?_take]; simp [hk, hc]
    rw [List.getElem?_eq_getElem hl] at this; exact Option.some.inj this
  rw [List.drop_eq_getElem_cons hl, hc']

theorem psr_snoc {inp : Bytes} {st k : Nat} {c : UInt8} (hst : st ≤ k) (hk : k < inp.length)
    (hc : inp[k]? = some c) :
    List.drop st (List.take (k + 1) inp) = List.drop st (List.take k inp) ++ [c] := by
  rw [List.take_succ, hc]
  simp [List.drop_append, hst, show st - min k inp.length = 0 by omega]

theorem psr_pend {inp : Bytes} {st k : Nat} (hst : st ≤ k) :
    List.drop st (List.take k inp) = List.take (k - st) (List.drop st inp) := by
  rw [List.drop_take]

theorem psr_drop_len {inp : Bytes} {k e : Nat} (he : e ≤ inp.length) :
    (List.drop k (List.take e inp)).length = e - k := by
  simp; omega

theorem psr_sbId_some {V : PV} {sb : Nat} (h : V.sbuf = ptrPack (.ptr sb 0)) : sbId V = [sb] := by
  unfold sbId; rw [h, if_neg (ptrPack_ne_zero _ _), pkBlock_pack]

theorem psr_sbId_zero {V : PV} (h : V.sbuf = 0) : sbId V = [] := by
  unfold sbId; rw [h, if_pos rfl]

/-! ### The success exit at `"` -/

theorem psr_evSbuf {lc : Locals} {mi : Mem} {pp pb : Nat} {V : PV} {acc : Bytes}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : mi pp = some V.enc) (hW : V.WF)
    (hB : BufAt mi pp pb V acc) :
    ∃ v, EvE Gen.prog ⟨lc, mi, false⟩ (.load .ptr (.field (.var 0) 72)) v ∧ ptrPack v = V.sbuf := by
  rcases hB with ⟨b1, _⟩ | ⟨sb, sblk, b1, b2, _⟩
  · refine ⟨.null, evLoadNullAt (psr_evF 72 h0 hpp (by omega)) hpp ?_, b1.symm⟩
    have := PV.fld_sbuf hW; rwa [b1] at this
  · refine ⟨.ptr sb 0, evLoadPtrK (psr_evF 72 h0 hpp (by omega)) hpp ?_ b2 (by omega), b1.symm⟩
    have := PV.fld_sbuf hW; rwa [b1] at this

theorem psr_WF_clear {V : PV} (hW : V.WF) :
    ({ V with sbuf := 0, slen := 0, scap := 0 } : PV).WF := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, _, _, a13, a14⟩ := hW
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, show W64 0 by unfold W64; omega,
    show W64 0 by unfold W64; omega, show W64 0 by unfold W64; omega, a13, a14⟩

theorem psr_quote (lc : Locals) (m mi : Mem) (pp pb : Nat) (inp : Bytes) (V Vf : PV) (acc : Bytes)
    (k k0 e ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block)
    (hI : PInv m pp pb inp V mi Vf acc) (hE : ErrOK pb V) (hcur : CurAt Vf pb (k + 1))
    (hk : k < e) (he : e ≤ inp.length) (hmpp : (m pp).isSome)
    (hspec : parseStringRaw (List.drop k0 (List.take e inp)) =
      some (acc, List.drop (k + 1) (List.take e inp)))
    (h0 : lc 0 = some (.ptr pp 0)) (hl1 : lc 1 = some (.ptr ob1 o1))
    (hl2 : lc 2 = some (.ptr ob2 o2))
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2) (ho1 : o1 + 8 ≤ blk1.length)
    (ho2 : o2 + 8 ≤ blk2.length)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId) :
    ∃ m' V', ExS Gen.prog ⟨lc, mi, false⟩ psQRET (.ret (some (.int IntTy.i32 1))) ⟨lc, m', false⟩ ∧
      PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 1 m' V' := by
  obtain ⟨⟨c1, hW, c3, c4, c5, c6, c7, c8, c9⟩, hB, hS, hK, hN, hF⟩ := hI
  have hm1 : mi ob1 = some blk1 := by rw [← h1]; exact hK ob1 (by simp [hd1.1]) hd1.2.2 (by simp [h1])
  have hm2 : mi ob2 = some blk2 := by rw [← h2]; exact hK ob2 (by simp [hd2.1]) hd2.2.2 (by simp [h2])
  obtain ⟨v, hv, hpv⟩ := psr_evSbuf h0 c1 hW hB
  -- *out_str = sbuf
  let m1 := mi.upd ob1 (splice blk1 o1 (encodeLE 8 (ptrPack v)))
  have s1 : ExS Gen.prog ⟨lc, mi, false⟩ (.store .ptr (.var 1) (.load .ptr (.field (.var 0) 72)))
      .normal ⟨lc, m1, false⟩ := ExS.store (EvE.var hl1) hv rfl (store_ptr_fld hm1 ho1 v)
  have m1pp : m1 pp = some Vf.enc := by simp [m1, Mem.upd_ne _ _ (Ne.symm hd1.1), c1]
  let blk2s : Block :=
    if ob1 = ob2 then splice blk1 o1 (encodeLE 8 (ptrPack v)) else blk2
  have hm1o2 : m1 ob2 = some blk2s := by
    by_cases hsame : ob1 = ob2
    · have hif : blk2s = splice blk1 o1 (encodeLE 8 (ptrPack v)) := by simp [blk2s, hsame]
      rw [hif]
      change (mi.upd ob1 (splice blk1 o1 (encodeLE 8 (ptrPack v)))) ob2 =
        some (splice blk1 o1 (encodeLE 8 (ptrPack v)))
      rw [← hsame]
      exact Mem.upd_same _ _ _
    · have hif : blk2s = blk2 := by simp [blk2s, hsame]
      rw [hif]
      simp [m1, Mem.upd_ne _ _ (Ne.symm hsame), hm2]
  have ho2s : o2 + 8 ≤ blk2s.length := by
    by_cases hsame : ob1 = ob2
    · have h1' : m ob2 = some blk1 := by simpa [hsame] using h1
      have hb12 : blk1 = blk2 := Option.some.inj (h1'.symm.trans h2)
      have hif : blk2s = splice blk1 o1 (encodeLE 8 (ptrPack v)) := by simp [blk2s, hsame]
      rw [hif]
      have hsl' : (splice blk1 o1 (encodeLE 8 (ptrPack v))).length = blk1.length :=
        splice_length blk1 o1 _ (by simpa using ho1)
      rw [hsl']
      rw [hb12]
      exact ho2
    · have hif : blk2s = blk2 := by simp [blk2s, hsame]
      rw [hif]; exact ho2
  -- *out_len = slen
  let m2 := m1.upd ob2 (splice blk2s o2 (encodeLE 8 Vf.slen))
  have s2 : ExS Gen.prog ⟨lc, m1, false⟩
      (.store (.int ⟨64, false⟩) (.var 2) (.load (.int ⟨64, false⟩) (.field (.var 0) 80)))
      .normal ⟨lc, m2, false⟩ :=
    ExS.store (EvE.var hl2) (evLoadFld (psr_evF 80 h0 m1pp (by omega)) m1pp (PV.fld_slen hW)) rfl
      (store_u64_fld hm1o2 ho2s Vf.slen)
  have m2pp : m2 pp = some Vf.enc := by simp [m2, Mem.upd_ne _ _ (Ne.symm hd2.1), m1pp]
  -- sbuf = NULL; slen = 0; scap = 0
  have s3 : ExS Gen.prog ⟨lc, m2, false⟩ (.store .ptr (.field (.var 0) 72) (.const .null))
      .normal ⟨lc, m2.upd pp ({ Vf with sbuf := 0 } : PV).enc, false⟩ := by
    have := exs_store_ptr (o := 72) h0 m2pp (by simp) (EvE.const (s := ⟨lc, m2, false⟩) .null)
    rwa [show ptrPack Val.null = 0 from rfl, PV.splice_sbuf] at this
  have s4 : ExS Gen.prog ⟨lc, m2.upd pp ({ Vf with sbuf := 0 } : PV).enc, false⟩
      (.store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lc, m2.upd pp ({ Vf with sbuf := 0, slen := 0 } : PV).enc, false⟩ := by
    have := exs_store_u64 (o := 80) (v := 0) h0 (Mem.upd_same _ _ _) (by simp)
      (EvE.cast (s := ⟨lc, m2.upd pp ({ Vf with sbuf := 0 } : PV).enc, false⟩) (EvE.const (.int IntTy.i32 0)) (v := .int IntTy.u64 0) rfl)
    rwa [PV.splice_slen, Mem.upd_upd] at this
  have s5 : ExS Gen.prog ⟨lc, m2.upd pp ({ Vf with sbuf := 0, slen := 0 } : PV).enc, false⟩
      (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lc, m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc, false⟩ := by
    have := exs_store_u64 (o := 88) (v := 0) h0 (Mem.upd_same _ _ _) (by simp)
      (EvE.cast (s := ⟨lc, m2.upd pp ({ Vf with sbuf := 0, slen := 0 } : PV).enc, false⟩) (EvE.const (.int IntTy.i32 0)) (v := .int IntTy.u64 0) rfl)
    rwa [PV.splice_scap, Mem.upd_upd] at this
  have hx : ExS Gen.prog ⟨lc, mi, false⟩ psQRET (.ret (some (.int IntTy.i32 1)))
      ⟨lc, m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc, false⟩ :=
    ExS.seq s1 (ExS.seq s2 (ExS.seq s3 (ExS.seq s4 (ExS.seq s5 (ExS.ret (EvE.const _))))))
  -- the final memory, pointwise
  have hmx : ∀ x, x ≠ pp → x ≠ ob1 → x ≠ ob2 → (m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc) x = mi x := by
    intro x a b c; simp [m2, m1, Mem.upd_ne _ _ a, Mem.upd_ne _ _ b, Mem.upd_ne _ _ c]
  have hpbL : pb < 4294967295 := c7
  have hlen : inp.length < 4294967296 := c8
  have hsl := psr_slen hB
  have hOW : OutWrites (m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc)
      ob1 o1 ob2 o2 blk1 blk2 Vf.sbuf acc.length := by
    unfold OutWrites
    by_cases hsame : ob1 = ob2
    · rw [dif_pos hsame]
      refine ⟨blk1, ?_, rfl⟩
      have hF1 : (m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc) ob1 = m2 ob1 :=
        Mem.upd_ne _ _ hd1.1
      have hF2 : m2 ob2 = some (splice blk2s o2 (encodeLE 8 Vf.slen)) :=
        Mem.upd_same m1 ob2 (splice blk2s o2 (encodeLE 8 Vf.slen))
      have hF3 : m2 ob1 = m2 ob2 := by rw [hsame]
      have hb2s : blk2s = splice blk1 o1 (encodeLE 8 (ptrPack v)) := by simp [blk2s, hsame]
      rw [hF1, hF3, hF2, hb2s, hpv, hsl]
    · rw [dif_neg hsame]
      have hb2s : blk2s = blk2 := by simp [blk2s, hsame]
      refine ⟨?_, ?_⟩
      · have hF1 : (m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc) ob1 = m2 ob1 :=
          Mem.upd_ne _ _ hd1.1
        have hF2 : m2 ob1 = m1 ob1 :=
          Mem.upd_ne m1 (splice blk2s o2 (encodeLE 8 Vf.slen)) hsame
        have hF3 : m1 ob1 = some (splice blk1 o1 (encodeLE 8 (ptrPack v))) :=
          Mem.upd_same mi ob1 (splice blk1 o1 (encodeLE 8 (ptrPack v)))
        rw [hF1, hF2, hF3, hpv]
      · have hF1 : (m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc) ob2 = m2 ob2 :=
          Mem.upd_ne _ _ hd2.1
        have hF2 : m2 ob2 = some (splice blk2s o2 (encodeLE 8 Vf.slen)) :=
          Mem.upd_same m1 ob2 (splice blk2s o2 (encodeLE 8 Vf.slen))
        rw [hF1, hF2, hb2s, hsl]
  refine ⟨m2.upd pp ({ Vf with sbuf := 0, slen := 0, scap := 0 } : PV).enc, { Vf with sbuf := 0, slen := 0, scap := 0 }, hx, ?_⟩
  unfold PPost
  refine ⟨⟨by simp, psr_WF_clear hW, ?_, c4, c5, c6, c7, c8, ?_⟩,
    psr_errOK_same hE hS, rfl, rfl, rfl, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1,
    hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, ?_, fun h => absurd (hspec.symm.trans h) (by simp),
    Or.inr ⟨rfl, hS.1, acc, List.drop (k + 1) (List.take e inp), Vf.sbuf, hspec, ?_, hOW, ?_⟩⟩
  · rw [hmx pb (Ne.symm c4) (Ne.symm hd1.2.1) (Ne.symm hd2.2.1)]; exact c3
  · exact sbA_AV_upd (V := Vf) (sbA_AV_upd (V := Vf) (sbA_AV_upd c9 (by simp [hm1]) hd1.2.2)
      (by simp [hm1o2]) hd2.2.2) (by simp [m2pp]) c5
  · intro x hx' hxm hxs
    simp at hx'
    rw [hmx x hx'.1 hx'.2.1 hx'.2.2]; exact hK x (by simp [hx'.1]) hxm hxs
  · show { Vf with sbuf := 0, slen := 0, scap := 0 }.cur = ptrPack (.ptr pb (e - _))
    rw [psr_drop_len he, show e - (e - (k + 1)) = k + 1 by omega]; exact hcur
  · rcases hB with ⟨b1, b2, b3, b4⟩ | ⟨sb, sblk, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    · subst b4
      refine Or.inl ⟨rfl, b1, ?_⟩
      intro x hx' hxm _
      have hxp : x ≠ pp := by rintro rfl; rw [hx'] at hmpp; simp at hmpp
      have hx1 : x ≠ ob1 := by rintro rfl; rw [hx'] at h1; cases h1
      have hx2 : x ≠ ob2 := by rintro rfl; rw [hx'] at h2; cases h2
      rw [hmx x hxp hx1 hx2]; exact hN x hx' hxm (by rw [psr_sbId_zero b1]; simp)
    · have hsb := psr_sbId_some b1
      have hfs : m sb = none := hF sb (by rw [hsb]; simp)
      have hs1 : sb ≠ ob1 := by rintro rfl; rw [hfs] at h1; cases h1
      have hs2 : sb ≠ ob2 := by rintro rfl; rw [hfs] at h2; cases h2
      refine Or.inr ⟨sb, sblk, b1, b2, hfs, b6, by rw [hmx sb b4 hs1 hs2]; exact b3, b9, ?_⟩
      intro x hx' hxm hxs
      have hxp : x ≠ pp := by rintro rfl; rw [hx'] at hmpp; simp at hmpp
      have hx1 : x ≠ ob1 := by rintro rfl; rw [hx'] at h1; cases h1
      have hx2 : x ≠ ob2 := by rintro rfl; rw [hx'] at h2; cases h2
      rw [hmx x hxp hx1 hx2]; exact hN x hx' hxm (by rw [hsb]; exact hxs)

/-! ### The loop -/

/-- Facts fixed for the whole call. -/
def PG (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (e ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block) :
    Prop :=
  ErrOK pb V ∧ EndAt V pb e ∧ e ≤ inp.length ∧ (m pp).isSome ∧ m ob1 = some blk1 ∧
  m ob2 = some blk2 ∧ o1 + 8 ≤ blk1.length ∧ o2 + 8 ≤ blk2.length ∧
  (ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId) ∧ (ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId)

/-- The loop invariant at the head of an iteration: `cur = k`, `start = st`. -/
def PL (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (lc : Locals) (mi : Mem) (Vi : PV) (acc : Bytes) (k st : Nat) : Prop :=
  lc 0 = some (.ptr pp 0) ∧ lc 1 = some (.ptr ob1 o1) ∧ lc 2 = some (.ptr ob2 o2) ∧
  lc 3 = some (.ptr pb st) ∧ PInv m pp pb inp V mi Vi acc ∧ CurAt Vi pb k ∧
  k0 + 1 ≤ st ∧ st ≤ k ∧ k ≤ e ∧ acc.length ≤ st ∧
  parseStringRaw (List.drop k0 (List.take e inp)) =
    stringLoop (acc ++ List.drop st (List.take k inp)) (List.drop k (List.take e inp))

theorem psr_endAt {V W : PV} {pb e : Nat} (hS : PSame V W) (h : EndAt V pb e) : EndAt W pb e := by
  unfold EndAt; rw [hS.2.1]; exact h

theorem psr_same_cur (V : PV) (v : Nat) : PSame V { V with cur := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem psr_bool_true {a b : Prop} [Decidable a] [Decidable b] (ha : a) (hb : b) :
    (decide a && decide b) = true := by simp [ha, hb]

theorem psr_bool_false {a b : Prop} [Decidable a] [Decidable b] (h : ¬ (a ∧ b)) :
    (decide a && decide b) = false := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- The `"`/`\` branch. -/
theorem psr_qb (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (blk1 blk2 : Block) (hG : PG m pp pb inp V e ob1 o1 ob2 o2 blk1 blk2)
    (hApp : AppendSpecS) (hEsc : EscSpecS)
    (lc : Locals) (mi : Mem) (Vi : PV) (acc : Bytes) (k st : Nat) (c : UInt8)
    (hP : PL m pp pb inp V k0 e ob1 o1 ob2 o2 lc mi Vi acc k st)
    (h5 : lc 5 = some (.int ⟨8, false⟩ c.toNat)) (hk : k < e) (hc : inp[k]? = some c)
    (hqb : c = 0x22 ∨ c = 0x5C) :
    (∃ r lc' m' V', ExS Gen.prog ⟨lc, mi, false⟩ psQB (.ret (some (.int IntTy.i32 r)))
        ⟨lc', m', false⟩ ∧ PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 r m' V') ∨
    (∃ lc' m' V' acc' k', ExS Gen.prog ⟨lc, mi, false⟩ psQB .cont ⟨lc', m', false⟩ ∧
        PL m pp pb inp V k0 e ob1 o1 ob2 o2 lc' m' V' acc' k' k' ∧ k < k') := by
  obtain ⟨hE, hEnd, he, hmpp, h1, h2, ho1, ho2, hd1, hd2⟩ := hG
  obtain ⟨l0, l1, l2, l3, hI, hcur, hst1, hst2, hke, hacc, hspec⟩ := hP
  have hI' := hI
  obtain ⟨⟨c1, hW, c3, c4, c5, c6, c7, c8, c9⟩, hB, hS, hK, hN, hF⟩ := hI'
  have hcurE := psr_evCur (rr := false) l0 c1 hW hcur c7 (by omega)
  have hpend := psr_evPend (s := ⟨lc, mi, false⟩) hcurE l3 hst2 (by omega)
  let lc6 := lc.upd 6 (.int IntTy.u64 (k - st))
  have s6 : ExS Gen.prog ⟨lc, mi, false⟩ (.set 6 psPEND) .normal ⟨lc6, mi, false⟩ := ExS.set hpend
  have l60 : lc6 0 = some (.ptr pp 0) := by simp [lc6, Locals.upd_ne _ _ (by decide : (0:Nat) ≠ 6), l0]
  have l63 : lc6 3 = some (.ptr pb st) := by simp [lc6, Locals.upd_ne _ _ (by decide : (3:Nat) ≠ 6), l3]
  have l66 : lc6 6 = some (.int IntTy.u64 (k - st)) := by simp [lc6]
  have hslen := psr_slen hB
  have hW7 : W64 Vi.maxstr := hW.2.2.2.2.2.2.1
  have hW11 : W64 Vi.slen := hW.2.2.2.2.2.2.2.2.2.2.1
  unfold W64 at hW7 hW11
  have hmaxc : EvE Gen.prog ⟨lc6, mi, false⟩ psMAXC
      (boolVal (decide (Vi.maxstr ≠ 0) && decide (Vi.slen + (k - st) > Vi.maxstr))) :=
    evLandU64 (evLoadFld (psr_evF 48 l60 c1 (by omega)) c1 (PV.fld_maxstr hW))
      (aevGtU64 (aevAddU64 (evLoadFld (psr_evF 80 l60 c1 (by omega)) c1 (PV.fld_slen hW))
        (EvE.var l66) hW11 (by omega) (by omega))
        (evLoadFld (psr_evF 48 l60 c1 (by omega)) c1 (PV.fld_maxstr hW)) (by omega) hW7)
  by_cases hmx : Vi.maxstr ≠ 0 ∧ Vi.slen + (k - st) > Vi.maxstr
  · left
    rw [psr_bool_true hmx.1 hmx.2] at hmaxc
    obtain ⟨m', V', hx, hpost⟩ := psr_fail lc6 m mi pp pb inp V Vi acc k k0 e ob1 o1 ob2 o2
      blk1 blk2 hI hE hcur (by omega) l60 h1 h2 hd1 hd2 (Or.inr (Low.of_str c9 hmx.1 (by omega)))
    exact ⟨0, lc6, m', V', ExS.seq s6 (ExS.seq_ret (ExS.ite (bc := true) hmaxc
      (truthy_boolVal true) hx)), hpost⟩
  rw [psr_bool_false hmx] at hmaxc
  have sMAX : ExS Gen.prog ⟨lc6, mi, false⟩ psMAX .normal ⟨lc6, mi, false⟩ :=
    ExS.ite (bc := false) hmaxc (truthy_boolVal false) ExS.skip
  obtain ⟨r1, m1, V1, acc1, sx1, hC1, hB1, hBO1, hK1, hN1, hF1, hr1⟩ :=
    hApp lc6 mi 4 [.var 0, .var 3, .var 6] pp pb inp Vi acc st (k - st) hI.1 hB (by omega)
      (by omega) (EvArgs.cons (EvE.var l60) (EvArgs.cons (EvE.var l63)
        (EvArgs.cons (EvE.var l66) EvArgs.nil)))
  let lc7 := lc6.upd 4 (.int IntTy.i32 r1)
  have l70 : lc7 0 = some (.ptr pp 0) := by simp [lc7, Locals.upd_ne _ _ (by decide : (0:Nat) ≠ 4), l60]
  have l71 : lc7 1 = some (.ptr ob1 o1) := by
    simp [lc7, lc6, Locals.upd_ne _ _ (by decide : (1:Nat) ≠ 4), Locals.upd_ne _ _ (by decide : (1:Nat) ≠ 6), l1]
  have l72 : lc7 2 = some (.ptr ob2 o2) := by
    simp [lc7, lc6, Locals.upd_ne _ _ (by decide : (2:Nat) ≠ 4), Locals.upd_ne _ _ (by decide : (2:Nat) ≠ 6), l2]
  have l74 : lc7 4 = some (.int IntTy.i32 r1) := by simp [lc7]
  have l75 : lc7 5 = some (.int ⟨8, false⟩ c.toNat) := by
    simp [lc7, lc6, Locals.upd_ne _ _ (by decide : (5:Nat) ≠ 4), Locals.upd_ne _ _ (by decide : (5:Nat) ≠ 6), h5]
  have hI1 := psr_step hI hC1 hB1 (psr_same_bufOnly hBO1) hK1 hN1 hF1
  have hcur1 : CurAt V1 pb k := by unfold CurAt; rw [psr_cur_bufOnly hBO1]; exact hcur
  have hlnot := psr_evLnot (m := m1) l74
  rcases hr1 with ⟨hr0, hlow⟩ | ⟨hr1, hacc1⟩
  · left
    subst hr0
    obtain ⟨m', V', hx, hpost⟩ := psr_fail lc7 m m1 pp pb inp V V1 acc1 k k0 e ob1 o1 ob2 o2
      blk1 blk2 hI1 hE hcur1 (by omega) l70 h1 h2 hd1 hd2 (Or.inr hlow)
    exact ⟨0, lc7, m', V', ExS.seq s6 (ExS.seq sMAX (ExS.seq sx1 (ExS.seq_ret
      (ExS.ite (bc := true) (by simpa using hlnot) (truthy_boolVal true) hx)))), hpost⟩
  subst hr1
  have sOK : ExS Gen.prog ⟨lc7, m1, false⟩ psOK .normal ⟨lc7, m1, false⟩ :=
    ExS.ite (bc := false) (by simpa using hlnot) (truthy_boolVal false) ExS.skip
  obtain ⟨d1, hW1, d3, d4, d5, d6, d7, d8, d9⟩ := hC1
  have sADV := psr_adv (lc := lc7) l70 d1 hW1 hcur1 d7 d3 (by omega) d8
  have hI2 := psr_inv_upd hI1 (psr_WF_cur hW1 d7 (by omega : k + 1 < 4294967296))
    (psr_same_cur V1 _) rfl rfl rfl
  have hcur2 : CurAt { V1 with cur := ptrPack (.ptr pb (k + 1)) } pb (k + 1) := rfl
  have hA : acc1 = acc ++ List.drop st (List.take k inp) := by rw [hacc1, psr_pend hst2]
  have hA1 : acc1.length = acc.length + (k - st) := by rw [hA]; simp; omega
  have hspec2 : parseStringRaw (List.drop k0 (List.take e inp)) =
      stringLoop acc1 (c :: List.drop (k + 1) (List.take e inp)) := by
    rw [hspec, psr_slice hk he hc, hA]
  rcases hqb with hq | hb
  · -- closing quote
    left
    subst hq
    have hQ : EvE Gen.prog ⟨lc7, m1.upd pp { V1 with cur := ptrPack (.ptr pb (k + 1)) }.enc, false⟩
        psIsQ (boolVal true) := by
      have := psr_evEqC (m := m1.upd pp { V1 with cur := ptrPack (.ptr pb (k + 1)) }.enc) 34 l75
        (UInt8.toNat_lt _) (by decide)
      simp at this; exact this
    obtain ⟨m', V', hx, hpost⟩ := psr_quote lc7 m _ pp pb inp V _ acc1 k k0 e ob1 o1 ob2 o2
      blk1 blk2 hI2 hE hcur2 hk he hmpp (by rw [hspec2, stringLoop_quote]) l70 l71 l72 h1 h2
      ho1 ho2 hd1 hd2
    exact ⟨1, lc7, m', V', ExS.seq s6 (ExS.seq sMAX (ExS.seq sx1 (ExS.seq sOK (ExS.seq sADV
      (ExS.seq_ret (ExS.ite (bc := true) hQ (truthy_boolVal true) hx)))))), hpost⟩
  · -- escape
    subst hb
    let V2 : PV := { V1 with cur := ptrPack (.ptr pb (k + 1)) }
    let m2 := m1.upd pp V2.enc
    have hQ : EvE Gen.prog ⟨lc7, m2, false⟩ psIsQ (boolVal false) := by
      have := psr_evEqC (m := m2) 34 l75 (UInt8.toNat_lt _) (by decide)
      simp at this; exact this
    have sQ : ExS Gen.prog ⟨lc7, m2, false⟩ psQUOTE .normal ⟨lc7, m2, false⟩ :=
      ExS.ite (bc := false) hQ (truthy_boolVal false) ExS.skip
    have hW2 : V2.WF := psr_WF_cur hW1 d7 (by omega)
    have hEnd2 : EndAt V2 pb e := psr_endAt hI2.2.2.1 hEnd
    have hm2pp : m2 pp = some V2.enc := Mem.upd_same _ _ _
    have hge := evPtrGe (psr_evCur (rr := false) l70 hm2pp hW2 hcur2 d7 (by omega))
      (psr_evEnd (rr := false) l70 hm2pp hW2 hEnd2 d7 (by omega))
    by_cases hke1 : k + 1 ≥ e
    · left
      obtain ⟨m', V', hx, hpost⟩ := psr_fail lc7 m m2 pp pb inp V V2 acc1 (k + 1) k0 e ob1 o1 ob2
        o2 blk1 blk2 hI2 hE hcur2 (by omega) l70 h1 h2 hd1 hd2 (Or.inl (by
          rw [hspec2, stringLoop_esc, List.drop_eq_nil_of_le (by simp; omega)]; rfl))
      exact ⟨0, lc7, m', V', ExS.seq s6 (ExS.seq sMAX (ExS.seq sx1 (ExS.seq sOK (ExS.seq sADV
        (ExS.seq sQ (ExS.seq_ret (ExS.ite (bc := true) (gcond hge hke1) (truthy_boolVal true)
          hx))))))), hpost⟩
    have sEND : ExS Gen.prog ⟨lc7, m2, false⟩ psENDCHK .normal ⟨lc7, m2, false⟩ :=
      ExS.ite (bc := false) (gcond' hge hke1) (truthy_boolVal false) ExS.skip
    obtain ⟨r3, m3, V3, acc3, k', sx3, hC3, hB3, hEO3, hK3, hN3, hF3, hcur3, hkk, hk'e, hnone,
      hr3⟩ := hEsc lc7 m2 4 [.var 0] pp pb inp V2 acc1 (k + 1) e hI2.1 hI2.2.1 hcur2 hEnd2
        (by omega) he (by omega) (EvArgs.cons (EvE.var l70) EvArgs.nil)
    let lc8 := lc7.upd 4 (.int IntTy.i32 r3)
    have l80 : lc8 0 = some (.ptr pp 0) := by simp [lc8, Locals.upd_ne _ _ (by decide : (0:Nat) ≠ 4), l70]
    have l84 : lc8 4 = some (.int IntTy.i32 r3) := by simp [lc8]
    have hI3 := psr_step hI2 hC3 hB3 (psr_same_escOnly hEO3) hK3 hN3 hF3
    have hlnot3 := psr_evLnot (m := m3) l84
    rcases hr3 with ⟨hr0, hwhy⟩ | ⟨hr1, out, hdec, hacc3, hlen3⟩
    · left
      subst hr0
      obtain ⟨m', V', hx, hpost⟩ := psr_fail lc8 m m3 pp pb inp V V3 acc3 k' k0 e ob1 o1 ob2 o2
        blk1 blk2 hI3 hE hcur3 (by omega) l80 h1 h2 hd1 hd2 (hwhy.imp (fun h => by
          rw [hspec2, stringLoop_esc, h]) id)
      exact ⟨0, lc8, m', V', ExS.seq s6 (ExS.seq sMAX (ExS.seq sx1 (ExS.seq sOK (ExS.seq sADV
        (ExS.seq sQ (ExS.seq sEND (ExS.seq sx3 (ExS.seq_ret (ExS.ite (bc := true)
          (by simpa using hlnot3) (truthy_boolVal true) hx))))))))), hpost⟩
    subst hr1
    right
    have sOK2 : ExS Gen.prog ⟨lc8, m3, false⟩ psOK .normal ⟨lc8, m3, false⟩ :=
      ExS.ite (bc := false) (by simpa using hlnot3) (truthy_boolVal false) ExS.skip
    obtain ⟨f1, hW3, f3, f4, f5, f6, f7, f8, f9⟩ := hC3
    have sADV2 := psr_adv (lc := lc8) l80 f1 hW3 hcur3 f7 f3 (by omega) f8
    let V4 : PV := { V3 with cur := ptrPack (.ptr pb (k' + 1)) }
    have hW4 : V4.WF := psr_WF_cur hW3 f7 (by omega)
    have hI4 := psr_inv_upd hI3 hW4 (psr_same_cur V3 _) rfl rfl rfl
    have s3 : ExS Gen.prog ⟨lc8, m3.upd pp V4.enc, false⟩ (.set 3 psCUR) .normal
        ⟨lc8.upd 3 (.ptr pb (k' + 1)), m3.upd pp V4.enc, false⟩ :=
      ExS.set (psr_evCur (rr := false) l80 (Mem.upd_same _ _ _) hW4 rfl f7 (by omega))
    refine ⟨lc8.upd 3 (.ptr pb (k' + 1)), m3.upd pp V4.enc, V4, acc3, k' + 1,
      ExS.seq s6 (ExS.seq sMAX (ExS.seq sx1 (ExS.seq sOK (ExS.seq sADV
        (ExS.seq sQ (ExS.seq sEND (ExS.seq sx3 (ExS.seq sOK2 (ExS.seq sADV2
          (ExS.seq s3 ExS.cont)))))))))), ⟨?_, ?_, ?_, by simp, hI4, rfl, by omega, Nat.le_refl _,
        by omega, ?_, ?_⟩, by omega⟩
    · simp [lc8, lc7, lc6, Locals.upd_ne, l0]
    · simp [lc8, lc7, lc6, Locals.upd_ne, l1]
    · simp [lc8, lc7, lc6, Locals.upd_ne, l2]
    · rw [hacc3]; simp; omega
    · rw [hspec2, stringLoop_esc, hdec, hacc3]; simp


/-- What a run of the loop delivers. -/
def LRes (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (blk1 blk2 : Block) (o : Outcome) (lc' : Locals) (m' : Mem) : Prop :=
  (∃ r V', o = .ret (some (.int IntTy.i32 r)) ∧
    PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 r m' V') ∨
  (o = .normal ∧ lc' 0 = some (.ptr pp 0) ∧
    ∃ V' acc', PInv m pp pb inp V m' V' acc' ∧ CurAt V' pb e ∧
      parseStringRaw (List.drop k0 (List.take e inp)) = none)

theorem psr_loop (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (blk1 blk2 : Block) (hG : PG m pp pb inp V e ob1 o1 ob2 o2 blk1 blk2)
    (hApp : AppendSpecS) (hEsc : EscSpecS) (n : Nat) :
    ∀ (lc : Locals) (mi : Mem) (Vi : PV) (acc : Bytes) (k st : Nat), e - k < n →
      PL m pp pb inp V k0 e ob1 o1 ob2 o2 lc mi Vi acc k st →
      ∃ o lc' m', ExS Gen.prog ⟨lc, mi, false⟩ (.loop psBODY .skip) o ⟨lc', m', false⟩ ∧
        LRes m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 o lc' m' := by
  induction n with
  | zero => intro lc mi Vi acc k st hn; omega
  | succ n ih =>
  intro lc mi Vi acc k st hn hP
  have hG' := hG
  obtain ⟨hE, hEnd, he, hmpp, h1, h2, ho1, ho2, hd1, hd2⟩ := hG'
  have hP' := hP
  obtain ⟨l0, l1, l2, l3, hI, hcur, hst1, hst2, hke, hacc, hspec⟩ := hP'
  have hI' := hI
  obtain ⟨⟨c1, hW, c3, c4, c5, c6, c7, c8, c9⟩, hB, hS, hK, hN, hF⟩ := hI'
  have hEndi := psr_endAt hS hEnd
  have hlt := evPtrLt (psr_evCur (rr := false) l0 c1 hW hcur c7 (by omega))
    (psr_evEnd (rr := false) l0 c1 hW hEndi c7 (by omega))
  by_cases hk : k < e
  · have hkl : k < inp.length := by omega
    let c : UInt8 := inp[k]'hkl
    have hc : inp[k]? = some c := List.getElem?_eq_getElem hkl
    have hset5 := ExS.set (i := 5) (psr_evByte l0 c1 hW hcur c7 c3 hkl c8 hc)
    let lc5 := lc.upd 5 (.int ⟨8, false⟩ c.toNat)
    have h55 : lc5 5 = some (.int ⟨8, false⟩ c.toNat) := by simp [lc5]
    have hP5 : PL m pp pb inp V k0 e ob1 o1 ob2 o2 lc5 mi Vi acc k st :=
      ⟨by simp [lc5, Locals.upd_ne, l0], by simp [lc5, Locals.upd_ne, l1],
        by simp [lc5, Locals.upd_ne, l2], by simp [lc5, Locals.upd_ne, l3], hI, hcur, hst1, hst2,
        hke, hacc, hspec⟩
    have hlt' := gcond hlt hk
    have hQ := psr_evEqC (m := mi) 34 h55 (UInt8.toNat_lt c) (by decide)
    have hBs := psr_evEqC (m := mi) 92 h55 (UInt8.toNat_lt c) (by decide)
    have hq34 : (c.toNat = 34) ↔ c = 0x22 := by
      constructor
      · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
      · intro h; rw [h]; rfl
    have hq92 : (c.toNat = 92) ↔ c = 0x5C := by
      constructor
      · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
      · intro h; rw [h]; rfl
    by_cases hqb : c = 0x22 ∨ c = 0x5C
    · have hor : EvE Gen.prog ⟨lc5, mi, false⟩ (.lor psIsQ psIsB) (boolVal true) := by
        by_cases hq : c = 0x22
        · exact EvE.lor_true (gcond hQ (hq34.mpr hq)) (truthy_boolVal true)
        · have hb : c = 0x5C := hqb.resolve_left hq
          have := EvE.lor_false (gcond' hQ (fun h => hq (hq34.mp h))) (truthy_boolVal false)
            (gcond hBs (hq92.mpr hb)) (truthy_boolVal true)
          exact this
      rcases psr_qb m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 hG hApp hEsc lc5 mi Vi acc k st c
          hP5 h55 hk hc hqb with ⟨r, lc', m', V', hx, hpost⟩ | ⟨lc', m', V', acc', k', hx, hP', hkk⟩
      · exact ⟨_, lc', m', ExS.loop_ret (ExS.ite (bc := true) hlt' (truthy_boolVal true)
          (ExS.seq hset5 (ExS.seq_ret (ExS.ite (bc := true) hor (truthy_boolVal true) hx)))),
          Or.inl ⟨r, V', rfl, hpost⟩⟩
      · obtain ⟨o, lc'', m'', hx', hres⟩ := ih lc' m' V' acc' k' k' (by omega) hP'
        exact ⟨o, lc'', m'', ExS.loop_next (ExS.ite (bc := true) hlt' (truthy_boolVal true)
          (ExS.seq hset5 (ExS.seq_cont (ExS.ite (bc := true) hor (truthy_boolVal true) hx))))
          (Or.inr rfl) ExS.skip hx', hres⟩
    · have hq : c ≠ 0x22 := fun h => hqb (Or.inl h)
      have hb : c ≠ 0x5C := fun h => hqb (Or.inr h)
      have hor : EvE Gen.prog ⟨lc5, mi, false⟩ (.lor psIsQ psIsB) (boolVal false) :=
        EvE.lor_false (gcond' hQ (fun h => hq (hq34.mp h))) (truthy_boolVal false)
          (gcond' hBs (fun h => hb (hq92.mp h))) (truthy_boolVal false)
      have sQB : ExS Gen.prog ⟨lc5, mi, false⟩ (.ite (.lor psIsQ psIsB) psQB .skip) .normal
          ⟨lc5, mi, false⟩ := ExS.ite (bc := false) hor (truthy_boolVal false) ExS.skip
      have hctrl := psr_evLtC (m := mi) h55 (UInt8.toNat_lt c)
      have l50 : lc5 0 = some (.ptr pp 0) := hP5.1
      by_cases hcc : c.toNat < 32
      · obtain ⟨m', V', hx, hpost⟩ := psr_fail lc5 m mi pp pb inp V Vi acc k k0 e ob1 o1 ob2 o2
          blk1 blk2 hI hE hcur (by omega) l50 h1 h2 hd1 hd2 (Or.inl (by
            rw [hspec, psr_slice hk he hc]; exact stringLoop_ctrl _ _ c hcc))
        exact ⟨_, lc5, m', ExS.loop_ret (ExS.ite (bc := true) hlt' (truthy_boolVal true)
          (ExS.seq hset5 (ExS.seq sQB (ExS.seq_ret (ExS.ite (bc := true) (gcond hctrl hcc)
            (truthy_boolVal true) hx))))), Or.inl ⟨0, V', rfl, hpost⟩⟩
      · have sCTRL : ExS Gen.prog ⟨lc5, mi, false⟩ psCTRL .normal ⟨lc5, mi, false⟩ :=
          ExS.ite (bc := false) (gcond' hctrl hcc) (truthy_boolVal false) ExS.skip
        have sADV := psr_adv (lc := lc5) l50 c1 hW hcur c7 c3 (by omega) c8
        have hI2 := psr_inv_upd hI (psr_WF_cur hW c7 (by omega : k + 1 < 4294967296))
          (psr_same_cur Vi _) rfl rfl rfl
        have hP2 : PL m pp pb inp V k0 e ob1 o1 ob2 o2 lc5
            (mi.upd pp { Vi with cur := ptrPack (.ptr pb (k + 1)) }.enc)
            { Vi with cur := ptrPack (.ptr pb (k + 1)) } acc (k + 1) st := by
          refine ⟨hP5.1, hP5.2.1, hP5.2.2.1, hP5.2.2.2.1, hI2, rfl, hst1, by omega, by omega, hacc,
            ?_⟩
          rw [hspec, psr_slice hk he hc, stringLoop_plain _ _ c hq hb (by omega),
            psr_snoc hst2 hkl hc, List.append_assoc]
        obtain ⟨o, lc'', m'', hx', hres⟩ := ih lc5 _ _ acc (k + 1) st (by omega) hP2
        exact ⟨o, lc'', m'', ExS.loop_next (ExS.ite (bc := true) hlt' (truthy_boolVal true)
          (ExS.seq hset5 (ExS.seq sQB (ExS.seq sCTRL sADV))))
          (Or.inl rfl) ExS.skip hx', hres⟩
  · have hke' : k = e := by omega
    subst hke'
    exact ⟨_, lc, mi, ExS.loop_brk (ExS.ite (bc := false) (gcond' hlt hk) (truthy_boolVal false)
      ExS.brk), Or.inr ⟨rfl, l0, Vi, acc, hI, hcur, by
        rw [hspec, List.drop_eq_nil_of_le (as := List.take k inp) (i := k) (by simp; omega)]; exact stringLoop_nil _⟩⟩

end GlTF.C.Proofs

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Entry: `*cur != '"'` -/

theorem psr_evNe34 {lc : Locals} {m : Mem} {pp pb k : Nat} {V : PV} {inp : Bytes} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hpp : m pp = some V.enc) (hW : V.WF) (hcur : CurAt V pb k)
    (hpb : pb < 4294967295) (hmb : m pb = some inp) (hk : k < inp.length)
    (hlen : inp.length < 4294967296) (hck : inp[k]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩
      (.load (.int ⟨8, true⟩) psCUR)) (.const (.int ⟨32, true⟩ 34)))
      (boolVal (decide (c ≠ 0x22))) := by
  have hcl := UInt8.toNat_lt c
  have hl : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int ⟨8, true⟩) psCUR) (.int IntTy.i8 c.toNat) :=
    EvE.load (psr_evCur h0 hpp hW hcur hpb (by omega)) (load_i8_byte m pb inp k c hmb hk hck)
  refine EvE.bin (EvE.cast hl rfl) (EvE.const _) ?_
  obtain ⟨r1, r2⟩ := i8_toInt_range c.toNat hcl
  have e1 := i32_toInt_wrap (IntTy.i8.toInt c.toNat) (by omega) (by omega)
  have e2 : IntTy.i32.toInt 34 = 34 := rfl
  simp only [IntTy.i32] at e1 e2
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
  simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok,
    e1, e2]
  have hiff : (IntTy.i8.toInt c.toNat = 34) ↔ (c = 0x22) := by
    constructor
    · intro h
      have : c.toNat = 34 := by
        have hh := h
        simp only [IntTy.toInt, IntTy.i8, IntTy.modulus] at hh
        split at hh <;> omega
      exact UInt8.toNat_inj.mp (by rw [this]; rfl)
    · intro h; subst h; rfl
  have hd : decide (IntTy.i8.toInt c.toNat ≠ 34) = decide (c ≠ 0x22) := by
    simp only [ne_eq, decide_not, hiff]
  simp [hd]

/-- The parser after the entry failure (`set_error`). -/
def psrSE (V : PV) (pb k0 : Nat) : PV :=
  { V with sbuf := 0, slen := 0, scap := 0, err := if V.err = 0 then ptrPack (.ptr pb k0) else V.err }

theorem psr_set_error_post (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e ob1 o1 ob2 o2 : Nat)
    (blk1 blk2 : Block) (hC : LexCtx m pp pb inp V) (hE : ErrOK pb V) (hk : k0 < 4294967296)
    (hkl : k0 ≤ inp.length) (hcur : CurAt V pb k0)
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId)
    (hbad : parseStringRaw (List.drop k0 (List.take e inp)) = none) :
    PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 0
      (m.upd pp (psrSE V pb k0).enc) (psrSE V pb k0) := by
  obtain ⟨c1, hW, c3, c4, c5, c6, c7, c8, c9⟩ := hC
  have hErr : ErrOK pb (psrSE V pb k0) := by
    unfold ErrOK psrSE; dsimp only
    by_cases h : V.err = 0
    · simp only [h, if_true]; exact Or.inr ⟨k0, rfl, c7, hk⟩
    · simp only [h, if_false]; unfold ErrOK at hE; simpa [h] using hE
  have hWe : W64 (if V.err = 0 then ptrPack (.ptr pb k0) else V.err) := by
    by_cases h : V.err = 0
    · simp only [h, if_true]; exact ptrPack_lt2 c7 hk
    · simp only [h, if_false]; exact hW.2.2.1
  have hW' : (psrSE V pb k0).WF := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, _, _, a13, a14⟩ := hW
    exact ⟨a1, a2, hWe, a4, a5, a6, a7, a8, a9, show W64 0 by unfold W64; omega,
      show W64 0 by unfold W64; omega, show W64 0 by unfold W64; omega, a13, a14⟩
  have hpp : (m pp).isSome := by simp [c1]
  unfold PPost
  refine ⟨⟨by simp, hW', by rw [Mem.upd_ne _ _ (Ne.symm c4)]; exact c3, c4, c5, c6, c7, c8,
    sbA_AV_upd c9 hpp c5⟩, hErr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_,
    fun _ => rfl, Or.inl ⟨rfl, Or.inl hbad, ?_, ?_, ?_, ?_, ?_, k0, hkl, hcur⟩⟩
  · intro x hx _ _
    have : x ≠ pp := by simp at hx; exact hx.1
    exact Mem.upd_ne _ _ this
  · unfold psrSE; dsimp only
    by_cases h : V.err = 0
    · simp only [h, if_true]; exact ptrPack_ne_zero _ _
    · simp only [h, if_false]; exact h
  · intro h; unfold psrSE; dsimp only; simp [h]
  · intro x hx _ _
    have : x ≠ pp := by rintro rfl; rw [hx] at hpp; simp at hpp
    rw [Mem.upd_ne _ _ this]; exact hx
  · exact Mem.upd_ne _ _ hd1.1
  · exact Mem.upd_ne _ _ hd2.1

theorem psr_body (hApp : AppendSpecS) (hEsc : EscSpecS)
    (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e : Nat)
    (ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block)
    (hC : LexCtx m pp pb inp V) (hE : ErrOK pb V)
    (hcur : CurAt V pb k0) (hend : EndAt V pb e) (hk : k0 ≤ e) (he : e ≤ inp.length)
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2) (ho1 : o1 + 8 ≤ blk1.length)
    (ho2 : o2 + 8 ≤ blk2.length)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId) :
    ∃ r lc' m' V', ExS Gen.prog ⟨frameLocals [0, 1, 2] [.ptr pp 0, .ptr ob1 o1, .ptr ob2 o2], m, false⟩
        Gen.tg3json__parse_string_raw.body (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
      PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 r m' V' := by
  have hC' := hC
  obtain ⟨c1, hW, c3, c4, c5, c6, c7, c8, c9⟩ := hC'
  let lcF := frameLocals [0, 1, 2] [.ptr pp 0, .ptr ob1 o1, .ptr ob2 o2]
  have l0 : lcF 0 = some (.ptr pp 0) := rfl
  have l1 : lcF 1 = some (.ptr ob1 o1) := rfl
  have l2 : lcF 2 = some (.ptr ob2 o2) := rfl
  -- sbuf = NULL; slen = 0; scap = 0
  let V0 : PV := { V with sbuf := 0, slen := 0, scap := 0 }
  have st1 : ExS Gen.prog ⟨lcF, m, false⟩ (.store .ptr (.field (.var 0) 72) (.const .null)) .normal
      ⟨lcF, m.upd pp ({ V with sbuf := 0 } : PV).enc, false⟩ := by
    have := exs_store_ptr (o := 72) l0 c1 (by simp) (EvE.const (s := ⟨lcF, m, false⟩) .null)
    rwa [show ptrPack Val.null = 0 from rfl, PV.splice_sbuf] at this
  have st2 : ExS Gen.prog ⟨lcF, m.upd pp ({ V with sbuf := 0 } : PV).enc, false⟩
      (.store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lcF, m.upd pp ({ V with sbuf := 0, slen := 0 } : PV).enc, false⟩ := by
    have := exs_store_u64 (o := 80) (v := 0) l0 (Mem.upd_same m pp ({ V with sbuf := 0 } : PV).enc)
      (by simp) (EvE.cast (EvE.const (.int IntTy.i32 0)) (v := .int IntTy.u64 0) rfl)
    rwa [PV.splice_slen, Mem.upd_upd] at this
  have st3 : ExS Gen.prog ⟨lcF, m.upd pp ({ V with sbuf := 0, slen := 0 } : PV).enc, false⟩
      (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨lcF, m.upd pp V0.enc, false⟩ := by
    have := exs_store_u64 (o := 88) (v := 0) l0
      (Mem.upd_same m pp ({ V with sbuf := 0, slen := 0 } : PV).enc) (by simp)
      (EvE.cast (EvE.const (.int IntTy.i32 0)) (v := .int IntTy.u64 0) rfl)
    rwa [PV.splice_scap, Mem.upd_upd] at this
  have hW0 : V0.WF := psr_WF_clear hW
  have hA0 : m.upd pp V0.enc pp = some V0.enc := Mem.upd_same _ _ _
  have hA0b : m.upd pp V0.enc pb = some inp := by rw [Mem.upd_ne _ _ (Ne.symm c4)]; exact c3
  have hcur0 : CurAt V0 pb k0 := hcur
  have hend0 : EndAt V0 pb e := hend
  have hcE := psr_evCur (rr := false) l0 hA0 hW0 hcur0 c7 (by omega)
  have hge := evPtrGe hcE (psr_evEnd (rr := false) l0 hA0 hW0 hend0 c7 (by omega))
  -- the failure exit through set_error
  have hSE : parseStringRaw (List.drop k0 (List.take e inp)) = none → ∃ r lc' m' V', ExS Gen.prog ⟨lcF, m.upd pp V0.enc, false⟩
      (.seq (.call none 74 [(.var 0), psCUR]) (.ret (some (.const (.int ⟨32, true⟩ 0)))))
      (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
      PPost m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 r m' V' := by
    intro hbad
    have hx := set_error_call lcF (m.upd pp V0.enc) [.var 0, psCUR] pp V0 pb k0 hA0 hW0 hE c7
      (by omega) (EvArgs.cons (EvE.var l0) (EvArgs.cons hcE EvArgs.nil))
    rw [Mem.upd_upd] at hx
    exact ⟨0, lcF, _, _, ExS.seq hx (ExS.ret (EvE.const _)),
      psr_set_error_post m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 hC hE (by omega) (by omega) hcur h1 h2 hd1 hd2 hbad⟩
  have hpre : ∀ (s : Stmt) (r : Nat) (lc' : Locals) (m' : Mem),
      ExS Gen.prog ⟨lcF, m.upd pp V0.enc, false⟩ s (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ →
      ExS Gen.prog ⟨lcF, m, false⟩ (.seq (.store .ptr (.field (.var 0) 72) (.const .null))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
          s))) (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ :=
    fun s r lc' m' h => ExS.seq st1 (ExS.seq st2 (ExS.seq st3 h))
  rw [psr_body_eq]
  by_cases hke : k0 < e
  · have hkl : k0 < inp.length := by omega
    let c : UInt8 := inp[k0]'hkl
    have hc : inp[k0]? = some c := List.getElem?_eq_getElem hkl
    have hne := psr_evNe34 l0 hA0 hW0 hcur0 c7 hA0b hkl c8 hc
    by_cases hq : c = 0x22
    · have hcond : EvE Gen.prog ⟨lcF, m.upd pp V0.enc, false⟩ (.lor (.bin .ge none psCUR psEND)
          (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) psCUR))
            (.const (.int ⟨32, true⟩ 34)))) (boolVal false) :=
        EvE.lor_false (gcond' hge (by omega)) (truthy_boolVal false)
          (gcond' hne (by simp [hq])) (truthy_boolVal false)
      have sADV := psr_adv l0 hA0 hW0 hcur0 c7 hA0b (by omega) c8
      let V1 : PV := { V0 with cur := ptrPack (.ptr pb (k0 + 1)) }
      have hW1 : V1.WF := psr_WF_cur hW0 c7 (by omega)
      have hmB : (m.upd pp V0.enc).upd pp V1.enc = m.upd pp V1.enc := Mem.upd_upd _ _ _ _
      rw [hmB] at sADV
      have s3 : ExS Gen.prog ⟨lcF, m.upd pp V1.enc, false⟩ (.set 3 psCUR) .normal
          ⟨lcF.upd 3 (.ptr pb (k0 + 1)), m.upd pp V1.enc, false⟩ :=
        ExS.set (psr_evCur (rr := false) l0 (Mem.upd_same _ _ _) hW1 rfl c7 (by omega))
      have hpp : (m pp).isSome := by simp [c1]
      have hI1 : PInv m pp pb inp V (m.upd pp V1.enc) V1 [] := by
        refine ⟨⟨Mem.upd_same _ _ _, hW1, by rw [Mem.upd_ne _ _ (Ne.symm c4)]; exact c3, c4, c5, c6,
          c7, c8, sbA_AV_upd c9 hpp c5⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro x hx _ _
          have : x ≠ pp := by simp at hx; exact hx
          exact Mem.upd_ne _ _ this
        · intro x hx _ _
          have : x ≠ pp := by rintro rfl; rw [hx] at hpp; simp at hpp
          rw [Mem.upd_ne _ _ this]; exact hx
        · intro x hx; simp [sbId, V1, V0] at hx
      have hG : PG m pp pb inp V e ob1 o1 ob2 o2 blk1 blk2 :=
        ⟨hE, hend, he, hpp, h1, h2, ho1, ho2, hd1, hd2⟩
      have hP : PL m pp pb inp V k0 e ob1 o1 ob2 o2 (lcF.upd 3 (.ptr pb (k0 + 1)))
          (m.upd pp V1.enc) V1 [] (k0 + 1) (k0 + 1) := by
        refine ⟨rfl, rfl, rfl, by simp, hI1, rfl, Nat.le_refl _, Nat.le_refl _, by omega,
          by simp, ?_⟩
        rw [psr_slice hke he hc, hq]
        simp [parseStringRaw]
      obtain ⟨o, lc', m', hx, hres⟩ := psr_loop m pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 hG
        hApp hEsc (e - (k0 + 1) + 1) _ _ _ _ _ _ (by omega) hP
      have hpre2 : ∀ (r : Nat) (lc'' : Locals) (m'' : Mem),
          ExS Gen.prog ⟨lcF.upd 3 (.ptr pb (k0 + 1)), m.upd pp V1.enc, false⟩
            (.seq Gen.tg3json__parse_string_raw_loop0 psFAIL)
            (.ret (some (.int IntTy.i32 r))) ⟨lc'', m'', false⟩ →
          ExS Gen.prog ⟨lcF, m, false⟩ Gen.tg3json__parse_string_raw.body
            (.ret (some (.int IntTy.i32 r))) ⟨lc'', m'', false⟩ := by
        intro r lc'' m'' h
        rw [psr_body_eq]
        exact hpre _ r lc'' m'' (ExS.seq (ExS.ite (bc := false) hcond
          (truthy_boolVal false) ExS.skip) (ExS.seq sADV (ExS.seq s3 h)))
      rw [psr_loop_eq]
      rcases hres with ⟨r, V', rfl, hpost⟩ | ⟨rfl, l0', V', acc', hI', hcur', hbad⟩
      · exact ⟨r, lc', m', V', hpre2 r lc' m' (ExS.seq_ret hx), hpost⟩
      · obtain ⟨m'', V'', hx', hpost⟩ := psr_fail lc' m m' pp pb inp V V' acc' e k0 e ob1 o1 ob2
          o2 blk1 blk2 hI' hE hcur' he l0' h1 h2 hd1 hd2 (Or.inl hbad)
        exact ⟨0, lc', m'', V'', hpre2 0 lc' m'' (ExS.seq hx hx'), hpost⟩
    · have hcond : EvE Gen.prog ⟨lcF, m.upd pp V0.enc, false⟩ (.lor (.bin .ge none psCUR psEND)
          (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) psCUR))
            (.const (.int ⟨32, true⟩ 34)))) (boolVal true) :=
        EvE.lor_false (gcond' hge (by omega)) (truthy_boolVal false)
          (gcond hne hq) (truthy_boolVal true)
      obtain ⟨r, lc', m', V', hx, hpost⟩ := hSE (by
        rw [psr_slice hke he hc]; simp [parseStringRaw, hq])
      exact ⟨r, lc', m', V', hpre _ r lc' m' (ExS.seq_ret (ExS.ite (bc := true) hcond
        (truthy_boolVal true) hx)), hpost⟩
  · have hcond : EvE Gen.prog ⟨lcF, m.upd pp V0.enc, false⟩ (.lor (.bin .ge none psCUR psEND)
        (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) psCUR))
          (.const (.int ⟨32, true⟩ 34)))) (boolVal true) :=
      EvE.lor_true (gcond hge (by omega)) (truthy_boolVal true)
    obtain ⟨r, lc', m', V', hx, hpost⟩ := hSE (by
      rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl)
    exact ⟨r, lc', m', V', hpre _ r lc' m' (ExS.seq_ret (ExS.ite (bc := true) hcond
      (truthy_boolVal true) hx)), hpost⟩

/-- **`tg3json__parse_string_raw` refines `Json.parseStringRaw`**, given the scratch-buffer
    calls' `BufFresh` guarantee (see `AppendSpecS`, `EscSpecS`). -/
theorem parse_string_raw_call_of (hApp : AppendSpecS) (hEsc : EscSpecS)
    (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e : Nat)
    (ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block)
    (hC : LexCtx m pp pb inp V) (hE : ErrOK pb V)
    (hcur : CurAt V pb k0) (hend : EndAt V pb e) (hk : k0 ≤ e) (he : e ≤ inp.length)
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2) (ho1 : o1 + 8 ≤ blk1.length)
    (ho2 : o2 + 8 ≤ blk2.length)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .ptr ob1 o1, .ptr ob2 o2]) :
    ∃ r m' V', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 81 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ ErrOK pb V' ∧
      V'.sbuf = 0 ∧ V'.slen = 0 ∧ V'.scap = 0 ∧
      V'.endp = V.endp ∧ V'.dl = V.dl ∧ V'.bud = V.bud ∧ V'.maxs = V.maxs ∧
      V'.maxstr = V.maxstr ∧ (V'.pf = V.pf ∧ V'.tot = V.tot) ∧
      Keep m m' [pp, ob1, ob2] ∧
      (parseStringRaw (List.drop k0 (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (parseStringRaw (List.drop k0 (List.take e inp)) = none ∨ Low m' V' inp.length) ∧
          V'.err ≠ 0 ∧ (V.err ≠ 0 → V'.err = V.err) ∧ NoNew m m' [] ∧
          m' ob1 = m ob1 ∧ m' ob2 = m ob2 ∧ (∃ k, k ≤ inp.length ∧ CurAt V' pb k)) ∨
       (r = 1 ∧ V'.err = V.err ∧ ∃ dec rest p,
          parseStringRaw (List.drop k0 (List.take e inp)) = some (dec, rest) ∧
          CurAt V' pb (e - rest.length) ∧
          OutWrites m' ob1 o1 ob2 o2 blk1 blk2 p dec.length ∧
          OutStr m m' dec p)) := by
  obtain ⟨r, lc', m', V', hx, hpost⟩ := psr_body hApp hEsc m pp pb inp V k0 e ob1 o1 ob2 o2 blk1
    blk2 hC hE hcur hend hk he h1 h2 ho1 ho2 hd1 hd2
  exact ⟨r, m', V', ExS.call_dst (fn := Gen.tg3json__parse_string_raw) hargs rfl rfl hx, hpost⟩

/-- **`tg3json__parse_string_raw` refines `Json.parseStringRaw`.** -/
theorem parse_string_raw_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (k0 e : Nat)
    (ob1 o1 ob2 o2 : Nat) (blk1 blk2 : Block)
    (hC : LexCtx m pp pb inp V) (hE : ErrOK pb V)
    (hcur : CurAt V pb k0) (hend : EndAt V pb e) (hk : k0 ≤ e) (he : e ≤ inp.length)
    (h1 : m ob1 = some blk1) (h2 : m ob2 = some blk2) (ho1 : o1 + 8 ≤ blk1.length)
    (ho2 : o2 + 8 ≤ blk2.length)
    (hd1 : ob1 ≠ pp ∧ ob1 ≠ pb ∧ ob1 ≠ allocMetaBlockId)
    (hd2 : ob2 ≠ pp ∧ ob2 ≠ pb ∧ ob2 ≠ allocMetaBlockId)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .ptr ob1 o1, .ptr ob2 o2]) :
    ∃ r m' V', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 81 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ ErrOK pb V' ∧
      V'.sbuf = 0 ∧ V'.slen = 0 ∧ V'.scap = 0 ∧
      V'.endp = V.endp ∧ V'.dl = V.dl ∧ V'.bud = V.bud ∧ V'.maxs = V.maxs ∧
      V'.maxstr = V.maxstr ∧ (V'.pf = V.pf ∧ V'.tot = V.tot) ∧
      Keep m m' [pp, ob1, ob2] ∧
      (parseStringRaw (List.drop k0 (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (parseStringRaw (List.drop k0 (List.take e inp)) = none ∨ Low m' V' inp.length) ∧
          V'.err ≠ 0 ∧ (V.err ≠ 0 → V'.err = V.err) ∧ NoNew m m' [] ∧
          m' ob1 = m ob1 ∧ m' ob2 = m ob2 ∧ (∃ k, k ≤ inp.length ∧ CurAt V' pb k)) ∨
       (r = 1 ∧ V'.err = V.err ∧ ∃ dec rest p,
          parseStringRaw (List.drop k0 (List.take e inp)) = some (dec, rest) ∧
          CurAt V' pb (e - rest.length) ∧
          OutWrites m' ob1 o1 ob2 o2 blk1 blk2 p dec.length ∧
          OutStr m m' dec p)) :=
  parse_string_raw_call_of
    (fun lc m d args pp pb inp V acc s len hC hB hs hov hargs =>
      sbuf_append_call lc m d args pp pb inp V acc s len hC hB hs hov hargs)
    (fun lc m d args pp pb inp V acc k e hC hB hcur hend hk he hov hargs =>
      str_escape_call lc m d args pp pb inp V acc k e hC hB hcur hend hk he hov hargs)
    lc m d args pp pb inp V k0 e ob1 o1 ob2 o2 blk1 blk2 hC hE hcur hend hk he h1 h2 ho1 ho2
    hd1 hd2 hargs

end GlTF.C.Proofs
