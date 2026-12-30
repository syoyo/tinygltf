/-
  T4 JSON document parser: `tg3json__parse_impl` (111) and the public
  wrappers `tg3json_parse_n_opts` (112), `tg3json_parse_n` (113) and
  `tg3json_parse` (114).
-/
import GlTF.C.Proofs.T4TreeParse

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Specification of a call -/

/-- Block of an optional output pointer. -/
def errIds : Val → List Nat
  | .ptr b _ => [b]
  | _ => []

/-- `out_error_pos` is null, or an 8-byte slot away from the other blocks. -/
def ErrArg (m : Mem) (pb ob : Nat) (ev : Val) : Prop :=
  ev = .null ∨ ∃ eb eo blk, ev = .ptr eb eo ∧ m eb = some blk ∧ eo + 8 ≤ blk.length ∧
    eb ≠ allocMetaBlockId ∧ eb ≠ pb ∧ eb ≠ ob ∧ eb ≠ 4096

/-- After the call `*out_error_pos` is null or points into the input block. -/
def ErrSlot (m m' : Mem) (pb : Nat) (ev : Val) : Prop :=
  ev = .null ∨ ∃ eb eo blk blk' w, ev = .ptr eb eo ∧ m eb = some blk ∧ m' eb = some blk' ∧
    eo + 8 ≤ blk.length ∧ blk'.length = blk.length ∧ blk'.take eo = blk.take eo ∧ Fld blk' eo w ∧
    (w = 0 ∨ ∃ o, w = ptrPack (.ptr pb o) ∧ pb < 4294967295 ∧ o < 4294967296)

/-- What a document parse of `src` establishes.  Return value 1: `src` is a
    valid document and `*out_value` holds its value in blocks `ids` that were
    free before.  Return value 0: `*out_value` is null and nothing stays
    allocated.  No other block changes (the allocator bookkeeping excepted). -/
def DocPost (m m' : Mem) (pb ob oo : Nat) (ev : Val) (src : Bytes) (f32 : Bool) (r : Nat) : Prop :=
  AllocInv m' ∧ ErrSlot m m' pb ev ∧
  (∃ blk blk' : Block, m ob = some blk ∧ m' ob = some blk' ∧ blk'.length = blk.length ∧
    blk'.take oo = blk.take oo) ∧
  ((r = 1 ∧ ∃ v ids, parseDocument f32 src = some v ∧ ValAt m' ob oo v ids ∧ FreshIds m ids ∧
      ∀ x, x ∉ ob :: (errIds ev ++ ids) → x ≠ allocMetaBlockId → m' x = m x) ∨
   (r = 0 ∧ ValAt m' ob oo .null [] ∧
      ∀ x, x ∉ ob :: errIds ev → x ≠ allocMetaBlockId → m' x = m x))

/-- A resource ran out during a call from `m` to `m'` on a text in a block of
    `N` bytes.  With `rm0` and `rm` the allocator's remaining bytes before and
    after, `rm0 - rm` is what the call drew.  Either the allocator is nearly
    empty (or out of block ids), or `max_single_alloc` or `max_string_length`
    is small for `N`, or the bytes drawn come within one largest request
    (`reqMax N = 48 N + 192`) of `memory_budget`. -/
def DocLow (m m' : Mem) (bud maxs maxstr N : Nat) : Prop :=
  ∃ n0 rm0 nx rm, readAllocMeta m = some (n0, rm0) ∧ readAllocMeta m' = some (nx, rm) ∧
    (rm < reqMax N + 3168 ∨ stackBlockBase ≤ nx ∨ (maxs ≠ 0 ∧ maxs < reqMax N) ∨
     (bud ≠ 0 ∧ bud + rm + 3168 < rm0 + reqMax N) ∨ (maxstr ≠ 0 ∧ maxstr < N))

/-- Why a document parse may return 0: `src` is not a valid document, a
    resource ran out, or the document nests deeper than the depth limit. -/
def DocWhy (m m' : Mem) (dl bud maxs maxstr N : Nat) (src : Bytes) (f32 : Bool) : Prop :=
  parseDocument f32 src = none ∨ DocLow m m' bud maxs maxstr N ∨
    ∃ v, parseDocument f32 src = some v ∧ (if dl = 0 then 256 else dl) < v.height

theorem meta_of_eq {m m' : Mem} (h : m' allocMetaBlockId = m allocMetaBlockId) :
    readAllocMeta m' = readAllocMeta m := by simp only [readAllocMeta, h]

/-! ### Frames of the tree calls -/

theorem TreeOutFrame.same {m m' : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V V' : PV} {oo : Nat}
    {v : Value} {ids : List Nat} (F : TreeOutFrame m m' pp pb sp ob inp V V' oo v ids) :
    ∀ x, x ∉ pp :: sp :: ob :: ids → x ≠ allocMetaBlockId → m' x = m x := by
  obtain ⟨_, _, hpb, _, _, _, hkeep, hno, _⟩ := F
  intro x hx hM
  simp only [List.mem_cons, not_or] at hx
  by_cases hxb : x = pb
  · subst hxb; exact hpb
  cases h : m x with
  | none => exact hno x h hM hx.2.2.2
  | some b => rw [← h]; exact hkeep x (by simp [hx, hxb]) hM (by simp [h])

theorem TreeFailFrame.same {m m' : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V V' : PV}
    (F : TreeFailFrame m m' pp pb sp ob inp V V') :
    ∀ x, x ∉ [pp, sp] → x ≠ allocMetaBlockId → m' x = m x := by
  obtain ⟨_, _, hpb, hob, _, hkeep, hno, _⟩ := F
  intro x hx hM
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  by_cases hxb : x = pb
  · subst hxb; exact hpb
  by_cases hxo : x = ob
  · subst hxo; exact hob
  cases h : m x with
  | none => exact hno x h hM (by simp)
  | some b => rw [← h]; exact hkeep x (by simp [hx, hxb, hxo]) hM (by simp [h])

/-! ### Statement templates -/

def ipF (o : Nat) : Expr := .field (.var 9) o
def ipCUR : Expr := .load .ptr (ipF 0)
def ipEND : Expr := .load .ptr (ipF 8)
def ipERR : Expr := .load .ptr (ipF 16)
def ipZ : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))
def ipErrSet (e : Expr) : Stmt := .ite (.var 8) (.store .ptr (.var 8) e) .skip
def ipFree (r : Nat) : Stmt :=
  .seq (.freeAny (.var 9)) (.seq (.freeAny (.var 10)) (.ret (some (.const (.int ⟨32, true⟩ r)))))
def ipSkip (st : Stmt) : Stmt :=
  .seq (.call (some 11) 55 [ipCUR, ipEND]) (.seq (.store .ptr (ipF 0) (.var 11)) st)
def ipInit (st : Stmt) : Stmt :=
  .seq (.store .ptr (ipF 0) (.var 0)) (.seq (.store .ptr (ipF 8) (.index (.var 0) (.var 1) 1))
  (.seq (.store .ptr (ipF 16) (.const .null))
  (.seq (.store (.int ⟨64, false⟩) (ipF 24) (.cond (.var 2) (.var 2)
    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 256)))))
  (.seq (.store (.int ⟨64, false⟩) (ipF 32) (.var 3)) (.seq (.store (.int ⟨64, false⟩) (ipF 40) (.var 4))
  (.seq (.store (.int ⟨64, false⟩) (ipF 48) (.var 5)) (.seq (.store (.int ⟨64, false⟩) (ipF 56) ipZ)
  (.seq (.store (.int ⟨32, true⟩) (ipF 64) (.var 6)) (.seq (.store .ptr (ipF 72) (.const .null))
  (.seq (.store (.int ⟨64, false⟩) (ipF 80) ipZ) (.seq (.store (.int ⟨64, false⟩) (ipF 88) ipZ)
  (.seq (.store (.int ⟨32, false⟩) (ipF 96) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) st))))))))))))
def ipBody3 : Stmt :=
  ipSkip (.seq (.ite (.bin .ge none ipCUR ipEND) (.seq (ipErrSet (.var 0)) (ipFree 0)) .skip)
  (.seq (.call (some 12) 109 [.var 9, ipZ, .var 7, .var 10])
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 12)) (.seq (ipErrSet (.cond ipERR ipERR ipCUR))
      (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip)
  (ipSkip (.seq (.ite (.bin .ne none ipCUR ipEND) (.seq (ipErrSet ipCUR)
      (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip) (ipFree 1))))))
def ipBody : Stmt :=
  .seq (ipErrSet (.const .null)) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 7)) tcRet0 .skip)
  (.seq (.call none 102 [.var 7]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 0)) tcRet0 .skip)
  (.seq (.alloc (some 9) (.const (.int ⟨64, false⟩ 104)))
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 9)) tcRet0 .skip)
  (.seq (.alloc (some 10) (.const (.int ⟨64, false⟩ 3064)))
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 10)) (.seq (.freeAny (.var 9)) tcRet0) .skip)
    (ipInit ipBody3))))))))

theorem ip_body_eq : Gen.tg3json__parse_impl.body = ipBody := rfl

section
variable {lc : Locals} {m m0 : Mem} {pp pb sp ob oo k e : Nat} {inp : Bytes} {V : PV} {f32 : Bool}

/-! ### Steps -/

theorem ip_ev {o k : Nat} (h9 : lc 9 = some (.ptr pp 0)) (hm : m pp = some V.enc)
    (hf : Fld V.enc o (ptrPack (.ptr pb k))) (hpb : pb < 4294967295) (hk : k < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (ipF o)) (.ptr pb k) :=
  evLoadPtrK (evField0 (rr := false) h9 hm (by have := hf.1; omega)) hm hf hpb hk

theorem ip_skip {st : Stmt} (T : TreeCtx m pp pb sp ob inp V k e oo f32) (h9 : lc 9 = some (.ptr pp 0)) :
    ∃ v m1 V1, (∀ {o s'}, ExS Gen.prog ⟨lc.upd 11 v, m1, false⟩ st o s' →
        ExS Gen.prog ⟨lc, m, false⟩ (ipSkip st) o s') ∧
      TreeCtx m1 pp pb sp ob inp V1 (wsPos inp k e) e oo f32 ∧ ParserFixed V V1 ∧ V1.err = V.err ∧
      (∀ x, x ≠ pp → m1 x = m x) := by
  have S := T.stat
  have hil := S.hil
  have he := S.he
  have hke := S.hke
  obtain ⟨l', hx⟩ := skip_ws_correct (frameLocals [0, 1] [.ptr pb k, .ptr pb e]) m pb k e inp
    rfl rfl S.lex.2.2.1 S.he S.hke
  have hcall := ExS.call_dst (d := 11) (f := 55) (fn := Gen.tg3json__skip_ws)
    (EvArgs.cons (ip_ev h9 S.lex.1 (by rw [← S.cur]; exact PV.fld_cur S.lex.2.1) S.hpb (by omega))
      (EvArgs.cons (ip_ev h9 S.lex.1 (by rw [← S.endp]; exact PV.fld_endp S.lex.2.1) S.hpb (by omega))
        EvArgs.nil)) rfl rfl hx
  obtain ⟨_, hw2, hw3⟩ := wsPos_spec (inp := inp) S.he S.hke
  have hst := exs_store_ptr (o := 0) (j := 9) (lc := lc.upd 11 (.ptr pb (wsPos inp k e)))
    (e := .var 11) (p := .ptr pb (wsPos inp k e))
    (by simp [Locals.upd, h9]) S.lex.1 (by simp) (EvE.var (by simp))
  rw [PV.splice_cur] at hst
  exact ⟨_, _, _, fun h => ExS.seq hcall (ExS.seq hst h),
    (S.run.upd_cur S (Nat.le_trans hw3 S.he)).ctx0 S hw3, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun x hx => by simp [Mem.upd, hx]⟩

theorem ErrArg.init {ev : Val} (h : ErrArg m pb ob ev) (h8 : lc 8 = some ev) :
    ∃ m1, ExS Gen.prog ⟨lc, m, false⟩ (ipErrSet (.const .null)) .normal ⟨lc, m1, false⟩ ∧
      ErrSlot m m1 pb ev ∧ (∀ x, x ∉ errIds ev → m1 x = m x) ∧ (AllocInv m → AllocInv m1) := by
  rcases h with rfl | ⟨eb, eo, blk, rfl, h1, h2, h3, _⟩
  · exact ⟨m, ExS.ite (bc := false) (EvE.var h8) rfl ExS.skip, Or.inl rfl, fun _ _ => rfl, id⟩
  · refine ⟨_, ExS.ite (bc := true) (EvE.var h8) rfl (exsStorePtrAt (EvE.var h8) (EvE.const .null) rfl h1 h2),
      Or.inr ⟨eb, eo, blk, _, 0, rfl, h1, Mem.upd_same _ _ _, h2,
        splice_length _ _ _ (by rw [encodeLE_length]; omega), take_splice (Nat.le_refl _) (by omega),
        Fld.splice_same h2 (by decide), Or.inl rfl⟩, fun x hx => ?_, fun hA => sbA_AI_upd hA (by simp [h1]) h3⟩
    exact Mem.upd_ne _ _ (by simpa [errIds] using hx)

/-- `if (out_error_pos) *out_error_pos = e;` for a pointer into the input. -/
theorem ErrSlot.set {ev : Val} {e : Expr} {k : Nat} (h : ErrSlot m0 m pb ev) (h8 : lc 8 = some ev)
    (hM : ∀ x ∈ errIds ev, x ≠ allocMetaBlockId)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr pb k)) (hpb : pb < 4294967295) (hk : k < 4294967296) :
    ∃ m1, ExS Gen.prog ⟨lc, m, false⟩ (ipErrSet e) .normal ⟨lc, m1, false⟩ ∧
      ErrSlot m0 m1 pb ev ∧ (∀ x, x ∉ errIds ev → m1 x = m x) ∧ (AllocInv m → AllocInv m1) := by
  rcases h with rfl | ⟨eb, eo, blk, blk', w, rfl, h1, h2, h3, h4, h5, h6, h7⟩
  · exact ⟨m, ExS.ite (bc := false) (EvE.var h8) rfl ExS.skip, Or.inl rfl, fun _ _ => rfl, id⟩
  · refine ⟨_, ExS.ite (bc := true) (EvE.var h8) rfl (exsStorePtrAt (EvE.var h8) he rfl h2 (by omega)),
      Or.inr ⟨eb, eo, blk, _, _, rfl, h1, Mem.upd_same _ _ _, h3,
        (splice_length _ _ _ (by rw [encodeLE_length]; omega)).trans h4,
        (take_splice (Nat.le_refl _) (by omega)).trans h5,
        Fld.splice_same (by omega) (ptrPack_lt2 hpb hk), Or.inr ⟨k, rfl, hpb, hk⟩⟩, fun x hx => ?_,
        fun hA => sbA_AI_upd hA (by simp [h2]) (hM eb (by simp [errIds]))⟩
    exact Mem.upd_ne _ _ (by simpa [errIds] using hx)

theorem ErrSlot.congr {m1 : Mem} {ev : Val} (h : ErrSlot m0 m pb ev) (hk : ∀ x ∈ errIds ev, m1 x = m x) :
    ErrSlot m0 m1 pb ev := by
  rcases h with rfl | ⟨eb, eo, blk, blk', w, rfl, h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨eb, eo, blk, blk', w, rfl, h1, (hk eb (by simp [errIds])).trans h2, h3⟩

theorem ip_free {r : Nat} {b1 b2 : Block} (h9 : lc 9 = some (.ptr pp 0)) (h10 : lc 10 = some (.ptr sp 0))
    (h1 : m pp = some b1) (h2 : m sp = some b2) (hne : pp ≠ sp) (hp : pp ≠ allocMetaBlockId)
    (hs : sp ≠ allocMetaBlockId) :
    ExS Gen.prog ⟨lc, m, false⟩ (ipFree r) (.ret (some (.int IntTy.i32 r)))
      ⟨lc, (m.erase pp).erase sp, false⟩ :=
  ExS.seq (ExS.freeAny (EvE.var h9) rfl hp h1) (ExS.seq (ExS.freeAny (EvE.var h10) rfl hs
    (show (m.erase pp) sp = some b2 by simp [Mem.erase, hne.symm, h2])) (ExS.ret (EvE.const _)))

/-- The parser state `tg3json__parse_impl` sets up. -/
def ipV (pb d e dl bud maxs maxstr pf tot : Nat) : PV :=
  { cur := ptrPack (.ptr pb d), endp := ptrPack (.ptr pb e), err := 0,
    dl := if dl = 0 then 256 else dl, bud := bud, maxs := maxs, maxstr := maxstr, alloc := 0, pf := pf,
    sbuf := 0, slen := 0, scap := 0, ucp := 0, pad := 0, tot := tot }

theorem ip_init {st : Stmt} {d len dl bud maxs maxstr pf tot : Nat} (hm : m pp = some (List.replicate 104 0))
    (hpb : m pb = some inp) (hd : d + len ≤ inp.length)
    (h9 : lc 9 = some (.ptr pp 0)) (hne : pp ≠ pb) (hlen : len < 4294967296)
    (h0 : lc 0 = some (.ptr pb d)) (h1 : lc 1 = some (.int IntTy.u64 len))
    (h2 : lc 2 = some (.int IntTy.u64 dl)) (h3 : lc 3 = some (.int IntTy.u64 bud))
    (h4 : lc 4 = some (.int IntTy.u64 maxs)) (h5 : lc 5 = some (.int IntTy.u64 maxstr))
    (h6 : lc 6 = some (.int IntTy.i32 pf)) (hpf : pf < 4294967296) {o : Outcome} {s' : State}
    (hx : ExS Gen.prog ⟨lc, m.upd pp (ipV pb d (d + len) dl bud maxs maxstr pf tot).enc, false⟩ st o s') :
    ExS Gen.prog ⟨lc, m, false⟩ (ipInit st) o s' := by
  let Z : PV := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, tot⟩
  have hz : (List.replicate 104 0 : Block) = Z.enc := by
    show _ = (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : PV).enc
    decide
  rw [hz] at hm
  have a8 : ∀ (W W' : PV) (o v : Nat) (ve : Expr), o + 8 ≤ 104 →
      splice W.enc o (encodeLE 8 v) = W'.enc → EvE Gen.prog ⟨lc, m.upd pp W.enc, false⟩ ve (.int IntTy.u64 v) →
      ExS Gen.prog ⟨lc, m.upd pp W.enc, false⟩ (.store (.int ⟨64, false⟩) (ipF o) ve) .normal
        ⟨lc, m.upd pp W'.enc, false⟩ := by
    intro W W' o v ve ho hs hv
    have := exsStoreU64At (evField0 (rr := false) (o := o) h9 (Mem.upd_same _ _ _) (by simp; omega)) hv rfl
      (Mem.upd_same m pp W.enc) (by simp; omega)
    rw [Mem.upd_upd, hs] at this; exact this
  have ap : ∀ (W W' : PV) (o : Nat) (p : Val) (ve : Expr), o + 8 ≤ 104 →
      splice W.enc o (encodeLE 8 (ptrPack p)) = W'.enc → EvE Gen.prog ⟨lc, m.upd pp W.enc, false⟩ ve p →
      ExS Gen.prog ⟨lc, m.upd pp W.enc, false⟩ (.store .ptr (ipF o) ve) .normal
        ⟨lc, m.upd pp W'.enc, false⟩ := by
    intro W W' o v ve ho hs hv
    have := exsStorePtrAt (evField0 (rr := false) (o := o) h9 (Mem.upd_same _ _ _) (by simp; omega)) hv rfl
      (Mem.upd_same m pp W.enc) (by simp; omega)
    rw [Mem.upd_upd, hs] at this; exact this
  have e0 : m = m.upd pp Z.enc := by
    funext x; simp only [Mem.upd]; split
    · rename_i h; rw [h, hm]
    · rfl
  have hend : EvE Gen.prog ⟨lc, m.upd pp ({ Z with cur := ptrPack (.ptr pb d) } : PV).enc, false⟩
      (.index (.var 0) (.var 1) 1) (.ptr pb (d + len)) := by
    refine EvE.index (EvE.var h0) (EvE.var h1) ?_
    have : (m.upd pp ({ Z with cur := ptrPack (.ptr pb d) } : PV).enc) pb = some inp := by
      rw [Mem.upd_ne _ _ hne.symm]; exact hpb
    simp [IntTy.u64, ptrAddN, this, hd]
  have hdl : ∀ m : Mem, EvE Gen.prog ⟨lc, m, false⟩ (.cond (.var 2) (.var 2)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 256)))) (.int IntTy.u64 (if dl = 0 then 256 else dl)) := by
    intro m
    by_cases h : dl = 0
    · subst h; exact EvE.cond (bc := false) (EvE.var h2) (by rfl) (EvE.cast (EvE.const _) (by rfl))
    · rw [if_neg h]
      exact EvE.cond (bc := true) (EvE.var h2) (by simp [truthy, h]) (EvE.var h2)
  rw [e0]
  refine ExS.seq (ap Z _ 0 _ _ (by decide) (PV.splice_cur _ _) (EvE.var h0)) ?_
  refine ExS.seq (ap _ _ 8 _ _ (by decide) (PV.splice_endp _ _) hend) ?_
  refine ExS.seq (ap _ _ 16 _ _ (by decide) (PV.splice_err _ _) (EvE.const .null)) ?_
  refine ExS.seq (a8 _ _ 24 _ _ (by decide) (PV.splice_dl _ _) (hdl _)) ?_
  refine ExS.seq (a8 _ _ 32 _ _ (by decide) (PV.splice_bud _ _) (EvE.var h3)) ?_
  refine ExS.seq (a8 _ _ 40 _ _ (by decide) (PV.splice_maxs _ _) (EvE.var h4)) ?_
  refine ExS.seq (a8 _ _ 48 _ _ (by decide) (PV.splice_maxstr _ _) (EvE.var h5)) ?_
  refine ExS.seq (a8 _ _ 56 _ _ (by decide) (PV.splice_alloc _ _) (sbA_c64 _ 0 (by decide))) ?_
  have pf4 : ∀ W : PV, W.pf = 0 → ExS Gen.prog ⟨lc, m.upd pp W.enc, false⟩
      (.store (.int ⟨32, true⟩) (ipF 64) (.var 6)) .normal ⟨lc, m.upd pp { W with pf := pf }.enc, false⟩ := by
    intro W hW
    have := exsStoreI32At (evField0 (rr := false) h9 (Mem.upd_same m pp W.enc) (o := 64) (by simp))
      (EvE.var h6) rfl (Mem.upd_same m pp W.enc) (by simp)
    rw [Mem.upd_upd, PV.splice_pf32 pf hpf (by rw [hW]; decide)] at this; exact this
  refine ExS.seq (pf4 _ rfl) ?_
  refine ExS.seq (ap _ _ 72 _ _ (by decide) (PV.splice_sbuf _ _) (EvE.const .null)) ?_
  refine ExS.seq (a8 _ _ 80 _ _ (by decide) (PV.splice_slen _ _) (sbA_c64 _ 0 (by decide))) ?_
  refine ExS.seq (a8 _ _ 88 _ _ (by decide) (PV.splice_scap _ _) (sbA_c64 _ 0 (by decide))) ?_
  have uc4 : ∀ W : PV, ExS Gen.prog ⟨lc, m.upd pp W.enc, false⟩
      (.store (.int ⟨32, false⟩) (ipF 96) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal
      ⟨lc, m.upd pp { W with ucp := 0 }.enc, false⟩ := by
    intro W
    have := exsStoreU32At (evField0 (rr := false) h9 (Mem.upd_same m pp W.enc) (o := 96) (by simp))
      (EvE.cast (EvE.const _) (evalCast_u32_i32_small 0 (by decide))) rfl (Mem.upd_same m pp W.enc) (by simp)
    rw [Mem.upd_upd, PV.splice_ucp] at this; exact this
  exact ExS.seq (uc4 _) hx

/-! ### The body -/

theorem Mem.erase2_same {m m0 : Mem} {pp sp : Nat} {D : List Nat} (hp : m0 pp = none) (hs : m0 sp = none)
    (h : ∀ x, x ≠ pp → x ≠ sp → x ∉ D → x ≠ allocMetaBlockId → m x = m0 x) :
    ∀ x, x ∉ D → x ≠ allocMetaBlockId → ((m.erase pp).erase sp) x = m0 x := by
  intro x hx hM
  simp only [Mem.erase]
  split
  · rename_i h1; rw [h1, hs]
  split
  · rename_i h1; rw [h1, hp]
  · rename_i h1 h2; exact h x h2 h1 hx hM

theorem Mem.erase2_ne {m : Mem} {pp sp x : Nat} (h1 : x ≠ pp) (h2 : x ≠ sp) :
    ((m.erase pp).erase sp) x = m x := by simp [Mem.erase, h1, h2]

/-- **`tg3json__parse_impl`** on a non-null input and output: the call
    terminates without undefined behaviour and establishes `DocPost`. -/
theorem parse_impl_body {d len dl bud maxs maxstr : Nat} {ev : Val} {oblk : Block}
    (h0 : lc 0 = some (.ptr pb d)) (h1 : lc 1 = some (.int IntTy.u64 len))
    (h2 : lc 2 = some (.int IntTy.u64 dl)) (h3 : lc 3 = some (.int IntTy.u64 bud))
    (h4 : lc 4 = some (.int IntTy.u64 maxs)) (h5 : lc 5 = some (.int IntTy.u64 maxstr))
    (h6 : lc 6 = some (.int IntTy.i32 (if f32 then 1 else 0))) (h7 : lc 7 = some (.ptr ob oo))
    (h8 : lc 8 = some ev)
    (wdl : dl < 18446744073709551616) (wbud : bud < 18446744073709551616)
    (wmaxs : maxs < 18446744073709551616) (wmaxstr : maxstr < 18446744073709551616)
    (hpb : m pb = some inp) (hd : d + len ≤ inp.length) (hil : inp.length < 4294967296)
    (hpbl : pb < 4294967295) (hpbM : pb ≠ allocMetaBlockId)
    (hob : m ob = some oblk) (hoo : oo + 24 ≤ oblk.length) (hobM : ob ≠ allocMetaBlockId)
    (hpo : pb ≠ ob) (hlit : m 4096 = some Gen.literals) (l_pb : 4096 ≠ pb) (l_ob : 4096 ≠ ob)
    (hA : AllocInv m) (hev : ErrArg m pb ob ev) :
    ∃ r lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_impl.body (.ret (some (.int IntTy.i32 r)))
        ⟨lc', m', false⟩ ∧ DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) f32 r ∧
      (r = 0 → DocWhy m m' dl bud maxs maxstr inp.length (valueSlice inp d (d + len)) f32) := by
  have heM : ∀ x ∈ errIds ev, x ≠ allocMetaBlockId ∧ x ≠ pb ∧ x ≠ ob ∧ x ≠ 4096 ∧ (m x).isSome := by
    rcases hev with rfl | ⟨eb, eo, blk, rfl, a1, a2, a3, a4, a5, a6⟩
    · simp [errIds]
    · intro x hx; simp [errIds] at hx; subst hx; exact ⟨a3, a4, a5, a6, by simp [a1]⟩
  rw [ip_body_eq]
  -- *out_error_pos = NULL
  obtain ⟨m1, x1, E1, k1, A1⟩ := hev.init h8
  have n1 : ∀ x, x ∉ errIds ev → m1 x = m x := k1
  have hob1 : m1 ob = some oblk := (n1 ob fun h => (heM ob h).2.2.1 rfl).trans hob
  -- init_value(out)
  obtain ⟨b2, x2, bl2, bt2, hnull⟩ := init_cell (lc := lc) (EvE.var h7) hob1 hoo hobM
  generalize hm2 : m1.upd ob b2 = m2 at x2 hnull
  have hob2 : m2 ob = some b2 := by subst hm2; simp
  have n2 : ∀ x, x ≠ ob → m2 x = m1 x := fun x hx => by subst hm2; exact Mem.upd_ne _ _ hx
  have A2 : AllocInv m2 := by subst hm2; exact sbA_AI_upd (A1 hA) (by simp [hob1]) hobM
  have hmt2 : readAllocMeta m2 = readAllocMeta m := by
    rw [← hm2, readAllocMeta_upd hobM]; exact meta_of_eq (n1 _ fun h => (heM _ h).1 rfl)
  have E2 : ErrSlot m m2 pb ev := E1.congr fun x hx => n2 x (heM x hx).2.2.1
  have g2 : ∀ x, x ∉ ob :: errIds ev → x ≠ allocMetaBlockId → m2 x = m x := fun x hx _ => by
    simp only [List.mem_cons, not_or] at hx; rw [n2 x hx.1, n1 x hx.2]
  have x0 : ExS Gen.prog ⟨lc, m1, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 7)) tcRet0 .skip) .normal
      ⟨lc, m1, false⟩ := ExS.ite (bc := false) (evLnotPtr (EvE.var h7)) (truthy_boolVal false) ExS.skip
  have x3 : ExS Gen.prog ⟨lc, m2, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 0)) tcRet0 .skip) .normal
      ⟨lc, m2, false⟩ := ExS.ite (bc := false) (evLnotPtr (EvE.var h0)) (truthy_boolVal false) ExS.skip
  -- the parser block
  have hpb2 : m2 pb = some inp := by
    rw [g2 pb (by simp only [List.mem_cons, not_or]; exact ⟨hpo, fun h => (heM pb h).2.1 rfl⟩) hpbM]; exact hpb
  have hlit2 : m2 4096 = some Gen.literals := by
    rw [g2 4096 (by simp only [List.mem_cons, not_or]; exact ⟨l_ob, fun h => (heM 4096 h).2.2.2.1 rfl⟩)
      (by decide)]; exact hlit
  rcases allocStep_cases A2 104 with ⟨hst, nx, rm, hal, hf⟩ |
    ⟨pp, m3, hst, hpl, hpM, hp2, hp3, o3, A3, n0, rm0, hal, hs104, hmt3⟩
  · have x4 := exs_alloc_dst (d := 9) (EvE.const (s := ⟨lc, m2, false⟩) (.int IntTy.u64 104)) hst
    exact ⟨0, _, m2, ExS.seq x1 (ExS.seq x0 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq_ret
      (ExS.ite (bc := true) (evLnotNull (EvE.var (by simp))) (truthy_boolVal true)
        (ExS.ret (EvE.const _)))))))), ⟨A2, E2, ⟨oblk, b2, hob, hob2, bl2, bt2⟩, Or.inr ⟨rfl, hnull, g2⟩⟩,
      fun _ => Or.inr (Or.inl ⟨nx, rm, nx, rm, hmt2.symm.trans hal, hal, by omega⟩)⟩
  have x4 := exs_alloc_dst (d := 9) (EvE.const (s := ⟨lc, m2, false⟩) (.int IntTy.u64 104)) hst
  dsimp only at x4
  have x5 : ExS Gen.prog ⟨lc.upd 9 (.ptr pp 0), m3, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 9)) tcRet0 .skip)
      .normal ⟨lc.upd 9 (.ptr pp 0), m3, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (b := pp) (o := 0) (EvE.var (by simp))) (truthy_boolVal false) ExS.skip
  have dead_pp : ∀ x, (m2 x).isSome → x ≠ pp := by rintro x hx rfl; simp [hp2] at hx
  have hE2 : ∀ x ∈ errIds ev, (m2 x).isSome := by
    rcases E2 with h | ⟨eb, eo, b, b', w, h, _, h', _⟩
    · simp [h, errIds]
    · intro x hx; rw [h] at hx; simp [errIds] at hx; subst hx; simp [h']
  have hpm : m pp = none := by
    rw [← g2 pp ?_ hpM]; exact hp2
    simp only [List.mem_cons, not_or]
    exact ⟨(dead_pp ob (by simp [hob2])).symm, fun h => dead_pp pp (hE2 pp h) rfl⟩
  -- the scratch block
  rcases allocStep_cases A3 3064 with ⟨hst2, nx, rm, hal2, hf⟩ |
    ⟨sp, m4, hst2, hsl, hsM, hs3, hs4, o4, A4, n1', rm1, hal2, hs3064, hmt4⟩
  · have x6 := exs_alloc_dst (d := 10) (EvE.const (s := ⟨lc.upd 9 (.ptr pp 0), m3, false⟩)
      (.int IntTy.u64 3064)) hst2
    have hke : ∀ x, x ≠ pp → x ≠ allocMetaBlockId → (m3.erase pp) x = m2 x := fun x h h' => by
      simp only [Mem.erase, if_neg h]; exact o3 x h h'
    refine ⟨0, _, m3.erase pp, ExS.seq x1 (ExS.seq x0 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5
      (ExS.seq x6 (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (by simp))) (truthy_boolVal true)
        (ExS.seq (ExS.freeAny (b := pp) (EvE.var (by simp [Locals.upd])) rfl hpM hp3)
          (ExS.ret (EvE.const _)))))))))))
      , ⟨vfree_AllocInv_erase A3 hpM, E2.congr fun x hx => hke x (dead_pp x (hE2 x hx)) (heM x hx).1,
      ⟨oblk, b2, hob, (hke ob (dead_pp ob (by simp [hob2])) hobM).trans hob2, bl2, bt2⟩,
      Or.inr ⟨rfl, hnull.congr (hke ob (dead_pp ob (by simp [hob2])) hobM) (by simp), ?_⟩⟩, fun _ => Or.inr (Or.inl
        ⟨n0, rm0, nx, rm, hmt2.symm.trans hal, (sbA_meta_erase hpM).trans hal2, by
          rw [hmt3] at hal2; cases hal2; omega⟩)⟩
    intro x hx hM
    by_cases h : x = pp
    · subst h; simp [Mem.erase, hpm]
    · rw [hke x h hM]; exact g2 x hx hM
  have x6 := exs_alloc_dst (d := 10) (EvE.const (s := ⟨lc.upd 9 (.ptr pp 0), m3, false⟩)
    (.int IntTy.u64 3064)) hst2
  dsimp only at x6
  let l2 := (lc.upd 9 (.ptr pp 0)).upd 10 (.ptr sp 0)
  have u2 : ∀ i, i < 9 → l2 i = lc i := fun i hi => by
    simp [l2, Locals.upd, show i ≠ 9 by omega, show i ≠ 10 by omega]
  have w9 : l2 9 = some (.ptr pp 0) := by simp [l2, Locals.upd]
  have w10 : l2 10 = some (.ptr sp 0) := by simp [l2]
  have x7 : ExS Gen.prog ⟨l2, m4, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 10))
      (.seq (.freeAny (.var 9)) tcRet0) .skip) .normal ⟨l2, m4, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var w10)) (truthy_boolVal false) ExS.skip
  have hps : pp ≠ sp := by rintro rfl; rw [hp3] at hs3; cases hs3
  have g3 : ∀ x, x ≠ pp → x ≠ sp → x ≠ allocMetaBlockId → m4 x = m2 x := fun x h h' hM => by
    rw [o4 x h' hM, o3 x h hM]
  have dead_sp : ∀ x, (m2 x).isSome → x ≠ allocMetaBlockId → x ≠ sp := by
    rintro x hx hM rfl
    rw [← o3 x (dead_pp x hx) hM, hs3] at hx; simp at hx
  have hsm : m sp = none := by
    have h1 : sp ∉ ob :: errIds ev := by
      simp only [List.mem_cons, not_or]
      exact ⟨(dead_sp ob (by simp [hob2]) hobM).symm, fun h => dead_sp sp (hE2 sp h) hsM rfl⟩
    rw [← g2 sp h1 hsM, ← o3 sp hps.symm hsM]; exact hs3
  have hp4 : m4 pp = some (List.replicate 104 0) := (o4 pp hps hpM).trans hp3
  have opb := dead_pp pb (by simp [hpb2])
  have osb := dead_sp pb (by simp [hpb2]) hpbM
  have opo := dead_pp ob (by simp [hob2])
  have oso := dead_sp ob (by simp [hob2]) hobM
  have opl := dead_pp 4096 (by simp [hlit2])
  have osl := dead_sp 4096 (by simp [hlit2]) (by decide)
  have hpb4 : m4 pb = some inp := (g3 pb opb osb hpbM).trans hpb2
  generalize hV0 : ipV pb d (d + len) dl bud maxs maxstr (if f32 then 1 else 0)
    (rm0 - 3168) = V0
  have x8 : ∀ {st o s'}, ExS Gen.prog ⟨l2, m4.upd pp V0.enc, false⟩ st o s' →
      ExS Gen.prog ⟨l2, m4, false⟩ (ipInit st) o s' := fun h =>
    ip_init (pb := pb) (inp := inp) hp4 hpb4 hd w9 opb.symm (by omega) ((u2 0 (by omega)).trans h0)
      ((u2 1 (by omega)).trans h1) ((u2 2 (by omega)).trans h2) ((u2 3 (by omega)).trans h3)
      ((u2 4 (by omega)).trans h4) ((u2 5 (by omega)).trans h5) ((u2 6 (by omega)).trans h6)
      (by cases f32 <;> decide) (by rw [hV0]; exact h)
  generalize hm5 : m4.upd pp V0.enc = m5 at x8
  have n5 : ∀ x, x ≠ pp → m5 x = m4 x := fun x hx => by subst hm5; exact Mem.upd_ne _ _ hx
  have hob5 : m5 ob = some b2 := by rw [n5 ob opo, g3 ob opo oso hobM]; exact hob2
  have hpl0 := ptrPack_lt2 hpbl (show d < 4294967296 by omega)
  have hpl1 := ptrPack_lt2 hpbl (show d + len < 4294967296 by omega)
  have hW0 : V0.WF := by
    subst hV0
    have z : W64 0 := by unfold W64; decide
    have z4 : (0 : Nat) < 4294967296 := by decide
    refine ⟨hpl0, hpl1, z, ?_, wbud, wmaxs, wmaxstr, z, ?_, z, z, z, z4, z4⟩
    · show (if dl = 0 then 256 else dl) < 18446744073709551616
      split <;> omega
    · show (if f32 then 1 else 0) < 18446744073709551616
      split <;> omega
  have hmt5 : readAllocMeta m5 = some (n0 + 1 + 1, rm0 - 104 - 3064) := by
    rw [hmt3] at hal2; cases hal2
    rw [← hm5, readAllocMeta_upd hpM]; exact hmt4
  have hs2 : 3168 ≤ rm0 := by rw [hmt3] at hal2; cases hal2; omega
  have hal0 : readAllocMeta m = some (n0, rm0) := hmt2.symm.trans hal
  have low : ∀ {mx m' : Mem}, Low mx V0 inp.length → readAllocMeta m' = readAllocMeta mx →
      DocLow m m' bud maxs maxstr inp.length := by
    rintro mx m' ⟨nx, rm, h1, h2⟩ h3
    refine ⟨n0, rm0, nx, rm, hal0, h3.trans h1, ?_⟩
    subst hV0
    change rm < reqMax inp.length ∨ stackBlockBase ≤ nx ∨ (maxs ≠ 0 ∧ maxs < reqMax inp.length) ∨
      (bud ≠ 0 ∧ bud + rm < rm0 - 3168 + reqMax inp.length) ∨ (maxstr ≠ 0 ∧ maxstr < inp.length) at h2
    omega
  have T5 : TreeCtx m5 pp pb sp ob inp V0 d (d + len) oo f32 := by
    refine ⟨⟨by subst hm5; simp, hW0, (n5 pb opb).trans hpb4, opb.symm, hpM, hpbM, hpbl, hil, ?_⟩,
      Or.inl (by subst hV0; rfl), by subst hV0; exact ⟨rfl, rfl, rfl⟩, by subst hV0; rfl, by subst hV0; rfl,
      by subst hV0; rfl, by omega, hd, ⟨_, (n5 sp hps.symm).trans hs4, by simp⟩, ⟨b2, hob5, by omega⟩,
      hps, osb, oso, hsM, opo.symm, hpo, hobM, ?_, opl, l_pb, osl, l_ob⟩
    · refine ⟨by subst hm5; exact sbA_AI_upd A4 (by simp [hp4]) hpM, fun nx rm h => ?_⟩
      rw [hmt5] at h; cases h
      subst hV0
      have := (readAllocMeta_lt hal).2
      exact ⟨by show 0 + (rm0 - 104 - 3064) ≤ rm0 - 3168; omega, by show rm0 - 3168 < _; omega⟩
    · rw [n5 4096 opl, g3 4096 opl osl (by decide)]; exact hlit2
  have hV0e : V0.err = 0 := by subst hV0; rfl
  have pre : ∀ {r s'}, ExS Gen.prog ⟨l2, m5, false⟩ ipBody3 (.ret r) s' →
      ExS Gen.prog ⟨lc, m, false⟩ ipBody (.ret r) s' := fun h =>
    ExS.seq x1 (ExS.seq x0 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq x6 (ExS.seq x7 (x8 h))))))))
  -- leading white space
  obtain ⟨v6, m6, V6, x9, T6, hfx6, e6, o6⟩ := ip_skip (st := .seq (.ite (.bin .ge none ipCUR ipEND)
    (.seq (ipErrSet (.var 0)) (ipFree 0)) .skip) (.seq (.call (some 12) 109 [.var 9, ipZ, .var 7, .var 10])
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 12)) (.seq (ipErrSet (.cond ipERR ipERR ipCUR))
      (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip)
    (ipSkip (.seq (.ite (.bin .ne none ipCUR ipEND) (.seq (ipErrSet ipCUR)
      (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip) (ipFree 1)))))) T5 w9
  obtain ⟨hw1, hw2, hw3⟩ := wsPos_spec (inp := inp) (k := d) hd (Nat.le_add_right d len)
  generalize hqd : wsPos inp d (d + len) = q at T6 hw1 hw2 hw3
  have S6 := T6.stat
  let l3 := l2.upd 11 v6
  have w3 : ∀ i, i ≠ 11 → l3 i = l2 i := fun i hi => by simp [l3, Locals.upd, hi]
  have y9 : l3 9 = some (.ptr pp 0) := (w3 9 (by omega)).trans w9
  have y10 : l3 10 = some (.ptr sp 0) := (w3 10 (by omega)).trans w10
  have y7 : l3 7 = some (.ptr ob oo) := ((w3 7 (by omega)).trans (u2 7 (by omega))).trans h7
  have y8 : l3 8 = some ev := ((w3 8 (by omega)).trans (u2 8 (by omega))).trans h8
  have y0 : l3 0 = some (.ptr pb d) := ((w3 0 (by omega)).trans (u2 0 (by omega))).trans h0
  have hEne : ∀ x ∈ errIds ev, x ≠ pp ∧ x ≠ sp := fun x hx =>
    ⟨dead_pp x (hE2 x hx), dead_sp x (hE2 x hx) (heM x hx).1⟩
  -- everything but the parser and scratch block is as after init_value
  have g6 : ∀ x, x ≠ pp → x ≠ sp → x ≠ allocMetaBlockId → m6 x = m2 x := fun x a b c => by
    rw [o6 x a, n5 x a, g3 x a b c]
  have E6 : ErrSlot m m6 pb ev := E2.congr fun x hx => g6 x (hEne x hx).1 (hEne x hx).2 (heM x hx).1
  have hob6 : m6 ob = some b2 := (g6 ob opo oso hobM).trans hob2
  have hnull6 : ValAt m6 ob oo .null [] := hnull.congr (g6 ob opo oso hobM) (by simp)
  -- failure exits: the value cell already null or about to be released
  have fail : ∀ (l : Locals) (mi m7 : Mem) (V7 : PV) (v : Value) (ids : List Nat) (blk : Block),
      l 7 = some (.ptr ob oo) → l 9 = some (.ptr pp 0) → l 10 = some (.ptr sp 0) →
      m7 pp = some V7.enc → (∃ sb : Block, m7 sp = some sb) → AllocInv m7 → ErrSlot m m7 pb ev →
      ValAt m7 ob oo v ids → FreshIds m6 ids → m7 ob = some blk → blk.length = b2.length →
      blk.take oo = b2.take oo →
      (∀ x, x ≠ pp → x ≠ sp → x ∉ ob :: (errIds ev ++ ids) → x ≠ allocMetaBlockId → m7 x = m2 x) →
      ∃ m', ExS Gen.prog ⟨l, m7, false⟩ (.seq (.call none 110 [.var 7]) (ipFree 0))
          (.ret (some (.int IntTy.i32 0))) ⟨l, m', false⟩ ∧
        DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) f32 0 ∧ readAllocMeta m' = readAllocMeta m7 := by
    intro l mi m7 V7 v ids blk a7 a9 a10 hp hs hAI hES hv hfr hob7 hbl hbt hk
    obtain ⟨sb, hs⟩ := hs
    obtain ⟨m8, y1, hv8, ⟨c0, c1, hc0, hc1, hcl, _, hct⟩, her, hke, hmt8, hAI8⟩ :=
      value_free_call l m7 ob oo v ids (.var 7) (EvE.var a7) hobM hv
    rw [hob7] at hc0; cases hc0
    have hpi : pp ∉ ids := fun h => by have := (hfr pp h).2; rw [S6.lex.1] at this; cases this
    have hsi : sp ∉ ids := fun h => by
      obtain ⟨z, hz, _⟩ := S6.spx; have := (hfr sp h).2; rw [hz] at this; cases this
    have hei : ∀ x ∈ errIds ev, x ∉ ids := fun x hx h => by
      have := (hfr x h).2
      rw [g6 x (hEne x hx).1 (hEne x hx).2 (heM x hx).1] at this
      have h2 := hE2 x hx; rw [this] at h2; simp at h2
    have hp8 := (hke pp opo.symm hpi).trans hp
    have hs8 := (hke sp oso.symm hsi).trans hs
    refine ⟨_, ExS.seq y1 (ip_free a9 a10 hp8 hs8 hps hpM hsM), ⟨vfree_AllocInv_erase
      (vfree_AllocInv_erase (hAI8 hAI) hpM) hsM, ?_, ⟨oblk, c1, hob, ?_, ?_, ?_⟩, Or.inr ⟨rfl, ?_, ?_⟩⟩,
      (sbA_meta_erase hsM).trans ((sbA_meta_erase hpM).trans hmt8)⟩
    · refine hES.congr fun x hx => ?_
      rw [Mem.erase2_ne (hEne x hx).1 (hEne x hx).2]; exact hke x (heM x hx).2.2.1 (hei x hx)
    · rw [Mem.erase2_ne opo oso]; exact hc1
    · omega
    · rw [hct, hbt, bt2]
    · exact hv8.congr (Mem.erase2_ne opo oso) (by simp)
    · refine Mem.erase2_same hpm hsm fun x a b c hM => ?_
      simp only [List.mem_cons, not_or] at c
      by_cases hxi : x ∈ ids
      · rw [her x hxi, ← g2 x (by simp [c]) hM, ← g6 x a b hM, (hfr x hxi).2]
      · rw [hke x c.1 hxi, hk x a b (by simp [c, hxi]) hM]; exact g2 x (by simp [c]) hM
  have ipge := evPtrGe (ip_ev (lc := l3) y9 S6.lex.1 (by rw [← S6.cur]; exact PV.fld_cur S6.lex.2.1) hpbl
    (by omega)) (ip_ev y9 S6.lex.1 (by rw [← S6.endp]; exact PV.fld_endp S6.lex.2.1) hpbl (by omega))
  by_cases hqe : q ≥ d + len
  · -- nothing but white space
    obtain ⟨m7, y1, E7, o7, A7⟩ := E6.set (e := .var 0) (k := d) y8 (fun x hx => (heM x hx).1) (EvE.var y0) hpbl
      (by omega)
    have hne7 : ∀ x, x = pp ∨ x = sp → m7 x = m6 x := fun x hx => o7 x fun h => by
      rcases hx with rfl | rfl
      · exact (hEne _ h).1 rfl
      · exact (hEne _ h).2 rfl
    obtain ⟨z, hz, _⟩ := S6.spx
    have hob7 : m7 ob = m6 ob := o7 ob fun h => (heM ob h).2.2.1 rfl
    have y2 := ip_free (r := 0) y9 y10 ((hne7 pp (Or.inl rfl)).trans S6.lex.1) ((hne7 sp (Or.inr rfl)).trans hz)
      hps hpM hsM
    refine ⟨0, _, _, pre (x9 (ExS.seq_ret (ExS.ite (bc := true) (gcond ipge hqe) (truthy_boolVal true)
      (ExS.seq y1 y2)))), ⟨vfree_AllocInv_erase (vfree_AllocInv_erase (A7 S6.lex.2.2.2.2.2.2.2.2.1) hpM) hsM, ?_,
      ⟨oblk, b2, hob, ?_, bl2, bt2⟩, Or.inr ⟨rfl, ?_, ?_⟩⟩, fun _ => Or.inl (by
        have h : skipWs (valueSlice inp d (d + len)) = [] := by rw [← hw1]; exact slice_nil hqe
        unfold parseDocument; simp only [h])⟩
    · exact E7.congr fun x hx => Mem.erase2_ne (hEne x hx).1 (hEne x hx).2
    · rw [Mem.erase2_ne opo oso, hob7]; exact hob6
    · exact hnull6.congr ((Mem.erase2_ne opo oso).trans hob7) (by simp)
    · refine Mem.erase2_same hpm hsm fun x a b c hM => ?_
      simp only [List.mem_cons, not_or] at c
      rw [o7 x c.2, g6 x a b hM]; exact g2 x (by simp [c]) hM
  have x10 : ExS Gen.prog ⟨l3, m6, false⟩ (.ite (.bin .ge none ipCUR ipEND)
      (.seq (ipErrSet (.var 0)) (ipFree 0)) .skip) .normal ⟨l3, m6, false⟩ :=
    ExS.ite (bc := false) (gcond' ipge hqe) (truthy_boolVal false) ExS.skip
  -- parse_value(parser, 0, out, scratch)
  have hargs : EvArgs Gen.prog ⟨l3, m6, false⟩ [.var 9, ipZ, .var 7, .var 10]
      [.ptr pp 0, .int IntTy.u64 0, .ptr ob oo, .ptr sp 0] :=
    EvArgs.cons (EvE.var y9) (EvArgs.cons (sbA_c64 _ 0 (by decide)) (EvArgs.cons (EvE.var y7)
      (EvArgs.cons (EvE.var y10) EvArgs.nil)))
  have hsl := slice_len (inp := inp) (k := d) hd
  have hslq := slice_len (inp := inp) (k := q) hd
  have hq0 : skipWs (valueSlice inp d (d + len)) ≠ [] := by
    rw [← hw1]; intro h
    have := congrArg List.length h; rw [hslq] at this; simp at this; omega
  have hdocE : ∀ g, parseValue (3 * (valueSlice inp d (d + len)).length + 1) f32 (valueSlice inp q (d + len)) = g →
      parseDocument f32 (valueSlice inp d (d + len)) = (match g with
        | none => none
        | some (v, rest) => if skipWs rest = [] then some v else none) := by
    rintro _ rfl
    unfold parseDocument
    split
    · rename_i h; exact absurd h hq0
    · rw [← hw1]
      cases parseValue (3 * (valueSlice inp d (d + len)).length + 1) f32 (valueSlice inp q (d + len)) <;> rfl
  rcases value_claim_all (d + len - q) (frameLocals [0, 1, 2, 3] [.ptr pp 0, .int IntTy.u64 0, .ptr ob oo,
      .ptr sp 0]) m6 pp pb sp ob inp V6 q (d + len) oo f32 (3 * (valueSlice inp d (d + len)).length + 1) 0 rfl
      T6 (by decide) rfl rfl rfl rfl (by omega) with
    ⟨l', m7, V7, hx, hF, hwhy⟩ | ⟨l', m7, V7, v, rest, ids, hp, hx, hF, hcur⟩
  · -- rejected
    have hsame := hF.same
    obtain ⟨hlex, ⟨_, _, hne, _⟩, _, hob7, ⟨z, hz, _⟩, _, _, _, heok, _⟩ := hF
    let l4 := l3.upd 12 (.int IntTy.i32 0)
    have z4 : ∀ i, i ≠ 12 → l4 i = l3 i := fun i hi => by simp [l4, Locals.upd, hi]
    have z9 := (z4 9 (by omega)).trans y9
    have E7 : ErrSlot m m7 pb ev := E6.congr fun x hx =>
      hsame x (by simp [(hEne x hx).1, (hEne x hx).2]) (heM x hx).1
    obtain ⟨o, he, _, ho⟩ : ∃ o, V7.err = ptrPack (.ptr pb o) ∧ pb < 4294967295 ∧ o < 4294967296 := by
      rcases heok with h | h
      · exact absurd h hne
      · exact h
    have herr : EvE Gen.prog ⟨l4, m7, false⟩ ipERR (.ptr pb o) :=
      ip_ev z9 hlex.1 (by rw [← he]; exact PV.fld_err hlex.2.1) hpbl ho
    obtain ⟨m8, y1, E8, o8, A8⟩ := E7.set (e := .cond ipERR ipERR ipCUR) (k := o)
      ((z4 8 (by omega)).trans y8) (fun x hx => (heM x hx).1) (EvE.cond (bc := true) herr rfl herr) hpbl ho
    have hob8 : m8 ob = m7 ob := o8 ob fun h => (heM ob h).2.2.1 rfl
    obtain ⟨m9, y2, hD, hmt9⟩ := fail l4 m7 m8 V7 .null [] b2 ((z4 7 (by omega)).trans y7) z9
      ((z4 10 (by omega)).trans y10) ((o8 pp fun h => (hEne pp h).1 rfl).trans hlex.1)
      ⟨z, (o8 sp fun h => (hEne sp h).2 rfl).trans hz⟩ (A8 hlex.2.2.2.2.2.2.2.2.1) E8
      (hnull6.congr (hob8.trans hob7) (by simp)) (by intro x hx; simp at hx) (hob8.trans (hob7.trans hob6)) rfl rfl
      (fun x a b c hM => by
        simp only [List.append_nil, List.mem_cons, not_or] at c
        rw [o8 x c.2, hsame x (by simp [a, b]) hM]; exact g6 x a b hM)
    refine ⟨0, l4, m9, pre (x9 (ExS.seq x10 (ExS.seq (ExS.call_dst (d := 12)
      (fn := Gen.tg3json__parse_value) hargs rfl rfl hx) (ExS.seq_ret (ExS.ite (bc := true)
        (evLnotI32 (r := 0) (by simp) (Or.inl rfl)) (truthy_boolVal true) (ExS.seq y1 y2)))))), hD, fun _ => ?_⟩
    have hmt8 : readAllocMeta m8 = readAllocMeta m7 := meta_of_eq (o8 _ fun h => (heM _ h).1 rfl)
    rcases hwhy.of_fixed hfx6 with h | h | ⟨v, rest, h, h1, h2⟩
    · exact Or.inl (hdocE _ h)
    · exact Or.inr (Or.inl (low h (hmt9.trans hmt8)))
    · by_cases hr : skipWs rest = []
      · refine Or.inr (Or.inr ⟨v, by rw [hdocE _ h]; simp [hr], ?_⟩)
        have hdlE : V0.dl = if dl = 0 then 256 else dl := by subst hV0; rfl
        rw [← hdlE]; omega
      · exact Or.inl (by rw [hdocE _ h]; simp [hr])
  -- accepted: trailing white space
  have hrl := parseValue_rest_lt hp
  obtain ⟨hs1, hk1, hk1e⟩ := rest_pos (s := []) hd hw3 (parseValue_isSuffix hp) hrl
  generalize hkk : d + len - rest.length = kr at hs1 hk1 hk1e hcur
  have hsame := hF.same
  obtain ⟨hlex, ⟨hfix, herr, hbz⟩, hpb7, hsp7, hval, hfr, _, _, hlit7, c0, c1, hc0, hc1, hcl, hct⟩ := hF
  rw [hob6] at hc0; cases hc0
  let l4 := l3.upd 12 (.int IntTy.i32 1)
  have z4 : ∀ i, i ≠ 12 → l4 i = l3 i := fun i hi => by simp [l4, Locals.upd, hi]
  have z9 := (z4 9 (by omega)).trans y9
  have T7 : TreeCtx m7 pp pb sp ob inp V7 kr (d + len) oo f32 :=
    ⟨hlex, Or.inl (by rw [herr, e6, hV0e]), hbz, by rw [hfix.2.2.2.2.2.1]; exact S6.pf, hcur,
      by unfold EndAt; rw [hfix.1]; exact S6.endp, hk1e, hd, hsp7, ⟨c1, hc1, by omega⟩, S6.pp_sp, S6.pb_sp,
      S6.ob_sp, S6.spM, S6.pp_ob, S6.pb_ob, S6.obM, hlit7, S6.l_pp, S6.l_pb, S6.l_sp, S6.l_ob⟩
  obtain ⟨v8, m8, V8, x12, T8, _, e8, o8⟩ := ip_skip (st := .seq (.ite (.bin .ne none ipCUR ipEND)
    (.seq (ipErrSet ipCUR) (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip) (ipFree 1)) T7 z9
  obtain ⟨hr1, hr2, hr3⟩ := wsPos_spec (inp := inp) (k := kr) hd hk1e
  rw [hs1] at hr1
  generalize hqr : wsPos inp kr (d + len) = qr at T8 hr1 hr2 hr3
  have S8 := T8.stat
  let l5 := l4.upd 11 v8
  have z5 : ∀ i, i ≠ 11 → l5 i = l4 i := fun i hi => by simp [l5, Locals.upd, hi]
  have t9 := (z5 9 (by omega)).trans z9
  have t10 := ((z5 10 (by omega)).trans (z4 10 (by omega))).trans y10
  have t7 := ((z5 7 (by omega)).trans (z4 7 (by omega))).trans y7
  have t8 := ((z5 8 (by omega)).trans (z4 8 (by omega))).trans y8
  have hcurE := ip_ev (lc := l5) t9 S8.lex.1 (by rw [← S8.cur]; exact PV.fld_cur S8.lex.2.1) hpbl
    (show qr < 4294967296 by omega)
  have hne := EvE.bin (op := .ne) (t := none) (v := boolVal (decide (qr ≠ d + len))) hcurE
    (ip_ev (lc := l5) t9 S8.lex.1 (by rw [← S8.endp]; exact PV.fld_endp S8.lex.2.1) hpbl
      (show d + len < 4294967296 by omega)) (by simp [evalBin, isPtr, ptrEq, ptrRel])
  have hidn : ∀ x ∈ ids, x ≠ pp ∧ x ≠ sp ∧ x ≠ ob ∧ x ∉ errIds ev ∧ m2 x = none := by
    intro x hx
    have hx6 := (hfr x hx).2
    have a1 : x ≠ pp := by rintro rfl; rw [S6.lex.1] at hx6; cases hx6
    have a2 : x ≠ sp := by rintro rfl; obtain ⟨z, hz, _⟩ := S6.spx; rw [hz] at hx6; cases hx6
    have a3 : m2 x = none := by rw [← g6 x a1 a2 (hfr x hx).1]; exact hx6
    have a4 : x ∉ errIds ev := fun h => by
      have := hE2 x h
      rw [a3] at this; simp at this
    exact ⟨a1, a2, (by rintro rfl; rw [hob2] at a3; cases a3), a4, a3⟩
  have hval8 : ValAt m8 ob oo v ids := hval.congr (o8 ob opo) fun x hx => o8 x (hidn x hx).1
  have g8 : ∀ x, x ≠ pp → x ≠ sp → x ∉ ob :: ids → x ≠ allocMetaBlockId → m8 x = m2 x := fun x a b c hM => by
    simp only [List.mem_cons, not_or] at c
    rw [o8 x a, hsame x (by simp [a, b, c]) hM, g6 x a b hM]
  have E8 : ErrSlot m m8 pb ev := E2.congr fun x hx => g8 x (hEne x hx).1 (hEne x hx).2
    (by simp only [List.mem_cons, not_or]; exact ⟨(heM x hx).2.2.1, fun h => (hidn x h).2.2.2.1 hx⟩) (heM x hx).1
  have hob8 : m8 ob = some c1 := (o8 ob opo).trans hc1
  obtain ⟨z8, hz8, _⟩ := S8.spx
  have pre2 : ∀ {r s'}, ExS Gen.prog ⟨l5, m8, false⟩ (.seq (.ite (.bin .ne none ipCUR ipEND)
      (.seq (ipErrSet ipCUR) (.seq (.call none 110 [.var 7]) (ipFree 0))) .skip) (ipFree 1)) (.ret r) s' →
      ExS Gen.prog ⟨lc, m, false⟩ ipBody (.ret r) s' := fun h =>
    pre (x9 (ExS.seq x10 (ExS.seq (ExS.call_dst (d := 12) (fn := Gen.tg3json__parse_value) hargs rfl rfl hx)
      (ExS.seq (ExS.ite (bc := false) (evLnotI32 (r := 1) (by simp) (Or.inr rfl)) (truthy_boolVal false)
        ExS.skip) (x12 h)))))
  by_cases hqr2 : qr ≠ d + len
  · -- trailing garbage
    obtain ⟨m9, y1, E9, o9, A9⟩ := E8.set (e := ipCUR) (k := qr) t8 (fun x hx => (heM x hx).1) hcurE hpbl (by omega)
    have hob9 : m9 ob = m8 ob := o9 ob fun h => (heM ob h).2.2.1 rfl
    obtain ⟨m10, y2, hD, _⟩ := fail l5 m8 m9 V8 v ids c1 t7 t9 t10
      ((o9 pp fun h => (hEne pp h).1 rfl).trans S8.lex.1)
      ⟨z8, (o9 sp fun h => (hEne sp h).2 rfl).trans hz8⟩ (A9 S8.lex.2.2.2.2.2.2.2.2.1) E9
      (hval8.congr hob9 fun x hx => o9 x (hidn x hx).2.2.2.1) hfr (hob9.trans hob8) hcl hct
      (fun x a b c hM => by
        simp only [List.mem_append, List.mem_cons, not_or] at c
        rw [o9 x c.2.1]; exact g8 x a b (by simp [c]) hM)
    exact ⟨0, l5, m10, pre2 (ExS.seq_ret (ExS.ite (bc := true) (gcond hne hqr2) (truthy_boolVal true)
      (ExS.seq y1 y2))), hD, fun _ => Or.inl (by
        have : skipWs rest ≠ [] := by
          rw [← hr1]; intro h
          have := congrArg List.length h; rw [slice_len hd] at this; simp at this; omega
        rw [hdocE _ hp]; simp [this])⟩
  -- success
  have hqe2 : qr = d + len := by omega
  have hrest : skipWs rest = [] := by rw [← hr1, slice_nil (by omega)]
  have hdoc : parseDocument f32 (valueSlice inp d (d + len)) = some v := by
    rw [hdocE _ hp]; simp [hrest]
  have y2 := ip_free (r := 1) t9 t10 S8.lex.1 hz8 hps hpM hsM
  refine ⟨1, l5, _, pre2 (ExS.seq (ExS.ite (bc := false) (gcond' hne hqr2) (truthy_boolVal false) ExS.skip) y2),
    ⟨vfree_AllocInv_erase (vfree_AllocInv_erase S8.lex.2.2.2.2.2.2.2.2.1 hpM) hsM,
    E8.congr fun x hx => Mem.erase2_ne (hEne x hx).1 (hEne x hx).2,
    ⟨oblk, c1, hob, (Mem.erase2_ne opo oso).trans hob8, hcl.trans bl2, hct.trans bt2⟩,
    Or.inl ⟨rfl, v, ids, hdoc, hval8.congr (Mem.erase2_ne opo oso) fun x hx =>
      Mem.erase2_ne (hidn x hx).1 (hidn x hx).2.1, fun x hx => ⟨(hfr x hx).1, ?_⟩, ?_⟩⟩, fun h => by cases h⟩
  · rw [← g2 x (by simp only [List.mem_cons, not_or]; exact ⟨(hidn x hx).2.2.1, (hidn x hx).2.2.2.1⟩) (hfr x hx).1]
    exact (hidn x hx).2.2.2.2
  · refine Mem.erase2_same hpm hsm fun x a b c hM => ?_
    simp only [List.mem_cons, List.mem_append, not_or] at c
    rw [g8 x a b (by simp [c]) hM]; exact g2 x (by simp [c]) hM

end

/-! ### Calls -/

/-- Caller-side conditions of a document parse: the text is
    `inp[d, d + len)`, the output cell and the optional error slot are
    writable and apart from the text. -/
structure DocArgs (m : Mem) (pb d len ob oo : Nat) (inp : Bytes) (ev : Val) : Prop where
  hpb : m pb = some inp
  hd : d + len ≤ inp.length
  hil : inp.length < 4294967296
  hpbl : pb < 4294967295
  hpbM : pb ≠ allocMetaBlockId
  hob : ∃ oblk : Block, m ob = some oblk ∧ oo + 24 ≤ oblk.length
  hobM : ob ≠ allocMetaBlockId
  hpo : pb ≠ ob
  hlit : m 4096 = some Gen.literals
  l_pb : 4096 ≠ pb
  l_ob : 4096 ≠ ob
  hA : AllocInv m
  hev : ErrArg m pb ob ev

section
variable {lc : Locals} {m : Mem} {pb d len ob oo dl bud maxs maxstr : Nat} {inp : Bytes} {ev : Val}
  {f32 : Bool}

/-- **`tg3json__parse_impl`**, call form. -/
theorem parse_impl_call (A : DocArgs m pb d len ob oo inp ev) {i : Nat} {args : List Expr}
    (wdl : dl < 18446744073709551616) (wbud : bud < 18446744073709551616)
    (wmaxs : maxs < 18446744073709551616) (wmaxstr : maxstr < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pb d, .int IntTy.u64 len, .int IntTy.u64 dl,
      .int IntTy.u64 bud, .int IntTy.u64 maxs, .int IntTy.u64 maxstr,
      .int IntTy.i32 (if f32 then 1 else 0), .ptr ob oo, ev]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 111 args) .normal
        ⟨lc.upd i (.int IntTy.i32 r), m', false⟩ ∧
      DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) f32 r ∧
      (r = 0 → DocWhy m m' dl bud maxs maxstr inp.length (valueSlice inp d (d + len)) f32) := by
  obtain ⟨oblk, hob, hoo⟩ := A.hob
  obtain ⟨r, l', m', hx, hD⟩ := parse_impl_body (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [.ptr pb d, .int IntTy.u64 len, .int IntTy.u64 dl, .int IntTy.u64 bud, .int IntTy.u64 maxs,
      .int IntTy.u64 maxstr, .int IntTy.i32 (if f32 then 1 else 0), .ptr ob oo, ev]) (f32 := f32)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl wdl wbud wmaxs wmaxstr A.hpb A.hd A.hil A.hpbl A.hpbM hob hoo A.hobM
    A.hpo A.hlit A.l_pb A.l_ob A.hA A.hev
  exact ⟨r, m', ExS.call_dst (fn := Gen.tg3json__parse_impl) ha rfl rfl hx, hD⟩

/-- **`tg3json_parse_n`** (113). -/
theorem parse_n_correct (A : DocArgs m pb d len ob oo inp ev) {i : Nat} {args : List Expr}
    (wdl : dl < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pb d, .int IntTy.u64 len, .int IntTy.u64 dl,
      .ptr ob oo, ev]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 113 args) .normal
        ⟨lc.upd i (.int IntTy.i32 r), m', false⟩ ∧
      DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) false r ∧
      (r = 0 → DocWhy m m' dl 0 0 0 inp.length (valueSlice inp d (d + len)) false) := by
  let fl := frameLocals [0, 1, 2, 3, 4] [.ptr pb d, .int IntTy.u64 len, .int IntTy.u64 dl, .ptr ob oo, ev]
  have z : EvE Gen.prog ⟨fl, m, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int IntTy.u64 0) := sbA_c64 _ 0 (by decide)
  obtain ⟨r, m', hx, hD⟩ := parse_impl_call (lc := fl) (f32 := false) (i := 5) A wdl (by decide) (by decide)
    (by decide) (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl)
      (EvArgs.cons (EvE.var (i := 2) rfl) (EvArgs.cons z (EvArgs.cons z (EvArgs.cons z
        (EvArgs.cons (EvE.const (.int IntTy.i32 0)) (EvArgs.cons (EvE.var (i := 3) rfl)
          (EvArgs.cons (EvE.var (i := 4) rfl) EvArgs.nil)))))))))
  exact ⟨r, m', ExS.call_dst (fn := Gen.tg3json_parse_n) ha rfl rfl
    (ExS.seq hx (ExS.ret (EvE.var (by simp)))), hD⟩

/-- **`tg3json_parse`** (114) on a range `[begin, end)` of one block. -/
theorem parse_correct (A : DocArgs m pb d len ob oo inp ev) {i : Nat} {args : List Expr}
    (wdl : dl < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pb d, .ptr pb (d + len), .int IntTy.u64 dl,
      .ptr ob oo, ev]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 114 args) .normal
        ⟨lc.upd i (.int IntTy.i32 r), m', false⟩ ∧
      DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) false r ∧
      (r = 0 → DocWhy m m' dl 0 0 0 inp.length (valueSlice inp d (d + len)) false) := by
  have hd := A.hd
  have hil := A.hil
  let fl := frameLocals [0, 1, 2, 3, 4] [.ptr pb d, .ptr pb (d + len), .int IntTy.u64 dl, .ptr ob oo, ev]
  let l1 := fl.upd 5 (.int IntTy.u64 len)
  have g : ExS Gen.prog ⟨fl, m, false⟩ (.ite (.lor (.lor (.un .lnot ⟨32, true⟩ (.var 0))
      (.un .lnot ⟨32, true⟩ (.var 1))) (.bin .lt none (.var 1) (.var 0)))
      (.seq (.ite (.var 4) (.store .ptr (.var 4) (.var 0)) .skip) (.ret (some (.const (.int ⟨32, true⟩ 0)))))
      .skip) .normal ⟨fl, m, false⟩ :=
    ExS.ite (bc := false) (EvE.lor_false (EvE.lor_false (evLnotPtr (b := pb) (o := d) (EvE.var rfl))
      (truthy_boolVal false) (evLnotPtr (b := pb) (o := d + len) (EvE.var rfl)) (truthy_boolVal false))
      (truthy_boolVal false) (gcond' (evPtrLt (pb := pb) (x := d + len) (y := d) (EvE.var rfl) (EvE.var rfl))
        (by omega)) (truthy_boolVal false)) (truthy_boolVal false) ExS.skip
  have hs : ExS Gen.prog ⟨fl, m, false⟩ (.set 5 (.cast ⟨64, false⟩ (.bin .sub none (.var 1) (.var 0))))
      .normal ⟨l1, m, false⟩ := by
    refine ExS.set (EvE.cast (EvE.bin (va := .ptr pb (d + len)) (vb := .ptr pb d) (EvE.var rfl) (EvE.var rfl)
      (by simp [evalBin, isPtr, ptrDiff]; rfl)) ?_)
    have hw : IntTy.i64.wrap ((d : Int) + (len : Int) - (d : Int)) = len := by
      simp only [IntTy.wrap, IntTy.i64, IntTy.modulus]; omega
    rw [hw]
    simp only [evalCast, IntTy.i64, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u64]
    simp; omega
  have z : EvE Gen.prog ⟨l1, m, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int IntTy.u64 0) := sbA_c64 _ 0 (by decide)
  obtain ⟨r, m', hx, hD⟩ := parse_impl_call (lc := l1) (f32 := false) (i := 6) A wdl (by decide) (by decide)
    (by decide) (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 5) rfl)
      (EvArgs.cons (EvE.var (i := 2) rfl) (EvArgs.cons z (EvArgs.cons z (EvArgs.cons z
        (EvArgs.cons (EvE.const (.int IntTy.i32 0)) (EvArgs.cons (EvE.var (i := 3) rfl)
          (EvArgs.cons (EvE.var (i := 4) rfl) EvArgs.nil)))))))))
  exact ⟨r, m', ExS.call_dst (fn := Gen.tg3json_parse) ha rfl rfl
    (ExS.seq g (ExS.seq hs (ExS.seq hx (ExS.ret (EvE.var (by simp)))))), hD⟩

/-- **`tg3json_parse_n_opts`** (112) with an options struct
    `{ depth_limit@0, memory_budget@8, max_single_alloc@16,
    max_string_length@24, parse_float32@32 }`; `parse_float32` is 0 or 1. -/
theorem parse_n_opts_correct (A : DocArgs m pb d len ob oo inp ev) {i xb xo : Nat} {xblk : Block}
    {args : List Expr} (hx : m xb = some xblk) (f0 : Fld xblk xo dl) (f8 : Fld xblk (xo + 8) bud)
    (f16 : Fld xblk (xo + 16) maxs) (f24 : Fld xblk (xo + 24) maxstr)
    (f32' : Fld32 xblk (xo + 32) (if f32 then 1 else 0))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pb d, .int IntTy.u64 len, .ptr xb xo, .ptr ob oo, ev]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 112 args) .normal
        ⟨lc.upd i (.int IntTy.i32 r), m', false⟩ ∧
      DocPost m m' pb ob oo ev (valueSlice inp d (d + len)) f32 r ∧
      (r = 0 → DocWhy m m' dl bud maxs maxstr inp.length (valueSlice inp d (d + len)) f32) := by
  have hl := f32'.1
  let fl := frameLocals [0, 1, 2, 3, 4] [.ptr pb d, .int IntTy.u64 len, .ptr xb xo, .ptr ob oo, ev]
  have ld : ∀ (l : Locals) (o v : Nat), l 2 = some (.ptr xb xo) → Fld xblk (xo + o) v →
      EvE Gen.prog ⟨l, m, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 2) o)) (.int IntTy.u64 v) :=
    fun l o v h hf => evLoadFld (evFieldShift (EvE.var h) hx (by have := hf.1; omega)) hx hf
  let l1 := fl.upd 5 (.int IntTy.u64 dl)
  let l2 := l1.upd 6 (.int IntTy.u64 bud)
  let l3 := l2.upd 7 (.int IntTy.u64 maxs)
  let l4 := l3.upd 8 (.int IntTy.u64 maxstr)
  let l5 := l4.upd 9 (.int IntTy.i32 (if f32 then 1 else 0))
  have hpf : EvE Gen.prog ⟨l4, m, false⟩ (.load (.int ⟨32, true⟩) (.field (.var 2) 32))
      (.int IntTy.i32 (if f32 then 1 else 0)) :=
    evLoadIntAt l4 m false _ xb (xo + 32) xblk IntTy.i32 4 _ (evFieldShift (EvE.var rfl) hx (by omega)) rfl hx
      hl (by cases f32 <;> decide) f32'.2.1
  obtain ⟨r, m', hy, hD⟩ := parse_impl_call (lc := l5) (f32 := f32) (i := 10) A f0.2.2 f8.2.2 f16.2.2 f24.2.2
    (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl)
      (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl)
        (EvArgs.cons (EvE.var (i := 8) rfl) (EvArgs.cons (EvE.var (i := 9) rfl) (EvArgs.cons (EvE.var (i := 3) rfl)
          (EvArgs.cons (EvE.var (i := 4) rfl) EvArgs.nil)))))))))
  exact ⟨r, m', ExS.call_dst (fn := Gen.tg3json_parse_n_opts) ha rfl rfl
    (ExS.seq (ExS.ite (bc := true) (EvE.var (i := 2) (v := .ptr xb xo) rfl) rfl
      (ExS.seq (ExS.set (ld fl 0 dl rfl f0)) (ExS.seq (ExS.set (ld l1 8 bud rfl f8))
        (ExS.seq (ExS.set (ld l2 16 maxs rfl f16)) (ExS.seq (ExS.set (ld l3 24 maxstr rfl f24))
          (ExS.set hpf)))))) (ExS.seq hy (ExS.ret (EvE.var (by simp))))), hD⟩

/-- Acceptance: a valid document within the depth limit is parsed to its value
    unless a resource runs out during the call. -/
theorem DocPost.accept {m' : Mem} {r N : Nat} {src : Bytes} {v : Value}
    (h : DocPost m m' pb ob oo ev src f32 r) (hw : r = 0 → DocWhy m m' dl bud maxs maxstr N src f32)
    (hv : parseDocument f32 src = some v) (hd : v.height ≤ if dl = 0 then 256 else dl)
    (hr : ¬ DocLow m m' bud maxs maxstr N) : r = 1 ∧ ∃ ids, ValAt m' ob oo v ids := by
  rcases h.2.2.2 with ⟨h1, w, ids, h2, h3, _⟩ | ⟨h1, _⟩
  · rw [hv] at h2; cases h2; exact ⟨h1, ids, h3⟩
  · rcases hw h1 with h | h | ⟨w, h, h'⟩
    · rw [hv] at h; cases h
    · exact absurd h hr
    · rw [hv] at h; cases h; omega

end

end GlTF.C.Proofs
