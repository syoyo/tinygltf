/-
  T4 JSON tree parser: the state between two steps of a container parse
  (`RunAt`), and the cursor steps shared by values, arrays and objects.
-/
import GlTF.C.Proofs.T4TreeFrame
import GlTF.C.Proofs.T4TreeClaims
import GlTF.C.Proofs.T4SkipWs

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Static facts of a call -/

/-- `TreeCtx`, as named facts. -/
structure Stat (m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V : PV) (k0 e oo : Nat)
    (f32 : Bool) : Prop where
  lex : LexCtx m pp pb inp V
  eok : ErrOK pb V
  bz : ParserBufZero V
  pf : V.pf = if f32 then 1 else 0
  cur : CurAt V pb k0
  endp : EndAt V pb e
  hke : k0 ≤ e
  he : e ≤ inp.length
  spx : ∃ sblk : Block, m sp = some sblk ∧ sblk.length = 3064
  obx : ∃ oblk : Block, m ob = some oblk ∧ oo + 24 ≤ oblk.length
  lit : m 4096 = some Gen.literals
  pp_pb : pp ≠ pb
  pp_sp : pp ≠ sp
  pb_sp : pb ≠ sp
  ob_sp : ob ≠ sp
  pp_ob : pp ≠ ob
  pb_ob : pb ≠ ob
  ppM : pp ≠ allocMetaBlockId
  pbM : pb ≠ allocMetaBlockId
  spM : sp ≠ allocMetaBlockId
  obM : ob ≠ allocMetaBlockId
  l_pp : 4096 ≠ pp
  l_pb : 4096 ≠ pb
  l_sp : 4096 ≠ sp
  l_ob : 4096 ≠ ob
  hpb : pb < 4294967295
  hil : inp.length < 4294967296

theorem TreeCtx.stat {m pp pb sp ob inp V k0 e oo f32}
    (h : TreeCtx m pp pb sp ob inp V k0 e oo f32) : Stat m pp pb sp ob inp V k0 e oo f32 := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13,
    b14, b15, b16, b17, b18, b19, b20, b21, b22⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b2, b3, b4, b5, b6, b7, b8, b9, b10, b18, a4, b11,
    b12, b13, b15, b16, a5, a6, b14, b17, b19, b20, b21, b22, a7, a8⟩

/-! ### The running state -/

/-- State between two steps of the parse that started in `m0` with parser `V0`:
    parser block `V`, cursor `k`, and `own` the blocks allocated so far. -/
structure RunAt (m0 m : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V0 V : PV) (k : Nat)
    (own : List Nat) : Prop where
  lex : LexCtx m pp pb inp V
  eok : ErrOK pb V
  fixed : ParserFixed V0 V
  bz : ParserBufZero V
  err : V0.err ≠ 0 → V.err = V0.err
  cur : CurAt V pb k
  hk : k ≤ inp.length
  spx : ∃ sblk : Block, m sp = some sblk ∧ sblk.length = 3064
  keep : Keep m0 m [pp, sp]
  fresh : FreshIds m0 own
  nn : NoNew m0 m own
  olive : ∀ x ∈ own, (m x).isSome

section
variable {m0 m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V0 V V1 : PV} {k0 e oo k k1 : Nat}
  {f32 : Bool} {own own1 : List Nat}

theorem Stat.run (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) :
    RunAt m0 m0 pp pb sp ob inp V0 V0 k0 [] :=
  ⟨S.lex, S.eok, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, S.bz, fun _ => rfl, S.cur,
    Nat.le_trans S.hke S.he, S.spx, fun _ _ _ _ => rfl, fun _ h => by simp at h, fun _ h _ _ => h, fun _ h => by simp at h⟩

theorem Stat.live (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) :
    (m0 pp).isSome ∧ (m0 pb).isSome ∧ (m0 sp).isSome ∧ (m0 ob).isSome ∧ (m0 4096).isSome := by
  obtain ⟨_, h1, _⟩ := S.spx
  obtain ⟨_, h2, _⟩ := S.obx
  exact ⟨by rw [S.lex.1]; rfl, by rw [S.lex.2.2.1]; rfl, by rw [h1]; rfl, by rw [h2]; rfl,
    by rw [S.lit]; rfl⟩

/-- Blocks dead at the start are none of the fixed blocks. -/
theorem Stat.dead_ne (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) {x : Nat} (hx : m0 x = none) :
    x ≠ pp ∧ x ≠ pb ∧ x ≠ sp ∧ x ≠ ob ∧ x ≠ 4096 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.live
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp_all)

theorem RunAt.ob_eq (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) : m ob = m0 ob :=
  R.keep ob (by simp [S.pp_ob.symm, S.ob_sp]) S.obM S.live.2.2.2.1

theorem RunAt.lit (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) : m 4096 = some Gen.literals := by
  rw [R.keep 4096 (by simp [S.l_pp, S.l_sp]) (by decide) S.live.2.2.2.2]; exact S.lit

theorem RunAt.endp (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) : EndAt V pb e := by
  unfold EndAt; rw [R.fixed.1]; exact S.endp

theorem RunAt.live0 (R : RunAt m0 m pp pb sp ob inp V0 V k own) {x : Nat}
    (hM : x ≠ allocMetaBlockId) (hx : m x = none) : m0 x = none := by
  by_cases h : x ∈ [pp, sp]
  · obtain ⟨b, hb, _⟩ := R.spx
    simp at h; rcases h with rfl | rfl
    · rw [R.lex.1] at hx; cases hx
    · rw [hb] at hx; cases hx
  · cases h0 : m0 x with
    | none => rfl
    | some b => rw [R.keep x h hM (by simp [h0]), h0] at hx; cases hx

theorem ParserFixed.trans {A B C : PV} (h1 : ParserFixed A B) (h2 : ParserFixed B C) :
    ParserFixed A C := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

/-- Generic step: everything live at the start except parser and scratch block
    is untouched, and the owned set is updated to `own1`. -/
theorem RunAt.step (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (hlex : LexCtx m1 pp pb inp V1) (heok : ErrOK pb V1) (hfix : ParserFixed V V1)
    (hbz : ParserBufZero V1) (herr : V.err ≠ 0 → V1.err = V.err) (hcur : CurAt V1 pb k1)
    (hk1 : k1 ≤ inp.length)
    (hsp : ∃ sblk : Block, m1 sp = some sblk ∧ sblk.length = 3064)
    (hk : ∀ x, x ≠ pp → x ≠ sp → x ≠ allocMetaBlockId → (m0 x).isSome → m1 x = m x)
    (hf : FreshIds m0 own1) (hn : ∀ x, m0 x = none → x ≠ allocMetaBlockId → x ∉ own1 → m1 x = none)
    (hol : ∀ x ∈ own1, (m1 x).isSome) :
    RunAt m0 m1 pp pb sp ob inp V0 V1 k1 own1 := by
  refine ⟨hlex, heok, R.fixed.trans hfix, hbz, fun h => ?_, hcur, hk1, hsp, ?_, hf, hn, hol⟩
  · have := R.err h; rw [herr (by rw [this]; exact h), this]
  · intro x hx hM hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [hk x hx.1 hx.2 hM hs]; exact R.keep x (by simp [hx]) hM hs

/-- A write to an owned (or otherwise initially dead) block. -/
theorem RunAt.upd_own (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) {b : Nat} {blk : Block} (hb : b ∈ own)
    (hl : (m b).isSome) : RunAt m0 (m.upd b blk) pp pb sp ob inp V0 V k own := by
  obtain ⟨hM, hd⟩ := R.fresh b hb
  obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  refine R.step ⟨by simp [Mem.upd, n1.symm, a1], a2, by simp [Mem.upd, n2.symm, a3], a4, a5, a6, a7,
    a8, sbA_AV_upd a9 hl hM⟩ R.eok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ R.bz (fun _ => rfl) R.cur R.hk
    (by simpa [Mem.upd, n3.symm] using R.spx) ?_ R.fresh ?_ ?_
  · intro x _ _ _ hs
    have : x ≠ b := by rintro rfl; simp [hd] at hs
    simp [Mem.upd, this]
  · intro x hx hxM hxo
    have : x ≠ b := by rintro rfl; exact hxo hb
    simp only [Mem.upd, if_neg this]; exact R.nn x hx hxM hxo
  · intro x hx; simp only [Mem.upd]; split
    · rfl
    · exact R.olive x hx

/-- A write of the parser block. -/
theorem RunAt.upd_cur (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (h1 : k1 ≤ inp.length) :
    RunAt m0 (m.upd pp { V with cur := ptrPack (.ptr pb k1) }.enc) pp pb sp ob inp V0
      { V with cur := ptrPack (.ptr pb k1) } k1 own := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  refine R.step ⟨by simp, psr_WF_cur a2 a7 (by omega), by simp [Mem.upd, a4.symm, a3], a4, a5, a6, a7,
    a8, sbA_AV_upd a9 (by simp [a1]) a5⟩ R.eok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ R.bz (fun _ => rfl) rfl
    h1 (by simpa [Mem.upd, S.pp_sp.symm] using R.spx) ?_ R.fresh ?_ ?_
  · intro x h _ _ _; simp [Mem.upd, h]
  · intro x hx hxM hxo
    simp only [Mem.upd, if_neg (S.dead_ne hx).1]; exact R.nn x hx hxM hxo
  · intro x hx; simp only [Mem.upd]; split
    · rfl
    · exact R.olive x hx

/-! ### Cursor steps -/

theorem slice_eq (inp : Bytes) (k e : Nat) :
    valueSlice inp k e = List.drop k (List.take e inp) := by
  unfold valueSlice; rw [List.drop_take]

theorem slice_len (he : e ≤ inp.length) : (valueSlice inp k e).length = e - k := by
  unfold valueSlice; simp; omega

theorem slice_nil (h : e ≤ k) : valueSlice inp k e = [] := by
  unfold valueSlice; rw [show e - k = 0 by omega]; simp

theorem slice_cons (hk : k < e) (he : e ≤ inp.length) :
    ∃ c, inp[k]? = some c ∧ valueSlice inp k e = c :: valueSlice inp (k + 1) e := by
  have hkl : k < inp.length := by omega
  refine ⟨inp[k], List.getElem?_eq_getElem hkl, ?_⟩
  rw [slice_eq, slice_eq]
  exact psr_slice hk he (List.getElem?_eq_getElem hkl)

theorem skipWs_suffix : ∀ l : Bytes, ∃ p, l = p ++ skipWs l
  | [] => ⟨[], rfl⟩
  | b :: bs => by
    unfold skipWs
    split
    · obtain ⟨p, hp⟩ := skipWs_suffix bs
      exact ⟨b :: p, by rw [List.cons_append, ← hp]⟩
    · exact ⟨[], rfl⟩

/-- A suffix of the slice at `k` is the slice at the position it starts. -/
theorem slice_suffix {p r : Bytes} (he : e ≤ inp.length) (hke : k ≤ e)
    (h : valueSlice inp k e = p ++ r) :
    valueSlice inp (e - r.length) e = r ∧ k ≤ e - r.length ∧ e - r.length + r.length = e := by
  have hl := congrArg List.length h
  rw [slice_len he, List.length_append] at hl
  have h2 := congrArg (List.drop p.length) h
  rw [List.drop_left, slice_eq, List.drop_drop, ← slice_eq] at h2
  refine ⟨?_, by omega, by omega⟩
  rw [show e - r.length = k + p.length by omega]; exact h2

/-- Position after skipping white space from `k`. -/
def wsPos (inp : Bytes) (k e : Nat) : Nat := e - (skipWs (valueSlice inp k e)).length

theorem wsPos_spec (he : e ≤ inp.length) (hke : k ≤ e) :
    valueSlice inp (wsPos inp k e) e = skipWs (valueSlice inp k e) ∧ k ≤ wsPos inp k e ∧
      wsPos inp k e ≤ e := by
  obtain ⟨p, hp⟩ := skipWs_suffix (valueSlice inp k e)
  obtain ⟨h1, h2, h3⟩ := slice_suffix he hke hp
  exact ⟨h1, h2, by unfold wsPos; omega⟩

theorem RunAt.evCur {lc : Locals} {rr : Bool} (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (h0 : lc 0 = some (.ptr pp 0)) : EvE Gen.prog ⟨lc, m, rr⟩ psCUR (.ptr pb k) :=
  psr_evCur h0 R.lex.1 R.lex.2.1 R.cur R.lex.2.2.2.2.2.2.1
    (Nat.lt_of_le_of_lt R.hk R.lex.2.2.2.2.2.2.2.1)

theorem RunAt.evEnd {lc : Locals} {rr : Bool} (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (h0 : lc 0 = some (.ptr pp 0)) : EvE Gen.prog ⟨lc, m, rr⟩ psEND (.ptr pb e) :=
  psr_evEnd h0 R.lex.1 R.lex.2.1 (R.endp S) S.hpb (Nat.lt_of_le_of_lt S.he S.hil)

/-- Statement `parser->cur = pN;`. -/
def tsStoreCur (d : Nat) : Stmt := .store .ptr (.field (.var 0) 0) (.var d)
/-- Statement `pN = tg3json__skip_ws(parser->cur, parser->end);`. -/
def tsSkip (d : Nat) : Stmt := .call (some d) 55 [psCUR, psEND]
/-- Statement `++parser->cur;`. -/
def tsAdv : Stmt := .store .ptr (.field (.var 0) 0) (.field psCUR 1)

theorem RunAt.skip {lc : Locals} {d : Nat} (hd : d ≠ 0)
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (hke : k ≤ e) (h0 : lc 0 = some (.ptr pp 0)) :
    ∃ v m1 V1, ExS Gen.prog ⟨lc, m, false⟩ (tsSkip d) .normal ⟨lc.upd d v, m, false⟩ ∧
      ExS Gen.prog ⟨lc.upd d v, m, false⟩ (tsStoreCur d) .normal ⟨lc.upd d v, m1, false⟩ ∧
      RunAt m0 m1 pp pb sp ob inp V0 V1 (wsPos inp k e) own ∧ V1.err = V.err ∧
      (∀ x, x ≠ pp → m1 x = m x) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [psCUR, psEND] [.ptr pb k, .ptr pb e] :=
    EvArgs.cons (R.evCur h0) (EvArgs.cons (R.evEnd S h0) EvArgs.nil)
  obtain ⟨l', hx⟩ := skip_ws_correct (frameLocals [0, 1] [.ptr pb k, .ptr pb e]) m pb k e inp
    rfl rfl R.lex.2.2.1 S.he hke
  have hcall := ExS.call_dst (d := d) (f := 55) (fn := Gen.tg3json__skip_ws) hargs rfl rfl hx
  obtain ⟨_, hw2, hw3⟩ := wsPos_spec S.he hke
  have hst := exs_store_ptr (o := 0) (j := 0) (lc := lc.upd d (.ptr pb (wsPos inp k e)))
    (e := .var d) (p := .ptr pb (wsPos inp k e))
    (by simp [Locals.upd, Ne.symm hd, h0]) R.lex.1 (by simp) (EvE.var (by simp))
  rw [PV.splice_cur] at hst
  exact ⟨_, _, _, hcall, hst, R.upd_cur S (Nat.le_trans hw3 S.he), rfl, fun x hx => by
    simp [Mem.upd, hx]⟩

theorem RunAt.adv {lc : Locals}
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (hke : k < e) (h0 : lc 0 = some (.ptr pp 0)) :
    ∃ m1 V1, ExS Gen.prog ⟨lc, m, false⟩ tsAdv .normal ⟨lc, m1, false⟩ ∧
      RunAt m0 m1 pp pb sp ob inp V0 V1 (k + 1) own ∧ V1.err = V.err ∧
      (∀ x, x ≠ pp → m1 x = m x) := by
  have hkl : k + 1 ≤ inp.length := Nat.le_trans hke S.he
  have hst := exs_store_ptr (o := 0) (j := 0) h0 R.lex.1 (by simp)
    (evFieldShift (off := 1) (R.evCur (rr := false) h0) R.lex.2.2.1 hkl)
  rw [PV.splice_cur] at hst
  exact ⟨_, _, hst, R.upd_cur S hkl, rfl, fun x hx => by simp [Mem.upd, hx]⟩

/-- `*parser->cur` as an `int`. -/
def tsByte : Expr := .cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) psCUR)

theorem i8_eq_iff (c : UInt8) (K : Nat) (hK : K < 128) :
    (IntTy.i8.toInt c.toNat = (K : Int)) ↔ c.toNat = K := by
  have hcl := UInt8.toNat_lt c
  simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
  split <;> simp_all <;> omega

theorem RunAt.evEq {lc : Locals} {K : Nat} {c : UInt8} (hK : K < 128)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own)
    (hc : inp[k]? = some c) (h0 : lc 0 = some (.ptr pp 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ K)))
      (boolVal (decide (c.toNat = K))) ∧
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ne (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ K)))
      (boolVal (decide (c.toNat ≠ K))) := by
  have hkl : k < inp.length := (List.getElem?_eq_some_iff.mp hc).1
  have hl : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int ⟨8, true⟩) psCUR) (.int IntTy.i8 c.toNat) :=
    EvE.load (R.evCur h0) (load_i8_byte m pb inp k c R.lex.2.2.1 hkl hc)
  have hcl := UInt8.toNat_lt c
  obtain ⟨r1, r2⟩ := i8_toInt_range c.toNat hcl
  have e1 := i32_toInt_wrap (IntTy.i8.toInt c.toNat) (by omega) (by omega)
  have e2 : IntTy.i32.toInt K = K := by simp [IntTy.toInt, IntTy.i32]; omega
  have hd := i8_eq_iff c K hK
  simp only [IntTy.i32] at e1 e2
  constructor
  · refine EvE.bin (EvE.cast hl rfl) (EvE.const _) ?_
    simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok,
      e1, e2, hd]
    rfl
  · refine EvE.bin (EvE.cast hl rfl) (EvE.const _) ?_
    simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok,
      e1, e2, ne_eq, hd]
    try simp

/-! ### Calls on a sub-cell -/

theorem RunAt.ctx (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (hke : k ≤ e) {b q : Nat} {blk : Block}
    (hb : b ∈ own) (hm : m b = some blk) (hq : q + 24 ≤ blk.length) :
    TreeCtx m pp pb sp b inp V k e q f32 := by
  obtain ⟨hM, hd⟩ := R.fresh b hb
  obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hd
  exact ⟨R.lex, R.eok, R.bz, by rw [R.fixed.2.2.2.2.2.1]; exact S.pf, R.cur, R.endp S, hke, S.he, R.spx,
    ⟨blk, hm, hq⟩, S.pp_sp, S.pb_sp, n3, S.spM, n1.symm, n2.symm, hM, R.lit S, S.l_pp, S.l_pb, S.l_sp,
    n5.symm⟩

theorem RunAt.out (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) {b q : Nat} {v : Value} {ids : List Nat}
    (hb : b ∈ own) (F : TreeOutFrame m m1 pp pb sp b inp V V1 q v ids) (hcur : CurAt V1 pb k1)
    (hk1 : k1 ≤ inp.length) :
    RunAt m0 m1 pp pb sp ob inp V0 V1 k1 (own ++ ids) ∧ V1.err = V.err ∧
      (∀ x, x ∈ own → x ≠ b → (m x).isSome → m1 x = m x) ∧ (∀ x ∈ ids, x ∉ own ∨ m x = none) := by
  obtain ⟨hM, hd⟩ := R.fresh b hb
  obtain ⟨hlex, ⟨hfix, herr, hbz⟩, hpb, hsp, hval, hfr, hkeep, hno, hlit, hcell⟩ := F
  have hkp : ∀ x, x ∈ own → x ≠ b → (m x).isSome → m1 x = m x := by
    intro x hx hxb hs
    obtain ⟨hxM, hxd⟩ := R.fresh x hx
    obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hxd
    refine hkeep x ?_ hxM hs
    simp only [List.mem_cons, not_or]
    exact ⟨n1, n2, n3, hxb, fun h => by rw [(hfr x h).2] at hs; simp at hs⟩
  refine ⟨R.step hlex (by unfold ErrOK; rw [herr]; exact R.eok) hfix hbz (fun _ => herr) hcur hk1 hsp
    ?_ ?_ ?_ ?_, herr, hkp, fun x hx => Or.inr (hfr x hx).2⟩
  · intro x h1 h2 h3 h4
    by_cases hxb : x = pb
    · subst hxb; exact hpb
    · have hs : (m x).isSome := by
        rw [R.keep x (by simp [h1, h2]) h3 h4]; exact h4
      refine hkeep x ?_ h3 hs
      simp only [List.mem_cons, not_or]
      refine ⟨h1, hxb, h2, by rintro rfl; simp [hd] at h4, fun h => ?_⟩
      rw [(hfr x h).2] at hs; simp at hs
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact R.fresh x h
    · exact ⟨(hfr x h).1, R.live0 (hfr x h).1 (hfr x h).2⟩
  · intro x hx hxM hxo
    simp only [List.mem_append, not_or] at hxo
    exact hno x (R.nn x hx hxM hxo.1) hxM hxo.2
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · by_cases hxb : x = b
      · subst hxb; exact ValAt_root_live hval
      · rw [hkp x h hxb (R.olive x h)]; exact R.olive x h
    · exact hval.ids_live x h

theorem RunAt.failed (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) {b : Nat} (hb : b ∈ own)
    (F : TreeFailFrame m m1 pp pb sp b inp V V1) :
    ∃ k1, RunAt m0 m1 pp pb sp ob inp V0 V1 k1 own ∧
      (∀ x, x ∈ own → (m x).isSome → m1 x = m x) := by
  obtain ⟨hM, hd⟩ := R.fresh b hb
  obtain ⟨hlex, ⟨hfix, hbz, hne, herr⟩, hpb, hob, hsp, hkeep, hno, hlit, heok, k1, hk1, hcur⟩ := F
  have hkp : ∀ x, x ∈ own → (m x).isSome → m1 x = m x := by
    intro x hx hs
    obtain ⟨hxM, hxd⟩ := R.fresh x hx
    obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hxd
    by_cases hxb : x = b
    · subst hxb; exact hob
    · exact hkeep x (by simp [n1, n2, n3, hxb]) hxM hs
  refine ⟨k1, R.step hlex heok hfix hbz herr hcur hk1 hsp ?_ R.fresh ?_ ?_, hkp⟩
  · intro x h1 h2 h3 h4
    by_cases hxb : x = pb
    · subst hxb; exact hpb
    · have hs : (m x).isSome := by
        rw [R.keep x (by simp [h1, h2]) h3 h4]; exact h4
      refine hkeep x ?_ h3 hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h1, hxb, h2, by rintro rfl; simp [hd] at h4⟩
  · intro x hx hxM hxo
    exact hno x (R.nn x hx hxM hxo) hxM (by simp)
  · intro x hx; rw [hkp x hx (R.olive x hx)]; exact R.olive x hx

/-! ### Leaving the call -/

/-- `tg3json__set_error(parser, parser->cur);` -/
def tsErr : Stmt := .call none 74 [.var 0, psCUR]

theorem RunAt.set_error {lc : Locals} (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k []) (h0 : lc 0 = some (.ptr pp 0)) :
    ∃ m1 V1, ExS Gen.prog ⟨lc, m, false⟩ tsErr .normal ⟨lc, m1, false⟩ ∧
      TreeFailFrame m0 m1 pp pb sp ob inp V0 V1 ∧ readAllocMeta m1 = readAllocMeta m := by
  have hk4 : k < 4294967296 := Nat.lt_of_le_of_lt R.hk S.hil
  have hx := set_error_call lc m [.var 0, psCUR] pp V pb k R.lex.1 R.lex.2.1 R.eok S.hpb hk4
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (R.evCur h0) EvArgs.nil))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  obtain ⟨sb, hs, hsl⟩ := R.spx
  have hpk := ptrPack_ne_zero pb k
  refine ⟨_, { V with err := if V.err = 0 then ptrPack (.ptr pb k) else V.err }, hx, ⟨⟨by simp, ⟨a2.1, a2.2.1, ?_, a2.2.2.2⟩, by simp [Mem.upd, a4.symm, a3], a4, a5, a6,
    a7, a8, sbA_AV_upd a9 (by simp [a1]) a5⟩, ⟨R.fixed, R.bz, ?_, ?_⟩, ?_, ?_, ⟨sb, ?_, hsl⟩, ?_, ?_, ?_,
    ?_, k, R.hk, R.cur⟩, readAllocMeta_upd a5⟩
  · show W64 (if V.err = 0 then ptrPack (.ptr pb k) else V.err)
    split
    · exact ptrPack_lt2 S.hpb hk4
    · exact a2.2.2.1
  · show (if V.err = 0 then ptrPack (.ptr pb k) else V.err) ≠ 0
    split <;> assumption
  · intro h
    have := R.err h
    show (if V.err = 0 then ptrPack (.ptr pb k) else V.err) = _
    rw [this, if_neg h]
  · rw [Mem.upd_ne _ _ S.pp_pb.symm, a3, S.lex.2.2.1]
  · rw [Mem.upd_ne _ _ S.pp_ob.symm]; exact R.ob_eq S
  · rw [Mem.upd_ne _ _ S.pp_sp.symm]; exact hs
  · intro x hx hM hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [Mem.upd_ne _ _ hx.1]; exact R.keep x (by simp [hx]) hM hs
  · intro x hx hM _
    rw [Mem.upd_ne _ _ (S.dead_ne hx).1]; exact R.nn x hx hM (by simp)
  · rw [Mem.upd_ne _ _ S.l_pp]; exact R.lit S
  · show (if V.err = 0 then ptrPack (.ptr pb k) else V.err) = 0 ∨ ∃ o, (if V.err = 0 then ptrPack (.ptr pb k) else V.err) = ptrPack (.ptr pb o) ∧ pb < 4294967295 ∧ o < 4294967296
    by_cases h : V.err = 0
    · exact Or.inr ⟨k, by simp [h], S.hpb, hk4⟩
    · simp only [h, if_false]
      have := R.eok; unfold ErrOK at this; simpa [h] using this

/-- Success exit: the value is complete in the output cell. -/
theorem RunAt.finish (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (herr : V.err = V0.err) {v : Value}
    {oblk B : Block} (ho : m0 ob = some oblk) (hBl : B.length = oblk.length)
    (hBt : B.take oo = oblk.take oo) (hv : ValAt (m.upd ob B) ob oo v own) :
    TreeOutFrame m0 (m.upd ob B) pp pb sp ob inp V0 V oo v own := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  refine ⟨⟨by rw [Mem.upd_ne _ _ S.pp_ob]; exact a1, a2, by rw [Mem.upd_ne _ _ S.pb_ob]; exact a3, a4,
    a5, a6, a7, a8, sbA_AV_upd a9 (by rw [R.ob_eq S, ho]; rfl) S.obM⟩, ⟨R.fixed, herr, R.bz⟩,
    by rw [Mem.upd_ne _ _ S.pb_ob, a3, S.lex.2.2.1],
    by rw [Mem.upd_ne _ _ S.ob_sp.symm]; exact R.spx, hv, R.fresh, ?_, ?_,
    by rw [Mem.upd_ne _ _ S.l_ob]; exact R.lit S, oblk, B, ho, by simp, hBl, hBt⟩
  · intro x hx hM hs
    simp only [List.mem_cons, not_or] at hx
    rw [Mem.upd_ne _ _ hx.2.2.2.1]; exact R.keep x (by simp [hx]) hM hs
  · intro x hx hM hxo
    rw [Mem.upd_ne _ _ (S.dead_ne hx).2.2.2.1]; exact R.nn x hx hM hxo

theorem take_splice {B : Block} {q o : Nat} {bs : Block} (h1 : o ≤ q) (h2 : o ≤ B.length) :
    (splice B q bs).take o = B.take o := by
  unfold splice
  rw [List.append_assoc, List.take_append, List.take_take, Nat.min_eq_left h1, List.length_take]
  rw [show o - min q B.length = 0 by omega]; simp

end

end GlTF.C.Proofs
