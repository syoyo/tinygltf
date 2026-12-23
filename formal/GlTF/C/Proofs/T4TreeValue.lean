/-
  T4 JSON tree parser: `tg3json__parse_value` (109).
-/
import GlTF.C.Proofs.T4TreeArray
import GlTF.C.Proofs.T4TreeObject
import GlTF.C.Proofs.T4Number

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Statement templates -/

def pvErr : Stmt := .seq tsErr tcRet0
def pvIs (K : Nat) : Expr :=
  .bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5)) (.const (.int ⟨32, true⟩ K))
def pvTy (t : Nat) : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 2) 0) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ t)))
def pvC64 (n : Nat) : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ n))
def pvAdvN (n : Nat) : Stmt :=
  .store .ptr (.field (.var 0) 0) (.index psCUR (.const (.int ⟨32, true⟩ n)) 1)
def pvMatch (off n : Nat) : Expr :=
  .land (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.bin .sub none psEND psCUR)) (pvC64 n))
    (.bin .eq (some ⟨32, true⟩) (.memcmp psCUR (.const (.ptr 4096 off)) (pvC64 n))
      (.const (.int ⟨32, true⟩ 0)))
def pvBool (b : Nat) : Stmt :=
  .store (.int ⟨32, true⟩) (.field (.field (.var 2) 8) 0) (.const (.int ⟨32, true⟩ b))
def pvSub (f : Nat) : Stmt :=
  .seq (.call (some 6) f [.var 0, .var 1, .var 2, .var 3]) (.ret (some (.var 6)))
def pvStr : Stmt :=
  .seq (.call (some 6) 81 [.var 0, tcF 0, tcF 8])
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) tcRet0 .skip) (.seq (pvTy 4) tcRet1))
def pvNull : Stmt :=
  .seq (.ite (pvMatch 3859 4) (.seq (pvTy 0) (.seq (pvAdvN 4) tcRet1)) .skip) pvErr
def pvBoolS (off n b : Nat) : Stmt :=
  .seq (.ite (pvMatch off n) (.seq (pvTy 1) (.seq (pvBool b) (.seq (pvAdvN n) tcRet1))) .skip) pvErr
def pvNum : Stmt :=
  .seq (.call (some 6) 106 [.var 0, .var 2, .var 3]) (.ret (some (.var 6)))

def pvDisp : Stmt :=
  .seq (.ite (pvIs 91) (pvSub 107) .skip) (.seq (.ite (pvIs 123) (pvSub 108) .skip)
  (.seq (.ite (pvIs 34) pvStr .skip) (.seq (.ite (pvIs 110) pvNull .skip)
  (.seq (.ite (pvIs 116) (pvBoolS 3864 4 1) .skip) (.seq (.ite (pvIs 102) (pvBoolS 3869 5 0) .skip)
    pvNum)))))

theorem pv_body_eq : Gen.tg3json__parse_value.body =
    .seq (.ite (.land (paLd64 24) (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 24))) pvErr .skip)
    (.seq (tsSkip 4) (.seq (tsStoreCur 4) (.seq (.ite (.bin .ge none psCUR psEND) pvErr .skip)
    (.seq (.set 5 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) psCUR))) pvDisp)))) := rfl

theorem PV.fld_dl {V : PV} (h : V.WF) : Fld V.enc 24 V.dl :=
  ⟨by simp, V.slot.2.2.2.1, h.2.2.2.1⟩

theorem TreePost.res_eq {depth : Nat} {body : Stmt} {lc : Locals} {m : Mem} {pp pb sp ob e oo : Nat} {inp : Bytes}
    {V : PV} {r r' : Option (Value × Bytes)} (h : TreePost depth body lc m pp pb sp ob inp V e oo r)
    (e1 : r = r') : TreePost depth body lc m pp pb sp ob inp V e oo r' := e1 ▸ h

section
variable {depth : Nat} {m0 m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V0 V V1 : PV}
  {k0 e oo k k1 : Nat} {f32 : Bool} {own own1 : List Nat} {lc : Locals}

/-! ### Prepending cursor moves to a frame -/

theorem TreeFailFrame.pre (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k []) (he : V.err = V0.err)
    (F : TreeFailFrame m m1 pp pb sp ob inp V V1) : TreeFailFrame m0 m1 pp pb sp ob inp V0 V1 := by
  obtain ⟨hlex, ⟨hfix, hbz, hne, herr⟩, hpb, hob, hsp, hkeep, hno, hlit, heok, hk⟩ := F
  refine ⟨hlex, ⟨R.fixed.trans hfix, hbz, hne, by rw [← he]; exact herr⟩,
    by rw [hpb, R.lex.2.2.1, S.lex.2.2.1], hob.trans (R.ob_eq S), hsp, ?_, ?_, hlit, heok, hk⟩
  · intro x hx hM hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    have h1 := R.keep x (by simp [hx]) hM hs
    rw [hkeep x (by simp [hx]) hM (by rw [h1]; exact hs), h1]
  · intro x hx hM _
    exact hno x (R.nn x hx hM (by simp)) hM (by simp)

theorem TreeOutFrame.pre (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k []) (he : V.err = V0.err) {v : Value} {ids : List Nat}
    (F : TreeOutFrame m m1 pp pb sp ob inp V V1 oo v ids) :
    TreeOutFrame m0 m1 pp pb sp ob inp V0 V1 oo v ids := by
  obtain ⟨hlex, ⟨hfix, herr, hbz⟩, hpb, hsp, hval, hfr, hkeep, hno, hlit, b0, b1, h0, h1, h2, h3⟩ := F
  refine ⟨hlex, ⟨R.fixed.trans hfix, herr.trans he, hbz⟩, by rw [hpb, R.lex.2.2.1, S.lex.2.2.1], hsp,
    hval, fun x hx => ⟨(hfr x hx).1, R.live0 (hfr x hx).1 (hfr x hx).2⟩, ?_, ?_, hlit, b0, b1,
    (R.ob_eq S).symm.trans h0, h1, h2, h3⟩
  · intro x hx hM hs
    simp only [List.mem_cons, not_or] at hx
    have e := R.keep x (by simp [hx]) hM hs
    rw [hkeep x (by simp [hx]) hM (by rw [e]; exact hs), e]
  · intro x hx hM hxo
    exact hno x (R.nn x hx hM (by simp)) hM hxo

/-- `TreePost` with a sub-parser's own body, for the value call `body` that
    ends by returning that parser's result. -/
theorem TreePost.pre {body st : Stmt} {l : Locals} {res : Option (Value × Bytes)}
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k []) (he : V.err = V0.err)
    (hx : ∀ {o s'}, ExS Gen.prog ⟨l, m, false⟩ st o s' → ExS Gen.prog ⟨lc, m0, false⟩ body o s')
    (F : TreePost depth st l m pp pb sp ob inp V e oo res) : TreePost depth body lc m0 pp pb sp ob inp V0 e oo res := by
  rcases F with ⟨l', m', V', h, hF, hw⟩ | ⟨l', m', V', v, rest, ids, hr, h, hF, hc⟩
  · exact Or.inl ⟨l', m', V', hx h, hF.pre S R he, hw.of_fixed R.fixed⟩
  · exact Or.inr ⟨l', m', V', v, rest, ids, hr, hx h, hF.pre S R he, hc⟩

theorem RunAt.ctx0 (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k []) (hke : k ≤ e) :
    TreeCtx m pp pb sp ob inp V k e oo f32 :=
  ⟨R.lex, R.eok, R.bz, by rw [R.fixed.2.2.2.2.2.1]; exact S.pf, R.cur, R.endp S, hke, S.he, R.spx,
    by rw [R.ob_eq S]; exact S.obx, S.pp_sp, S.pb_sp, S.ob_sp, S.spM, S.pp_ob, S.pb_ob, S.obM, R.lit S,
    S.l_pp, S.l_pb, S.l_sp, S.l_ob⟩

theorem pv_err (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    : TreePost depth pvErr lc m0 pp pb sp ob inp V0 e oo none := by
  obtain ⟨m1, V1, hx, hF, _⟩ := S.run.set_error S l0
  exact Or.inl ⟨lc, m1, V1, ExS.seq hx (ExS.ret (EvE.const _)), hF, Or.inl rfl⟩

/-! ### Literals -/

theorem pv_match (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    {off n : Nat} (hn : n < 100) (ho : off + n ≤ Gen.literals.length) :
    EvE Gen.prog ⟨lc, m0, false⟩ (pvMatch off n) (boolVal (decide
      (matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) ≠ none))) := by
  have R := S.run
  have hil := S.hil
  have he := S.he
  have hke := S.hke
  have hd : EvE Gen.prog ⟨lc, m0, false⟩ (.cast ⟨64, false⟩ (.bin .sub none psEND psCUR))
      (.int IntTy.u64 (e - k0)) := by
    refine EvE.cast (EvE.bin (R.evEnd S l0) (R.evCur l0) (by simp [evalBin, isPtr, ptrDiff]; rfl)) ?_
    have hw : IntTy.i64.wrap ((e : Int) - (k0 : Int)) = e - k0 := by
      simp only [IntTy.wrap, IntTy.i64, IntTy.modulus]; omega
    rw [hw]
    simp only [evalCast, IntTy.i64, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.u64]
    simp; omega
  have hge : EvE Gen.prog ⟨lc, m0, false⟩ (.bin .ge (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.bin .sub none psEND psCUR)) (pvC64 n)) (boolVal (decide (e - k0 ≥ n))) := by
    refine EvE.bin hd (sbA_c64 _ n (by omega)) ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, IntTy.toInt,
      Nat.mod_eq_of_lt (show e - k0 < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)]
  have hsl := slice_len (inp := inp) (k := k0) S.he
  have hwl : ((Gen.literals.drop off).take n).length = n := by simp; omega
  by_cases h : e - k0 ≥ n
  · obtain ⟨v, hmc, hvl⟩ := memcmpAt_result_lt (oa := k0) (ob := off) (n := n) S.lex.2.2.1 S.lit
      (by omega) (by omega)
    have hz := memcmpAt_zero_iff S.lex.2.2.1 S.lit (by omega) (by omega) hmc
    have hcmp : EvE Gen.prog ⟨lc, m0, false⟩ (.bin .eq (some ⟨32, true⟩) (.memcmp psCUR (.const (.ptr 4096 off))
        (pvC64 n)) (.const (.int ⟨32, true⟩ 0))) (boolVal (decide (v = 0))) := by
      refine EvE.bin (EvE.memcmp (R.evCur l0) (EvE.const _) (sbA_c64 _ n (by omega)) hmc) (EvE.const _) ?_
      have h0 : IntTy.toInt ⟨32, true⟩ v = 0 ↔ v = 0 := by
        by_cases h31 : v < 2147483648
        · have : IntTy.toInt ⟨32, true⟩ v = v := by simp [IntTy.toInt]; omega
          rw [this]; omega
        · have : IntTy.toInt ⟨32, true⟩ v = (v : Int) - 4294967296 := by
            simp [IntTy.toInt, IntTy.modulus]; omega
          rw [this]; omega
      have h1 : IntTy.toInt ⟨32, true⟩ 0 = 0 := by rfl
      simp only [IntTy.i32, evalBin, isPtr, evalBinInt, binInt, intOf]
      simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok, h1, h0]
      rfl
    have hiff : v = 0 ↔ matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) ≠ none := by
      rw [hz]
      have ht : (valueSlice inp k0 e).take n = (inp.drop k0).take n := by
        unfold valueSlice; rw [List.take_take, Nat.min_eq_left h]
      rw [← ht]
      constructor
      · intro hh hnone
        rw [matchPrefix_none] at hnone
        exact hnone ⟨(valueSlice inp k0 e).drop n, by rw [← hh, List.take_append_drop]⟩
      · intro hh
        cases hm : matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) with
        | none => exact absurd hm hh
        | some r =>
          have e1 := (matchPrefix_some_iff _ _ _).mp hm
          have e2 := congrArg (List.take ((Gen.literals.drop off).take n).length) e1
          rw [List.take_left, hwl] at e2; exact e2
    rw [← decide_eq_decide.mpr hiff]
    exact EvE.land_true (gcond hge h) (truthy_boolVal true) hcmp (truthy_boolVal _)
  · have hnone : matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) = none := by
      rw [matchPrefix_none]; rintro ⟨r, hr⟩
      have := congrArg List.length hr
      rw [List.length_append, hsl, hwl] at this; omega
    rw [hnone]
    exact EvE.land_false (gcond' hge h) (truthy_boolVal false)

theorem Mem.upd_comm {m : Mem} {a b : Nat} {x y : Block} (h : a ≠ b) :
    (m.upd a x).upd b y = (m.upd b y).upd a x := by
  funext z; simp only [Mem.upd]; split <;> split <;> simp_all

/-- `out->type = t;` -/
theorem pv_ty {t : Nat} (ht : t < 256) {blk : Block} (l2 : lc 2 = some (.ptr ob oo))
    (ho : m ob = some blk) (hl : oo + 24 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ (pvTy t) .normal ⟨lc, m.upd ob (splice blk oo (encodeLE 4 t)), false⟩ :=
  exsStoreU32At (evFieldShift (off := 0) (evVarL l2) ho (by omega))
    (EvE.cast (EvE.const _) (evalCast_u32_i32_small t ht)) rfl ho (by omega)

/-- `parser->cur = &parser->cur[n]; return 1;` after the output cell was
    written, where `n` bytes were matched. -/
theorem pv_lit_finish (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    {n off : Nat} (hn : n < 100) {v : Value} {B oblk : Block} {rest : Bytes}
    (hwl : ((Gen.literals.drop off).take n).length = n)
    (hm : matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) = some rest)
    (ho : m0 ob = some oblk) (hBl : B.length = oblk.length) (hBt : B.take oo = oblk.take oo)
    (hv : ∀ m : Mem, m ob = some B → ValAt m ob oo v []) :
    ∃ m' V', ExS Gen.prog ⟨lc, m0.upd ob B, false⟩ (.seq (pvAdvN n) tcRet1)
        (.ret (some (.int IntTy.i32 1))) ⟨lc, m', false⟩ ∧
      TreeOutFrame m0 m' pp pb sp ob inp V0 V' oo v [] ∧ CurAt V' pb (e - rest.length) := by
  have hlen := matchPrefix_length hm
  rw [hwl, slice_len S.he] at hlen
  have hke := S.hke
  have he := S.he
  have hil := S.hil
  have hq : e - rest.length = k0 + n := by omega
  have hm1pp : (m0.upd ob B) pp = some V0.enc := by rw [Mem.upd_ne _ _ S.pp_ob]; exact S.lex.1
  have hm1pb : (m0.upd ob B) pb = some inp := by rw [Mem.upd_ne _ _ S.pb_ob]; exact S.lex.2.2.1
  have hcur := psr_evCur (rr := false) l0 hm1pp S.lex.2.1 S.cur S.hpb (by omega)
  have hidx : EvE Gen.prog ⟨lc, m0.upd ob B, false⟩ (.index psCUR (.const (.int ⟨32, true⟩ n)) 1)
      (.ptr pb (k0 + n)) := by
    refine EvE.index hcur (EvE.const _) ?_
    have hti : IntTy.toInt ⟨32, true⟩ n = n := by simp [IntTy.toInt]; omega
    simp only [hti]
    have hc : 0 ≤ (k0 : Int) + (n : Int) * ((1 : Nat) : Int) ∧
        (k0 : Int) + (n : Int) * ((1 : Nat) : Int) ≤ (inp.length : Nat) := by constructor <;> omega
    simp only [ptrAdd, hm1pb]
    rw [if_pos hc]
    exact congrArg (fun z => Res.ok (Val.ptr pb z)) (by omega)
  have hst := exs_store_ptr (o := 0) (j := 0) l0 hm1pp (by simp) hidx
  rw [PV.splice_cur, Mem.upd_comm S.pp_ob.symm] at hst
  have hF := (S.run.upd_cur S (k1 := k0 + n) (by omega)).finish S rfl ho hBl hBt (hv _ (by simp))
  exact ⟨_, _, ExS.seq hst (ExS.ret (EvE.const _)), hF, by rw [hq]; rfl⟩

theorem pv_null (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    (l2 : lc 2 = some (.ptr ob oo)) :
    TreePost depth pvNull lc m0 pp pb sp ob inp V0 e oo
      ((matchPrefix [0x6E, 0x75, 0x6C, 0x6C] (valueSlice inp k0 e)).map fun r => (.null, r)) := by
  have hc := pv_match S l0 (off := 3859) (n := 4) (by decide) (by decide)
  have hw : (Gen.literals.drop 3859).take 4 = [0x6E, 0x75, 0x6C, 0x6C] := by decide
  rw [← hw]
  cases hm : matchPrefix ((Gen.literals.drop 3859).take 4) (valueSlice inp k0 e) with
  | none =>
    rw [hm] at hc
    rcases pv_err (depth := depth) (e := e) (oo := oo) S l0 with ⟨l', m', V', hx, hF, hw⟩ | ⟨_, _, _, _, _, _, h, _⟩
    · exact Or.inl ⟨l', m', V', ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip) hx, hF, hw⟩
    · cases h
  | some r =>
    rw [hm] at hc
    obtain ⟨oblk, ho, hl⟩ := S.obx
    have s1 := pv_ty (t := 0) (by decide) l2 ho hl
    have e1 : (splice oblk oo (encodeLE 4 0)).length = oblk.length :=
      splice_length _ _ _ (by rw [encodeLE_length]; omega)
    obtain ⟨m', V', hx, hF, hcur⟩ := pv_lit_finish S l0 (n := 4) (by decide) (by decide) hm ho e1
      (take_splice (Nat.le_refl _) (by omega)) (v := .null)
      (fun m h => ValAt.null h S.obM (by omega) (Fld32.splice_same (by omega) (by decide)))
    exact Or.inr ⟨lc, m', V', _, r, [], rfl, ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true)
      (ExS.seq s1 hx)), hF, hcur⟩

theorem pv_bool (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    (l2 : lc 2 = some (.ptr ob oo)) {off n : Nat} (b : Bool) (hn : n < 100)
    (hoff : off + n ≤ Gen.literals.length) :
    TreePost depth (pvBoolS off n (if b then 1 else 0)) lc m0 pp pb sp ob inp V0 e oo
      ((matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e)).map fun r => (.bool b, r)) := by
  have hc := pv_match S l0 (off := off) (n := n) hn hoff
  cases hm : matchPrefix ((Gen.literals.drop off).take n) (valueSlice inp k0 e) with
  | none =>
    rw [hm] at hc
    rcases pv_err (depth := depth) (e := e) (oo := oo) S l0 with ⟨l', m', V', hx, hF, hw⟩ | ⟨_, _, _, _, _, _, h, _⟩
    · exact Or.inl ⟨l', m', V', ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip) hx, hF, hw⟩
    · cases h
  | some r =>
    rw [hm] at hc
    obtain ⟨oblk, ho, hl⟩ := S.obx
    have s1 := pv_ty (t := 1) (by decide) l2 ho hl
    generalize hB1 : splice oblk oo (encodeLE 4 1) = B1 at s1
    have e1 : B1.length = oblk.length := by
      subst hB1; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have t1 : B1.take oo = oblk.take oo := by subst hB1; exact take_splice (Nat.le_refl _) (by omega)
    have f1 : Fld32 B1 oo 1 := by subst hB1; exact Fld32.splice_same (by omega) (by decide)
    have hbl : (if b then 1 else 0) < 4294967296 := by cases b <;> decide
    have s2 : ExS Gen.prog ⟨lc, m0.upd ob B1, false⟩ (pvBool (if b then 1 else 0)) .normal
        ⟨lc, (m0.upd ob B1).upd ob (splice B1 (oo+8) (encodeLE 4 (if b then 1 else 0))), false⟩ := by
      have h1 := evFieldShift (off := 0) (evFieldShift (off := 8) (evVarL (lc := lc) (m := m0.upd ob B1)
        (rr := false) l2) (Mem.upd_same _ _ _) (by omega)) (Mem.upd_same _ _ _) (by omega)
      exact exsStoreI32At h1 (EvE.const _) rfl (Mem.upd_same _ _ _) (by omega)
    rw [Mem.upd_upd] at s2
    have e2 : (splice B1 (oo+8) (encodeLE 4 (if b then 1 else 0))).length = oblk.length := by
      rw [← e1]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have f2 : Fld32 (splice B1 (oo+8) (encodeLE 4 (if b then 1 else 0))) oo 1 :=
      f1.splice_other (by rw [encodeLE_length]; omega) (by omega)
    obtain ⟨m', V', hx, hF, hcur⟩ := pv_lit_finish S l0 (n := n) hn (by simp; omega) hm ho e2
      ((take_splice (by omega) (by omega)).trans t1) (v := .bool b)
      (fun m h => ValAt.bool h S.obM (by omega) f2 (Fld32.splice_same (by omega) hbl))
    exact Or.inr ⟨lc, m', V', _, r, [], rfl, ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true)
      (ExS.seq s1 (ExS.seq s2 hx))), hF, hcur⟩

/-! ### Strings, numbers and containers -/

theorem pv_str (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    (l2 : lc 2 = some (.ptr ob oo)) :
    TreePost depth pvStr lc m0 pp pb sp ob inp V0 e oo
      ((parseStringRaw (valueSlice inp k0 e)).map fun r => (.string r.1, r.2)) := by
  obtain ⟨oblk, ho, hl⟩ := S.obx
  have fa : ∀ k, 8 + k ≤ 24 → EvE Gen.prog ⟨lc, m0, false⟩ (tcF k) (.ptr ob (oo + 8 + k)) := by
    intro k hk
    have h1 := evFieldShift (off := 8) (evVarL (lc := lc) (m := m0) (rr := false) l2) ho (by omega)
    have h2 := evFieldShift (off := 0) h1 ho (by omega)
    exact evFieldShift (off := k) h2 ho (by omega)
  have hdn : ob ≠ pp ∧ ob ≠ pb ∧ ob ≠ allocMetaBlockId := ⟨S.pp_ob.symm, S.pb_ob.symm, S.obM⟩
  obtain ⟨r, m1, V1, hx, hC, hE, z1, z2, z3, g1, g2, g3, g4, g5, g6, hK, hnone, hcase⟩ :=
    parse_string_raw_call lc m0 6 [.var 0, tcF 0, tcF 8] pp pb inp V0 k0 e ob (oo+8) ob (oo+16)
      oblk oblk S.lex S.eok S.cur S.endp S.hke S.he ho ho (by omega) (by omega) hdn hdn
      (EvArgs.cons (EvE.var l0) (EvArgs.cons (fa 0 (by omega)) (EvArgs.cons (fa 8 (by omega)) EvArgs.nil)))
  rw [← slice_eq] at hcase hnone
  obtain ⟨sb, hsb, hsbl⟩ := S.spx
  have hsp1 : ∃ sblk : Block, m1 sp = some sblk ∧ sblk.length = 3064 :=
    ⟨sb, by rw [hK sp (by simp [S.pp_sp.symm, S.ob_sp.symm]) S.spM (by simp [hsb])]; exact hsb, hsbl⟩
  have hlit1 : m1 4096 = some Gen.literals := by
    rw [hK 4096 (by simp [S.l_pp, S.l_ob]) (by decide) (by simp [S.lit])]; exact S.lit
  rcases hcase with ⟨rfl, a0, a1, a2, a3, a4, _, k', hk', hc'⟩ | ⟨rfl, a1, dec, rest, p, hsp, hcur, hOW, hOS⟩
  · refine Or.inl ⟨_, m1, V1, ExS.seq hx (ExS.seq_ret (ExS.ite (bc := true) (evLnotI32 (r := 0)
      (by simp) (Or.inl rfl)) (truthy_boolVal true) (ExS.ret (EvE.const _)))), ⟨hC,
      ⟨⟨g1, g2, g3, g4, g5, g6⟩, ⟨z1, z2, z3⟩, a1, a2⟩, by rw [hC.2.2.1, S.lex.2.2.1], a4, hsp1, ?_, a3,
      hlit1, hE, k', hk', hc'⟩, ?_⟩
    rotate_left
    · rcases a0 with h | h
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (h.of_fixed ⟨g1, g2, g3, g4, g5, g6⟩))
    intro x hx hM hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact hK x (by simp [hx]) hM hs
  · unfold OutWrites at hOW
    rw [dif_pos rfl] at hOW
    obtain ⟨_, hob1, he1⟩ := hOW
    rw [he1] at hob1
    let l6 := lc.upd 6 (.int IntTy.i32 1)
    -- the string block, if any
    obtain ⟨ids, hSR, hfr, hNN, hpl⟩ : ∃ ids, StrRepAt m1 p dec ids ∧ FreshIds m0 ids ∧ NoNew m0 m1 ids ∧
        p < 18446744073709551616 := by
      rcases hOS with ⟨rfl, rfl, h⟩ | ⟨s, sblk, rfl, b1, b2, b3, b4, b5, b6⟩
      · exact ⟨[], .nil, fun _ h => by simp at h, h, by decide⟩
      · have := congrArg List.length b5
        rw [List.length_take, List.length_append, List.length_singleton] at this
        exact ⟨[s], .some b1 b3 b4 (by omega) b5, fun x hx => by simp at hx; subst hx; exact ⟨b3, b2⟩, b6,
          ptrPack_lt2 b1 (by decide)⟩
    have hdl : dec.length < 18446744073709551616 := by
      have hW := hC.2.1
      have := parseStringRaw_rest_lt hsp
      cases hSR with
      | nil => decide
      | some c1 c2 c3 c4 c5 =>
        have := parseStringRaw_len_le hsp
        have h1 := slice_len (inp := inp) (k := k0) S.he
        have h2 := S.hil
        have h3 := S.he
        omega
    generalize hA : splice oblk (oo+8) (encodeLE 8 p) = A at hob1
    have eA : A.length = oblk.length := by
      subst hA; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have fA : Fld A (oo+8) p := by subst hA; exact Fld.splice_same (by omega) hpl
    have tA : A.take oo = oblk.take oo := by subst hA; exact take_splice (by omega) (by omega)
    generalize hB : splice A (oo+16) (encodeLE 8 dec.length) = B at hob1
    have eB : B.length = oblk.length := by
      subst hB; rw [← eA]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have fB : Fld B (oo+8) p := by
      subst hB; exact fA.splice_other (by rw [encodeLE_length]; omega) (by omega)
    have gB : Fld B (oo+16) dec.length := by subst hB; exact Fld.splice_same (by omega) hdl
    have tB : B.take oo = oblk.take oo := by
      subst hB; exact (take_splice (by omega) (by omega)).trans tA
    have s2 := pv_ty (lc := l6) (t := 4) (by decide) (by simpa [l6, Locals.upd] using l2) hob1 (by omega)
    generalize hD : splice B oo (encodeLE 4 4) = D at s2
    have eD : D.length = oblk.length := by
      subst hD; rw [← eB]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have fD : Fld D (oo+8) p := by
      subst hD; exact fB.splice_other (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)
    have gD : Fld D (oo+16) dec.length := by
      subst hD; exact gB.splice_other (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)
    have tD : D.take oo = oblk.take oo := by
      subst hD; exact (take_splice (Nat.le_refl _) (by omega)).trans tB
    have kD : Fld32 D oo 4 := by subst hD; exact Fld32.splice_same (by omega) (by decide)
    have hobids : ob ∉ ids := fun h => by rw [(hfr ob h).2] at ho; cases ho
    refine Or.inr ⟨l6, m1.upd ob D, V1, .string dec, rest, ids, by rw [hsp]; rfl,
      ExS.seq hx (ExS.seq (ExS.ite (bc := false) (evLnotI32 (r := 1) (by simp) (Or.inr rfl))
        (truthy_boolVal false) ExS.skip) (ExS.seq s2 (ExS.ret (EvE.const _)))), ?_, hcur⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hC
    refine ⟨⟨by rw [Mem.upd_ne _ _ S.pp_ob]; exact c1, c2, by rw [Mem.upd_ne _ _ S.pb_ob]; exact c3, c4,
      c5, c6, c7, c8, sbA_AV_upd c9 (by simp [hob1]) S.obM⟩, ⟨⟨g1, g2, g3, g4, g5, g6⟩, a1, ⟨z1, z2, z3⟩⟩,
      by rw [Mem.upd_ne _ _ S.pb_ob, c3, S.lex.2.2.1], by rw [Mem.upd_ne _ _ S.ob_sp.symm]; exact hsp1,
      ValAt.string (by simp) S.obM (by omega) kD fD gD
        (vfree_StrRepAt_frame hSR fun x hx => Mem.upd_ne _ _ (by rintro rfl; exact hobids hx))
        (StrRepAt_ids_nodup hSR) hobids, hfr, ?_, ?_, by rw [Mem.upd_ne _ _ S.l_ob]; exact hlit1, oblk, D,
      ho, by simp, eD, tD⟩
    · intro x hx hM hs
      simp only [List.mem_cons, not_or] at hx
      rw [Mem.upd_ne _ _ hx.2.2.2.1]; exact hK x (by simp [hx]) hM hs
    · intro x hx hM hxo
      rw [Mem.upd_ne _ _ (by rintro rfl; rw [hx] at ho; cases ho)]; exact hNN x hx hM hxo

theorem pv_num (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (T : TreeCtx m0 pp pb sp ob inp V0 k0 e oo f32) (l0 : lc 0 = some (.ptr pp 0))
    (l2 : lc 2 = some (.ptr ob oo)) (l3 : lc 3 = some (.ptr sp 0)) :
    TreePost depth pvNum lc m0 pp pb sp ob inp V0 e oo (parseNumberValue f32 (valueSlice inp k0 e)) := by
  have h := parse_number_correct (lc := frameLocals [0, 1, 2] [.ptr pp 0, .ptr ob oo, .ptr sp 0]) T rfl
    rfl rfl
  have hargs : EvArgs Gen.prog ⟨lc, m0, false⟩ [.var 0, .var 2, .var 3] [.ptr pp 0, .ptr ob oo, .ptr sp 0] :=
    EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.var l3) EvArgs.nil))
  change match parseNumberValue f32 (valueSlice inp k0 e) with
    | none => _
    | some (v, rest) => _ at h
  cases hp : parseNumberValue f32 (valueSlice inp k0 e) with
  | none =>
    rw [hp] at h
    obtain ⟨l', m', V', hx, hF⟩ := h
    exact Or.inl ⟨_, m', V', ExS.seq (ExS.call_dst (fn := Gen.tg3json__parse_number) hargs rfl rfl hx)
      (ExS.ret (EvE.var (by simp))), hF, Or.inl rfl⟩
  | some r =>
    obtain ⟨v, rest⟩ := r
    rw [hp] at h
    obtain ⟨l', m', V', hx, hF, hc⟩ := h
    exact Or.inr ⟨_, m', V', v, rest, [], rfl, ExS.seq (ExS.call_dst (fn := Gen.tg3json__parse_number)
      hargs rfl rfl hx) (ExS.ret (EvE.var (by simp))), hF, hc⟩

theorem pv_sub {f : Nat} {fn : Func} (hf : Gen.prog f = some fn) (hp : fn.params = [0, 1, 2, 3])
    {res : Option (Value × Bytes)} (l0 : lc 0 = some (.ptr pp 0))
    (l1 : lc 1 = some (.int IntTy.u64 depth)) (l2 : lc 2 = some (.ptr ob oo)) (l3 : lc 3 = some (.ptr sp 0))
    (h : TreePost depth fn.body (frameLocals [0, 1, 2, 3] [.ptr pp 0, .int IntTy.u64 depth, .ptr ob oo, .ptr sp 0])
      m0 pp pb sp ob inp V0 e oo res) :
    TreePost depth (pvSub f) lc m0 pp pb sp ob inp V0 e oo res := by
  have hargs : EvArgs Gen.prog ⟨lc, m0, false⟩ [.var 0, .var 1, .var 2, .var 3]
      [.ptr pp 0, .int IntTy.u64 depth, .ptr ob oo, .ptr sp 0] :=
    EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l1) (EvArgs.cons (EvE.var l2)
      (EvArgs.cons (EvE.var l3) EvArgs.nil)))
  rw [← hp] at h
  rcases h with ⟨l', m', V', hx, hF, hw⟩ | ⟨l', m', V', v, rest, ids, hr, hx, hF, hc⟩
  · exact Or.inl ⟨_, m', V', ExS.seq (ExS.call_dst hargs hf (by rw [hp]; rfl) hx)
      (ExS.ret (EvE.var (by simp))), hF, hw⟩
  · exact Or.inr ⟨_, m', V', v, rest, ids, hr, ExS.seq (ExS.call_dst hargs hf (by rw [hp]; rfl) hx)
      (ExS.ret (EvE.var (by simp))), hF, hc⟩

/-- A dispatch branch whose body always returns. -/
theorem pv_branch {K : Nat} {c : UInt8} {b rest : Stmt} {res : Option (Value × Bytes)} (hK : K < 256)
    (l5 : lc 5 = some (.int ⟨8, false⟩ c.toNat))
    (h1 : c.toNat = K → TreePost depth b lc m0 pp pb sp ob inp V0 e oo res)
    (h2 : c.toNat ≠ K → TreePost depth rest lc m0 pp pb sp ob inp V0 e oo res) :
    TreePost depth (.seq (.ite (pvIs K) b .skip) rest) lc m0 pp pb sp ob inp V0 e oo res := by
  have hc := psr_evEqC (m := m0) K l5 (UInt8.toNat_lt c) hK
  by_cases h : c.toNat = K
  · have g : ∀ {o s'}, ExS Gen.prog ⟨lc, m0, false⟩ b (.ret o) s' →
        ExS Gen.prog ⟨lc, m0, false⟩ (.seq (.ite (pvIs K) b .skip) rest) (.ret o) s' := fun x =>
      ExS.seq_ret (ExS.ite (bc := true) (gcond hc h) (truthy_boolVal true) x)
    rcases h1 h with ⟨l', m', V', hx, hF, hw⟩ | ⟨l', m', V', v, rest, ids, hr, hx, hF, hc⟩
    · exact Or.inl ⟨l', m', V', g hx, hF, hw⟩
    · exact Or.inr ⟨l', m', V', v, rest, ids, hr, g hx, hF, hc⟩
  · have g : ∀ {o s'}, ExS Gen.prog ⟨lc, m0, false⟩ rest o s' →
        ExS Gen.prog ⟨lc, m0, false⟩ (.seq (.ite (pvIs K) b .skip) rest) o s' := fun x =>
      ExS.seq (ExS.ite (bc := false) (gcond' hc h) (truthy_boolVal false) ExS.skip) x
    rcases h2 h with ⟨l', m', V', hx, hF, hw⟩ | ⟨l', m', V', v, rest, ids, hr, hx, hF, hc⟩
    · exact Or.inl ⟨l', m', V', g hx, hF, hw⟩
    · exact Or.inr ⟨l', m', V', v, rest, ids, hr, g hx, hF, hc⟩

end

/-- **`tg3json__parse_value`** at remaining length `L`, given the value claim
    for shorter inputs. -/
theorem value_claim_succ (L : Nat) (hIH : ∀ L' < L, ValueClaim L') : ValueClaim L := by
  intro lc m pp pb sp ob inp V k0 e oo f32 fuel depth hL T hd h0 h1 h2 h3 hf
  have S := T.stat
  unfold ValueBodyPost
  rw [pv_body_eq]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  -- depth guard
  have hdl : V.dl < 18446744073709551616 := S.lex.2.1.2.2.2.1
  have g1 := evLandU64 (evLoadU64Field0 (rr := false) (o := 24) h0 S.lex.1 (PV.fld_dl S.lex.2.1))
    (aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) h1)
      (evLoadU64Field0 (rr := false) (o := 24) h0 S.lex.1 (PV.fld_dl S.lex.2.1)) hd hdl)
  cases hg : (decide (V.dl ≠ 0) && decide (depth > V.dl)) with
  | true =>
    rw [hg] at g1
    rcases pv_err (depth := depth) (e := e) (oo := oo) S h0 with ⟨l', m', V', hx, hF, _⟩ | ⟨_, _, _, _, _, _, h, _⟩
    · refine Or.inl ⟨l', m', V', ExS.seq_ret (ExS.ite (bc := true) g1 (truthy_boolVal true) hx), hF, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      cases hp : parseValue (f+1) f32 (valueSlice inp k0 e) with
      | none => exact Or.inl rfl
      | some r => exact Or.inr (Or.inr ⟨r.1, r.2, rfl, hg.1, by omega⟩)
    · cases h
  | false =>
  rw [hg] at g1
  obtain ⟨v, m1, V1, x1, x2, R1, e1, o1⟩ := S.run.skip (d := 4) (by decide) S S.hke h0
  obtain ⟨hw1, hw2, hw3⟩ := wsPos_spec (inp := inp) (k := k0) S.he S.hke
  generalize wsPos inp k0 e = q at R1 hw1 hw2 hw3
  let l4 := lc.upd 4 v
  have pre : ∀ {st o s'}, ExS Gen.prog ⟨l4, m1, false⟩ st o s' → ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.ite (.land (paLd64 24) (.bin .gt (some ⟨64, false⟩) (.var 1) (paLd64 24))) pvErr .skip)
        (.seq (tsSkip 4) (.seq (tsStoreCur 4) st))) o s' := fun h =>
    ExS.seq (ExS.ite (bc := false) g1 (truthy_boolVal false) ExS.skip) (ExS.seq x1 (ExS.seq x2 h))
  have T1 := R1.ctx0 S hw3
  have S1 := T1.stat
  have w0 : l4 0 = some (.ptr pp 0) := h0
  have hge := evPtrGe (R1.evCur (rr := false) w0) (R1.evEnd (rr := false) S w0)
  by_cases hqe : q ≥ e
  · refine TreePost.pre S R1 e1 pre ?_
    have hnone : parseValue (f+1) f32 (valueSlice inp k0 e) = none := by
      rw [parseValue.eq_def]; simp only [← hw1, slice_nil hqe]
    rw [hnone]
    rcases pv_err (depth := depth) (e := e) (oo := oo) S1 w0 with ⟨l', m', V', hx, hF, hw⟩ | ⟨_, _, _, _, _, _, h, _⟩
    · exact Or.inl ⟨l', m', V', ExS.seq_ret (ExS.ite (bc := true) (gcond hge hqe) (truthy_boolVal true) hx), hF, hw⟩
    · cases h
  have hqe : q < e := by omega
  obtain ⟨c, hc, hsl⟩ := slice_cons (inp := inp) hqe S.he
  let l5 := l4.upd 5 (.int ⟨8, false⟩ c.toNat)
  have x3 : ExS Gen.prog ⟨l4, m1, false⟩ (.set 5 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) psCUR))) .normal
      ⟨l5, m1, false⟩ :=
    ExS.set (psr_evByte w0 S1.lex.1 S1.lex.2.1 S1.cur S.hpb S1.lex.2.2.1
      (Nat.lt_of_lt_of_le hqe S.he) S.hil hc)
  refine TreePost.pre (st := pvDisp) (l := l5) S R1 e1 (fun h => pre (ExS.seq (ExS.ite (bc := false)
    (gcond' hge (by omega)) (truthy_boolVal false) ExS.skip) (ExS.seq x3 h))) ?_
  have v0 : l5 0 = some (.ptr pp 0) := h0
  have v1 : l5 1 = some (.int IntTy.u64 depth) := h1
  have v2 : l5 2 = some (.ptr ob oo) := h2
  have v3 : l5 3 = some (.ptr sp 0) := h3
  have v5 : l5 5 = some (.int ⟨8, false⟩ c.toNat) := by simp [l5]
  have hskip : skipWs (valueSlice inp k0 e) = c :: valueSlice inp (q+1) e := hw1.symm.trans hsl
  have hlq : (valueSlice inp (q+1) e).length = e - (q+1) := slice_len S.he
  have hl0 : (valueSlice inp k0 e).length = e - k0 := slice_len S.he
  have hbyte : ∀ {K : Nat} {d : UInt8}, d.toNat = K → (c.toNat = K ↔ c = d) := fun h =>
    ⟨fun h' => UInt8.toNat_inj.mp (h'.trans h.symm), fun h' => by rw [h', h]⟩
  rw [parseValue.eq_def]
  simp only [hskip]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n1 => ?_)
  · have hcc := (hbyte (d := 0x5B) rfl).mp h
    subst hcc
    have := pv_sub (f := 107) (fn := Gen.tg3json__parse_array) rfl rfl v0 v1 v2 v3
      (array_claim (e - q) (fun L' h' => hIH L' (by omega)) _ m1 pp pb sp ob inp V1 q e oo f32 f depth
        rfl T1 hd hqe hc rfl rfl rfl rfl (by show 3 * (valueSlice inp (q+1) e).length + 3 ≤ f; omega))
    refine this.res_eq ?_
    simp only [if_true]
    show Option.map _ (parseArray f f32 (valueSlice inp (q+1) e)) = _
    cases parseArray f f32 (valueSlice inp (q+1) e) <;> rfl
  rw [if_neg (fun h => n1 ((hbyte (d := 0x5B) rfl).mpr h))]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n2 => ?_)
  · have hcc := (hbyte (d := 0x7B) rfl).mp h
    subst hcc
    have := pv_sub (f := 108) (fn := Gen.tg3json__parse_object) rfl rfl v0 v1 v2 v3
      (object_claim (e - q) (fun L' h' => hIH L' (by omega)) _ m1 pp pb sp ob inp V1 q e oo f32 f depth
        rfl T1 hd hqe hc rfl rfl rfl rfl (by show 3 * (valueSlice inp (q+1) e).length + 3 ≤ f; omega))
    refine this.res_eq ?_
    simp only [if_true]
    show Option.map _ (parseObject f f32 (valueSlice inp (q+1) e)) = _
    cases parseObject f f32 (valueSlice inp (q+1) e) <;> rfl
  rw [if_neg (fun h => n2 ((hbyte (d := 0x7B) rfl).mpr h))]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n3 => ?_)
  · rw [if_pos ((hbyte (d := 0x22) rfl).mp h), ← hsl]
    refine (pv_str S1 v0 v2).res_eq ?_
    cases parseStringRaw (valueSlice inp q e) <;> rfl
  rw [if_neg (fun h => n3 ((hbyte (d := 0x22) rfl).mpr h))]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n4 => ?_)
  · rw [if_pos ((hbyte (d := 0x6E) rfl).mp h), ← hsl]
    refine (pv_null S1 v0 v2).res_eq ?_
    cases matchPrefix [0x6E, 0x75, 0x6C, 0x6C] (valueSlice inp q e) <;> rfl
  rw [if_neg (fun h => n4 ((hbyte (d := 0x6E) rfl).mpr h))]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n5 => ?_)
  · rw [if_pos ((hbyte (d := 0x74) rfl).mp h), ← hsl]
    refine (pv_bool S1 v0 v2 (off := 3864) (n := 4) true (by decide) (by decide)).res_eq ?_
    rw [show (Gen.literals.drop 3864).take 4 = [0x74, 0x72, 0x75, 0x65] by decide]
    cases matchPrefix [0x74, 0x72, 0x75, 0x65] (valueSlice inp q e) <;> rfl
  rw [if_neg (fun h => n5 ((hbyte (d := 0x74) rfl).mpr h))]
  refine pv_branch (by decide) v5 (fun h => ?_) (fun n6 => ?_)
  · rw [if_pos ((hbyte (d := 0x66) rfl).mp h), ← hsl]
    refine (pv_bool S1 v0 v2 (off := 3869) (n := 5) false (by decide) (by decide)).res_eq ?_
    rw [show (Gen.literals.drop 3869).take 5 = [0x66, 0x61, 0x6C, 0x73, 0x65] by decide]
    cases matchPrefix [0x66, 0x61, 0x6C, 0x73, 0x65] (valueSlice inp q e) <;> rfl
  rw [if_neg (fun h => n6 ((hbyte (d := 0x66) rfl).mpr h)), ← hsl]
  refine (pv_num S1 T1 v0 v2 v3).res_eq ?_
  unfold parseNumberValue
  cases parseNumber (valueSlice inp q e) with
  | none => rfl
  | some r => obtain ⟨n, rest⟩ := r; dsimp only; cases numberValue f32 n <;> rfl

end GlTF.C.Proofs
