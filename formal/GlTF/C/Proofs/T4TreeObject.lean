/-
  T4 JSON tree parser: `tg3json__parse_object` (108).
-/
import GlTF.C.Proofs.T4TreeArray

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Entries of an object under construction. -/
def ObjL (es : List (Bytes × Value)) (m : Mem) (b : Nat) (ids : List Nat) : Prop :=
  ObjListAt m b 0 es ids

theorem ObjL.lmove (es : List (Bytes × Value)) : LMove (ObjL es) es.length := by
  refine ⟨fun h m b => ?_, ?_⟩
  · rw [List.eq_nil_of_length_eq_zero h]; exact ObjListAt.nil
  · intro m m' b b' blk blk' N ids h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ObjListAt.move h1 h2 h3 h4 h9 (by omega) h7 h8

/-! ### One entry -/

theorem ObjListAt.one {m : Mem} {ab o p nb : Nat} {k : Bytes} {v : Value} {kids vids : List Nat}
    {blk vblk : Block} (hs : StrRepAt m p k kids) (hab : ab ∉ kids) (hm : m ab = some blk)
    (hl : o + 24 ≤ blk.length) (f0 : Fld blk o p) (f8 : Fld blk (o + 8) k.length)
    (f16 : Fld blk (o + 16) (ptrPack (.ptr nb 0))) (hnb : nb < 4294967295) (hnM : nb ≠ allocMetaBlockId)
    (hvb : m nb = some vblk) (hvl : 24 ≤ vblk.length) (hv : ValAt m nb 0 v vids) :
    ObjListAt m ab o [(k, v)] (kids ++ nb :: vids) := by
  cases hs with
  | nil =>
    have := ObjListAt.cons_nil hnb hnM ⟨vblk, hvb, hvl⟩ hv ⟨blk, hm, hl, f0, f8, f16⟩
      (ObjListAt.nil (m := m) (b := ab) (o := o + 24))
    simpa using this
  | some h1 h2 h3 h4 h5 =>
    have := ObjListAt.cons_some h1 (by rintro rfl; simp at hab) h2 h3 h4 h5 ⟨blk, hm, hl, f0, f8⟩ hnb hnM
      ⟨vblk, hvb, hvl⟩ hv ⟨blk, hm, f16⟩ (ObjListAt.nil (m := m) (b := ab) (o := o + 24))
    simpa using this

theorem ObjListAt.one_inv {m : Mem} {ab o : Nat} {k : Bytes} {v : Value} {ids : List Nat} {blk : Block}
    (h : ObjListAt m ab o [(k, v)] ids) (hm : m ab = some blk) :
    ∃ p nb kids vids, ids = kids ++ nb :: vids ∧ StrRepAt m p k kids ∧ Fld blk o p ∧
      Fld blk (o + 16) (ptrPack (.ptr nb 0)) ∧ nb < 4294967295 ∧ nb ≠ allocMetaBlockId ∧
      ValAt m nb 0 v vids := by
  cases h with
  | cons_nil h1 h2 h3 h4 h5 h6 =>
    obtain ⟨b, e, l, f0, f8, f16⟩ := h5
    rw [hm] at e; cases e; cases h6
    exact ⟨0, _, [], _, by simp, .nil, f0, f16, h1, h2, h4⟩
  | cons_some h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    obtain ⟨b, e, l, f0, f8⟩ := h7
    obtain ⟨b', e', f16⟩ := h12
    rw [hm] at e e'; cases e; cases e'; cases h13
    exact ⟨_, _, [_], _, by simp, .some h1 h3 h4 h5 h6, f0, f16, h8, h9, h11⟩

/-! ### Statement templates -/

def obItem : Expr := .index (.var 4) (.var 7) 24
def obKey : Expr := .load .ptr (.field obItem 0)
def obVal : Expr := .load .ptr (.field obItem 16)

def obL1Body : Stmt := .ite (.bin .gt (some ⟨64, false⟩) (.var 7) tcZ64)
  (.seq (.set 7 (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 7))
    (.const (.int ⟨64, false⟩ 1))))) (.seq (.freeAny obKey)
    (.ite obVal (.seq (.call none 110 [obVal]) (.freeAny obVal)) .skip))) .brk

theorem obL1_eq : Gen.tg3json__parse_object_loop1 = .loop obL1Body .skip := rfl

def obValueCall : Stmt :=
  .call (some 13) 109 [.var 0, .bin .add (some ⟨64, false⟩) (.var 1) tcOne64, obVal, .var 3]

/-- From `tg3json__init_value(items[count].value)` on. -/
def obPhase3 : Stmt :=
  .seq (.call none 102 [obVal]) (.seq obValueCall
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 13)) (.seq (.freeAny obKey) (.seq (.call none 110 [obVal])
    (.seq (.freeAny obVal) .brk))) .skip) (.seq (tcInc 7) (arTail 125 14 12))))

/-- From the white space after the key on. -/
def obPhase2 : Stmt :=
  .seq (tsSkip 12) (.seq (tsStoreCur 12)
  (.seq (.ite (.lor (.bin .ge none psCUR psEND)
      (.bin .ne (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ 58))))
    (.seq (.freeAny obKey) .brk) .skip)
  (.seq tsAdv (.seq (tsSkip 12) (.seq (tsStoreCur 12)
  (.seq (.call (some 6) 103 [.var 0, .const (.int ⟨64, false⟩ 24)])
  (.seq (.store .ptr (.field obItem 16) (.var 6))
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) (.seq (.freeAny obKey) .brk) .skip) obPhase3))))))))

def obL0Body : Stmt :=
  .seq (tcGrow 7) (.seq (.store .ptr (.field obItem 0) (.const .null))
  (.seq (.store (.int ⟨64, false⟩) (.field obItem 8) tcZ64)
  (.seq (.store .ptr (.field obItem 16) (.const .null))
  (.seq (.call (some 13) 81 [.var 0, .field obItem 0, .field obItem 8])
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 13)) .brk .skip) obPhase2)))))

theorem obL0_eq : Gen.tg3json__parse_object_loop0 =
    .loop (.ite (.bin .lt none psCUR psEND) obL0Body .brk) .skip := rfl

section
variable {depth : Nat} {m0 m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V0 V V1 : PV}
  {k0 e oo k k1 : Nat} {f32 : Bool} {own own1 : List Nat} {lc : Locals} {xs : List (Bytes × Value)}
  {iv : Val} {cap ab n : Nat} {blk : Block}

/-! ### Releasing entry parts -/

theorem RunAt.reown (R : RunAt m0 m pp pb sp ob inp V0 V k own) (h1 : ∀ x ∈ own1, x ∈ own)
    (h2 : ∀ x ∈ own, x ∈ own1) : RunAt m0 m pp pb sp ob inp V0 V k own1 :=
  ⟨R.lex, R.eok, R.fixed, R.bz, R.err, R.cur, R.hk, R.spx, R.keep, fun x hx => R.fresh x (h1 x hx),
    fun x hx hM hxo => R.nn x hx hM fun h => hxo (h2 x h), fun x hx => R.olive x (h1 x hx)⟩

theorem evField {q : Nat} (h4 : lc 4 = some (.ptr ab 0)) (h7 : lc 7 = some (.int IntTy.u64 n))
    (hm : m ab = some blk) (hl : 24 * n + q ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field obItem q) (.ptr ab (24 * n + q)) :=
  evFieldShift (evItem h4 h7 hm (by omega)) hm hl

theorem free_key (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (h4 : lc 4 = some (.ptr ab 0))
    (h7 : lc 7 = some (.int IntTy.u64 n)) (hm : m ab = some blk) {p : Nat} {s : Bytes} {kids : List Nat}
    (hf : Fld blk (24 * n) p) (hs : StrRepAt m p s kids) (hab : ab ∉ kids) (hko : ∀ x ∈ kids, x ∈ own)
    (h1 : ∀ x ∈ own1, x ∈ own ∧ x ∉ kids) (h2 : ∀ x ∈ own, x ∉ kids → x ∈ own1) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.freeAny obKey) .normal ⟨lc, m', false⟩ ∧
      RunAt m0 m' pp pb sp ob inp V0 V k own1 ∧ (∀ x, x ∉ kids → m' x = m x) ∧
      readAllocMeta m' = readAllocMeta m := by
  have ha := evField (q := 0) h4 h7 hm (by have := hf.1; omega)
  cases hs with
  | nil =>
    exact ⟨m, ExS.freeAny_null (vfree_evLoadNullAt ha hm hf) rfl,
      R.reown (fun x hx => (h1 x hx).1) (fun x hx => h2 x hx (by simp)), fun _ _ => rfl, rfl⟩
  | @some kb kblk _ a1 a2 a3 a4 a5 =>
    refine ⟨m.erase kb, ExS.freeAny (evLoadPtrK ha hm hf a1 (by decide)) rfl a2 a3,
      R.erase S (hko kb (by simp)) (by simpa using h1) (by simpa using h2), fun x hx => ?_, sbA_meta_erase a2⟩
    simp only [List.mem_singleton] at hx; simp [Mem.erase, hx]

theorem free_val (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (h4 : lc 4 = some (.ptr ab 0))
    (h7 : lc 7 = some (.int IntTy.u64 n)) (hm : m ab = some blk) {nb : Nat} {v : Value} {vids : List Nat}
    (hf : Fld blk (24 * n + 16) (ptrPack (.ptr nb 0))) (hnb : nb < 4294967295) (hv : ValAt m nb 0 v vids)
    (hab : ab ∉ nb :: vids) (hko : ∀ x ∈ nb :: vids, x ∈ own)
    (h1 : ∀ x ∈ own1, x ∈ own ∧ x ∉ nb :: vids) (h2 : ∀ x ∈ own, x ∉ nb :: vids → x ∈ own1) :
    ∃ m1 m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 110 [obVal]) .normal ⟨lc, m1, false⟩ ∧
      ExS Gen.prog ⟨lc, m1, false⟩ (.freeAny obVal) .normal ⟨lc, m', false⟩ ∧
      RunAt m0 m' pp pb sp ob inp V0 V k own1 ∧ (∀ x, x ∉ nb :: vids → m' x = m x) ∧
      readAllocMeta m' = readAllocMeta m := by
  have hl := hf.1
  obtain ⟨hM, _⟩ := R.fresh nb (hko nb (by simp))
  have hnv := ValAt_not_mem_self hv
  obtain ⟨m1, x1, hF⟩ := value_free_call lc m nb 0 v vids obVal
    (evLoadPtrK (evField h4 h7 hm (by omega)) hm hf hnb (by decide)) hM hv
  have R1 := R.freed S (own1 := own.filter (fun x => decide (x ∉ vids))) (hko nb (by simp))
    (fun x hx => ⟨hko x (by simp [hx]), by rintro rfl; exact hnv hx⟩) hF
    (fun x hx => by simpa using hx) (fun x hx hx2 => by simp [hx, hx2])
  obtain ⟨_, ⟨b0, b1, hb0, hb1, _⟩, _, hke, hmt, _⟩ := hF
  simp only [List.mem_cons, not_or] at hab
  have hm1 : m1 ab = some blk := (hke ab hab.1 hab.2).trans hm
  refine ⟨m1, m1.erase nb, x1, ExS.freeAny (evLoadPtrK (evField h4 h7 hm1 (by omega)) hm1 hf hnb
    (by decide)) rfl hM hb1, R1.erase S (by simp [hko nb, hnv]) ?_ ?_, ?_, (sbA_meta_erase hM).trans hmt⟩
  · intro x hx
    have := h1 x hx
    simp only [List.mem_cons, not_or] at this
    exact ⟨by simp [this.1, this.2.2], this.2.1⟩
  · intro x hx hxn
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact h2 x hx.1 (by simp [hxn, hx.2])
  · intro x hx
    simp only [List.mem_cons, not_or] at hx
    simp only [Mem.erase, if_neg hx.1]; exact hke x hx.1 hx.2

/-! ### Clean-up loop -/

theorem object_loop1 (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) :
    Loop1OK ObjL 7 Gen.tg3json__parse_object_loop1 depth m0 pp pb sp ob inp V0 oo := by
  suffices h : ∀ (n : Nat) (lc : Locals) (m : Mem) (V : PV) (k : Nat) (own : List Nat)
      (xs : List (Bytes × Value)) (iv : Val) (cap : Nat), xs.length = n →
      LoopSt ObjL 7 depth m0 pp pb sp ob inp V0 oo lc m V k own xs iv cap →
      ∃ lc' m' own', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_object_loop1 .normal ⟨lc', m', false⟩ ∧
        lc' 0 = lc 0 ∧ lc' 4 = lc 4 ∧ readAllocMeta m' = readAllocMeta m ∧
        RunAt m0 m' pp pb sp ob inp V0 V k own' ∧
        ((iv = .null ∧ own' = []) ∨ ∃ ab, iv = .ptr ab 0 ∧ own' = [ab]) by
    intro lc m V k own xs iv cap H; exact h _ lc m V k own xs iv cap rfl H
  intro n
  induction n with
  | zero =>
    intro lc m V k own xs iv cap hn H
    have hgt := aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) H.lj) (sbA_c64 _ 0 (by decide)) (by omega)
      (by decide)
    refine ⟨lc, m, own, ?_, rfl, rfl, rfl, H.run, ?_⟩
    · rw [obL1_eq]
      exact ExS.loop_brk (ExS.ite (bc := false) (gcond' hgt (by omega)) (truthy_boolVal false) ExS.brk)
    · rcases H.items with ⟨h1, _, _, h2⟩ | ⟨ab, blk, ids, h1, _, _, _, _, _, h2, _, h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · have := List.eq_nil_of_length_eq_zero hn
        subst this; cases h3; exact Or.inr ⟨ab, h1, h2⟩
  | succ n ih =>
    intro lc m V k own xs iv cap hn H
    have hn32 : xs.length < 4294967296 := Nat.lt_of_le_of_lt H.hn S.hil
    rcases H.items with ⟨_, _, h, _⟩ | ⟨ab, blk, ids, rfl, h2, h3, h4, h5, h6, rfl, h8, h9⟩
    · omega
    have hgt := aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) H.lj) (sbA_c64 _ 0 (by decide)) (by omega)
      (by decide)
    have hne : xs ≠ [] := by intro h; simp [h] at hn
    obtain ⟨ys, kv, rfl⟩ : ∃ ys v, xs = ys ++ [v] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    obtain ⟨key, v⟩ := kv
    have hyl : ys.length = n := by simp at hn; exact hn
    obtain ⟨i1, i2, rfl, hys, hv⟩ := ObjListAt.unsnoc h9
    simp only [Nat.zero_add] at hv
    obtain ⟨p, nb, kids, vids, rfl, hs, f0, f16, hnb, hnM, hval⟩ := hv.one_inv h3
    have hdec : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 7)) (.const (.int ⟨64, false⟩ 1)))) (.int IntTy.u64 ys.length) := by
      have := aevSubU64 (aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) H.lj) (by omega))
        (EvE.const (.int IntTy.u64 1)) (by omega) (by decide) (by omega)
      have := aevCastU64 this (by omega)
      have e : (ys ++ [(key, v)]).length - 1 = ys.length := by rw [List.length_append]; rfl
      rw [e] at this; exact this
    let l1 := lc.upd 7 (.int IntTy.u64 ys.length)
    have hs1 : ExS Gen.prog ⟨lc, m, false⟩ (.set 7 _) .normal ⟨l1, m, false⟩ := ExS.set hdec
    have w4 : l1 4 = some (.ptr ab 0) := by simpa [l1, Locals.upd] using H.l4
    have w7 : l1 7 = some (.int IntTy.u64 ys.length) := by simp [l1]
    have hnd := h8
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, not_or, List.nodup_append] at hnd
    obtain ⟨⟨hab1, hab2, hab3, hab4⟩, hnd1, ⟨hnd2, hnd3, hdj2⟩, hdj⟩ := hnd
    obtain ⟨m2, x2, R2, o2, hmt2⟩ := free_key S H.run (own1 := ab :: (i1 ++ nb :: vids)) w4 w7 h3 f0 hs hab2
      (fun x hx => by simp [hx])
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_append] at hx
        refine ⟨by simp only [List.mem_cons, List.mem_append]; rcases hx with h | h | h | h <;> simp [h],
          fun hk => ?_⟩
        rcases hx with rfl | h | h | h
        · exact hab2 hk
        · exact hdj x h x (Or.inl hk) rfl
        · exact hdj2 x hk x (Or.inl h) rfl
        · exact hdj2 x hk x (Or.inr h) rfl)
      (by
        intro x hx hk
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h hk
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h)))
    have h3' : m2 ab = some blk := (o2 ab hab2).trans h3
    have hval2 : ValAt m2 nb 0 v vids := hval.congr
      (o2 nb fun hk => hdj2 nb hk nb (Or.inl rfl) rfl)
      (fun x hx => o2 x fun hk => hdj2 x hk x (Or.inr hx) rfl)
    obtain ⟨m3, m4, x3, x4, R4, o4, hmt4⟩ := free_val S R2 (own1 := ab :: i1) w4 w7 h3' f16 hnb hval2
      (by simp [hab3, hab4]) (fun x hx => by simp only [List.mem_cons, List.mem_append] at hx ⊢; exact Or.inr (Or.inr hx))
      (by
        intro x hx
        simp only [List.mem_cons] at hx
        refine ⟨by simp only [List.mem_cons, List.mem_append]; rcases hx with h | h <;> simp [h], ?_⟩
        simp only [List.mem_cons, not_or]
        rcases hx with rfl | h
        · exact ⟨hab3, hab4⟩
        · exact ⟨fun hk => hdj x h x (Or.inr (Or.inl hk)) rfl, fun hk => hdj x h x (Or.inr (Or.inr hk)) rfl⟩)
      (by
        intro x hx hk
        simp only [List.mem_cons, List.mem_append, not_or] at hx hk ⊢
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hk.1
        · exact absurd h hk.2)
    have h3'' : m4 ab = some blk := (o4 ab (by simp [hab3, hab4])).trans h3'
    have hys4 : ObjListAt m4 ab 0 ys i1 := hys.congr (h3''.trans h3.symm) fun x hx => by
      rw [o4 x (by simp only [List.mem_cons, not_or]; exact
        ⟨fun hk => hdj x hx x (Or.inr (Or.inl hk)) rfl, fun hk => hdj x hx x (Or.inr (Or.inr hk)) rfl⟩),
        o2 x fun hk => hdj x hx x (Or.inl hk) rfl]
    obtain ⟨l2, m5, own5, hx5, e0, e4, hmt5, R5, hown⟩ := ih l1 m4 V k (ab :: i1) ys (.ptr ab 0) cap hyl
      ⟨H.l0, H.l1, H.l2, H.l3, H.l4, by simp [l1], H.lcap, R4, Or.inr ⟨ab, blk, i1, rfl, h2, h3'',
        h4, h5, by simp at h6; omega, rfl, List.nodup_cons.mpr ⟨hab1, hnd1⟩, hys4⟩,
        by have := H.hn; simp at this; omega⟩
    refine ⟨l2, m5, own5, ?_, e0, e4, hmt5.trans (hmt4.trans hmt2), R5, hown⟩
    rw [obL1_eq] at hx5 ⊢
    have hvl := evLoadPtrK (evField (q := 16) w4 w7 h3' (by have := f16.1; omega)) h3' f16 hnb (by decide)
    exact ExS.loop_next (ExS.ite (bc := true) (gcond hgt (by omega)) (truthy_boolVal true)
      (ExS.seq hs1 (ExS.seq x2 (ExS.ite (bc := true) hvl (by rfl) (ExS.seq x3 x4))))) (Or.inl rfl) ExS.skip hx5

/-! ### Calls made for one entry -/

/-- `ok = tg3json__parse_string_raw(parser, &items[n].key, &items[n].key_len)`. -/
theorem key_call (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (hke : k ≤ e) (hb : ab ∈ own) (hm : m ab = some blk)
    (hl : 24 * n + 24 ≤ blk.length) (h0 : lc 0 = some (.ptr pp 0)) (h4 : lc 4 = some (.ptr ab 0))
    (h7 : lc 7 = some (.int IntTy.u64 n)) :
    ∃ r m1 V1, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 13) 81 [.var 0, .field obItem 0, .field obItem 8])
        .normal ⟨lc.upd 13 (.int IntTy.i32 r), m1, false⟩ ∧
      ((r = 0 ∧ (parseStringRaw (valueSlice inp k e) = none ∨ Low m1 V0 inp.length) ∧ ∃ k1, RunAt m0 m1 pp pb sp ob inp V0 V1 k1 own ∧ ∀ x ∈ own, m1 x = m x) ∨
       (r = 1 ∧ ∃ dec rest p kids, parseStringRaw (valueSlice inp k e) = some (dec, rest) ∧
          RunAt m0 m1 pp pb sp ob inp V0 V1 (e - rest.length) (own ++ kids) ∧ V1.err = V.err ∧
          StrRepAt m1 p dec kids ∧ (∀ x ∈ kids, m x = none) ∧ (∀ x ∈ own, x ≠ ab → m1 x = m x) ∧
          p < 18446744073709551616 ∧ dec.length < 18446744073709551616 ∧
          m1 ab = some (splice (splice blk (24 * n) (encodeLE 8 p)) (24 * n + 8)
            (encodeLE 8 dec.length)))) := by
  obtain ⟨hM, hd⟩ := R.fresh ab hb
  obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hd
  obtain ⟨r, m1, V1, hx, hC, hE, z1, z2, z3, g1, g2, g3, g4, g5, g6, hK, hnone, hcase⟩ :=
    parse_string_raw_call lc m 13 [.var 0, .field obItem 0, .field obItem 8] pp pb inp V k e ab (24 * n) ab
      (24 * n + 8) blk blk R.lex R.eok R.cur (R.endp S) hke S.he hm hm (by omega) (by omega)
      ⟨n1, n2, hM⟩ ⟨n1, n2, hM⟩
      (EvArgs.cons (EvE.var h0) (EvArgs.cons (evField (q := 0) h4 h7 hm (by omega))
        (EvArgs.cons (evField (q := 8) h4 h7 hm (by omega)) EvArgs.nil)))
  rw [← slice_eq] at hcase hnone
  have hsp : ∃ sblk : Block, m1 sp = some sblk ∧ sblk.length = 3064 := by
    obtain ⟨sb, hsb, hsl⟩ := R.spx
    exact ⟨sb, by rw [hK sp (by simp [S.pp_sp.symm, n3.symm]) S.spM (by simp [hsb])]; exact hsb, hsl⟩
  have hold : ∀ x, x ≠ pp → x ≠ sp → x ≠ allocMetaBlockId → (m0 x).isSome → m1 x = m x := by
    intro x hx hx2 hxM hs
    refine hK x ?_ hxM (by rw [R.keep x (by simp [hx, hx2]) hxM hs]; exact hs)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have : x ≠ ab := by rintro rfl; simp [hd] at hs
    exact ⟨hx, this, this⟩
  have hown : ∀ x ∈ own, x ≠ ab → m1 x = m x := by
    intro x hx hxa
    obtain ⟨hxM, hxd⟩ := R.fresh x hx
    exact hK x (by simp [(S.dead_ne hxd).1, hxa]) hxM (R.olive x hx)
  refine ⟨r, m1, V1, hx, ?_⟩
  rcases hcase with ⟨rfl, a0, a1, a2, a3, a4, _, k', hk', hc'⟩ | ⟨rfl, a1, dec, rest, p, hsp', hcur, hOW, hOS⟩
  · have hown' : ∀ x ∈ own, m1 x = m x := fun x hx => by
      by_cases h : x = ab
      · subst h; exact a4
      · exact hown x hx h
    exact Or.inl ⟨rfl, a0.imp id fun h => (h.of_fixed ⟨g1, g2, g3, g4, g5, g6⟩).of_fixed R.fixed, k', R.step hC hE ⟨g1, g2, g3, g4, g5, g6⟩ ⟨z1, z2, z3⟩ a2 hc' hk' hsp hold R.fresh
      (fun x hx hxM hxo => a3 x (R.nn x hx hxM hxo) hxM (by simp))
      (fun x hx => by rw [hown' x hx]; exact R.olive x hx), hown'⟩
  · unfold OutWrites at hOW
    rw [dif_pos rfl] at hOW
    obtain ⟨_, hob1, rfl⟩ := hOW
    have hlen := parseStringRaw_len_le hsp'
    have h1 := slice_len (inp := inp) (k := k) S.he
    have h2 := S.hil
    have h3 := S.he
    obtain ⟨kids, hSR, hfr, hNN, hpl⟩ : ∃ kids, StrRepAt m1 p dec kids ∧ FreshIds m kids ∧
        NoNew m m1 kids ∧ p < 18446744073709551616 := by
      rcases hOS with ⟨rfl, rfl, h⟩ | ⟨s, sblk, rfl, b1, b2, b3, b4, b5, b6⟩
      · exact ⟨[], .nil, fun _ h => by simp at h, h, by decide⟩
      · have := congrArg List.length b5
        rw [List.length_take, List.length_append, List.length_singleton] at this
        exact ⟨[s], .some b1 b3 b4 (by omega) b5, fun x hx => by simp at hx; subst hx; exact ⟨b3, b2⟩, b6,
          ptrPack_lt2 b1 (by decide)⟩
    refine Or.inr ⟨rfl, dec, rest, p, kids, hsp', R.step hC hE ⟨g1, g2, g3, g4, g5, g6⟩ ⟨z1, z2, z3⟩
      (fun _ => a1) hcur (by omega) hsp hold ?_ ?_ ?_, a1, hSR, fun x hx => (hfr x hx).2, hown, hpl,
      by omega, hob1⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact R.fresh x h
      · exact ⟨(hfr x h).1, R.live0 (hfr x h).1 (hfr x h).2⟩
    · intro x hx hxM hxo
      simp only [List.mem_append, not_or] at hxo
      exact hNN x (R.nn x hx hxM hxo.1) hxM hxo.2
    · intro x hx
      by_cases hxa : x = ab
      · subst hxa; simp [hob1]
      rcases List.mem_append.mp hx with h | h
      · rw [hown x h hxa]; exact R.olive x h
      · cases hSR with
        | nil => simp at h
        | some _ _ c _ _ => simp at h; subst h; simp [c]

/-- `new_value = tg3json__parser_alloc(parser, 24)`. -/
theorem palloc_call (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (h0 : lc 0 = some (.ptr pp 0)) :
    ∃ res m1 V1, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 6) 103 [.var 0, .const (.int ⟨64, false⟩ 24)])
        .normal ⟨lc.upd 6 res, m1, false⟩ ∧ V1.err = V.err ∧
      ((res = .null ∧ m1 = m ∧ V1 = V ∧ Low m V0 inp.length) ∨
       ∃ nb, res = .ptr nb 0 ∧ nb < 4294967295 ∧ nb ≠ allocMetaBlockId ∧ m nb = none ∧
        m1 nb = some (List.replicate 24 0) ∧ (∀ x ∈ own, m1 x = m x) ∧
        RunAt m0 m1 pp pb sp ob inp V0 V1 k (own ++ [nb])) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  obtain ⟨l', m1, V1, res, hx, hP⟩ := parser_alloc_correct (frameLocals [0, 1] [.ptr pp 0, .int IntTy.u64 24])
    m pp V 24 rfl rfl (by decide) a1 a5 a9 a2
  have hc := ExS.call_dst (d := 6) (f := 103) (fn := Gen.tg3json__parser_alloc) (EvArgs.cons
    (EvE.var (s := ⟨lc, m, false⟩) h0) (EvArgs.cons (EvE.const (.int IntTy.u64 24)) EvArgs.nil)) rfl rfl hx
  refine ⟨res, m1, V1, hc, ?_⟩
  rcases hP with ⟨h1, h2, h3, _, h5⟩ | ⟨nb, nblk, h1, g1, g2, g3, g4, g5, rfl, g6, g7, g8, g9, _, _⟩
  · exact ⟨by rw [h3], Or.inl ⟨h1, h2, h3,
      (h5 inp.length (by unfold reqMax; omega)).of_fixed R.fixed⟩⟩
  have hd0 := R.live0 g3 g4
  have hW : V1.WF := by
    rw [g7]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := a2
    exact ⟨w1, w2, w3, w4, w5, w6, w7, Nat.mod_lt _ (by decide), w9⟩
  have hown : ∀ x ∈ own, m1 x = m x := fun x hx => by
    obtain ⟨hxM, hxd⟩ := R.fresh x hx
    refine g9 x (S.dead_ne hxd).1 ?_ hxM
    rintro rfl; have := R.olive _ hx; rw [g4] at this; simp at this
  have hoth : ∀ x, x ≠ pp → x ≠ allocMetaBlockId → (m0 x).isSome → m1 x = m x := fun x h1 h2 h3 =>
    g9 x h1 (by rintro rfl; simp [hd0] at h3) h2
  refine ⟨by rw [g7], Or.inr ⟨nb, h1, g1, g3, g4, g5, hown, ?_⟩⟩
  refine R.step ⟨g6, hW, by rw [hoth pb S.pp_pb.symm S.pbM S.live.2.1]; exact a3, a4, a5, a6, a7, a8, g8⟩
    ?_ ?_ ?_ ?_ ?_ R.hk ?_ (fun x h1 _ h2 h3 => hoth x h1 h2 h3) ?_ ?_ ?_
  · rw [g7]; exact R.eok
  · rw [g7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [g7]; exact R.bz
  · intro _; rw [g7]
  · rw [g7]; exact R.cur
  · rw [hoth sp S.pp_sp.symm S.spM S.live.2.2.1]; exact R.spx
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact R.fresh x h
    · simp at h; subst h; exact ⟨g3, hd0⟩
  · intro x hx hxM hxo
    simp only [List.mem_append, List.mem_singleton, not_or] at hxo
    rw [g9 x (S.dead_ne hx).1 hxo.2 hxM]; exact R.nn x hx hxM hxo.1
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rw [hown x h]; exact R.olive x h
    · simp at h; subst h; simp [g5]

/-! ### Main loop -/

/-- State inside one iteration: `items[xs.length]` is being filled, `ex` are the
    blocks it already owns. -/
structure ObMid (depth : Nat) (m0 : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V0 : PV) (oo : Nat)
    (xs : List (Bytes × Value)) (ab cap : Nat) (ids : List Nat)
    (lc : Locals) (m : Mem) (V : PV) (k : Nat) (ex : List Nat) (blk : Block) : Prop where
  l0 : lc 0 = some (.ptr pp 0)
  l1 : lc 1 = some (.int IntTy.u64 depth)
  l2 : lc 2 = some (.ptr ob oo)
  l3 : lc 3 = some (.ptr sp 0)
  l4 : lc 4 = some (.ptr ab 0)
  l7 : lc 7 = some (.int IntTy.u64 xs.length)
  l8 : lc 8 = some (.int IntTy.u64 cap)
  l14 : lc 14 = some (.int IntTy.i32 0)
  run : RunAt m0 m pp pb sp ob inp V0 V k (ab :: (ids ++ ex))
  hb : m ab = some blk
  hbl : blk.length = 24 * cap
  items : ObjListAt m ab 0 xs ids
  hab : ab < 4294967295
  hcap : 24 * cap < 18446744073709551616
  hroom : xs.length < cap
  hnd : (ab :: ids).Nodup
  hn : xs.length ≤ inp.length

section
variable {ids ex : List Nat}

/-- Writing a scratch local. -/
theorem ObMid.loc (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k ex blk) {i : Nat}
    {v : Val} (hi : i = 5 ∨ i = 6 ∨ i = 12 ∨ i = 13) :
    ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids (lc.upd i v) m V k ex blk := by
  have u : ∀ j, j ≠ i → lc.upd i v j = lc j := fun j hj => by simp [Locals.upd, hj]
  exact ⟨(u _ (by omega)).trans M.l0, (u _ (by omega)).trans M.l1, (u _ (by omega)).trans M.l2,
    (u _ (by omega)).trans M.l3, (u _ (by omega)).trans M.l4, (u _ (by omega)).trans M.l7,
    (u _ (by omega)).trans M.l8, (u _ (by omega)).trans M.l14, M.run, M.hb, M.hbl, M.items, M.hab, M.hcap,
    M.hroom, M.hnd, M.hn⟩

/-- A memory step that keeps the finished items. -/
theorem ObMid.mem (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k ex blk) {ex1 : List Nat}
    {blk1 : Block} (R : RunAt m0 m1 pp pb sp ob inp V0 V1 k1 (ab :: (ids ++ ex1)))
    (hb : m1 ab = some blk1) (hl : blk1.length = blk.length)
    (ht : blk1.take (24 * xs.length) = blk.take (24 * xs.length)) (hk : ∀ x ∈ ids, m1 x = m x) :
    ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m1 V1 k1 ex1 blk1 :=
  ⟨M.l0, M.l1, M.l2, M.l3, M.l4, M.l7, M.l8, M.l14, R, hb, hl.trans M.hbl,
    ObjListAt.move M.hb hb ht (by have := M.hbl; have := M.hroom; omega) M.items (by omega)
      (List.nodup_cons.mp M.hnd).1 hk, M.hab, M.hcap, M.hroom, M.hnd, M.hn⟩

/-- Nothing owned by the unfinished entry: the loop state again. -/
theorem ObMid.exit (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k [] blk) :
    LoopSt ObjL 7 depth m0 pp pb sp ob inp V0 oo lc m V k (ab :: ids) xs (.ptr ab 0) cap :=
  ⟨M.l0, M.l1, M.l2, M.l3, M.l4, M.l7, M.l8, by simpa using M.run,
    Or.inr ⟨ab, blk, ids, rfl, M.hab, M.hb, M.hbl, M.hcap, Nat.le_of_lt M.hroom, rfl, M.hnd, M.items⟩, M.hn⟩

/-- `RunAt` along a cursor move. -/
theorem ObMid.cursor (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k ex blk)
    (R : RunAt m0 m1 pp pb sp ob inp V0 V1 k1 (ab :: (ids ++ ex))) (h : ∀ x, x ≠ pp → m1 x = m x) :
    ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m1 V1 k1 ex blk := by
  have hne : ∀ x ∈ ab :: (ids ++ ex), m1 x = m x := fun x hx =>
    h x (S.dead_ne (M.run.fresh x hx).2).1
  exact M.mem R ((hne ab (by simp)).trans M.hb) rfl rfl fun x hx => hne x (by simp [hx])

/-- Overwriting fields of the unfinished entry. -/
theorem ObMid.store (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k ex blk) {q : Nat} {bs : Block}
    (hq : q + bs.length ≤ 24) :
    ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc
      (m.upd ab (splice blk (24 * xs.length + q) bs)) V k ex (splice blk (24 * xs.length + q) bs) := by
  have h1 := M.hbl
  have h2 := M.hroom
  refine M.mem (M.run.upd_own S (by simp) (by simp [M.hb])) (by simp)
    (splice_length _ _ _ (by omega)) (take_splice (by omega) (by omega)) fun x hx => ?_
  exact Mem.upd_ne _ _ (by rintro rfl; exact (List.nodup_cons.mp M.hnd).1 hx)

/-- Failure exit after the key was read: `free(key); break;`. -/
theorem ObMid.drop_key (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k ex blk) {p : Nat} {s : Bytes}
    {kids ex1 : List Nat} (hf : Fld blk (24 * xs.length) p) (hs : StrRepAt m p s kids)
    (hex : ex = kids ++ ex1) (hnd : (ab :: (ids ++ ex)).Nodup) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.freeAny obKey) .normal ⟨lc, m', false⟩ ∧
      ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m' V k ex1 blk ∧
      (∀ x, x ∉ kids → m' x = m x) ∧ readAllocMeta m' = readAllocMeta m := by
  subst hex
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
  obtain ⟨⟨ha1, ha2, ha3⟩, hn1, ⟨hn2, hn3, hd2⟩, hd1⟩ := hnd
  obtain ⟨m', hx, R, ho, hmt⟩ := free_key S M.run (own1 := ab :: (ids ++ ex1)) M.l4 M.l7 M.hb hf hs ha2
    (fun x hx => by simp [hx])
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | h | h
      · exact ⟨Or.inl rfl, ha2⟩
      · exact ⟨Or.inr (Or.inl h), fun hk => hd1 x h x (Or.inl hk) rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), fun hk => hd2 x hk x h rfl⟩)
    (by
      intro x hx hk
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hk
      · exact Or.inr (Or.inr h))
  exact ⟨m', hx, M.mem R ((ho ab ha2).trans M.hb) rfl rfl fun x hx =>
    ho x fun hk => hd1 x hx x (Or.inl hk) rfl, ho, hmt⟩

/-- Why an iteration may stop without success. -/
def IterWhy (m' : Mem) (V0 : PV) (N depth : Nat) (spec : Option (Bytes × Value × Bytes)) : Prop :=
  spec = none ∨ Low m' V0 N ∨ ∃ key v r2, spec = some (key, v, r2) ∧
    ((∀ b r, skipWs r2 = b :: r → b ≠ 44 ∧ b ≠ 125) ∨ (V0.dl ≠ 0 ∧ V0.dl < depth + 1 + v.height))

/-- What one iteration establishes. -/
def ObIter (st : Stmt) (depth : Nat) (m0 : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V0 : PV) (e oo : Nat)
    (xs : List (Bytes × Value)) (f : Nat) (f32 : Bool) (lc : Locals) (m : Mem) (k : Nat)
    (spec : Option (Bytes × Value × Bytes)) : Prop :=
  ∃ o lc' m' V' k' own' xs' iv' cap', ExS Gen.prog ⟨lc, m, false⟩ st o ⟨lc', m', false⟩ ∧
    LoopSt ObjL 7 depth m0 pp pb sp ob inp V0 oo lc' m' V' k' own' xs' iv' cap' ∧
    ((o = .brk ∧ lc' 14 = some (.int IntTy.i32 0) ∧ IterWhy m' V0 inp.length depth spec) ∨
     ∃ key v r2, spec = some (key, v, r2) ∧ xs' = xs ++ [(key, v)] ∧ V'.err = V0.err ∧
      ((o = .brk ∧ lc' 14 = some (.int IntTy.i32 1) ∧ ∃ r, skipWs r2 = 125 :: r ∧ k' = e - r.length) ∨
       (o = .cont ∧ lc' 14 = some (.int IntTy.i32 0) ∧ k < k' ∧ k' ≤ e ∧
          ∃ r, skipWs r2 = 44 :: r ∧ valueSlice inp k' e = skipWs r)))

theorem ObIter.pre {st st' : Stmt} {lc' : Locals} {m' : Mem} {f : Nat} {spec spec'}
    (hx : ∀ {o s'}, ExS Gen.prog ⟨lc', m', false⟩ st' o s' → (o = .brk ∨ o = .cont) →
      ExS Gen.prog ⟨lc, m, false⟩ st o s')
    (hs : spec = spec') (hk : k ≤ k1)
    (h : ObIter st' depth m0 pp pb sp ob inp V0 e oo xs f f32 lc' m' k1 spec') :
    ObIter st depth m0 pp pb sp ob inp V0 e oo xs f f32 lc m k spec := by
  subst hs
  obtain ⟨o, l2, m2, V2, k2, own2, xs2, iv2, cap2, h1, h2, h3⟩ := h
  rcases h3 with ⟨rfl, h3⟩ | ⟨key, v, r2, e1, e2, e3, h3⟩
  · exact ⟨_, l2, m2, V2, k2, own2, xs2, iv2, cap2, hx h1 (Or.inl rfl), h2, Or.inl ⟨rfl, h3⟩⟩
  · rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3, h4, h5⟩
    · exact ⟨_, l2, m2, V2, k2, own2, xs2, iv2, cap2, hx h1 (Or.inl rfl), h2,
        Or.inr ⟨key, v, r2, e1, e2, e3, Or.inl ⟨rfl, h3⟩⟩⟩
    · exact ⟨_, l2, m2, V2, k2, own2, xs2, iv2, cap2, hx h1 (Or.inr rfl), h2,
        Or.inr ⟨key, v, r2, e1, e2, e3, Or.inr ⟨rfl, h3, by omega, h5⟩⟩⟩

theorem ObMid.brk (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k [] blk) {st : Stmt}
    {lc0 : Locals} {m' : Mem} {f : Nat} {spec}
    (hw : IterWhy m V0 inp.length depth spec)
    (hx : ExS Gen.prog ⟨lc0, m', false⟩ st .brk ⟨lc, m, false⟩) :
    ObIter st depth m0 pp pb sp ob inp V0 e oo xs f f32 lc0 m' k1 spec :=
  ⟨_, lc, m, V, k, _, xs, _, cap, hx, M.exit, Or.inl ⟨rfl, M.l14, hw⟩⟩

theorem ob_phase3 {f : Nat} (hd : depth < 18446744073709551616)
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (hIH : ∀ L' < e - k0, ValueClaim L') (hk0 : k0 < k)
    (hke : k ≤ e) {nb p : Nat} {key : Bytes} {kids : List Nat} {vblk : Block}
    (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k (kids ++ [nb]) blk)
    (hf : 3 * (valueSlice inp k e).length + 1 ≤ f) (herr : V.err = V0.err)
    (hnk : xs.length + 1 ≤ k) (hnd : (ab :: (ids ++ (kids ++ [nb]))).Nodup) (hs : StrRepAt m p key kids)
    (f0 : Fld blk (24 * xs.length) p) (f8 : Fld blk (24 * xs.length + 8) key.length)
    (f16 : Fld blk (24 * xs.length + 16) (ptrPack (.ptr nb 0))) (hnb : nb < 4294967295)
    (hvb : m nb = some vblk) (hvl : vblk.length = 24) :
    ObIter obPhase3 depth m0 pp pb sp ob inp V0 e oo xs f f32 lc m k
      ((parseValue f f32 (valueSlice inp k e)).map fun r => (key, r.1, r.2)) := by
  have h1 := M.hbl
  have h2 := M.hroom
  have hn32 : xs.length < 4294967296 := Nat.lt_of_le_of_lt M.hn S.hil
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append] at hnd'
  obtain ⟨⟨ha1, ha2, ha3⟩, hn1, ⟨hn2, _, hd2⟩, hd1⟩ := hnd'
  have hvE : ∀ {l : Locals} {m' : Mem}, l 4 = some (.ptr ab 0) → l 7 = some (.int IntTy.u64 xs.length) →
      m' ab = some blk → EvE Gen.prog ⟨l, m', false⟩ obVal (.ptr nb 0) := fun a b c =>
    evLoadPtrK (evField (q := 16) a b c (by omega)) c f16 hnb (by decide)
  obtain ⟨hnM, hnd0⟩ := M.run.fresh nb (by simp)
  have hnbk : ∀ x ∈ kids, x ≠ nb := fun x hx h => hd2 x hx nb rfl h
  -- init_value
  obtain ⟨b2, x1, bl2, _, hnull⟩ := init_cell (hvE M.l4 M.l7 M.hb) hvb (by omega) hnM
  generalize hm2 : m.upd nb b2 = m2 at x1 hnull
  have o2 : ∀ x, x ≠ nb → m2 x = m x := fun x hx => by subst hm2; exact Mem.upd_ne _ _ hx
  have M2 : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m2 V k (kids ++ [nb]) blk := by
    refine M.mem ?_ ((o2 ab ha3).trans M.hb) rfl rfl fun x hx => o2 x fun h => hd1 x hx nb (Or.inr rfl) h
    subst hm2; exact M.run.upd_own S (by simp) (by simp [hvb])
  have hs2 : StrRepAt m2 p key kids := vfree_StrRepAt_frame hs fun x hx => o2 x (hnbk x hx)
  have hvb2 : m2 nb = some b2 := by subst hm2; simp
  -- parse_value
  have T := M2.run.ctx S hke (b := nb) (q := 0) (by simp) hvb2 (by omega)
  rcases value_call (dd := 13) (fuel := f) (hIH (e - k) (by omega)) rfl T M.l0 M.l1 M.l3 hd
      (hvE M.l4 M.l7 M2.hb) hf with
    ⟨m3, V3, x2, hF, hwhy⟩ | ⟨m3, V3, v, rest, vids, hp, x2, hF, hcur⟩
  · obtain ⟨k3, R3, o3⟩ := M2.run.failed S (by simp) hF
    have o3' : ∀ x ∈ ab :: (ids ++ (kids ++ [nb])), m3 x = m2 x := fun x hx => o3 x hx (M2.run.olive x hx)
    have M3 := (M2.mem R3 ((o3' ab (by simp)).trans M2.hb) rfl rfl fun x hx => o3' x (by simp [hx])).loc
      (i := 13) (v := .int IntTy.i32 0) (by simp)
    have hs3 : StrRepAt m3 p key kids := vfree_StrRepAt_frame hs2 fun x hx => o3' x (by simp [hx])
    have hnull3 : ValAt m3 nb 0 .null [] := hnull.congr (o3' nb (by simp)) (by simp)
    obtain ⟨m4, x3, M4, o4, hmt4⟩ := M3.drop_key S f0 hs3 rfl hnd
    have hnbk' : nb ∉ kids := fun h => hnbk nb h rfl
    obtain ⟨m5, m6, x4, x5, R6, o6, hmt6⟩ := free_val S M4.run (own1 := ab :: (ids ++ [])) M4.l4 M4.l7 M4.hb f16
      hnb (hnull3.congr (o4 nb hnbk') (by simp)) (by simpa using ha3) (by simp)
      (by
        intro x hx
        simp only [List.append_nil, List.mem_cons] at hx
        rcases hx with rfl | h
        · exact ⟨by simp, by simpa using ha3⟩
        · exact ⟨by simp [h], by simpa using fun hh => hd1 x h nb (Or.inr rfl) hh⟩)
      (by
        intro x hx hk
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx hk ⊢
        rcases hx with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hk)
    have M6 := M4.mem R6 ((o6 ab (by simpa using ha3)).trans M4.hb) rfl rfl fun x hx =>
      o6 x (by simpa using fun hh => hd1 x hx nb (Or.inr rfl) hh)
    have hw : IterWhy m6 V0 inp.length depth ((parseValue f f32 (valueSlice inp k e)).map
        fun r => (key, r.1, r.2)) := by
      rcases hwhy.of_fixed M2.run.fixed (hmt6.trans hmt4) with h | h | ⟨v, r, h, h'⟩
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨key, v, r, by rw [h]; rfl, Or.inr h'⟩)
    exact M6.brk hw (ExS.seq x1 (ExS.seq x2 (ExS.seq_brk (ExS.ite (bc := true)
      (evLnotI32 (r := 0) (by simp) (Or.inl rfl)) (truthy_boolVal true)
      (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 ExS.brk)))))))
  -- the value is accepted
  have hrl := parseValue_rest_lt hp
  obtain ⟨hs1, hk1, hk1e⟩ := rest_pos (s := []) S.he hke (parseValue_isSuffix hp) hrl
  generalize hkk : e - rest.length = k1 at hs1 hk1 hk1e hcur
  obtain ⟨R3, e3, hk3, _⟩ := M2.run.out S (by simp) hF hcur (Nat.le_trans hk1e S.he)
  obtain ⟨_, _, _, _, hval, hfr, _, _, _, c0, c1, hc0, hc1, hcl, _⟩ := hF
  rw [hvb2] at hc0; cases hc0
  have o3 : ∀ x ∈ ab :: (ids ++ kids), m3 x = m2 x := by
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    have hxn : x ≠ nb := by
      rcases hx with rfl | h | h
      · exact ha3
      · exact fun hh => hd1 x h nb (Or.inr rfl) hh
      · exact hnbk x h
    have hxo : x ∈ ab :: (ids ++ (kids ++ [nb])) := by
      simp only [List.mem_cons, List.mem_append]; rcases hx with h | h | h <;> simp [h]
    exact hk3 x hxo hxn (M2.run.olive x hxo)
  have hdj : ∀ x ∈ ab :: (ids ++ (kids ++ [nb])), x ∉ vids := fun x hx hv => by
    have := M2.run.olive x hx; rw [(hfr x hv).2] at this; simp at this
  let own3 := ab :: (ids ++ (kids ++ nb :: vids))
  have hR3 : RunAt m0 m3 pp pb sp ob inp V0 V3 k1 own3 := by simpa [own3] using R3
  have hb3 : m3 ab = some blk := (o3 ab (by simp)).trans M2.hb
  have hent : ObjListAt m3 ab (24 * xs.length) [(key, v)] (kids ++ nb :: vids) :=
    ObjListAt.one (vfree_StrRepAt_frame hs2 fun x hx => o3 x (by simp [hx])) ha2 hb3 (by omega) f0 f8 f16
      hnb hnM hc1 (by omega) hval
  have hnew : ObjListAt m3 ab 0 (xs ++ [(key, v)]) (ids ++ (kids ++ nb :: vids)) :=
    ObjListAt.snoc (M2.items.congr (o3 ab (by simp)) fun x hx => o3 x (by simp [hx])) (by simpa using hent)
  have hnd3 : own3.Nodup := by
    have : own3 = (ab :: (ids ++ (kids ++ [nb]))) ++ vids := by simp [own3]
    rw [this]
    exact List.nodup_append.mpr ⟨hnd, ValAt_nodup hval, by rintro x hx y hy rfl; exact hdj x hx hy⟩
  let l3 := lc.upd 13 (.int IntTy.i32 1)
  let l4 := l3.upd 7 (.int IntTy.u64 (xs.length + 1))
  have x4 : ExS Gen.prog ⟨l3, m3, false⟩ (tcInc 7) .normal ⟨l4, m3, false⟩ :=
    inc_step (by simpa [l3, Locals.upd] using M.l7) hn32
  obtain ⟨o, l5, m5, V5, k5, x5, R5, e5, hm5, hl5, hcase⟩ := sep_step (K := 125) (sv := 14) (d := 12)
    (by decide) (by decide) (by decide) S hR3 hk1e (lc := l4) M.l0
  have hne : ∀ x ∈ own3, m5 x = m3 x := fun x hx => hm5 x (S.dead_ne (hR3.fresh x hx).2).1
  have H5 : LoopSt ObjL 7 depth m0 pp pb sp ob inp V0 oo l5 m5 V5 k5 own3 (xs ++ [(key, v)])
      (.ptr ab 0) cap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, R5, Or.inr ⟨ab, blk, _, rfl, M.hab,
      (hne ab (by simp [own3])).trans hb3, h1, M.hcap, by simp; omega, rfl, hnd3,
      hnew.congr (hne ab (by simp [own3])) fun x hx => hne x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
    all_goals first
      | (rw [hl5 _ (by decide) (by decide)])
      | skip
    · exact M.l0
    · exact M.l1
    · exact M.l2
    · exact M.l3
    · exact M.l4
    · simp [l4]
    · exact M.l8
    · have := S.he; simp; omega
  have hs5 : l4 14 = some (.int IntTy.i32 0) := M.l14
  have hpre : ∀ {o s'}, ExS Gen.prog ⟨l4, m3, false⟩ (arTail 125 14 12) o s' →
      ExS Gen.prog ⟨lc, m, false⟩ obPhase3 o s' := fun h =>
    ExS.seq x1 (ExS.seq x2 (ExS.seq (ExS.ite (bc := false) (evLnotI32 (r := 1)
      (by simp) (Or.inr rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x4 h)))
  refine ⟨o, l5, m5, V5, k5, _, _, _, _, hpre x5, H5, ?_⟩
  rcases hcase with ⟨rfl, hsv, hbad⟩ | ⟨rfl, hsv, r, hr, hk5⟩ | ⟨rfl, hsv, hk5, hk5e, r, hr, hsl5⟩
  · rw [hs1] at hbad
    exact Or.inl ⟨rfl, (hsv (by decide)).trans hs5,
      Or.inr (Or.inr ⟨key, v, rest, by rw [hp]; rfl, Or.inl hbad⟩)⟩
  · rw [hs1] at hr
    exact Or.inr ⟨key, v, rest, by rw [hp]; rfl, rfl, e5.trans (e3.trans herr),
      Or.inl ⟨rfl, hsv, r, hr, hk5⟩⟩
  · rw [hs1] at hr
    exact Or.inr ⟨key, v, rest, by rw [hp]; rfl, rfl, e5.trans (e3.trans herr),
      Or.inr ⟨rfl, (hsv (by decide)).trans hs5, by omega, hk5e, r, hr, hsl5⟩⟩

/-- Specification of the code after a key. -/
def specAfterKey (f : Nat) (f32 : Bool) (key r1 : Bytes) : Option (Bytes × Value × Bytes) :=
  match skipWs r1 with
  | 0x3A :: bs => (parseValue f f32 (skipWs bs)).map fun r => (key, r.1, r.2)
  | _ => none

theorem ob_phase2 {f : Nat} (hd : depth < 18446744073709551616)
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (hIH : ∀ L' < e - k0, ValueClaim L') (hk0 : k0 < k)
    (hke : k ≤ e) {p : Nat} {key : Bytes} {kids : List Nat}
    (M : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap ids lc m V k kids blk)
    (hf : 3 * (valueSlice inp k e).length + 1 ≤ f) (herr : V.err = V0.err)
    (hnk : xs.length ≤ k) (hnd : (ab :: (ids ++ kids)).Nodup) (hs : StrRepAt m p key kids)
    (f0 : Fld blk (24 * xs.length) p) (f8 : Fld blk (24 * xs.length + 8) key.length) :
    ObIter obPhase2 depth m0 pp pb sp ob inp V0 e oo xs f f32 lc m k
      (specAfterKey f f32 key (valueSlice inp k e)) := by
  have h1 := M.hbl
  have h2 := M.hroom
  obtain ⟨v, m1, V1, x1, x2, R1, e1, o1⟩ := M.run.skip (d := 12) (by decide) S hke M.l0
  obtain ⟨hw1, hw2, hw3⟩ := wsPos_spec (inp := inp) (k := k) S.he hke
  generalize wsPos inp k e = q at R1 hw1 hw2 hw3
  have M1 := (M.cursor S R1 o1).loc (i := 12) (v := v) (by simp)
  have own_ne : ∀ x ∈ ab :: (ids ++ kids), x ≠ pp := fun x hx => (S.dead_ne (M.run.fresh x hx).2).1
  have hs1 : StrRepAt m1 p key kids := vfree_StrRepAt_frame hs fun x hx => o1 x (own_ne x (by simp [hx]))
  have hge := evPtrGe (R1.evCur (rr := false) M1.l0) (R1.evEnd (rr := false) S M1.l0)
  have hbad : ∀ {b}, EvE Gen.prog ⟨lc.upd 12 v, m1, false⟩ (.lor (.bin .ge none psCUR psEND)
      (.bin .ne (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ 58)))) (boolVal b) → b = true →
      specAfterKey f f32 key (valueSlice inp k e) = none →
      ObIter obPhase2 depth m0 pp pb sp ob inp V0 e oo xs f f32 lc m k
        (specAfterKey f f32 key (valueSlice inp k e)) := by
    rintro _ hc rfl hnone
    obtain ⟨m2, x3, M2, _, _⟩ := M1.drop_key S f0 hs1 (ex1 := []) (by simp) hnd
    exact M2.brk (Or.inl hnone) (ExS.seq x1 (ExS.seq x2 (ExS.seq_brk (ExS.ite (bc := true) hc (truthy_boolVal true)
      (ExS.seq x3 ExS.brk)))))
  by_cases hqe : q ≥ e
  · exact hbad (EvE.lor_true (gcond hge hqe) (truthy_boolVal true)) rfl (by
      unfold specAfterKey; rw [← hw1, slice_nil hqe])
  have hqe : q < e := by omega
  obtain ⟨c, hc, hsl⟩ := slice_cons (inp := inp) hqe S.he
  have hne := (R1.evEq (K := 58) (by decide) hc M1.l0).2
  by_cases hc58 : c.toNat ≠ 58
  · exact hbad (EvE.lor_false (gcond' hge (by omega)) (truthy_boolVal false) (gcond hne hc58)
      (truthy_boolVal true)) rfl (by
      unfold specAfterKey; rw [← hw1, hsl]
      split
      · rename_i h; cases h; exact absurd rfl hc58
      · rfl)
  have hc58' : c.toNat = 58 := by omega
  have hcc : c = 58 := UInt8.toNat_inj.mp (by rw [hc58']; rfl)
  have hspec : specAfterKey f f32 key (valueSlice inp k e) =
      (parseValue f f32 (skipWs (valueSlice inp (q+1) e))).map fun r => (key, r.1, r.2) := by
    unfold specAfterKey
    rw [← hw1, hsl, hcc]; rfl
  have gok : ExS Gen.prog ⟨lc.upd 12 v, m1, false⟩ (.ite (.lor (.bin .ge none psCUR psEND)
      (.bin .ne (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ 58))))
      (.seq (.freeAny obKey) .brk) .skip) .normal ⟨lc.upd 12 v, m1, false⟩ :=
    ExS.ite (bc := false) (EvE.lor_false (gcond' hge (by omega)) (truthy_boolVal false)
      (gcond' hne hc58) (truthy_boolVal false)) (truthy_boolVal false) ExS.skip
  -- ':' and white space
  obtain ⟨m2, V2, x3, R2, e2, o2⟩ := M1.run.adv S hqe M1.l0
  have M2 := M1.cursor S R2 o2
  obtain ⟨v3, m3, V3, x4, x5, R3, e3, o3⟩ := M2.run.skip (d := 12) (by decide) S hqe M2.l0
  obtain ⟨hy1, hy2, hy3⟩ := wsPos_spec (inp := inp) (k := q+1) S.he hqe
  generalize wsPos inp (q+1) e = q3 at R3 hy1 hy2 hy3
  have M3 := (M2.cursor S R3 o3).loc (i := 12) (v := v3) (by simp)
  have hs3 : StrRepAt m3 p key kids := vfree_StrRepAt_frame hs1 fun x hx => by
    have := own_ne x (by simp [hx]); rw [o3 x this, o2 x this]
  -- parser_alloc
  obtain ⟨res, m4, V4, x6, e4, hres⟩ := palloc_call S M3.run M3.l0
  have hl3 := slice_len (inp := inp) (k := q3) S.he
  have hl0 := slice_len (inp := inp) (k := k) S.he
  have pre : ∀ {l' m' o s'}, ExS Gen.prog ⟨((lc.upd 12 v).upd 12 v3).upd 6 res, m4, false⟩
        (.store .ptr (.field obItem 16) (.var 6)) .normal ⟨l', m', false⟩ →
      ExS Gen.prog ⟨l', m', false⟩ (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6))
        (.seq (.freeAny obKey) .brk) .skip) obPhase3) o s' → ExS Gen.prog ⟨lc, m, false⟩ obPhase2 o s' :=
    fun a b => ExS.seq x1 (ExS.seq x2 (ExS.seq gok (ExS.seq x3 (ExS.seq x4 (ExS.seq x5
      (ExS.seq x6 (ExS.seq a b)))))))
  have f0' : ∀ w, Fld (splice blk (24 * xs.length + 16) (encodeLE 8 w)) (24 * xs.length) p := fun w =>
    f0.splice_other (by rw [encodeLE_length]; omega) (by omega)
  rcases hres with ⟨rfl, rfl, rfl, hlow⟩ | ⟨nb, rfl, hnb, hnM, hnd0, hvb, o4, R4⟩
  · have M4 := M3.loc (i := 6) (v := .null) (by simp)
    have x7 := exsStorePtrAt (evField (q := 16) M4.l4 M4.l7 M4.hb (by omega))
      (EvE.var (s := ⟨((lc.upd 12 v).upd 12 v3).upd 6 .null, m4, false⟩) (i := 6) (v := .null) (by simp))
      rfl M4.hb (by omega)
    have M5 := M4.store S (q := 16) (bs := encodeLE 8 (ptrPack .null)) (by rw [encodeLE_length]; omega)
    have hab : ab ∉ kids := by
      simp only [List.nodup_cons, List.mem_append, not_or] at hnd; exact hnd.1.2
    obtain ⟨m6, x8, M6, _, hmt6⟩ := M5.drop_key S (f0' _) (ex1 := []) (vfree_StrRepAt_frame hs3 fun x hx =>
      Mem.upd_ne _ _ (by rintro rfl; exact hab hx)) (by simp) hnd
    exact M6.brk (Or.inr (Or.inl (hlow.congr
      (hmt6.trans (readAllocMeta_upd (M3.run.fresh ab (by simp)).1))))) (pre x7 (ExS.seq_brk (ExS.ite (bc := true) (evLnotNull (EvE.var (by simp)))
      (truthy_boolVal true) (ExS.seq x8 ExS.brk))))
  have hab : ab ∉ kids := by
    simp only [List.nodup_cons, List.mem_append, not_or] at hnd; exact hnd.1.2
  have hnbo : nb ∉ ab :: (ids ++ kids) := fun h => by
    have := M3.run.olive nb h; rw [hnd0] at this; simp at this
  have M4 := (M3.mem (ex1 := kids ++ [nb]) (by simpa using R4) ((o4 ab (by simp)).trans M3.hb) rfl rfl
    fun x hx => o4 x (by simp [hx])).loc (i := 6) (v := .ptr nb 0) (by simp)
  have x7 := exsStorePtrAt (evField (q := 16) M4.l4 M4.l7 M4.hb (by omega))
    (EvE.var (s := ⟨((lc.upd 12 v).upd 12 v3).upd 6 (.ptr nb 0), m4, false⟩) (i := 6) (v := .ptr nb 0)
      (by simp)) rfl M4.hb (by omega)
  have M5 := M4.store S (q := 16) (bs := encodeLE 8 (ptrPack (.ptr nb 0))) (by rw [encodeLE_length]; omega)
  have hnba : nb ≠ ab := fun h => hnbo (by simp [h])
  have P3 := ob_phase3 (f := f) hd S hIH (by omega) hy3 M5 (by omega) (e4.trans (e3.trans (e2.trans
    (e1.trans herr)))) (by omega) (p := p) (key := key) (vblk := List.replicate 24 0)
    (by
      have : ab :: (ids ++ (kids ++ [nb])) = (ab :: (ids ++ kids)) ++ [nb] := by simp
      rw [this]
      exact List.nodup_append.mpr ⟨hnd, by simp, by
        rintro x hx y hy rfl; simp at hy; subst hy; exact hnbo hx⟩)
    (vfree_StrRepAt_frame hs3 fun x hx => by
      rw [Mem.upd_ne _ _ (by rintro rfl; exact hab hx)]; exact o4 x (by simp [hx]))
    (f0' _) (f8.splice_other (by rw [encodeLE_length]; omega) (by omega))
    (Fld.splice_same (by omega) (ptrPack_lt2 hnb (by decide))) hnb
    (by rw [Mem.upd_ne _ _ hnba]; exact hvb) (by simp)
  have w6 : (((lc.upd 12 v).upd 12 v3).upd 6 (.ptr nb 0)) 6 = some (.ptr nb 0) := by simp
  refine P3.pre (fun h ho => pre x7 (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var w6))
    (truthy_boolVal false) ExS.skip) h)) ?_ (by omega)
  rw [hspec, ← hy1]

theorem objectTail_nil (f : Nat) (f32 : Bool) : parseObjectTail f f32 [] = none := by
  cases f with
  | zero => rfl
  | succ f => rw [parseObjectTail.eq_def]; rfl

/-- One entry in front of the rest of an object. -/
def objectStep (f : Nat) (f32 : Bool) (spec : Option (Bytes × Value × Bytes)) :
    Option (List (Bytes × Value) × Bytes) :=
  match spec with
  | none => none
  | some (key, v, r2) =>
    match skipWs r2 with
    | [] => none
    | b :: bs2 =>
      if b = 0x2C then
        (parseObjectTail f f32 (skipWs bs2)).map fun r => ((key, v) :: r.1, r.2)
      else if b = 0x7D then some ([(key, v)], bs2)
      else none

theorem objectTail_step (f : Nat) (f32 : Bool) (s : Bytes) : parseObjectTail (f+1) f32 s =
    objectStep f f32 (match parseStringRaw s with
      | none => none
      | some (key, r1) => specAfterKey f f32 key r1) := by
  rw [parseObjectTail.eq_def]; dsimp only
  cases parseStringRaw s with
  | none => rfl
  | some r =>
    obtain ⟨key, r1⟩ := r
    dsimp only
    unfold specAfterKey
    split
    · rename_i bs hbs
      simp only [hbs]
      cases parseValue f f32 (skipWs bs) with
      | none => rfl
      | some w =>
        obtain ⟨v1, r3⟩ := w
        simp only [Option.map_some, objectStep]
        cases skipWs r3 with
        | nil => rfl
        | cons b bs2 =>
          dsimp only
          by_cases h1 : b = 0x2C
          · simp only [h1, if_true]
            cases parseObjectTail f f32 (skipWs bs2) <;> rfl
          · simp only [if_neg h1]
    · rename_i hno
      split
      · rename_i bs hbs; exact absurd hbs (hno bs)
      · rfl

theorem object_why {f d N : Nat} {f32 : Bool} {spec : Option (Bytes × Value × Bytes)}
    (h : IterWhy m V N d spec) :
    LoopWhy (fun x : Bytes × Value => x.2.height) m V N d (objectStep f f32 spec) := by
  rcases h with rfl | h | ⟨key, v, r2, rfl, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · rcases h with h | ⟨h1, h2⟩
    · refine Or.inl ?_
      simp only [objectStep]
      split
      · rfl
      · rename_i b r hr
        rw [if_neg (h b r hr).1, if_neg (h b r hr).2]
    · cases ht : objectStep f f32 (some (key, v, r2)) with
      | none => exact Or.inl rfl
      | some r =>
        obtain ⟨ws, r3⟩ := r
        refine Or.inr (Or.inr ⟨ws, r3, rfl, (key, v), ?_, h1, h2⟩)
        simp only [objectStep] at ht
        split at ht
        · cases ht
        · split at ht
          · cases hp : parseObjectTail f f32 (skipWs ‹Bytes›) with
            | none => rw [hp] at ht; cases ht
            | some w => rw [hp] at ht; cases ht; simp
          · split at ht
            · cases ht; simp
            · cases ht

theorem object_loop0 (hd : depth < 18446744073709551616) (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (hIH : ∀ L' < e - k0, ValueClaim L') :
    Loop0OK (fun x : Bytes × Value => x.2.height) ObjL 7 Gen.tg3json__parse_object_loop0 (fun f s => parseObjectTail f f32 s) depth m0 pp pb sp
      ob inp V0 k0 e oo := by
  intro f
  induction f with
  | zero => intro lc m V k own xs iv cap H h1 h2 h3 h4 h5 h6; omega
  | succ f ih =>
    intro lc m V k own xs iv cap H hk0 hke hnk herr hs0 hf
    have hlt := evPtrLt (H.run.evCur (rr := false) H.l0) (H.run.evEnd (rr := false) S H.l0)
    rw [obL0_eq]
    by_cases hk : k < e
    rotate_left
    · exact ⟨lc, m, V, k, own, xs, iv, cap, ExS.loop_brk (ExS.ite (bc := false) (gcond' hlt hk)
        (truthy_boolVal false) ExS.brk), H,
        Or.inl ⟨hs0, Or.inl (by rw [slice_nil (by omega)]; exact objectTail_nil _ _)⟩⟩
    have hsl := slice_len (inp := inp) (k := k) S.he
    have hbrk : ∀ {s'}, ExS Gen.prog ⟨lc, m, false⟩ obL0Body .brk s' → ExS Gen.prog ⟨lc, m, false⟩
        (.loop (.ite (.bin .lt none psCUR psEND) obL0Body .brk) .skip) .normal s' := fun h =>
      ExS.loop_brk (ExS.ite (bc := true) (gcond hlt hk) (truthy_boolVal true) h)
    obtain ⟨o, l1, m1, V1, own1, iv1, cap1, x1, H1, e1, z1, ho⟩ := grow_step (by decide) S
      (by have := S.he; omega) (ObjL.lmove xs) H
    rcases ho with ⟨rfl, hlow⟩ | ⟨rfl, hroom⟩
    · exact ⟨l1, m1, V1, k, own1, xs, iv1, cap1, hbrk (ExS.seq_brk x1), H1,
        Or.inl ⟨z1.trans hs0, Or.inr (Or.inl hlow)⟩⟩
    -- one iteration
    have hit : ObIter obL0Body depth m0 pp pb sp ob inp V0 e oo xs f f32 lc m k
        (match parseStringRaw (valueSlice inp k e) with
          | none => none
          | some (key, r1) => specAfterKey f f32 key r1) := by
      rcases H1.items with ⟨_, h, _⟩ | ⟨ab, blk, ids, rfl, i2, i3, i4, i5, i6, rfl, i8, i9⟩
      · omega
      have M1 : ObMid depth m0 pp pb sp ob inp V0 oo xs ab cap1 ids l1 m1 V1 k [] blk :=
        ⟨H1.l0, H1.l1, H1.l2, H1.l3, H1.l4, H1.lj, H1.lcap, z1.trans hs0, by simpa using H1.run, i3, i4, i9,
          i2, i5, hroom, i8, H1.hn⟩
      have y1 := exsStorePtrAt (evField (q := 0) M1.l4 M1.l7 M1.hb (by omega)) (EvE.const .null) rfl M1.hb
        (by omega)
      have M2 := M1.store S (q := 0) (bs := encodeLE 8 (ptrPack .null)) (by rw [encodeLE_length]; omega)
      have b2 := M2.hbl
      have y2 := exsStoreU64At (evField (q := 8) M2.l4 M2.l7 M2.hb (by omega)) (sbA_c64 _ 0 (by decide)) rfl
        M2.hb (by omega)
      have M3 := M2.store S (q := 8) (bs := encodeLE 8 0) (by rw [encodeLE_length]; omega)
      have b3 := M3.hbl
      have y3 := exsStorePtrAt (evField (q := 16) M3.l4 M3.l7 M3.hb (by omega)) (EvE.const .null) rfl M3.hb
        (by omega)
      have M4 := M3.store S (q := 16) (bs := encodeLE 8 (ptrPack .null)) (by rw [encodeLE_length]; omega)
      have b4 := M4.hbl
      generalize splice (splice (splice blk _ _) _ _) _ _ = blk4 at y3 M4 b4
      generalize Mem.upd (Mem.upd (Mem.upd m1 ab _) ab _) ab blk4 = m4 at y3 M4
      obtain ⟨r, m5, V5, y4, hr⟩ := key_call S M4.run hke (by simp) M4.hb (by omega) M4.l0 M4.l4 M4.l7
      have pre : ∀ {o s'}, ExS Gen.prog ⟨l1.upd 13 (.int IntTy.i32 r), m5, false⟩
          (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 13)) .brk .skip) obPhase2) o s' →
          ExS Gen.prog ⟨lc, m, false⟩ obL0Body o s' := fun h =>
        ExS.seq x1 (ExS.seq y1 (ExS.seq y2 (ExS.seq y3 (ExS.seq y4 h))))
      rcases hr with ⟨rfl, hwhy, k5, R5, o5⟩ | ⟨rfl, dec, rest, p, kids, hsp, R5, e5, hs, hkf, o5, hp, hdl, hb5⟩
      · have M5 := (M4.mem R5 ((o5 ab (by simp)).trans M4.hb) rfl rfl fun x hx => o5 x (by simp [hx])).loc
          (i := 13) (v := .int IntTy.i32 0) (by simp)
        have hw : IterWhy m5 V0 inp.length depth (match parseStringRaw (valueSlice inp k e) with
            | none => none
            | some (key, r1) => specAfterKey f f32 key r1) := by
          rcases hwhy with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr (Or.inl h)
        exact M5.brk hw (pre (ExS.seq_brk (ExS.ite (bc := true) (evLnotI32 (r := 0) (by simp) (Or.inl rfl))
          (truthy_boolVal true) ExS.brk)))
      have hab : ab ∉ ids := (List.nodup_cons.mp i8).1
      have eA : (splice blk4 (24 * xs.length) (encodeLE 8 p)).length = blk4.length :=
        splice_length _ _ _ (by rw [encodeLE_length]; omega)
      have M5 := (M4.mem (ex1 := kids) (by simpa using R5) hb5
        ((splice_length _ _ _ (by rw [encodeLE_length]; omega)).trans eA)
        ((take_splice (by omega) (by omega)).trans (take_splice (Nat.le_refl _) (by omega)))
        fun x hx => o5 x (by simp [hx]) (by rintro rfl; exact hab hx)).loc
          (i := 13) (v := .int IntTy.i32 1) (by simp)
      have hlt1 := parseStringRaw_rest_lt hsp
      obtain ⟨hs1, hk1, hk1e⟩ := rest_pos (s := []) S.he hke (parseStringRaw_isSuffix hsp) hlt1
      have hl1 := slice_len (inp := inp) (k := e - rest.length) S.he
      have P := ob_phase2 (f := f) hd S hIH (by omega) hk1e M5 (p := p) (key := dec) (by omega)
        (e5.trans (e1.trans herr)) (by omega)
        (by
          have : ab :: (ids ++ kids) = (ab :: ids) ++ kids := by simp
          rw [this]
          refine List.nodup_append.mpr ⟨i8, StrRepAt_ids_nodup hs, ?_⟩
          rintro x hx y hy rfl
          have := M4.run.olive x (by simpa using hx)
          rw [hkf x hy] at this; simp at this)
        hs ((Fld.splice_same (by omega) hp).splice_other (by rw [encodeLE_length]; omega) (by omega))
        (Fld.splice_same (by omega) hdl)
      rw [hs1] at P
      refine P.pre (fun h _ => pre (ExS.seq (ExS.ite (bc := false) (evLnotI32 (r := 1) (by simp)
        (Or.inr rfl)) (truthy_boolVal false) ExS.skip) h)) ?_ (by omega)
      rw [hsp]
    obtain ⟨o, l5, m5, V5, k5, own5, xs5, iv5, cap5, x5, H5, hout⟩ := hit
    rcases hout with ⟨rfl, h, hw⟩ | ⟨key, v, r2, hspec, rfl, herr5, hcase⟩
    · refine ⟨l5, m5, V5, k5, own5, xs5, iv5, cap5, hbrk x5, H5, Or.inl ⟨h, ?_⟩⟩
      show LoopWhy _ _ _ _ _ (parseObjectTail (f+1) f32 _)
      rw [objectTail_step]; exact object_why hw
    rcases hcase with ⟨rfl, hsv, r, hr, hk5⟩ | ⟨rfl, hsv, hk5, hk5e, r, hr, hsl5⟩
    · refine ⟨l5, m5, V5, k5, own5, _, iv5, cap5, hbrk x5, H5, Or.inr ⟨hsv, herr5, by simp, [(key, v)], r,
        ?_, rfl, hk5⟩⟩
      show parseObjectTail (f+1) f32 _ = _
      rw [objectTail_step, hspec]
      simp only [objectStep, hr]; rfl
    · obtain ⟨l6, m6, V6, k6, own6, xs6, iv6, cap6, x6, H6, hout⟩ := ih l5 m5 V5 k5 _ _ _ _ H5 (by omega)
        hk5e (by simp; omega) herr5 hsv (by rw [slice_len S.he]; omega)
      rw [obL0_eq] at x6
      refine ⟨l6, m6, V6, k6, own6, xs6, iv6, cap6, ExS.loop_next (ExS.ite (bc := true) (gcond hlt hk)
        (truthy_boolVal true) x5) (Or.inr rfl) ExS.skip x6, H6, ?_⟩
      have hrec := objectTail_step f f32 (valueSlice inp k e)
      rw [hspec] at hrec
      simp only [objectStep, hr, if_true] at hrec
      rw [← hsl5] at hrec
      rcases hout with ⟨h, hw⟩ | ⟨h1, h2, h3, ws, rest', h4, h5, h6⟩
      · refine Or.inl ⟨h, ?_⟩
        show LoopWhy _ _ _ _ _ (parseObjectTail (f+1) f32 _)
        rw [hrec]
        rcases hw with hw | hw | ⟨ws, r', hw, w, hm, h1, h2⟩
        · exact Or.inl (by rw [show parseObjectTail f f32 (valueSlice inp k5 e) = none from hw]; rfl)
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr ⟨(key, v) :: ws, r', by
            rw [show parseObjectTail f f32 (valueSlice inp k5 e) = _ from hw]; rfl, w, by simp [hm], h1, h2⟩)
      · refine Or.inr ⟨h1, h2, h3, (key, v) :: ws, rest', ?_, by rw [h5]; simp, h6⟩
        show parseObjectTail (f+1) f32 _ = _
        rw [hrec, show parseObjectTail f f32 (valueSlice inp k5 e) = _ from h4]; rfl

end

end

/-- **`tg3json__parse_object`** at remaining length `L`, given the value claim
    for shorter inputs. -/
theorem object_claim (L : Nat) (hIH : ∀ L' < L, ValueClaim L') : ObjectClaim L := by
  intro lc m pp pb sp ob inp V k0 e oo f32 fuel depth hL T hd hk hb h0 h1 h2 h3 hf
  have S := T.stat
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hf' : 3 * (valueSlice inp (k0+1) e).length + 3 ≤ f + 1 := hf
  unfold ObjectBodyPost
  rw [tc_object_eq]
  refine container_correct (L := ObjL) (j := 7) (depth := depth) (by decide) (by decide) (by decide)
    Value.object (ht := fun x => x.2.height) (fun _ _ h => height_object h) S hk
    (tail := fun f s => parseObjectTail f f32 s) (f := f) ?_ ?_ (by omega) ?_ ?_ ?_
    (object_loop0 hd S (by rw [hL]; exact hIH)) (object_loop1 S) h0 h1 h2 h3
  · intro c r hs
    have hs' : skipWs (afterOpen inp k0 e) = c :: r := hs
    rw [parseObject.eq_def]; simp only [hs']
    by_cases hc : c = 0x7D
    · subst hc; rfl
    · rw [if_neg hc, if_neg (fun h => hc (UInt8.toNat_inj.mp (by rw [h]; rfl)))]
  · intro hs
    have hs' : skipWs (afterOpen inp k0 e) = [] := hs
    rw [parseObject.eq_def]; simp only [hs']
  · exact objectTail_nil f f32
  · intro m blk h1 h2 h3 h4 h5
    exact ValAt.object_nil h1 S.obM h2 h3 h4 h5
  · intro xs m m' blk ablk ab ids hne a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    obtain ⟨k, v, vs, rfl⟩ : ∃ k v vs, xs = (k, v) :: vs := by
      cases xs with
      | nil => exact absurd rfl hne
      | cons w vs => exact ⟨w.1, w.2, vs, rfl⟩
    exact ValAt.object_cons a1 S.obM a2 a3 a4 a5 a6 ⟨ablk, (a14 ab (by simp)).trans a7, a8⟩ a9 a10
      (ObjListAt.congr a11 (a14 ab (by simp)) fun x hx => a14 x (by simp [hx])) a12 a13

end GlTF.C.Proofs
