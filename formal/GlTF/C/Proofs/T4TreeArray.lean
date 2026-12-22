/-
  T4 JSON tree parser: `tg3json__parse_array` (107).
-/
import GlTF.C.Proofs.T4TreeContainer
import GlTF.C.Proofs.T4TreeSuffix

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Items of an array under construction. -/
def ArrL (vs : List Value) (m : Mem) (b : Nat) (ids : List Nat) : Prop := ValListAt m b 0 vs ids

theorem ArrL.lmove (vs : List Value) : LMove (ArrL vs) vs.length := by
  refine ⟨fun h m b => ?_, ?_⟩
  · rw [List.eq_nil_of_length_eq_zero h]; exact ValListAt.nil
  · intro m m' b b' blk blk' N ids h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ValListAt.move h1 h2 h3 h4 h5 h9 (by omega) h7 h8

/-! ### Clean-up loop -/

def arItem : Expr := .index (.var 4) (.var 6) 24
def arL1Body : Stmt := .ite (.bin .gt (some ⟨64, false⟩) (.var 6) tcZ64)
  (.seq (.set 6 (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
    (.const (.int ⟨64, false⟩ 1))))) (.call none 110 [arItem])) .brk

theorem arL1_eq : Gen.tg3json__parse_array_loop1 = .loop arL1Body .skip := rfl

section
variable {depth : Nat} {m0 m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V0 V V1 : PV}
  {k0 e oo k k1 : Nat} {f32 : Bool} {own own1 : List Nat} {lc : Locals} {xs : List Value}
  {iv : Val} {cap : Nat}

/-- `&items[n]`. -/
theorem evItem {j ab n : Nat} {blk : Block} (h4 : lc 4 = some (.ptr ab 0))
    (hj : lc j = some (.int IntTy.u64 n)) (hm : m ab = some blk) (hl : 24 * n ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 4) (.var j) 24) (.ptr ab (24 * n)) := by
  refine EvE.index (EvE.var h4) (EvE.var hj) ?_
  have e : 0 + n * 24 = 24 * n := by omega
  simp [IntTy.u64, ptrAddN, hm, Nat.mul_comm n 24, hl]

/-- After `value_free` on a cell of an owned block. -/
theorem RunAt.freed (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) {b q : Nat} {ids : List Nat}
    (hb : b ∈ own) (hids : ∀ x ∈ ids, x ∈ own ∧ x ≠ b) (F : VFreePost m m1 b q ids)
    (h1 : ∀ x ∈ own1, x ∈ own ∧ x ∉ ids) (h2 : ∀ x ∈ own, x ∉ ids → x ∈ own1) :
    RunAt m0 m1 pp pb sp ob inp V0 V k own1 := by
  obtain ⟨hv, ⟨blk0, blk', hm0, hm1, _⟩, her, hke, hmt, hAI⟩ := F
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  have hsame : ∀ x, (m0 x).isSome → m1 x = m x := by
    intro x hs
    refine hke x (by rintro rfl; rw [(R.fresh _ hb).2] at hs; simp at hs) fun h => ?_
    rw [(R.fresh _ (hids x h).1).2] at hs; simp at hs
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.live
  refine R.step ⟨(hsame _ s1).trans a1, a2, (hsame _ s2).trans a3, a4, a5, a6, a7, a8, a9.congr (hAI a9.1) hmt⟩ R.eok
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ R.bz (fun _ => rfl) R.cur R.hk (by rw [hsame _ s3]; exact R.spx)
    (fun x _ _ _ hs => hsame x hs) (fun x hx => R.fresh x (h1 x hx).1) ?_ ?_
  · intro x hx hxM hxo
    by_cases hi : x ∈ ids
    · exact her x hi
    · have hno : x ∉ own := fun h => hxo (h2 x h hi)
      rw [hke x (by rintro rfl; exact hno hb) hi]; exact R.nn x hx hxM hno
  · intro x hx
    by_cases hxb : x = b
    · subst hxb; simp [hm1]
    · rw [hke x hxb (h1 x hx).2]; exact R.olive x (h1 x hx).1

theorem array_loop1 (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) :
    Loop1OK ArrL 6 Gen.tg3json__parse_array_loop1 depth m0 pp pb sp ob inp V0 oo := by
  suffices h : ∀ (n : Nat) (lc : Locals) (m : Mem) (V : PV) (k : Nat) (own : List Nat)
      (xs : List Value) (iv : Val) (cap : Nat), xs.length = n →
      LoopSt ArrL 6 depth m0 pp pb sp ob inp V0 oo lc m V k own xs iv cap →
      ∃ lc' m' own', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_array_loop1 .normal ⟨lc', m', false⟩ ∧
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
    · rw [arL1_eq]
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
    obtain ⟨ys, v, rfl⟩ : ∃ ys v, xs = ys ++ [v] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hyl : ys.length = n := by simp at hn; exact hn
    obtain ⟨i1, i2, rfl, hys, hv⟩ := ValListAt.unsnoc h9
    simp only [Nat.zero_add] at hv
    have hdec : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 6)) (.const (.int ⟨64, false⟩ 1)))) (.int IntTy.u64 ys.length) := by
      have := aevSubU64 (aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) H.lj) (by omega))
        (EvE.const (.int IntTy.u64 1)) (by omega) (by decide) (by omega)
      have := aevCastU64 this (by omega)
      have e : (ys ++ [v]).length - 1 = ys.length := by rw [List.length_append]; rfl
      rw [e] at this; exact this
    let l1 := lc.upd 6 (.int IntTy.u64 ys.length)
    have hs1 : ExS Gen.prog ⟨lc, m, false⟩ (.set 6 _) .normal ⟨l1, m, false⟩ := ExS.set hdec
    have hlen : (ys ++ [v]).length = ys.length + 1 := by simp
    have hit : EvE Gen.prog ⟨l1, m, false⟩ arItem (.ptr ab (24 * ys.length)) :=
      evItem (by simpa [l1, Locals.upd] using H.l4) (by simp [l1]) h3 (by omega)
    obtain ⟨hM, hd⟩ := H.run.fresh ab (by simp)
    obtain ⟨m2, hc, hF⟩ := value_free_call l1 m ab (24 * ys.length) v i2 arItem hit hM hv
    have hnd := h8
    simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    obtain ⟨⟨hab1, hab2⟩, hnd1, hnd2, hdj⟩ := hnd
    have hR := H.run.freed S (own1 := ab :: i1) (by simp) (fun x hx => ⟨by simp [hx], by
      rintro rfl; exact hab2 hx⟩) hF
      (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by simp, hab2⟩
        · exact ⟨by simp [hx], fun h => hdj x hx x h rfl⟩)
      (by
        intro x hx hx2
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hx2)
    obtain ⟨_, ⟨b0, b1, hb0, hb1, hbl, _, hbt⟩, _, hke, hmt, _⟩ := hF
    rw [h3] at hb0; cases hb0
    have hys2 : ValListAt m2 ab 0 ys i1 := by
      refine ValListAt.move h3 hb1 hbt (by omega) hM hys (by omega) hab1 fun x hx => ?_
      exact hke x (by rintro rfl; exact hab1 hx) fun h => hdj x hx x h rfl
    obtain ⟨l2, m3, own3, hx3, e0, e4, hmt3, R3, hown⟩ := ih l1 m2 V k (ab :: i1) ys (.ptr ab 0) cap hyl
      ⟨H.l0, H.l1, H.l2, H.l3, H.l4, by simp [l1], H.lcap, hR, Or.inr ⟨ab, b1, i1, rfl, h2, hb1,
        by omega, h5, by omega, rfl, List.nodup_cons.mpr ⟨hab1, hnd1⟩, hys2⟩, by have := H.hn; omega⟩
    refine ⟨l2, m3, own3, ?_, e0, e4, hmt3.trans hmt, R3, hown⟩
    rw [arL1_eq] at hx3 ⊢
    exact ExS.loop_next (ExS.ite (bc := true) (gcond hgt (by omega)) (truthy_boolVal true)
      (ExS.seq hs1 hc)) (Or.inl rfl) ExS.skip hx3

/-! ### Main loop -/

def arTail (K : Nat) (sv : Nat) (d : Nat) : Stmt :=
  .seq (tsSkip d) (.seq (tsStoreCur d)
  (.seq (.ite (.bin .ge none psCUR psEND) .brk .skip)
  (.seq (.ite (.bin .eq (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ 44)))
    (.seq tsAdv (.seq (tsSkip d) (.seq (tsStoreCur d) .cont))) .skip)
  (.seq (.ite (.bin .eq (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ K)))
    (.seq tsAdv (.seq (.set sv (.const (.int ⟨32, true⟩ 1))) .brk)) .skip) .brk))))

def tcInc (j : Nat) : Stmt := .set j (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
  (.cast ⟨64, false⟩ (.var j)) (.const (.int ⟨64, false⟩ 1))))

def arL0Body : Stmt :=
  .seq (tcGrow 6) (.seq (.call none 102 [arItem])
  (.seq (.call (some 12) 109 [.var 0, .bin .add (some ⟨64, false⟩) (.var 1) tcOne64, arItem, .var 3])
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 12)) (.seq (.call none 110 [arItem]) .brk) .skip)
  (.seq (tcInc 6) (arTail 93 13 11)))))

theorem arL0_eq : Gen.tg3json__parse_array_loop0 =
    .loop (.ite (.bin .lt none psCUR psEND) arL0Body .brk) .skip := rfl

/-- The separator code after an element: skip white space, then `,` continues
    at the next element, the closing byte succeeds, anything else stops. -/
theorem sep_step {K sv d : Nat} (hK : K < 128) (hK44 : K ≠ 44) (hd : d ≠ 0)
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) (hke : k ≤ e) (h0 : lc 0 = some (.ptr pp 0)) :
    ∃ o lc' m' V' k', ExS Gen.prog ⟨lc, m, false⟩ (arTail K sv d) o ⟨lc', m', false⟩ ∧
      RunAt m0 m' pp pb sp ob inp V0 V' k' own ∧ V'.err = V.err ∧ (∀ x, x ≠ pp → m' x = m x) ∧
      (∀ i, i ≠ d → i ≠ sv → lc' i = lc i) ∧
      ((o = .brk ∧ (sv ≠ d → lc' sv = lc sv) ∧ (∀ b r, skipWs (valueSlice inp k e) = b :: r →
          b ≠ 44 ∧ b ≠ UInt8.ofNat K)) ∨
       (o = .brk ∧ lc' sv = some (.int IntTy.i32 1) ∧ ∃ r, skipWs (valueSlice inp k e) = UInt8.ofNat K :: r ∧
          k' = e - r.length) ∨
       (o = .cont ∧ (sv ≠ d → lc' sv = lc sv) ∧ k < k' ∧ k' ≤ e ∧
          ∃ r, skipWs (valueSlice inp k e) = 44 :: r ∧ valueSlice inp k' e = skipWs r)) := by
  obtain ⟨v, m1, V1, x1, x2, R1, e1, o1⟩ := R.skip hd S hke h0
  obtain ⟨hw1, hw2, hw3⟩ := wsPos_spec (inp := inp) (k := k) S.he hke
  generalize wsPos inp k e = q at R1 hw1 hw2 hw3
  let l1 := lc.upd d v
  have u1 : ∀ i, i ≠ d → l1 i = lc i := fun i hi => by simp [l1, Locals.upd, hi]
  have w0 : l1 0 = some (.ptr pp 0) := (u1 0 (Ne.symm hd)).trans h0
  have hge := evPtrGe (R1.evCur (rr := false) w0) (R1.evEnd (rr := false) S w0)
  by_cases hqe : q ≥ e
  · exact ⟨_, l1, m1, V1, q, ExS.seq x1 (ExS.seq x2 (ExS.seq_brk (ExS.ite (bc := true) (gcond hge hqe)
      (truthy_boolVal true) ExS.brk))), R1, e1, o1, fun i h _ => u1 i h, Or.inl ⟨rfl, u1 sv, fun b r h => by
        rw [← hw1, slice_nil hqe] at h; cases h⟩⟩
  have hqe : q < e := by omega
  have gge : ExS Gen.prog ⟨l1, m1, false⟩ (.ite (.bin .ge none psCUR psEND) .brk .skip) .normal
      ⟨l1, m1, false⟩ :=
    ExS.ite (bc := false) (gcond' hge (by omega)) (truthy_boolVal false) ExS.skip
  obtain ⟨c, hc, hsl⟩ := slice_cons (inp := inp) hqe S.he
  have h44 := (R1.evEq (K := 44) (by decide) hc w0).1
  have hKe := (R1.evEq (K := K) hK hc w0).1
  by_cases hc44 : c.toNat = 44
  · obtain ⟨m2, V2, x3, R2, e2, o2⟩ := R1.adv S hqe w0
    obtain ⟨v3, m3, V3, x4, x5, R3, e3, o3⟩ := R2.skip hd S hqe w0
    obtain ⟨hy1, hy2, hy3⟩ := wsPos_spec (inp := inp) (k := q+1) S.he hqe
    have hcc : c = 44 := UInt8.toNat_inj.mp (by rw [hc44]; rfl)
    refine ⟨_, l1.upd d v3, m3, V3, _, ExS.seq x1 (ExS.seq x2 (ExS.seq gge (ExS.seq_cont
      (ExS.ite (bc := true) (gcond h44 hc44) (truthy_boolVal true) (ExS.seq x3 (ExS.seq x4
        (ExS.seq x5 ExS.cont))))))), R3, e3.trans (e2.trans e1), fun x hx => by
        rw [o3 x hx, o2 x hx, o1 x hx], fun i h _ => by simp [Locals.upd, h, u1 i h],
      Or.inr (Or.inr ⟨rfl, fun h => by simp [Locals.upd, h, u1 _ h], by omega, hy3, _,
        by rw [← hw1, hsl, hcc], hy1⟩)⟩
  have g44 : ExS Gen.prog ⟨l1, m1, false⟩ (.ite (.bin .eq (some ⟨32, true⟩) tsByte
      (.const (.int ⟨32, true⟩ 44))) (.seq tsAdv (.seq (tsSkip d) (.seq (tsStoreCur d) .cont))) .skip)
      .normal ⟨l1, m1, false⟩ :=
    ExS.ite (bc := false) (gcond' h44 hc44) (truthy_boolVal false) ExS.skip
  by_cases hcK : c.toNat = K
  · obtain ⟨m2, V2, x3, R2, e2, o2⟩ := R1.adv S hqe w0
    have hcc : c = UInt8.ofNat K := by rw [← hcK]; simp
    refine ⟨_, l1.upd sv (.int IntTy.i32 1), m2, V2, q+1, ExS.seq x1 (ExS.seq x2 (ExS.seq gge
      (ExS.seq g44 (ExS.seq_brk (ExS.ite (bc := true) (gcond hKe hcK) (truthy_boolVal true)
        (ExS.seq x3 (ExS.seq (ExS.set (EvE.const _)) ExS.brk))))))), R2, e2.trans e1, fun x hx => by
        rw [o2 x hx, o1 x hx], fun i h h' => by simp [Locals.upd, h', u1 i h],
      Or.inr (Or.inl ⟨rfl, by simp, valueSlice inp (q+1) e, by rw [← hw1, hsl, hcc],
        by rw [slice_len S.he]; omega⟩)⟩
  · exact ⟨_, l1, m1, V1, q, ExS.seq x1 (ExS.seq x2 (ExS.seq gge (ExS.seq g44 (ExS.seq
      (ExS.ite (bc := false) (gcond' hKe hcK) (truthy_boolVal false) ExS.skip) ExS.brk)))), R1, e1, o1,
      fun i h _ => u1 i h, Or.inl ⟨rfl, u1 sv, fun b r h => by
        rw [← hw1, hsl] at h; cases h
        exact ⟨fun h => hc44 (by rw [h]; rfl), fun h => hcK (by rw [h]; simp; omega)⟩⟩⟩

theorem inc_step {j n : Nat} (hj : lc j = some (.int IntTy.u64 n)) (hn : n < 4294967296) :
    ExS Gen.prog ⟨lc, m, false⟩ (tcInc j) .normal ⟨lc.upd j (.int IntTy.u64 (n+1)), m, false⟩ :=
  ExS.set (aevCastU64 (aevAddU64 (aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) hj) (by omega))
    (EvE.const (.int IntTy.u64 1)) (by omega) (by decide) (by omega)) (by omega))

/-- `tg3json__init_value` on a cell of an owned block. -/
theorem init_cell {b q : Nat} {blk : Block} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.ptr b q)) (hm : m b = some blk) (hq : q + 24 ≤ blk.length)
    (hM : b ≠ allocMetaBlockId) :
    ∃ blk' : Block, ExS Gen.prog ⟨lc, m, false⟩ (.call none 102 [a]) .normal ⟨lc, m.upd b blk', false⟩ ∧
      blk'.length = blk.length ∧ blk'.take q = blk.take q ∧
      ValAt (m.upd b blk') b q .null [] := by
  obtain ⟨l', hx, _⟩ := init_value_correct (frameLocals [0] [.ptr b q]) m b q blk rfl hm hq hM
  have hc := ExS.call (f := 102) (fn := Gen.tg3json__init_value) (EvArgs.cons ha EvArgs.nil) rfl rfl hx
    (Or.inl rfl)
  have hv := init_value_ValAt_null hm hq hM
  have e1 : (splice blk q (encodeLE 4 0)).length = blk.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have e2 : (splice (splice blk q (encodeLE 4 0)) (q+8) (encodeLE 8 0)).length = blk.length := by
    rw [← e1]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
  refine ⟨_, hc, ?_, ?_, hv⟩
  · rw [← e2]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
  · rw [take_splice (by omega) (by omega), take_splice (by omega) (by omega),
      take_splice (by omega) (by omega)]

/-- Position reached by a sub-parser. -/
theorem rest_pos {s rest : Bytes} (he : e ≤ inp.length) (hke : k ≤ e)
    (hs : rest <:+ valueSlice inp k e) (hlt : rest.length < (valueSlice inp k e).length) :
    valueSlice inp (e - rest.length) e = rest ∧ k < e - rest.length ∧ e - rest.length ≤ e := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨h1, h2, h3⟩ := slice_suffix he hke hp.symm
  rw [slice_len he] at hlt
  exact ⟨h1, by omega, by omega⟩

theorem evDepth {d : Nat} (h1 : lc 1 = some (.int IntTy.u64 d)) (hd : d < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .add (some ⟨64, false⟩) (.var 1) tcOne64)
      (.int IntTy.u64 ((d + 1) % 18446744073709551616)) :=
  EvE.bin (EvE.var h1) (sbA_c64 _ 1 (by decide)) (evalBin_add_u64' d 1 hd (by decide))

/-- The recursive call `ok = tg3json__parse_value(parser, depth + 1, cell, f64)`. -/
theorem value_call {L fuel q dd : Nat} {b : Nat} {a : Expr} (hV : ValueClaim L) (hL : e - k = L)
    (T : TreeCtx m pp pb sp b inp V k e q f32)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.int IntTy.u64 depth))
    (h3 : lc 3 = some (.ptr sp 0)) (hd : depth < 18446744073709551616)
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.ptr b q))
    (hf : 3 * (valueSlice inp k e).length + 1 ≤ fuel) :
    (∃ m' V', ExS Gen.prog ⟨lc, m, false⟩ (.call (some dd) 109
        [.var 0, .bin .add (some ⟨64, false⟩) (.var 1) tcOne64, a, .var 3]) .normal
        ⟨lc.upd dd (.int IntTy.i32 0), m', false⟩ ∧ TreeFailFrame m m' pp pb sp b inp V V' ∧
      Refused m' V inp.length (depth + 1) (parseValue fuel f32 (valueSlice inp k e))) ∨
    (∃ m' V' v rest ids, parseValue fuel f32 (valueSlice inp k e) = some (v, rest) ∧
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some dd) 109
        [.var 0, .bin .add (some ⟨64, false⟩) (.var 1) tcOne64, a, .var 3]) .normal
        ⟨lc.upd dd (.int IntTy.i32 1), m', false⟩ ∧ TreeOutFrame m m' pp pb sp b inp V V' q v ids ∧
      CurAt V' pb (e - rest.length)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      [.var 0, .bin .add (some ⟨64, false⟩) (.var 1) tcOne64, a, .var 3]
      [.ptr pp 0, .int IntTy.u64 ((depth + 1) % 18446744073709551616), .ptr b q, .ptr sp 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (evDepth h1 hd) (EvArgs.cons ha
      (EvArgs.cons (EvE.var h3) EvArgs.nil)))
  rcases hV (frameLocals [0, 1, 2, 3] [.ptr pp 0, .int IntTy.u64 ((depth + 1) % 18446744073709551616),
      .ptr b q, .ptr sp 0]) m pp pb sp b inp V k e q f32 fuel _ hL T (Nat.mod_lt _ (by decide))
      rfl rfl rfl rfl hf with
    ⟨l', m', V', hx, hF, hw⟩ | ⟨l', m', V', v, rest, ids, hp, hx, hF, hc⟩
  · refine Or.inl ⟨m', V', ExS.call_dst (fn := Gen.tg3json__parse_value) hargs rfl rfl hx, hF, ?_⟩
    rcases hw with h | h | ⟨v, r, h, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have := Nat.mod_le (depth + 1) 18446744073709551616
      exact Or.inr (Or.inr ⟨v, r, h, h1, by omega⟩)
  · exact Or.inr ⟨m', V', v, rest, ids, hp,
      ExS.call_dst (fn := Gen.tg3json__parse_value) hargs rfl rfl hx, hF, hc⟩

theorem evLnotI32 {i r : Nat} (h : lc i = some (.int IntTy.i32 r)) (hr : r = 0 ∨ r = 1) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot ⟨32, true⟩ (.var i)) (boolVal (decide (r = 0))) := by
  rcases hr with rfl | rfl <;> exact EvE.un (EvE.var h) (by rfl)

theorem arrayTail_nil (f : Nat) (f32 : Bool) : parseArrayTail f f32 [] = none := by
  cases f with
  | zero => rfl
  | succ f =>
    rw [parseArrayTail.eq_def]
    cases f with
    | zero => rfl
    | succ f => simp [parseValue, skipWs]

/-- The rejected element is either in the specified array or the array is invalid. -/
theorem array_why {f d N : Nat} {f32 : Bool} {s : Bytes} (h : Refused m V N (d+1) (parseValue f f32 s)) :
    LoopWhy Value.height m V N d (parseArrayTail (f+1) f32 s) := by
  rcases h with h | h | ⟨v, rest, h, h1, h2⟩
  · exact Or.inl (by rw [parseArrayTail.eq_def]; simp only [h])
  · exact Or.inr (Or.inl h)
  · cases ht : parseArrayTail (f+1) f32 s with
    | none => exact Or.inl rfl
    | some r =>
      obtain ⟨ws, r2⟩ := r
      refine Or.inr (Or.inr ⟨ws, r2, rfl, v, ?_, h1, h2⟩)
      rw [parseArrayTail.eq_def] at ht
      simp only [h] at ht
      split at ht
      · cases ht
      · split at ht
        · split at ht
          · cases ht
          · cases ht; simp
        · split at ht
          · cases ht; simp
          · cases ht

theorem array_loop0 (hd : depth < 18446744073709551616) (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (hIH : ∀ L' < e - k0, ValueClaim L') :
    Loop0OK Value.height ArrL 6 Gen.tg3json__parse_array_loop0 (fun f s => parseArrayTail f f32 s) depth m0 pp pb sp ob
      inp V0 k0 e oo := by
  intro f
  induction f with
  | zero => intro lc m V k own xs iv cap H h1 h2 h3 h4 h5 h6; omega
  | succ f ih =>
    intro lc m V k own xs iv cap H hk0 hke hnk herr hs0 hf
    have hlt := evPtrLt (H.run.evCur (rr := false) H.l0) (H.run.evEnd (rr := false) S H.l0)
    rw [arL0_eq]
    by_cases hk : k < e
    rotate_left
    · exact ⟨lc, m, V, k, own, xs, iv, cap, ExS.loop_brk (ExS.ite (bc := false) (gcond' hlt hk)
        (truthy_boolVal false) ExS.brk), H,
        Or.inl ⟨hs0, Or.inl (by rw [slice_nil (by omega)]; exact arrayTail_nil _ _)⟩⟩
    have hsl := slice_len (inp := inp) (k := k) S.he
    have hbrk : ∀ {s'}, ExS Gen.prog ⟨lc, m, false⟩ arL0Body .brk s' → ExS Gen.prog ⟨lc, m, false⟩
        (.loop (.ite (.bin .lt none psCUR psEND) arL0Body .brk) .skip) .normal s' := fun h =>
      ExS.loop_brk (ExS.ite (bc := true) (gcond hlt hk) (truthy_boolVal true) h)
    obtain ⟨o, l1, m1, V1, own1, iv1, cap1, x1, H1, e1, z1, ho⟩ := grow_step (by decide) S
      (by have := S.he; omega) (ArrL.lmove xs) H
    rcases ho with ⟨rfl, hlow⟩ | ⟨rfl, hroom⟩
    · exact ⟨l1, m1, V1, k, own1, xs, iv1, cap1, hbrk (ExS.seq_brk x1), H1,
        Or.inl ⟨z1.trans hs0, Or.inr (Or.inl hlow)⟩⟩
    have hn32 : xs.length < 4294967296 := Nat.lt_of_le_of_lt H.hn S.hil
    rcases H1.items with ⟨_, h, _⟩ | ⟨ab, blk, ids, rfl, i2, i3, i4, i5, i6, rfl, i8, i9⟩
    · omega
    have R1 := H1.run
    obtain ⟨hM, hd0⟩ := R1.fresh ab (by simp)
    obtain ⟨hab, hnd⟩ := List.nodup_cons.mp i8
    -- init_value(&items[count])
    obtain ⟨b2, x2, bl2, bt2, hnull⟩ := init_cell (evItem H1.l4 H1.lj i3 (by omega)) i3 (by omega) hM
    generalize hm2 : m1.upd ab b2 = m2 at x2 hnull
    have i3' : m2 ab = some b2 := by subst hm2; simp
    have R2 : RunAt m0 m2 pp pb sp ob inp V0 V1 k (ab :: ids) := by
      subst hm2; exact R1.upd_own S (by simp) (by simp [i3])
    have hitems2 : ValListAt m2 ab 0 xs ids := by
      refine ValListAt.move i3 i3' bt2 (by omega) hM i9 (by omega) hab fun x hx => ?_
      subst hm2; exact Mem.upd_ne _ _ (by rintro rfl; exact hab hx)
    -- parse_value
    have T := R2.ctx S hke (b := ab) (q := 24 * xs.length) (by simp) i3' (by omega)
    rcases value_call (dd := 12) (fuel := f) (hIH (e - k) (by omega)) rfl T H1.l0 H1.l1 H1.l3 hd
        (evItem H1.l4 H1.lj i3' (by omega)) (by omega) with
      ⟨m3, V3, x3, hF, hwhy⟩ | ⟨m3, V3, v, rest, vids, hp, x3, hF, hcur⟩
    · -- the element is rejected
      obtain ⟨k3, R3, hk3⟩ := R2.failed S (by simp) hF
      have i3'' : m3 ab = some b2 := (hk3 ab (by simp) (by simp [i3'])).trans i3'
      let l3 := l1.upd 12 (.int IntTy.i32 0)
      have hnull3 : ValAt m3 ab (24 * xs.length) .null [] :=
        hnull.congr (i3''.trans i3'.symm) (by simp)
      obtain ⟨m4, x4, hV⟩ := value_free_call l3 m3 ab (24 * xs.length) .null [] arItem
        (evItem (by simpa [l3, Locals.upd] using H1.l4) (by simpa [l3, Locals.upd] using H1.lj) i3''
          (by omega)) hM hnull3
      have R4 := R3.freed S (own1 := ab :: ids) (by simp) (by simp) hV (by simp) (by simp)
      obtain ⟨_, ⟨c0, c1, hc0, hc1, hcl, _, hct⟩, _, hke4, hmt4, _⟩ := hV
      rw [i3''] at hc0; cases hc0
      refine ⟨l3, m4, V3, k3, ab :: ids, xs, .ptr ab 0, cap1, hbrk (ExS.seq x1 (ExS.seq x2 (ExS.seq x3
        (ExS.seq_brk (ExS.ite (bc := true) (evLnotI32 (r := 0) (by simp [l3]) (Or.inl rfl))
          (truthy_boolVal true) (ExS.seq x4 ExS.brk)))))),
        ⟨H1.l0, H1.l1, H1.l2, H1.l3, H1.l4, H1.lj, H1.lcap, R4, Or.inr ⟨ab, c1, ids, rfl, i2, hc1,
          by omega, i5, i6, rfl, i8, ?_⟩, H.hn⟩,
        Or.inl ⟨z1.trans hs0, array_why (hwhy.of_fixed R2.fixed hmt4)⟩⟩
      refine ValListAt.move i3' hc1 hct (by omega) hM hitems2 (by omega) hab fun x hx => ?_
      rw [hke4 x (by rintro rfl; exact hab hx) (by simp)]
      exact hk3 x (by simp [hx]) (R2.olive x (by simp [hx]))
    -- the element is accepted
    have hrl := parseValue_rest_lt hp
    obtain ⟨hs1, hk1, hk1e⟩ := rest_pos (s := []) S.he hke (parseValue_isSuffix hp) hrl
    generalize hkk : e - rest.length = k1 at hs1 hk1 hk1e hcur
    obtain ⟨R3, e3, hk3, hids⟩ := R2.out S (by simp) hF hcur (Nat.le_trans hk1e S.he)
    obtain ⟨_, _, _, _, hval, hfr, _, _, _, c0, c1, hc0, hc1, hcl, hct⟩ := hF
    rw [i3'] at hc0; cases hc0
    have hvnd := ValAt_nodup hval
    have hdj : ∀ x ∈ ab :: ids, x ∉ vids := fun x hx hv => by
      have := R2.olive x hx; rw [(hfr x hv).2] at this; simp at this
    let l3 := l1.upd 12 (.int IntTy.i32 1)
    let l4 := l3.upd 6 (.int IntTy.u64 (xs.length + 1))
    have x4 : ExS Gen.prog ⟨l3, m3, false⟩ (tcInc 6) .normal ⟨l4, m3, false⟩ :=
      inc_step (by simpa [l3, Locals.upd] using H1.lj) hn32
    have hnew : ValListAt m3 ab 0 (xs ++ [v]) (ids ++ vids) := by
      refine ValListAt.snoc ?_ (by simpa using hval)
      refine ValListAt.move i3' hc1 hct (by omega) hM hitems2 (by omega) hab fun x hx => ?_
      exact hk3 x (by simp [hx]) (by rintro rfl; exact hab hx) (R2.olive x (by simp [hx]))
    have hnd3 : (ab :: (ids ++ vids)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd, hvnd, ?_⟩⟩
      · simp only [List.mem_append, not_or]; exact ⟨hab, hdj ab (by simp)⟩
      · rintro x hx y hy rfl; exact hdj x (by simp [hx]) hy
    have hR3 : RunAt m0 m3 pp pb sp ob inp V0 V3 k1 (ab :: (ids ++ vids)) := by simpa using R3
    obtain ⟨o, l5, m5, V5, k5, x5, R5, e5, hm5, hl5, hcase⟩ := sep_step (K := 93) (sv := 13) (d := 11)
      (by decide) (by decide) (by decide) S hR3 hk1e (lc := l4) H1.l0
    have hne : ∀ x ∈ ab :: (ids ++ vids), m5 x = m3 x := fun x hx =>
      hm5 x (S.dead_ne (hR3.fresh x hx).2).1
    have H5 : LoopSt ArrL 6 depth m0 pp pb sp ob inp V0 oo l5 m5 V5 k5 (ab :: (ids ++ vids)) (xs ++ [v])
        (.ptr ab 0) cap1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, R5, Or.inr ⟨ab, c1, ids ++ vids, rfl, i2,
        (hne ab (by simp)).trans hc1, by omega, i5, by simp; omega, rfl, hnd3,
        hnew.congr (hne ab (by simp)) fun x hx => hne x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
      all_goals first
        | (rw [hl5 _ (by decide) (by decide)])
        | skip
      · exact H1.l0
      · exact H1.l1
      · exact H1.l2
      · exact H1.l3
      · exact H1.l4
      · simp [l4]
      · exact H1.lcap
      · have := S.he; simp; omega
    have hs5 : l4 13 = some (.int IntTy.i32 0) := z1.trans hs0
    have herr5 : V5.err = V0.err := e5.trans (e3.trans (e1.trans herr))
    have hpre : ∀ {o s'}, ExS Gen.prog ⟨l4, m3, false⟩ (arTail 93 13 11) o s' →
        ExS Gen.prog ⟨lc, m, false⟩ arL0Body o s' := fun h =>
      ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq (ExS.ite (bc := false) (evLnotI32 (r := 1)
        (by simp [l3]) (Or.inr rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x4 h))))
    rcases hcase with ⟨rfl, hsv, hbad⟩ | ⟨rfl, hsv, r, hr, hk5⟩ | ⟨rfl, hsv, hk5, hk5e, r, hr, hsl5⟩
    · refine ⟨l5, m5, V5, k5, _, _, _, _, hbrk (hpre x5), H5, Or.inl ⟨(hsv (by decide)).trans hs5,
        Or.inl ?_⟩⟩
      rw [hs1] at hbad
      show parseArrayTail (f+1) f32 _ = none
      rw [parseArrayTail.eq_def]; simp only [hp]
      split
      · rfl
      · rename_i b r hr
        obtain ⟨b1, b2⟩ := hbad b r hr
        rw [if_neg b1, if_neg (show b ≠ 93 from b2)]
    · refine ⟨l5, m5, V5, k5, _, _, _, _, hbrk (hpre x5), H5, Or.inr ⟨hsv, herr5, by simp, [v], r, ?_,
        rfl, hk5⟩⟩
      rw [hs1] at hr
      show parseArrayTail (f+1) f32 _ = _
      rw [parseArrayTail.eq_def]; simp only [hp, hr]; rfl
    · obtain ⟨l6, m6, V6, k6, own6, xs6, iv6, cap6, x6, H6, hout⟩ := ih l5 m5 V5 k5 _ _ _ _ H5 (by omega)
        hk5e (by simp; omega) herr5 ((hsv (by decide)).trans hs5) (by rw [slice_len S.he]; omega)
      rw [arL0_eq] at x6
      refine ⟨l6, m6, V6, k6, own6, xs6, iv6, cap6, ExS.loop_next (ExS.ite (bc := true) (gcond hlt hk)
        (truthy_boolVal true) (hpre x5)) (Or.inr rfl) ExS.skip x6, H6, ?_⟩
      have hrec : parseArrayTail (f+1) f32 (valueSlice inp k e) =
          (parseArrayTail f f32 (valueSlice inp k5 e)).map fun r => (v :: r.1, r.2) := by
        rw [hs1] at hr
        rw [parseArrayTail.eq_def]; simp only [hp, hr]
        simp only [if_true]; rw [hsl5]
        cases parseArrayTail f f32 (skipWs r) <;> rfl
      rcases hout with ⟨h, hw⟩ | ⟨h1, h2, h3, ws, rest', h4, h5, h6⟩
      · refine Or.inl ⟨h, ?_⟩
        show LoopWhy _ _ _ _ _ (parseArrayTail (f+1) f32 _)
        rw [hrec]
        rcases hw with hw | hw | ⟨ws, r', hw, w, hm, h1, h2⟩
        · exact Or.inl (by rw [show parseArrayTail f f32 (valueSlice inp k5 e) = none from hw]; rfl)
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr ⟨v :: ws, r', by
            rw [show parseArrayTail f f32 (valueSlice inp k5 e) = _ from hw]; rfl, w, by simp [hm], h1, h2⟩)
      · refine Or.inr ⟨h1, h2, h3, v :: ws, rest', ?_, by rw [h5]; simp, h6⟩
        show parseArrayTail (f+1) f32 _ = _
        rw [hrec, show parseArrayTail f f32 (valueSlice inp k5 e) = _ from h4]; rfl

end

/-- **`tg3json__parse_array`** at remaining length `L`, given the value claim
    for shorter inputs. -/
theorem array_claim (L : Nat) (hIH : ∀ L' < L, ValueClaim L') : ArrayClaim L := by
  intro lc m pp pb sp ob inp V k0 e oo f32 fuel depth hL T hd hk hb h0 h1 h2 h3 hf
  have S := T.stat
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hf' : 3 * (valueSlice inp (k0+1) e).length + 3 ≤ f + 1 := hf
  unfold ArrayBodyPost
  rw [tc_array_eq]
  refine container_correct (L := ArrL) (j := 6) (depth := depth) (by decide) (by decide) (by decide)
    Value.array (ht := Value.height) (fun _ _ h => height_array h) S hk
    (tail := fun f s => parseArrayTail f f32 s) (f := f) ?_ ?_ (by omega) ?_ ?_ ?_
    (array_loop0 hd S (by rw [hL]; exact hIH)) (array_loop1 S) h0 h1 h2 h3
  · intro c r hs
    have hs' : skipWs (afterOpen inp k0 e) = c :: r := hs
    rw [parseArray.eq_def]; simp only [hs']
    by_cases hc : c = 0x5D
    · subst hc; rfl
    · rw [if_neg hc, if_neg (fun h => hc (UInt8.toNat_inj.mp (by rw [h]; rfl)))]
  · intro hs
    have hs' : skipWs (afterOpen inp k0 e) = [] := hs
    rw [parseArray.eq_def]; simp only [hs']
  · exact arrayTail_nil f f32
  · intro m blk h1 h2 h3 h4 h5
    exact ValAt.array_nil h1 S.obM h2 h3 h4 h5
  · intro xs m m' blk ablk ab ids hne a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    obtain ⟨v, vs, rfl⟩ : ∃ v vs, xs = v :: vs := by
      cases xs with
      | nil => exact absurd rfl hne
      | cons v vs => exact ⟨v, vs, rfl⟩
    exact ValAt.array_cons a1 S.obM a2 a3 a4 a5 a6 ⟨ablk, (a14 ab (by simp)).trans a7, a8⟩ a9 a10
      (ValListAt.congr a11 (a14 ab (by simp)) fun x hx => a14 x (by simp [hx])) a12 a13

end GlTF.C.Proofs
