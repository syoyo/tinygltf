/-
  T5: array element access and object member lookup on a parsed JSON tree
  (`tg3json_array_size`, `tg3json_array_get`, `tg3json_object_get[_n]`,
  `tg3__json_get`).
-/
import GlTF.C.Proofs.T5Query
import GlTF.C.Proofs.T2Masks

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### Arrays -/

def arrItems : Value → List Value
  | .array vs => vs
  | _ => []

theorem valListAt_get {m : Mem} {vs : List Value} : ∀ {b o : Nat} {ids : List Nat} {i : Nat} {v : Value},
    ValListAt m b o vs ids → vs[i]? = some v →
    ∃ ids', ValAt m b (o + 24 * i) v ids' ∧ ∀ x ∈ ids', x ∈ ids := by
  induction vs with
  | nil => intro b o ids i v _ h; simp at h
  | cons w vs ih =>
    intro b o ids i v h hi
    cases h with
    | cons hw hrest =>
      cases i with
      | zero => simp at hi; subst hi; exact ⟨_, hw, fun x hx => List.mem_append_left _ hx⟩
      | succ i =>
        obtain ⟨ids', h', hs⟩ := ih hrest (by simpa using hi)
        exact ⟨ids', by rwa [show o + 24 * (i + 1) = o + 24 + 24 * i by omega],
          fun x hx => List.mem_append_right _ (hs x hx)⟩

/-- The count and items of an array node. -/
theorem valAt_array {m : Mem} {b o : Nat} {vs : List Value} {ids : List Nat}
    (h : ValAt m b o (.array vs) ids) :
    ∃ blk, m b = some blk ∧ o + 24 ≤ blk.length ∧ Fld blk (o + 16) vs.length ∧
      (vs ≠ [] → ∃ ab ablk ids', ab < 4294967295 ∧ m ab = some ablk ∧
        24 * vs.length ≤ ablk.length ∧ Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧
        ValListAt m ab 0 vs ids' ∧ ab ∈ ids ∧ ∀ x ∈ ids', x ∈ ids) := by
  cases h with
  | array_nil hm _ hlen _ _ h16 => exact ⟨_, hm, hlen, h16, fun h => absurd rfl h⟩
  | array_cons hm _ hlen _ hab _ _ hblk h8 h16 hl _ _ =>
    obtain ⟨ablk, ha, hlen'⟩ := hblk
    exact ⟨_, hm, hlen, h16, fun _ => ⟨_, ablk, _, hab, ha, hlen', h8, hl,
      List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩⟩

def notType (t : Nat) : Expr :=
  .bin .ne (some IntTy.u32) (.cast IntTy.u32 vfTypeE) (.cast IntTy.u32 (.const (.int IntTy.i32 t)))

theorem notType_ev {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {v : Value}
    {ids : List Nat} (h0 : lc 0 = some (.ptr b o)) (h : ValAt m b o v ids) (t : Nat) (ht : t < 7) :
    EvE Gen.prog ⟨lc, m, ro⟩ (notType t) (boolVal (valTypeCode v ≠ t)) := by
  obtain ⟨blk, hm, hlen, hf⟩ := valAt_type h
  exact EvE.bin (EvE.cast (vfree_evType h0 hm hlen hf) (vfree_cast_u32_self _ hf.2.2))
    (EvE.cast (EvE.const _) (vfree_cast_u32_i32 t (by omega)))
    (evalBin_ne_u32 _ t hf.2.2 (by omega))

/-- `!p || p->type != t` -/
theorem guard_ev {lc : Locals} {m : Mem} {ro : Bool} {p : Val} {ov : Option Value}
    (h0 : lc 0 = some p) (h : OptValAt m p ov) (t : Nat) (ht : t < 7) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.lor (.un .lnot IntTy.i32 (.var 0)) (notType t))
      (boolVal (!(ov.any fun v => valTypeCode v = t))) := by
  cases ov with
  | none =>
    rw [show p = .null from h] at h0
    exact EvE.lor_true (evLnotNull (EvE.var h0)) rfl
  | some v =>
    obtain ⟨b, o, ids, rfl, hv⟩ := h
    have := EvE.lor_false (evLnotPtr (EvE.var h0)) rfl (notType_ev (ro := ro) h0 hv t ht)
      (truthy_boolVal _)
    simpa using this

theorem array_size_exs {m : Mem} {ro : Bool} {p : Val} {ov : Option Value} (h : OptValAt m p ov) :
    ∃ l', ExS Gen.prog ⟨frameLocals [0] [p], m, ro⟩ Gen.tg3json_array_size.body
      (.ret (some (.int IntTy.u64 ((ov.map arrItems).getD []).length))) ⟨l', m, ro⟩ := by
  change ∃ l', ExS Gen.prog _ (.seq (.ite (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 5))
    (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) .skip) (.ret (some vfCountE))) _ ⟨l', m, ro⟩
  have hg := guard_ev (ro := ro) (lc := frameLocals [0] [p]) rfl h 5 (by omega)
  have hz : EvE Gen.prog ⟨frameLocals [0] [p], m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) vfree_cast_u64_i32_zero
  cases ov with
  | none => exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) hg rfl (ExS.ret hz))⟩
  | some v =>
    cases v with
    | array vs =>
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      obtain ⟨blk, hm, hlen, h16, _⟩ := valAt_array hv
      exact ⟨_, ExS.seq (ExS.ite (bc := false) hg rfl ExS.skip)
        (ExS.ret (vfree_evCount rfl hm hlen h16))⟩
    | _ => exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) hg rfl (ExS.ret hz))⟩

theorem array_size_ev {s : State} {a : Expr} {p : Val} {ov : Option Value}
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) :
    EvE Gen.prog s (.call 122 [a]) (.int IntTy.u64 ((ov.map arrItems).getD []).length) := by
  have hbod := array_size_exs (ro := true) h
  obtain ⟨s', hs⟩ := hbod
  exact EvE.call (fn := Gen.tg3json_array_size) (EvArgs.cons ha EvArgs.nil) rfl rfl hs

/-- **`tg3json_array_get`** returns element `i`, or null when there is none. -/
theorem array_get_in_ev {s : State} {a ie : Expr} {p : Val} {ov : Option Value} {i : Nat}
    (ha : EvE Gen.prog s a p) (hi : EvE Gen.prog s ie (.int IntTy.u64 i))
    (hi64 : i < 18446744073709551616) {F : Nat → Prop} (h : OptValIn F s.mem p ov) :
    ∃ r, EvE Gen.prog s (.call 123 [a, ie]) r ∧
      OptValIn F s.mem r (((ov.map arrItems).getD [])[i]?) := by
  have hbod : ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .int IntTy.u64 i], s.mem, true⟩
      Gen.tg3json_array_get.body (.ret (some r)) s' ∧
      OptValIn F s.mem r (((ov.map arrItems).getD [])[i]?) := by
    change ∃ r s', ExS Gen.prog _ (.seq (.ite (.lor (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 5))
        (.bin .ge (some IntTy.u64) (.var 1) vfCountE))
      (.ret (some (.const .null))) .skip) (.ret (some (.index vfItemsE (.var 1) 24)))) _ s' ∧ _
    generalize hlc : frameLocals [0, 1] [p, .int IntTy.u64 i] = lc
    have h0 : lc 0 = some p := by rw [← hlc]; rfl
    have h1 : lc 1 = some (.int IntTy.u64 i) := by rw [← hlc]; rfl
    have hg := guard_ev (ro := true) h0 h.at 5 (by omega)
    by_cases harr : ov.any (fun v => valTypeCode v = 5) = true
    · cases ov with
      | none => simp at harr
      | some v =>
        obtain ⟨b, o, ids, rfl, hv, _, hF⟩ := h
        cases v with
        | array vs =>
          obtain ⟨blk, hm, hlen, h16, hne⟩ := valAt_array hv
          have hge : EvE Gen.prog ⟨lc, s.mem, true⟩ (.bin .ge (some IntTy.u64) (.var 1) vfCountE)
              (boolVal (decide (i ≥ vs.length))) := by
            refine EvE.bin (EvE.var h1) (vfree_evCount h0 hm hlen h16) ?_
            simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt]
          have hc := ev_lor hg (fun _ => hge)
          by_cases hlt : i < vs.length
          · obtain ⟨ab, ablk, ids', hab, ha', hal, h8, hl, hin, hsub⟩ := hne (by
              intro h; rw [h] at hlt; simp at hlt)
            have hidx := vfree_evIndex (vfree_evItems (rr := true) h0 hm hlen h8 hab) h1 ha'
              (by omega)
            refine ⟨_, _, ExS.seq (ExS.ite (bc := false) (by
              simpa [valTypeCode, Nat.not_le.mpr hlt] using hc) rfl ExS.skip) (ExS.ret hidx), ?_⟩
            obtain ⟨ids2, h2, hs2⟩ := valListAt_get hl (List.getElem?_eq_getElem hlt)
            simp only [Option.map_some, Option.getD_some, arrItems, List.getElem?_eq_getElem hlt]
            exact ⟨ab, i * 24, ids2, rfl, by rwa [show i * 24 = 0 + 24 * i by omega],
              hF _ hin, fun x hx => hF _ (hsub _ (hs2 _ hx))⟩
          · refine ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (by
              have hge' : vs.length ≤ i := by omega
              simpa [valTypeCode, hge'] using hc) rfl (ExS.ret (EvE.const _))), ?_⟩
            simp only [Option.map_some, Option.getD_some, arrItems,
              List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
            rfl
        | _ => simp [valTypeCode] at harr
    · have harr' : ov.any (fun v => valTypeCode v = 5) = false := by simpa using harr
      refine ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (EvE.lor_true (by
        rw [harr'] at hg; exact hg) rfl) rfl (ExS.ret (EvE.const _))), ?_⟩
      have : ((ov.map arrItems).getD []) = [] := by
        cases ov with
        | none => rfl
        | some v => cases v <;> first | rfl | simp [valTypeCode] at harr'
      rw [this]; rfl
  obtain ⟨r, s', hs, hr⟩ := hbod
  exact ⟨r, EvE.call (fn := Gen.tg3json_array_get) (EvArgs.cons ha (EvArgs.cons hi EvArgs.nil))
    rfl rfl hs, hr⟩

theorem array_get_ev {s : State} {a ie : Expr} {p : Val} {ov : Option Value} {i : Nat}
    (ha : EvE Gen.prog s a p) (hi : EvE Gen.prog s ie (.int IntTy.u64 i))
    (hi64 : i < 18446744073709551616) (h : OptValAt s.mem p ov) :
    ∃ r, EvE Gen.prog s (.call 123 [a, ie]) r ∧
      OptValAt s.mem r (((ov.map arrItems).getD [])[i]?) := by
  obtain ⟨r, h1, h2⟩ := array_get_in_ev ha hi hi64 h.in
  exact ⟨r, h1, h2.at⟩

/-! ### Objects -/

/-- One entry of an object: key pointer, key length, value pointer. -/
theorem objListAt_get {m : Mem} {es : List (Bytes × Value)} :
    ∀ {b o : Nat} {ids : List Nat} {i : Nat} {k : Bytes} {v : Value} {blk : Block},
    m b = some blk → ObjListAt m b o es ids → es[i]? = some (k, v) →
    o + 24 * i + 24 ≤ blk.length ∧ Fld blk (o + 24 * i + 8) k.length ∧
    (k ≠ [] → ∃ kb, ∃ kblk : Block, kb < 4294967295 ∧ m kb = some kblk ∧ k.length + 1 ≤ kblk.length ∧
      kblk.take (k.length + 1) = k ++ [0] ∧ Fld blk (o + 24 * i) (ptrPack (.ptr kb 0))) ∧
    ∃ vptr vids, vptr < 4294967295 ∧ Fld blk (o + 24 * i + 16) (ptrPack (.ptr vptr 0)) ∧
      ValAt m vptr 0 v vids ∧ vptr ∈ ids ∧ ∀ x ∈ vids, x ∈ ids := by
  induction es with
  | nil => intro b o ids i k v blk _ _ h; simp at h
  | cons e es ih =>
    intro b o ids i k v blk hm h hi
    cases i with
    | succ i =>
      cases h with
      | cons_nil _ _ _ _ _ hrest =>
        obtain ⟨g1, g2, g3, vp, vi, g4, g5, g6, g7, g8⟩ := ih hm hrest (by simpa using hi)
        rw [show o + 24 + 24 * i = o + 24 * (i + 1) by omega] at g1 g2 g3 g5
        exact ⟨g1, g2, g3, vp, vi, g4, g5, g6, by simp [g7], fun x hx => by simp [g8 x hx]⟩
      | cons_some _ _ _ _ _ _ _ _ _ _ _ _ hrest =>
        obtain ⟨g1, g2, g3, vp, vi, g4, g5, g6, g7, g8⟩ := ih hm hrest (by simpa using hi)
        rw [show o + 24 + 24 * i = o + 24 * (i + 1) by omega] at g1 g2 g3 g5
        exact ⟨g1, g2, g3, vp, vi, g4, g5, g6, by simp [g7], fun x hx => by simp [g8 x hx]⟩
    | zero =>
      simp at hi; subst hi
      cases h with
      | cons_nil hv1 _ _ hval hblk _ =>
        obtain ⟨blk1, hm1, hl1, hk0, hk8, hv16⟩ := hblk
        rw [hm] at hm1; cases hm1
        exact ⟨by omega, by simpa using hk8, fun h => absurd rfl h, _, _, hv1,
          by simpa using hv16, hval, by simp, fun x hx => by simp [hx]⟩
      | cons_some hk1 _ _ hkm hkl hkt hblk hv1 _ _ hval hvp _ =>
        obtain ⟨blk1, hm1, hl1, hk0, hk8⟩ := hblk
        obtain ⟨blk2, hm2, hv16⟩ := hvp
        rw [hm] at hm1 hm2; cases hm1; cases hm2
        exact ⟨by omega, by simpa using hk8,
          fun _ => ⟨_, _, hk1, hkm, hkl, hkt, by simpa using hk0⟩, _, _, hv1,
          by simpa using hv16, hval, by simp, fun x hx => by simp [hx]⟩

/-- The key of an entry: null if empty, or a block that belongs to the object. -/
theorem objListAt_key {m : Mem} {es : List (Bytes × Value)} :
    ∀ {b o : Nat} {ids : List Nat} {i : Nat} {k : Bytes} {v : Value} {blk : Block},
    m b = some blk → ObjListAt m b o es ids → es[i]? = some (k, v) →
    (k = [] ∧ Fld blk (o + 24 * i) 0) ∨ ∃ kb, ∃ kblk : Block, kb < 4294967295 ∧ m kb = some kblk ∧ k.length + 1 ≤ kblk.length ∧
      kblk.take (k.length + 1) = k ++ [0] ∧ Fld blk (o + 24 * i) (ptrPack (.ptr kb 0)) ∧ kb ∈ ids := by
  induction es with
  | nil => intro b o ids i k v blk _ _ h; simp at h
  | cons e es ih =>
    intro b o ids i k v blk hm h hi
    cases i with
    | succ i =>
      rw [show o + 24 * (i + 1) = o + 24 + 24 * i by omega]
      cases h with
      | cons_nil _ _ _ _ _ hrest =>
        rcases ih hm hrest (by simpa using hi) with g | ⟨kb, kblk, g1, g2, g3, g4, g5, g6⟩
        · exact Or.inl g
        exact Or.inr ⟨kb, kblk, g1, g2, g3, g4, g5, by simp [g6]⟩
      | cons_some _ _ _ _ _ _ _ _ _ _ _ _ hrest =>
        rcases ih hm hrest (by simpa using hi) with g | ⟨kb, kblk, g1, g2, g3, g4, g5, g6⟩
        · exact Or.inl g
        exact Or.inr ⟨kb, kblk, g1, g2, g3, g4, g5, by simp [g6]⟩
    | zero =>
      simp at hi; subst hi
      cases h with
      | cons_nil _ _ _ _ hblk _ =>
        obtain ⟨blk1, hm1, hl1, hk0, _⟩ := hblk
        rw [hm] at hm1; cases hm1
        exact Or.inl ⟨rfl, by simpa using hk0⟩
      | cons_some hk1 _ _ hkm hkl hkt hblk _ _ _ _ _ _ =>
        obtain ⟨blk1, hm1, hl1, hk0, _⟩ := hblk
        rw [hm] at hm1; cases hm1
        exact Or.inr ⟨_, _, hk1, hkm, hkl, hkt, by simpa using hk0, by simp⟩

theorem valAt_object {m : Mem} {b o : Nat} {es : List (Bytes × Value)} {ids : List Nat}
    (h : ValAt m b o (.object es) ids) :
    ∃ blk, m b = some blk ∧ o + 24 ≤ blk.length ∧ Fld blk (o + 16) es.length ∧
      (es ≠ [] → ∃ ab ablk ids', ab < 4294967295 ∧ m ab = some ablk ∧
        Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt m ab 0 es ids' ∧
        ab ∈ ids ∧ ∀ x ∈ ids', x ∈ ids) := by
  cases h with
  | object_nil hm _ hlen _ _ h16 => exact ⟨_, hm, hlen, h16, fun h => absurd rfl h⟩
  | object_cons hm _ hlen _ hab _ _ hblk h8 h16 hl _ _ =>
    obtain ⟨ablk, ha, hlen'⟩ := hblk
    exact ⟨_, hm, hlen, h16, fun _ => ⟨_, ablk, _, hab, ha, h8, hl,
      List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩⟩

def objItems : Value → List (Bytes × Value)
  | .object es => es
  | _ => []

/-- **`tg3json_object_size`** -/
theorem object_size_exs {m : Mem} {ro : Bool} {p : Val} {ov : Option Value} (h : OptValAt m p ov) :
    ∃ l', ExS Gen.prog ⟨frameLocals [0] [p], m, ro⟩ Gen.tg3json_object_size.body
      (.ret (some (.int IntTy.u64 ((ov.map objItems).getD []).length))) ⟨l', m, ro⟩ := by
  change ∃ l', ExS Gen.prog _ (.seq (.ite (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 6))
    (.ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) .skip) (.ret (some vfCountE))) _ ⟨l', m, ro⟩
  have hg := guard_ev (ro := ro) (lc := frameLocals [0] [p]) rfl h 6 (by omega)
  have hz : EvE Gen.prog ⟨frameLocals [0] [p], m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) vfree_cast_u64_i32_zero
  cases ov with
  | none => exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) hg rfl (ExS.ret hz))⟩
  | some v =>
    cases v with
    | object vs =>
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      obtain ⟨blk, hm, hlen, h16, _⟩ := valAt_object hv
      exact ⟨_, ExS.seq (ExS.ite (bc := false) hg rfl ExS.skip)
        (ExS.ret (vfree_evCount rfl hm hlen h16))⟩
    | _ => exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) hg rfl (ExS.ret hz))⟩

/-- **`tg3json_object_at`** returns a pointer to entry `i`. -/
theorem object_at_ev {s : State} {a ie : Expr} {b o i : Nat} {es : List (Bytes × Value)} {ids : List Nat}
    (ha : EvE Gen.prog s a (.ptr b o)) (hi : EvE Gen.prog s ie (.int IntTy.u64 i))
    (h : ValAt s.mem b o (.object es) ids) (hlt : i < es.length) :
    ∃ ab ablk ids', EvE Gen.prog s (.call 144 [a, ie]) (.ptr ab (24 * i)) ∧ s.mem ab = some ablk ∧
      ObjListAt s.mem ab 0 es ids' ∧ ab ∈ ids ∧ ∀ x ∈ ids', x ∈ ids := by
  obtain ⟨blk, hm, hlen, h16, hne⟩ := valAt_object h
  obtain ⟨ab, ablk, ids', hab, ha', h8, hl, hin, hsub⟩ := hne (by intro e; rw [e] at hlt; simp at hlt)
  refine ⟨ab, ablk, ids', ?_, ha', hl, hin, hsub⟩
  have h0 : (frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i]) 0 = some (.ptr b o) := rfl
  have hg := guard_ev (ro := true) (ov := some (.object es)) h0 ⟨b, o, ids, rfl, h⟩ 6 (by omega)
  have hge : EvE Gen.prog ⟨frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i], s.mem, true⟩
      (.bin .ge (some IntTy.u64) (.var 1) vfCountE) (boolVal (decide (i ≥ es.length))) := by
    refine EvE.bin (EvE.var rfl) (vfree_evCount h0 hm hlen h16) ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt]
  have hc := ev_lor hg (fun _ => hge)
  obtain ⟨g1, _⟩ := objListAt_get ha' hl (List.getElem?_eq_getElem hlt)
  refine EvE.call (fn := Gen.tg3json_object_at) (s' := ⟨frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i], s.mem, true⟩)
    (EvArgs.cons ha (EvArgs.cons hi EvArgs.nil)) rfl rfl
    (ExS.seq (ExS.ite (bc := false) hc (by simp [valTypeCode, hlt, truthy_boolVal]) ExS.skip) (ExS.ret ?_))
  refine EvE.index (vfree_evItems h0 hm hlen h8 hab) (EvE.var rfl) ?_
  simp [IntTy.u64, ptrAddN, ha', show i * 24 ≤ ablk.length by omega, Nat.mul_comm]

private def ogTest : Expr :=
  .land (.bin .eq (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 4) 8)) (.var 2))
    (.bin .eq (some IntTy.i32) (.memcmp (.load .ptr (.field (.var 4) 0)) (.var 1) (.var 2))
      (.const (.int IntTy.i32 0)))
private def ogBody : Stmt :=
  .seq (.set 4 (.index vfItemsE (.var 3) 24))
    (.ite ogTest (.ret (some (.load .ptr (.field (.var 4) 16)))) .skip)
private def ogStep : Stmt :=
  .set 3 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 3))
    (.const (.int IntTy.u64 1))))
private def ogLoop : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u64) (.var 3) vfCountE) ogBody .brk) ogStep

private theorem ogTest_ev {lc : Locals} {m : Mem} {ro : Bool} {ab q kb ko : Nat}
    {ablk kblk : Block} {k key : Bytes}
    (h4 : lc 4 = some (.ptr ab q)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) (ha : m ab = some ablk)
    (hq : q + 24 ≤ ablk.length) (hk8 : Fld ablk (q + 8) k.length)
    (hkp : k ≠ [] → ∃ eb, ∃ eblk : Block, eb < 4294967295 ∧ m eb = some eblk ∧
      k.length + 1 ≤ eblk.length ∧ eblk.take (k.length + 1) = k ++ [0] ∧
      Fld ablk q (ptrPack (.ptr eb 0)))
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩ ogTest (boolVal (k == key)) := by
  have e1 : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 4) 8)) (.var 2))
      (boolVal (decide (k.length = key.length))) := by
    refine EvE.bin (evLoadFld (evFieldVar h4 ha (by omega)) ha hk8) (EvE.var h2) ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt]
  by_cases hl : k.length = key.length
  · have hkne : k ≠ [] := by
      intro h; rw [h] at hl; exact hne (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
    obtain ⟨eb, eblk, heb, hem, hel, het, he0⟩ := hkp hkne
    obtain ⟨v, hv, hvlt⟩ := memcmpAt_result_lt (oa := 0) (ob := ko) (n := key.length) hem hkb
      (by omega) hkl
    have hz := memcmpAt_zero_iff hem hkb (by omega) hkl hv
    have hek : eblk.take key.length = k := by
      have := congrArg (List.take k.length) het
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_left'] at this
      · rwa [hl] at this
      · rfl
    rw [List.drop_zero, hek, hkt] at hz
    have hp0 : EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr (.field (.var 4) 0)) (.ptr eb 0) :=
      vfree_evLoadPtrAt (evFieldVar (o := 0) h4 ha (by omega)) ha he0 heb
    have e2 := EvE.bin (EvE.memcmp hp0 (EvE.var h1) (EvE.var h2) hv) (EvE.const (.int IntTy.i32 0))
      (evalBin_eq_i32_zero v hvlt)
    have h := EvE.land_true (by simpa [hl] using e1) (truthy_boolVal true) e2 (truthy_boolVal _)
    have hb : decide (v = 0) = (k == key) := by
      rw [Bool.eq_iff_iff]; simpa using hz
    rw [hb] at h; exact h
  · have hb : (k == key) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hl (by rw [h])
    rw [hb]
    exact EvE.land_false (by simpa [hl] using e1) (truthy_boolVal false)

private theorem ogLoop_exs {m : Mem} {ro : Bool} {b o ab kb ko : Nat} {blk ablk kblk : Block}
    {es : List (Bytes × Value)} {ids : List Nat} {key : Bytes} {F : Nat → Prop}
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) (h16 : Fld blk (o + 16) es.length)
    (h8 : es ≠ [] → ab < 4294967295 ∧ m ab = some ablk ∧
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt m ab 0 es ids ∧ ∀ x ∈ ids, F x)
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∀ (n i : Nat) (lc : Locals), i + n = es.length → lc 0 = some (.ptr b o) →
      lc 1 = some (.ptr kb ko) → lc 2 = some (.int IntTy.u64 key.length) →
      lc 3 = some (.int IntTy.u64 i) →
      match (es.drop i).find? (fun e => e.1 == key) with
      | some e => ∃ r s', ExS Gen.prog ⟨lc, m, ro⟩ ogLoop (.ret (some r)) s' ∧
          OptValIn F m r (some e.2)
      | none => ∃ s', ExS Gen.prog ⟨lc, m, ro⟩ ogLoop .normal s' := by
  intro n
  induction n with
  | zero =>
    intro i lc hi h0 h1 h2 h3
    rw [List.drop_eq_nil_of_le (by omega)]
    have hc := aevLtU64 (EvE.var h3) (vfree_evCount (rr := ro) h0 hm hlen h16)
      (by have := h16.2.2; omega) h16.2.2
    exact ⟨_, ExS.loop_brk (ExS.ite (bc := false) (by
      simpa [show ¬ i < es.length by omega] using hc) rfl ExS.brk)⟩
  | succ n ih =>
    intro i lc hi h0 h1 h2 h3
    have hlt : i < es.length := by omega
    have h64 := h16.2.2
    have hc := aevLtU64 (EvE.var h3) (vfree_evCount (rr := ro) h0 hm hlen h16) (by omega) h64
    have hc' : EvE Gen.prog ⟨lc, m, ro⟩ (.bin .lt (some IntTy.u64) (.var 3) vfCountE)
        (boolVal true) := by simpa [hlt] using hc
    obtain ⟨hab, ha, hf8, hl, hF⟩ := h8 (by intro h; rw [h] at hlt; simp at hlt)
    have hget : es[i]? = some (es[i].1, es[i].2) := List.getElem?_eq_getElem hlt
    obtain ⟨hq, hk8, hkp, vptr, vids, hvp, hv16, hval, hvin, hvsub⟩ := objListAt_get ha hl hget
    simp only [Nat.zero_add] at hq hk8 hkp hv16
    have hidx : EvE Gen.prog ⟨lc, m, ro⟩ (.index vfItemsE (.var 3) 24) (.ptr ab (24 * i)) := by
      refine EvE.index (vfree_evItems h0 hm hlen hf8 hab) (EvE.var h3) ?_
      simp [IntTy.u64, ptrAddN, ha, show i * 24 ≤ ablk.length by omega, Nat.mul_comm]
    have hs := ExS.set (i := 4) hidx
    have ht := ogTest_ev (ro := ro) (lc := lc.upd 4 (.ptr ab (24 * i))) (by simp [Locals.upd])
      (by simpa [Locals.upd] using h1) (by simpa [Locals.upd] using h2) ha (by omega) hk8 hkp
      hkb hkl hkt hne hk64
    rw [List.drop_eq_getElem_cons hlt, List.find?_cons]
    cases hkeq : (es[i].1 == key) with
    | true =>
      rw [hkeq] at ht
      simp only
      refine ⟨_, _, ExS.loop_ret (ExS.ite (bc := true) hc' rfl (ExS.seq hs
        (ExS.ite (bc := true) ht rfl (ExS.ret (vfree_evLoadPtrAt
          (evFieldVar (j := 4) (q := 24 * i) (by simp [Locals.upd]) ha (by omega)) ha hv16 hvp))))),
        vptr, 0, vids, rfl, hval, hF _ hvin, fun x hx => hF _ (hvsub x hx)⟩
    | false =>
      rw [hkeq] at ht
      simp only
      have hv3 : EvE Gen.prog ⟨lc.upd 4 (.ptr ab (24 * i)), m, ro⟩ (.var 3) (.int IntTy.u64 i) :=
        EvE.var (by simpa [Locals.upd] using h3)
      have hstep := ExS.set (i := 3) (aevCastU64 (aevAddU64 (y := 1) (aevCastU64 hv3 (by omega))
        (EvE.const _) (by omega) (by decide) (by omega)) (by omega))
      have hbody := ExS.ite (bc := true) (b := .brk) hc' rfl (ExS.seq hs
        (ExS.ite (bc := false) (a := .ret (some (.load .ptr (.field (.var 4) 16)))) ht rfl ExS.skip))
      have hrec := ih (i + 1) ((lc.upd 4 (.ptr ab (24 * i))).upd 3 (.int IntTy.u64 (i + 1)))
        (by omega) (by simpa [Locals.upd] using h0) (by simpa [Locals.upd] using h1)
        (by simpa [Locals.upd] using h2) (by simp [Locals.upd])
      split at hrec
      · obtain ⟨r, s', hx, hr⟩ := hrec
        exact ⟨r, s', ExS.loop_next hbody (Or.inl rfl) hstep hx, hr⟩
      · obtain ⟨s', hx⟩ := hrec
        exact ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hx⟩

/-- **`tg3json_object_get_n`** returns the value of the first member with the
    given non-empty key, or null when the node is not an object or has no such
    member. (An empty key would reach `memcmp` with a null pointer.) -/
theorem object_get_n_in_ev {F : Nat → Prop} {s : State} {a ke ne : Expr} {p : Val} {ov : Option Value}
    {kb ko : Nat} {kblk : Block} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke (.ptr kb ko))
    (hn : EvE Gen.prog s ne (.int IntTy.u64 key.length)) (h : OptValIn F s.mem p ov)
    (hkb : s.mem kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 124 [a, ke, ne]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) := by
  have hbod : ∃ r s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [p, .ptr kb ko, .int IntTy.u64 key.length], s.mem, true⟩
      Gen.tg3json_object_get_n.body (.ret (some r)) s' ∧
      OptValIn F s.mem r (ov.bind (get? · key)) := by
    change ∃ r s', ExS Gen.prog _ (.seq (.ite (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 6))
        (.ret (some (.const .null))) .skip)
      (.seq (.seq (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) ogLoop)
        (.ret (some (.const .null))))) _ s' ∧ _
    generalize hlc : frameLocals [0, 1, 2] [p, .ptr kb ko, .int IntTy.u64 key.length] = lc
    have h0 : lc 0 = some p := by rw [← hlc]; rfl
    have h1 : lc 1 = some (.ptr kb ko) := by rw [← hlc]; rfl
    have h2 : lc 2 = some (.int IntTy.u64 key.length) := by rw [← hlc]; rfl
    have hg := guard_ev (ro := true) h0 h.at 6 (by omega)
    by_cases hobj : ov.any (fun v => valTypeCode v = 6) = true
    · cases ov with
      | none => simp at hobj
      | some v =>
        obtain ⟨b, o, ids, rfl, hv, _, hF⟩ := h
        cases v with
        | object es =>
          obtain ⟨blk, hm, hlen, h16, h8⟩ := valAt_object hv
          have g0 := ExS.ite (p := Gen.prog) (a := .ret (some (.const .null))) (b := .skip)
            (bc := false) (by simpa [valTypeCode] using hg) rfl ExS.skip
          have g1 := ExS.set (p := Gen.prog) (s := ⟨lc, s.mem, true⟩) (i := 3)
            (EvE.cast (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
          have hloop : ∃ ab ablk ids', es ≠ [] → ab < 4294967295 ∧ s.mem ab = some ablk ∧
              Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt s.mem ab 0 es ids' ∧ ∀ x ∈ ids', F x := by
            by_cases he : es = []
            · exact ⟨0, [], [], fun h => absurd he h⟩
            · obtain ⟨ab, ablk, ids', h⟩ := h8 he
              exact ⟨ab, ablk, ids', fun _ =>
                ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => hF _ (h.2.2.2.2.2 x hx)⟩⟩
          obtain ⟨ab, ablk, ids', h8'⟩ := hloop
          have hx := ogLoop_exs (ro := true) hm hlen h16 h8' hkb hkl hkt hne hk64 es.length 0
            (lc.upd 3 (.int IntTy.u64 0)) (by omega) (by simpa [Locals.upd] using h0)
            (by simpa [Locals.upd] using h1) (by simpa [Locals.upd] using h2) (by simp [Locals.upd])
          rw [List.drop_zero] at hx
          simp only [Option.bind_some, get?]
          split at hx
          · rename_i e he
            obtain ⟨r, s', hx, hr⟩ := hx
            rw [he]
            exact ⟨r, s', ExS.seq g0 (ExS.seq_ret (ExS.seq g1 hx)), hr⟩
          · rename_i he
            obtain ⟨s', hx⟩ := hx
            rw [he]
            exact ⟨_, _, ExS.seq g0 (ExS.seq (ExS.seq g1 hx) (ExS.ret (EvE.const _))), rfl⟩
        | _ => simp [valTypeCode] at hobj
    · have hobj' : ov.any (fun v => valTypeCode v = 6) = false := by simpa using hobj
      refine ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (by
        rw [hobj'] at hg; exact hg) rfl (ExS.ret (EvE.const _))), ?_⟩
      have : ov.bind (get? · key) = none := by
        cases ov with
        | none => rfl
        | some v => cases v <;> first | rfl | simp [valTypeCode] at hobj'
      rw [this]; rfl
  obtain ⟨r, s', hs, hr⟩ := hbod
  exact ⟨r, EvE.call (fn := Gen.tg3json_object_get_n)
    (EvArgs.cons ha (EvArgs.cons hk (EvArgs.cons hn EvArgs.nil))) rfl rfl hs, hr⟩

/-- **`tg3json_object_get`** and **`tg3__json_get`**: member lookup by a
    non-empty NUL-terminated key. -/
theorem object_get_in_ev {F : Nat → Prop} {s : State} {a ke : Expr} {p k : Val} {ov : Option Value} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke k) (h : OptValIn F s.mem p ov)
    (hkey : KeyAt s.mem k key) (hne : key ≠ []) (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 125 [a, ke]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) := by
  obtain ⟨kb, ko, kblk, rfl, hkb, hkt, h0key⟩ := hkey
  have hl := congrArg List.length hkt
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hl
  have hget : ∀ i, i < key.length + 1 → kblk[ko + i]? = (key ++ [0])[i]? := by
    intro i hi
    rw [← hkt, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hstr : strlenFrom kblk ko = some (ko + key.length) := by
    refine strlenFrom_eq_of kblk key.length ko ?_ ?_
    · rw [hget _ (by omega)]; simp
    · intro i hi
      rw [hget _ (by omega), List.getElem?_append_left hi]
      intro h; exact h0key (List.mem_of_getElem? h)
  have hkt' : (kblk.drop ko).take key.length = key := by
    have := congrArg (List.take key.length) hkt
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    simpa using this
  generalize hlc : frameLocals [0, 1] [p, .ptr kb ko] = lc
  have h0 : lc 0 = some p := by rw [← hlc]; rfl
  have h1 : lc 1 = some (.ptr kb ko) := by rw [← hlc]; rfl
  obtain ⟨r, hr, hrv⟩ := object_get_n_in_ev (s := ⟨lc, s.mem, true⟩) (a := .var 0) (ke := .var 1)
    (ne := .strlen (.var 1)) (EvE.var h0) (EvE.var h1)
    (EvE.strlen (EvE.var h1) (by simp [strlenAt, hkb, hstr])) h hkb (by omega) hkt' hne hk64
  have hb : ExS Gen.prog ⟨lc, s.mem, true⟩ Gen.tg3json_object_get.body (.ret (some r)) _ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip) (ExS.ret hr)
  subst hlc
  exact ⟨r, EvE.call (fn := Gen.tg3json_object_get) (EvArgs.cons ha (EvArgs.cons hk EvArgs.nil))
    rfl rfl hb, hrv⟩

/-- Mutable lookup only needs the ownership predicate on descendants.
    The root itself may be a caller-local stack cell. -/
def OptChildren (F : Nat → Prop) (m : Mem) (p : Val) : Option Value → Prop
  | none => p = .null
  | some v => ∃ b o ids, p = .ptr b o ∧ ValAt m b o v ids ∧ ∀ x ∈ ids, F x

theorem OptValIn.children {F : Nat → Prop} {m : Mem} {p : Val} {ov : Option Value}
    (h : OptValIn F m p ov) : OptChildren F m p ov := by
  cases ov with
  | none => exact h
  | some v => obtain ⟨b,o,ids,e,hv,_,hi⟩ := h; exact ⟨b,o,ids,e,hv,hi⟩

theorem OptChildren.at {F : Nat → Prop} {m : Mem} {p : Val} {ov : Option Value}
    (h : OptChildren F m p ov) : OptValAt m p ov := by
  cases ov with
  | none => exact h
  | some v => obtain ⟨b,o,ids,e,hv,_⟩ := h; exact ⟨b,o,ids,e,hv⟩

/-- The same lookup, returning a mutable pointer (`tg3json_object_get_mut_n`). -/
theorem object_get_mut_n_children_ev {F : Nat → Prop} {s : State} {a ke ne : Expr} {p : Val} {ov : Option Value}
    {kb ko : Nat} {kblk : Block} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke (.ptr kb ko))
    (hn : EvE Gen.prog s ne (.int IntTy.u64 key.length)) (h : OptChildren F s.mem p ov)
    (hkb : s.mem kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 265 [a, ke, ne]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) := by
  have hbod : ∃ r s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [p, .ptr kb ko, .int IntTy.u64 key.length], s.mem, true⟩
      Gen.tg3json_object_get_mut_n.body (.ret (some r)) s' ∧
      OptValIn F s.mem r (ov.bind (get? · key)) := by
    change ∃ r s', ExS Gen.prog _ (.seq (.ite (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 6))
        (.ret (some (.const .null))) .skip)
      (.seq (.seq (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) ogLoop)
        (.ret (some (.const .null))))) _ s' ∧ _
    generalize hlc : frameLocals [0, 1, 2] [p, .ptr kb ko, .int IntTy.u64 key.length] = lc
    have h0 : lc 0 = some p := by rw [← hlc]; rfl
    have h1 : lc 1 = some (.ptr kb ko) := by rw [← hlc]; rfl
    have h2 : lc 2 = some (.int IntTy.u64 key.length) := by rw [← hlc]; rfl
    have hg := guard_ev (ro := true) h0 h.at 6 (by omega)
    by_cases hobj : ov.any (fun v => valTypeCode v = 6) = true
    · cases ov with
      | none => simp at hobj
      | some v =>
        obtain ⟨b, o, ids, rfl, hv, hF⟩ := h
        cases v with
        | object es =>
          obtain ⟨blk, hm, hlen, h16, h8⟩ := valAt_object hv
          have g0 := ExS.ite (p := Gen.prog) (a := .ret (some (.const .null))) (b := .skip)
            (bc := false) (by simpa [valTypeCode] using hg) rfl ExS.skip
          have g1 := ExS.set (p := Gen.prog) (s := ⟨lc, s.mem, true⟩) (i := 3)
            (EvE.cast (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
          have hloop : ∃ ab ablk ids', es ≠ [] → ab < 4294967295 ∧ s.mem ab = some ablk ∧
              Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt s.mem ab 0 es ids' ∧ ∀ x ∈ ids', F x := by
            by_cases he : es = []
            · exact ⟨0, [], [], fun h => absurd he h⟩
            · obtain ⟨ab, ablk, ids', h⟩ := h8 he
              exact ⟨ab, ablk, ids', fun _ =>
                ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => hF _ (h.2.2.2.2.2 x hx)⟩⟩
          obtain ⟨ab, ablk, ids', h8'⟩ := hloop
          have hx := ogLoop_exs (ro := true) hm hlen h16 h8' hkb hkl hkt hne hk64 es.length 0
            (lc.upd 3 (.int IntTy.u64 0)) (by omega) (by simpa [Locals.upd] using h0)
            (by simpa [Locals.upd] using h1) (by simpa [Locals.upd] using h2) (by simp [Locals.upd])
          rw [List.drop_zero] at hx
          simp only [Option.bind_some, get?]
          split at hx
          · rename_i e he
            obtain ⟨r, s', hx, hr⟩ := hx
            rw [he]
            exact ⟨r, s', ExS.seq g0 (ExS.seq_ret (ExS.seq g1 hx)), hr⟩
          · rename_i he
            obtain ⟨s', hx⟩ := hx
            rw [he]
            exact ⟨_, _, ExS.seq g0 (ExS.seq (ExS.seq g1 hx) (ExS.ret (EvE.const _))), rfl⟩
        | _ => simp [valTypeCode] at hobj
    · have hobj' : ov.any (fun v => valTypeCode v = 6) = false := by simpa using hobj
      refine ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (by
        rw [hobj'] at hg; exact hg) rfl (ExS.ret (EvE.const _))), ?_⟩
      have : ov.bind (get? · key) = none := by
        cases ov with
        | none => rfl
        | some v => cases v <;> first | rfl | simp [valTypeCode] at hobj'
      rw [this]; rfl
  obtain ⟨r, s', hs, hr⟩ := hbod
  exact ⟨r, EvE.call (fn := Gen.tg3json_object_get_mut_n)
    (EvArgs.cons ha (EvArgs.cons hk (EvArgs.cons hn EvArgs.nil))) rfl rfl hs, hr⟩

/-- The same lookup, returning a mutable pointer (`tg3json_object_get_mut_n`). -/
theorem object_get_mut_n_in_ev {F : Nat → Prop} {s : State} {a ke ne : Expr} {p : Val} {ov : Option Value}
    {kb ko : Nat} {kblk : Block} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke (.ptr kb ko))
    (hn : EvE Gen.prog s ne (.int IntTy.u64 key.length)) (h : OptValIn F s.mem p ov)
    (hkb : s.mem kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 265 [a, ke, ne]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) :=
  object_get_mut_n_children_ev ha hk hn h.children hkb hkl hkt hne hk64

/-- **`tg3json_object_get_mut`** lookup by a non-empty NUL-terminated key. -/
theorem object_get_mut_in_ev {F : Nat → Prop} {s : State} {a ke : Expr} {p k : Val} {ov : Option Value} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke k) (h : OptValIn F s.mem p ov)
    (hkey : KeyAt s.mem k key) (hne : key ≠ []) (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 266 [a, ke]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) := by
  obtain ⟨kb, ko, kblk, rfl, hkb, hkt, h0key⟩ := hkey
  have hl := congrArg List.length hkt
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hl
  have hget : ∀ i, i < key.length + 1 → kblk[ko + i]? = (key ++ [0])[i]? := by
    intro i hi
    rw [← hkt, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hstr : strlenFrom kblk ko = some (ko + key.length) := by
    refine strlenFrom_eq_of kblk key.length ko ?_ ?_
    · rw [hget _ (by omega)]; simp
    · intro i hi
      rw [hget _ (by omega), List.getElem?_append_left hi]
      intro h; exact h0key (List.mem_of_getElem? h)
  have hkt' : (kblk.drop ko).take key.length = key := by
    have := congrArg (List.take key.length) hkt
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    simpa using this
  generalize hlc : frameLocals [0, 1] [p, .ptr kb ko] = lc
  have h0 : lc 0 = some p := by rw [← hlc]; rfl
  have h1 : lc 1 = some (.ptr kb ko) := by rw [← hlc]; rfl
  obtain ⟨r, hr, hrv⟩ := object_get_mut_n_in_ev (s := ⟨lc, s.mem, true⟩) (a := .var 0) (ke := .var 1)
    (ne := .strlen (.var 1)) (EvE.var h0) (EvE.var h1)
    (EvE.strlen (EvE.var h1) (by simp [strlenAt, hkb, hstr])) h hkb (by omega) hkt' hne hk64
  have hb : ExS Gen.prog ⟨lc, s.mem, true⟩ Gen.tg3json_object_get_mut.body (.ret (some r)) _ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip) (ExS.ret hr)
  subst hlc
  exact ⟨r, EvE.call (fn := Gen.tg3json_object_get_mut) (EvArgs.cons ha (EvArgs.cons hk EvArgs.nil))
    rfl rfl hb, hrv⟩

theorem json_get_in_ev {F : Nat → Prop} {s : State} {a ke : Expr} {p k : Val} {ov : Option Value} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke k) (h : OptValIn F s.mem p ov)
    (hkey : KeyAt s.mem k key) (hne : key ≠ []) (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 126 [a, ke]) r ∧ OptValIn F s.mem r (ov.bind (get? · key)) := by
  obtain ⟨r, hr, hrv⟩ := object_get_in_ev
    (s := ⟨frameLocals [0, 1] [p, k], s.mem, true⟩) (a := .var 0) (ke := .var 1)
    (EvE.var rfl) (EvE.var rfl) h hkey hne hk64
  exact ⟨r, EvE.call (fn := Gen.tg3__json_get) (EvArgs.cons ha (EvArgs.cons hk EvArgs.nil))
    rfl rfl (ExS.ret hr), hrv⟩

theorem json_get_ev {s : State} {a ke : Expr} {p k : Val} {ov : Option Value} {key : Bytes}
    (ha : EvE Gen.prog s a p) (hk : EvE Gen.prog s ke k) (h : OptValAt s.mem p ov)
    (hkey : KeyAt s.mem k key) (hne : key ≠ []) (hk64 : key.length < 18446744073709551616) :
    ∃ r, EvE Gen.prog s (.call 126 [a, ke]) r ∧ OptValAt s.mem r (ov.bind (get? · key)) := by
  obtain ⟨r, h1, h2⟩ := json_get_in_ev ha hk h.in hkey hne hk64
  exact ⟨r, h1, h2.at⟩

end GlTF.C.Proofs
