/-
  T4 JSON tree parser: how stored values survive unrelated writes, moves of
  their containing block (`grow_parser`) and appends to the item block.
-/
import GlTF.C.Proofs.T4TreeAux

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Frames: the owning block and the owned blocks are untouched -/

mutual
theorem ValAt.congr {m m' : Mem} : ∀ {b o : Nat} {v : Value} {ids : List Nat},
    ValAt m b o v ids → m' b = m b → (∀ x ∈ ids, m' x = m x) → ValAt m' b o v ids
  | _, _, _, _, .null h1 h2 h3 h4, hb, _ => .null (hb.trans h1) h2 h3 h4
  | _, _, _, _, .bool h1 h2 h3 h4 h5, hb, _ => .bool (hb.trans h1) h2 h3 h4 h5
  | _, _, _, _, .int h1 h2 h3 h4 h5, hb, _ => .int (hb.trans h1) h2 h3 h4 h5
  | _, _, _, _, .real h1 h2 h3 h4 h5, hb, _ => .real (hb.trans h1) h2 h3 h4 h5
  | _, _, _, _, .string h1 h2 h3 h4 h5 h6 h7 h8 h9, hb, hk =>
    .string (hb.trans h1) h2 h3 h4 h5 h6 (vfree_StrRepAt_frame h7 hk) h8 h9
  | _, _, _, _, .array_nil h1 h2 h3 h4 h5 h6, hb, _ => .array_nil (hb.trans h1) h2 h3 h4 h5 h6
  | _, _, _, _, .array_cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, hb, hk =>
    .array_cons (hb.trans h1) h2 h3 h4 h5 h6 h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩) h9 h10
      (ValListAt.congr h11 (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 h13
  | _, _, _, _, .object_nil h1 h2 h3 h4 h5 h6, hb, _ => .object_nil (hb.trans h1) h2 h3 h4 h5 h6
  | _, _, _, _, .object_cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, hb, hk =>
    .object_cons (hb.trans h1) h2 h3 h4 h5 h6 h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩) h9 h10
      (ObjListAt.congr h11 (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 h13

theorem ValListAt.congr {m m' : Mem} : ∀ {b o : Nat} {vs : List Value} {ids : List Nat},
    ValListAt m b o vs ids → m' b = m b → (∀ x ∈ ids, m' x = m x) → ValListAt m' b o vs ids
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons h1 h2, hb, hk =>
    .cons (ValAt.congr h1 hb (fun x hx => hk x (List.mem_append_left _ hx)))
      (ValListAt.congr h2 hb (fun x hx => hk x (List.mem_append_right _ hx)))

theorem ObjListAt.congr {m m' : Mem} : ∀ {b o : Nat} {es : List (Bytes × Value)} {ids : List Nat},
    ObjListAt m b o es ids → m' b = m b → (∀ x ∈ ids, m' x = m x) → ObjListAt m' b o es ids
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons_nil h1 h2 h3 h4 h5 h6, hb, hk =>
    .cons_nil h1 h2 (by obtain ⟨a, e, l⟩ := h3; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (ValAt.congr h4 (hk _ (by simp)) (fun x hx => hk x (by simp [hx])))
      (by obtain ⟨a, e, l⟩ := h5; exact ⟨a, hb.trans e, l⟩)
      (ObjListAt.congr h6 hb (fun x hx => hk x (by simp [hx])))
  | _, _, _, _, .cons_some h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, hb, hk =>
    .cons_some h1 h2 h3 ((hk _ (by simp)).trans h4) h5 h6
      (by obtain ⟨a, e, l⟩ := h7; exact ⟨a, hb.trans e, l⟩) h8 h9
      (by obtain ⟨a, e, l⟩ := h10; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (ValAt.congr h11 (hk _ (by simp)) (fun x hx => hk x (by simp [hx])))
      (by obtain ⟨a, e, l⟩ := h12; exact ⟨a, hb.trans e, l⟩)
      (ObjListAt.congr h13 hb (fun x hx => hk x (by simp [hx])))
end

mutual
theorem ValAt.ids_live {m : Mem} : ∀ {b o : Nat} {v : Value} {ids : List Nat},
    ValAt m b o v ids → ∀ x ∈ ids, (m x).isSome
  | _, _, _, _, .null .., x, hx => by simp at hx
  | _, _, _, _, .bool .., x, hx => by simp at hx
  | _, _, _, _, .int .., x, hx => by simp at hx
  | _, _, _, _, .real .., x, hx => by simp at hx
  | _, _, _, _, .string _ _ _ _ _ _ h7 _ _, x, hx => by
    cases h7 with
    | nil => simp at hx
    | some _ _ h _ _ => simp at hx; subst hx; simp [h]
  | _, _, _, _, .array_nil .., x, hx => by simp at hx
  | _, _, _, _, .array_cons _ _ _ _ _ _ _ h8 _ _ h11 _ _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨a, e, _⟩ := h8; simp [e]
    · exact ValListAt.ids_live h11 x hx
  | _, _, _, _, .object_nil .., x, hx => by simp at hx
  | _, _, _, _, .object_cons _ _ _ _ _ _ _ h8 _ _ h11 _ _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨a, e, _⟩ := h8; simp [e]
    · exact ObjListAt.ids_live h11 x hx

theorem ValListAt.ids_live {m : Mem} : ∀ {b o : Nat} {vs : List Value} {ids : List Nat},
    ValListAt m b o vs ids → ∀ x ∈ ids, (m x).isSome
  | _, _, _, _, .nil, x, hx => by simp at hx
  | _, _, _, _, .cons h1 h2, x, hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact ValAt.ids_live h1 x hx
    · exact ValListAt.ids_live h2 x hx

theorem ObjListAt.ids_live {m : Mem} : ∀ {b o : Nat} {es : List (Bytes × Value)} {ids : List Nat},
    ObjListAt m b o es ids → ∀ x ∈ ids, (m x).isSome
  | _, _, _, _, .nil, x, hx => by simp at hx
  | _, _, _, _, .cons_nil _ _ h3 h4 _ h6, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨a, e, _⟩ := h3; simp [e]
    rcases List.mem_append.mp hx with hx | hx
    · exact ValAt.ids_live h4 x hx
    · exact ObjListAt.ids_live h6 x hx
  | _, _, _, _, .cons_some _ _ _ h4 _ _ _ _ _ h10 h11 _ h13, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h4]
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨a, e, _⟩ := h10; simp [e]
    rcases List.mem_append.mp hx with hx | hx
    · exact ValAt.ids_live h11 x hx
    · exact ObjListAt.ids_live h13 x hx
end

/-! ### Moves: the containing block changes but the cell bytes agree -/

theorem Fld.of_take {blk blk' : Block} {N o v : Nat} (h : Fld blk o v)
    (ht : blk'.take N = blk.take N) (hN : o + 8 ≤ N) (hl : N ≤ blk'.length) : Fld blk' o v := by
  refine ⟨by omega, ?_, h.2.2⟩
  have e : ∀ l : Block, List.take 8 (List.drop o l) = List.take 8 (List.drop o (l.take N)) := by
    intro l; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [e blk', ht, ← e blk]; exact h.2.1

theorem Fld32.of_take {blk blk' : Block} {N o v : Nat} (h : Fld32 blk o v)
    (ht : blk'.take N = blk.take N) (hN : o + 4 ≤ N) (hl : N ≤ blk'.length) : Fld32 blk' o v := by
  refine ⟨by omega, ?_, h.2.2⟩
  have e : ∀ l : Block, List.take 4 (List.drop o l) = List.take 4 (List.drop o (l.take N)) := by
    intro l; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [e blk', ht, ← e blk]; exact h.2.1

theorem ValAt.move {m m' : Mem} {b b' o N : Nat} {v : Value} {ids : List Nat} {blk blk' : Block}
    (h : ValAt m b o v ids) (hb : m b = some blk) (hb' : m' b' = some blk')
    (ht : blk'.take N = blk.take N) (hN : o + 24 ≤ N) (hl : N ≤ blk'.length)
    (hM : b' ≠ allocMetaBlockId) (hn : b' ∉ ids) (hk : ∀ x ∈ ids, m' x = m x) :
    ValAt m' b' o v ids := by
  have f8 : ∀ {q w}, q + 8 ≤ N → Fld blk q w → Fld blk' q w := fun hq h => h.of_take ht hq hl
  have f4 : ∀ {q w}, q + 4 ≤ N → Fld32 blk q w → Fld32 blk' q w := fun hq h => h.of_take ht hq hl
  cases h with
  | null h1 _ _ h4 => rw [hb] at h1; cases h1; exact .null hb' hM (by omega) (f4 (by omega) h4)
  | bool h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .bool hb' hM (by omega) (f4 (by omega) h4) (f4 (by omega) h5)
  | int h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .int hb' hM (by omega) (f4 (by omega) h4) (f8 (by omega) h5)
  | real h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .real hb' hM (by omega) (f4 (by omega) h4) (f8 (by omega) h5)
  | string h1 _ _ h4 h5 h6 h7 h8 h9 =>
    rw [hb] at h1; cases h1
    exact .string hb' hM (by omega) (f4 (by omega) h4) (f8 (by omega) h5) (f8 (by omega) h6)
      (vfree_StrRepAt_frame h7 hk) h8 hn
  | array_nil h1 _ _ h4 h5 h6 =>
    rw [hb] at h1; cases h1
    exact .array_nil hb' hM (by omega) (f4 (by omega) h4) (f8 (by omega) h5) (f8 (by omega) h6)
  | array_cons h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    rw [hb] at h1; cases h1
    exact .array_cons hb' hM (by omega) (f4 (by omega) h4) h5 (fun e => hn (by simp [e])) h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (f8 (by omega) h9) (f8 (by omega) h10)
      (h11.congr (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 hn
  | object_nil h1 _ _ h4 h5 h6 =>
    rw [hb] at h1; cases h1
    exact .object_nil hb' hM (by omega) (f4 (by omega) h4) (f8 (by omega) h5) (f8 (by omega) h6)
  | object_cons h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    rw [hb] at h1; cases h1
    exact .object_cons hb' hM (by omega) (f4 (by omega) h4) h5 (fun e => hn (by simp [e])) h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (f8 (by omega) h9) (f8 (by omega) h10)
      (h11.congr (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 hn

theorem ValListAt.move {m m' : Mem} {b b' N : Nat} {blk blk' : Block}
    (hb : m b = some blk) (hb' : m' b' = some blk')
    (ht : blk'.take N = blk.take N) (hl : N ≤ blk'.length) (hM : b' ≠ allocMetaBlockId) :
    ∀ {vs : List Value} {o : Nat} {ids : List Nat}, ValListAt m b o vs ids →
      o + 24 * vs.length ≤ N → b' ∉ ids → (∀ x ∈ ids, m' x = m x) → ValListAt m' b' o vs ids := by
  intro vs
  induction vs with
  | nil => intro o ids h _ _ _; cases h; exact .nil
  | cons v vs ih =>
    intro o ids h hN hn hk
    cases h with
    | cons h1 h2 =>
      simp only [List.length_cons] at hN
      simp only [List.mem_append, not_or] at hn
      exact .cons (h1.move hb hb' ht (by omega) hl hM hn.1 fun x hx => hk x (by simp [hx]))
        (ih h2 (by omega) hn.2 fun x hx => hk x (by simp [hx]))

theorem ObjListAt.move {m m' : Mem} {b b' N : Nat} {blk blk' : Block}
    (hb : m b = some blk) (hb' : m' b' = some blk')
    (ht : blk'.take N = blk.take N) (hl : N ≤ blk'.length) :
    ∀ {es : List (Bytes × Value)} {o : Nat} {ids : List Nat}, ObjListAt m b o es ids →
      o + 24 * es.length ≤ N → b' ∉ ids → (∀ x ∈ ids, m' x = m x) → ObjListAt m' b' o es ids := by
  intro es
  induction es with
  | nil => intro o ids h _ _ _; cases h; exact .nil
  | cons kv es ih =>
    intro o ids h hN hn hk
    simp only [List.length_cons] at hN
    have f8 : ∀ {q w}, q + 8 ≤ N → Fld blk q w → Fld blk' q w := fun hq h => h.of_take ht hq hl
    cases h with
    | cons_nil h1 h2 h3 h4 h5 h6 =>
      simp only [List.mem_cons, List.mem_append, not_or] at hn
      refine .cons_nil h1 h2 (by obtain ⟨a, e, l⟩ := h3; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
        (h4.congr (hk _ (by simp)) (fun x hx => hk x (by simp [hx]))) ?_
        (ih h6 (by omega) hn.2.2 fun x hx => hk x (by simp [hx]))
      obtain ⟨a, e, l1, l2, l3, l4⟩ := h5
      rw [hb] at e; cases e
      exact ⟨blk', hb', by omega, f8 (by omega) l2, f8 (by omega) l3, f8 (by omega) l4⟩
    | cons_some h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      simp only [List.mem_cons, List.mem_append, not_or] at hn
      refine .cons_some h1 (Ne.symm hn.1) h3 ((hk _ (by simp)).trans h4) h5 h6 ?_ h8 h9
        (by obtain ⟨a, e, l⟩ := h10; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
        (h11.congr (hk _ (by simp)) (fun x hx => hk x (by simp [hx]))) ?_
        (ih h13 (by omega) hn.2.2.2 fun x hx => hk x (by simp [hx]))
      · obtain ⟨a, e, l1, l2, l3⟩ := h7
        rw [hb] at e; cases e
        exact ⟨blk', hb', by omega, f8 (by omega) l2, f8 (by omega) l3⟩
      · obtain ⟨a, e, l2⟩ := h12
        rw [hb] at e; cases e
        exact ⟨blk', hb', f8 (by omega) l2⟩

/-! ### Appending one element, and taking the last one off -/

theorem ValListAt.snoc {m : Mem} {b : Nat} {v : Value} {ids2 : List Nat} :
    ∀ {vs : List Value} {o : Nat} {ids1 : List Nat}, ValListAt m b o vs ids1 →
      ValAt m b (o + 24 * vs.length) v ids2 → ValListAt m b o (vs ++ [v]) (ids1 ++ ids2) := by
  intro vs
  induction vs with
  | nil =>
    intro o ids1 h h2; cases h
    have := ValListAt.cons (by simpa using h2) (ValListAt.nil (m := m) (b := b) (o := o + 24))
    simpa using this
  | cons w vs ih =>
    intro o ids1 h h2
    cases h with
    | cons ha hb =>
      rw [List.append_assoc]
      exact .cons ha (ih hb (by rw [List.length_cons] at h2; rwa [show o + 24 + 24 * vs.length =
        o + 24 * (vs.length + 1) by omega]))

theorem ValListAt.unsnoc {m : Mem} {b : Nat} {v : Value} :
    ∀ {vs : List Value} {o : Nat} {ids : List Nat}, ValListAt m b o (vs ++ [v]) ids →
      ∃ ids1 ids2, ids = ids1 ++ ids2 ∧ ValListAt m b o vs ids1 ∧
        ValAt m b (o + 24 * vs.length) v ids2 := by
  intro vs
  induction vs with
  | nil =>
    intro o ids h
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, by simp; rfl, .nil, by simpa using h1⟩
  | cons w vs ih =>
    intro o ids h
    cases h with
    | cons h1 h2 =>
      obtain ⟨i1, i2, rfl, a, c⟩ := ih h2
      refine ⟨_ ++ i1, i2, by rw [List.append_assoc], .cons h1 a, ?_⟩
      rw [List.length_cons]; rwa [show o + 24 * (vs.length + 1) = o + 24 + 24 * vs.length by omega]

theorem ObjListAt.snoc {m : Mem} {b : Nat} {kv : Bytes × Value} {ids2 : List Nat} :
    ∀ {es : List (Bytes × Value)} {o : Nat} {ids1 : List Nat}, ObjListAt m b o es ids1 →
      ObjListAt m b (o + 24 * es.length) [kv] ids2 → ObjListAt m b o (es ++ [kv]) (ids1 ++ ids2) := by
  intro es
  induction es with
  | nil => intro o ids1 h h2; cases h; simpa using h2
  | cons w es ih =>
    intro o ids1 h h2
    have e : o + 24 * (w :: es).length = o + 24 + 24 * es.length := by
      rw [List.length_cons]; omega
    rw [e] at h2
    cases h with
    | cons_nil a1 a2 a3 a4 a5 a6 =>
      have := ObjListAt.cons_nil a1 a2 a3 a4 a5 (ih a6 h2)
      simpa [List.append_assoc] using this
    | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      have := ObjListAt.cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (ih a13 h2)
      simpa [List.append_assoc] using this

theorem ObjListAt.unsnoc {m : Mem} {b : Nat} {kv : Bytes × Value} :
    ∀ {es : List (Bytes × Value)} {o : Nat} {ids : List Nat}, ObjListAt m b o (es ++ [kv]) ids →
      ∃ ids1 ids2, ids = ids1 ++ ids2 ∧ ObjListAt m b o es ids1 ∧
        ObjListAt m b (o + 24 * es.length) [kv] ids2 := by
  intro es
  induction es with
  | nil => intro o ids h; exact ⟨[], ids, rfl, .nil, by simpa using h⟩
  | cons w es ih =>
    intro o ids h
    have e : o + 24 * (w :: es).length = o + 24 + 24 * es.length := by
      rw [List.length_cons]; omega
    rw [e]
    cases h with
    | cons_nil a1 a2 a3 a4 a5 a6 =>
      obtain ⟨i1, i2, rfl, a, c⟩ := ih a6
      exact ⟨_, i2, by simp [List.append_assoc], .cons_nil a1 a2 a3 a4 a5 a, c⟩
    | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      obtain ⟨i1, i2, rfl, a, c⟩ := ih a13
      exact ⟨_, i2, by simp [List.append_assoc], .cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a, c⟩

end GlTF.C.Proofs
