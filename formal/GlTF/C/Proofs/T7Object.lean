import GlTF.C.Proofs.T7Array

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem fld_inj' {blk : Block} {o x y : Nat} (h : Fld blk o x) (h' : Fld blk o y) : x = y := by
  have e := congrArg decodeLE (h.2.1.symm.trans h'.2.1)
  have h1 := h.2.2; have h2 := h'.2.2
  simp only [decodeLE_encodeLE] at e; omega

theorem valAt_meta' {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValAt m b o v ids) : b ≠ allocMetaBlockId := by
  cases h <;> assumption

theorem valAt_blk24' {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValAt m b o v ids) : ∃ blk, m b = some blk ∧ 24 ≤ blk.length := by
  obtain ⟨blk, hm, hlen, _⟩ := valAt_type h
  exact ⟨blk, hm, by omega⟩

theorem splice_take_of_le' (blk : Block) (q N : Nat) (bs : Block) (h : N ≤ q) (hq : q ≤ blk.length) :
    (splice blk q bs).take N = blk.take N := by
  unfold splice
  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega),
    List.take_take, Nat.min_eq_left h]

/-- Object storage pointer: null (with no entries) or an entry block holding `es`. -/
def ObjStorage (m : Mem) (ptr : Val) (es : List (Bytes × Value)) (ids : List Nat) : Prop :=
  (ptr = .null ∧ es = [] ∧ ids = []) ∨
  ∃ a old, ptr = .ptr a 0 ∧ a < 4294967295 ∧ m a = some old ∧
    24 * es.length ≤ old.length ∧ ObjListAt m a 0 es ids

theorem ObjStorage.ofValAt {m : Mem} {b o : Nat} {es : List (Bytes × Value)} {ids : List Nat}
    {blk : Block} (h : ValAt m b o (.object es) ids) (hm : m b = some blk) :
    ∃ ptr eids, Fld blk (o+8) (ptrPack ptr) ∧ ObjStorage m ptr es eids ∧
      (es = [] → ptr = .null ∨ ∃ a, ptr = .ptr a 0 ∧ a < 4294967295) := by
  cases h with
  | object_nil hm' hbm hlen hf8 hf8' h16 =>
    rw [hm] at hm'; cases hm'
    exact ⟨.null, [], by simpa [ptrPack] using hf8', Or.inl ⟨rfl, rfl, rfl⟩, fun _ => Or.inl rfl⟩
  | @object_cons b0 o0 blk0 k0 v0 es0 ab eids hm' hbm hlen hf32 hab ham habm hblk h8 h16 hl hnd hbn =>
    obtain ⟨ablk, ha, hlen'⟩ := hblk
    rw [hm] at hm'; cases hm'
    exact ⟨.ptr ab 0, _, h8, Or.inr ⟨ab, ablk, rfl, hab, ha, by omega, hl⟩,
      fun _ => Or.inr ⟨ab, rfl, hab⟩⟩

theorem ObjListAt.append' {m : Mem} {b : Nat} {es1 es2 : List (Bytes × Value)}
    {o : Nat} {ids1 ids2 : List Nat} (h : ObjListAt m b o es1 ids1)
    (h2 : ObjListAt m b (o + 24 * es1.length) es2 ids2) :
    ObjListAt m b o (es1 ++ es2) (ids1 ++ ids2) := by
  induction es1 generalizing o ids1 ids2 with
  | nil => cases h; simpa using h2
  | cons w es ih =>
    have e : o + 24 * (w :: es).length = o + 24 + 24 * es.length := by
      rw [List.length_cons]; omega
    rw [e] at h2
    cases h with
    | cons_nil a1 a2 a3 a4 a5 a6 =>
      simpa [List.append_assoc] using ObjListAt.cons_nil a1 a2 a3 a4 a5 (ih (o := o + 24) a6 h2)
    | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      simpa [List.append_assoc] using ObjListAt.cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (ih (o := o + 24) a13 h2)

theorem ObjListAt.splitAt' {m : Mem} {b : Nat} {es : List (Bytes × Value)} {ids : List Nat}
    {o : Nat} (h : ObjListAt m b o es ids) (i : Nat) (hi : i < es.length) :
    ∃ preIds eIds postIds, ids = preIds ++ (eIds ++ postIds) ∧
      ObjListAt m b o (es.take i) preIds ∧
      ObjListAt m b (o + 24*i) [es[i]'hi] eIds ∧
      ObjListAt m b (o + 24*(i+1)) (es.drop (i+1)) postIds := by
  induction es generalizing o i ids with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero =>
      cases h with
      | cons_nil a1 a2 a3 a4 a5 a6 =>
        rename_i vv vptr vids rids
        refine ⟨[], vptr :: (vids ++ []), rids, ?_, ?_, ?_, ?_⟩
        · simp
        · simpa using (ObjListAt.nil (m := m) (b := b) (o := o))
        · simpa using (ObjListAt.cons_nil (m := m) (b := b) (o := o) a1 a2 a3 a4 a5
            (ObjListAt.nil (m := m) (b := b) (o := o + 24)))
        · simpa using a6
      | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
        rename_i kk vv kb vptr kblk vids rids
        refine ⟨[], kb :: (vptr :: (vids ++ [])), rids, ?_, ?_, ?_, ?_⟩
        · simp
        · simpa using (ObjListAt.nil (m := m) (b := b) (o := o))
        · simpa using (ObjListAt.cons_some (m := m) (b := b) (o := o) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
            (ObjListAt.nil (m := m) (b := b) (o := o + 24)))
        · simpa using a13
    | succ j =>
      have hjr : j < rest.length := by simp at hi; omega
      cases h with
      | cons_nil a1 a2 a3 a4 a5 a6 =>
        rename_i vv vptr vids rids
        obtain ⟨preIds, eIds, postIds, hids, hp, he, hs⟩ := ih a6 j hjr
        refine ⟨vptr :: vids ++ preIds, eIds, postIds, ?_, ?_, ?_, ?_⟩
        · simp [hids, List.cons_append, List.append_assoc]
        · simp only [List.take_succ_cons]
          exact ObjListAt.cons_nil a1 a2 a3 a4 a5 hp
        · rw [show o + 24*(j+1) = (o+24) + 24*j by omega]
          simpa using he
        · rw [show o + 24*(j+1+1) = (o+24) + 24*(j+1) by omega]
          simpa using hs
      | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
        rename_i kk vv kb vptr kblk vids rids
        obtain ⟨preIds, eIds, postIds, hids, hp, he, hs⟩ := ih a13 j hjr
        refine ⟨kb :: vptr :: vids ++ preIds, eIds, postIds, ?_, ?_, ?_, ?_⟩
        · simp [hids, List.cons_append, List.append_assoc]
        · simp only [List.take_succ_cons]
          exact ObjListAt.cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hp
        · rw [show o + 24*(j+1) = (o+24) + 24*j by omega]
          simpa using he
        · rw [show o + 24*(j+1+1) = (o+24) + 24*(j+1) by omega]
          simpa using hs

theorem setKey_none {key : Bytes} {v : Value} (es : List (Bytes × Value))
    (h : (es.find? fun e => e.1 == key) = none) :
    GlTF.Write.setKey key v es = es ++ [(key, v)] := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rw [List.find?_cons] at h
    have hb : (e.1 == key) = false := by
      cases hb : (e.1 == key) with
      | false => rfl
      | true => rw [hb] at h; simp at h
    have hne : e.1 ≠ key := by simpa using hb
    rw [GlTF.Write.setKey, if_neg hne, ih (by rw [hb] at h; exact h)]
    rfl

theorem setKey_replace {key : Bytes} {v ve : Value} (es : List (Bytes × Value)) (j : Nat)
    (hj : es[j]? = some (key, ve))
    (hmin : ∀ k kk, k < j → es[k]? = some kk → kk.1 ≠ key) :
    GlTF.Write.setKey key v es = es.take j ++ (key, v) :: es.drop (j+1) := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e rest ih =>
    cases j with
    | zero =>
      simp at hj; subst hj
      rw [GlTF.Write.setKey, if_pos rfl]; rfl
    | succ i =>
      have hne : e.1 ≠ key := by
        apply hmin 0 (kk := e) (by omega)
        rfl
      have hj' : rest[i]? = some (key, ve) := by simpa using hj
      have hmin' : ∀ k kk, k < i → rest[k]? = some kk → kk.1 ≠ key := by
        intro k kk hk hkk
        exact hmin (k+1) kk (by omega) (by simpa using hkk)
      rw [GlTF.Write.setKey, if_neg hne, ih i hj' hmin']
      simp [List.take_succ_cons, List.drop_succ_cons]


theorem ObjListAt.replaceSlice {m : Mem} {ab o j : Nat} {es : List (Bytes × Value)}
    {preIds eIds' postIds : List Nat} {key : Bytes} {nv : Value}
    (hpre : ObjListAt m ab o (es.take j) preIds)
    (hnew : ObjListAt m ab (o + 24*j) [(key, nv)] eIds')
    (hpost : ObjListAt m ab (o + 24*(j+1)) (es.drop (j+1)) postIds)
    (hj : j ≤ es.length) :
    ObjListAt m ab o (es.take j ++ (key, nv) :: es.drop (j+1))
      ((preIds ++ eIds') ++ postIds) := by
  have hl1 : (es.take j).length = j := by simp [List.length_take, Nat.min_eq_left hj]
  have hnew' : ObjListAt m ab (o + 24 * (es.take j).length) [(key, nv)] eIds' := by
    rw [hl1]; exact hnew
  have h1 := ObjListAt.append' hpre hnew'
  have e2 : o + 24 * (es.take j).length + 24 * ([(key, nv)] : List (Bytes × Value)).length =
      o + 24 * (es.take j ++ [(key, nv)]).length := by
    rw [List.length_append, List.length_singleton, hl1]; simp; omega
  have h2 := ObjListAt.append' h1 (show ObjListAt m ab
      (o + 24 * (es.take j ++ [(key, nv)]).length) (es.drop (j+1)) postIds from by
    rw [← e2]
    rw [show o + 24 * (es.take j).length + 24 * ([(key, nv)] : List (Bytes × Value)).length =
        o + 24*(j+1) by rw [hl1]; simp; omega]
    exact hpost)
  have el : (es.take j ++ [(key, nv)]) ++ es.drop (j+1) = es.take j ++ (key, nv) :: es.drop (j+1) := by
    simp [List.append_assoc]
  rw [el] at h2
  exact h2

theorem sing_info {m : Mem} {ab o : Nat} {key : Bytes} {ve : Value} {eIds : List Nat}
    (h : ObjListAt m ab o [(key, ve)] eIds) (hne : key ≠ []) :
    ∃ kb vp vids, eIds = kb :: (vp :: (vids ++ [])) ∧ ValAt m vp 0 ve vids ∧
      (∃ blk, m ab = some blk ∧ Fld blk (o+16) (ptrPack (.ptr vp 0))) := by
  cases h with
  | cons_nil => simp at hne
  | cons_some =>
    rename_i kb vptr kblk vids rids a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have hr : rids = [] := by
      cases a13 with
      | nil => rfl
    subst hr
    refine ⟨kb, vptr, vids, by simp, a12, ?_⟩
    obtain ⟨blk, hm, f16⟩ := a8
    exact ⟨blk, hm, f16⟩

theorem setKey_none' {key : Bytes} {v : Value} (es : List (Bytes × Value))
    (h : (es.find? fun e => e.1 == key) = none) :
    GlTF.Write.setKey key v es = es ++ [(key, v)] := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rw [List.find?_cons] at h
    have hb : (e.1 == key) = false := by
      cases hb : (e.1 == key) with
      | false => rfl
      | true => rw [hb] at h; simp at h
    have hne : e.1 ≠ key := by simpa using hb
    rw [GlTF.Write.setKey, if_neg hne, ih (by rw [hb] at h; exact h)]
    rfl

theorem setKey_replace' {key : Bytes} {v ve : Value} (es : List (Bytes × Value)) (j : Nat)
    (hj : es[j]? = some (key, ve))
    (hmin : ∀ k kk, k < j → es[k]? = some kk → kk.1 ≠ key) :
    GlTF.Write.setKey key v es = es.take j ++ (key, v) :: es.drop (j+1) := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e rest ih =>
    cases j with
    | zero =>
      simp at hj; subst hj
      rw [GlTF.Write.setKey, if_pos rfl]; rfl
    | succ i =>
      have hne : e.1 ≠ key := by
        apply hmin 0 (kk := e) (by omega)
        rfl
      have hj' : rest[i]? = some (key, ve) := by simpa using hj
      have hmin' : ∀ k kk, k < i → rest[k]? = some kk → kk.1 ≠ key := by
        intro k kk hk hkk
        exact hmin (k+1) kk (by omega) (by simpa using hkk)
      rw [GlTF.Write.setKey, if_neg hne, ih i hj' hmin']
      simp [List.take_succ_cons, List.drop_succ_cons]

/-- Relaxed object representation allowing non-null `items` when empty. -/
def ObjFieldsAt (m : Mem) (b o : Nat) (es : List (Bytes × Value)) : Prop :=
  ∃ blk ptr eids, m b = some blk ∧ b ≠ allocMetaBlockId ∧ o + 24 ≤ blk.length ∧
    Fld32 blk o 6 ∧ Fld blk (o + 8) (ptrPack ptr) ∧ Fld blk (o + 16) es.length ∧
    ObjStorage m ptr es eids

theorem ObjFieldsAt.ofValAt {m : Mem} {b o : Nat} {es : List (Bytes × Value)} {ids : List Nat}
    (h : ValAt m b o (.object es) ids) : ObjFieldsAt m b o es := by
  cases h with
  | @object_nil b0 o0 blk0 hm hbm hlen ht hf8 h16 =>
    exact ⟨blk0, .null, [], hm, hbm, hlen, ht, by simpa [ptrPack] using hf8, h16,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  | @object_cons b0 o0 blk0 k0 v0 es0 ab eids hm hbm hlen ht hab habm ham hblk h8 h16 hl hnd hbn =>
    obtain ⟨ablk, ha, hla⟩ := hblk
    exact ⟨blk0, .ptr ab 0, eids, hm, hbm, hlen, ht, h8, h16,
      Or.inr ⟨ab, ablk, rfl, hab, ha, by omega, hl⟩⟩

theorem ObjListAt.one_some {m : Mem} {ab off kb vp : Nat} {key : Bytes} {v : Value}
    {kblk : Block} {vids : List Nat}
    (hkb_lt : kb < 4294967295) (hkb_ne : kb ≠ ab) (hkb_m : kb ≠ allocMetaBlockId)
    (hkb_m' : m kb = some kblk) (hkl : key.length + 1 ≤ kblk.length)
    (hkt : kblk.take (key.length + 1) = key ++ [0])
    (hab_f : ∃ blk, m ab = some blk ∧ off + 24 ≤ blk.length ∧ Fld blk off (ptrPack (.ptr kb 0)) ∧ Fld blk (off+8) key.length)
    (hvp_lt : vp < 4294967295) (hvp_m : vp ≠ allocMetaBlockId)
    (hvp_b : ∃ vblk, m vp = some vblk ∧ 24 ≤ vblk.length)
    (hv : ValAt m vp 0 v vids)
    (hvp_f : ∃ blk, m ab = some blk ∧ Fld blk (off+16) (ptrPack (.ptr vp 0))) :
    ObjListAt m ab off [(key, v)] (kb :: (vp :: (vids ++ []))) := by
  have h := ObjListAt.cons_some hkb_lt hkb_ne hkb_m hkb_m' hkl hkt hab_f hvp_lt hvp_m hvp_b hv hvp_f (ObjListAt.nil (m := m) (b := ab) (o := off + 24))
  simpa using h

private theorem nodup_newList {l1 l2 vids srcIds : List Nat} {a b ab : Nat}
    (h : (ab :: (l1 ++ (a :: (b :: (vids ++ l2))))).Nodup)
    (hs : srcIds.Nodup)
    (hd : ∀ x ∈ srcIds, x ≠ a ∧ x ≠ b ∧ x ≠ ab ∧ x ∉ l1 ∧ x ∉ l2) :
    (ab :: (l1 ++ (a :: (b :: (srcIds ++ l2))))).Nodup := by
  have eq1 : (ab :: (l1 ++ (a :: (b :: (vids ++ l2))))) =
      (ab :: (l1 ++ [a, b])) ++ (vids ++ l2) := by simp [List.append_assoc]
  have eq2 : (ab :: (l1 ++ (a :: (b :: (srcIds ++ l2))))) =
      (ab :: (l1 ++ [a, b])) ++ (srcIds ++ l2) := by simp [List.append_assoc]
  have h1 := (List.nodup_append.mp (by rw [← eq1]; exact h))
  have hl2 : l2.Nodup := List.Nodup.sublist (List.sublist_append_right vids l2) h1.2.1
  rw [eq2, List.nodup_append]
  refine ⟨h1.1, List.nodup_append.mpr ⟨hs, hl2, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    subst y
    exact (hd x hx).2.2.2.2 hy
  · intro x hx y hy hxy
    subst y
    rcases List.mem_append.mp hy with hys | hyl
    · obtain ⟨da, db, dab, dl1, dl2⟩ := hd x hys
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact dab rfl
      · rcases List.mem_append.mp hx' with h1m | h2m
        · exact dl1 h1m
        · have h2m' : x = a ∨ x = b := by simpa using h2m
          rcases h2m' with rfl | rfl
          · exact da rfl
          · exact db rfl
    · exact h1.2.2 x hx x (List.mem_append_right _ hyl) rfl


private def ogT : Expr :=
  .land (.bin .eq (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 4) 8)) (.var 2))
    (.bin .eq (some IntTy.i32) (.memcmp (.load .ptr (.field (.var 4) 0)) (.var 1) (.var 2))
      (.const (.int IntTy.i32 0)))
private def ogB : Stmt :=
  .seq (.set 4 (.index vfItemsE (.var 3) 24))
    (.ite ogT (.ret (some (.load .ptr (.field (.var 4) 16)))) .skip)
private def ogS : Stmt :=
  .set 3 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 3))
    (.const (.int IntTy.u64 1))))
private def ogL : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u64) (.var 3) vfCountE) ogB .brk) ogS

private theorem ogL_eq : Gen.tg3json_object_get_mut_n_loop0 = ogL := rfl

private theorem ogT_ev {lc : Locals} {m : Mem} {ro : Bool} {ab q kb ko : Nat}
    {ablk kblk : Block} {k key : Bytes}
    (h4 : lc 4 = some (.ptr ab q)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) (ha : m ab = some ablk)
    (hq : q + 24 ≤ ablk.length) (hk8 : Fld ablk (q + 8) k.length)
    (hkp : k ≠ [] → ∃ eb, ∃ eblk : Block, eb < 4294967295 ∧ m eb = some eblk ∧
      k.length + 1 ≤ eblk.length ∧ eblk.take (k.length + 1) = k ++ [0] ∧
      Fld ablk q (ptrPack (.ptr eb 0)))
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [] ∨ k ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩ ogT (boolVal (k == key)) := by
  have e1 : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 4) 8)) (.var 2))
      (boolVal (decide (k.length = key.length))) := by
    refine EvE.bin (evLoadFld (evFieldVar h4 ha (by omega)) ha hk8) (EvE.var h2) ?_
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt]
  by_cases hl : k.length = key.length
  · have hkne : k ≠ [] := by
      intro h; rw [h] at hl; exact (hne.resolve_right (fun ne => ne h)) (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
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

private theorem ogL_exs {m : Mem} {ro : Bool} {b o ab kb ko : Nat} {blk ablk kblk : Block}
    {es : List (Bytes × Value)} {ids : List Nat} {key : Bytes}
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) (h16 : Fld blk (o + 16) es.length)
    (hlist : ObjListAt m ab 0 es ids) (hab : ab < 4294967295) (ha : m ab = some ablk)
    (h8 : Fld blk (o + 8) (ptrPack (.ptr ab 0)))
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∀ (n i : Nat) (lc : Locals), i + n = es.length → lc 0 = some (.ptr b o) →
      lc 1 = some (.ptr kb ko) → lc 2 = some (.int IntTy.u64 key.length) →
      lc 3 = some (.int IntTy.u64 i) →
      match (es.drop i).find? (fun e => e.1 == key) with
      | some e => ∃ s' j vp vids, ExS Gen.prog ⟨lc, m, ro⟩ ogL (.ret (some (.ptr vp 0))) s' ∧
          s'.mem = m ∧ j < es.length ∧ es[j]? = some (key, e.2) ∧
          (∀ k kk, i ≤ k → k < j → es[k]? = some kk → kk.1 ≠ key) ∧
          Fld ablk (24*j + 16) (ptrPack (.ptr vp 0)) ∧ ValAt m vp 0 e.2 vids ∧ (∀ x ∈ vids, x ∈ ids)
      | none => ∃ s', ExS Gen.prog ⟨lc, m, ro⟩ ogL .normal s' ∧ s'.mem = m := by
  intro n
  induction n with
  | zero =>
    intro i lc hi h0 h1 h2 h3
    rw [List.drop_eq_nil_of_le (by omega)]
    have hc := aevLtU64 (EvE.var h3) (vfree_evCount (rr := ro) h0 hm hlen h16)
      (by have := h16.2.2; omega) h16.2.2
    refine ⟨⟨lc, m, ro⟩, ?_, rfl⟩
    exact ExS.loop_brk (ExS.ite (bc := false) (by
      simpa [show ¬ i < es.length by omega] using hc) rfl ExS.brk)
  | succ n ih =>
    intro i lc hi h0 h1 h2 h3
    have hlt : i < es.length := by omega
    have h64 := h16.2.2
    have hc := aevLtU64 (EvE.var h3) (vfree_evCount (rr := ro) h0 hm hlen h16) (by omega) h64
    have hc' : EvE Gen.prog ⟨lc, m, ro⟩ (.bin .lt (some IntTy.u64) (.var 3) vfCountE)
        (boolVal true) := by simpa [hlt] using hc
    have hget : es[i]? = some (es[i].1, es[i].2) := List.getElem?_eq_getElem hlt
    obtain ⟨hq, hk8, hkp, vptr, vids, hvp, hv16, hval, hvin, hvsub⟩ := objListAt_get ha hlist hget
    simp only [Nat.zero_add] at hq hk8 hkp hv16
    have hidx : EvE Gen.prog ⟨lc, m, ro⟩ (.index vfItemsE (.var 3) 24) (.ptr ab (24 * i)) := by
      refine EvE.index (vfree_evItems h0 hm hlen h8 hab) (EvE.var h3) ?_
      simp [IntTy.u64, ptrAddN, ha, show i * 24 ≤ ablk.length by omega, Nat.mul_comm]
    have hs := ExS.set (i := 4) hidx
    have ht := ogT_ev (ro := ro) (lc := lc.upd 4 (.ptr ab (24 * i))) (by simp [Locals.upd])
      (by simpa [Locals.upd] using h1) (by simpa [Locals.upd] using h2) ha (by omega) hk8 hkp
      hkb hkl hkt (hne.imp_right fun h => h _ (List.getElem_mem hlt)) hk64
    rw [List.drop_eq_getElem_cons hlt, List.find?_cons]
    cases hkeq : (es[i].1 == key) with
    | true =>
      rw [hkeq] at ht
      simp only
      have hek : es[i].1 = key := by simpa using hkeq
      refine ⟨_, i, vptr, vids, ExS.loop_ret (ExS.ite (bc := true) hc' rfl (ExS.seq hs
        (ExS.ite (bc := true) ht rfl (ExS.ret (vfree_evLoadPtrAt
          (evFieldVar (j := 4) (q := 24 * i) (by simp [Locals.upd]) ha (by omega)) ha hv16 hvp))))),
        rfl, hlt, ?_, ?_, hv16, hval, hvsub⟩
      · simp [hget, hek]
      · intro k kk hk hkj hkk heq
        omega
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
      have hkeq' : ¬ (es[i].1 = key) := by
        rw [beq_eq_false_iff_ne] at hkeq; exact hkeq
      split at hrec
      · obtain ⟨s', j, vp, vids, hx, hsm, hj, hgetj, hmin, h16j, hvj, hsub⟩ := hrec
        refine ⟨s', j, vp, vids, ExS.loop_next hbody (Or.inl rfl) hstep hx, hsm, hj, hgetj, ?_, h16j, hvj, hsub⟩
        intro k kk hk hkj hkk heq
        by_cases hki : k = i
        · subst hki
          rw [hkk] at hget; cases hget; exact hkeq' (by simpa using heq)
        · exact hmin k kk (by omega) hkj hkk heq
      · obtain ⟨s', hx, hsm⟩ := hrec
        exact ⟨_, ExS.loop_next hbody (Or.inl rfl) hstep hx, hsm⟩

theorem objGetMutN_body {ro : Bool} {m : Mem} {b o ab kb ko : Nat} {blk ablk kblk : Block}
    {es : List (Bytes × Value)} {ids : List Nat} {key : Bytes}
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (ht : Fld32 blk o 6) (h16 : Fld blk (o + 16) es.length)
    (hab : es ≠ [] → ab < 4294967295 ∧ m ab = some ablk ∧
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt m ab 0 es ids)
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ [])
    (hk64 : key.length < 18446744073709551616) :
    ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1, 2] [.ptr b o, .ptr kb ko, .int IntTy.u64 key.length], m, ro⟩
      Gen.tg3json_object_get_mut_n.body (.ret (some r)) s' ∧ s'.mem = m ∧
      ((r = .null ∧ (es.find? fun e => e.1 == key) = none) ∨
       ∃ ve j vp vids, r = .ptr vp 0 ∧ (es.find? fun e => e.1 == key) = some (key, ve) ∧
         es[j]? = some (key, ve) ∧ j < es.length ∧
         (∀ k kk, k < j → es[k]? = some kk → kk.1 ≠ key) ∧
         Fld ablk (24*j + 16) (ptrPack (.ptr vp 0)) ∧ ValAt m vp 0 ve vids ∧ (∀ x ∈ vids, x ∈ ids)) := by
  let lc := frameLocals [0, 1, 2] [Val.ptr b o, .ptr kb ko, .int IntTy.u64 key.length]
  have h0 : lc 0 = some (.ptr b o) := rfl
  have h1 : lc 1 = some (.ptr kb ko) := rfl
  have h2 : lc 2 = some (.int IntTy.u64 key.length) := rfl
  have htype : EvE Gen.prog ⟨lc, m, ro⟩ (notType 6) (boolVal false) :=
    EvE.bin (EvE.cast (vfree_evType h0 hm hlen ht) (vfree_cast_u32_self _ ht.2.2))
      (EvE.cast (EvE.const _) (vfree_cast_u32_i32 6 (by decide)))
      (evalBin_ne_u32 6 6 (by decide) (by decide))
  have hg : ExS Gen.prog ⟨lc, m, ro⟩ _ .normal ⟨lc, m, ro⟩ :=
    ExS.ite (bc := false) (a := .ret (some (.const .null))) (b := .skip)
      (EvE.lor_false (evLnotPtr (evVarAt (ro := ro) h0)) rfl htype (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hset3 := ExS.set (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3)
    (EvE.cast (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
  by_cases he : es = []
  · subst he
    have hv3 : EvE Gen.prog ⟨lc.upd 3 (.int IntTy.u64 0), m, ro⟩ (.var 3) (.int IntTy.u64 0) := EvE.var (by simp [Locals.upd])
    have h0' : (lc.upd 3 (.int IntTy.u64 0)) 0 = some (.ptr b o) := by simpa [Locals.upd] using h0
    have hc := aevLtU64 hv3 (vfree_evCount (rr := ro) h0' hm hlen h16) (by omega) h16.2.2
    have hex : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json_object_get_mut_n.body (.ret (some .null))
        ⟨(lc.upd 3 (.int IntTy.u64 0)), m, ro⟩ := by
      exact ExS.seq hg (ExS.seq (ExS.seq hset3 (ExS.loop_brk (ExS.ite (bc := false)
        (hc) rfl ExS.brk))) (ExS.ret (EvE.const _)))
    exact ⟨.null, _, hex, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨hab', ha, h8, hlist⟩ := hab he
    have hx := ogL_exs (ro := ro) hm hlen h16 hlist hab' ha h8 hkb hkl hkt hne hk64 es.length 0
      (lc.upd 3 (.int IntTy.u64 0)) (by omega) (by simpa [Locals.upd] using h0)
      (by simpa [Locals.upd] using h1) (by simpa [Locals.upd] using h2) (by simp [Locals.upd])
    rw [List.drop_zero] at hx
    split at hx
    · rename_i e hef
      obtain ⟨s', j, vp, vids, hx', hsm, hj, hgetj, hmin, h16j, hvj, hvsub⟩ := hx
      obtain ⟨ve, eeq⟩ : ∃ ve, e = (key, ve) := by
        have := List.find?_some hef
        simp only [beq_iff_eq] at this
        exact ⟨e.2, Prod.ext this rfl⟩
      subst eeq
      refine ⟨.ptr vp 0, s', ?_, hsm, Or.inr ⟨ve, j, vp, vids, rfl, hef, hgetj, hj,
        (fun k kk hkj hkk => hmin k kk (by omega) hkj hkk), h16j, hvj, hvsub⟩⟩
      exact ExS.seq hg (ExS.seq_ret (ExS.seq hset3 hx'))
    · rename_i hnone
      obtain ⟨s'', hx'', hsm''⟩ := hx
      refine ⟨.null, _, ?_, by rw [hsm''], Or.inl ⟨rfl, hnone⟩⟩
      exact ExS.seq hg (ExS.seq (ExS.seq hset3 hx'') (ExS.ret (EvE.const _)))

theorem objGetMutN_call {lc : Locals} {m : Mem} {b o ab kb ko : Nat} {blk ablk kblk : Block}
    {es : List (Bytes × Value)} {ids : List Nat} {key : Bytes}
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (ht : Fld32 blk o 6) (h16 : Fld blk (o + 16) es.length)
    (hab : es ≠ [] → ab < 4294967295 ∧ m ab = some ablk ∧
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) ∧ ObjListAt m ab 0 es ids)
    (hkb : m kb = some kblk) (hkl : ko + key.length ≤ kblk.length)
    (hkt : (kblk.drop ko).take key.length = key) (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ [])
    (hk64 : key.length < 18446744073709551616)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) :
    ∃ r, ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 4) 265 [.var 0, .var 1, .var 2]) .normal
      ⟨lc.upd 4 r, m, false⟩ ∧
      ((r = .null ∧ (es.find? fun e => e.1 == key) = none) ∨
       ∃ ve j vp vids, r = .ptr vp 0 ∧ (es.find? fun e => e.1 == key) = some (key, ve) ∧
         es[j]? = some (key, ve) ∧ j < es.length ∧
         (∀ k kk, k < j → es[k]? = some kk → kk.1 ≠ key) ∧
         Fld ablk (24*j + 16) (ptrPack (.ptr vp 0)) ∧ ValAt m vp 0 ve vids ∧ (∀ x ∈ vids, x ∈ ids)) := by
  obtain ⟨r, s', hs, hsm, hp⟩ := objGetMutN_body (ro := false) hm hlen ht h16 hab hkb hkl hkt hne hk64
  refine ⟨r, ?_, hp⟩
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, .var 1, .var 2]
      [.ptr b o, .ptr kb ko, .int IntTy.u64 key.length] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) (EvArgs.cons (evVarAt h2) EvArgs.nil))
  have hx := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 4) (f := 265)
    (fn := Gen.tg3json_object_get_mut_n) (s' := s') hargs rfl rfl hs
  rw [hsm] at hx
  exact hx


private def objGuardE : Expr :=
  .lor (.lor (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 6))
    (.un .lnot IntTy.i32 (.var 3))) (.un .lnot IntTy.i32 (.var 1))

private def objUnionField0 : Expr := vfUnion
private def objUnionU64 : Expr := .field vfUnion 0
private def objCountAddr : Expr := .field vfUnion 8
private def objCountLoad : Expr := vfCountE

private def objReserveSt : Stmt := .call (some 8) 254
  [objUnionU64, .const (.int IntTy.u64 24),
   .bin .add (some IntTy.u64) objCountLoad (.cast IntTy.u64 (.const (.int IntTy.i32 1))),
   objCountLoad]

private def objExistSt : Stmt :=
  .seq (.call none 110 [.var 4])
    (.seq (.call none 252 [.var 4, .var 3])
      (.seq (.call none 102 [.var 3]) rbRet1))

private def objItemsPtr : Expr := vfItemsE
private def objEntrySet : Stmt := .set 5 (.index objItemsPtr objCountLoad 24)

private def objStoreKey : Stmt := .store .ptr (.field (.var 5) 0) (.var 6)
private def objStoreKeyLen : Stmt := .store (.int IntTy.u64) (.field (.var 5) 8) (.var 2)
private def objStoreValPtr : Stmt := .store .ptr (.field (.var 5) 16) (.var 7)
private def objAllocVal : Stmt := .alloc (some 7) (.const (.int IntTy.u64 24))

private def objFailClean : Stmt :=
  .seq (.freeAny (.var 6))
    (.seq (.store .ptr (.field (.var 5) 0) (.const .null))
      (.seq (.store (.int IntTy.u64) (.field (.var 5) 8) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) rbRet0))

private def objNewFinish : Stmt :=
  .seq (.call none 252 [.load .ptr (.field (.var 5) 16), .var 3])
    (.seq (.call none 102 [.var 3])
      (.seq (.store (.int IntTy.u64) objCountAddr
        (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 objCountLoad)
          (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) rbRet1))

private def objAfterKey : Stmt :=
  .seq objStoreKeyLen
    (.seq objAllocVal
      (.seq objStoreValPtr
        (.seq (.ite (.un .lnot IntTy.i32 (.var 7)) objFailClean .skip) objNewFinish)))

private def objNewKeySt : Stmt :=
  .seq objReserveSt
    (.seq (.ite (.un .lnot IntTy.i32 (.var 8)) rbRet0 .skip)
      (.seq objEntrySet
        (.seq (.call (some 6) 253 [.var 1, .var 2])
          (.seq objStoreKey
            (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) rbRet0 .skip) objAfterKey)))))

private def objSetBody : Stmt :=
  .seq (.ite objGuardE rbRet0 .skip)
    (.seq (.call (some 4) 265 [.var 0, .var 1, .var 2])
      (.seq (.ite (.var 4) objExistSt .skip) objNewKeySt))


private theorem objSetN_body : Gen.tg3json_object_set_take_n.body = objSetBody := rfl




private theorem objGuard_pass {lc : Locals} {m : Mem} {b o kb ko s so : Nat} {blk : Block}
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) (ht : Fld32 blk o 6)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h3 : lc 3 = some (.ptr s so)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ite objGuardE rbRet0 .skip) .normal ⟨lc, m, false⟩ := by
  have htype : EvE Gen.prog ⟨lc, m, false⟩ (notType 6) (boolVal false) :=
    EvE.bin (EvE.cast (vfree_evType h0 hm hlen ht) (vfree_cast_u32_self _ ht.2.2))
      (EvE.cast (EvE.const _) (vfree_cast_u32_i32 6 (by decide)))
      (evalBin_ne_u32 6 6 (by decide) (by decide))
  have hg : EvE Gen.prog ⟨lc, m, false⟩ objGuardE (boolVal false) :=
    EvE.lor_false (EvE.lor_false (EvE.lor_false (evLnotPtr (evVarAt (ro := false) h0)) rfl
      htype (truthy_boolVal false)) (truthy_boolVal false)
      (evLnotPtr (evVarAt (ro := false) h3)) (truthy_boolVal false))
      (truthy_boolVal false) (evLnotPtr (evVarAt (ro := false) h1)) (truthy_boolVal false)
  exact ExS.ite (bc := false) hg (truthy_boolVal false) ExS.skip

private theorem copyValueRaw_dst0 (lc : Locals) (m : Mem) (db od s so : Nat) (dblk sblk : Block) (e0 : Expr)
    (he0 : EvE Gen.prog ⟨lc, m, false⟩ e0 (.ptr db od)) (h3 : lc 3 = some (.ptr s so))
    (hmd : m db = some dblk) (hms : m s = some sblk)
    (hdo : od + 24 ≤ dblk.length) (hso : so + 24 ≤ sblk.length)
    (hdisj : db ≠ s ∨ od + 24 ≤ so ∨ so + 24 ≤ od) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 252 [e0, .var 3]) .normal
      ⟨lc, m.upd db (splice dblk od ((sblk.drop so).take 24)), false⟩ := by
  have hc := copy_value_raw_correct (frameLocals [0, 1] [.ptr db od, .ptr s so]) m db od s so dblk sblk
    rfl rfl hmd hms hdo hso hdisj
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [e0, .var 3] [.ptr db od, .ptr s so] :=
    EvArgs.cons he0 (EvArgs.cons (EvE.var h3) EvArgs.nil)
  exact ExS.call (f := 252) (fn := Gen.tg3json__copy_value_raw) hargs rfl rfl hc (Or.inl rfl)

private theorem objExistSt_exs (lc : Locals) (m : Mem) (vp s so : Nat) (ve v : Value)
    (vids children : List Nat) (src : Block)
    (h3 : lc 3 = some (.ptr s so)) (h4 : lc 4 = some (.ptr vp 0))
    (hv : ValAt m vp 0 ve vids) (hv_src : ValAt m s so v children)
    (hs : m s = some src) (hsrc : so + 24 ≤ src.length)
    (hsm : s ≠ allocMetaBlockId)
    (hps : vp ≠ s) (hsv : s ∉ vids)
    (hcd : ∀ x ∈ children, x ≠ vp ∧ x ∉ vids ∧ x ≠ s) :
    ∃ out, ExS Gen.prog ⟨lc, m, false⟩ objExistSt (.ret (some (.int IntTy.i32 1))) ⟨lc, out, false⟩ ∧
      ValAt out s so .null [] ∧ ValAt out vp 0 v children ∧
      (∀ x, x ≠ vp → x ∉ vids → x ≠ s → out x = m x) := by
  have hvpmeta : vp ≠ allocMetaBlockId := valAt_meta' hv
  obtain ⟨vpb, hvpb, hvpblen⟩ := valAt_blk24' hv
  obtain ⟨m1, hvfEx, hvfPost⟩ := value_free_call lc m vp 0 ve vids (.var 4) (EvE.var h4) hvpmeta hv
  obtain ⟨hnull1, ⟨blk0, blk1, hmblk0, hmblk1, hblen1, hdrop1, htake1⟩,
    hidsnone, hframe, _, _⟩ := hvfPost
  have hblk0eq : blk0 = vpb := by rw [hmblk0] at hvpb; cases hvpb; rfl
  subst hblk0eq
  have hlen1 : 24 ≤ blk1.length := by omega
  have hframe' (x : Nat) (hxp : x ≠ vp) (hxv : x ∉ vids) : m1 x = m x :=
    hframe x hxp hxv
  have hms1 : m1 s = some src := by rw [hframe' s (Ne.symm hps) hsv]; exact hs
  let m2 := m1.upd vp (splice blk1 0 ((src.drop so).take 24))
  have hms2 : m2 s = some src := by simp [m2, Mem.upd, Ne.symm hps, hms1]
  have hmvp2 : m2 vp = some (splice blk1 0 ((src.drop so).take 24)) := by simp [m2, Mem.upd]
  let out := initValueMem m2 s so src
  have hcopy : ExS Gen.prog ⟨lc, m1, false⟩ (.call none 252 [.var 4, .var 3]) .normal
      ⟨lc, m2, false⟩ :=
    copyValueRaw_dst0 lc m1 vp 0 s so blk1 src (.var 4) (EvE.var h4) h3
      hmblk1 hms1 hlen1 hsrc (Or.inl hps)
  have hinit := init_value_call lc m2 s so src (.var 3) (EvE.var h3) hms2 hsrc hsm
  have hseq : ExS Gen.prog ⟨lc, m, false⟩ objExistSt
      (.ret (some (.int IntTy.i32 1))) ⟨lc, out, false⟩ := by
    have : out = initValueMem m2 s so src := rfl
    exact ExS.seq hvfEx (ExS.seq hcopy (ExS.seq hinit (ExS.ret (EvE.const _))))
  have hout_s : ValAt out s so .null [] := init_value_ValAt_null hms2 hsrc hsm
  have hout_m : m2 vp = some (splice blk1 0 ((src.drop so).take 24)) := hmvp2
  have hmv_out : out vp = some (splice blk1 0 ((src.drop so).take 24)) := by
    simp [out, initValueMem, Mem.upd, hps, hout_m]
  have hc24 : ((src.drop so).take 24).length = 24 := by simp; omega
  have ht24 : ((splice blk1 0 ((src.drop so).take 24)).drop 0).take 24 =
      (src.drop so).take 24 := by
    rw [List.drop_zero, show splice blk1 0 ((src.drop so).take 24) =
      ((src.drop so).take 24) ++ blk1.drop (0 + ((src.drop so).take 24).length) by simp [splice]]
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hlen_s : (splice blk1 0 ((src.drop so).take 24)).length = blk1.length :=
    splice_length blk1 0 ((src.drop so).take 24) (by rw [hc24]; omega)
  have hout_vp : ValAt out vp 0 v children := by
    refine hv_src.relocate (b' := vp) (dest := 0) (blk := src)
      (blk' := splice blk1 0 ((src.drop so).take 24)) hs hmv_out ht24 (by omega) hvpmeta ?_ ?_
    · intro hin
      exact (hcd vp hin).1 rfl
    · intro x hx
      obtain ⟨hxp, hxv, hxs⟩ := hcd x hx
      simp only [out, initValueMem, m2, Mem.upd]
      rw [if_neg hxs, if_neg hxp]
      exact hframe' x hxp hxv
  refine ⟨out, hseq, hout_s, hout_vp, ?_⟩
  intro x hxp hxv hxs
  simp only [out, initValueMem, m2, Mem.upd]
  rw [if_neg hxs, if_neg hxp]
  exact hframe' x hxp hxv


private theorem objNewValueFinish (lc : Locals) (m : Mem) (b o d n dnew s so : Nat)
    (dcur src dinit u : Block) (v : Value) (srcIds : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (h3 : lc 3 = some (.ptr s so))
    (h5 : lc 5 = some (.ptr d (24*n))) (h7 : lc 7 = some (.ptr dnew 0))
    (hd : m d = some dcur) (hb : m b = some u) (hdd : m dnew = some dinit)
    (hdlen : dinit.length = 24) (hs : m s = some src) (hv_src : ValAt m s so v srcIds)
    (hsrc : so + 24 ≤ src.length) (hsm : s ≠ allocMetaBlockId)
    (hdb : d ≠ b) (hdnewb : dnew ≠ b) (hdnews : dnew ≠ s) (hdnewd : dnew ≠ d)
    (hsd : s ≠ d) (hsb : s ≠ b) (hdnew_src : dnew ∉ srcIds)
    (hsrc_ne : ∀ x ∈ srcIds, x ≠ d ∧ x ≠ dnew ∧ x ≠ b ∧ x ≠ s)
    (hlen_u : o + 24 ≤ u.length) (ht16 : Fld u (o+16) n)
    (hsize : 24*(n+1) ≤ dcur.length) (hdnew_lt : dnew < 4294967295)
    (hn64 : n + 1 < 18446744073709551616) :
    let afterStore := m.upd d (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0))))
    let mcp := afterStore.upd dnew (splice dinit 0 ((src.drop so).take 24))
    let cleared := initValueMem mcp s so src
    let out := cleared.upd b (splice u (o+16) (encodeLE 8 (n+1)))
    ExS Gen.prog ⟨lc, afterStore, false⟩ objNewFinish
      (.ret (some (.int IntTy.i32 1))) ⟨lc, out, false⟩ ∧
    out d = some (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))) ∧
    out b = some (splice u (o+16) (encodeLE 8 (n+1))) ∧
    ValAt out s so .null [] ∧ ValAt out dnew 0 v srcIds ∧
    (∀ x, x ≠ d → x ≠ dnew → x ≠ b → x ≠ s → out x = m x) := by
  intro afterStore mcp cleared out
  have hdnew_meta : dnew ≠ allocMetaBlockId := by
    have h32 : dnew < 4294967296 := by omega
    unfold allocMetaBlockId
    omega
  have hdur_len : (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))).length = dcur.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hafter_d : afterStore d = some (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))) := by
    simp [afterStore, Mem.upd]
  have hafter_dnew : afterStore dnew = some dinit := by
    simp only [afterStore, Mem.upd]
    rw [if_neg hdnewd]
    exact hdd
  have haddr0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 5) 16) (.ptr d (24*n+16)) :=
    evFieldVar (o := 16) h5 hd (by omega)
  have hst0 := exsStorePtrAt haddr0 (EvE.var h7) (ro := false) rfl hd
    (by omega : 24*n+16 + 8 ≤ dcur.length)
  have hloaded : Fld (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))) (24*n+16)
      (ptrPack (.ptr dnew 0)) :=
    Fld.splice_same (by omega) (ptrPack_lt2 hdnew_lt (by decide))
  have haddr1 : EvE Gen.prog ⟨lc, afterStore, false⟩ (.field (.var 5) 16) (.ptr d (24*n+16)) :=
    evFieldVar (o := 16) h5 hafter_d (by rw [hdur_len]; omega)
  have he_load : EvE Gen.prog ⟨lc, afterStore, false⟩
      (.load .ptr (.field (.var 5) 16)) (.ptr dnew 0) :=
    vfree_evLoadPtrAt haddr1 hafter_d hloaded hdnew_lt
  have hafter_s : afterStore s = some src := by
    simp [afterStore, Mem.upd, hsd, Ne.symm hsd, hs]
  have hcopy := copyValueRaw_dst0 lc afterStore dnew 0 s so dinit src
    (.load .ptr (.field (.var 5) 16)) he_load h3 hafter_dnew hafter_s (by rw [hdlen]; omega)
    hsrc (Or.inl hdnews)
  have hmcp_s : mcp s = some src := by
    simp [mcp, afterStore, Mem.upd, hsd, Ne.symm hsd, hdnews, Ne.symm hdnews, hs]
  have hmcp_b : mcp b = some u := by
    simp [mcp, afterStore, Mem.upd, hdb, Ne.symm hdb, hsd, Ne.symm hsd, hdnewb, Ne.symm hdnewb, hb]
  have hinit := init_value_call lc mcp s so src (.var 3) (EvE.var h3) hmcp_s hsrc hsm
  have hnull : ValAt cleared s so .null [] := init_value_ValAt_null hmcp_s hsrc hsm
  have hout_s : ValAt out s so .null [] := by
    refine ValAt.congr hnull (by simp [out, Mem.upd, hsb, Ne.symm hsb]) (by intro x hx; simp at hx)
  have hcleared_b : cleared b = some u := by
    simp [cleared, initValueMem, Mem.upd, hsb, Ne.symm hsb, hmcp_b]
  have ha := evField8Chain (rr := false) (o := 8) h0 hcleared_b (by omega)
  have he := aevCastU64 (aevAddU64 (aevCastU64 (evLoadFld ha hcleared_b ht16) (by omega))
    (aevCastU64 (sbA_c64 _ 1 (by decide)) (by decide)) (by omega) (by decide) hn64) hn64
  have hst_cnt := exsStoreU64At ha he (ro := false) rfl hcleared_b (by omega)
  have hseq : ExS Gen.prog ⟨lc, afterStore, false⟩ objNewFinish
      (.ret (some (.int IntTy.i32 1))) ⟨lc, out, false⟩ := by
    exact ExS.seq hcopy (ExS.seq hinit (ExS.seq hst_cnt (ExS.ret (EvE.const _))))
  have hc24 : ((src.drop so).take 24).length = 24 := by simp; omega
  have hmv_out : out dnew = some (splice dinit 0 ((src.drop so).take 24)) := by
    simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, hdnews, hdnewb, hsd, hdb, Ne.symm hdnews, Ne.symm hdnewb, Ne.symm hsd, Ne.symm hdb]
  have ht24 : ((splice dinit 0 ((src.drop so).take 24)).drop 0).take 24 =
      (src.drop so).take 24 := by
    rw [List.drop_zero, show splice dinit 0 ((src.drop so).take 24) =
      ((src.drop so).take 24) ++ dinit.drop (0 + ((src.drop so).take 24).length) by simp [splice]]
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  have hlen_dnew : (splice dinit 0 ((src.drop so).take 24)).length = dinit.length :=
    splice_length dinit 0 ((src.drop so).take 24) (by rw [hc24, hdlen]; omega)
  have hout_dnew : ValAt out dnew 0 v srcIds := by
    refine hv_src.relocate (b' := dnew) (dest := 0) (blk := src)
      (blk' := splice dinit 0 ((src.drop so).take 24)) hs hmv_out ht24 (by simp [hlen_dnew, hdlen]) hdnew_meta ?_ ?_
    · exact hdnew_src
    · intro x hx
      obtain ⟨h1, h2, h3', h4⟩ := hsrc_ne x hx
      simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, h1, h2, h3', h4, Ne.symm h1, Ne.symm h2, Ne.symm h3', Ne.symm h4]
  have hout_d2 : out d = some (splice dcur (24*n+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))) := by
    simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, hsd, Ne.symm hsd, hdnews, hdb, Ne.symm hdb, hsb, hdnewd]
    intro h; exact (Ne.symm hdnewd h).elim
  have hout_b2 : out b = some (splice u (o+16) (encodeLE 8 (n+1))) := by
    simp [out, Mem.upd]
  refine ⟨hseq, hout_d2, hout_b2, hout_s, hout_dnew, ?_⟩
  intro x hxd hxdn hxb hxs
  simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, hxd, hxdn, hxb, hxs, Ne.symm hxd, Ne.symm hxdn, Ne.symm hxb, Ne.symm hxs]


private theorem nd_new_all {d nb dnew : Nat} {eids srcIds : List Nat}
    (he : eids.Nodup) (hs : srcIds.Nodup)
    (hd1 : d ∉ eids) (hd2 : d ∉ srcIds) (hd3 : nb ∉ eids) (hd4 : dnew ∉ eids)
    (hn1 : nb ∉ srcIds) (hn2 : dnew ∉ srcIds)
    (hcross : ∀ x ∈ eids, x ∉ srcIds)
    (hdisj : d ≠ nb ∧ d ≠ dnew ∧ nb ≠ dnew) :
    (d :: (eids ++ (nb :: (dnew :: (srcIds ++ []))))).Nodup := by
  simp only [List.append_nil] at *
  simp [List.nodup_append, List.nodup_cons] at he hs ⊢
  grind only

private theorem nd_tail_replace {P : List Nat} {kb vp : Nat} {oldIds newIds S : List Nat}
    (h : ((P ++ (kb :: (vp :: (oldIds ++ [])))) ++ S).Nodup)
    (hnew : newIds.Nodup)
    (hknew : kb ∉ newIds) (hvnew : vp ∉ newIds)
    (hd : ∀ x ∈ newIds, x ∉ P ∧ x ∉ S) :
    ((P ++ (kb :: (vp :: (newIds ++ [])))) ++ S).Nodup := by
  have hnew' := hnew
  simp [List.nodup_append, List.nodup_cons] at h hnew' ⊢
  grind only

private theorem mem_not_of_nodup {A B : List Nat} (h : (A ++ B).Nodup) :
    ∀ x ∈ A, x ∉ B := by
  intro x hx hxb
  exact (List.nodup_append.mp h).2.2 x hx x hxb rfl


private theorem allocStep_none_mem {m m1 : Mem} {size : Nat}
    (h : allocStep m size = .ok (none, m1)) : m1 = m := by
  unfold allocStep at h
  split at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl

private theorem allocStep_some_frame {m m1 : Mem} {size id : Nat}
    (h : allocStep m size = .ok (some id, m1)) :
    ∀ x, x ≠ id → x ≠ allocMetaBlockId → m1 x = m x := by
  unfold allocStep at h
  cases hrm : readAllocMeta m with
  | none => rw [hrm] at h; cases h
  | some pair =>
    obtain ⟨next, rem⟩ := pair
    rw [hrm] at h
    simp only at h
    by_cases hcond : size > rem ∨ 4294967296 ≤ next ∨ next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨ (m next).isSome
    · rw [if_pos hcond] at h; cases h
    · rw [if_neg hcond] at h
      cases h
      intro x hx hmeta
      simp [Mem.upd, writeAllocMeta, hx, hmeta]

private theorem allocStep_some_lt {m m1 : Mem} {size id : Nat}
    (h : allocStep m size = .ok (some id, m1)) : id < 4294967295 ∧ m id = none ∧
      m1 id = some (List.replicate size 0) := by
  obtain ⟨h1, h2, h3⟩ := allocStep_success_block h
  exact ⟨h2, h1, h3⟩
private theorem evLnot_i32_one {lc : Locals} {m : Mem} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.int IntTy.i32 1)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 a) (boolVal false) :=
  EvE.un ha (by simp [evalUn, truthy, boolVal])

private theorem evLnot_i32_zero {lc : Locals} {m : Mem} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.int IntTy.i32 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 a) (boolVal true) :=
  EvE.un ha (by simp [evalUn, truthy, boolVal])

private theorem objUnionU64_ev {lc : Locals} {m : Mem} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ objUnionU64 (.ptr b (o+8)) :=
  evField8Chain (o := 0) h0 hm (by omega)

private theorem objCountAddr_ev {lc : Locals} {m : Mem} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ objCountAddr (.ptr b (o+16)) :=
  evField8Chain (o := 8) h0 hm (by omega)

private theorem objReserve_exs (lc : Locals) (m : Mem) (b o n : Nat)
    (blk : Block) (ptr : Val)
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hbm : b ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (h8 : Fld blk (o+8) (ptrPack ptr))
    (h16 : Fld blk (o+16) n)
    (hn : n+1 < 18446744073709551616) (hmul : 24*n < 18446744073709551616)
    (hold : (ptr = .null ∧ n = 0) ∨ ∃ d data, ptr = .ptr d 0 ∧ d < 4294967295 ∧
      m d = some data ∧ 24*n ≤ data.length ∧ b ≠ d ∧ d ≠ allocMetaBlockId) :
    ∃ r mid nc d data, ExS Gen.prog ⟨lc, m, false⟩ objReserveSt .normal
      ⟨lc.upd 8 r, mid, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ mid = m) ∨
       (r = .int IntTy.i32 1 ∧ m d = none ∧ d < stackBlockBase ∧ d ≠ allocMetaBlockId ∧
        mid d = some data ∧ data.length = 24*nc ∧ n + 1 ≤ nc ∧
        mid b = some (splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))) ∧
        (∀ ob oblk, ptr = .ptr ob 0 → m ob = some oblk → 24*n ≤ oblk.length →
          mid ob = none ∧ data.take (24*n) = oblk.take (24*n)) ∧
        (ptr = .null → data = List.replicate (24*nc) 0) ∧
        (∀ x, x ≠ b → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
          mid x = m x))) := by
  have hcount : EvE Gen.prog ⟨lc,m,false⟩ objCountLoad (.int IntTy.u64 n) :=
    vfree_evCount h0 hm hlen h16
  have hadd := aevAddU64 hcount (sbA_c64 _ 1 (by decide)) (by omega) (by decide) hn
  have ha := EvArgs.cons (objUnionU64_ev h0 hm hlen)
    (EvArgs.cons (EvE.const (.int IntTy.u64 24)) (EvArgs.cons hadd (EvArgs.cons hcount EvArgs.nil)))
  let l := frameLocals [0,1,2,3] [.ptr b (o+8),.int IntTy.u64 24,.int IntTy.u64 (n+1),.int IntTy.u64 n]
  obtain ⟨_,r,nc,mid,hx,_,hnc,_,hp⟩ := reserve_bytes_grow_correct l m b (o+8) 24 (n+1)
    n blk ptr rfl rfl rfl rfl hm (by omega) h8 (by decide) hn (by omega) hmul
    (hold.imp_left And.left) hbm (by omega)
  have call : ExS Gen.prog ⟨lc, m, false⟩ objReserveSt .normal
      ⟨lc.upd 8 r, mid, false⟩ :=
    ExS.call_dst (d := 8) (f := 254) (fn := Gen.tg3json__reserve_bytes) ha rfl rfl hx
  rcases hp with ⟨hr0, hmeq⟩ | ⟨d,data,rfl,hfresh,low,hmeta,hd,hl,hnull,hcopy,⟨t,hm',_,ht'⟩,hframe⟩
  · subst mid
    subst r
    exact ⟨.int IntTy.i32 0, m, nc, 0, [], ExS.call_dst (d := 8) (f := 254)
      (fn := Gen.tg3json__reserve_bytes) ha rfl rfl hx, Or.inl ⟨rfl, rfl⟩⟩
  · have hmidb : mid b = some (splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))) := by
      rw [hm] at hm'
      cases hm'
      exact ht'
    have hcopyT : ∀ ob oblk, ptr = .ptr ob 0 → m ob = some oblk → 24*n ≤ oblk.length →
        mid ob = none ∧ data.take (24*n) = oblk.take (24*n) := by
      intro ob oblk hpo hob hfit
      obtain ⟨h1, h2⟩ := hcopy ob oblk hpo hob hfit
      refine ⟨h1, ?_⟩
      rw [h2, List.take_append_of_le_length (by simp [hfit]), List.take_take, Nat.min_self]
    have hcall : ExS Gen.prog ⟨lc, m, false⟩ objReserveSt .normal
        ⟨lc.upd 8 (.int IntTy.i32 1), mid, false⟩ :=
      ExS.call_dst (d := 8) (f := 254) (fn := Gen.tg3json__reserve_bytes) ha rfl rfl hx
    exact ⟨_, mid, nc, d, data, hcall,
      Or.inr ⟨rfl, hfresh, low, hmeta, hd, hl, hnc, hmidb, hcopyT, hnull, hframe⟩⟩

private theorem objFailClean_exs (lc : Locals) (m : Mem) (d n nb : Nat)
    (dcur kblk : Block) (h5 : lc 5 = some (.ptr d (24*n))) (h6 : lc 6 = some (.ptr nb 0))
    (hd : m d = some dcur) (hnb : m nb = some kblk) (hnbm : nb ≠ allocMetaBlockId)
    (hnd : d ≠ nb) (hlen : 24*n + 16 ≤ dcur.length) :
    ∃ out, ExS Gen.prog ⟨lc, m, false⟩ objFailClean (.ret (some (.int IntTy.i32 0)))
      ⟨lc, out, false⟩ ∧
      out nb = none ∧ (∃ bfin, out d = some bfin ∧ bfin.length = dcur.length ∧
        bfin.take (24*n) = dcur.take (24*n)) ∧
      (∀ x, x ≠ nb → x ≠ d → out x = m x) := by
  have hf : ExS Gen.prog ⟨lc, m, false⟩ (.freeAny (.var 6)) .normal
      ⟨lc, m.erase nb, false⟩ := ExS.freeAny (EvE.var h6) rfl hnbm hnb
  let m1 := m.erase nb
  have hd1 : m1 d = some dcur := by simp [m1, Mem.erase, hnd, hd]
  have ha1 : EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 5) 0) (.ptr d (24*n)) := by
    simpa using (evFieldVar (o := 0) h5 hd1 (by omega : 24*n + 0 ≤ dcur.length))
  have hs1 := exsStorePtrAt ha1 (EvE.const .null) (ro := false) rfl hd1 (by omega)
  let b1 := splice dcur (24*n) (encodeLE 8 (ptrPack Val.null))
  have hm2 : (m1.upd d b1) d = some b1 := by simp [Mem.upd]
  have hd2 : (m1.upd d b1) d = some b1 := hm2
  have ha2 : EvE Gen.prog ⟨lc, m1.upd d b1, false⟩ (.field (.var 5) 8) (.ptr d (24*n+8)) :=
    evFieldVar (o := 8) (by simpa using h5) hd2 (by
      have hl1 : b1.length = dcur.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
      rw [hl1]; omega)
  have hs2 := exsStoreU64At ha2 (sbA_c64 _ 0 (by decide)) (ro := false) rfl hd2 (by
    have hl1 : b1.length = dcur.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    rw [hl1]; omega)
  let b2 := splice b1 (24*n+8) (encodeLE 8 0)
  let out := (m1.upd d b1).upd d b2
  have hseq : ExS Gen.prog ⟨lc, m, false⟩ objFailClean (.ret (some (.int IntTy.i32 0)))
      ⟨lc, out, false⟩ := by
    exact ExS.seq hf (ExS.seq hs1 (ExS.seq hs2 (ExS.ret (EvE.const _))))
  refine ⟨out, hseq, ?_, ?_, ?_⟩
  · simp [out, m1, Mem.upd, Mem.erase, Ne.symm hnd]
  · refine ⟨b2, by simp [out, Mem.upd], ?_, ?_⟩
    · have hl1 : b1.length = dcur.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
      have hl2 : b2.length = b1.length := splice_length _ _ _ (by rw [encodeLE_length, hl1]; omega)
      omega
    · have ht1 : b1.take (24*n) = dcur.take (24*n) :=
        splice_take_of_le' dcur (24*n) (24*n) _ (by omega) (by omega)
      have ht2 : b2.take (24*n) = b1.take (24*n) :=
        splice_take_of_le' b1 (24*n+8) (24*n) _ (by omega) (by
          have hl1 : b1.length = dcur.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
          omega)
      exact ht2.trans ht1
  · intro x hxnb hxd
    simp only [out, m1, Mem.upd, Mem.erase]
    rw [if_neg hxd, if_neg hxd, if_neg hxnb]

/-- Explicit storage, including a reserved but empty buffer on failure. -/
def ObjLayout (m : Mem) (b o : Nat) (es : List (Bytes × Value)) (ptr : Val) (ids : List Nat) : Prop :=
  ∃ blk, m b = some blk ∧ b ≠ allocMetaBlockId ∧ o + 24 ≤ blk.length ∧
    Fld32 blk o 6 ∧ Fld blk (o + 8) (ptrPack ptr) ∧ Fld blk (o + 16) es.length ∧
    ObjStorage m ptr es ids

private theorem postReserveObjFields {m out : Mem} {b o d : Nat} {blk bfin : Block}
    {data : Block} {ptr : Val} {es : List (Bytes × Value)} {eids_old : List Nat}
    (hlen : o + 24 ≤ blk.length) (ht : Fld32 blk o 6) (h16 : Fld blk (o+16) es.length)
    (hbm : b ≠ allocMetaBlockId) (hold : ObjStorage m ptr es eids_old)
    (hdb : d < 4294967295) (hdm : d ≠ allocMetaBlockId) (hmd0 : m d = none)
    (houtb : out b = some (splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))))
    (houtd : out d = some bfin) (hblen : bfin.length = data.length)
    (hdata_len : 24*(es.length+1) ≤ data.length)
    (hbtake : bfin.take (24*es.length) = data.take (24*es.length))
    (hcopy : ∀ ob oblk, ptr = .ptr ob 0 → m ob = some oblk → 24*es.length ≤ oblk.length →
      data.take (24*es.length) = oblk.take (24*es.length))
    (hkeep : ∀ x ∈ eids_old, out x = m x) :
    ObjLayout out b o es (.ptr d 0) eids_old := by
  let u := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))
  have hulen : u.length = blk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hut : Fld32 u o 6 :=
    Fld32.splice_other ht (by rw [encodeLE_length]; omega) (.inl (by omega))
  have hu8 : Fld u (o+8) (ptrPack (.ptr d 0)) :=
    Fld.splice_same (by omega) (ptrPack_lt2 hdb (by decide))
  have hu16 : Fld u (o+16) es.length := Fld.splice_other h16
    (by rw [encodeLE_length]; omega) (.inr (by rw [encodeLE_length]; omega))
  have hstore : ObjListAt out d 0 es eids_old ∧ 24*es.length ≤ bfin.length := by
    rcases hold with ⟨hp, he, _⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
    · subst he
      rename_i hi
      subst eids_old
      exact ⟨.nil, by omega⟩
    · have hcopy' := hcopy a old hp hma (by omega)
      have htake : bfin.take (24*es.length) = old.take (24*es.length) := hbtake.trans hcopy'
      have hlist' := ObjListAt.move hma houtd htake (by omega) hlist (by omega) ?_ hkeep
      · exact ⟨hlist', by omega⟩
      · intro hmem
        have hsome := hlist.ids_live d hmem
        rw [hmd0] at hsome
        simp at hsome
  obtain ⟨hlist2, hlen2⟩ := hstore
  exact ⟨u, houtb, hbm, by rw [hulen]; omega, hut, hu8, hu16,
    Or.inr ⟨d, bfin, rfl, hdb, houtd, hlen2, hlist2⟩⟩




theorem valAt_object_of_ne_nil {m : Mem} {b o ab : Nat} {blk : Block}
    {L : List (Bytes × Value)} {eids : List Nat}
    (hL : L ≠ []) (hbm : m b = some blk) (hb : b ≠ allocMetaBlockId)
    (hlen : o + 24 ≤ blk.length) (ht : Fld32 blk o 6)
    (hab : ab < 4294967295) (habb : ab ≠ b) (habm : ab ≠ allocMetaBlockId)
    (hablk : ∃ ablk, m ab = some ablk ∧ 24 * L.length ≤ ablk.length)
    (h8 : Fld blk (o+8) (ptrPack (.ptr ab 0))) (h16 : Fld blk (o+16) L.length)
    (hlist : ObjListAt m ab 0 L eids) (hnd : (ab :: eids).Nodup) (hbn : b ∉ ab :: eids) :
    ValAt m b o (.object L) (ab :: eids) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons e es => exact .object_cons hbm hb hlen ht hab habb habm hablk h8 h16 hlist hnd hbn

private def objAfterReserveSt : Stmt :=
  .seq objEntrySet
    (.seq (.call (some 6) 253 [.var 1, .var 2])
      (.seq objStoreKey
        (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) rbRet0 .skip) objAfterKey)))

private theorem objNewKeySt_split : objNewKeySt =
    .seq objReserveSt
      (.seq (.ite (.un .lnot IntTy.i32 (.var 8)) rbRet0 .skip) objAfterReserveSt) := rfl

/-- On successful insertion or replacement the new tree can own only
    previously owned blocks or fresh heap blocks. Disjoint live blocks
    retain their contents. -/
structure ObjectEffect (m out : Mem) (b s : Nat) (old owned : List Nat) : Prop where
  origin : ∀ x ∈ owned, x ∈ old ∨ (x < stackBlockBase ∧ m x = none)
  unchanged : ∀ x, ((m x).isSome ∨ x ∉ owned) → x ≠ b → x ≠ s →
    x ≠ allocMetaBlockId → x ∉ old → out x = m x

theorem ObjectEffect.frame {m out : Mem} {b s : Nat} {old owned : List Nat}
    (h : ObjectEffect m out b s old owned) (x : Nat) (live : (m x).isSome) :
    x ≠ b → x ≠ s → x ≠ allocMetaBlockId → x ∉ old → out x = m x :=
  h.unchanged x (.inl live)

def InsertFailure (m out : Mem) (b o : Nat) (es : List (Bytes × Value))
    (ptr : Val) (ids : List Nat) : Prop :=
  ∃ p, ObjLayout out b o es p ids ∧
    (p = ptr ∨ ∃ d, p = .ptr d 0 ∧ d < stackBlockBase ∧ m d = none) ∧
    ∀ x, (m x).isSome → x ≠ b → x ≠ allocMetaBlockId → x ∉ reserveOldIds ptr → out x = m x

theorem InsertFailure.fields {m out : Mem} {b o : Nat} {es : List (Bytes × Value)}
    {ptr : Val} {ids : List Nat} (h : InsertFailure m out b o es ptr ids) : ObjFieldsAt out b o es := by
  obtain ⟨p,⟨blk,rep⟩,_⟩ := h
  exact ⟨blk,p,ids,rep⟩

private theorem objAfterReserve_exs (lc : Locals) (origm m : Mem) (b o s so d : Nat)
    (key : Bytes) (es : List (Bytes × Value)) (v : Value)
    (blk src kblk data : Block) (ptr : Val) (ids : List Nat) (children : List Nat)
    (kb ko : Nat)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) (h3 : lc 3 = some (.ptr s so))
    (hmk_b : m kb = some kblk)
    (hmo_b : origm b = some blk) (hmo_s : origm s = some src)
    (hmd0 : origm d = none) (hmkb : origm kb = some kblk)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length) (hkl : ko + key.length ≤ kblk.length) (hn64 : es.length + 1 < 18446744073709551616)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hkt : (kblk.drop ko).take key.length = key)
    (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hold : ObjStorage origm ptr es ids)
    (hv_src : ValAt origm s so v children)
    (hso : s ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hnone : (es.find? fun e => e.1 == key) = none)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr)
    (hmb : m b = some (splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))))
    (hmd : m d = some data) (hdata_len : 24*(es.length+1) ≤ data.length)
    (dLow : d < stackBlockBase) (hdm : d ≠ allocMetaBlockId)
    (hcopy : ∀ ob oblk, ptr = .ptr ob 0 → origm ob = some oblk → 24*es.length ≤ oblk.length →
      data.take (24*es.length) = oblk.take (24*es.length))
    (hframe : ∀ x, x ≠ b → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
      m x = origm x) :
    ∃ lf r out, ExS Gen.prog ⟨lc, m, false⟩ objAfterReserveSt (.ret (some r)) ⟨lf, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ InsertFailure origm out b o es ptr ids ∧ ValAt out s so v children) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = origm kb) ∧
          ObjectEffect origm out b s (reserveOldIds ptr ++ (ids ++ children)) outIds)) := by
  have hdb : d < 4294967295 := Nat.lt_trans dLow (by decide)
  have hbd : b ≠ d := by intro e; subst e; rw [hmo_b] at hmd0; cases hmd0
  have hsd : s ≠ d := by intro e; subst e; rw [hmo_s] at hmd0; cases hmd0
  have hx_ne_d {x : Nat} (hlive : (origm x).isSome) : x ≠ d := by
    intro heq; subst x; rw [hmd0] at hlive; simp at hlive
  have hids_live0 : ∀ x ∈ ids, (origm x).isSome := by
    intro x hx
    rcases hold with ⟨hp, he, hids_eq⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
    · simp [hids_eq] at hx
    · exact hlist.ids_live x hx
  let t := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))
  have htlen : t.length = blk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have ht8 : Fld t (o+8) (ptrPack (.ptr d 0)) :=
    Fld.splice_same (by omega) (ptrPack_lt2 hdb (by decide))
  have ht16 : Fld t (o+16) es.length := Fld.splice_other h16
    (by rw [encodeLE_length]; omega) (.inr (by rw [encodeLE_length]; omega))
  have hmbt : m b = some t := hmb
  have hidx : EvE Gen.prog ⟨lc, m, false⟩ (.index objItemsPtr objCountLoad 24)
      (.ptr d (24*es.length)) := by
    refine EvE.index (vfree_evItems h0 hmbt (by omega) ht8 hdb)
      (vfree_evCount h0 hmbt (by omega) ht16) ?_
    simp [IntTy.u64, ptrAddN, hmd, show es.length * 24 ≤ data.length by omega, Nat.mul_comm]
  let lc5 := lc.upd 5 (.ptr d (24*es.length))
  have hset5 : ExS Gen.prog ⟨lc, m, false⟩ objEntrySet .normal ⟨lc5, m, false⟩ := ExS.set hidx
  have h5_5 : lc5 5 = some (.ptr d (24*es.length)) := by simp [lc5]
  have h1_5 : lc5 1 = some (.ptr kb ko) := by simp [lc5, Locals.upd, h1]
  have h2_5 : lc5 2 = some (.int IntTy.u64 key.length) := by simp [lc5, Locals.upd, h2]
  have h0_5 : lc5 0 = some (.ptr b o) := by simp [lc5, Locals.upd, h0]
  have h3_5 : lc5 3 = some (.ptr s so) := by simp [lc5, Locals.upd, h3]
  obtain ⟨p, hal⟩ : ∃ p, allocStep m (key.length + 1) = .ok p := by
    unfold allocStep
    cases hm' : readAllocMeta m with
    | none => exact ⟨(none, m), by simp⟩
    | some q =>
      simp only
      by_cases hcond : key.length + 1 > q.2 ∨ 4294967296 ≤ q.1 ∨
          q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m q.1).isSome = true
      · exact ⟨(none, m), by rw [ite_eq_left hcond]⟩
      · exact ⟨_, by rw [ite_eq_right hcond]⟩
  obtain ⟨oid, ma⟩ := p
  cases oid with
  | none =>
    have hma : ma = m := allocStep_none_mem hal
    obtain ⟨lc', hbody, hlc', _⟩ := strndup_local_fail
      (frameLocals [0, 1] [.ptr kb ko, .int IntTy.u64 key.length]) m ma key.length
      rfl hk64 hal
    rw [hlc', hma] at hbody
    have hargs : EvArgs Gen.prog ⟨lc5, m, false⟩ [.var 1, .var 2]
        [.ptr kb ko, .int IntTy.u64 key.length] :=
      EvArgs.cons (EvE.var h1_5) (EvArgs.cons (EvE.var h2_5) EvArgs.nil)
    have hcall_sd : ExS Gen.prog ⟨lc5, m, false⟩ (.call (some 6) 253 [.var 1, .var 2])
        .normal ⟨lc5.upd 6 .null, m, false⟩ :=
      ExS.call_dst (d := 6) (f := 253) (fn := Gen.tg3json__strndup_local) hargs rfl rfl hbody
    let lc6 := lc5.upd 6 .null
    have h5_6 : lc6 5 = some (.ptr d (24*es.length)) := by simp [lc6, h5_5]
    have h6_null : lc6 6 = some .null := by simp [lc6]
    have ha_k : EvE Gen.prog ⟨lc6, m, false⟩ (.field (.var 5) 0) (.ptr d (24*es.length)) := by
      simpa using (evFieldVar (o := 0) h5_6 hmd (by omega : 24*es.length + 0 ≤ data.length))
    let b1 := splice data (24*es.length) (encodeLE 8 (ptrPack Val.null))
    let m2 := m.upd d b1
    have hst_k : ExS Gen.prog ⟨lc6, m, false⟩ objStoreKey .normal ⟨lc6, m2, false⟩ :=
      exsStorePtrAt ha_k (EvE.var h6_null) (ro := false) rfl hmd (by omega)
    have hite6 : ExS Gen.prog ⟨lc6, m2, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 6)) rbRet0 .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc6, m2, false⟩ :=
      ExS.ite (bc := true) (evLnotNull (EvE.var h6_null)) (by simp [truthy, boolVal])
        (ExS.ret (EvE.const _))
    have hfull : ExS Gen.prog ⟨lc, m, false⟩ objAfterReserveSt
        (.ret (some (.int IntTy.i32 0))) ⟨lc6, m2, false⟩ :=
      ExS.seq hset5 (ExS.seq hcall_sd (ExS.seq hst_k (ExS.seq_ret hite6)))
    refine ⟨lc6, .int IntTy.i32 0, m2, hfull, Or.inl ⟨rfl, ⟨.ptr d 0,?_,.inr ⟨d,rfl,dLow,hmd0⟩,?_⟩, ?_⟩⟩
    · apply postReserveObjFields hlen ht h16 hbm hold hdb hdm hmd0 (data := data)
        (bfin := b1)
      · simp only [m2, Mem.upd]; rw [if_neg hbd]; exact hmbt
      · simp [m2, Mem.upd, b1]
      · exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
      · exact hdata_len
      · exact splice_take_of_le' data (24*es.length) (24*es.length) _ (by omega) (by omega)
      · exact hcopy
      · intro x hx
        have hxs := hsep x (List.mem_append_left _ hx)
        have hxd := hx_ne_d (hids_live0 x hx)
        simp only [m2, Mem.upd]
        rw [if_neg hxd]
        exact hframe x hxs.1 hxd hxs.2.2.2 hxs.2.2.1
    · intro x live xb xm xo
      have xd := hx_ne_d live
      exact (show m2 x = m x by simp [m2,xd]).trans (hframe x xb xd xo xm)
    · refine hv_src.congr ?_ ?_
      · simp only [m2, Mem.upd]
        rw [if_neg hsd]
        exact hframe s (Ne.symm hbs) hsd hso hsm
      · intro x hx
        have hxs := hsep x (List.mem_append_right _ hx)
        have hxd := hx_ne_d (hv_src.ids_live x hx)
        simp only [m2, Mem.upd]
        rw [if_neg hxd]
        exact hframe x hxs.1 hxd hxs.2.2.2 hxs.2.2.1
  | some nb =>
    obtain ⟨lc_sd, hbody_sd, hlc_sd, hmOut_nb, _, _, hbytes_len, hframe_sd⟩ :=
      strndup_local_success (frameLocals [0, 1] [.ptr kb ko, .int IntTy.u64 key.length])
        m ma kb ko key.length nb kblk (by rfl) (by rfl) hmk_b (by omega) hk64 hkbm hal
    have hargs : EvArgs Gen.prog ⟨lc5, m, false⟩ [.var 1, .var 2]
        [.ptr kb ko, .int IntTy.u64 key.length] :=
      EvArgs.cons (EvE.var h1_5) (EvArgs.cons (EvE.var h2_5) EvArgs.nil)
    have hcall_sd := ExS.call_dst (d := 6) (f := 253) (fn := Gen.tg3json__strndup_local)
      hargs (by rfl) (by rfl) hbody_sd
    dsimp only at hcall_sd hmOut_nb hframe_sd hbytes_len
    let lc6 := lc5.upd 6 (.ptr nb 0)
    let mOut := ma.upd nb ((kblk.drop ko).take key.length ++ [0])
    have hcall6 : ExS Gen.prog ⟨lc5, m, false⟩ (.call (some 6) 253 [.var 1, .var 2])
        .normal ⟨lc6, mOut, false⟩ := hcall_sd
    have hnb_lt : nb < 4294967295 := (allocStep_some_lt hal).1
    have hnb_meta : nb ≠ allocMetaBlockId := by
      unfold allocMetaBlockId
      omega
    have hmnb : m nb = none := (allocStep_some_lt hal).2.1
    have hnb_b : nb ≠ b := by intro e; subst e; rw [hmnb] at hmb; cases hmb
    have hnb_d : nb ≠ d := by intro e; subst e; rw [hmnb] at hmd; cases hmd
    have hnb_kb : nb ≠ kb := by intro e; subst e; rw [hmnb] at hmk_b; cases hmk_b
    have hms : m s = some src := by rw [hframe s (Ne.symm hbs) hsd hso hsm]; exact hmo_s
    have hnb_s : nb ≠ s := by intro e; subst e; rw [hmnb] at hms; cases hms
    have hmOut_nb' : mOut nb = some (key ++ [0]) := by
      simp [mOut, hkt]
    have hmOut_other : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → mOut x = m x := hframe_sd
    have hmOut_kb : mOut kb = some kblk := by
      rw [hmOut_other kb (Ne.symm hnb_kb) hkbm]; exact hmk_b
    have hmOut_s : mOut s = some src := by
      rw [hmOut_other s (Ne.symm hnb_s) hsm]
      exact (hframe s (Ne.symm hbs) hsd hso hsm).trans hmo_s
    have hmOut_b : mOut b = some t := by
      rw [hmOut_other b (Ne.symm hnb_b) hbm]; exact hmbt
    have hids_live_orig : ∀ x ∈ ids ++ children, (origm x).isSome := by
      intro x hx
      rcases List.mem_append.mp hx with hxi | hxc
      · rcases hold with ⟨hp, he, hids_eq⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
        · simp [hids_eq] at hxi
        · exact hlist.ids_live x hxi
      · exact hv_src.ids_live x hxc
    have hxd_of_mem {x : Nat} (hx : x ∈ ids ++ children) : x ≠ d := by
      intro e; subst x
      have hl := hids_live_orig _ hx
      rw [hmd0] at hl
      simp at hl
    have hmo_x {x : Nat} (hx : x ∈ ids ++ children) : m x = origm x := by
      have hs := hsep x hx
      exact hframe x hs.1 (hxd_of_mem hx) hs.2.2.2 hs.2.2.1
    have hxnb_of_mem {x : Nat} (hx : x ∈ ids ++ children) : x ≠ nb := by
      intro e; subst x
      have hl := hids_live_orig _ hx
      rw [← hmo_x hx, hmnb] at hl
      simp at hl
    have hmOut_x {x : Nat} (hx : x ∈ ids ++ children) : mOut x = origm x := by
      rw [hmOut_other _ (hxnb_of_mem hx) (hsep _ hx).2.2.1, hmo_x hx]
    have h5_6 : lc6 5 = some (.ptr d (24*es.length)) := by simp [lc6, h5_5]
    have h6_6 : lc6 6 = some (.ptr nb 0) := by simp [lc6]
    have h0_6 : lc6 0 = some (.ptr b o) := by simp [lc6, h0_5]
    have h3_6 : lc6 3 = some (.ptr s so) := by simp [lc6, h3_5]
    have hmOut_d : mOut d = some data := by
      rw [hmOut_other d (Ne.symm hnb_d) hdm]; exact hmd
    have ha_k : EvE Gen.prog ⟨lc6, mOut, false⟩ (.field (.var 5) 0) (.ptr d (24*es.length)) := by
      simpa using (evFieldVar (o := 0) h5_6 hmOut_d (by omega : 24*es.length + 0 ≤ data.length))
    let b1 := splice data (24*es.length) (encodeLE 8 (ptrPack (.ptr nb 0)))
    let m2 := mOut.upd d b1
    have hst_k : ExS Gen.prog ⟨lc6, mOut, false⟩ objStoreKey .normal ⟨lc6, m2, false⟩ :=
      exsStorePtrAt ha_k (EvE.var h6_6) (ro := false) rfl hmOut_d (by omega)
    have hite6 : ExS Gen.prog ⟨lc6, m2, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 6)) rbRet0 .skip)
        .normal ⟨lc6, m2, false⟩ :=
      ExS.ite (bc := false) (evLnotPtr (EvE.var h6_6)) (truthy_boolVal false) ExS.skip
    have hb1_len : b1.length = data.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have hm2_d : m2 d = some b1 := by simp [m2, Mem.upd]
    have hm2_b : m2 b = some t := by
      simp only [m2, Mem.upd]; rw [if_neg hbd]; exact hmOut_b
    have hm2_s : m2 s = some src := by
      simp only [m2, Mem.upd]; rw [if_neg hsd]; exact hmOut_s
    have h2_6 : lc6 2 = some (.int IntTy.u64 key.length) := by simp [lc6, h2_5]
    have ha_kl : EvE Gen.prog ⟨lc6, m2, false⟩ (.field (.var 5) 8) (.ptr d (24*es.length+8)) :=
      evFieldVar (o := 8) h5_6 hm2_d (by rw [hb1_len]; omega)
    let b2 := splice b1 (24*es.length+8) (encodeLE 8 key.length)
    let m3 := m2.upd d b2
    have hst_kl : ExS Gen.prog ⟨lc6, m2, false⟩ objStoreKeyLen .normal ⟨lc6, m3, false⟩ :=
      exsStoreU64At ha_kl (EvE.var h2_6) (ro := false) rfl hm2_d (by rw [hb1_len]; omega)
    have hb2_len : b2.length = data.length := by
      have h := splice_length b1 (24*es.length+8) (encodeLE 8 key.length) (by rw [encodeLE_length, hb1_len]; omega)
      rw [hb1_len] at h
      exact h
    have hm3_d : m3 d = some b2 := by simp [m3, Mem.upd]
    have hm3_b : m3 b = some t := by
      simp only [m3, Mem.upd]; rw [if_neg hbd]; exact hm2_b
    have hm3_s : m3 s = some src := by
      simp only [m3, Mem.upd]; rw [if_neg hsd]; exact hm2_s
    have hm3_nb : m3 nb = some (key ++ [0]) := by
      simp only [m3, m2, Mem.upd]; rw [if_neg hnb_d, if_neg hnb_d]; exact hmOut_nb'
    have hm3_x : ∀ x ∈ ids ++ children, m3 x = origm x := by
      intro x hx
      simp only [m3, m2, Mem.upd]
      rw [if_neg (hxd_of_mem hx), if_neg (hxd_of_mem hx)]
      exact hmOut_x hx
    have hv_src_m3 : ValAt m3 s so v children := by
      refine hv_src.congr (by rw [hm3_s, hmo_s]) ?_
      intro x hx
      rw [hm3_x x (List.mem_append_right _ hx)]
    obtain ⟨p7, hal7⟩ : ∃ p, allocStep m3 24 = .ok p := by
      unfold allocStep
      cases hm' : readAllocMeta m3 with
      | none => exact ⟨(none, m3), by simp⟩
      | some q =>
        simp only
        by_cases hcond : 24 > q.2 ∨ 4294967296 ≤ q.1 ∨
            q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m3 q.1).isSome = true
        · exact ⟨(none, m3), by rw [ite_eq_left hcond]⟩
        · exact ⟨_, by rw [ite_eq_right hcond]⟩
    obtain ⟨oid7, ma7⟩ := p7
    have ha_alloc : EvE Gen.prog ⟨lc6, m3, false⟩ (.const (.int IntTy.u64 24)) (.int IntTy.u64 24) := EvE.const _
    cases oid7 with
    | none =>
      have hma7 : ma7 = m3 := allocStep_none_mem hal7
      subst ma7
      have halloc7 : ExS Gen.prog ⟨lc6, m3, false⟩ objAllocVal .normal ⟨lc6.upd 7 .null, m3, false⟩ := by
        have h := exs_alloc_dst (lc := lc6) (m := m3) (d := 7)
          (sizeE := (.const (.int IntTy.u64 24))) (t := IntTy.u64) (n := 24)
          (oid := none) (m1 := m3) ha_alloc hal7
        exact h
      let lc7 := lc6.upd 7 .null
      have h5_7 : lc7 5 = some (.ptr d (24*es.length)) := by simp [lc7, h5_6]
      have h6_7 : lc7 6 = some (.ptr nb 0) := by simp [lc7, h6_6]
      have h7_7 : lc7 7 = some .null := by simp [lc7]
      have ha_vp : EvE Gen.prog ⟨lc7, m3, false⟩ (.field (.var 5) 16) (.ptr d (24*es.length+16)) :=
        evFieldVar (o := 16) h5_7 hm3_d (by rw [hb2_len]; omega)
      let b3 := splice b2 (24*es.length+16) (encodeLE 8 (ptrPack Val.null))
      let m5 := m3.upd d b3
      have hst_vp : ExS Gen.prog ⟨lc7, m3, false⟩ objStoreValPtr .normal ⟨lc7, m5, false⟩ :=
        exsStorePtrAt ha_vp (EvE.var h7_7) (ro := false) rfl hm3_d (by rw [hb2_len]; omega)
      have hb3_len : b3.length = data.length := by
        have h := splice_length b2 (24*es.length+16) (encodeLE 8 (ptrPack Val.null))
          (by rw [encodeLE_length, hb2_len]; omega)
        rw [hb2_len] at h
        exact h
      have hnb5 : m5 nb = some (key ++ [0]) := by
        simp only [m5, Mem.upd]; rw [if_neg hnb_d]; exact hm3_nb
      obtain ⟨outc, hc, _, ⟨bfin, houtc_d, hbfin_len, hbfin_take⟩, houtc_frame⟩ :=
        objFailClean_exs lc7 m5 d es.length nb b3 (key ++ [0]) h5_7 h6_7
          (by simp [m5, Mem.upd]) hnb5 hnb_meta (Ne.symm hnb_d) (by rw [hb3_len]; omega)
      have hite7 : ExS Gen.prog ⟨lc7, m5, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 7)) objFailClean .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc7, outc, false⟩ :=
        ExS.ite (bc := true) (evLnotNull (EvE.var h7_7)) (truthy_boolVal true) hc
      have hafter : ExS Gen.prog ⟨lc6, m2, false⟩ objAfterKey
          (.ret (some (.int IntTy.i32 0))) ⟨lc7, outc, false⟩ :=
        ExS.seq hst_kl (ExS.seq halloc7 (ExS.seq hst_vp (ExS.seq_ret hite7)))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ objAfterReserveSt
          (.ret (some (.int IntTy.i32 0))) ⟨lc7, outc, false⟩ :=
        ExS.seq hset5 (ExS.seq hcall6 (ExS.seq hst_k (ExS.seq hite6 hafter)))
      have houtc_s : outc s = some src := by
        have h1 := houtc_frame s (Ne.symm hnb_s) hsd
        rw [h1]
        simp only [m5, m3, m2, Mem.upd]
        rw [if_neg hsd, if_neg hsd, if_neg hsd]
        exact hmOut_s
      have hkeep_outc : ∀ x ∈ ids, outc x = origm x := by
        intro x hx
        have hxm := hxd_of_mem (List.mem_append_left _ hx)
        have hxnb := hxnb_of_mem (List.mem_append_left _ hx)
        rw [houtc_frame x hxnb hxm]
        simp only [m5, m3, m2, Mem.upd]
        rw [if_neg hxm, if_neg hxm, if_neg hxm]
        exact hmOut_x (List.mem_append_left _ hx)
      have houtc_block : outc d = some bfin := by
        simpa using houtc_d
      refine ⟨lc7, .int IntTy.i32 0, outc, hfull, Or.inl ⟨rfl, ⟨.ptr d 0,?_,.inr ⟨d,rfl,dLow,hmd0⟩,?_⟩, ?_⟩⟩
      · refine postReserveObjFields hlen ht h16 hbm hold hdb hdm hmd0
          (data := data) (bfin := bfin) ?_ houtc_block
          (hbfin_len.trans hb3_len) hdata_len ?_ hcopy hkeep_outc
        · rw [houtc_frame b (Ne.symm hnb_b) hbd]
          simp only [m5, m3, m2, Mem.upd]
          rw [if_neg hbd, if_neg hbd, if_neg hbd]
          exact hmOut_b
        · rw [hbfin_take]
          exact (splice_take_of_le' b2 (24*es.length+16) (24*es.length) _ (by omega)
            (by rw [hb2_len]; omega)).trans
            ((splice_take_of_le' b1 (24*es.length+8) (24*es.length) _ (by omega)
              (by rw [hb1_len]; omega)).trans
              (splice_take_of_le' data (24*es.length) (24*es.length) _ (by omega) (by omega)))
      · intro x live xb xm xo
        have xd := hx_ne_d live
        have base := hframe x xb xd xo xm
        have xn : x ≠ nb := by
          intro e
          rw [← base,e,hmnb] at live
          contradiction
        rw [houtc_frame x xn xd]
        simp only [m5,m3,m2,Mem.upd,ite_eq_right xd]
        exact (hmOut_other x xn xm).trans base
      · refine hv_src.congr (by rw [houtc_s, hmo_s]) ?_
        intro x hx
        have hxm := hxd_of_mem (List.mem_append_right _ hx)
        have hxnb := hxnb_of_mem (List.mem_append_right _ hx)
        rw [houtc_frame x hxnb hxm]
        simp only [m5, m3, m2, Mem.upd]
        rw [if_neg hxm, if_neg hxm, if_neg hxm]
        exact hmOut_x (List.mem_append_right _ hx)
    | some dnew =>
      have hdnew_lt : dnew < 4294967295 := (allocStep_some_lt hal7).1
      have hm3_dnew : m3 dnew = none := (allocStep_some_lt hal7).2.1
      have hma7_dnew : ma7 dnew = some (List.replicate 24 0) := by
        simpa using (allocStep_some_lt hal7).2.2
      have hdnew_meta : dnew ≠ allocMetaBlockId := by
        unfold allocMetaBlockId
        omega
      have hdnewd : dnew ≠ d := by intro e; subst e; rw [hm3_dnew] at hm3_d; cases hm3_d
      have hdnewb : dnew ≠ b := by intro e; subst e; rw [hm3_dnew] at hm3_b; cases hm3_b
      have hdnews : dnew ≠ s := by intro e; subst e; rw [hm3_dnew] at hm3_s; cases hm3_s
      have hdnew_nb : dnew ≠ nb := by intro e; subst e; rw [hm3_dnew] at hm3_nb; cases hm3_nb
      have hma7_frame : ∀ x, x ≠ dnew → x ≠ allocMetaBlockId → ma7 x = m3 x :=
        allocStep_some_frame hal7
      have hma7_d : ma7 d = some b2 := by rw [hma7_frame d (Ne.symm hdnewd) hdm]; exact hm3_d
      have hma7_b : ma7 b = some t := by rw [hma7_frame b (Ne.symm hdnewb) hbm]; exact hm3_b
      have hma7_s : ma7 s = some src := by rw [hma7_frame s (Ne.symm hdnews) hsm]; exact hm3_s
      have hma7_nb : ma7 nb = some (key ++ [0]) := by
        rw [hma7_frame nb (Ne.symm hdnew_nb) hnb_meta]; exact hm3_nb
      have hv_src_ma7 : ValAt ma7 s so v children := by
        refine hv_src_m3.congr (by rw [hma7_s, hm3_s]) ?_
        intro x hx
        have hxm3 := hv_src_m3.ids_live x hx
        have hxdnew : x ≠ dnew := by
          intro e; subst e; rw [hm3_dnew] at hxm3; simp at hxm3
        rw [hma7_frame x hxdnew (hsep x (List.mem_append_right _ hx)).2.2.1]
      have hdnew_src : dnew ∉ children := by
        intro hmem
        have hl := hv_src_m3.ids_live dnew hmem
        rw [hm3_dnew] at hl
        simp at hl
      have hsrc_ne : ∀ x ∈ children, x ≠ d ∧ x ≠ dnew ∧ x ≠ b ∧ x ≠ s := by
        intro x hx
        have hxapp := List.mem_append_right ids hx
        have hxdnew : x ≠ dnew := by
          intro e; subst e
          have hl := hv_src_m3.ids_live _ hx
          rw [hm3_dnew] at hl
          simp at hl
        exact ⟨hxd_of_mem hxapp, hxdnew, (hsep _ hxapp).1, (hsep _ hxapp).2.1⟩
      let lc7 := lc6.upd 7 (.ptr dnew 0)
      have halloc7 : ExS Gen.prog ⟨lc6, m3, false⟩ objAllocVal .normal ⟨lc7, ma7, false⟩ := by
        have h := exs_alloc_dst (lc := lc6) (m := m3) (d := 7)
          (sizeE := (.const (.int IntTy.u64 24))) (t := IntTy.u64) (n := 24)
          (oid := some dnew) (m1 := ma7) ha_alloc hal7
        exact h
      have h0_7 : lc7 0 = some (.ptr b o) := by simp [lc7, h0_6]
      have h3_7 : lc7 3 = some (.ptr s so) := by simp [lc7, h3_6]
      have h5_7 : lc7 5 = some (.ptr d (24*es.length)) := by simp [lc7, h5_6]
      have h7_7 : lc7 7 = some (.ptr dnew 0) := by simp [lc7]
      have hsize2 : 24*(es.length+1) ≤ b2.length := by rw [hb2_len]; exact hdata_len
      obtain ⟨hfin0, hout_d2, hout_b2, hout_s, hout_dnew, hframe_out⟩ :=
        objNewValueFinish lc7 ma7 b o d es.length dnew s so b2 src (List.replicate 24 0) t v children
          h0_7 h3_7 h5_7 h7_7 hma7_d hma7_b hma7_dnew (by simp) hma7_s hv_src_ma7 hsrc hsm
          (Ne.symm hbd) hdnewb hdnews hdnewd hsd (Ne.symm hbs) hdnew_src hsrc_ne (by rw [htlen]; exact hlen) ht16 hsize2 hdnew_lt hn64
      let b3 := splice b2 (24*es.length+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))
      let afterStore := ma7.upd d b3
      let mcp := afterStore.upd dnew (splice (List.replicate 24 0) 0 ((src.drop so).take 24))
      let cleared := initValueMem mcp s so src
      let out := cleared.upd b (splice t (o+16) (encodeLE 8 (es.length+1)))
      have hfin : ExS Gen.prog ⟨lc7, afterStore, false⟩ objNewFinish
          (.ret (some (.int IntTy.i32 1))) ⟨lc7, out, false⟩ := hfin0
      have ha_vp : EvE Gen.prog ⟨lc7, ma7, false⟩ (.field (.var 5) 16) (.ptr d (24*es.length+16)) :=
        evFieldVar (o := 16) h5_7 hma7_d (by rw [hb2_len]; omega)
      have hst_vp : ExS Gen.prog ⟨lc7, ma7, false⟩ objStoreValPtr .normal ⟨lc7, afterStore, false⟩ :=
        exsStorePtrAt ha_vp (EvE.var h7_7) (ro := false) rfl hma7_d (by rw [hb2_len]; omega)
      have hskip7 : ExS Gen.prog ⟨lc7, afterStore, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 7)) objFailClean .skip)
          .normal ⟨lc7, afterStore, false⟩ :=
        ExS.ite (bc := false) (evLnotPtr (EvE.var h7_7)) (truthy_boolVal false) ExS.skip
      have hafter : ExS Gen.prog ⟨lc6, m2, false⟩ objAfterKey
          (.ret (some (.int IntTy.i32 1))) ⟨lc7, out, false⟩ :=
        ExS.seq hst_kl (ExS.seq halloc7 (ExS.seq hst_vp (ExS.seq hskip7 hfin)))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ objAfterReserveSt
          (.ret (some (.int IntTy.i32 1))) ⟨lc7, out, false⟩ :=
        ExS.seq hset5 (ExS.seq hcall6 (ExS.seq hst_k (ExS.seq hite6 hafter)))
      refine ⟨lc7, .int IntTy.i32 1, out, hfull, Or.inr ⟨rfl, hout_s, ?_⟩⟩
      have hb3_len : b3.length = data.length := by
        have h := splice_length b2 (24*es.length+16) (encodeLE 8 (ptrPack (.ptr dnew 0)))
          (by rw [encodeLE_length, hb2_len]; omega)
        rw [hb2_len] at h
        exact h
      have hout_d : out d = some b3 := hout_d2
      have hout_b : out b = some (splice t (o+16) (encodeLE 8 (es.length+1))) := hout_b2
      -- move old ObjListAt into out d
      have holdOut : ∃ eids, ObjListAt out d 0 es eids ∧ eids = ids := by
        rcases hold with ⟨hp, he, hids_eq⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
        · subst he; subst hids_eq; exact ⟨[], .nil, rfl⟩
        · have hcopy' := hcopy a old hp hma (by omega)
          have hb3_take : b3.take (24*es.length) = data.take (24*es.length) := by
            exact (splice_take_of_le' b2 (24*es.length+16) (24*es.length) _ (by omega)
              (by rw [hb2_len]; omega)).trans
              ((splice_take_of_le' b1 (24*es.length+8) (24*es.length) _ (by omega)
                (by rw [hb1_len]; omega)).trans
                (splice_take_of_le' data (24*es.length) (24*es.length) _ (by omega) (by omega)))
          have htake : b3.take (24*es.length) = old.take (24*es.length) := hb3_take.trans hcopy'
          have hmove := ObjListAt.move hma hout_d htake (by omega) hlist (by omega) ?_ ?_
          · exact ⟨ids, hmove, rfl⟩
          · intro hmem
            have hl := hlist.ids_live d hmem
            rw [hmd0] at hl
            simp at hl
          · intro x hx
            have hxapp := List.mem_append_left children hx
            have hxd := hxd_of_mem hxapp
            have hxdnew : x ≠ dnew := by
              intro e; subst e
              have hl := hlist.ids_live _ hx
              rw [← hm3_x x hxapp, hm3_dnew] at hl
              simp at hl
            have hxs := (hsep _ hxapp).2.1
            have hf1 : out x = ma7 x := hframe_out x hxd hxdnew (hsep _ hxapp).1 hxs
            rw [hf1, hma7_frame x hxdnew (hsep _ hxapp).2.2.1, hm3_x x hxapp]
      obtain ⟨eids_old, holdOut', heids_eq⟩ := holdOut
      subst eids_old
      have hout_nb_blk : out nb = some (key ++ [0]) := by
        simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, hnb_d, hnb_s, hnb_b,
          Ne.symm hnb_d, Ne.symm hnb_s, Ne.symm hnb_b, Ne.symm hdnew_nb, hma7_nb]
      have hb3_off_key : Fld b3 (24*es.length) (ptrPack (.ptr nb 0)) := by
        have f1 : Fld b1 (24*es.length) (ptrPack (.ptr nb 0)) :=
          Fld.splice_same (by omega) (ptrPack_lt2 hnb_lt (by decide))
        have f2 : Fld b2 (24*es.length) (ptrPack (.ptr nb 0)) :=
          Fld.splice_other f1 (by rw [encodeLE_length, hb1_len]; omega) (.inl (by omega))
        exact Fld.splice_other f2 (by rw [encodeLE_length, hb2_len]; omega) (.inl (by omega))
      have hb3_off_kl : Fld b3 (24*es.length+8) key.length := by
        have f2 : Fld b2 (24*es.length+8) key.length :=
          Fld.splice_same (by rw [hb1_len]; omega) (by omega)
        exact Fld.splice_other f2 (by rw [encodeLE_length, hb2_len]; omega) (.inl (by omega))
      have hsing : ObjListAt out d (24*es.length) [(key, v)]
          (nb :: (dnew :: (children ++ []))) := by
        apply ObjListAt.one_some hnb_lt hnb_d hnb_meta hout_nb_blk (by simp)
          (List.take_of_length_le (by simp)) _ hdnew_lt hdnew_meta _ hout_dnew _
        · exact ⟨b3, hout_d, by rw [hb3_len]; omega, hb3_off_key, hb3_off_kl⟩
        · have hblk_eq : out dnew = some (splice (List.replicate 24 0) 0 ((src.drop so).take 24)) := by
            simp [out, cleared, initValueMem, mcp, afterStore, Mem.upd, hdnews, hdnewb, hsd, hbd,
              Ne.symm hdnews, Ne.symm hdnewb, Ne.symm hsd, Ne.symm hbd]
          have hc24 : ((src.drop so).take 24).length = 24 := by simp; omega
          have hblen : (splice (List.replicate 24 0) 0 ((src.drop so).take 24)).length = 24 := by
            have h := splice_length (List.replicate 24 0) 0 ((src.drop so).take 24)
              (by rw [hc24]; simp)
            exact h.trans (by simp)
          exact ⟨_, hblk_eq, by rw [hblen]; omega⟩
        · exact ⟨b3, hout_d, Fld.splice_same (by rw [hb2_len]; omega) (ptrPack_lt2 hdnew_lt (by decide))⟩
      have hall_list := ObjListAt.snoc (o := 0) holdOut'
        (by simpa using hsing : ObjListAt out d (0 + 24*es.length) [(key, v)]
          (nb :: (dnew :: (children ++ []))))
      have hd4 : dnew ∉ ids := by
        intro hmem
        have hxapp := List.mem_append_left children hmem
        have hlor := hids_live_orig dnew hxapp
        rw [← hm3_x dnew hxapp] at hlor
        rw [hm3_dnew] at hlor
        simp at hlor
      have hnd_all : (d :: (ids ++ (nb :: (dnew :: (children ++ []))))).Nodup := by
        apply nd_new_all (List.nodup_append.mp hnd).1 (List.nodup_append.mp hnd).2.1
          (fun hm => (hxd_of_mem (x := d) (List.mem_append_left children hm)) rfl)
          (fun hm => (hxd_of_mem (x := d) (List.mem_append_right ids hm)) rfl)
          (fun hm => (hxnb_of_mem (x := nb) (List.mem_append_left children hm)) rfl)
          hd4
          (fun hm => (hxnb_of_mem (x := nb) (List.mem_append_right ids hm)) rfl)
          hdnew_src _ ⟨Ne.symm hnb_d, Ne.symm hdnewd, Ne.symm hdnew_nb⟩
        intro x hx
        exact fun hxc => (List.nodup_append.mp hnd).2.2 x hx x hxc rfl
      have hbn : b ∉ (d :: (ids ++ (nb :: (dnew :: (children ++ []))))) := by
        intro hmem
        simp only [List.mem_cons, List.mem_append, List.append_nil] at hmem
        rcases hmem with h1 | h2 | h3 | h4 | h5
        · exact hbd h1
        · exact (hsep b (List.mem_append_left _ h2)).1 rfl
        · exact hnb_b h3.symm
        · exact hdnewb h4.symm
        · exact (hsep b (List.mem_append_right _ h5)).1 rfl
      have hLne : es ++ [(key, v)] ≠ [] := by simp
      have hu_len : (splice t (o+16) (encodeLE 8 (es.length+1))).length = blk.length := by
        have h := splice_length t (o+16) (encodeLE 8 (es.length+1)) (by rw [encodeLE_length, htlen]; omega)
        rw [htlen] at h
        exact h
      have ht_t : Fld32 t o 6 :=
        Fld32.splice_other ht (by rw [encodeLE_length]; omega) (.inl (by omega))
      have ht32 : Fld32 (splice t (o+16) (encodeLE 8 (es.length+1))) o 6 :=
        Fld32.splice_other ht_t (by rw [encodeLE_length]; omega) (.inl (by omega))
      have hv_obj : ValAt out b o (.object (es ++ [(key, v)]))
          (d :: (ids ++ (nb :: (dnew :: (children ++ []))))) := by
        apply valAt_object_of_ne_nil hLne hout_b hbm _ ht32 hdb (Ne.symm hbd) hdm _ _ _ hall_list hnd_all hbn
        · rw [hu_len]
          exact hlen
        · refine ⟨b3, hout_d, ?_⟩
          rw [List.length_append, List.length_singleton, hb3_len]
          omega
        · exact Fld.splice_other ht8 (by rw [encodeLE_length, htlen]; omega) (.inl (by omega))
        · have hu16 : Fld (splice t (o+16) (encodeLE 8 (es.length+1))) (o+16) (es.length+1) :=
            Fld.splice_same (by rw [htlen]; omega) hn64
          rw [List.length_append, List.length_singleton]
          exact hu16
      refine ⟨d :: (ids ++ (nb :: (dnew :: (children ++ [])))), ?_, ?_, ?_⟩
      · rw [setKey_none' es hnone]
        exact hv_obj
      · intro _ hkb_b hkb_s
        have hkd := hx_ne_d (x := kb) (by simp [hmkb])
        have hmk3 : m3 kb = some kblk := by simp [m3, m2, hkd, hmOut_kb]
        have hkn : kb ≠ dnew := by intro e; rw [e, hm3_dnew] at hmk3; contradiction
        have preserved : out kb = ma7 kb := hframe_out kb hkd hkn hkb_b hkb_s
        rw [preserved, hma7_frame kb hkn hkbm, hmk3, hmkb]
      have nbLow := (GlTF.C.Alloc.allocStep_success hal).2.1
      have newLow := (GlTF.C.Alloc.allocStep_success hal7).2.1
      have pre7 (x : Nat) (xd : x ≠ d) (xn : x ≠ nb) (xm : x ≠ allocMetaBlockId) :
          m3 x = m x := by
        simp only [m3,m2,Mem.upd,ite_eq_right xd]
        exact hmOut_other x xn xm
      constructor
      · intro x hx
        simp only [List.mem_cons,List.mem_append,List.append_nil] at hx ⊢
        rcases hx with rfl | hi | rfl | rfl | hc
        · exact .inr ⟨dLow,hmd0⟩
        · exact .inl (.inr (.inl hi))
        · by_cases hr : x ∈ reserveOldIds ptr
          · exact .inl (.inl hr)
          · exact .inr ⟨nbLow,(hframe x hnb_b hnb_d hr hnb_meta).symm.trans hmnb⟩
        · by_cases hr : x ∈ reserveOldIds ptr
          · exact .inl (.inl hr)
          · exact .inr ⟨newLow,(hframe x hdnewb hdnewd hr hdnew_meta).symm.trans
              ((pre7 x hdnewd hdnew_nb hdnew_meta).symm.trans hm3_dnew)⟩
        · exact .inl (.inr (.inr hc))
      · intro x live xb xs xm xo
        have xd : x ≠ d := live.elim (fun hl => hx_ne_d hl) (fun h e => h (by simp [e]))
        have base := hframe x xb xd (fun hi => xo (List.mem_append_left _ hi)) xm
        have xn : x ≠ nb := by
          intro e
          rcases live with hl | hn
          · rw [← base,e,hmnb] at hl; contradiction
          · exact hn (by simp [e])
        have mid := (pre7 x xd xn xm).trans base
        have xv : x ≠ dnew := by
          intro e
          rcases live with hl | hn
          · rw [← mid,e,hm3_dnew] at hl; contradiction
          · exact hn (by simp [e])
        exact (hframe_out x xd xv xb xs).trans ((hma7_frame x xv xm).trans mid)

private theorem objNewKeySt_exs (lc : Locals) (m : Mem) (b o s so : Nat)
    (key : Bytes) (es : List (Bytes × Value)) (v : Value)
    (blk src kblk : Block) (ptr : Val) (ids : List Nat) (children : List Nat)
    (kb ko : Nat)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) (h3 : lc 3 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src) (hmk : m kb = some kblk)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length) (hkl : ko + key.length ≤ kblk.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hkt : (kblk.drop ko).take key.length = key)
    (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hmul : 24*(es.length + 1) < 18446744073709551616)
    (hold : ObjStorage m ptr es ids) (hv_src : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hkb_b : kb ≠ b) (hkb_ro : kb ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hnone : (es.find? fun e => e.1 == key) = none)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr) :
    ∃ lf r out, ExS Gen.prog ⟨lc, m, false⟩ objNewKeySt (.ret (some r)) ⟨lf, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ InsertFailure m out b o es ptr ids ∧ ValAt out s so v children) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = m kb) ∧
          ObjectEffect m out b s (reserveOldIds ptr ++ (ids ++ children)) outIds)) := by
  have hhold_r : (ptr = .null ∧ es.length = 0) ∨
      ∃ a data, ptr = .ptr a 0 ∧ a < 4294967295 ∧ m a = some data ∧
        24*es.length ≤ data.length ∧ b ≠ a ∧ a ≠ allocMetaBlockId := by
    rcases hold with ⟨hp, he, _⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
    · exact Or.inl ⟨hp, by simp [he]⟩
    · have hba : b ≠ a := by
        intro e; subst e
        apply hbo
        simp [hp, reserveOldIds]
      refine Or.inr ⟨a, old, hp, ha, hma, hsize, hba, by unfold allocMetaBlockId; omega⟩
  obtain ⟨r, mid, nc, d, data, hres, hpost⟩ :=
    objReserve_exs lc m b o es.length blk ptr h0 hm hbm hlen h8 h16 (by omega) (by omega) hhold_r
  rw [objNewKeySt_split]
  rcases hpost with ⟨hr0, hmid⟩ | ⟨hr1, hmd0, hdb, hdm, hdd, hdlen, hnc, hmidb, hcopy, hnull, hframe⟩
  · subst mid
    subst r
    let lc1 := lc.upd 8 (.int IntTy.i32 0)
    have h8_1 : lc1 8 = some (.int IntTy.i32 0) := by simp [lc1]
    have hite8 : ExS Gen.prog ⟨lc1, m, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 8)) rbRet0 .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc1, m, false⟩ :=
      ExS.ite (bc := true) (evLnot_i32_zero (EvE.var h8_1)) (truthy_boolVal true) (ExS.ret (EvE.const _))
    refine ⟨lc1, .int IntTy.i32 0, m, ExS.seq hres (ExS.seq_ret hite8), Or.inl ⟨rfl, ?_, hv_src⟩⟩
    exact ⟨ptr,⟨blk,hm,hbm,hlen,ht,h8,h16,hold⟩,.inl rfl,fun _ _ _ _ _ => rfl⟩
  · subst r
    let lc1 := lc.upd 8 (.int IntTy.i32 1)
    have h8_1 : lc1 8 = some (.int IntTy.i32 1) := by simp [lc1]
    have h0_1 : lc1 0 = some (.ptr b o) := by simp [lc1, Locals.upd, h0]
    have h1_1 : lc1 1 = some (.ptr kb ko) := by simp [lc1, Locals.upd, h1]
    have h2_1 : lc1 2 = some (.int IntTy.u64 key.length) := by simp [lc1, Locals.upd, h2]
    have h3_1 : lc1 3 = some (.ptr s so) := by simp [lc1, Locals.upd, h3]
    have hite8 : ExS Gen.prog ⟨lc1, mid, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 8)) rbRet0 .skip)
        .normal ⟨lc1, mid, false⟩ :=
      ExS.ite (bc := false) (evLnot_i32_one (EvE.var h8_1)) (truthy_boolVal false) ExS.skip
    have hmidb' : mid b = some (splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))) := hmidb
    have hkd : kb ≠ d := by intro e; subst e; rw [hmd0] at hmk; cases hmk
    have hmidkb : mid kb = some kblk := by
      rw [hframe kb hkb_b hkd hkb_ro hkbm]
      exact hmk
    obtain ⟨lf, rout, out, hafter, hp⟩ := objAfterReserve_exs lc1 m mid b o s so d key es v
      blk src kblk data ptr ids children kb ko h0_1 h1_1 h2_1 h3_1 hmidkb hm hs hmd0 hmk hbs hsm hbm hkbm
      hlen hsrc hkl (by omega) ht h8 h16 hkt hne hk64 hold hv_src hso hnd hnone hsep hmidb' hdd
      (by rw [hdlen]; omega) hdb hdm
      (fun ob oblk hptr hob hsize => (hcopy ob oblk hptr hob hsize).2) hframe
    exact ⟨lf, rout, out, ExS.seq hres (ExS.seq hite8 hafter), hp⟩


private theorem objExistValAt (lc : Locals) (m : Mem) (b o ab vp s so j : Nat)
    (key : Bytes) (es : List (Bytes × Value)) (v ve : Value) (blk ablk src : Block)
    (ids children : List Nat)
    (h3 : lc 3 = some (.ptr s so)) (h4 : lc 4 = some (.ptr vp 0))
    (hm : m b = some blk) (hbm : b ≠ allocMetaBlockId) (hlen : o+24 ≤ blk.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack (.ptr ab 0)))
    (h16 : Fld blk (o+16) es.length)
    (hab_lt : ab < 4294967295) (hab_b : ab ≠ b) (hab_s : ab ≠ s)
    (hab_not_ids : ab ∉ ids) (hab_not_ch : ab ∉ children) (hablk : m ab = some ablk)
    (hab_size : 24*es.length ≤ ablk.length) (hlist : ObjListAt m ab 0 es ids)
    (hs : m s = some src) (hsrc : so+24 ≤ src.length) (hsm : s ≠ allocMetaBlockId)
    (hv_src : ValAt m s so v children) (hbs : b ≠ s)
    (hj : j < es.length) (hgetj : es[j]? = some (key, ve))
    (hmin : ∀ k kk, k < j → es[k]? = some kk → kk.1 ≠ key)
    (hfl : Fld ablk (24*j+16) (ptrPack (.ptr vp 0))) (hne : key ≠ [])
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId) :
    ∃ out, ExS Gen.prog ⟨lc, m, false⟩ objExistSt (.ret (some (.int IntTy.i32 1)))
      ⟨lc, out, false⟩ ∧
      ValAt out s so .null [] ∧
      (∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
        ObjectEffect m out b s (ab :: (ids ++ children)) outIds) := by
  have hgetj' := hgetj
  rw [List.getElem?_eq_getElem hj] at hgetj'
  replace hgetj' := Option.some.inj hgetj'
  obtain ⟨preIds, eIds, postIds, hids_eq, hpre, hsing, hpost⟩ :=
    ObjListAt.splitAt' hlist j hj
  simp only [Nat.zero_add] at hsing hids_eq hpost
  rw [hgetj'] at hsing
  cases hsing with
  | cons_nil => exact (hne rfl).elim
  | cons_some a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    rename_i kb1 vp1 kbblk1 vids1 rids1
    cases a13
    have vp_eq : vp1 = vp := by
      obtain ⟨bb, hmb, hfl12⟩ := a12
      have hbb : bb = ablk := Option.some.inj (hmb.symm.trans hablk)
      subst hbb
      exact (ptrPack_inj (by decide) (by decide) (fld_inj' hfl12 hfl)).1
    subst vp1
    simp only [List.append_nil] at hids_eq
    have hids_clean : ids = (preIds ++ (kb1 :: vp :: vids1)) ++ postIds := by
      rw [hids_eq]
      exact (List.append_assoc _ _ _).symm
    have hnd_ids : ids.Nodup := (List.nodup_append.mp hnd).1
    have hpn : ((preIds ++ (kb1 :: vp :: vids1)) ++ postIds).Nodup := by
      rw [← hids_clean]
      exact hnd_ids
    have hndA := (List.nodup_append (l₁ := preIds ++ (kb1 :: vp :: vids1)) (l₂ := postIds)).mp hpn
    have hndB := (List.nodup_append (l₁ := preIds) (l₂ := kb1 :: vp :: vids1)).mp hndA.1
    have hpre_sub : ∀ x ∈ preIds, x ∈ ids := by
      intro x hx
      rw [hids_clean]
      exact List.mem_append_left postIds (List.mem_append_left (kb1 :: vp :: vids1) hx)
    have hpost_sub : ∀ x ∈ postIds, x ∈ ids := by
      intro x hx
      rw [hids_clean]
      exact List.mem_append_right (preIds ++ (kb1 :: vp :: vids1)) hx
    have hE_sub : ∀ x ∈ (kb1 :: vp :: vids1), x ∈ ids := by
      intro x hx
      rw [hids_clean]
      exact List.mem_append_left postIds (List.mem_append_right preIds hx)
    have hvp_mem : vp ∈ ids := hE_sub vp (by simp)
    have hps : vp ≠ s := (hsep vp (List.mem_append_left _ hvp_mem)).2.1
    have hsv : s ∉ vids1 := by
      intro hsmem
      have hs_in : s ∈ ids := hE_sub s (by simp [hsmem])
      exact (hsep s (List.mem_append_left _ hs_in)).2.1 rfl
    have hcd : ∀ x ∈ children, x ≠ vp ∧ x ∉ vids1 ∧ x ≠ s := by
      intro x hx
      refine ⟨?_, ?_, (hsep x (List.mem_append_right _ hx)).2.1⟩
      · intro he
        exact (List.nodup_append.mp hnd).2.2 vp hvp_mem x hx he.symm
      · intro hxv
        have hxv' : x ∈ ids := hE_sub x (by simp only [List.mem_cons]; exact Or.inr (Or.inr hxv))
        exact (List.nodup_append.mp hnd).2.2 x hxv' x hx rfl
    obtain ⟨out, hex, hout_s, hvvp, hframe⟩ :=
      objExistSt_exs lc m vp s so ve v vids1 children src h3 h4 a11 hv_src hs hsrc hsm hps hsv hcd
    have hout_ab : out ab = some ablk := by
      have hab_ne_vp : ab ≠ vp := fun e => hab_not_ids (e ▸ hvp_mem)
      have hab_not_vids : ab ∉ vids1 := by
        intro hmem
        exact hab_not_ids (hE_sub ab (by simp [hmem]))
      rw [hframe ab hab_ne_vp hab_not_vids hab_s]
      exact hablk
    have hE_disj : ∀ x, (x ∈ preIds ∨ x ∈ postIds) → x ≠ vp ∧ x ∉ vids1 := by
      intro x hx
      constructor
      · intro he
        rcases hx with h1 | h1
        · exact hndB.2.2 x h1 vp (by simp) he
        · exact hndA.2.2 vp (by simp) x h1 (by simp [he])
      · intro hxv
        rcases hx with h1 | h1
        · exact hndB.2.2 x h1 x (by simp [hxv]) rfl
        · exact hndA.2.2 x (by simp [hxv]) x h1 (by simp [hxv])
    have hpost' : ObjListAt m ab (0 + 24*(j+1)) (es.drop (j+1)) postIds := by
      simpa using hpost
    have hpreOut : ObjListAt out ab 0 (es.take j) preIds :=
      ObjListAt.congr hpre (by rw [hout_ab]; exact hablk.symm) (fun x hx =>
        hframe x (hE_disj x (Or.inl hx)).1 (hE_disj x (Or.inl hx)).2
          (hsep x (List.mem_append_left _ (hpre_sub x hx))).2.1)
    have hpostOut : ObjListAt out ab (0 + 24*(j+1)) (es.drop (j+1)) postIds :=
      ObjListAt.congr hpost' (by rw [hout_ab]; exact hablk.symm) (fun x hx =>
        hframe x (hE_disj x (Or.inr hx)).1 (hE_disj x (Or.inr hx)).2
          (hsep x (List.mem_append_left _ (hpost_sub x hx))).2.1)
    have hkb1_in : kb1 ∈ ids := hE_sub kb1 (by simp)
    have hkb1_disj : kb1 ≠ vp ∧ kb1 ∉ vids1 := by
      have hE_nd : (kb1 :: vp :: vids1).Nodup := hndB.2.1
      exact ⟨fun e => (List.nodup_cons.mp hE_nd).1 (by simp [e]),
        fun hm => (List.nodup_cons.mp hE_nd).1 (by simp [hm])⟩
    have hout_kb : out kb1 = some kbblk1 := by
      rw [hframe kb1 hkb1_disj.1 hkb1_disj.2 (hsep kb1 (List.mem_append_left _ hkb1_in)).2.1]
      exact a4
    have hnewSing : ObjListAt out ab (0 + 24*j) [(key, v)] (kb1 :: (vp :: (children ++ []))) := by
      apply ObjListAt.one_some a1 a2 a3 hout_kb a5 a6 _ a8 a9 (valAt_blk24' hvvp) hvvp _
      · obtain ⟨b7, hab7, hlen7, hk_fld, hkl_fld⟩ := a7
        have hb7 : b7 = ablk := Option.some.inj (hab7.symm.trans hablk)
        subst b7
        exact ⟨ablk, hout_ab, by simpa using hlen7, by simpa using hk_fld, by simpa using hkl_fld⟩
      · refine ⟨ablk, hout_ab, ?_⟩
        simpa using hfl
    have hlistOut := ObjListAt.replaceSlice hpreOut hnewSing hpostOut (by omega)
    simp only [List.append_nil] at hlistOut
    rw [List.append_assoc] at hlistOut
    have hb_not_ids : b ∉ ids := by
      intro hmem
      exact (hsep b (List.mem_append_left _ hmem)).1 rfl
    have hout_b : out b = some blk := by
      have hb_vp : b ≠ vp := fun e => hb_not_ids (e ▸ hvp_mem)
      have hb_vids : b ∉ vids1 := by
        intro hmem
        exact hb_not_ids (hE_sub b (by simp [hmem]))
      rw [hframe b hb_vp hb_vids hbs]
      exact hm
    have hLlen : (es.take j ++ (key, v) :: es.drop (j+1)).length = es.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop]
      omega
    have hsub : ∀ x ∈ (preIds ++ (kb1 :: vp :: children ++ postIds)), x ∈ ids ++ children := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact List.mem_append_left _ (hpre_sub x h1)
      · rcases List.mem_append.mp h1 with h2 | h2
        · have hx' : x ∈ (kb1 :: vp :: vids1) ∨ x ∈ children := by
            simp only [List.mem_cons] at h2 ⊢
            rcases h2 with e | e | h3
            · exact Or.inl (by simp [e])
            · exact Or.inl (by simp [e])
            · exact Or.inr h3
          rcases hx' with h3 | h3
          · exact List.mem_append_left _ (hE_sub x h3)
          · exact List.mem_append_right _ h3
        · exact List.mem_append_left _ (hpost_sub x h2)
    have hkn : kb1 ∉ children := by
      intro hm
      exact (List.nodup_append.mp hnd).2.2 kb1 hkb1_in kb1 hm rfl
    have hvn : vp ∉ children := by
      intro hm
      exact (List.nodup_append.mp hnd).2.2 vp hvp_mem vp hm rfl
    have hd : ∀ x ∈ children, x ∉ preIds ∧ x ∉ postIds := by
      intro x hx
      exact ⟨fun hm => (List.nodup_append.mp hnd).2.2 x (hpre_sub x hm) x hx rfl,
        fun hm => (List.nodup_append.mp hnd).2.2 x (hpost_sub x hm) x hx rfl⟩
    have hN_new : (preIds ++ (kb1 :: vp :: children ++ postIds)).Nodup := by
      have hbase : (preIds ++ (kb1 :: vp :: (vids1 ++ [])) ++ postIds).Nodup := by
        rw [hids_eq] at hnd_ids
        simpa using hnd_ids
      have h1 := nd_tail_replace (P := preIds) (kb := kb1) (vp := vp) (oldIds := vids1)
        (newIds := children) (S := postIds) hbase (ValAt_nodup hvvp) hkn hvn
        (fun x hx => hd x hx)
      simpa using h1
    have hab_e : ab ∉ preIds ++ (kb1 :: vp :: children ++ postIds) := by
      intro hmem
      rcases List.mem_append.mp (hsub ab hmem) with h1 | h1
      · exact hab_not_ids h1
      · exact hab_not_ch h1
    have hbn : b ∉ ab :: (preIds ++ (kb1 :: vp :: children ++ postIds)) := by
      intro hmem
      rcases List.mem_cons.mp hmem with h1 | h2
      · exact hab_b h1.symm
      · exact (hsep b (hsub b h2)).1 rfl
    have hnd_all : (ab :: (preIds ++ (kb1 :: vp :: children ++ postIds))).Nodup :=
      List.nodup_cons.mpr ⟨hab_e, hN_new⟩
    have hLne : es.take j ++ (key, v) :: es.drop (j+1) ≠ [] := by
      intro h
      rw [h] at hLlen
      simp only [List.length_nil] at hLlen
      omega
    have hvL := valAt_object_of_ne_nil hLne hout_b hbm hlen ht hab_lt hab_b
      (by unfold allocMetaBlockId; omega) ⟨ablk, hout_ab, by rw [hLlen]; exact hab_size⟩
      h8 (by rw [hLlen]; exact h16) hlistOut hnd_all hbn
    rw [← setKey_replace' es j hgetj hmin] at hvL
    refine ⟨out, hex, hout_s, _, hvL, ?_, ?_⟩
    · intro x hx
      exact .inl (List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hsub x)))
    · intro x _ _ xs _ xo
      have xi : x ∉ ids := fun hi => xo (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
      exact hframe x (fun e => xi (e.symm ▸ hvp_mem))
        (fun hi => xi (hE_sub x (by simp [hi]))) xs


theorem object_set_take_n_correct {b o s so kb ko : Nat} {blk src kblk : Block} {ptr : Val}
    {key : Bytes} {es : List (Bytes × Value)} {v : Value} {ids children : List Nat} {m : Mem}
    (lc : Locals) (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.int IntTy.u64 key.length)) (h3 : lc 3 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src) (hmk : m kb = some kblk)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length) (hkl : ko + key.length ≤ kblk.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hkt : (kblk.drop ko).take key.length = key)
    (hne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hmul : 24*(es.length + 1) < 18446744073709551616)
    (hold : ObjStorage m ptr es ids) (hv_src : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hkb_b : kb ≠ b) (hkb_ro : kb ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr)
    (hab_sep : es ≠ [] → ∀ a0, ptr = .ptr a0 0 →
      a0 ≠ b ∧ a0 ≠ s ∧ a0 ∉ ids ∧ a0 ∉ children) :
    ∃ lf r out, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_object_set_take_n.body
      (.ret (some r)) ⟨lf, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ InsertFailure m out b o es ptr ids ∧ ValAt out s so v children) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = m kb) ∧
          ObjectEffect m out b s (reserveOldIds ptr ++ (ids ++ children)) outIds)) := by
  rw [objSetN_body]
  have hg := objGuard_pass (lc := lc) (m := m) (b := b) (o := o) (kb := kb) (ko := ko)
    (s := s) (so := so) (blk := blk) hm hlen ht h0 h1 h3
  obtain ⟨ab, ablk, hp_eq, hab⟩ :
      ∃ ab ablk, (es ≠ [] → ptr = .ptr ab 0) ∧
        (es ≠ [] → ab < 4294967295 ∧ m ab = some ablk ∧
          Fld blk (o+8) (ptrPack (.ptr ab 0)) ∧ 24*es.length ≤ ablk.length ∧
          ObjListAt m ab 0 es ids) := by
    rcases hold with ⟨hp, he, _⟩ | ⟨a, old, hp, ha, hma, hsize, hlist⟩
    · exact ⟨0, [], fun h => by exact (h he).elim, fun h => by exact (h he).elim⟩
    · refine ⟨a, old, fun _ => hp, fun _ => ?_⟩
      exact ⟨ha, hma, by rw [← hp]; exact h8, hsize, hlist⟩
  obtain ⟨r, hcall, hcpost⟩ := objGetMutN_call (lc := lc) (m := m) (b := b) (o := o)
    (ab := ab) (kb := kb) (ko := ko) (blk := blk) (ablk := ablk) (kblk := kblk) (es := es) (ids := ids)
    hm hlen ht h16 (fun he => by obtain ⟨h1, h2, h3, _, h5⟩ := hab he; exact ⟨h1, h2, h3, h5⟩)
    hmk hkl hkt hne (by omega) h0 h1 h2
  let lc4 := lc.upd 4 r
  have h0_4 : lc4 0 = some (.ptr b o) := by simp [lc4, Locals.upd, h0]
  have h1_4 : lc4 1 = some (.ptr kb ko) := by simp [lc4, Locals.upd, h1]
  have h2_4 : lc4 2 = some (.int IntTy.u64 key.length) := by simp [lc4, Locals.upd, h2]
  have h3_4 : lc4 3 = some (.ptr s so) := by simp [lc4, Locals.upd, h3]
  rcases hcpost with ⟨hr0, hnone⟩ | ⟨ve, j, vp, vids, hrp, hfind, hgetj, hj, hmin, hfl, hvj, hvsub⟩
  · have h4n : lc4 4 = some .null := by simp [lc4, Locals.upd, hr0]
    have hite : ExS Gen.prog ⟨lc4, m, false⟩ (.ite (.var 4) objExistSt .skip) .normal
        ⟨lc4, m, false⟩ := ExS.ite (bc := false) (EvE.var h4n) (by rfl) ExS.skip
    obtain ⟨lf, rout, out, hafter, hp⟩ := objNewKeySt_exs lc4 m b o s so key es v blk src kblk
      ptr ids children kb ko h0_4 h1_4 h2_4 h3_4 hm hs hmk hbs hsm hbm hkbm hlen hsrc hkl ht h8 h16
      hkt hne hk64 hmul hold hv_src hbo hso hkb_b hkb_ro hnd hnone hsep
    exact ⟨lf, rout, out, ExS.seq hg (ExS.seq hcall (ExS.seq hite hafter)), hp⟩
  · subst r
    have hene : es ≠ [] := by
      intro he
      rw [he] at hfind
      simp at hfind
    obtain ⟨hab_lt, hab_m, hab_f8, hab_size, hab_list⟩ := hab hene
    have hp_ab : ptr = .ptr ab 0 := hp_eq hene
    obtain ⟨hab_b, hab_s, hab_not_ids, hab_not_ch⟩ := hab_sep hene ab hp_ab
    have h4p : lc4 4 = some (.ptr vp 0) := by simp [lc4, Locals.upd]
    have hsep3 : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId :=
      fun x hx => ⟨(hsep x hx).1, (hsep x hx).2.1, (hsep x hx).2.2.1⟩
    obtain ⟨out, hexist, hout_s, outIds, hvout, effect⟩ := objExistValAt lc4 m b o ab vp s so j key es v ve
      blk ablk src ids children h3_4 h4p hm hbm hlen ht hab_f8 h16 hab_lt hab_b hab_s hab_not_ids
      hab_not_ch hab_m hab_size hab_list hs hsrc hsm hv_src hbs hj hgetj hmin hfl (hne.elim id fun h => h _ (List.mem_of_getElem? hgetj)) hnd hsep3
    have hite : ExS Gen.prog ⟨lc4, m, false⟩ (.ite (.var 4) objExistSt .skip)
        (.ret (some (.int IntTy.i32 1))) ⟨lc4, out, false⟩ :=
      ExS.ite (bc := true) (EvE.var h4p) (by rfl) hexist
    exact ⟨lc4, .int IntTy.i32 1, out, ExS.seq hg (ExS.seq hcall (ExS.seq_ret hite)),
      Or.inr ⟨rfl, hout_s, outIds, hvout, (fun hn => by rw [hn] at hfind; contradiction), by simpa [hp_ab,reserveOldIds] using effect⟩⟩


theorem object_set_take_correct {b o s so kb ko : Nat} {blk src : Block} {ptr : Val}
    {kp : Val} {key : Bytes} {es : List (Bytes × Value)} {v : Value} {ids children : List Nat} {m : Mem}
    (lc : Locals) (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some kp)
    (h2 : lc 2 = some (.ptr s so))
    (hkp : kp = .null ∨ kp = .ptr kb ko)
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hne : key ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hmul : 24*(es.length + 1) < 18446744073709551616)
    (hold : ObjStorage m ptr es ids) (hv_src : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hkb_b : kb ≠ b) (hkb_ro : kb ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr)
    (hab_sep : es ≠ [] → ∀ a0, ptr = .ptr a0 0 →
      a0 ≠ b ∧ a0 ≠ s ∧ a0 ∉ ids ∧ a0 ∉ children)
    (hkey : kp = .ptr kb ko → KeyAt m (.ptr kb ko) key) :
    ∃ lf r out, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_object_set_take.body
      (.ret (some r)) ⟨lf, out, false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ ObjFieldsAt out b o es ∧ ValAt out s so v children) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = m kb) ∧
          ObjectEffect m out b s (reserveOldIds ptr ++ (ids ++ children)) outIds)) := by
  rcases hkp with hnull | hptr
  · subst kp
    have hguard : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 1)) rbRet0 .skip) (.ret (some (.int IntTy.i32 0)))
        ⟨lc, m, false⟩ :=
      ExS.ite (bc := true) (evLnotNull (EvE.var h1)) (truthy_boolVal true) (ExS.ret (EvE.const _))
    refine ⟨lc, .int IntTy.i32 0, m, ExS.seq_ret hguard, Or.inl ⟨rfl, ?_, hv_src⟩⟩
    exact ⟨blk, ptr, ids, hm, hbm, hlen, ht, h8, h16, hold⟩
  · subst kp
    obtain ⟨kb1, ko1, kblk, hpe, hkb, hkt1, h0key⟩ := hkey rfl
    injection hpe with hkb_eq hko_eq
    subst kb1
    subst ko1
    have hl := congrArg List.length hkt1
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hl
    have hle : key.length + 1 ≤ kblk.length - ko := by
      by_cases hcon : key.length + 1 ≤ kblk.length - ko
      · exact hcon
      · rw [Nat.min_eq_right (by omega)] at hl
        omega
    have hkl : ko + key.length ≤ kblk.length := by omega
    have hkt' : (kblk.drop ko).take key.length = key := by
      have h := congrArg (List.take key.length) hkt1
      rw [List.take_take, Nat.min_eq_left (by omega)] at h
      simpa using h
    have hget : ∀ i, i < key.length + 1 → kblk[ko + i]? = (key ++ [0])[i]? := by
      intro i hi
      rw [← hkt1, List.getElem?_take_of_lt hi, List.getElem?_drop]
    have hstr : strlenFrom kblk ko = some (ko + key.length) := by
      refine strlenFrom_eq_of kblk key.length ko ?_ ?_
      · rw [hget _ (by omega)]; simp
      · intro i hi
        rw [hget _ (by omega), List.getElem?_append_left hi]
        intro h; exact h0key (List.mem_of_getElem? h)
    have hguard : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 1)) rbRet0 .skip) .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) (truthy_boolVal false) ExS.skip
    have hstrlen : EvE Gen.prog ⟨lc, m, false⟩ (.strlen (.var 1)) (.int IntTy.u64 key.length) :=
      EvE.strlen (EvE.var h1) (by simp [strlenAt, hkb, hstr])
    have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
        [(.var 0), (.var 1), (.strlen (.var 1)), (.var 2)]
        [.ptr b o, .ptr kb ko, .int IntTy.u64 key.length, .ptr s so] :=
      EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons hstrlen
        (EvArgs.cons (EvE.var h2) EvArgs.nil)))
    let lc_in := frameLocals [0, 1, 2, 3] [.ptr b o, .ptr kb ko, .int IntTy.u64 key.length, .ptr s so]
    obtain ⟨lf_in, r, out, hex, hp⟩ := object_set_take_n_correct lc_in (by rfl) (by rfl) (by rfl) (by rfl)
      hm hs hkb hbs hsm hbm hkbm hlen hsrc hkl ht h8 h16 hkt' (.inl hne) hk64 hmul hold hv_src hbo hso
      hkb_b hkb_ro hnd hsep hab_sep
    have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 3) (f := 267)
      (args := [(.var 0), (.var 1), (.strlen (.var 1)), (.var 2)])
      (vs := [.ptr b o, .ptr kb ko, .int IntTy.u64 key.length, .ptr s so])
      (fn := Gen.tg3json_object_set_take_n) hargs rfl rfl hex
    have h3r : (lc.upd 3 r) 3 = some r := by simp [Locals.upd]
    have hret : ExS Gen.prog ⟨lc.upd 3 r, out, false⟩ (.ret (some (.var 3)))
        (.ret (some r)) ⟨lc.upd 3 r, out, false⟩ := ExS.ret (EvE.var h3r)
    exact ⟨lc.upd 3 r, r, out, ExS.seq hguard (ExS.seq hcall hret),
      hp.imp_left fun ⟨fail,hf,hv⟩ => ⟨fail,hf.fields,hv⟩⟩

end GlTF.C.Proofs
