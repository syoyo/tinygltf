/-
  T4 JSON tree parser: freeing a `tg3json_value` tree (`tg3json_value_free`).

  `ValW`/`ValListW`/`ObjListW` weaken the representation by not requiring an
  unused key-block witness for an empty object key; `ValAt` implies it.
-/
import GlTF.C.Proofs.T4TreeBase

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Postcondition and weakened representation -/

def VFreePost (m m' : Mem) (b o : Nat) (ids : List Nat) : Prop :=
  ValAt m' b o .null [] ∧
  (∃ blk0 blk', m b = some blk0 ∧ m' b = some blk' ∧ blk'.length = blk0.length ∧
      blk'.drop (o + 24) = blk0.drop (o + 24) ∧ blk'.take o = blk0.take o) ∧
  (∀ x ∈ ids, m' x = none) ∧
  (∀ x, x ≠ b → x ∉ ids → m' x = m x) ∧
  readAllocMeta m' = readAllocMeta m ∧
  (AllocInv m → AllocInv m')

mutual
inductive ValW (m : Mem) : Nat → Nat → Value → List Nat → Prop
  | null {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 0 → ValW m b o .null []
  | bool {b o : Nat} {blk : Block} {v : Bool} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 1 → Fld32 blk (o + 8) (if v then 1 else 0) →
      ValW m b o (.bool v) []
  | int {b o : Nat} {blk : Block} {n : Int} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 2 → Fld blk (o + 8) (IntTy.i64.wrap n) →
      ValW m b o (.int n) []
  | real {b o : Nat} {blk : Block} {x : Binary64} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 3 → Fld blk (o + 8) (b64Bits x) →
      ValW m b o (.real x) []
  | string {b o : Nat} {blk : Block} {s : Bytes} {p : Nat} {ids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 4 → Fld blk (o + 8) p → Fld blk (o + 16) s.length →
      StrRepAt m p s ids → ids.Nodup → b ∉ ids →
      ValW m b o (.string s) ids
  | array_nil {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 5 → Fld blk (o + 8) 0 → Fld blk (o + 16) 0 →
      ValW m b o (.array []) []
  | array_cons {b o : Nat} {blk : Block} {v : Value} {vs : List Value}
      {ab : Nat} {vids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 5 →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk : Block, m ab = some ablk ∧ 24 * (v :: vs).length ≤ ablk.length) →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) →
      Fld blk (o + 16) (v :: vs).length →
      ValListW m ab 0 (v :: vs) vids →
      (ab :: vids).Nodup → b ∉ ab :: vids →
      ValW m b o (.array (v :: vs)) (ab :: vids)
  | object_nil {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 6 → Fld blk (o + 8) 0 → Fld blk (o + 16) 0 →
      ValW m b o (.object []) []
  | object_cons {b o : Nat} {blk : Block} {k : Bytes} {v : Value}
      {es : List (Bytes × Value)} {ab : Nat} {eids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 6 →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk : Block, m ab = some ablk ∧ 24 * ((k, v) :: es).length ≤ ablk.length) →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) →
      Fld blk (o + 16) ((k, v) :: es).length →
      ObjListW m ab 0 ((k, v) :: es) eids →
      (ab :: eids).Nodup → b ∉ ab :: eids →
      ValW m b o (.object ((k, v) :: es)) (ab :: eids)

inductive ValListW (m : Mem) : Nat → Nat → List Value → List Nat → Prop
  | nil {b o : Nat} : ValListW m b o [] []
  | cons {b o : Nat} {v : Value} {vs : List Value} {ids1 ids2 : List Nat} :
      ValW m b o v ids1 → ValListW m b (o + 24) vs ids2 →
      ValListW m b o (v :: vs) (ids1 ++ ids2)

inductive ObjListW (m : Mem) : Nat → Nat → List (Bytes × Value) → List Nat → Prop
  | nil {b o : Nat} : ObjListW m b o [] []
  | cons {b o : Nat} {kz : Bool} {k : Bytes} {v : Value} {es : List (Bytes × Value)}
      {kb vptr : Nat} {kblk : Block} {vids rids : List Nat} :
      (kz = true ∨ (kb < 4294967295 ∧ kb ≠ b ∧ kb ≠ allocMetaBlockId ∧
        m kb = some kblk ∧ k.length + 1 ≤ kblk.length ∧
        List.take (k.length + 1) kblk = k ++ [0])) →
      (∃ blk : Block, m b = some blk ∧ o + 24 ≤ blk.length ∧
        Fld blk o (if kz = true then 0 else ptrPack (.ptr kb 0)) ∧
        Fld blk (o + 8) k.length) →
      vptr < 4294967295 → vptr ≠ allocMetaBlockId →
      (∃ vblk : Block, m vptr = some vblk ∧ 24 ≤ vblk.length) →
      ValW m vptr 0 v vids →
      (∃ blk : Block, m b = some blk ∧ Fld blk (o + 16) (ptrPack (.ptr vptr 0))) →
      ObjListW m b (o + 24) es rids →
      ObjListW m b o ((k, v) :: es)
        ((if kz = true then [] else [kb]) ++ (vptr :: (vids ++ rids)))

end

/-! ### Ranks for induction -/

mutual
def vfValRank : Value → Nat
  | .string _ => 1
  | .array vs => 1 + vfListRank vs
  | .object es => 1 + vfObjRank es
  | _ => 1
def vfListRank : List Value → Nat
  | [] => 0
  | v :: vs => 1 + vfValRank v + vfListRank vs
def vfObjRank : List (Bytes × Value) → Nat
  | [] => 0
  | (_, v) :: es => 1 + vfValRank v + vfObjRank es
end

/-! ### `ValAt` implies the weakened representation -/

theorem vfree_ValAt_to_ValW :
    ∀ n, (∀ {m b o v ids}, vfValRank v ≤ n → ValAt m b o v ids → ValW m b o v ids) ∧
         (∀ {m b o vs ids}, vfListRank vs ≤ n → ValListAt m b o vs ids → ValListW m b o vs ids) ∧
         (∀ {m b o es ids}, vfObjRank es ≤ n → ObjListAt m b o es ids → ObjListW m b o es ids) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro m b o v ids hle h
      cases h with
      | null hm hmeta hlen hf => exact ValW.null hm hmeta hlen hf
      | bool hm hmeta hlen hf hg => exact ValW.bool hm hmeta hlen hf hg
      | int hm hmeta hlen hf hg => exact ValW.int hm hmeta hlen hf hg
      | real hm hmeta hlen hf hg => exact ValW.real hm hmeta hlen hf hg
      | string hm hmeta hlen hf hp hl hstr hnd hb =>
          exact ValW.string hm hmeta hlen hf hp hl hstr hnd hb
      | array_nil hm hmeta hlen hf hp hl =>
          exact ValW.array_nil hm hmeta hlen hf hp hl
      | @array_cons bb oo blk1 vv vvss ab1 vids1 hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
          have hchild : vfListRank (vv :: vvss) < n := by
            simp [vfValRank] at hle; omega
          have hw : ValListW m ab1 0 (vv :: vvss) vids1 :=
            (ih (vfListRank (vv :: vvss)) hchild).2.1 (Nat.le_refl _) hlist
          exact ValW.array_cons hm hmeta hlen hf hab habne habmeta hablk hp hl hw hnd hb
      | object_nil hm hmeta hlen hf hp hl =>
          exact ValW.object_nil hm hmeta hlen hf hp hl
      | @object_cons bb oo blk1 kk vv eess ab1 eids1 hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
          have hchild : vfObjRank ((kk, vv) :: eess) < n := by
            simp [vfValRank] at hle; omega
          have hw : ObjListW m ab1 0 ((kk, vv) :: eess) eids1 :=
            (ih (vfObjRank ((kk, vv) :: eess)) hchild).2.2 (Nat.le_refl _) hlist
          exact ValW.object_cons hm hmeta hlen hf hab habne habmeta hablk hp hl hw hnd hb
    · intro m b o vs ids hle h
      cases h with
      | nil => exact ValListW.nil
      | @cons _ _ vv vvss ids1 ids2 hhead htail =>
          have hv : vfValRank vv < n := by simp [vfListRank] at hle; omega
          have ht : vfListRank vvss < n := by simp [vfListRank] at hle; omega
          have hwv : ValW m b o vv ids1 := (ih (vfValRank vv) hv).1 (Nat.le_refl _) hhead
          have hwt : ValListW m b (o + 24) vvss ids2 :=
            (ih (vfListRank vvss) ht).2.1 (Nat.le_refl _) htail
          exact ValListW.cons hwv hwt
    · intro m b o es ids hle h
      cases h with
      | nil => exact ObjListW.nil
      | @cons_nil _ _ vv eess vptr1 vids1 rids1
          hp hvmeta hvblk hval hblock htail =>
          have hv : vfValRank vv < n := by simp [vfObjRank] at hle; omega
          have ht : vfObjRank eess < n := by simp [vfObjRank] at hle; omega
          have hwv : ValW m vptr1 0 vv vids1 := (ih (vfValRank vv) hv).1 (Nat.le_refl _) hval
          have hwt : ObjListW m b (o + 24) eess rids1 :=
            (ih (vfObjRank eess) ht).2.2 (Nat.le_refl _) htail
          rcases hblock with ⟨blk, hm, hlen, hf0, hf8, hf16⟩
          exact ObjListW.cons (kz := true) (kb := 0) (kblk := []) (Or.inl rfl) ⟨blk, hm, hlen, hf0, hf8⟩
            hp hvmeta hvblk hwv ⟨blk, hm, hf16⟩ hwt
      | @cons_some _ _ kk vv eess kb1 vptr1 kblk1 vids1 rids1
          hkb hbne hkbmeta hkblk hklen hktake hblock
          hvptr hvmeta hvblk hval hfield htail =>
          have hv : vfValRank vv < n := by simp [vfObjRank] at hle; omega
          have ht : vfObjRank eess < n := by simp [vfObjRank] at hle; omega
          have hwv : ValW m vptr1 0 vv vids1 := (ih (vfValRank vv) hv).1 (Nat.le_refl _) hval
          have hwt : ObjListW m b (o + 24) eess rids1 :=
            (ih (vfObjRank eess) ht).2.2 (Nat.le_refl _) htail
          have hkOr : false = true ∨ (kb1 < 4294967295 ∧ kb1 ≠ b ∧ kb1 ≠ allocMetaBlockId ∧
              m kb1 = some kblk1 ∧ kk.length + 1 ≤ kblk1.length ∧
              List.take (kk.length + 1) kblk1 = kk ++ [0]) :=
            Or.inr ⟨hkb, hbne, hkbmeta, hkblk, hklen, hktake⟩
          rcases hblock with ⟨blk, hm, hlen, hfp, hfl⟩
          have hcons := ObjListW.cons hkOr
            ⟨blk, hm, hlen, by simpa using hfp, hfl⟩
            hvptr hvmeta hvblk hwv hfield hwt
          simpa using hcons

theorem vfree_ValAt_to_ValW' {m b o v ids} (h : ValAt m b o v ids) : ValW m b o v ids :=
  (vfree_ValAt_to_ValW (vfValRank v)).1 (Nat.le_refl _) h

/-! ### Block/field frame lemmas -/

structure VFrame (m m' : Mem) (b o : Nat) (ids : List Nat) : Prop where
  blk : ∀ blk : Block, m b = some blk →
    ∃ blk' : Block, m' b = some blk' ∧ blk'.length = blk.length ∧ blk'.drop o = blk.drop o
  ids : ∀ x ∈ ids, m' x = m x

theorem vfree_drop_ge {blk blk' : Block} {o q : Nat}
    (hd : blk'.drop o = blk.drop o) (hoq : o ≤ q) :
    blk'.drop q = blk.drop q := by
  have h := congrArg (fun x => x.drop (q - o)) hd
  rw [List.drop_drop, List.drop_drop] at h
  have h1 : o + (q - o) = q := by omega
  rwa [h1] at h

theorem vfree_Fld_of_drop {blk blk' : Block} {o q v : Nat}
    (hlen : blk'.length = blk.length) (hd : blk'.drop o = blk.drop o)
    (hoq : o ≤ q) (hf : Fld blk q v) : Fld blk' q v := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, h3⟩
  · rw [hlen]; exact h1
  · rw [vfree_drop_ge hd hoq]; exact h2

theorem vfree_Fld32_of_drop {blk blk' : Block} {o q v : Nat}
    (hlen : blk'.length = blk.length) (hd : blk'.drop o = blk.drop o)
    (hoq : o ≤ q) (hf : Fld32 blk q v) : Fld32 blk' q v := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, h3⟩
  · rw [hlen]; exact h1
  · rw [vfree_drop_ge hd hoq]; exact h2

theorem vfree_StrRepAt_frame {m m' : Mem} {p : Nat} {s : Bytes} {ids : List Nat}
    (h : StrRepAt m p s ids) (hids : ∀ x ∈ ids, m' x = m x) : StrRepAt m' p s ids := by
  cases h with
  | nil => exact StrRepAt.nil
  | @some sb sblk ss hsb hne hm hlen htake =>
      have heq : m' sb = m sb := hids sb (by simp)
      exact StrRepAt.some hsb hne (by rw [heq]; exact hm) hlen htake

theorem vfree_VFrame_shift {m m' : Mem} {b o k : Nat} {ids : List Nat}
    (f : VFrame m m' b o ids) : VFrame m m' b (o + k) ids := by
  refine ⟨?_, f.ids⟩
  intro blk hm
  obtain ⟨blk', hm', hlen, hd⟩ := f.blk blk hm
  refine ⟨blk', hm', hlen, ?_⟩
  exact vfree_drop_ge hd (by omega)

/-! ### Preservation of the weakened representation under frames -/

theorem vfree_frame_all :
    ∀ n, (∀ {m m' b o v ids}, vfValRank v ≤ n → ValW m b o v ids →
          VFrame m m' b o ids → ValW m' b o v ids) ∧
         (∀ {m m' b o vs ids}, vfListRank vs ≤ n → ValListW m b o vs ids →
          VFrame m m' b o ids → ValListW m' b o vs ids) ∧
         (∀ {m m' b o es ids}, vfObjRank es ≤ n → ObjListW m b o es ids →
          VFrame m m' b o ids → ObjListW m' b o es ids) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro m m' b o v ids hle h fr
      cases h with
      | @null _ _ blk hm hmeta hlen hf =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          exact ValW.null hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
      | @bool _ _ blk vv hm hmeta hlen hf hg =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.bool hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf) ?_
          exact vfree_Fld32_of_drop hlen' hd' (by omega) hg
      | @int _ _ blk nn hm hmeta hlen hf hg =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.int hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf) ?_
          exact vfree_Fld_of_drop hlen' hd' (by omega) hg
      | @real _ _ blk xx hm hmeta hlen hf hg =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.real hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf) ?_
          exact vfree_Fld_of_drop hlen' hd' (by omega) hg
      | @string _ _ blk ss pp ids1 hm hmeta hlen hf hp hl hstr hnd hb =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.string hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
            (vfree_Fld_of_drop hlen' hd' (by omega) hp)
            (vfree_Fld_of_drop hlen' hd' (by omega) hl)
            ?_ hnd hb
          exact vfree_StrRepAt_frame hstr fr.ids
      | @array_nil _ _ blk hm hmeta hlen hf hp hl =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.array_nil hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
            (vfree_Fld_of_drop hlen' hd' (by omega) hp)
            (vfree_Fld_of_drop hlen' hd' (by omega) hl)
      | @array_cons _ _ blk vv vvss ab ids1 hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          have hfr_ab : VFrame m m' ab 0 ids1 := by
            refine ⟨?_, ?_⟩
            · intro ablk hmal
              have heq : m' ab = m ab := fr.ids ab (by simp)
              have hmab : m' ab = some ablk := by rw [heq]; exact hmal
              exact ⟨ablk, hmab, rfl, rfl⟩
            · intro x hx
              exact fr.ids x (by simp [hx])
          have hchild : vfListRank (vv :: vvss) < n := by
            simp [vfValRank] at hle; omega
          have hw : ValListW m' ab 0 (vv :: vvss) ids1 :=
            (ih (vfListRank (vv :: vvss)) hchild).2.1 (Nat.le_refl _) hlist hfr_ab
          refine ValW.array_cons hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
            hab habne habmeta ?_
            (vfree_Fld_of_drop hlen' hd' (by omega) hp)
            (vfree_Fld_of_drop hlen' hd' (by omega) hl)
            hw hnd hb
          rcases hablk with ⟨ablk, hmal, hsz⟩
          have heq : m' ab = m ab := fr.ids ab (by simp)
          have hmab : m' ab = some ablk := by rw [heq]; exact hmal
          exact ⟨ablk, hmab, hsz⟩
      | @object_nil _ _ blk hm hmeta hlen hf hp hl =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          refine ValW.object_nil hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
            (vfree_Fld_of_drop hlen' hd' (by omega) hp)
            (vfree_Fld_of_drop hlen' hd' (by omega) hl)
      | @object_cons _ _ blk kk vv eess ab eids hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
          obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
          have hfr_ab : VFrame m m' ab 0 eids := by
            refine ⟨?_, ?_⟩
            · intro ablk hmal
              have heq : m' ab = m ab := fr.ids ab (by simp)
              have hmab : m' ab = some ablk := by rw [heq]; exact hmal
              exact ⟨ablk, hmab, rfl, rfl⟩
            · intro x hx
              exact fr.ids x (by simp [hx])
          have hchild : vfObjRank ((kk, vv) :: eess) < n := by
            simp [vfValRank] at hle; omega
          have hw : ObjListW m' ab 0 ((kk, vv) :: eess) eids :=
            (ih (vfObjRank ((kk, vv) :: eess)) hchild).2.2 (Nat.le_refl _) hlist hfr_ab
          refine ValW.object_cons hm' hmeta (by rw [hlen']; exact hlen)
            (vfree_Fld32_of_drop hlen' hd' (by omega) hf)
            hab habne habmeta ?_
            (vfree_Fld_of_drop hlen' hd' (by omega) hp)
            (vfree_Fld_of_drop hlen' hd' (by omega) hl)
            hw hnd hb
          rcases hablk with ⟨ablk, hmal, hsz⟩
          have heq : m' ab = m ab := fr.ids ab (by simp)
          have hmab : m' ab = some ablk := by rw [heq]; exact hmal
          exact ⟨ablk, hmab, hsz⟩
    · intro m m' b o vs ids hle h fr
      cases h with
      | nil => exact ValListW.nil
      | @cons _ _ vv vvss ids1 ids2 hhead htail =>
          have hv : vfValRank vv < n := by simp [vfListRank] at hle; omega
          have ht : vfListRank vvss < n := by simp [vfListRank] at hle; omega
          have hfr_head : VFrame m m' b o ids1 :=
            ⟨fr.blk, fun x hx => fr.ids x (by simp [hx])⟩
          have hhead' : ValW m' b o vv ids1 :=
            (ih (vfValRank vv) hv).1 (Nat.le_refl _) hhead hfr_head
          have hfr_tail : VFrame m m' b (o + 24) ids2 := by
            refine ⟨?_, ?_⟩
            · intro blk hm
              obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
              refine ⟨blk', hm', hlen', ?_⟩
              exact vfree_drop_ge hd' (by omega)
            · intro x hx
              exact fr.ids x (by simp [hx])
          have htail' : ValListW m' b (o + 24) vvss ids2 :=
            (ih (vfListRank vvss) ht).2.1 (Nat.le_refl _) htail hfr_tail
          exact ValListW.cons hhead' htail'
    · intro m m' b o es ids hle h fr
      cases h with
      | nil => exact ObjListW.nil
      | @cons _ _ kz kk vv eess kb1 vptr1 kblk1 vids1 rids1
          hkOr hblock hvptr hvmeta hvblk hval hfield htail =>
          have hv : vfValRank vv < n := by simp [vfObjRank] at hle; omega
          have ht : vfObjRank eess < n := by simp [vfObjRank] at hle; omega
          -- key-block condition
          have hkOr' : kz = true ∨ (kb1 < 4294967295 ∧ kb1 ≠ b ∧ kb1 ≠ allocMetaBlockId ∧
              m' kb1 = some kblk1 ∧ kk.length + 1 ≤ kblk1.length ∧
              List.take (kk.length + 1) kblk1 = kk ++ [0]) := by
            by_cases hk : kz = true
            · exact Or.inl hk
            · rcases hkOr with hk0 | hr
              · exact absurd hk0 hk
              · rcases hr with ⟨ha, hbne, hbmeta, hmb, hlenk, htake⟩
                have hkbids : kb1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
                  simp [hk]
                have heq : m' kb1 = m kb1 := fr.ids kb1 hkbids
                exact Or.inr ⟨ha, hbne, hbmeta, by rw [heq]; exact hmb, hlenk, htake⟩
          -- block b fields
          have hblock' : ∃ blk : Block, m' b = some blk ∧ o + 24 ≤ blk.length ∧
              Fld blk o (if kz = true then 0 else ptrPack (.ptr kb1 0)) ∧ Fld blk (o + 8) kk.length := by
            rcases hblock with ⟨blk, hm, hlen, hf, hlenk⟩
            obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
            exact ⟨blk', hm', by rw [hlen']; exact hlen,
              vfree_Fld_of_drop hlen' hd' (by omega) hf,
              vfree_Fld_of_drop hlen' hd' (by omega) hlenk⟩
          have hfield' : ∃ blk : Block, m' b = some blk ∧
              Fld blk (o + 16) (ptrPack (.ptr vptr1 0)) := by
            rcases hfield with ⟨blk, hm, hf⟩
            obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
            exact ⟨blk', hm', vfree_Fld_of_drop hlen' hd' (by omega) hf⟩
          have hvptr' : ∃ vblk, m' vptr1 = some vblk ∧ 24 ≤ vblk.length := by
            rcases hvblk with ⟨vblk, hmv, hsz⟩
            have hvids : vptr1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
              simp
            have heq : m' vptr1 = m vptr1 := fr.ids vptr1 hvids
            exact ⟨vblk, by rw [heq]; exact hmv, hsz⟩
          have hfr_val : VFrame m m' vptr1 0 vids1 := by
            refine ⟨?_, ?_⟩
            · intro vb hmv
              have hvids : vptr1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
                simp
              have heq : m' vptr1 = m vptr1 := fr.ids vptr1 hvids
              exact ⟨vb, by rw [heq]; exact hmv, rfl, rfl⟩
            · intro x hx
              apply fr.ids
              show x ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1))
              simp [hx]
          have hval' : ValW m' vptr1 0 vv vids1 :=
            (ih (vfValRank vv) hv).1 (Nat.le_refl _) hval hfr_val
          have hfr_tail : VFrame m m' b (o + 24) rids1 := by
            refine ⟨?_, ?_⟩
            · intro blk hm
              obtain ⟨blk', hm', hlen', hd'⟩ := fr.blk blk hm
              refine ⟨blk', hm', hlen', ?_⟩
              exact vfree_drop_ge hd' (by omega)
            · intro x hx
              apply fr.ids
              show x ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1))
              simp [hx]
          have htail' : ObjListW m' b (o + 24) eess rids1 :=
            (ih (vfObjRank eess) ht).2.2 (Nat.le_refl _) htail hfr_tail
          exact ObjListW.cons hkOr' hblock' hvptr hvmeta hvptr' hval' hfield' htail'

theorem vfree_ValW_frame {m m' b o v ids} (h : ValW m b o v ids)
    (fr : VFrame m m' b o ids) : ValW m' b o v ids :=
  (vfree_frame_all (vfValRank v)).1 (Nat.le_refl _) h fr

theorem vfree_ValListW_frame {m m' b o vs ids} (h : ValListW m b o vs ids)
    (fr : VFrame m m' b o ids) : ValListW m' b o vs ids :=
  (vfree_frame_all (vfListRank vs)).2.1 (Nat.le_refl _) h fr

theorem vfree_ObjListW_frame {m m' b o es ids} (h : ObjListW m b o es ids)
    (fr : VFrame m m' b o ids) : ObjListW m' b o es ids :=
  (vfree_frame_all (vfObjRank es)).2.2 (Nat.le_refl _) h fr

/-! ### Allocator-state preservation -/

theorem vfree_AllocInv_erase {m : Mem} {b : Nat} (hA : AllocInv m) (hmeta : b ≠ allocMetaBlockId) :
    AllocInv (m.erase b) := by
  rcases hA with ⟨nx, rm, hr, hle, hfree⟩
  have hrm : readAllocMeta (m.erase b) = readAllocMeta m := by
    simp [readAllocMeta, Mem.erase, Ne.symm hmeta]
  refine ⟨nx, rm, by rw [hrm]; exact hr, hle, ?_⟩
  intro k hk hkmeta
  by_cases hkb : k = b
  · subst k; simp [Mem.erase]
  · simp [Mem.erase, hkb, hfree k hk hkmeta]

theorem vfree_AllocInv_upd {m : Mem} {b : Nat} {blk : Block} (hA : AllocInv m)
    (hmeta : b ≠ allocMetaBlockId) (hsome : m b = some blk0) :
    AllocInv (m.upd b blk) := by
  rcases hA with ⟨nx, rm, hr, hle, hfree⟩
  have hrm : readAllocMeta (m.upd b blk) = some (nx, rm) := by
    rw [readAllocMeta_upd hmeta]; exact hr
  refine ⟨nx, rm, hrm, hle, ?_⟩
  intro k hk hkmeta
  by_cases hkb : k = b
  · subst k
    have hnone : m b = none := hfree b hk hkmeta
    rw [hsome] at hnone; simp at hnone
  · simp [Mem.upd, hkb, hfree k hk hkmeta]


/-! ### Statement abbreviations -/

def vfUnion : Expr := .field (.field (.var 0) 8) 0
def vfItemsE : Expr := .load .ptr (.field vfUnion 0)
def vfCountE : Expr := .load (.int IntTy.u64) (.field vfUnion 8)
def vfTypeE : Expr := .load (.int IntTy.u32) (.field (.var 0) 0)
def vfTypeEq (t : Nat) : Expr :=
  .bin .eq (some IntTy.u32) (.cast IntTy.u32 vfTypeE)
    (.cast IntTy.u32 (.const (.int IntTy.i32 t)))
def vfLoopCond : Expr := .bin .lt (some IntTy.u64) (.var 1) vfCountE
def vfInc : Stmt :=
  .set 1 (.cast IntTy.u64 (.bin .add (some IntTy.u64)
    (.cast IntTy.u64 (.var 1)) (.const (.int IntTy.u64 1))))
def vfSetI0 : Stmt :=
  .set 1 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def vfLoop0Body : Stmt :=
  .seq (.call none 110 [(.index vfItemsE (.var 1) 24)]) vfInc
def vfLoop0 : Stmt := .loop (.ite vfLoopCond vfLoop0Body .brk) .skip
def vfKeyLoad : Expr := .load .ptr (.field (.index vfItemsE (.var 1) 24) 0)
def vfValLoad : Expr := .load .ptr (.field (.index vfItemsE (.var 1) 24) 16)
def vfLoop1Body : Stmt :=
  .seq (.freeAny vfKeyLoad)
    (.seq (.ite vfValLoad
      (.seq (.call none 110 [vfValLoad]) (.freeAny vfValLoad)) .skip) vfInc)
def vfLoop1 : Stmt := .loop (.ite vfLoopCond vfLoop1Body .brk) .skip
def vfDispatch : Stmt :=
  .ite (vfTypeEq 4) (.freeAny vfItemsE)
    (.ite (vfTypeEq 5)
      (.seq vfSetI0 (.seq vfLoop0 (.freeAny vfItemsE)))
      (.ite (vfTypeEq 6)
        (.seq vfSetI0 (.seq vfLoop1 (.freeAny vfItemsE)))
        .skip))
def vfNullCheck : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 0)) (.ret none) .skip
def vfBody : Stmt :=
  .seq vfNullCheck (.seq vfDispatch (.call none 102 [(.var 0)]))
def vfInitBody : Stmt :=
  .seq vfNullCheck
    (.seq (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.seq (.store .ptr (.field vfUnion 0) (.const .null))
        (.store (.int IntTy.u64) (.field vfUnion 8)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))))

example : Gen.tg3json_value_free.body = vfBody := rfl
example : Gen.tg3json__init_value.body = vfInitBody := rfl
example : Gen.tg3json_value_free_loop0 = vfLoop0 := rfl
example : Gen.tg3json_value_free_loop1 = vfLoop1 := rfl


/-! ### Expression evaluation helpers -/

theorem vfree_evField0 {lc : Locals} {m : Mem} {rr : Bool} {b o off : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hb : o + off ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) off) (.ptr b (o + off)) := by
  have := evFieldVar (rr := rr) (j := 0) (q := o) (o := off) h0 hm (by omega)
  simpa using this

theorem vfree_evUnionAddr {lc : Locals} {m : Mem} {rr : Bool} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfUnion (.ptr b (o + 8)) := by
  have h1 : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) 8) (.ptr b (o + 8)) :=
    vfree_evField0 (rr := rr) (off := 8) h0 hm (by omega)
  refine EvE.field h1 ?_
  simp [ptrAddN, hm, show o + 8 + 0 ≤ blk.length by omega]

theorem vfree_evUnionField {lc : Locals} {m : Mem} {rr : Bool} {b o k : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hk : (o + 8) + k ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field vfUnion k) (.ptr b (o + 8 + k)) := by
  have hu := vfree_evUnionAddr (rr := rr) h0 hm hlen
  refine EvE.field hu ?_
  simp [ptrAddN, hm, show (o + 8) + k ≤ blk.length by omega]

theorem vfree_evItems {lc : Locals} {m : Mem} {rr : Bool} {b o ab : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967295) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfItemsE (.ptr ab 0) := by
  have hfield : EvE Gen.prog ⟨lc, m, rr⟩ (.field vfUnion 0) (.ptr b (o + 8)) := by
    have := vfree_evUnionField (k := 0) (rr := rr) h0 hm hlen (by omega)
    simpa using this
  exact evLoadPtrK (pb := ab) (k := 0) hfield hm hf hab (by decide)

theorem vfree_evItems_null {lc : Locals} {m : Mem} {rr : Bool} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld blk (o + 8) 0) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfItemsE .null := by
  have hfield : EvE Gen.prog ⟨lc, m, rr⟩ (.field vfUnion 0) (.ptr b (o + 8)) := by
    have := vfree_evUnionField (k := 0) (rr := rr) h0 hm hlen (by omega)
    simpa using this
  exact evLoadNullAt hfield hm hf

theorem vfree_evCount {lc : Locals} {m : Mem} {rr : Bool} {b o cnt : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld blk (o + 16) cnt) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfCountE (.int IntTy.u64 cnt) := by
  have hfield : EvE Gen.prog ⟨lc, m, rr⟩ (.field vfUnion 8) (.ptr b (o + 16)) := by
    have := vfree_evUnionField (k := 8) (rr := rr) h0 hm hlen (by omega)
    simpa [show o + 8 + 8 = o + 16 by omega] using this
  exact evLoadFld hfield hm hf

theorem vfree_evType {lc : Locals} {m : Mem} {rr : Bool} {b o n : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o n) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfTypeE (.int IntTy.u32 n) := by
  have haddr : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var 0) 0) (.ptr b o) := by
    have := vfree_evField0 (rr := rr) (off := 0) h0 hm (by omega)
    simpa using this
  exact evLoadU32Fld haddr hm hf

theorem vfree_cast_u32_self (n : Nat) (hn : n < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u32 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem vfree_cast_u32_i32 (n : Nat) (hn : n < 2147483648) :
    evalCast IntTy.u32 (.int IntTy.i32 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  omega

theorem vfree_cast_u64_i32_zero :
    evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus]

theorem vfree_evTypeEq {lc : Locals} {m : Mem} {rr : Bool} {b o n t : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o n) (ht : t < 4294967296) (ht31 : t < 2147483648) :
    EvE Gen.prog ⟨lc, m, rr⟩ (vfTypeEq t) (boolVal (n = t)) := by
  have hload := vfree_evType (rr := rr) h0 hm hlen hf
  have hcast1 : EvE Gen.prog ⟨lc, m, rr⟩ (.cast IntTy.u32 vfTypeE)
      (.int IntTy.u32 n) :=
    EvE.cast hload (vfree_cast_u32_self n hf.2.2)
  have hcast2 : EvE Gen.prog ⟨lc, m, rr⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 t))) (.int IntTy.u32 t) :=
    EvE.cast (EvE.const _) (vfree_cast_u32_i32 t ht31)
  exact EvE.bin hcast1 hcast2 (evalBin_eq_u32 n t hf.2.2 ht)

theorem vfree_evNotNullCond {lc : Locals} {m : Mem} {rr : Bool} {b o : Nat}
    (h : lc 0 = some (.ptr b o)) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal false) :=
  evLnotPtr (EvE.var h)

theorem vfree_evNullCond {lc : Locals} {m : Mem} {rr : Bool}
    (h : lc 0 = some .null) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal true) :=
  evLnotNull (EvE.var h)


/-! ### `tg3json__init_value` -/

theorem vfree_init_body_correct (lc : Locals) (m : Mem) (b o : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hmeta0 : b ≠ allocMetaBlockId) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__init_value.body .normal ⟨lc, m', false⟩ ∧
      (∃ blk', m' b = some blk' ∧ blk'.length = blk.length ∧
          blk'.drop (o + 24) = blk.drop (o + 24) ∧ blk'.take o = blk.take o ∧ Fld32 blk' o 0) ∧
      (∀ x, x ≠ b → m' x = m x) ∧
      readAllocMeta m' = readAllocMeta m ∧
      (AllocInv m → AllocInv m') := by
  rw [show Gen.tg3json__init_value.body = vfInitBody from rfl]
  let blk1 : Block := splice blk o (encodeLE 4 0)
  let m1 : Mem := m.upd b blk1
  let blk2 : Block := splice blk1 (o + 8) (encodeLE 8 0)
  let m2 : Mem := m1.upd b blk2
  let blk3 : Block := splice blk2 (o + 16) (encodeLE 8 0)
  let m3 : Mem := m2.upd b blk3
  have hlen1 : blk1.length = blk.length := by
    unfold blk1
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]
  have hm1 : m1 b = some blk1 := by simp [m1]
  have hlen2 : blk2.length = blk1.length := by
    unfold blk2
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]
  have hm2 : m2 b = some blk2 := by simp [m2]
  have hlen3 : blk3.length = blk2.length := by
    unfold blk3
    rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]
  have hm3 : m3 b = some blk3 := by simp [m3]
  have hlen1o : o + 24 ≤ blk1.length := by omega
  have hlen2o : o + 24 ≤ blk2.length := by omega
  have hnull : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal false) :=
    vfree_evNotNullCond (rr := false) h0
  have hite0 : ExS Gen.prog ⟨lc, m, false⟩ vfNullCheck .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) hnull (truthy_boolVal false) ExS.skip
  -- store 1
  have haddr1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr b o) := by
    have := vfree_evField0 (rr := false) (off := 0) h0 hm (by omega)
    simpa using this
  have hval1 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) :=
    EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by decide))
  have hst1 : ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨lc, m1, false⟩ := by
    have hstore := store_int m b o blk hm IntTy.u32 0
      (by show o + IntTy.u32.bytes ≤ blk.length; simp [IntTy.u32, IntTy.bytes]; omega)
    have h := ExS.store (s := ⟨lc, m, false⟩) haddr1 hval1 rfl hstore
    simpa [m1, blk1, IntTy.u32, IntTy.bytes] using h
  -- store 2
  have haddr2 : EvE Gen.prog ⟨lc, m1, false⟩ (.field vfUnion 0) (.ptr b (o + 8)) := by
    have := vfree_evUnionField (rr := false) (k := 0) h0 hm1 hlen1o (by omega)
    simpa using this
  have hval2 : EvE Gen.prog ⟨lc, m1, false⟩ (.const .null) .null := EvE.const .null
  have hst2 : ExS Gen.prog ⟨lc, m1, false⟩
      (.store .ptr (.field vfUnion 0) (.const .null))
      .normal ⟨lc, m2, false⟩ := by
    have hstore : C.store m1 .ptr (.ptr b (o + 8)) .null
        = .ok (m1.upd b (splice blk1 (o + 8) (encodeLE 8 0))) := by
      have := store_ptr_fld hm1 (o := o + 8) (by omega) .null
      simpa [ptrPack] using this
    have h := ExS.store (s := ⟨lc, m1, false⟩) haddr2 hval2 rfl hstore
    simpa [m2, blk2] using h
  -- store 3
  have haddr3 : EvE Gen.prog ⟨lc, m2, false⟩ (.field vfUnion 8) (.ptr b (o + 16)) := by
    have := vfree_evUnionField (rr := false) (k := 8) h0 hm2 hlen2o (by omega)
    simpa [show o + 8 + 8 = o + 16 by omega] using this
  have hval3 : EvE Gen.prog ⟨lc, m2, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) vfree_cast_u64_i32_zero
  have hst3 : ExS Gen.prog ⟨lc, m2, false⟩
      (.store (.int IntTy.u64) (.field vfUnion 8)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      .normal ⟨lc, m3, false⟩ := by
    have hstore := store_int m2 b (o + 16) blk2 hm2 IntTy.u64 0
      (by show (o + 16) + IntTy.u64.bytes ≤ blk2.length
          simp [IntTy.u64, IntTy.bytes]; omega)
    have h := ExS.store (s := ⟨lc, m2, false⟩) haddr3 hval3 rfl hstore
    simpa [m3, blk3, IntTy.u64, IntTy.bytes] using h
  -- final block properties
  have hdrop3 : blk3.drop (o + 24) = blk.drop (o + 24) := by
    have hd1 : blk3.drop (o + 24) = blk2.drop (o + 24) := by
      apply drop_splice_after (blk := blk2) (o := o + 16) (bs := encodeLE 8 0) (k := o + 24)
      all_goals (simp only [encodeLE_length]; omega)
    have hd2 : blk2.drop (o + 24) = blk1.drop (o + 24) := by
      apply drop_splice_after (blk := blk1) (o := o + 8) (bs := encodeLE 8 0) (k := o + 24)
      all_goals (simp only [encodeLE_length]; omega)
    have hd3 : blk1.drop (o + 24) = blk.drop (o + 24) := by
      apply drop_splice_after (blk := blk) (o := o) (bs := encodeLE 4 0) (k := o + 24)
      all_goals (simp only [encodeLE_length]; omega)
    rw [hd1, hd2, hd3]
  have htk : ∀ (B : Block) (q : Nat) (bs : Block), o ≤ q → o ≤ B.length →
      (splice B q bs).take o = B.take o := by
    intro B q bs h1 h2
    unfold splice
    rw [List.append_assoc, List.take_append, List.take_take, Nat.min_eq_left h1, List.length_take]
    rw [show o - min q B.length = 0 by omega]; simp
  have htake3 : blk3.take o = blk.take o := by
    unfold blk3; rw [htk _ _ _ (by omega) (by omega)]
    unfold blk2; rw [htk _ _ _ (by omega) (by omega)]
    unfold blk1; rw [htk _ _ _ (by omega) (by omega)]
  have hfld3 : Fld32 blk3 o 0 := by
    have hf1 : Fld32 blk1 o 0 :=
      Fld32.splice_same (blk := blk) (o := o) (v := 0) (by omega) (by decide)
    have hf2 : Fld32 blk2 o 0 := by
      apply Fld32.splice_other (blk := blk1) (o := o + 8) (bs := encodeLE 8 0)
        (o' := o) (w := 0) hf1
      all_goals (simp only [encodeLE_length]; omega)
    have hf3 : Fld32 blk3 o 0 := by
      apply Fld32.splice_other (blk := blk2) (o := o + 16) (bs := encodeLE 8 0)
        (o' := o) (w := 0) hf2
      all_goals (simp only [encodeLE_length]; omega)
    exact hf3
  have hkeep : ∀ x, x ≠ b → m3 x = m x := by
    intro x hx
    simp [m1, m2, m3, blk1, blk2, blk3, Mem.upd, hx]
  have hmetaEq : readAllocMeta m3 = readAllocMeta m := by
    have h1 : readAllocMeta m1 = readAllocMeta m := by
      unfold m1; exact readAllocMeta_upd hmeta0
    have h2 : readAllocMeta m2 = readAllocMeta m1 := by
      unfold m2; exact readAllocMeta_upd hmeta0
    have h3 : readAllocMeta m3 = readAllocMeta m2 := by
      unfold m3; exact readAllocMeta_upd hmeta0
    exact h3.trans (h2.trans h1)
  refine ⟨m3, ?_, ⟨blk3, hm3, by rw [hlen3, hlen2, hlen1], hdrop3, htake3, hfld3⟩, hkeep, hmetaEq, ?_⟩
  · exact ExS.seq hite0 (ExS.seq hst1 (ExS.seq hst2 hst3))
  · intro hA
    have hA1 : AllocInv m1 := vfree_AllocInv_upd hA hmeta0 hm
    have hA2 : AllocInv m2 := vfree_AllocInv_upd hA1 hmeta0 hm1
    have hA3 : AllocInv m3 := vfree_AllocInv_upd hA2 hmeta0 hm2
    exact hA3


theorem vfree_init_call (lc : Locals) (m : Mem) (b o : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hmeta0 : b ≠ allocMetaBlockId) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 102 [(.var 0)]) .normal ⟨lc, m', false⟩ ∧
      (∃ blk', m' b = some blk' ∧ blk'.length = blk.length ∧
          blk'.drop (o + 24) = blk.drop (o + 24) ∧ blk'.take o = blk.take o ∧ Fld32 blk' o 0) ∧
      (∀ x, x ≠ b → m' x = m x) ∧
      readAllocMeta m' = readAllocMeta m ∧
      (AllocInv m → AllocInv m') := by
  obtain ⟨m', hbody, hpost⟩ :=
    vfree_init_body_correct (frameLocals [0] [.ptr b o]) m b o blk
      (by rfl) hm hlen hmeta0
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0)] [.ptr b o] :=
    EvArgs.cons (EvE.var h0) EvArgs.nil
  have hcall := ExS.call (f := 102) (fn := Gen.tg3json__init_value)
    hargs rfl rfl hbody (Or.inl rfl)
  exact ⟨m', by simpa using hcall, hpost⟩

/-! ### Loop expression helpers -/

theorem vfree_evLoopCond {lc : Locals} {m : Mem} {rr : Bool} {b o cnt i : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld blk (o + 16) cnt) (hi : i < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, rr⟩ vfLoopCond (boolVal (decide (i < cnt))) :=
  aevLtU64 (EvE.var h1) (vfree_evCount (rr := rr) h0 hm hlen hf) hi hf.2.2

theorem vfree_exsInc {lc : Locals} {m : Mem} {i : Nat}
    (h1 : lc 1 = some (.int IntTy.u64 i)) (hi : i + 1 < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ vfInc .normal
      ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), m, false⟩ := by
  have hvar : EvE Gen.prog ⟨lc, m, false⟩ (.var 1) (.int IntTy.u64 i) := EvE.var h1
  have hcast1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.var 1))
      (.int IntTy.u64 i) := aevCastU64 hvar (by omega)
  have hone : EvE Gen.prog ⟨lc, m, false⟩ (.const (.int IntTy.u64 1))
      (.int IntTy.u64 1) := EvE.const _
  have hadd : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 1))
        (.const (.int IntTy.u64 1))) (.int IntTy.u64 (i + 1)) :=
    aevAddU64 hcast1 hone (by omega) (by decide) (by omega)
  have hcast2 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 1))
        (.const (.int IntTy.u64 1)))) (.int IntTy.u64 (i + 1)) :=
    aevCastU64 hadd (by omega)
  exact ExS.set hcast2

theorem vfree_exsSetI0 {lc : Locals} {m : Mem} :
    ExS Gen.prog ⟨lc, m, false⟩ vfSetI0 .normal
      ⟨lc.upd 1 (.int IntTy.u64 0), m, false⟩ := by
  have hc : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) vfree_cast_u64_i32_zero
  exact ExS.set hc

theorem vfree_evTypeEq_ne {lc : Locals} {m : Mem} {rr : Bool} {b o n t : Nat}
    {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o n) (ht : t < 4294967296) (ht31 : t < 2147483648) (hne : n ≠ t) :
    EvE Gen.prog ⟨lc, m, rr⟩ (vfTypeEq t) (boolVal false) := by
  have h := vfree_evTypeEq (rr := rr) h0 hm hlen hf ht ht31
  simpa [hne] using h

theorem vfree_evTypeEq_eq {lc : Locals} {m : Mem} {rr : Bool} {b o n t : Nat}
    {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o n) (ht : t < 4294967296) (ht31 : t < 2147483648) (heq : n = t) :
    EvE Gen.prog ⟨lc, m, rr⟩ (vfTypeEq t) (boolVal true) := by
  have h := vfree_evTypeEq (rr := rr) h0 hm hlen hf ht ht31
  simpa [heq] using h


theorem vfree_ValW_block {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValW m b o v ids) : ∃ blk, m b = some blk ∧ o + 24 ≤ blk.length := by
  cases h with
  | null hm hmeta hlen hf => exact ⟨_, hm, hlen⟩
  | bool hm hmeta hlen hf hg => exact ⟨_, hm, hlen⟩
  | int hm hmeta hlen hf hg => exact ⟨_, hm, hlen⟩
  | real hm hmeta hlen hf hg => exact ⟨_, hm, hlen⟩
  | string hm hmeta hlen hf hp hl hstr hnd hb => exact ⟨_, hm, hlen⟩
  | array_nil hm hmeta hlen hf hp hl => exact ⟨_, hm, hlen⟩
  | array_cons hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb => exact ⟨_, hm, hlen⟩
  | object_nil hm hmeta hlen hf hp hl => exact ⟨_, hm, hlen⟩
  | object_cons hm hmeta hlen hf hab habne habmeta hablk hp hl hlist hnd hb => exact ⟨_, hm, hlen⟩

theorem vfree_evIndex {lc : Locals} {m : Mem} {rr : Bool} {ab i : Nat} {ablk : Block}
    (hbase : EvE Gen.prog ⟨lc, m, rr⟩ vfItemsE (.ptr ab 0))
    (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m ab = some ablk) (hbound : i * 24 ≤ ablk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.index vfItemsE (.var 1) 24) (.ptr ab (i * 24)) := by
  refine EvE.index hbase (EvE.var h1) ?_
  simp [IntTy.u64, ptrAddN, hm, show i * 24 ≤ ablk.length by omega]

theorem vfree_evIndexField {lc : Locals} {m : Mem} {rr : Bool} {ab i k : Nat} {ablk : Block}
    (hidx : EvE Gen.prog ⟨lc, m, rr⟩ (.index vfItemsE (.var 1) 24) (.ptr ab (i * 24)))
    (hm : m ab = some ablk) (hk : i * 24 + k ≤ ablk.length) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.field (.index vfItemsE (.var 1) 24) k)
      (.ptr ab (i * 24 + k)) := by
  refine EvE.field hidx ?_
  simp [ptrAddN, hm, show i * 24 + k ≤ ablk.length by omega]

theorem vfree_evLoadPtrAt {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b q ab : Nat}
    {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b q)) (hm : m b = some blk)
    (hf : Fld blk q (ptrPack (.ptr ab 0))) (hab : ab < 4294967295) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) (.ptr ab 0) :=
  evLoadPtrK (pb := ab) (k := 0) he hm hf hab (by decide)

theorem vfree_evLoadNullAt {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b q : Nat}
    {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b q)) (hm : m b = some blk)
    (hf : Fld blk q 0) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr e) .null :=
  evLoadNullAt he hm hf

theorem vfree_evLoadU64At {lc : Locals} {m : Mem} {rr : Bool} {e : Expr} {b q v : Nat}
    {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, rr⟩ e (.ptr b q)) (hm : m b = some blk)
    (hf : Fld blk q v) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load (.int IntTy.u64) e) (.int IntTy.u64 v) :=
  evLoadFld he hm hf


theorem vfree_loop_break {lc : Locals} {m : Mem} {b o : Nat} {blk : Block}
    {i count : Nat} (body : Stmt)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) count) (heq : i = count) :
    ExS Gen.prog ⟨lc, m, false⟩ (.loop (.ite vfLoopCond body .brk) .skip) .normal
      ⟨lc, m, false⟩ := by
  have hclt : count < 18446744073709551616 := hcnt.2.2
  have hi : i < 18446744073709551616 := by omega
  have hc := vfree_evLoopCond (rr := false) h0 h1 hm hlen hcnt hi
  have hcF : EvE Gen.prog ⟨lc, m, false⟩ vfLoopCond (boolVal false) := by
    simpa [heq] using hc
  have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite vfLoopCond body .brk) .brk
      ⟨lc, m, false⟩ :=
    ExS.ite (a := body) (bc := false) hcF (truthy_boolVal false) ExS.brk
  exact ExS.loop_brk hite

theorem vfree_loop_cond_true {lc : Locals} {m : Mem} {b o : Nat} {blk : Block}
    {i count : Nat}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) count) (hlt : i < count) :
    EvE Gen.prog ⟨lc, m, false⟩ vfLoopCond (boolVal true) := by
  have hi : i < 18446744073709551616 := by
    have hclt : count < 18446744073709551616 := hcnt.2.2
    omega
  have hc := vfree_evLoopCond (rr := false) h0 h1 hm hlen hcnt hi
  simpa [hlt] using hc


/-! ### Array loop (`tg3json_value_free_loop0`) -/

theorem vfree_loop0_correct (N : Nat)
    (Hrec : ∀ (lc : Locals) (m : Mem) (b o : Nat) (v : Value) (ids : List Nat),
      lc 0 = some (.ptr b o) → b ≠ allocMetaBlockId → ValW m b o v ids →
      ids.length ≤ N →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
        ⟨lc', m', false⟩ ∧ VFreePost m m' b o ids) :
    ∀ (fuel : Nat) (lc : Locals) (m : Mem) (b o : Nat) (blk : Block) (ab i : Nat)
      (vs : List Value) (ids : List Nat) (count : Nat),
      lc 0 = some (.ptr b o) → lc 1 = some (.int IntTy.u64 i) →
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) → Fld blk (o + 16) count →
      i + vs.length = count →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk, m ab = some ablk) →
      ValListW m ab (i * 24) vs ids →
      ids.Nodup → ab ∉ ids → b ∉ ids → ids.length ≤ N → vs.length ≤ fuel →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free_loop0 .normal
          ⟨lc', m', false⟩ ∧
        lc' 0 = lc 0 ∧
        (∀ x ∈ ids, m' x = none) ∧
        (∀ x, x ≠ ab → x ∉ ids → m' x = m x) ∧
        (∃ ablk', m' ab = some ablk') ∧
        readAllocMeta m' = readAllocMeta m ∧
        (AllocInv m → AllocInv m') := by
  intro fuel
  induction fuel with
  | zero =>
    intro lc m b o blk ab i vs ids count h0 h1 hm hmeta hlen hp hcnt hsum
      hab habne habmeta hablive hlist hnd habids hbids hlenids hfuel
    cases hlist with
    | nil =>
        have heq : i = count := by simpa using hsum
        have hloop := vfree_loop_break (body := vfLoop0Body) h0 h1 hm hlen hcnt heq
        rw [show Gen.tg3json_value_free_loop0 = vfLoop0 from rfl]
        exact ⟨lc, m, hloop, rfl, by intro x hx; simp at hx,
          by intro x _ _; rfl, hablive, rfl, fun hA => hA⟩
    | cons hhead htail => simp at hfuel
  | succ fuel ih =>
    intro lc m b o blk ab i vs ids count h0 h1 hm hmeta hlen hp hcnt hsum
      hab habne habmeta hablive hlist hnd habids hbids hlenids hfuel
    cases hlist with
    | nil =>
        have heq : i = count := by simpa using hsum
        have hloop := vfree_loop_break (body := vfLoop0Body) h0 h1 hm hlen hcnt heq
        rw [show Gen.tg3json_value_free_loop0 = vfLoop0 from rfl]
        exact ⟨lc, m, hloop, rfl, by intro x hx; simp at hx,
          by intro x _ _; rfl, hablive, rfl, fun hA => hA⟩
    | @cons _ _ vv vvss ids1 ids2 hhead htail =>
        -- basic inequalities
        have hcount_gt : i < count := by
          simp [List.length_cons] at hsum; omega
        have hi64 : i < 18446744073709551616 := by
          have := hcnt.2.2
          omega
        have hfuel' : vvss.length ≤ fuel := by
          simp [List.length_cons] at hfuel; omega
        have hsum' : (i + 1) + vvss.length = count := by
          simp [List.length_cons] at hsum; omega
        have hnd' : (ids1 ++ ids2).Nodup := hnd
        have hids1le : ids1.length ≤ N := by
          have hl : (ids1 ++ ids2).length ≤ N := hlenids
          rw [List.length_append] at hl; omega
        have hdisj : ∀ x, x ∈ ids1 → x ∈ ids2 → False := by
          intro x hx1 hx2
          have h := (List.nodup_append.mp hnd').2.2 x hx1 x hx2
          exact h rfl
        -- head block facts
        obtain ⟨hablk, hmab, hlenab⟩ := vfree_ValW_block hhead
        have hitems := vfree_evItems (rr := false) h0 hm hlen hp hab
        have hidx := vfree_evIndex (rr := false) hitems h1 hmab (by omega)
        -- recursive call
        obtain ⟨lcb, m1, hbody, hpost⟩ :=
          Hrec (frameLocals [0] [.ptr ab (i * 24)]) m ab (i * 24) vv ids1
            (by rfl) habmeta hhead hids1le
        obtain ⟨hval1, hblk1, herased1, hkeep1, hmeta1, halloc1⟩ := hpost
        have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
            [(.index vfItemsE (.var 1) 24)] [.ptr ab (i * 24)] :=
          EvArgs.cons hidx EvArgs.nil
        have hcall := ExS.call (f := 110) (fn := Gen.tg3json_value_free)
          hargs rfl rfl hbody (Or.inl rfl)
        have hset := vfree_exsInc (lc := lc) (m := m1) (i := i) h1
          (by have := hcnt.2.2; omega)
        have hbodyIt : ExS Gen.prog ⟨lc, m, false⟩ vfLoop0Body .normal
            ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), m1, false⟩ :=
          ExS.seq hcall hset
        -- tail representation in m1
        have hfr_tail_raw : VFrame m m1 ab (i * 24 + 24) ids2 := by
          refine ⟨?_, ?_⟩
          · intro blkA hmA
            rcases hblk1 with ⟨blk0, blk', hm0, hm1', hlenb, hdrop, _⟩
            have hEq : blkA = blk0 := Option.some.inj (hmA.symm.trans hm0)
            subst hEq
            exact ⟨blk', hm1', hlenb, hdrop⟩
          · intro x hx2
            have hxnot1 : x ∉ ids1 := by
              intro hx1; exact hdisj x hx1 hx2
            have hxne : x ≠ ab := by
              intro hxe; subst hxe
              apply habids
              rw [List.mem_append]
              exact Or.inr hx2
            exact hkeep1 x hxne hxnot1
        have hoff : (i + 1) * 24 = i * 24 + 24 := by omega
        have hfr_tail : VFrame m m1 ab ((i + 1) * 24) ids2 := by
          simpa [hoff] using hfr_tail_raw
        have htail1 : ValListW m1 ab ((i + 1) * 24) vvss ids2 := by
          have h := vfree_ValListW_frame htail hfr_tail_raw
          simpa [hoff] using h
        -- facts for the tail loop
        have h0' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = some (.ptr b o) := by
          simpa [Locals.upd] using h0
        have h1' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 1 =
            some (.int IntTy.u64 (i + 1)) := by simp
        have hbnot1 : b ∉ ids1 := by
          intro hb1
          apply hbids
          rw [List.mem_append]; exact Or.inl hb1
        have hbnot2 : b ∉ ids2 := by
          intro hb2
          apply hbids
          rw [List.mem_append]; exact Or.inr hb2
        have habnot1 : ab ∉ ids1 := by
          intro ha1
          apply habids
          rw [List.mem_append]; exact Or.inl ha1
        have habnot2 : ab ∉ ids2 := by
          intro ha2
          apply habids
          rw [List.mem_append]; exact Or.inr ha2
        have hm1b : m1 b = some blk := by
          have hne : b ≠ ab := Ne.symm habne
          have := hkeep1 b hne hbnot1
          rw [hm] at this
          exact this
        have hnd2 : ids2.Nodup := (List.nodup_append.mp hnd').2.1
        have hlenids2 : ids2.length ≤ N := by
          have hl : (ids1 ++ ids2).length ≤ N := hlenids
          rw [List.length_append] at hl; omega
        have hablive1 : ∃ ablk', m1 ab = some ablk' := by
          rcases hblk1 with ⟨blk0, blk', hm0, hm1', _⟩
          exact ⟨blk', hm1'⟩
        obtain ⟨lc2, m2, hloop2, hlc20, herased2, hkeep2, hablive2, hmeta2, halloc2⟩ :=
          ih (lc.upd 1 (.int IntTy.u64 (i + 1))) m1 b o blk ab (i + 1) vvss ids2 count
            h0' h1' hm1b hmeta hlen hp hcnt hsum' hab habne habmeta hablive1
            htail1 hnd2 habnot2 hbnot2 hlenids2 hfuel'
        -- assemble execution
        have hcT := vfree_loop_cond_true (lc := lc) (m := m) h0 h1 hm hlen hcnt hcount_gt
        have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite vfLoopCond vfLoop0Body .brk) .normal
            ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), m1, false⟩ :=
          ExS.ite (bc := true) hcT (truthy_boolVal true) hbodyIt
        have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free_loop0 .normal
            ⟨lc2, m2, false⟩ := by
          rw [show Gen.tg3json_value_free_loop0 = vfLoop0 from rfl]
          exact ExS.loop_next hite (Or.inl rfl) ExS.skip hloop2
        refine ⟨lc2, m2, hloop, ?_, ?_, ?_, hablive2, ?_, ?_⟩
        · -- local 0 preserved
          have h0u : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = lc 0 := by
            simp [Locals.upd]
          rw [hlc20, h0u]
        · -- all ids erased
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have hxnot2 : x ∉ ids2 := by
              intro hx2; exact hdisj x hx1 hx2
            have hxne : x ≠ ab := by
              intro hxe; subst hxe
              apply habids
              rw [List.mem_append]; exact Or.inl hx1
            have hkx := hkeep2 x hxne hxnot2
            have hmx := herased1 x hx1
            rw [hkx, hmx]
          · exact herased2 x hx2
        · -- frame for other blocks
          intro x hxne hxnot
          have hxnot2 : x ∉ ids2 := by
            intro hx2; exact hxnot (by rw [List.mem_append]; exact Or.inr hx2)
          have hxnot1 : x ∉ ids1 := by
            intro hx1; exact hxnot (by rw [List.mem_append]; exact Or.inl hx1)
          rw [hkeep2 x hxne hxnot2, hkeep1 x hxne hxnot1]
        · -- allocator metadata
          rw [hmeta2, hmeta1]
        · -- allocator invariant
          intro hA
          exact halloc2 (halloc1 hA)


/-! ### Object loop (`tg3json_value_free_loop1`) -/

theorem vfree_loop1_correct (N : Nat)
    (Hrec : ∀ (lc : Locals) (m : Mem) (b o : Nat) (v : Value) (ids : List Nat),
      lc 0 = some (.ptr b o) → b ≠ allocMetaBlockId → ValW m b o v ids →
      ids.length ≤ N →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
        ⟨lc', m', false⟩ ∧ VFreePost m m' b o ids) :
    ∀ (fuel : Nat) (lc : Locals) (m : Mem) (b o : Nat) (blk : Block) (ab i : Nat)
      (es : List (Bytes × Value)) (ids : List Nat) (count : Nat),
      lc 0 = some (.ptr b o) → lc 1 = some (.int IntTy.u64 i) →
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) → Fld blk (o + 16) count →
      i + es.length = count →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk, m ab = some ablk) →
      ObjListW m ab (i * 24) es ids →
      ids.Nodup → ab ∉ ids → b ∉ ids → ids.length ≤ N → es.length ≤ fuel →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free_loop1 .normal
          ⟨lc', m', false⟩ ∧
        lc' 0 = lc 0 ∧
        (∀ x ∈ ids, m' x = none) ∧
        (∀ x, x ≠ ab → x ∉ ids → m' x = m x) ∧
        (∃ ablk', m' ab = some ablk') ∧
        readAllocMeta m' = readAllocMeta m ∧
        (AllocInv m → AllocInv m') := by
  intro fuel
  induction fuel with
  | zero =>
    intro lc m b o blk ab i es ids count h0 h1 hm hmeta hlen hp hcnt hsum
      hab habne habmeta hablive hlist hnd habids hbids hlenids hfuel
    cases hlist with
    | nil =>
        have heq : i = count := by simpa using hsum
        have hloop := vfree_loop_break (body := vfLoop1Body) h0 h1 hm hlen hcnt heq
        rw [show Gen.tg3json_value_free_loop1 = vfLoop1 from rfl]
        exact ⟨lc, m, hloop, rfl, by intro x hx; simp at hx,
          by intro x _ _; rfl, hablive, rfl, fun hA => hA⟩
    | cons hhead htail => simp at hfuel
  | succ fuel ih =>
    intro lc m b o blk ab i es ids count h0 h1 hm hmeta hlen hp hcnt hsum
      hab habne habmeta hablive hlist hnd habids hbids hlenids hfuel
    cases hlist with
    | nil =>
        have heq : i = count := by simpa using hsum
        have hloop := vfree_loop_break (body := vfLoop1Body) h0 h1 hm hlen hcnt heq
        rw [show Gen.tg3json_value_free_loop1 = vfLoop1 from rfl]
        exact ⟨lc, m, hloop, rfl, by intro x hx; simp at hx,
          by intro x _ _; rfl, hablive, rfl, fun hA => hA⟩
    | @cons _ _ kz kk vv eess kb1 vptr1 kblk1 vids1 rids1
        hkOr hblock hvptr hvmeta hvblk hval hfield htail =>
        -- basic arithmetic/length facts
        have hcount_gt : i < count := by
          simp [List.length_cons] at hsum; omega
        have hi64 : i < 18446744073709551616 := by
          have := hcnt.2.2
          omega
        have hfuel' : eess.length ≤ fuel := by
          simp [List.length_cons] at hfuel; omega
        have hsum' : (i + 1) + eess.length = count := by
          simp [List.length_cons] at hsum; omega
        -- list membership/disjointness from the full ids
        have hnd_full : (((if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1))).Nodup) := hnd
        have hnd_l2 : (vptr1 :: vids1 ++ rids1).Nodup :=
          (List.nodup_append.mp hnd_full).2.1
        have hv_not_rest : vptr1 ∉ vids1 ++ rids1 := (List.nodup_cons.mp hnd_l2).1
        have hnd_vr : (vids1 ++ rids1).Nodup := (List.nodup_cons.mp hnd_l2).2
        have hnd_r : rids1.Nodup := (List.nodup_append.mp hnd_vr).2.1
        have hdisj_vr : ∀ x, x ∈ vids1 → ∀ y, y ∈ rids1 → x ≠ y :=
          (List.nodup_append.mp hnd_vr).2.2
        have hdisj_key_l2 : ∀ x, x ∈ (if kz = true then [] else [kb1]) →
            ∀ y, y ∈ vptr1 :: vids1 ++ rids1 → x ≠ y :=
          (List.nodup_append.mp hnd_full).2.2
        -- head block fields
        rcases hblock with ⟨ablk, hmab, hlenab, hkeyfld, hkeylen⟩
        have hfield_eq : ∃ blk2, m ab = some blk2 ∧
            Fld blk2 (i * 24 + 16) (ptrPack (.ptr vptr1 0)) := hfield
        rcases hfield_eq with ⟨ablk2, hmab2, hvalfld2⟩
        have hblk_eq : ablk2 = ablk := Option.some.inj (hmab2.symm.trans hmab)
        have hvalfld : Fld ablk (i * 24 + 16) (ptrPack (.ptr vptr1 0)) := by
          rw [← hblk_eq]
          exact hvalfld2
        -- item field addresses
        have hitems := vfree_evItems (rr := false) h0 hm hlen hp hab
        have hidx := vfree_evIndex (rr := false) hitems h1 hmab (by omega)
        have haddr_key : EvE Gen.prog ⟨lc, m, false⟩
            (.field (.index vfItemsE (.var 1) 24) 0) (.ptr ab (i * 24)) := by
          have := vfree_evIndexField (rr := false) hidx hmab (k := 0) (by omega)
          simpa using this
        -- free the key pointer
        have hkey_free : ∃ mK : Mem,
            ExS Gen.prog ⟨lc, m, false⟩ (.freeAny vfKeyLoad) .normal ⟨lc, mK, false⟩ ∧
            mK ab = some ablk ∧ mK b = some blk ∧
            ((kz = true ∧ mK = m) ∨ (kz ≠ true ∧ mK = m.erase kb1)) ∧
            (∀ x ∈ (if kz = true then [] else [kb1]), mK x = none) ∧
            readAllocMeta mK = readAllocMeta m ∧
            (AllocInv m → AllocInv mK) := by
          by_cases hk : kz = true
          · refine ⟨m, ?_, hmab, hm, Or.inl ⟨hk, rfl⟩, ?_, rfl, fun hA => hA⟩
            · have hf0 : Fld ablk (i * 24) 0 := by
                have h := hkeyfld
                rw [if_pos hk] at h
                exact h
              have hload : EvE Gen.prog ⟨lc, m, false⟩ vfKeyLoad .null := by
                unfold vfKeyLoad
                exact vfree_evLoadNullAt haddr_key hmab hf0
              exact ExS.freeAny_null hload rfl
            · intro x hx
              rw [if_pos hk] at hx
              simp at hx
          · have hkne : kz ≠ true := hk
            rcases hkOr with hk0 | hr
            · exact absurd hk0 hkne
            · rcases hr with ⟨hkb_lt, hkb_ne_ab, hkb_meta, hkb_live, hkb_len, hkb_take⟩
              refine ⟨m.erase kb1, ?_, ?_, ?_, Or.inr ⟨hkne, rfl⟩, ?_, ?_, ?_⟩
              · have hfp : Fld ablk (i * 24) (ptrPack (.ptr kb1 0)) := by
                  have h := hkeyfld
                  rw [if_neg hkne] at h
                  exact h
                have hload : EvE Gen.prog ⟨lc, m, false⟩ vfKeyLoad (.ptr kb1 0) := by
                  unfold vfKeyLoad
                  exact vfree_evLoadPtrAt haddr_key hmab hfp hkb_lt
                exact ExS.freeAny hload rfl hkb_meta hkb_live
              · simp [Mem.erase, Ne.symm hkb_ne_ab, hmab]
              · have hbne_kb : b ≠ kb1 := by
                  intro hbkle
                  apply hbids
                  have hmem : kb1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
                    simp [hkne]
                  rw [hbkle]; exact hmem
                simp [Mem.erase, hbne_kb, hm]
              · intro x hx
                rw [if_neg hkne] at hx
                simp only [List.mem_singleton] at hx
                subst hx
                simp [Mem.erase]
              · have hmetaEr : readAllocMeta (m.erase kb1) = readAllocMeta m := by
                  simp [readAllocMeta, Mem.erase, Ne.symm hkb_meta]
                exact hmetaEr
              · intro hA
                exact vfree_AllocInv_erase hA hkb_meta
        obtain ⟨mK, hkeyex, hmKab, hmKb, hKcases, hkeyerased, hmetaK, hallocK⟩ := hkey_free
        -- properties of blocks in l2 are unchanged by key free
        have hkeep_l2 : ∀ x, x ∈ vptr1 :: vids1 ++ rids1 → mK x = m x := by
          intro x hx
          rcases hKcases with ⟨hk, hmKm⟩ | ⟨hkne, hmKer⟩
          · rw [hmKm]
          · have hndk : ([kb1] ++ (vptr1 :: (vids1 ++ rids1))).Nodup := by
              have := hnd_full
              rw [if_neg hkne] at this
              exact this
            have hxne : x ≠ kb1 := by
              intro hxe
              have hmem1 : kb1 ∈ [kb1] := by simp
              have hmem2 : kb1 ∈ vptr1 :: vids1 ++ rids1 := by simpa [hxe] using hx
              exact (List.nodup_append.mp hndk).2.2 kb1 hmem1 kb1 hmem2 rfl
            rw [hmKer]
            simp [Mem.erase, hxne]
        have hvalK : ValW mK vptr1 0 vv vids1 := by
          refine vfree_ValW_frame hval ?_
          refine ⟨?_, ?_⟩
          · intro vb hmv
            have hmKv : mK vptr1 = some vb := by
              rw [hkeep_l2 vptr1 (by simp)]
              exact hmv
            exact ⟨vb, hmKv, rfl, rfl⟩
          · intro x hx
            exact hkeep_l2 x (by simp [hx])
        -- length bound for the recursive value call
        have hlen_vids1 : vids1.length ≤ N := by
          simp [List.length_append, List.length_cons] at hlenids
          omega
        -- evaluate the value pointer and call recursively
        have hitemsK := vfree_evItems (rr := false) h0 hmKb hlen hp hab
        have hidxK := vfree_evIndex (rr := false) hitemsK h1 hmKab (by omega)
        have haddr_valK : EvE Gen.prog ⟨lc, mK, false⟩
            (.field (.index vfItemsE (.var 1) 24) 16) (.ptr ab (i * 24 + 16)) :=
          vfree_evIndexField (rr := false) hidxK hmKab (k := 16) (by omega)
        have hvalLoadK : EvE Gen.prog ⟨lc, mK, false⟩ vfValLoad (.ptr vptr1 0) := by
          unfold vfValLoad
          exact vfree_evLoadPtrAt haddr_valK hmKab hvalfld hvptr
        obtain ⟨lcb, mV, hbodyV, hpostV⟩ :=
          Hrec (frameLocals [0] [.ptr vptr1 0]) mK vptr1 0 vv vids1
            (by rfl) hvmeta hvalK hlen_vids1
        obtain ⟨hvalV, hblkV, herasedV, hkeepV, hmetaV, hallocV⟩ := hpostV
        have hargsV : EvArgs Gen.prog ⟨lc, mK, false⟩ [vfValLoad] [.ptr vptr1 0] :=
          EvArgs.cons hvalLoadK EvArgs.nil
        have hcallV := ExS.call (f := 110) (fn := Gen.tg3json_value_free)
          hargsV rfl rfl hbodyV (Or.inl rfl)
        -- facts for blocks preserved by the recursive value call
        have hmem_vptr : vptr1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
          simp
        have hvptr_ne_ab : vptr1 ≠ ab := by
          intro h; subst h; exact habids hmem_vptr
        have hvptr_ne_b : vptr1 ≠ b := by
          intro h; subst h; exact hbids hmem_vptr
        have hvptr_not_vids : vptr1 ∉ vids1 := by
          intro h; exact hv_not_rest (List.mem_append.mpr (Or.inl h))
        have hab_not_l2 : ab ∉ vptr1 :: vids1 ++ rids1 := by
          intro h
          apply habids
          have : ab ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) :=
            List.mem_append.mpr (Or.inr h)
          exact this
        have hb_not_l2 : b ∉ vptr1 :: vids1 ++ rids1 := by
          intro h
          apply hbids
          have : b ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) :=
            List.mem_append.mpr (Or.inr h)
          exact this
        have hmV_ab : mV ab = mK ab := hkeepV ab (Ne.symm hvptr_ne_ab) (by
          intro h; exact hab_not_l2 (by simp [h]))
        have hmV_b : mV b = mK b := hkeepV b (Ne.symm hvptr_ne_b) (by
          intro h; exact hb_not_l2 (by simp [h]))
        have hmV_vptr : ∃ vblk', mV vptr1 = some vblk' := by
          rcases hblkV with ⟨blk0, blk', hm0, hm1, _⟩
          exact ⟨blk', hm1⟩
        -- re-evaluate the value pointer in mV and free it
        have hitemsV := vfree_evItems (rr := false) (m := mV) h0 (by rw [hmV_b]; exact hmKb) hlen hp hab
        have hmVab_live : mV ab = some ablk := by rw [hmV_ab]; exact hmKab
        have hidxV := vfree_evIndex (rr := false) hitemsV h1 hmVab_live (by omega)
        have haddr_valV : EvE Gen.prog ⟨lc, mV, false⟩
            (.field (.index vfItemsE (.var 1) 24) 16) (.ptr ab (i * 24 + 16)) :=
          vfree_evIndexField (rr := false) hidxV hmVab_live (k := 16) (by omega)
        have hvalLoadV : EvE Gen.prog ⟨lc, mV, false⟩ vfValLoad (.ptr vptr1 0) := by
          unfold vfValLoad
          exact vfree_evLoadPtrAt haddr_valV hmVab_live hvalfld hvptr
        rcases hmV_vptr with ⟨vblkV, hmVv⟩
        have hfreeV : ExS Gen.prog ⟨lc, mV, false⟩ (.freeAny vfValLoad) .normal
            ⟨lc, mV.erase vptr1, false⟩ :=
          ExS.freeAny hvalLoadV rfl hvmeta hmVv
        -- increment
        have hinc : ExS Gen.prog ⟨lc, mV.erase vptr1, false⟩ vfInc .normal
            ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), mV.erase vptr1, false⟩ := by
          have hclt : count < 18446744073709551616 := hcnt.2.2
          exact vfree_exsInc (lc := lc) (m := mV.erase vptr1) h1 (by omega)
        let mstep : Mem := mV.erase vptr1
        have hiteVal : ExS Gen.prog ⟨lc, mK, false⟩
            (.ite vfValLoad (.seq (.call none 110 [vfValLoad]) (.freeAny vfValLoad)) .skip)
            .normal ⟨lc, mstep, false⟩ := by
          refine ExS.ite (a := .seq (.call none 110 [vfValLoad]) (.freeAny vfValLoad))
            (bc := true) hvalLoadK ?_ ?_
          · simp [truthy]
          · exact ExS.seq hcallV hfreeV
        have hinner : ExS Gen.prog ⟨lc, mK, false⟩
            (.seq (.ite vfValLoad (.seq (.call none 110 [vfValLoad]) (.freeAny vfValLoad)) .skip)
              vfInc) .normal ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), mstep, false⟩ :=
          ExS.seq hiteVal hinc
        have hbodyIt : ExS Gen.prog ⟨lc, m, false⟩ vfLoop1Body .normal
            ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), mstep, false⟩ :=
          ExS.seq hkeyex hinner
        -- tail ObjListW in mstep
        have hoff : (i + 1) * 24 = i * 24 + 24 := by omega
        have hmstep_ab : mstep ab = some ablk := by
          have hne : ab ≠ vptr1 := Ne.symm hvptr_ne_ab
          unfold mstep
          simp [Mem.erase, hne, hmV_ab, hmKab]
        have hmstep_b : mstep b = some blk := by
          have hne : b ≠ vptr1 := Ne.symm hvptr_ne_b
          unfold mstep
          simp [Mem.erase, hne, hmV_b, hmKb]
        have hmstep_rids : ∀ x ∈ rids1, mstep x = m x := by
          intro x hxr
          have hx_l2 : x ∈ vptr1 :: vids1 ++ rids1 := by simp [hxr]
          have hx_rest : x ∈ vids1 ++ rids1 := List.mem_append.mpr (Or.inr hxr)
          have hxne_vptr : x ≠ vptr1 := by
            intro h; subst h; exact hv_not_rest hx_rest
          have hxnot_vids : x ∉ vids1 := by
            intro hxv
            exact hdisj_vr x hxv x hxr rfl
          have hstep : mstep x = mV x := by
            unfold mstep; simp [Mem.erase, hxne_vptr]
          rw [hstep, hkeepV x hxne_vptr hxnot_vids, hkeep_l2 x hx_l2]
        have hfr_tail_raw : VFrame m mstep ab (i * 24 + 24) rids1 := by
          refine ⟨?_, ?_⟩
          · intro blkA hmA
            have hEq : blkA = ablk := Option.some.inj (hmA.symm.trans hmab)
            exact ⟨ablk, hmstep_ab, by rw [hEq], by rw [hEq]⟩
          · intro x hx
            exact hmstep_rids x hx
        have htail_step : ObjListW mstep ab ((i + 1) * 24) eess rids1 := by
          have h := vfree_ObjListW_frame htail hfr_tail_raw
          simpa [hoff] using h
        -- tail loop assumptions
        have h0' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = some (.ptr b o) := by
          simpa [Locals.upd] using h0
        have h1' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 1 =
            some (.int IntTy.u64 (i + 1)) := by simp
        have hab_not_rids : ab ∉ rids1 := by
          intro h
          exact habids (by
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr (Or.inr h)))
        have hb_not_rids : b ∉ rids1 := by
          intro h
          exact hbids (by
            simp only [List.mem_append, List.mem_cons]
            exact Or.inr (Or.inr (Or.inr h)))
        have hlen_rids : rids1.length ≤ N := by
          simp [List.length_append, List.length_cons] at hlenids
          omega
        have hablive_step : ∃ ablk', mstep ab = some ablk' := ⟨ablk, hmstep_ab⟩
        obtain ⟨lc2, m2, hloop2, hlc20, herased2, hkeep2, hablive2, hmeta2, halloc2⟩ :=
          ih (lc.upd 1 (.int IntTy.u64 (i + 1))) mstep b o blk ab (i + 1) eess rids1 count
            h0' h1' hmstep_b hmeta hlen hp hcnt hsum' hab habne habmeta hablive_step
            htail_step hnd_r hab_not_rids hb_not_rids hlen_rids hfuel'
        -- assemble loop execution
        have hcT := vfree_loop_cond_true (lc := lc) (m := m) h0 h1 hm hlen hcnt hcount_gt
        have hite : ExS Gen.prog ⟨lc, m, false⟩ (.ite vfLoopCond vfLoop1Body .brk) .normal
            ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), mstep, false⟩ :=
          ExS.ite (bc := true) hcT (truthy_boolVal true) hbodyIt
        have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free_loop1 .normal
            ⟨lc2, m2, false⟩ := by
          rw [show Gen.tg3json_value_free_loop1 = vfLoop1 from rfl]
          exact ExS.loop_next hite (Or.inl rfl) ExS.skip hloop2
        refine ⟨lc2, m2, hloop, ?_, ?_, ?_, hablive2, ?_, ?_⟩
        · have h0u : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = lc 0 := by simp [Locals.upd]
          rw [hlc20, h0u]
        · -- all ids erased
          intro x hx
          have hmem_full : x ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := hx
          simp only [List.mem_append, List.mem_cons] at hmem_full
          rcases hmem_full with hxkey | hxvptr | hxvids | hxrids
          · -- key block
            have hxK : mK x = none := hkeyerased x hxkey
            have hx_key_ne_vptr : x ≠ vptr1 := by
              intro h; subst h
              exact hdisj_key_l2 x hxkey x (by simp) rfl
            have hx_key_not_vids : x ∉ vids1 := by
              intro hxv
              exact hdisj_key_l2 x hxkey x (by simp [hxv]) rfl
            have hmVx : mV x = none := by
              have := hkeepV x hx_key_ne_vptr hx_key_not_vids
              rw [this, hxK]
            have hx_ne_vptr : x ≠ vptr1 := hx_key_ne_vptr
            have hmstepx : mstep x = none := by
              unfold mstep; simp [Mem.erase, hx_ne_vptr, hmVx]
            have hx_ne_ab : x ≠ ab := by
              intro h; subst h
              exact habids (by simp only [List.mem_append, List.mem_cons]; exact Or.inl hxkey)
            have hx_not_rids : x ∉ rids1 := by
              intro hxr
              exact hdisj_key_l2 x hxkey x (by simp [hxr]) rfl
            rw [hkeep2 x hx_ne_ab hx_not_rids, hmstepx]
          · -- value root pointer block
            subst x
            have hvmem : vptr1 ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
              simp
            have hv_ne_ab : vptr1 ≠ ab := by
              intro h; subst h; exact habids hvmem
            have hv_not_rids : vptr1 ∉ rids1 := by
              intro h; exact hv_not_rest (List.mem_append.mpr (Or.inr h))
            have hmstepv : mstep vptr1 = none := by
              unfold mstep; simp [Mem.erase]
            rw [hkeep2 vptr1 hv_ne_ab hv_not_rids, hmstepv]
          · -- owned blocks below the value
            have hx_l2 : x ∈ vptr1 :: vids1 ++ rids1 := by
              simp [hxvids]
            have hxv_ne_vptr : x ≠ vptr1 := by
              intro h; subst h
              exact hvptr_not_vids hxvids
            have hxv_not_rids : x ∉ rids1 := by
              intro hxr
              exact hdisj_vr x hxvids x hxr rfl
            have hx_ne_ab : x ≠ ab := by
              intro h; subst h
              exact habids (by
                simp only [List.mem_append, List.mem_cons]
                exact Or.inr (Or.inr (Or.inl hxvids)))
            have hmVx : mV x = none := herasedV x hxvids
            have hmstepx : mstep x = none := by
              unfold mstep; simp [Mem.erase, hxv_ne_vptr, hmVx]
            rw [hkeep2 x hx_ne_ab hxv_not_rids, hmstepx]
          · -- remaining object entries
            exact herased2 x hxrids
        · -- frame for all other blocks
          intro x hxne hxnot
          have hxnot_rids : x ∉ rids1 := by
            intro h
            exact hxnot (by simp only [List.mem_append, List.mem_cons]; exact Or.inr (Or.inr (Or.inr h)))
          have hxne_vptr : x ≠ vptr1 := by
            intro h
            exact hxnot (by rw [h]; simp)
          have hxnot_vids : x ∉ vids1 := by
            intro h
            have hmem : x ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
              simp [h]
            exact hxnot hmem
          have hxnot_key : x ∉ (if kz = true then [] else [kb1]) := by
            intro h
            have hmem : x ∈ (if kz = true then [] else [kb1]) ++ (vptr1 :: (vids1 ++ rids1)) := by
              simp [h]
            exact hxnot hmem
          have hmstepx : mstep x = mV x := by
            unfold mstep; simp [Mem.erase, hxne_vptr]
          have hmVx : mV x = mK x := hkeepV x hxne_vptr hxnot_vids
          have hmKx : mK x = m x := by
            rcases hKcases with ⟨hk, hmKm⟩ | ⟨hkne, hmKer⟩
            · rw [hmKm]
            · have hxne_kb : x ≠ kb1 := by
                intro h; subst h
                apply hxnot_key
                simp [hkne]
              rw [hmKer]; simp [Mem.erase, hxne_kb]
          rw [hkeep2 x hxne hxnot_rids, hmstepx, hmVx, hmKx]
        · -- allocator metadata
          have hmstep_meta : readAllocMeta mstep = readAllocMeta mV := by
            unfold mstep
            simp [readAllocMeta, Mem.erase, Ne.symm hvmeta]
          rw [hmeta2, hmstep_meta, hmetaV, hmetaK]
        · -- allocator invariant
          intro hA
          have hA1 : AllocInv mK := hallocK hA
          have hA2 : AllocInv mV := hallocV hA1
          have hA3 : AllocInv mstep := by
            unfold mstep
            exact vfree_AllocInv_erase hA2 hvmeta
          exact halloc2 hA3

/-! ### `tg3json_value_free` -/

/-- Common tail: once the dispatch has released `ids` and nothing else, the
    final `init_value` call establishes `VFreePost`. -/
theorem vfree_finish {lc lc1 : Locals} {m m1 : Mem} {b o : Nat} {blk : Block} {ids : List Nat}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hmeta : b ≠ allocMetaBlockId)
    (hlen : o + 24 ≤ blk.length) (hb : b ∉ ids)
    (hdisp : ExS Gen.prog ⟨lc, m, false⟩ vfDispatch .normal ⟨lc1, m1, false⟩)
    (h01 : lc1 0 = lc 0)
    (herased : ∀ x ∈ ids, m1 x = none)
    (hkeep : ∀ x, x ∉ ids → m1 x = m x)
    (hrm : readAllocMeta m1 = readAllocMeta m)
    (hA : AllocInv m → AllocInv m1) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
      ⟨lc', m', false⟩ ∧ VFreePost m m' b o ids := by
  have hm1 : m1 b = some blk := by rw [hkeep b hb]; exact hm
  obtain ⟨m2, hinit, ⟨blk2, hm2, hlen2, hdrop2, htk2, hf2⟩, hk2, hr2, hA2⟩ :=
    vfree_init_call lc1 m1 b o blk (h01.trans h0) hm1 hlen hmeta
  have hchk : ExS Gen.prog ⟨lc, m, false⟩ vfNullCheck .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) (vfree_evNotNullCond (rr := false) h0) (truthy_boolVal false) ExS.skip
  refine ⟨lc1, m2, ExS.seq hchk (ExS.seq hdisp hinit), ?_, ⟨blk, blk2, hm, hm2, hlen2, hdrop2, htk2⟩,
    ?_, ?_, hr2.trans hrm, fun h => hA2 (hA h)⟩
  · exact ValAt.null hm2 hmeta (by omega) hf2
  · intro x hx
    rw [hk2 x (fun h => hb (h ▸ hx))]; exact herased x hx
  · intro x hxb hx
    rw [hk2 x hxb]; exact hkeep x hx

/-- Dispatch for values that own nothing and are not string/array/object. -/
theorem vfree_dispatch_leaf {lc : Locals} {m : Mem} {b o t : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o t) (h4 : t ≠ 4) (h5 : t ≠ 5) (h6 : t ≠ 6) :
    ExS Gen.prog ⟨lc, m, false⟩ vfDispatch .normal ⟨lc, m, false⟩ := by
  refine ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) h4)
    (truthy_boolVal false) ?_
  refine ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) h5)
    (truthy_boolVal false) ?_
  exact ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) h6)
    (truthy_boolVal false) ExS.skip

theorem vfree_dispatch_string {lc : Locals} {m m1 : Mem} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o 4)
    (hs : ExS Gen.prog ⟨lc, m, false⟩ (.freeAny vfItemsE) .normal ⟨lc, m1, false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩ vfDispatch .normal ⟨lc, m1, false⟩ :=
  ExS.ite (bc := true) (vfree_evTypeEq_eq (rr := false) h0 hm hlen hf (by decide) (by decide) rfl)
    (truthy_boolVal true) hs

theorem vfree_dispatch_array {lc lc1 : Locals} {m m1 : Mem} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o 5)
    (hs : ExS Gen.prog ⟨lc, m, false⟩ (.seq vfSetI0 (.seq vfLoop0 (.freeAny vfItemsE))) .normal
      ⟨lc1, m1, false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩ vfDispatch .normal ⟨lc1, m1, false⟩ := by
  refine ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) (by decide))
    (truthy_boolVal false) ?_
  exact ExS.ite (bc := true) (vfree_evTypeEq_eq (rr := false) h0 hm hlen hf (by decide) (by decide) rfl)
    (truthy_boolVal true) hs

theorem vfree_dispatch_object {lc lc1 : Locals} {m m1 : Mem} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld32 blk o 6)
    (hs : ExS Gen.prog ⟨lc, m, false⟩ (.seq vfSetI0 (.seq vfLoop1 (.freeAny vfItemsE))) .normal
      ⟨lc1, m1, false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩ vfDispatch .normal ⟨lc1, m1, false⟩ := by
  refine ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) (by decide))
    (truthy_boolVal false) ?_
  refine ExS.ite (bc := false) (vfree_evTypeEq_ne (rr := false) h0 hm hlen hf (by decide) (by decide) (by decide))
    (truthy_boolVal false) ?_
  exact ExS.ite (bc := true) (vfree_evTypeEq_eq (rr := false) h0 hm hlen hf (by decide) (by decide) rfl)
    (truthy_boolVal true) hs

/-- Memory facts after a container loop followed by freeing the items block. -/
theorem vfree_container_mem {m m1 : Mem} {ab : Nat} {ids : List Nat}
    (habmeta : ab ≠ allocMetaBlockId)
    (he : ∀ x ∈ ids, m1 x = none) (hk : ∀ x, x ≠ ab → x ∉ ids → m1 x = m x)
    (hr : readAllocMeta m1 = readAllocMeta m) (hA : AllocInv m → AllocInv m1) :
    (∀ x ∈ ab :: ids, m1.erase ab x = none) ∧
    (∀ x, x ∉ ab :: ids → m1.erase ab x = m x) ∧
    readAllocMeta (m1.erase ab) = readAllocMeta m ∧
    (AllocInv m → AllocInv (m1.erase ab)) := by
  refine ⟨?_, ?_, ?_, fun h => vfree_AllocInv_erase (hA h) habmeta⟩
  · intro x hx
    by_cases hxab : x = ab
    · simp [Mem.erase, hxab]
    · simp only [Mem.erase, if_neg hxab]
      exact he x ((List.mem_cons.mp hx).resolve_left hxab)
  · intro x hx
    have h : x ≠ ab ∧ x ∉ ids :=
      ⟨fun e => hx (by simp [e]), fun h => hx (List.mem_cons_of_mem _ h)⟩
    simp only [Mem.erase, if_neg h.1]
    exact hk x h.1 h.2
  · rw [← hr]; simp [readAllocMeta, Mem.erase, Ne.symm habmeta]

theorem vfree_body_aux (N : Nat) :
    ∀ (lc : Locals) (m : Mem) (b o : Nat) (v : Value) (ids : List Nat),
      lc 0 = some (.ptr b o) → b ≠ allocMetaBlockId → ValW m b o v ids →
      ids.length ≤ N →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
        ⟨lc', m', false⟩ ∧ VFreePost m m' b o ids := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro lc m b o v ids h0 hmeta hv hN
    have leaf : ∀ {blk : Block} {t : Nat}, m b = some blk → o + 24 ≤ blk.length →
        Fld32 blk o t → t ≠ 4 → t ≠ 5 → t ≠ 6 →
        ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
          ⟨lc', m', false⟩ ∧ VFreePost m m' b o [] := by
      intro blk t hm hlen hf h4 h5 h6
      exact vfree_finish h0 hm hmeta hlen (by simp)
        (vfree_dispatch_leaf h0 hm hlen hf h4 h5 h6) rfl (by simp) (fun _ _ => rfl) rfl id
    have h0u : (lc.upd 1 (.int IntTy.u64 0)) 0 = some (.ptr b o) := by
      simpa [Locals.upd] using h0
    have h1u : (lc.upd 1 (.int IntTy.u64 0)) 1 = some (.int IntTy.u64 0) := by simp
    cases hv with
    | null hm _ hlen hf => exact leaf hm hlen hf (by decide) (by decide) (by decide)
    | bool hm _ hlen hf _ => exact leaf hm hlen hf (by decide) (by decide) (by decide)
    | int hm _ hlen hf _ => exact leaf hm hlen hf (by decide) (by decide) (by decide)
    | real hm _ hlen hf _ => exact leaf hm hlen hf (by decide) (by decide) (by decide)
    | @string _ _ blk ss p _ hm _ hlen hf hp hl hstr hnd hb =>
      cases hstr with
      | nil =>
        have hs := ExS.freeAny_null (vfree_evItems_null (rr := false) h0 hm hlen hp) rfl
        exact vfree_finish h0 hm hmeta hlen (by simp)
          (vfree_dispatch_string h0 hm hlen hf hs) rfl (by simp) (fun _ _ => rfl) rfl id
      | @some sb sblk _ hsb hsbm hmsb _ _ =>
        have hs := ExS.freeAny (vfree_evItems (rr := false) h0 hm hlen hp hsb) rfl hsbm hmsb
        obtain ⟨he, hk, hr, hA⟩ := vfree_container_mem (m := m) (m1 := m) (ids := []) hsbm
          (by simp) (fun _ _ _ => rfl) rfl id
        exact vfree_finish h0 hm hmeta hlen hb
          (vfree_dispatch_string h0 hm hlen hf hs) rfl he hk hr hA
    | @array_nil _ _ blk hm _ hlen hf hp hl =>
      have hloop := vfree_loop_break (body := vfLoop0Body) h0u h1u hm hlen hl rfl
      have hfr := ExS.freeAny_null (vfree_evItems_null (rr := false) h0u hm hlen hp) rfl
      exact vfree_finish h0 hm hmeta hlen (by simp)
        (vfree_dispatch_array h0 hm hlen hf (ExS.seq vfree_exsSetI0 (ExS.seq hloop hfr)))
        (by simp [Locals.upd]) (by simp) (fun _ _ => rfl) rfl id
    | @object_nil _ _ blk hm _ hlen hf hp hl =>
      have hloop := vfree_loop_break (body := vfLoop1Body) h0u h1u hm hlen hl rfl
      have hfr := ExS.freeAny_null (vfree_evItems_null (rr := false) h0u hm hlen hp) rfl
      exact vfree_finish h0 hm hmeta hlen (by simp)
        (vfree_dispatch_object h0 hm hlen hf (ExS.seq vfree_exsSetI0 (ExS.seq hloop hfr)))
        (by simp [Locals.upd]) (by simp) (fun _ _ => rfl) rfl id
    | @array_cons _ _ blk v1 vs ab vids hm _ hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
      obtain ⟨hab_not, hndv⟩ := List.nodup_cons.mp hnd
      have hbv : b ∉ vids := fun h => hb (List.mem_cons_of_mem _ h)
      have hNv : vids.length < N := by simp at hN; omega
      obtain ⟨ablk, hmab, _⟩ := hablk
      obtain ⟨lc2, m2, hloop, hl20, he, hk, ⟨ablk2, hab2⟩, hr, hA⟩ :=
        vfree_loop0_correct vids.length (ih vids.length hNv) (v1 :: vs).length _ m b o blk ab 0
          (v1 :: vs) vids (v1 :: vs).length h0u h1u hm hmeta hlen hp hl (by simp) hab habne habmeta
          ⟨ablk, hmab⟩ (by simpa using hlist) hndv hab_not hbv (Nat.le_refl _) (Nat.le_refl _)
      have hm2 : m2 b = some blk := by rw [hk b (Ne.symm habne) hbv]; exact hm
      have hfr := ExS.freeAny
        (vfree_evItems (rr := false) (hl20.trans h0u) hm2 hlen hp hab) rfl habmeta hab2
      obtain ⟨he', hk', hr', hA'⟩ := vfree_container_mem habmeta he hk hr hA
      exact vfree_finish h0 hm hmeta hlen hb
        (vfree_dispatch_array h0 hm hlen hf (ExS.seq vfree_exsSetI0 (ExS.seq hloop hfr)))
        (hl20.trans (h0u.trans h0.symm)) he' hk' hr' hA'
    | @object_cons _ _ blk k1 v1 es ab eids hm _ hlen hf hab habne habmeta hablk hp hl hlist hnd hb =>
      obtain ⟨hab_not, hndv⟩ := List.nodup_cons.mp hnd
      have hbv : b ∉ eids := fun h => hb (List.mem_cons_of_mem _ h)
      have hNv : eids.length < N := by simp at hN; omega
      obtain ⟨ablk, hmab, _⟩ := hablk
      obtain ⟨lc2, m2, hloop, hl20, he, hk, ⟨ablk2, hab2⟩, hr, hA⟩ :=
        vfree_loop1_correct eids.length (ih eids.length hNv) ((k1, v1) :: es).length _ m b o blk ab 0
          ((k1, v1) :: es) eids ((k1, v1) :: es).length h0u h1u hm hmeta hlen hp hl (by simp)
          hab habne habmeta
          ⟨ablk, hmab⟩ (by simpa using hlist) hndv hab_not hbv (Nat.le_refl _) (Nat.le_refl _)
      have hm2 : m2 b = some blk := by rw [hk b (Ne.symm habne) hbv]; exact hm
      have hfr := ExS.freeAny
        (vfree_evItems (rr := false) (hl20.trans h0u) hm2 hlen hp hab) rfl habmeta hab2
      obtain ⟨he', hk', hr', hA'⟩ := vfree_container_mem habmeta he hk hr hA
      exact vfree_finish h0 hm hmeta hlen hb
        (vfree_dispatch_object h0 hm hlen hf (ExS.seq vfree_exsSetI0 (ExS.seq hloop hfr)))
        (hl20.trans (h0u.trans h0.symm)) he' hk' hr' hA'

/-- **`tg3json_value_free`**: for any stored value tree the call is UB-free and
    terminates, frees exactly the blocks the value owns, resets the value cell
    to null and leaves all other memory (and the allocator state) unchanged. -/
theorem value_free_correct (lc : Locals) (m : Mem) (b o : Nat) (v : Value) (ids : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hmeta : b ≠ allocMetaBlockId) (hv : ValAt m b o v ids) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_free.body .normal
      ⟨lc', m', false⟩ ∧ VFreePost m m' b o ids :=
  vfree_body_aux ids.length lc m b o v ids h0 hmeta (vfree_ValAt_to_ValW' hv) (Nat.le_refl _)

/-- Statement-level call form of `value_free_correct`. -/
theorem value_free_call (lc : Locals) (m : Mem) (b o : Nat) (v : Value) (ids : List Nat)
    (e : Expr) (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o))
    (hmeta : b ≠ allocMetaBlockId) (hv : ValAt m b o v ids) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 110 [e]) .normal ⟨lc, m', false⟩ ∧
      VFreePost m m' b o ids := by
  obtain ⟨lc', m', hbody, hpost⟩ :=
    value_free_correct (frameLocals [0] [.ptr b o]) m b o v ids (by rfl) hmeta hv
  have hcall := ExS.call (f := 110) (fn := Gen.tg3json_value_free)
    (EvArgs.cons he EvArgs.nil) rfl rfl hbody (Or.inl rfl)
  exact ⟨m', by simpa using hcall, hpost⟩

end GlTF.C.Proofs
