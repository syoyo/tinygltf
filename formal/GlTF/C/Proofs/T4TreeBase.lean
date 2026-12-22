/-
  T4 JSON tree parser: shared memory representation of `tg3json_value`,
  strings, arrays and objects.
-/
import GlTF.C.Proofs.T4String
import GlTF.C.Proofs.T4F64Wrapper
import GlTF.JsonTree

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Values in memory -/

/-- C `tg3json_type` codes. -/
def valTypeCode : Value → Nat
  | .null => 0
  | .bool _ => 1
  | .int _ => 2
  | .real _ => 3
  | .string _ => 4
  | .array _ => 5
  | .object _ => 6

theorem valTypeCode_lt (v : Value) : valTypeCode v < 7 := by
  cases v <;> simp [valTypeCode]

/-- A C string pointer: null for the empty string, otherwise a fresh
    NUL-terminated block holding the bytes.  `ids` lists the owned block. -/
inductive StrRepAt (m : Mem) : Nat → Bytes → List Nat → Prop
  | nil : StrRepAt m 0 [] []
  | some {sb : Nat} {sblk : Block} {s : Bytes} :
      sb < 4294967295 → sb ≠ allocMetaBlockId →
      m sb = some sblk → s.length + 1 ≤ sblk.length →
      List.take (s.length + 1) sblk = s ++ [0] →
      StrRepAt m (ptrPack (.ptr sb 0)) s [sb]

mutual
/-- A value stored at offset `o` of block `b`, together with the blocks it
    owns below it (not counting `b`). -/
inductive ValAt (m : Mem) : Nat → Nat → Value → List Nat → Prop
  | null {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 0 →
      ValAt m b o .null []
  | bool {b o : Nat} {blk : Block} {v : Bool} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 1 → Fld32 blk (o + 8) (if v then 1 else 0) →
      ValAt m b o (.bool v) []
  | int {b o : Nat} {blk : Block} {n : Int} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 2 → Fld blk (o + 8) (IntTy.i64.wrap n) →
      ValAt m b o (.int n) []
  | real {b o : Nat} {blk : Block} {x : Binary64} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 3 → Fld blk (o + 8) (b64Bits x) →
      ValAt m b o (.real x) []
  | string {b o : Nat} {blk : Block} {s : Bytes} {p : Nat} {ids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 4 → Fld blk (o + 8) p → Fld blk (o + 16) s.length →
      StrRepAt m p s ids → ids.Nodup → b ∉ ids →
      ValAt m b o (.string s) ids
  | array_nil {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 5 → Fld blk (o + 8) 0 → Fld blk (o + 16) 0 →
      ValAt m b o (.array []) []
  | array_cons {b o : Nat} {blk : Block} {v : Value} {vs : List Value}
      {ab : Nat} {vids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 5 →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk : Block, m ab = some ablk ∧ 24 * (v :: vs).length ≤ ablk.length) →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) →
      Fld blk (o + 16) (v :: vs).length →
      ValListAt m ab 0 (v :: vs) vids →
      (ab :: vids).Nodup → b ∉ ab :: vids →
      ValAt m b o (.array (v :: vs)) (ab :: vids)
  | object_nil {b o : Nat} {blk : Block} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 6 → Fld blk (o + 8) 0 → Fld blk (o + 16) 0 →
      ValAt m b o (.object []) []
  | object_cons {b o : Nat} {blk : Block} {k : Bytes} {v : Value}
      {es : List (Bytes × Value)} {ab : Nat} {eids : List Nat} :
      m b = some blk → b ≠ allocMetaBlockId → o + 24 ≤ blk.length →
      Fld32 blk o 6 →
      ab < 4294967295 → ab ≠ b → ab ≠ allocMetaBlockId →
      (∃ ablk : Block, m ab = some ablk ∧ 24 * ((k, v) :: es).length ≤ ablk.length) →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) →
      Fld blk (o + 16) ((k, v) :: es).length →
      ObjListAt m ab 0 ((k, v) :: es) eids →
      (ab :: eids).Nodup → b ∉ ab :: eids →
      ValAt m b o (.object ((k, v) :: es)) (ab :: eids)

/-- Inline array elements stored consecutively in block `b`, starting at
    offset `o`. -/
inductive ValListAt (m : Mem) : Nat → Nat → List Value → List Nat → Prop
  | nil {b o : Nat} : ValListAt m b o [] []
  | cons {b o : Nat} {v : Value} {vs : List Value} {ids1 ids2 : List Nat} :
      ValAt m b o v ids1 → ValListAt m b (o + 24) vs ids2 →
      ValListAt m b o (v :: vs) (ids1 ++ ids2)

/-- Inline object entries stored consecutively in block `b`, starting at
    offset `o`.  Each entry is `{ key@0, key_len@8, value@16 }`. -/
inductive ObjListAt (m : Mem) : Nat → Nat → List (Bytes × Value) → List Nat → Prop
  | nil {b o : Nat} : ObjListAt m b o [] []
  | cons_nil {b o : Nat} {v : Value} {es : List (Bytes × Value)}
      {vptr : Nat} {vids rids : List Nat} :
      vptr < 4294967295 → vptr ≠ allocMetaBlockId →
      (∃ vblk : Block, m vptr = some vblk ∧ 24 ≤ vblk.length) →
      ValAt m vptr 0 v vids →
      (∃ blk : Block, m b = some blk ∧ o + 24 ≤ blk.length ∧
        Fld blk o 0 ∧ Fld blk (o + 8) 0 ∧
        Fld blk (o + 16) (ptrPack (.ptr vptr 0))) →
      ObjListAt m b (o + 24) es rids →
      ObjListAt m b o (([], v) :: es) (vptr :: (vids ++ rids))
  | cons_some {b o : Nat} {k : Bytes} (hk : k ≠ []) {v : Value}
      {es : List (Bytes × Value)} {kb vptr : Nat} {kblk : Block}
      {vids rids : List Nat} :
      kb < 4294967295 → kb ≠ b → kb ≠ allocMetaBlockId →
      m kb = some kblk → k.length + 1 ≤ kblk.length →
      List.take (k.length + 1) kblk = k ++ [0] →
      (∃ blk : Block, m b = some blk ∧ o + 24 ≤ blk.length ∧
        Fld blk o (ptrPack (.ptr kb 0)) ∧ Fld blk (o + 8) k.length) →
      vptr < 4294967295 → vptr ≠ allocMetaBlockId →
      (∃ vblk : Block, m vptr = some vblk ∧ 24 ≤ vblk.length) →
      ValAt m vptr 0 v vids →
      (∃ blk : Block, m b = some blk ∧ Fld blk (o + 16) (ptrPack (.ptr vptr 0))) →
      ObjListAt m b (o + 24) es rids →
      ObjListAt m b o ((k, v) :: es) (kb :: (vptr :: (vids ++ rids)))

end

/-! ### Structural accessors -/

theorem StrRepAt_ids_nodup {m : Mem} {p : Nat} {s : Bytes} {ids : List Nat}
    (h : StrRepAt m p s ids) : ids.Nodup := by
  cases h with
  | nil => simp
  | some => simp

theorem StrRepAt_ids_ne_meta {m : Mem} {p : Nat} {s : Bytes} {ids : List Nat}
    (h : StrRepAt m p s ids) : ∀ x ∈ ids, x ≠ allocMetaBlockId := by
  cases h with
  | nil => simp
  | some _ hblk => intro x hx; simp at hx; subst x; exact hblk

theorem ValAt_nodup {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValAt m b o v ids) : ids.Nodup := by
  cases h with
  | null => simp
  | bool => simp
  | int => simp
  | real => simp
  | string _ _ _ _ _ _ _ hnd _ => exact hnd
  | array_nil => simp
  | array_cons _ _ _ _ _ _ _ _ _ _ _ hnd _ => exact hnd
  | object_nil => simp
  | object_cons _ _ _ _ _ _ _ _ _ _ _ hnd _ => exact hnd

theorem ValAt_not_mem_self {m : Mem} {b o : Nat} {v : Value} {ids : List Nat}
    (h : ValAt m b o v ids) : b ∉ ids := by
  cases h with
  | null => simp
  | bool => simp
  | int => simp
  | real => simp
  | string _ _ _ _ _ _ _ _ hb => exact hb
  | array_nil => simp
  | array_cons _ _ _ _ _ _ _ _ _ _ _ _ hb => exact hb
  | object_nil => simp
  | object_cons _ _ _ _ _ _ _ _ _ _ _ _ hb => exact hb

end GlTF.C.Proofs
