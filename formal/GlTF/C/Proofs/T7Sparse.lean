import GlTF.C.Proofs.T7Child

/-! Sparse accessor records (334–336). Indices and values use the same
    stack cell. Each nested record has its own extras and extensions. -/
namespace GlTF.C.Proofs.Convert.Record.Sparse
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def base := get 88
def indices := Expr.field base 8
def values := Expr.field base 96
def s32 (p : Expr) (off : Nat) := intE IntTy.i32 (.field p off)
def u64 (p : Expr) (off : Nat) := intE IntTy.u64 (.field p off)

def indexDoc (a : Write.WAccessor) (wd : Bool) :=
  let i := a.core.sparse.indices
  Write.mk ([("bufferView",some (Write.i32 i.bufferView)),
    ("componentType",some (Write.i32 i.componentType)),("byteOffset",Write.dU64 i.byteOffset wd)]
    ++ Write.extMembers a.indicesExt)
def valueDoc (a : Write.WAccessor) (wd : Bool) :=
  let v := a.core.sparse.values
  Write.mk ([("bufferView",some (Write.i32 v.bufferView)),("byteOffset",Write.dU64 v.byteOffset wd)]
    ++ Write.extMembers a.valuesExt)
def doc (a : Write.WAccessor) (wd : Bool) :=
  Write.mk ([("count",some (Write.i32 a.core.sparse.count)),
    ("indices",some (indexDoc a wd)),("values",some (valueDoc a wd))] ++ Write.extMembers a.sparseExt)

/-- A source record can be read again after writes to a disjoint parent. -/
structure Source (orig : Mem) (p : Val) (fuel : Nat) (a : Write.WAccessor) : Prop where
  count : Load orig p (s32 base 0) (.int IntTy.i32 (wrap32 a.core.sparse.count))
  indexView : Load orig p (s32 indices 8) (.int IntTy.i32 (wrap32 a.core.sparse.indices.bufferView))
  component : Load orig p (s32 indices 12) (.int IntTy.i32 (wrap32 a.core.sparse.indices.componentType))
  indexOffset : Load orig p (u64 indices 0) (.int IntTy.u64 a.core.sparse.indices.byteOffset.toNat)
  valueView : Load orig p (s32 values 0) (.int IntTy.i32 (wrap32 a.core.sparse.values.bufferView))
  valueOffset : Load orig p (u64 values 8) (.int IntTy.u64 a.core.sparse.values.byteOffset.toNat)
  indexExt : ∀ {m}, Reads orig m → ExtAt m p fuel (.field indices 16) a.indicesExt
  valueExt : ∀ {m}, Reads orig m → ExtAt m p fuel (.field values 16) a.valuesExt
  ext : ∀ {m}, Reads orig m → ExtAt m p fuel (.field base 184) a.sparseExt

variable {orig m : Mem} {b fuel depth wd : Nat} {p : Val} {a : Write.WAccessor}

theorem runIndices (src : Source orig p fuel a) (keys : Keys m) (rd : Reads orig m)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_sparse_indices.body (indexDoc a (wd != 0)) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := i32Step (fs := []) (i := a.core.sparse.indices.bufferView) (e := s32 indices 8)
    cap keys.view (fun h => src.indexView (rd.trans h)) (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (i32Step (i := a.core.sparse.indices.componentType) (e := s32 indices 12)
    cap keys.component (fun h => src.component (rd.trans h)) (by recordKeys) (by recordSize)) ?_
  refine thenStep (offsetStep (u := a.core.sparse.indices.byteOffset) (e := u64 indices 0)
    cap keys.offset (fun h => src.indexOffset (rd.trans h)) (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room keys.ext (src.indexExt rd)
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem runValues (src : Source orig p fuel a) (keys : Keys m) (rd : Reads orig m)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_sparse_values.body (valueDoc a (wd != 0)) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := i32Step (fs := []) (i := a.core.sparse.values.bufferView) (e := s32 values 0)
    cap keys.view (fun h => src.valueView (rd.trans h)) (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (offsetStep (u := a.core.sparse.values.byteOffset) (e := u64 values 8)
    cap keys.offset (fun h => src.valueOffset (rd.trans h)) (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room keys.ext (src.valueExt rd)
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem run (src : Source orig p fuel a) (keys : Keys m) (rd : Reads orig m)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_sparse.body (doc a (wd != 0)) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have bound : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have ci : Child c 334 (indexDoc a (wd != 0)) := by
    intro n l t d args mem stack tc ev
    exact call (fn := Gen.tg3__serialize_sparse_indices) stack tc ev rfl rfl
      (runIndices src (keys.now mem) (rd.trans mem) stack bound tc wd)
  have cv : Child c 335 (valueDoc a (wd != 0)) := by
    intro n l t d args mem stack tc ev
    exact call (fn := Gen.tg3__serialize_sparse_values) stack tc ev rfl rfl
      (runValues src (keys.now mem) (rd.trans mem) stack bound tc wd)
  have first := i32Step (fs := []) (i := a.core.sparse.count) (e := s32 base 0)
    cap keys.count (fun h => src.count (rd.trans h)) (by decide) (by decide)
  refine startSlot st (by omega) cell first ?_
  refine thenChild (t := stackSlot depth) rfl keys.indices (by recordKeys) (by recordSize) ci ?_
  refine thenChild (t := stackSlot depth) rfl keys.values (by recordKeys) (by recordSize) cv ?_
  exact extras (Nat.ne_of_lt cell.2.1) bound keys.ext (src.ext rd)
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem child {c : Ctx} (src : Source c.orig c.p fuel a) (keys : Keys c.orig)
    (room : c.depth+fuel+4 ≤ 65536) : Child c 336 (doc a (c.wd != 0)) := by
  intro n l t d args rd st tc ev
  exact call (fn := Gen.tg3__serialize_sparse) st tc ev rfl rfl
    (run src (keys.now rd) rd st room tc c.wd)

end GlTF.C.Proofs.Convert.Record.Sparse
