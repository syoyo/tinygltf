import GlTF.C.Proofs.T7Fields

/-! Literal keys and field expressions for buffers, views and accessors. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def load32 (i : Nat) := intE IntTy.i32 (get i)
def load64 (i : Nat) := intE IntTy.u64 (get i)
def zero64 := Expr.cast IntTy.u64 zero
def key (orig : Mem) (off : Nat) (s : String) := Key orig 4096 off (str s)

structure Keys (m : Mem) : Prop where
  name : key m 4576 "name"
  buffer : key m 4821 "buffer"
  length : key m 4764 "byteLength"
  uri : key m 4719 "uri"
  offset : key m 4528 "byteOffset"
  stride : key m 4828 "byteStride"
  target : key m 4878 "target"
  view : key m 4487 "bufferView"
  component : key m 4514 "componentType"
  count : key m 4465 "count"
  type : key m 4561 "type"
  normalized : key m 4581 "normalized"
  min : key m 4592 "min"
  max : key m 4596 "max"
  indices : key m 4479 "indices"
  values : key m 4539 "values"
  sparse : key m 4458 "sparse"
  ext : Extras.Keys m

theorem Keys.ofLiterals {m : Mem} (lit : m 4096 = some Gen.literals) : Keys m := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(Asset.Keys.ofLiterals lit).ext⟩ <;>
    unfold key <;> apply keyOf lit <;> first | rfl | decide

theorem Keys.now {m n : Mem} (h : Keys m) (rd : Reads m n) : Keys n :=
  ⟨keyNow h.name rd,keyNow h.buffer rd,keyNow h.length rd,keyNow h.uri rd,
    keyNow h.offset rd,keyNow h.stride rd,keyNow h.target rd,keyNow h.view rd,
    keyNow h.component rd,keyNow h.count rd,keyNow h.type rd,keyNow h.normalized rd,
    keyNow h.min rd,keyNow h.max rd,keyNow h.indices rd,keyNow h.values rd,keyNow h.sparse rd,
    keyNow h.ext.extra rd,keyNow (k := "extensions") h.ext.extensions rd,keyNow h.ext.id rd⟩

macro "recordKeys" : tactic =>
  `(tactic| (simp only [names,add,List.map_append,List.map_nil,List.map_cons,List.nil_append,
    List.append_nil,List.cons_append] <;> decide))

macro "recordSize" : tactic =>
  `(tactic| simp [add])

end GlTF.C.Proofs.Convert.Record
