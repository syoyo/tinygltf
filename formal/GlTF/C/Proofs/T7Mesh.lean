import GlTF.C.Proofs.T7Primitive

/-! Mesh serialization, including primitives and optional weights (351). -/
namespace GlTF.C.Proofs.Convert.Record.Mesh
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
variable {v : Write.WMesh}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WMesh) : Prop where
  name : StringAt m p (get 0) v.name
  primitives : ∀ wd, Series.listAt m p fuel 16 120 Primitive.Source (Write.wPrimitive wd) v.primitives
  weights : Doubles m p (.load .ptr (get 32)) (intE IntTy.u32 (get 40)) v.weights
  ext : ExtAt m p fuel (get 48) v.ext

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_mesh.body (Write.wMesh (wd != 0) v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth+1 < 65536 := by simp [c]; omega
  have ch : key m 5459 "primitives" := by apply keyOf lit <;> first | rfl | decide
  have sm : key m 99 "weights" := by apply keyOf lit <;> first | rfl | decide
  have cw : Series.Writer (Series.rows m fuel Primitive.Source (Write.wPrimitive (wd != 0))) m 349 wd (depth+2) := by
    intro q val n _ _ _ _ rep rd stack tmp ev
    obtain ⟨x,rfl,field⟩ := rep
    exact Primitive.call_primitive (field rd) ((rd 4096 (by decide) (by simp [lit])).trans lit)
      stack (by omega) tmp ev
  have first := strStep (c := c) (fs := []) (by omega) (Keys.ofLiterals lit).name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (Series.seriesStep (vs := v.primitives) (f := Write.wPrimitive (wd != 0))
    Series.primitives_code cap ch (src.primitives _) cw (by recordKeys) (by recordSize)) ?_
  refine thenStep (numbersStep cap sm src.weights (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) (by simp [c]; omega) (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_mesh (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 351 args (Write.wMesh (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_mesh) st cell ev rfl rfl (run src lit st room cell wd)

end GlTF.C.Proofs.Convert.Record.Mesh
