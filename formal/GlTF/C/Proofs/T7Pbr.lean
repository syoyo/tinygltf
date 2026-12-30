import GlTF.C.Proofs.T7Light
import GlTF.C.Proofs.T7TextureField

/-! Metallic-roughness material properties (345). -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {c : Ctx} {fs : Fields}
  {r : Stmt} {w : Value}

def quadTest (base : Expr) (d : F64) := Expr.lor (tripleTest base d) (differs base 3 d)

structure Quad (m : Mem) (p : Val) (base : Expr) (xs : List F64) : Prop where
  data : Doubles m p base (countE 4) xs
  values : ∃ x y z a, xs = [x,y,z,a] ∧ realAt m p (elemAt base 0) x ∧
    realAt m p (elemAt base 1) y ∧ realAt m p (elemAt base 2) z ∧ realAt m p (elemAt base 3) a

theorem quadTail {base : Expr} {k : String} {ko : Nat} {xs : List F64}
    (d : F64) (room : c.depth+1 < 65536) (key : key c.orig ko k)
    (src : Quad c.orig c.p base xs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.dNums xs [d,d,d,d] (c.wd != 0)))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d (.lor (quadTest base d) (.var 1))
      (.callS (some c.d) 320 [.var c.dst,keyE ko,base,countE 4])) r) w := by
  obtain ⟨x,y,z,u,rfl,a,b,g,h⟩ := src.values
  let on := (!x.eq d || !y.eq d || !z.eq d || !u.eq d)
  have test : Load c.orig c.p (quadTest base d) (boolVal on) :=
    orLoad (orLoad (orLoad (diffLoad d a) (diffLoad d b)) (diffLoad d g)) (diffLoad d h)
  have rule (a b g h wd : Bool) (v : Option Value) :
      (if (a && (b && (g && (h && true)))) = true ∧ wd = false then none else v) =
      (if (!a || !b || !g || !h || wd) then v else none) := by
    cases a <;> cases b <;> cases g <;> cases h <;> cases wd <;> rfl
  exact vectorTail room key src.data ne len tail on test
    (rule (x.eq d) (y.eq d) (z.eq d) (u.eq d) (c.wd != 0) _)

namespace Pbr
variable {v : Write.WPbr}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WPbr) : Prop where
  color : Quad m p (get 0) v.baseColorFactor
  metallic : realAt m p (get 112) v.metallicFactor
  roughness : realAt m p (get 120) v.roughnessFactor
  base : TextureAt m p fuel (get 32) .plain (plainTex v.baseColorTexture)
  texture : TextureAt m p fuel (get 128) .plain (plainTex v.metallicRoughnessTexture)
  ext : ExtAt m p fuel (get 208) v.ext

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_pbr.body (Write.wPbr (wd != 0) v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have color : key m 5046 "baseColorFactor" := by apply keyOf lit <;> first | rfl | decide
  have metal : key m 5062 "metallicFactor" := by apply keyOf lit <;> first | rfl | decide
  have rough : key m 5108 "roughnessFactor" := by apply keyOf lit <;> first | rfl | decide
  have base : key m 5124 "baseColorTexture" := by apply keyOf lit <;> first | rfl | decide
  have texture : key m 5141 "metallicRoughnessTexture" := by apply keyOf lit <;> first | rfl | decide
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) initial ?_
  refine quadTail (fs := []) F64.one (by simp [c]; omega) color src.color (by decide) (by decide) ?_
  refine thenStep (realDefault F64.one cap metal src.metallic (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.one cap rough src.roughness (by recordKeys) (by recordSize)) ?_
  refine thenStep (textureStep (c := c) (k := "baseColorTexture") room lit base src.base (by recordKeys) (by recordSize)) ?_
  refine thenStep (textureStep (c := c) (k := "metallicRoughnessTexture") room lit texture src.texture (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) (by simp [c]; omega) (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_pbr {args : List Expr} {l : Locals} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 345 args (Write.wPbr (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_pbr) st cell ev rfl rfl (run src lit st room cell wd)

end Pbr
end GlTF.C.Proofs.Convert.Record
