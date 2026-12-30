import GlTF.C.Proofs.T7Material

/-! Node transforms, with matrix precedence and short-circuiting.
    Includes typed light, emitter and LOD updates in writer order. -/
namespace GlTF.C.Proofs.Convert.Record.Node
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {c : Ctx} {r : Stmt} {w : Value} {fs : Fields} {v : Write.WNode}

def matrix := load32 280
def noMatrix := Expr.un .lnot IntTy.i32 matrix
def rotation := Expr.lor (tripleTest (get 72) F64.zero) (differs (get 72) 3 F64.one)

structure Matrix (m : Mem) (p : Val) (v : Write.WNode) : Prop where
  flag : ∃ n, Load m p matrix (.int IntTy.i32 n) ∧ (n != 0) = v.matrix.isSome
  data : ∀ xs, v.matrix = some xs → Doubles m p (get 152) (countE 16) xs

theorem matrixTail (src : Matrix c.orig c.p v) (room : c.depth+1 < 65536)
    (ky : key c.orig 5519 "matrix") (ne : str "matrix" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "matrix" (v.matrix.bind Write.oNums))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d matrix
      (.callS (some c.d) 320 [.var c.dst,keyE 5519,get 152,countE 16])) r) w := by
  obtain ⟨n,load,eq⟩ := src.flag
  have truth : truthy (.int IntTy.i32 n) = .ok v.matrix.isSome := by simp [truthy,eq]
  cases e : v.matrix with
  | none =>
    rw [e] at truth tail
    exact conditional (val := none) load truth (fun h => by contradiction) tail
  | some xs =>
    rw [e] at truth tail
    exact conditional load truth (fun _ => numbersStep room ky (src.data xs e) ne len) tail

def Comparison (m : Mem) (p : Val) (base expr : Expr) (n : Nat) (xs ds : List F64) :=
  Doubles m p base (countE n) xs ∧ ∃ on, Load m p expr (boolVal on) ∧
    ∀ wd : Bool, Write.dNums xs ds wd = (if (on || wd) then Write.oNums xs else none)

theorem triple {base : Expr} {xs : List F64} (d : F64) (src : Triple m p base xs) :
    Comparison m p base (tripleTest base d) 3 xs [d,d,d] := by
  obtain ⟨x,y,z,rfl,a,b,g⟩ := src.values
  refine ⟨src.data,(!x.eq d || !y.eq d || !z.eq d),
    orLoad (orLoad (diffLoad d a) (diffLoad d b)) (diffLoad d g),?_⟩
  have rule (a b g wd : Bool) (v : Option Value) :
      (if (a && (b && (g && true))) = true ∧ wd = false then none else v) =
      (if (!a || !b || !g || wd) then v else none) := by
    cases a <;> cases b <;> cases g <;> cases wd <;> rfl
  exact fun wd => rule (x.eq d) (y.eq d) (z.eq d) wd _

theorem quaternion {xs : List F64} (src : Quad m p (get 72) xs) :
    Comparison m p (get 72) rotation 4 xs [F64.zero,F64.zero,F64.zero,F64.one] := by
  obtain ⟨x,y,z,u,rfl,a,b,g,h⟩ := src.values
  refine ⟨src.data,(!x.eq F64.zero || !y.eq F64.zero || !z.eq F64.zero || !u.eq F64.one),
    orLoad (orLoad (orLoad (diffLoad F64.zero a) (diffLoad F64.zero b))
      (diffLoad F64.zero g)) (diffLoad F64.one h),?_⟩
  have rule (a b g h wd : Bool) (v : Option Value) :
      (if (a && (b && (g && (h && true)))) = true ∧ wd = false then none else v) =
      (if (!a || !b || !g || !h || wd) then v else none) := by
    cases a <;> cases b <;> cases g <;> cases h <;> cases wd <;> rfl
  exact fun wd => rule (x.eq F64.zero) (y.eq F64.zero) (z.eq F64.zero) (u.eq F64.one) wd _

theorem trsTail {base expr : Expr} {k : String} {ko n : Nat} {xs ds : List F64}
    (mat : Matrix c.orig c.p v) (room : c.depth+1 < 65536) (ky : key c.orig ko k)
    (src : v.matrix = none → Comparison c.orig c.p base expr n xs ds)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.trs v (Write.dNums xs ds (c.wd != 0))))) r w) :
    Tail c (emitted fs) (.seq (.ite (.land (.land (.var c.d) noMatrix) (.lor expr (.var 1)))
      (.callS (some c.d) 320 [.var c.dst,keyE ko,base,countE n]) .skip) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    obtain ⟨i,load,eq⟩ := mat.flag
    have test : EvE Gen.prog ⟨l,m,false⟩ noMatrix (boolVal (!v.matrix.isSome)) := by
      rw [← eq]
      exact EvE.un (load h.reads vars.input) rfl
    cases me : v.matrix with
    | some values =>
      rw [me] at test
      refine ⟨true,m,?_,?_⟩
      · rw [skipFlag flag]
        exact ExS.ite (bc := false) (.land_false (.land_true (.var flag) rfl test rfl) rfl) rfl ExS.skip
      · simpa [Write.trs,me,emitted,add] using state
    | none =>
      rw [me] at test
      obtain ⟨data,on,cmp,rule⟩ := src me
      have ev : EvE Gen.prog ⟨l,m,false⟩ (.lor expr (.var 1))
          (boolVal (on || (c.wd != 0))) := by
        cases on with
        | true => exact EvE.lor_true (cmp h.reads vars.input) rfl
        | false => exact EvE.lor_false (cmp h.reads vars.input) rfl (.var vars.wd) rfl
      have guard := EvE.land_true (.land_true (.var flag) rfl test rfl) rfl ev (truthy_boolVal _)
      cases e : (on || (c.wd != 0)) with
      | false =>
        rw [e] at guard
        refine ⟨true,m,?_,?_⟩
        · rw [skipFlag flag]
          exact ExS.ite (bc := false) guard rfl ExS.skip
        · simpa [Write.trs,me,rule,e,add,emitted] using state
      | true =>
        rw [e] at guard
        obtain ⟨z,out,run,post⟩ := numbersStep room ky data ne len vars h (state.2 rfl)
        refine ⟨z,out,ExS.ite (bc := true) guard rfl run,?_⟩
        simpa [Write.trs,me,rule,e] using post

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WNode) : Prop where
  name : StringAt m p (get 0) v.name
  children : Integers m p (.load .ptr (get 56)) (intE IntTy.u32 (get 64)) v.core.children
  camera : Load m p (load32 16) (.int IntTy.i32 (wrap32 v.core.camera))
  skin : Load m p (load32 20) (.int IntTy.i32 (wrap32 v.core.skin))
  mesh : Load m p (load32 24) (.int IntTy.i32 (wrap32 v.core.mesh))
  mat : Matrix m p v
  translation : v.matrix = none → Triple m p (get 128) v.translation
  rotation : v.matrix = none → Quad m p (get 72) v.rotation
  scale : v.matrix = none → Triple m p (get 104) v.scale
  weights : Doubles m p (.load .ptr (get 288)) (intE IntTy.u32 (get 296)) v.weights
  ext : ExtAt m p fuel (get 304) v.ext
  light : Load m p (load32 28) (.int IntTy.i32 (wrap32 v.core.light))
  emitter : Load m p (load32 32) (.int IntTy.i32 (wrap32 v.core.emitter))
  lods : Integers m p (.load .ptr (get 40)) (intE IntTy.u32 (get 48)) v.core.lods
  lightSpace : OverlayRoom (Write.rawExts v.ext) "KHR_lights_punctual"
  emitterSpace : OverlayRoom (Write.setExt "KHR_lights_punctual" "light" (Write.oIdx v.core.light)
    (Write.rawExts v.ext)) "KHR_audio"
  lodSpace : OverlayRoom (Write.setExt "KHR_audio" "emitter" (Write.oIdx v.core.emitter)
    (Write.setExt "KHR_lights_punctual" "light" (Write.oIdx v.core.light) (Write.rawExts v.ext))) "MSFT_lod"

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_node.body (Write.wNode (wd != 0) v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth+1 < 65536 := by simp [c]; omega
  have scalar : c.depth < 65536 := by omega
  rw [Write.wNode]
  have k0 : key m 5510 "children" := by apply keyOf lit <;> first | rfl | decide
  have k1 : key m 5493 "camera" := by apply keyOf lit <;> first | rfl | decide
  have k2 : key m 5500 "skin" := by apply keyOf lit <;> first | rfl | decide
  have k3 : key m 5505 "mesh" := by apply keyOf lit <;> first | rfl | decide
  have k4 : key m 5519 "matrix" := by apply keyOf lit <;> first | rfl | decide
  have k5 : key m 72 "translation" := by apply keyOf lit <;> first | rfl | decide
  have k6 : key m 84 "rotation" := by apply keyOf lit <;> first | rfl | decide
  have k7 : key m 93 "scale" := by apply keyOf lit <;> first | rfl | decide
  have k8 : key m 99 "weights" := by apply keyOf lit <;> first | rfl | decide
  have first := strStep (c := c) (fs := []) scalar (Keys.ofLiterals lit).name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (intsStep cap k0 src.children (by recordKeys) (by recordSize)) ?_
  refine indexTail scalar k1 src.camera (by recordKeys) (by recordSize) ?_
  refine indexTail scalar k2 src.skin (by recordKeys) (by recordSize) ?_
  refine indexTail scalar k3 src.mesh (by recordKeys) (by recordSize) ?_
  refine matrixTail src.mat cap k4 (by recordKeys) (by recordSize) ?_
  refine trsTail src.mat cap k5 (fun h => triple F64.zero (src.translation h)) (by recordKeys) (by recordSize) ?_
  refine trsTail src.mat cap k6 (fun h => quaternion (src.rotation h)) (by recordKeys) (by recordSize) ?_
  refine trsTail src.mat cap k7 (fun h => triple F64.one (src.scale h)) (by recordKeys) (by recordSize) ?_
  refine thenStep (numbersStep cap k8 src.weights (by recordKeys) (by recordSize)) ?_
  refine afterExtras room (Keys.ofLiterals lit).ext src.ext (by recordSize)
    (by recordKeys) (by recordKeys) (by recordKeys) ?_
  have n5526 : key m 5526 "KHR_lights_punctual" := by apply keyOf lit <;> first | rfl | decide
  have k5556 : key m 5556 "light" := by apply keyOf lit <;> first | rfl | decide
  refine thenStep (typedInt (e := v.ext) (off := 28) (by change c.depth+1 < 65536; omega) lit
    n5526 k5556 src.light src.lightSpace (by recordKeys) (by recordSize)) ?_
  have n5546 : key m 5546 "KHR_audio" := by apply keyOf lit <;> first | rfl | decide
  have k5599 : key m 5599 "emitter" := by apply keyOf lit <;> first | rfl | decide
  refine thenStep (typedInt (e := v.ext) (off := 32) (by change c.depth+1 < 65536; omega) lit
    n5546 k5599 src.emitter src.emitterSpace (by recordKeys) (by recordSize)) ?_
  have n5213 : key m 5213 "MSFT_lod" := by apply keyOf lit <;> first | rfl | decide
  have k5222 : key m 5222 "ids" := by apply keyOf lit <;> first | rfl | decide
  refine thenStep (typedArray (e := v.ext) (off := 40) (by change c.depth+1 < 65536; omega) lit
    n5213 k5222 src.lods src.lodSpace (by recordKeys) (by recordSize)) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_node (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 352 args (Write.wNode (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_node) st cell ev rfl rfl (run src lit st room cell wd)

end GlTF.C.Proofs.Convert.Record.Node
