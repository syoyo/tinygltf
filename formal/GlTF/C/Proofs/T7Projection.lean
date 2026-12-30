import GlTF.C.Proofs.T7Resources

/-! Required, defaulted and positive-only floating-point members. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {m : Mem} {b depth wd fuel : Nat} {p : Val}
  {c : Ctx} {fs : Fields} {k : String} {ko : Nat} {e : Expr} {r : Stmt} {w : Value}

def realE (addr : Expr) := Expr.load .f64 addr
def realStmt (dst ko : Nat) (e : Expr) := Stmt.callS (some (dst+1)) 301 [.var dst,keyE ko,e]
def realAt (m : Mem) (p : Val) (addr : Expr) (x : F64) :=
  Load m p (realE addr) (.f64 x.bits.toNat)

theorem realStep {x : F64} (room : c.depth < 65536)
    (ky : key c.orig ko k) (src : realAt c.orig c.p e x)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (realStmt c.dst ko (realE e))
      (emitted (add fs k (some (Write.num x)))) := by
  apply basic ne len
  intro ref m l rd vars h size
  exact h.scalarSet (d := c.d) (args := [.var c.dst,keyE ko,realE e]) room
    (keyNow ky rd) (by omega) (.real _ x.bits.toNat_lt)
    (.cons (.var vars.dest) (.cons (.const _) (.cons (src (rd.trans h.reads) vars.input) .nil)))

theorem realDefault {x : F64} (d : F64) (room : c.depth < 65536)
    (ky : key c.orig ko k) (src : realAt c.orig c.p e x)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko 314 (realE e) (.const (.f64 d.bits.toNat)))
      (emitted (add fs k (Write.dNum x d (c.wd != 0)))) := by
  have g := defaultStep (defE := .const (.f64 d.bits.toNat)) room ky src
    (fun {_ _} => EvE.const _) (.real _ _ x.bits.toNat_lt d.bits.toNat_lt) ne len
  simpa [Write.num,Write.dNum,f64IsNaN_bits,f64Key_bits,F64.eq,Bool.not_or] using g

theorem positiveTail {x : F64} (room : c.depth < 65536)
    (ky : key c.orig ko k) (src : realAt c.orig c.p e x)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.positive x))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d (.bin .gt none (realE e) (.const (.f64 0)))
      (realStmt c.dst ko (realE e))) r) w := by
  have test : Load c.orig c.p (.bin .gt none (realE e) (.const (.f64 0)))
      (boolVal (F64.lt F64.zero x)) := by
    intro n l rd hp
    refine EvE.bin (src rd hp) (.const _) ?_
    change binF64 .gt x.bits.toNat F64.zero.bits.toNat = _
    simp [binF64,f64IsNaN_bits,f64Key_bits,F64.lt,Bool.not_or,Bool.and_comm]
  exact conditional test (truthy_boolVal _) (fun _ => realStep room ky src ne len) tail

theorem initial : Step c [] (.set c.d (.const (status true))) [] := by
  intro m l vars h tmp
  exact ⟨true,m,ExS.set (.const _),h,fun _ => tmp⟩

namespace ProjectionKeys
theorem input (lit : m 4096 = some Gen.literals) : key m 5757 "input" := by
  apply keyOf lit <;> first | rfl | decide

theorem output (lit : m 4096 = some Gen.literals) : key m 5782 "output" := by
  apply keyOf lit <;> first | rfl | decide

theorem interpolation (lit : m 4096 = some Gen.literals) : key m 5789 "interpolation" := by
  apply keyOf lit <;> first | rfl | decide

theorem aspectRatio (lit : m 4096 = some Gen.literals) : key m 5871 "aspectRatio" := by
  apply keyOf lit <;> first | rfl | decide

theorem yfov (lit : m 4096 = some Gen.literals) : key m 5903 "yfov" := by
  apply keyOf lit <;> first | rfl | decide

theorem zfar (lit : m 4096 = some Gen.literals) : key m 5908 "zfar" := by
  apply keyOf lit <;> first | rfl | decide

theorem znear (lit : m 4096 = some Gen.literals) : key m 5913 "znear" := by
  apply keyOf lit <;> first | rfl | decide

theorem xmag (lit : m 4096 = some Gen.literals) : key m 5919 "xmag" := by
  apply keyOf lit <;> first | rfl | decide

theorem ymag (lit : m 4096 = some Gen.literals) : key m 5945 "ymag" := by
  apply keyOf lit <;> first | rfl | decide

theorem innerConeAngle (lit : m 4096 = some Gen.literals) : key m 6022 "innerConeAngle" := by
  apply keyOf lit <;> first | rfl | decide

theorem outerConeAngle (lit : m 4096 = some Gen.literals) : key m 6049 "outerConeAngle" := by
  apply keyOf lit <;> first | rfl | decide

theorem coneInnerAngle (lit : m 4096 = some Gen.literals) : key m 6141 "coneInnerAngle" := by
  apply keyOf lit <;> first | rfl | decide

theorem coneOuterAngle (lit : m 4096 = some Gen.literals) : key m 6168 "coneOuterAngle" := by
  apply keyOf lit <;> first | rfl | decide

theorem coneOuterGain (lit : m 4096 = some Gen.literals) : key m 6183 "coneOuterGain" := by
  apply keyOf lit <;> first | rfl | decide

theorem maxDistance (lit : m 4096 = some Gen.literals) : key m 6197 "maxDistance" := by
  apply keyOf lit <;> first | rfl | decide

theorem refDistance (lit : m 4096 = some Gen.literals) : key m 6209 "refDistance" := by
  apply keyOf lit <;> first | rfl | decide

theorem rolloffFactor (lit : m 4096 = some Gen.literals) : key m 6221 "rolloffFactor" := by
  apply keyOf lit <;> first | rfl | decide

end ProjectionKeys

namespace AnimSampler

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WAnimSampler) : Prop where
  input : Load m p (load32 0) (.int IntTy.i32 (wrap32 v.core.input))
  output : Load m p (load32 4) (.int IntTy.i32 (wrap32 v.core.output))
  interpolation : StringAt m p (get 8) v.core.interpolation
  ext : ExtAt m p fuel (get 24) v.ext

variable {v : Write.WAnimSampler}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_anim_sampler.body (Write.wAnimSampler v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := i32Step (fs := []) cap (ProjectionKeys.input lit) src.input (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (i32Step cap (ProjectionKeys.output lit) src.output (by recordKeys) (by recordSize)) ?_
  refine thenStep (strStep cap (ProjectionKeys.interpolation lit) src.interpolation (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_anim_sampler {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 355 args (Write.wAnimSampler v) :=
  call (fn := Gen.tg3__serialize_anim_sampler) st cell ev rfl rfl (run src lit st room cell wd)

end AnimSampler

namespace Perspective

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WCamera) : Prop where
  aspectRatio : realAt m p (.field (get 32) 0) v.core.perspective.aspectRatio
  yfov : realAt m p (.field (get 32) 8) v.core.perspective.yfov
  zfar : realAt m p (.field (get 32) 16) v.core.perspective.zfar
  znear : realAt m p (.field (get 32) 24) v.core.perspective.znear
  ext : ExtAt m p fuel (.field (get 32) 32) v.projExt

variable {v : Write.WCamera}

def doc (v : Write.WCamera) :=
  Write.mk ([("aspectRatio",Write.positive v.core.perspective.aspectRatio),
    ("yfov",some (Write.num v.core.perspective.yfov)),
    ("zfar",Write.positive v.core.perspective.zfar),
    ("znear",some (Write.num v.core.perspective.znear))] ++ Write.extMembers v.projExt)

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_perspective.body (doc v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := initial (c := c)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine positiveTail (fs := []) cap (ProjectionKeys.aspectRatio lit) src.aspectRatio (by recordKeys) (by recordSize) ?_
  refine thenStep (realStep cap (ProjectionKeys.yfov lit) src.yfov (by recordKeys) (by recordSize)) ?_
  refine positiveTail cap (ProjectionKeys.zfar lit) src.zfar (by recordKeys) (by recordSize) ?_
  refine thenStep (realStep cap (ProjectionKeys.znear lit) src.znear (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_perspective {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 359 args (doc v) :=
  call (fn := Gen.tg3__serialize_perspective) st cell ev rfl rfl (run src lit st room cell wd)

end Perspective

namespace Orthographic

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WCamera) : Prop where
  xmag : realAt m p (.field (get 136) 0) v.core.orthographic.xmag
  ymag : realAt m p (.field (get 136) 8) v.core.orthographic.ymag
  zfar : realAt m p (.field (get 136) 16) v.core.orthographic.zfar
  znear : realAt m p (.field (get 136) 24) v.core.orthographic.znear
  ext : ExtAt m p fuel (.field (get 136) 32) v.projExt

variable {v : Write.WCamera}

def doc (v : Write.WCamera) :=
  Write.mk ([("xmag",some (Write.num v.core.orthographic.xmag)),
    ("ymag",some (Write.num v.core.orthographic.ymag)),
    ("zfar",some (Write.num v.core.orthographic.zfar)),
    ("znear",some (Write.num v.core.orthographic.znear))] ++ Write.extMembers v.projExt)

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_orthographic.body (doc v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := realStep (fs := []) cap (ProjectionKeys.xmag lit) src.xmag (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (realStep cap (ProjectionKeys.ymag lit) src.ymag (by recordKeys) (by recordSize)) ?_
  refine thenStep (realStep cap (ProjectionKeys.zfar lit) src.zfar (by recordKeys) (by recordSize)) ?_
  refine thenStep (realStep cap (ProjectionKeys.znear lit) src.znear (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_orthographic {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 360 args (doc v) :=
  call (fn := Gen.tg3__serialize_orthographic) st cell ev rfl rfl (run src lit st room cell wd)

end Orthographic

namespace Spot

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WSpot) : Prop where
  innerConeAngle : realAt m p (.field (get 72) 0) v.innerConeAngle
  outerConeAngle : realAt m p (.field (get 72) 8) v.outerConeAngle
  ext : ExtAt m p fuel (.field (get 72) 16) v.ext

variable {v : Write.WSpot}

def doc (v : Write.WSpot) (wd : Bool) :=
  Write.mk ([("innerConeAngle",Write.dNum v.innerConeAngle F64.zero wd),
    ("outerConeAngle",Write.dNum v.outerConeAngle Write.quarterPi wd)] ++ Write.extMembers v.ext)

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_spot.body (doc v (wd != 0)) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := realDefault F64.zero (fs := []) cap (ProjectionKeys.innerConeAngle lit) src.innerConeAngle (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (realDefault Write.quarterPi cap (ProjectionKeys.outerConeAngle lit) src.outerConeAngle (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_spot {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 363 args (doc v (wd != 0)) :=
  call (fn := Gen.tg3__serialize_spot) st cell ev rfl rfl (run src lit st room cell wd)

end Spot

namespace Positional

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WPositional) : Prop where
  coneInnerAngle : realAt m p (get 0) v.coneInnerAngle
  coneOuterAngle : realAt m p (get 8) v.coneOuterAngle
  coneOuterGain : realAt m p (get 16) v.coneOuterGain
  maxDistance : realAt m p (get 24) v.maxDistance
  refDistance : realAt m p (get 32) v.refDistance
  rolloffFactor : realAt m p (get 40) v.rolloffFactor
  ext : ExtAt m p fuel (get 48) v.ext

variable {v : Write.WPositional}

def doc (v : Write.WPositional) (wd : Bool) :=
  Write.mk ([("coneInnerAngle",Write.dNum v.coneInnerAngle Write.twoPi wd),
    ("coneOuterAngle",Write.dNum v.coneOuterAngle Write.twoPi wd),
    ("coneOuterGain",Write.dNum v.coneOuterGain F64.zero wd),
    ("maxDistance",Write.dNum v.maxDistance Write.hundred wd),
    ("refDistance",Write.dNum v.refDistance F64.one wd),
    ("rolloffFactor",Write.dNum v.rolloffFactor F64.one wd)] ++ Write.extMembers v.ext)

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_positional.body (doc v (wd != 0)) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := realDefault Write.twoPi (fs := []) cap (ProjectionKeys.coneInnerAngle lit) src.coneInnerAngle (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (realDefault Write.twoPi cap (ProjectionKeys.coneOuterAngle lit) src.coneOuterAngle (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.zero cap (ProjectionKeys.coneOuterGain lit) src.coneOuterGain (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault Write.hundred cap (ProjectionKeys.maxDistance lit) src.maxDistance (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.one cap (ProjectionKeys.refDistance lit) src.refDistance (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.one cap (ProjectionKeys.rolloffFactor lit) src.rolloffFactor (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_positional {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 365 args (doc v (wd != 0)) :=
  call (fn := Gen.tg3__serialize_positional) st cell ev rfl rfl (run src lit st room cell wd)

end Positional

end GlTF.C.Proofs.Convert.Record
