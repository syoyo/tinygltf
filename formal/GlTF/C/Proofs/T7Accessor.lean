import GlTF.C.Proofs.T7Sparse
import GlTF.C.Proofs.T7Bounds
import GlTF.C.Proofs.T7Type

/-! The accessor writer (333). -/
namespace GlTF.C.Proofs.Convert.Record.Accessor
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

structure Source (orig : Mem) (p : Val) (fuel : Nat) (a : Write.WAccessor) : Prop where
  name : StringAt orig p (get 0) a.name
  offset : Load orig p (load64 24) (.int IntTy.u64 a.core.byteOffset.toNat)
  component : Load orig p (load32 36) (.int IntTy.i32 (wrap32 a.core.componentType))
  count : Load orig p (load64 40) (.int IntTy.u64 a.core.count.toNat)
  type : Load orig p (load32 48) (.int IntTy.i32 (wrap32 a.core.type))
  norm : Load orig p (load32 32) (.int IntTy.i32 (wrap32 a.core.normalized))
  min : Doubles orig p (.load .ptr (get 56)) (intE IntTy.u32 (get 64)) a.core.minValues
  max : Doubles orig p (.load .ptr (get 72)) (intE IntTy.u32 (get 80)) a.core.maxValues
  view : Load orig p (load32 16) (.int IntTy.i32 (wrap32 a.core.bufferView))
  flag : Load orig p (Sparse.s32 Sparse.base 4) (.int IntTy.i32 (wrap32 a.core.sparse.isSparse))
  sparse : a.core.sparse.isSparse ≠ 0 → Sparse.Source orig p fuel a
  ext : ExtAt orig p fuel (get 344) a.ext

variable {m : Mem} {b depth wd fuel : Nat} {p : Val} {a : Write.WAccessor}
  {c : Ctx} {fs : Fields} {r : Stmt} {w : Value}

def viewTest := Expr.bin .ge (some IntTy.i32) (load32 16) zero

theorem viewTail {i : Int32} (room : c.depth < 65536) (keys : Keys c.orig)
    (src : Load c.orig c.p (load32 16) (.int IntTy.i32 (wrap32 i)))
    (ne : str "bufferView" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "bufferView" (Write.oIdx i))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d viewTest (intStmt c.dst 4487 (load32 16))) r) w := by
  have test : Load c.orig c.p viewTest (boolVal (decide (i.toInt ≥ 0))) := by
    intro n l rd hp
    have cmp := evalBin_ge_i32_toInt _ 0 (w32 i) (by decide)
    rw [toInt_i32_wrap32',toInt_i32_zero] at cmp
    exact EvE.bin (src rd hp) (EvE.const _) cmp
  refine conditional test (truthy_boolVal _) (fun _ => i32Step room keys.view src ne len) ?_
  by_cases hi : i.toInt < 0
  · simpa [Write.oIdx,hi,show ¬i.toInt ≥ 0 by omega] using tail
  · simpa [Write.oIdx,hi,show i.toInt ≥ 0 by omega] using tail

theorem sparseTail {t : Nat} (slot : c.tmp = some t) (keys : Keys c.orig)
    (src : Source c.orig c.p fuel a) (room : c.depth+fuel+4 ≤ 65536)
    (ne : str "sparse" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "sparse" (Write.wSparse (c.wd != 0) a))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d (Sparse.s32 Sparse.base 4)
      (.seq (build c.d 336) (guarded c.d (take c.dst 4458)))) r) w := by
  let i := a.core.sparse.isSparse
  have eq : wrap32 i = 0 ↔ i = 0 := by
    constructor
    · intro e
      have he := toInt_i32_wrap32' i
      rw [e,toInt_i32_zero] at he
      exact Int32.toInt_inj.mp he.symm
    · intro e; rw [e]; rfl
  have test : truthy (.int IntTy.i32 (wrap32 i)) = .ok (decide (i ≠ 0)) := by
    by_cases h : i = 0
    · rw [h]; rfl
    · have nz := mt eq.mp h
      simp [truthy,h,nz]
  refine conditional (k := "sparse") (val := some (Sparse.doc a (c.wd != 0))) src.flag test ?_ ?_
  · intro on
    exact childStep slot keys.sparse ne len (Sparse.child (src.sparse (of_decide_eq_true on)) keys room)
  · simp only [decide_eq_true_eq,ite_not]
    exact tail

theorem run (src : Source m p fuel a) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+5 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_accessor.body (Write.wAccessor (wd != 0) a) := by
  let c := withSlot m p b depth wd
  have keys := Keys.ofLiterals lit
  have bound : c.depth+fuel+4 ≤ 65536 := by simp [c,withSlot]; omega
  have cap : c.depth < 65536 := by omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine startSlot st (by omega) cell first ?_
  refine thenStep (offsetStep cap keys.offset src.offset (by recordKeys) (by recordSize)) ?_
  refine thenStep (i32Step cap keys.component src.component (by recordKeys) (by recordSize)) ?_
  refine thenStep (u64Step cap keys.count src.count (by recordKeys) (by recordSize)) ?_
  refine thenStep (TypeName.step cap keys lit src.type (by recordKeys) (by recordSize)) ?_
  refine thenStep (boolStep cap keys.normalized src.norm (by recordKeys) (by recordSize)) ?_
  refine thenStep (numbersStep (c := c) (by omega) keys.min src.min (by recordKeys) (by recordSize)) ?_
  refine thenStep (numbersStep (c := c) (by omega) keys.max src.max (by recordKeys) (by recordSize)) ?_
  refine viewTail cap keys src.view (by recordKeys) (by recordSize) ?_
  refine sparseTail (t := stackSlot depth) rfl keys src bound (by recordKeys) (by recordSize) ?_
  exact extras (Nat.ne_of_lt cell.2.1) (by change c.depth+fuel+3 ≤ _; omega) keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_accessor {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel a) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+5 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 333 args (Write.wAccessor (wd != 0) a) :=
  call (fn := Gen.tg3__serialize_accessor) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_accessor (wd : Nat) (src : Source m p fuel a)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+5 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 333 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wAccessor (wd != 0) a) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_accessor) (f := 333)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩

end GlTF.C.Proofs.Convert.Record.Accessor
