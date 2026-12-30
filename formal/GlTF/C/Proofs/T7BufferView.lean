import GlTF.C.Proofs.T7WriterKeys

/-! Buffer views (332), including unsigned lengths, the zero-stride
    exception to serialize_defaults, and the optional target. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace View

def strideE := intE IntTy.u32 (get 40)
def strideTest := Expr.bin .gt (some IntTy.u32) strideE (.cast IntTy.u32 zero)

structure Source (orig : Mem) (p : Val) (fuel : Nat) (v : Write.WBufferView) : Prop where
  name : StringAt orig p (get 0) v.name
  buffer : Load orig p (load32 16) (.int IntTy.i32 (wrap32 v.core.buffer))
  length : Load orig p (load64 32) (.int IntTy.u64 v.core.byteLength.toNat)
  offset : Load orig p (load64 24) (.int IntTy.u64 v.core.byteOffset.toNat)
  stride : Load orig p strideE (.int IntTy.u32 v.core.byteStride.toNat)
  target : Load orig p (load32 44) (.int IntTy.i32 (wrap32 v.core.target))
  ext : ExtAt orig p fuel (get 56) v.ext

variable {m : Mem} {b depth wd fuel : Nat} {p : Val} {v : Write.WBufferView}

theorem strideTail {c : Ctx} {fs : Fields} {u : UInt32} {r : Stmt} {w : Value}
    (room : c.depth < 65536) (keys : Keys c.orig)
    (src : Load c.orig c.p strideE (.int IntTy.u32 u.toNat))
    (ne : str "byteStride" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "byteStride" (if u = 0 then none else some (.int u.toNat)))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d strideTest (intStmt c.dst 4828 strideE)) r) w := by
  have test : Load c.orig c.p strideTest (boolVal (decide (u.toNat > 0))) := by
    intro n l rd hp
    exact EvE.bin (src rd hp) (EvE.cast (EvE.const _) rfl)
      (evalBin_gt_u32 _ 0 u.toNat_lt (by decide))
  refine conditional (val := some (.int u.toNat)) (k := "byteStride") test (truthy_boolVal _) ?_ ?_
  · intro _
    refine intStep room keys.stride src ?_ ne len
    rfl
  · have eq : (decide (u.toNat > 0)) = true ↔ u ≠ 0 := by
      rw [decide_eq_true_eq,Ne,← UInt32.toNat_inj]
      exact Nat.pos_iff_ne_zero
    simpa only [eq,ite_not] using tail

theorem run (src : Source m p fuel v) (keys : Keys m) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_buffer_view.body (Write.wBufferView (wd != 0) v) := by
  let c : Ctx := {orig := m, p, b, depth, wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (i32Step cap keys.buffer src.buffer (by recordKeys) (by recordSize)) ?_
  refine thenStep (u64Step cap keys.length src.length (by recordKeys) (by recordSize)) ?_
  refine thenStep (offsetStep cap keys.offset src.offset (by recordKeys) (by recordSize)) ?_
  refine strideTail cap keys src.stride (by recordKeys) (by recordSize) ?_
  refine thenStep (iDefaultStep cap keys.target src.target (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_view {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 332 args (Write.wBufferView (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_buffer_view) st cell ev rfl rfl (run src (Keys.ofLiterals lit) st room cell wd)

theorem callFunc_buffer_view (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 332 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wBufferView (wd != 0) v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src (Keys.ofLiterals lit) st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_buffer_view) (f := 332)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩

end View
end GlTF.C.Proofs.Convert.Record
