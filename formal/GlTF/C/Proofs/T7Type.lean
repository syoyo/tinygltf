import GlTF.C.Proofs.T7WriterKeys

/-! Accessor type dispatch (337) and its NUL-terminated string setter. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace TypeName
def table : List (Int32 × Nat) :=
  [(AT.scalar,4421),(AT.vec2,4428),(AT.vec3,4433),(AT.vec4,4438),
   (AT.mat2,4443),(AT.mat3,4448),(AT.mat4,4453)]

def lookup (t : Int32) : List (Int32 × Nat) → Nat
  | [] => 5375
  | (a,o)::xs => if t = a then o else lookup t xs

def dispatch : List (Int32 × Nat) → Stmt
  | [] => .ret (some (keyE 5375))
  | (a,o)::xs => .ite (.bin .eq (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 (wrap32 a))))
      (.ret (some (keyE o))) (dispatch xs)

theorem run (t : Int32) (m : Mem) (xs : List (Int32 × Nat)) :
    let s : State := ⟨frameLocals [0] [.int IntTy.i32 (wrap32 t)],m,true⟩
    ExS Gen.prog s (dispatch xs) (.ret (some (.ptr 4096 (lookup t xs)))) s := by
  intro s
  induction xs with
  | nil => exact ExS.ret (EvE.const _)
  | cons x xs ih =>
    obtain ⟨a,o⟩ := x
    have cmp := evalBin_eq_i32_gen _ _ (w32 t) (w32 a)
    simp only [toInt_i32_wrap32',Int32.toInt_inj] at cmp
    simp only [lookup,dispatch]
    split
    · next h =>
      rw [decide_eq_true h] at cmp
      exact ExS.ite (bc := true) (EvE.bin (EvE.var rfl) (EvE.const _) cmp) rfl (ExS.ret (EvE.const _))
    · next h =>
      rw [decide_eq_false h] at cmp
      exact ExS.ite (bc := false) (EvE.bin (EvE.var rfl) (EvE.const _) cmp) rfl ih

theorem literal (t : Int32) :
    (Gen.literals.drop (lookup t table)).take ((Write.typeName t).length+1) = Write.typeName t ++ [0] ∧
    0 ∉ Write.typeName t ∧ (Write.typeName t).length+1 < 18446744073709551616 := by
  simp only [table,lookup,Write.typeName]
  repeat' first | split | exact ⟨rfl,by decide,by decide⟩

theorem step {c : Ctx} {fs : Fields} {t : Int32}
    (room : c.depth < 65536) (keys : Keys c.orig) (lit : c.orig 4096 = some Gen.literals)
    (src : Load c.orig c.p (load32 48) (.int IntTy.i32 (wrap32 t)))
    (ne : str "type" ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) 304 [.var c.dst,keyE 4561,.call 337 [load32 48]])
      (emitted (add fs "type" (some (.string (Write.typeName t))))) := by
  apply basic ne len
  intro ref m l rd vars h size
  let o := lookup t table
  let bs := Write.typeName t
  let lc := frameLocals [0,1,2] [.ptr c.b 0,.ptr 4096 4561,.ptr 4096 o]
  let l3 := lc.upd 3 (.int IntTy.u64 0)
  let l4 := l3.upd 3 (.int IntTy.u64 bs.length)
  have ty : EvE Gen.prog ⟨l,m,false⟩ (.call 337 [load32 48]) (.ptr 4096 o) :=
    EvE.call (fn := Gen.tg3__accessor_type_to_string)
      (.cons (src (rd.trans h.reads) vars.input) .nil) rfl rfl (run t m table)
  obtain ⟨bytes,nz,small⟩ := literal t
  have stored := (rd 4096 (by decide) (by simp [lit])).trans lit
  have rep : KeyAt ref (.ptr 4096 o) bs := ⟨_,_,_,rfl,stored,bytes,nz⟩
  have rep' : KeyAt m (.ptr 4096 o) bs :=
    ⟨_,_,_,rfl,(h.reads 4096 (by decide) (by simp [stored])).trans stored,bytes,nz⟩
  have slice := (terminatedSlice (lc := l3) (i := 2) rep (by decide) small rfl).1
  have slen := (terminatedSlice (lc := l3) (i := 2) rep' (by decide) small rfl).2
  obtain ⟨ok,out,ex,done⟩ := h.stringSet (lc := l4) (d := 4) (args := [.var 0,.var 1,.var 2,.var 3])
    room (keyNow keys.type rd) (by omega) slice
    (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))
  exact ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__json_set_string)
    (.cons (.var vars.dest) (.cons (.const _) (.cons ty .nil))) rfl rfl
    (ExS.seq (ExS.set (v := .int IntTy.u64 0) (EvE.cast (EvE.const _) rfl))
      (ExS.seq (ExS.ite (bc := true) (EvE.var (v := .ptr 4096 o) rfl) rfl (ExS.set slen))
        (ExS.seq ex (ExS.ret (EvE.var (by simp)))))),
    Done.restore h.stack (Nat.le_refl _) h.live h.frame done⟩

end TypeName
end GlTF.C.Proofs.Convert.Record
