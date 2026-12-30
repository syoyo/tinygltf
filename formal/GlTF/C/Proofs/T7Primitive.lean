import GlTF.C.Proofs.T7Targets
import GlTF.C.Proofs.T7Animation
import GlTF.C.Proofs.T7Bounds

/-! Primitives (349) and meshes (351), including optional attribute
    maps and morph targets and the array of primitives (350). -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {c : Ctx} {t : Nat} {r : Stmt} {w : Value} {fs : Fields}

namespace Primitive
variable {v : Write.WPrimitive}

def ptr (off : Nat) := Expr.load .ptr (get off)
def count (off : Nat) := intE IntTy.u32 (get off)
def positive (off : Nat) := Expr.bin .gt (some IntTy.u32) (count off) countZero

def Present (m : Mem) (p : Val) (off len n : Nat) (R : Val → Prop) :=
  (n = 0 ∧ Load m p (ptr off) .null) ∨
    ∃ a o, Load m p (ptr off) (.ptr a o) ∧ Load m p (count len) (.int IntTy.u32 n) ∧
      n < 4294967296 ∧ R (.ptr a o)

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WPrimitive) : Prop where
  attrs : Present m p 0 8 v.core.attributes.length (fun q => Attributes.Input m q 0 v.core.attributes)
  indices : Load m p (load32 16) (.int IntTy.i32 (wrap32 v.core.indices))
  material : Load m p (load32 12) (.int IntTy.i32 (wrap32 v.core.material))
  mode : Load m p (load32 20) (.int IntTy.i32 (wrap32 v.core.mode))
  targets : Present m p 24 40 v.core.targets.length (fun _ => Targets.Input m p 0 v.core.targets)
  ext : ExtAt m p fuel (get 48) v.ext

def attrs (c : Ctx) := Stmt.ite (.land (ptr 0) (positive 8))
  (.seq (.callS (some c.d) 347 [ptr 0,count 8,.var 4]) (guarded c.d (take c.dst 5264))) .skip
def targets (c : Ctx) := Stmt.ite (.land (.land (.var c.d) (ptr 24)) (positive 40))
  (.seq (.callS (some c.d) 348 [.var 0,.var 4]) (guarded c.d (take c.dst 5256))) .skip

theorem test {n off : Nat} (src : Load c.orig c.p (count off) (.int IntTy.u32 n))
    (small : n < 4294967296) : Load c.orig c.p (positive off) (boolVal (decide (n > 0))) := by
  intro m l rd hp
  exact EvE.bin (src rd hp) (.cast (.const _) rfl) (evalBin_gt_u32 n 0 small (by decide))

theorem attrAction (slot : c.tmp = some t) (src : Source c.orig c.p fuel v)
    (lit : c.orig 4096 = some Gen.literals) (room : c.depth < 65536)
    (vars : Vars c l) (flag : l c.d = some (status true))
    (h : Obj c.orig m c.depth c.b []) (tmp : Temp c m) :
    Action c m l (attrs c) (emitted (add [] "attributes"
      (if v.core.attributes = [] then none else some (Write.wAttrs v.core.attributes)))) := by
  have skip (nil : v.core.attributes.length = 0)
      (ev : EvE Gen.prog ⟨l,m,false⟩ (.land (ptr 0) (positive 8)) (boolVal false)) :
      Action c m l (attrs c) (emitted (add [] "attributes"
        (if v.core.attributes = [] then none else some (Write.wAttrs v.core.attributes)))) := by
    rw [ite_eq_left (List.eq_nil_of_length_eq_zero nil)]
    refine ⟨true,m,?_,h,fun _ => tmp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) ev rfl ExS.skip
  rcases src.attrs with ⟨nil,hp⟩ | ⟨a,o,hp,num,small,items⟩
  · exact skip nil (.land_false (hp h.reads vars.input) rfl)
  have cmp := test (c := c) num small h.reads vars.input
  have ev := EvE.land_true (hp h.reads vars.input) rfl cmp (truthy_boolVal _)
  by_cases nz : v.core.attributes.length > 0
  · rw [decide_eq_true nz] at ev
    have ky : key c.orig 5264 "attributes" := by apply keyOf lit <;> first | rfl | decide
    have make (tc : Cell m t) : Called m c.depth t l c.d 347 [ptr 0,count 8,.var 4]
        (Write.wAttrs v.core.attributes) :=
      Attributes.call_attrs items h.reads small h.stack room tc
        (.cons (hp h.reads vars.input) (.cons (num h.reads vars.input)
          (.cons (.var (vars.tmp _ slot).2) .nil)))
    obtain ⟨_,_,out,z,run,put,post⟩ := producedPair (fs := []) slot ky (by decide) (by decide)
      make vars h tmp
    rw [ite_eq_right (List.ne_nil_of_length_pos nz)]
    exact ⟨z,out,ExS.ite (bc := true) ev rfl (ExS.seq run put),post⟩
  · rw [decide_eq_false nz] at ev
    exact skip (by omega) ev

theorem targetTail (slot : c.tmp = some t) (src : Source c.orig c.p fuel v)
    (lit : c.orig 4096 = some Gen.literals) (room : c.depth+1 < 65536)
    (ne : str "targets" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "targets" (Write.oList Write.wAttrs v.core.targets))) r w) :
    Tail c (emitted fs) (.seq (targets c) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have skip (nil : v.core.targets.length = 0)
        (ev : EvE Gen.prog ⟨l,m,false⟩ (.land (.land (.var c.d) (ptr 24)) (positive 40))
          (boolVal false)) :
        Action c m l (targets c) (emitted (add fs "targets" (Write.oList Write.wAttrs v.core.targets))) := by
      refine ⟨true,m,?_,?_⟩
      · rw [skipFlag flag]
        exact ExS.ite (bc := false) ev rfl ExS.skip
      · simpa [add,emitted,Write.oList,List.eq_nil_of_length_eq_zero nil] using state
    rcases src.targets with ⟨nil,hp⟩ | ⟨a,o,hp,num,small,items⟩
    · exact skip nil (.land_false (.land_true (.var flag) rfl (hp h.reads vars.input) rfl) rfl)
    have cmp := test (c := c) num small h.reads vars.input
    have ev := EvE.land_true (.land_true (.var flag) rfl (hp h.reads vars.input) rfl)
      rfl cmp (truthy_boolVal _)
    by_cases nz : v.core.targets.length > 0
    · rw [decide_eq_true nz] at ev
      have ky : key c.orig 5256 "targets" := by apply keyOf lit <;> first | rfl | decide
      have make (tc : Cell m t) : Called m c.depth t l c.d 348 [.var 0,.var 4]
          (.array (v.core.targets.map Write.wAttrs)) :=
        Targets.call_targets items num h.reads small h.stack room tc
          (.cons (.var vars.input) (.cons (.var (vars.tmp _ slot).2) .nil))
      obtain ⟨_,_,out,z,run,put,post⟩ := producedPair slot ky ne len make vars h (state.2 rfl)
      rw [Write.oList,ite_eq_right (List.ne_nil_of_length_pos nz)]
      exact ⟨z,out,ExS.ite (bc := true) ev rfl (ExS.seq run put),post⟩
    · rw [decide_eq_false nz] at ev
      exact skip (by omega) ev

theorem beginAttrs {s : Stmt} {xs : Entries}
    (vars : Vars c l) (act : Action c m (l.upd c.d (status true)) s xs)
    (tail : Tail c xs r w) :
    End c m l (.seq (.set c.d (.const (status true))) (.seq s r)) w := by
  obtain ⟨_,_,_,ex,post⟩ := cont (vars.next true) act tail
  exact ⟨_,_,_,ExS.seq (ExS.set (.const _)) ex,post⟩

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_primitive.body (Write.wPrimitive (wd != 0) v) := by
  refine openSlot st (by omega) cell ?_
  intro n j c vars h tmp
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have ki : key m 4479 "indices" := by apply keyOf lit <;> first | rfl | decide
  have km : key m 5428 "material" := by apply keyOf lit <;> first | rfl | decide
  have mode : key m 5448 "mode" := by apply keyOf lit <;> first | rfl | decide
  have act := attrAction (t := stackSlot depth) rfl src lit cap (vars.next true) (by simp) h tmp
  refine beginAttrs vars act ?_
  refine indexTail cap ki src.indices (by recordKeys) (by recordSize) ?_
  refine indexTail cap km src.material (by recordKeys) (by recordSize) ?_
  refine thenStep (intDefault 4 cap mode src.mode (by recordKeys) (by recordSize)) ?_
  refine targetTail (t := stackSlot depth) rfl src lit (by omega) (by recordKeys) (by recordSize) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room' (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_primitive (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 349 args (Write.wPrimitive (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_primitive) st cell ev rfl rfl (run src lit st room cell wd)

end Primitive
end GlTF.C.Proofs.Convert.Record
