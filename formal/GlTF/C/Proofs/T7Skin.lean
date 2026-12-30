import GlTF.C.Proofs.T7Child
import GlTF.C.Proofs.T7Resources
import GlTF.C.Proofs.T7Numbers

/-! Skins and the required array of joint indices (353, 370). -/
namespace GlTF.C.Proofs.Convert.Record.Skin
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {v : Write.WSkin}

def data := Expr.load .ptr (get 24)
def count := intE IntTy.u32 (get 32)

def Joints (m : Mem) (p : Val) (xs : List Int32) :=
  (xs = [] ∧ Load m p data .null) ∨
  ∃ sb off blk, Load m p data (.ptr sb off) ∧ Load m p count (.int IntTy.u32 xs.length) ∧
    xs.length < 4294967296 ∧ sb < stackBlockBase ∧ m sb = some blk ∧
    ∀ j y, (xs.map Write.i32)[j]? = some y → NumberKind.int.Field blk off j y

theorem joints {orig : Mem} {xs : List Int32} (src : Joints orig p xs) (rd : Reads orig m)
    (st : StackPrefix m depth) (room : depth < 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_joints.body (.array (xs.map Write.i32)) := by
  let lc := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have hp : lc 0 = some p := rfl
  rcases src with ⟨rfl,ptr⟩ | ⟨sb,off,buf,ptr,n,small,low,src,fields⟩
  · obtain ⟨_,init,val⟩ := container .arr (lc := lc) (i := 2) cell rfl
    refine ⟨_,_,true,ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
      (.un (ptr rd hp) rfl) rfl (ExS.seq init (ExS.ret (.const _)))),?_,[],val,by simp⟩
    intro x _ xb _ _
    simp [xb]
  have len := n rd hp
  rw [← List.length_map (f := Write.i32) (as := xs)] at len small
  obtain ⟨high,bm,blk,hb,space⟩ := cell
  have ev : EvArgs Gen.prog ⟨lc,m,false⟩ [data,count,.var 2]
      [.ptr sb off,.int IntTy.u32 (xs.map Write.i32).length,.ptr b 0] :=
    .cons (ptr rd hp) (.cons len (.cons (.var rfl) .nil))
  obtain ⟨out,r,ex,post⟩ := NumberKind.call .int (d := 3) fields st room
    ((rd sb low (by simp [src])).trans src) (lowMeta low) (by omega) small
    hb space (Nat.ne_of_lt bm) ev
  have run : ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_joints.body
      (.ret (some r)) ⟨lc.upd 3 r,out,false⟩ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (ptr rd hp)) rfl ExS.skip)
      (ExS.seq ex (ExS.ret (.var (by simp))))
  rcases post with ⟨rfl,ids,state⟩ | ⟨rfl,fail⟩
  · refine ⟨_,_,true,run,?_,ids,state.val,state.owned⟩
    intro x live xb _ xm
    exact state.frame x xb (fun hx => by rw [(state.owned x hx).2] at live; contradiction) xm
  · exact ⟨_,_,false,run,fun x _ xb _ xm => fail.2 x xb xm,[],fail.1,by simp⟩

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WSkin) : Prop where
  name : StringAt m p (get 0) v.name
  data : Joints m p v.core.joints
  bind : Load m p (load32 16) (.int IntTy.i32 (wrap32 v.core.inverseBindMatrices))
  skeleton : Load m p (load32 20) (.int IntTy.i32 (wrap32 v.core.skeleton))
  ext : ExtAt m p fuel (get 40) v.ext

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_skin.body (Write.wSkin v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have keys := Keys.ofLiterals lit
  have ky : key m 5695 "joints" := by apply keyOf lit <;> first | rfl | decide
  have bind : key m 5666 "inverseBindMatrices" := by apply keyOf lit <;> first | rfl | decide
  have sk : key m 5686 "skeleton" := by apply keyOf lit <;> first | rfl | decide
  have child : Child c 370 (.array (v.core.joints.map Write.i32)) := by
    intro n _ _ _ _ rd stack tmp ev
    exact call (fn := Gen.tg3__serialize_joints) stack tmp ev rfl rfl
      (joints src.data rd stack cap tmp wd)
  refine startSlot st (by omega) cell (strStep (c := c) (fs := []) cap keys.name src.name
    (by decide) (by decide)) ?_
  refine thenChild (t := stackSlot depth) rfl ky (by recordKeys) (by recordSize) child ?_
  refine afterExtras room' keys.ext src.ext (by recordSize) (by recordKeys)
    (by recordKeys) (by recordKeys) ?_
  refine indexTail (by exact cap) bind src.bind (by resourceKeys) (by resourceSize) ?_
  refine indexTail (by exact cap) sk src.skeleton (by resourceKeys) (by resourceSize) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_skin (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 353 args (Write.wSkin v) :=
  call (fn := Gen.tg3__serialize_skin) st cell ev rfl rfl (run src lit st room cell wd)

end GlTF.C.Proofs.Convert.Record.Skin
