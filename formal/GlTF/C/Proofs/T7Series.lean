import GlTF.C.Proofs.T7RecordLoop
import GlTF.C.Proofs.T7WriterKeys

/-! Two scratch cells for a list of records, with no member for an empty list. -/
namespace GlTF.C.Proofs.Convert.Record.Series
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def unused := Expr.lor (.un .lnot IntTy.i32 (.var 1)) (.bin .eq (some IntTy.u32) (.var 2) countZero)
def code (fid stride ko : Nat) : Func :=
  ⟨[0,1,2,3],.seq (.seq (.ext (.stack 24) (some 4) []) (.ext (.stack 24) (some 5) []))
    (.seq (.ite unused (ret true) .skip)
      (.seq (.call none 263 [.var 4])
        (.seq (.seq (.set 6 countZero) (loop fid stride))
          (.seq (.call (some 7) 293 [.var 0,keyE ko,.var 4]) (.ret (some (.var 7)))))))⟩

theorem primitives_code : Gen.prog 350 = some (code 349 120 5459) := rfl
theorem channels_code : Gen.prog 356 = some (code 354 176 5814) := rfl
theorem samplers_code : Gen.prog 357 = some (code 355 96 1269) := rfl

def Input (m : Mem) (p : Val) (ptr count : Expr) (stride : Nat)
    (R : Val → Value → Prop) (vs : List Value) :=
  ∃ q, Load m p ptr q ∧ Load m p count (.int IntTy.u32 vs.length) ∧ vs.length < 4294967296 ∧
    ((vs = [] ∧ q = .null) ∨ (∃ a o, q = .ptr a o ∧ Elements R m q stride 0 vs))

theorem seriesStep {c : Ctx} {k : String} {fs : Fields} {pe le : Expr}
    {fid stride ko id : Nat} {R : Val → Value → Prop} {α : Type} {vs : List α} {f : α → Value}
    (translated : Gen.prog id = some (code fid stride ko))
    (room : c.depth+1 < 65536) (ky : key c.orig ko k)
    (src : Input c.orig c.p pe le stride R (vs.map f))
    (writer : Writer R c.orig fid c.wd (c.depth+2))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) id [.var c.dst,pe,le,.var 1])
      (emitted (add fs k (Write.oList f vs))) := by
  apply basic ne len
  intro ref m l rd vars h size
  obtain ⟨q,ptr,count,small,rep⟩ := src
  let xs := vs.map f
  let t := stackSlot c.depth
  let u := stackSlot (c.depth+1)
  let m1 := m.upd t zeroCell
  let m2 := m1.upd u zeroCell
  let inputs := [Val.ptr c.b 0,q,.int IntTy.u32 xs.length,.int IntTy.i32 c.wd]
  let lc := frameLocals [0,1,2,3] inputs
  let l4 := lc.upd 4 (.ptr t 0)
  let l5 := l4.upd 5 (.ptr u 0)
  have cap : c.depth < 65536 := by omega
  have tu : t ≠ u := by simp [t,u,stackSlot]
  have args : EvArgs Gen.prog ⟨l,m,false⟩ [.var c.dst,pe,le,.var 1] inputs :=
    .cons (.var vars.dest) (.cons (ptr (rd.trans h.reads) vars.input)
      (.cons (count (rd.trans h.reads) vars.input) (.cons (.var vars.wd) .nil)))
  obtain ⟨empty,bt,h1⟩ := h.allocate cap zeroCell
  change ref t = none at empty
  change Obj ref m1 (c.depth+1) c.b (emitted fs) at h1
  have st := h1.stack.push room zeroCell
  have tc : Cell m1 t := Slot h.stack cap (by simp [zeroCell])
  have uc : Cell m2 u := Slot h1.stack room (by simp [zeroCell])
  have fresh : m1 u = none := h1.stack.free _ (Nat.le_refl _) room
  have push := ExS.seq (h.stack.exec (p := Gen.prog) (lc := lc) (d := 4) (n := 24) cap (by decide))
    (h1.stack.exec (p := Gen.prog) (lc := l4) (d := 5) (n := 24) room (by decide))
  have skipEmpty (guard : EvE Gen.prog ⟨l5,m2,false⟩ unused (boolVal true)) (eq : vs = []) :
      ∃ z n, ExS Gen.prog ⟨l,m,false⟩ (.callS (some c.d) id [.var c.dst,pe,le,.var 1])
        .normal ⟨l.upd c.d (status z),n,false⟩ ∧
        Done ref n c.depth c.b (put (emitted fs) k (Write.oList f vs)) z := by
    have ex : ExS Gen.prog ⟨lc,m,false⟩ (code fid stride ko).body
        (.ret (some (status true))) ⟨l5,m2,false⟩ :=
      ExS.seq push (ExS.seq_ret (ExS.ite (bc := true) guard rfl (ExS.ret (.const _))))
    obtain ⟨_,_,h2⟩ := h1.allocate room zeroCell
    rw [eq]
    exact ⟨true,_,ExS.callS_dst args translated rfl ex,
      Done.restore (ok := true) h.stack (Nat.le_add_right _ 2) h.live h.frame h2⟩
  rcases rep with ⟨nil,rfl⟩ | ⟨a,o,rfl,items⟩
  · exact skipEmpty (.lor_true (.un (va := .null) (.var rfl) (v := boolVal true) rfl) rfl)
      (by simpa using nil)
  have test : EvE Gen.prog ⟨l5,m2,false⟩ unused (boolVal (decide (xs.length = 0))) :=
    .lor_false (evLnotPtr (EvE.var (v := .ptr a o) rfl)) rfl
      (.bin (.var rfl) (.cast (.const _) rfl) (evalBin_eq_u32 _ _ small (by decide))) (truthy_boolVal _)
  by_cases nil : xs.length = 0
  · rw [decide_eq_true nil] at test
    exact skipEmpty test (by simpa [xs] using nil)
  rw [decide_eq_false nil] at test
  have tc' : Cell m2 t := ⟨tc.1,tc.2.1,zeroCell,by simp [m2,m1,tu],by simp [zeroCell]⟩
  obtain ⟨blk,init,val⟩ := container .arr (lc := l5) (i := 4) tc' rfl
  have cell : Cell (m2.upd t blk) u :=
    ⟨uc.1,uc.2.1,zeroCell,by simp [m2,Ne.symm tu],by simp [zeroCell]⟩
  have tree : Tree m1 (m2.upd t blk) t (.array []) [] := ⟨val,by simp⟩
  have fr : Preserved m1 (m2.upd t blk) t u := by
    intro x _ xt xu _
    simp [m2,xt,xu]
  let l6 := l5.upd 6 (.int IntTy.u32 0)
  have regs : Reg l6 (.ptr a o) xs.length c.wd t u 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨last,out,r,ex,keep,post⟩ := run items writer (rd.trans h1.reads) tc.1 tu
    (stack_upd (m := m2) (b := t) st (by simp [m2,m1,tu])) cell tree fr regs small rfl (by simp [xs])
  have frame : Preserved m1 out t t := fun x live xt _ xm =>
    keep x live xt (fun e => by simp [e,fresh] at live) xm
  have nz : vs ≠ [] := by simpa [xs] using nil
  simp only [Write.oList,ite_eq_right nz]
  rcases post with ⟨rfl,⟨owned,arr⟩,stack,par,tmp⟩ | rfl
  · obtain ⟨ys,obj⟩ := h1.tree
    have pair := Pair.make obj (fun x live xb _ => h1.frame x live xb xb) (.inl h1.high)
      tc.1 bt frame arr
    obtain ⟨z,n,take,_,res⟩ := pair.take (lc := last) (d := 7) (args := [.var 0,keyE ko,.var 4])
      stack (by omega) (keyNow ky rd) (.cons (.var par) (.cons (.const _) (.cons (.var tmp) .nil)))
    have finish : ExS Gen.prog ⟨lc,m,false⟩ (code fid stride ko).body
        (.ret (some (status z))) ⟨last.upd 7 (status z),n,false⟩ :=
      ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
        (ExS.seq init (ExS.seq (ExS.seq (ExS.set (.cast (.const _) rfl)) ex)
          (ExS.seq take (ExS.ret (.var (by simp)))))))
    refine ⟨z,_,ExS.callS_dst args translated rfl finish,
      Done.restore (large := c.depth+2) (ok := z) h.stack (by omega) h.live h.frame ?_⟩
    have lift {n : Mem} (f : Preserved ref n c.b t) : Preserved ref n c.b c.b :=
      fun x live xb _ xm => f x live xb (fun eq => by simp [eq,empty] at live) xm
    cases z with
    | false => exact ⟨res.1,lift res.2⟩
    | true =>
      change Joined _ _ _ _ _ _ _ at res
      exact ⟨res.stack,h.high,res.tree,lift res.frame⟩
  · have finish : ExS Gen.prog ⟨lc,m,false⟩ (code fid stride ko).body
        (.ret (some (status false))) ⟨last,out,false⟩ :=
      ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
        (ExS.seq init (ExS.seq_ret (ExS.seq (ExS.set (.cast (.const _) rfl)) ex))))
    obtain ⟨_,obj⟩ := h1.tree
    have bad : Failed ref out c.b c.b := ⟨(obj.keep tc.1 bt frame).dispose, fun x live xb _ xm =>
      (frame x (by rw [h1.frame x live xb xb xm]; exact live)
        (fun eq => by simp [eq,empty] at live) (fun eq => by simp [eq,empty] at live) xm).trans
        (h1.frame x live xb xb xm)⟩
    exact ⟨false,_,ExS.callS_dst args translated rfl finish,
      Done.restore (ok := false) h.stack (Nat.le_refl _) h.live h.frame bad⟩

end GlTF.C.Proofs.Convert.Record.Series
