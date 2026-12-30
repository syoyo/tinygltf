import GlTF.C.Proofs.T7Edit
import GlTF.C.Proofs.T7Bounds

namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson Record
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
variable {orig m : Mem} {b depth ko no d : Nat} {es exts : Entries} {w : Value}
  {l : Locals} {name k : Bytes} {args : List Expr}

theorem Part.numbers {sb off : Nat} {blk : Block} {ws : List Value}
    (h : Part orig m depth b es) (room : depth+1 < 65536)
    (ky : Key orig 4096 ko k) (size : 24*(es.length+1) < 18446744073709551616)
    (low : sb < stackBlockBase) (hm : orig sb = some blk)
    (fields : ∀ i v, ws[i]? = some v → NumberKind.Field .int blk off i v)
    (small : ws.length < 4294967296) (nz' : ws.length ≠ 0)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [.ptr b 0,.ptr 4096 ko,.ptr sb off,.int IntTy.u32 ws.length]) :
    ∃ ok out, ExS Gen.prog ⟨l,m,false⟩ (.callS (some d) 321 args) .normal
      ⟨l.upd d (status ok),out,false⟩ ∧ PartDone orig out depth b (Write.setKey k (.array ws) es) ok := by
  have cap : depth < 65536 := by omega
  let kind := NumberKind.int
  let t := stackSlot depth
  let mz := m.upd t zeroCell
  let lc := frameLocals [0,1,2,3] [.ptr b 0,.ptr 4096 ko,.ptr sb off,.int IntTy.u32 ws.length]
  let l4 := lc.upd 4 (.ptr t 0)
  obtain ⟨empty,bt,h'⟩ := h.allocate cap zeroCell
  have tc : Cell mz t := Slot h.stack cap (by simp [zeroCell])
  have push := h.stack.exec (p := Gen.prog) (lc := lc) (d := 4) (n := 24) cap (by decide)
  have test : EvE Gen.prog ⟨l4,mz,false⟩
      (.lor (.un .lnot IntTy.i32 (.var 2))
        (.bin .eq (some IntTy.u32) (.var 3) (.cast IntTy.u32 zero))) (boolVal false) := by
    have cmp := evalBin_eq_u32 ws.length 0 small (by decide)
    rw [decide_eq_false nz'] at cmp
    exact EvE.lor_false (evLnotPtr (EvE.var (v := .ptr sb off) rfl)) rfl
      (EvE.bin (EvE.var rfl) (EvE.cast (EvE.const _) rfl) cmp) rfl
  obtain ⟨mid,r,build,post⟩ := NumberKind.call kind (lc := l4) (d := 5)
    (args := [.var 2,.var 3,.var 4]) (sb := sb) (b := t) (o := 0) (blk := zeroCell)
    fields h'.stack room ((h'.reads sb low (by simp [hm])).trans hm)
    (lowMeta low) (by have := tc.1; omega) small (by simp [← show t = stackSlot depth from rfl])
    (by simp [zeroCell]) (Nat.ne_of_lt tc.2.1) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  rcases post with ⟨rfl,ids,state⟩ | ⟨rfl,fail⟩
  · have keep : Preserved mz mid t t := fun x live xt _ xm =>
      state.frame x xt (fun hx => by unfold mz t at live; rw [(state.owned x hx).2] at live; contradiction) xm
    have st := state.stack h'.stack (by change (mz t).isSome; simp [mz])
    obtain ⟨ok,out,take,done,_⟩ := h'.take (lc := l4.upd 5 (.int IntTy.i32 1)) (d := 5)
      (args := [.var 0,.var 1,.var 4]) tc bt empty ky size st keep
      ⟨state.val,state.owned⟩ (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
    exact ⟨ok,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody kind.arrayId⟩) ev (NumberKind.serialize_translated kind) rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) rfl) rfl) rfl ExS.skip)
        (ExS.seq take (ExS.ret (EvE.var (by simp)))))))),
      PartDone.restore h.stack (Nat.le_succ _) h.live h.frame done⟩
  · have keep : Preserved mz mid t t := fun x _ xt _ xm => fail.2 x xt xm
    obtain ⟨_,tree⟩ := h'.tree
    have bad : Failed orig mid b b := ⟨(tree.keep tc.1 bt keep).dispose, fun x live xb _ xm =>
      (fail.2 x (fun e => by rw [e,empty] at live; contradiction) xm).trans (h'.frame x live xb xb xm)⟩
    exact ⟨false,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody kind.arrayId⟩) ev (NumberKind.serialize_translated kind) rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var (v := .int IntTy.i32 0) rfl) rfl) rfl (ExS.ret (EvE.const _))))))),
      PartDone.restore (ok := false) h.stack (Nat.le_refl _) h.live h.frame bad⟩

def setMember (i f : Nat) (args : List Expr) := Stmt.seq (.callS (some i) 308 [.var 0,.var 1])
  (.seq (.ite (.un .lnot IntTy.i32 (.var i)) (.ret (some (.const (status false)))) .skip)
    (.seq (.callS (some (i+1)) f args) (.ret (some (.var (i+1))))))

structure Limits (es exts : Entries) (name : Bytes) : Prop where
  valid : get? (.object es) extKey = some (.object exts) ∨
    (get? (.object es) extKey = none ∧ exts = [])
  root : 24*(es.length+1) < 18446744073709551616
  extsSize : 24*(exts.length+1) < 18446744073709551616
  inner : 24*((members exts name).length+1) < 18446744073709551616

theorem Obj.updateMember {i f : Nat}
    (h : Obj orig m depth b es) (room : depth+1 < 65536)
    (outer : Key orig 4096 4290 extKey) (nk : Key orig 4096 no name)
    (limits : Limits es exts name) (h0 : l 0 = some (.ptr b 0)) (h1 : l 1 = some (.ptr 4096 no))
    (set : ∀ {ref mid vp}, Reads orig ref → Part ref mid depth vp (members exts name) →
      ∃ ok out, ExS Gen.prog ⟨l.upd i (.ptr vp 0),mid,false⟩ (.callS (some (i+1)) f args) .normal
        ⟨(l.upd i (.ptr vp 0)).upd (i+1) (status ok),out,false⟩ ∧
        PartDone ref out depth vp (Write.setKey k w (members exts name)) ok) :
    ∃ ok loc out, ExS Gen.prog ⟨l,m,false⟩ (setMember i f args) (.ret (some (status ok))) ⟨loc,out,false⟩ ∧
      Done orig out depth b (putExt es exts name (Write.setKey k w (members exts name))) ok := by
  have parent : Part orig m depth b es := ⟨h.stack,.inl h.high,h.tree,h.frame⟩
  obtain ⟨r,mid,edit,post⟩ := parent.edit (lc := l) (d := i) (args := [.var 0,.var 1])
    room limits.root limits.extsSize outer nk limits.valid (.cons (.var h0) (.cons (.var h1) .nil))
  rcases post with ⟨rfl,fail⟩|⟨vp,rfl,handle,_⟩
  · exact ⟨false,_,_,ExS.seq edit (ExS.seq_ret (ExS.ite (bc := true)
      (evLnotNull (.var (by simp))) rfl (ExS.ret (.const _)))),fail⟩
  obtain ⟨ref,rd,child,_,close⟩ := handle.get
  obtain ⟨ok,out,run,done⟩ := set rd child
  have post := close done
  have hi : (l.upd i (.ptr vp 0)) i = some (.ptr vp 0) := by simp
  refine ⟨ok,_,_,ExS.seq edit (ExS.seq (ExS.ite (bc := false) (evLnotPtr (.var hi)) rfl ExS.skip)
    (ExS.seq run (ExS.ret (.var (by simp))))),?_⟩
  cases ok with
  | false => exact post
  | true =>
    change Part _ _ _ _ _ at post
    exact ⟨post.stack,h.high,post.tree,post.frame⟩

end GlTF.C.Proofs.Convert
