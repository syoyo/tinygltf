import GlTF.C.Proofs.T7Replace

/-! A call to ensure_ext returns an editable object. Its continuation
    reconstitutes both enclosing objects after mutation or failure. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

variable {orig m : Mem} {b depth kb ko d : Nat} {es exts : Entries}
  {lc : Locals} {name : Bytes} {args : List Expr}

def putExt (es exts : Entries) (name : Bytes) (child : Entries) :=
  Write.setKey extKey (.object (Write.setKey name (.object child) exts)) es

structure Editable (orig m : Mem) (depth b vp : Nat) (es exts : Entries) (name : Bytes) : Prop where
  low : vp < stackBlockBase
  get : ∃ ref, Reads orig ref ∧ Part ref m depth vp (members exts name) ∧
    (∀ x, stackBlockBase ≤ x → x ≠ b → orig x = none → ref x = none) ∧
    ∀ {n : Mem} {fs : Entries} {ok : Bool}, PartDone ref n depth vp fs ok →
      PartDone orig n depth b (putExt es exts name fs) ok

theorem Part.edit (h : Part orig m depth b es) (room : depth+1 < 65536)
    (size : 24*(es.length+1) < 18446744073709551616)
    (size' : 24*(exts.length+1) < 18446744073709551616)
    (outer : Key orig 4096 4290 extKey) (nameOk : Key orig kb ko name)
    (input : get? (.object es) extKey = some (.object exts) ∨
      (get? (.object es) extKey = none ∧ exts = []))
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko]) :
    ∃ r out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 308 args) .normal ⟨lc.upd d r,out,false⟩ ∧
      ((r = .null ∧ Failed orig out b b) ∨ ∃ vp, r = .ptr vp 0 ∧
        Editable orig out depth b vp es exts name ∧
        ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ allocMetaBlockId → out x = m x) := by
  let t := stackSlot depth
  let l := frameLocals [0,1] [.ptr b 0,.ptr kb ko]
  let l4 := l.upd 4 (.ptr t 0)
  have cap : depth < 65536 := by omega
  have bounds := stackSlot_bounds cap
  obtain ⟨_,bt,z⟩ := h.allocate cap zeroCell
  have push := h.stack.exec (lc := l) (d := 4) (n := 24) (p := Gen.prog) cap (by decide)
  obtain ⟨r,mid,first,post⟩ := z.ensure (lc := l4) (d := 2) (args := [.var 0,.const (.ptr 4096 4290)])
    room size outer input (.cons (.var rfl) (.cons (.const _) .nil))
  rcases post with ⟨rfl,fail⟩ | ⟨a,rfl,parent,focus,above⟩
  · have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_ext.body
        (.ret (some .null)) ⟨l4.upd 2 .null,mid,false⟩ :=
      ExS.seq push (ExS.seq first (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (.var rfl))
        rfl (ExS.ret (.const _)))))
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_ext) ev rfl rfl body,
      .inl ⟨rfl,PartDone.restore (large := depth+1) (es := es) (ok := false) h.stack (by omega) h.live h.frame fail⟩⟩
  let l2 := l4.upd 2 (.ptr a 0)
  have h2 : l2 2 = some (.ptr a 0) := rfl
  have skip : ExS Gen.prog ⟨l2,mid,false⟩ (.ite (.un .lnot IntTy.i32 (.var 2))
      (.ret (some (.const .null))) .skip) .normal ⟨l2,mid,false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (.var h2)) rfl ExS.skip
  have par : Part orig (restoreStack m mid) depth b (ensureMember es extKey exts) :=
    PartDone.restore (ok := true) h.stack (by omega) h.live h.frame parent
  have moved : Focus orig (restoreStack m mid) b a (ensureMember es extKey exts) extKey (.object exts) :=
    focus.move (fun x band => band.elim (fun e => by subst x; exact restore_live h.live) restore_heap)
  obtain ⟨ref,rd,child,clear1,plug⟩ := moved.openChild par
  have low := (focus.child.choose_spec.2.1 a (by simp)).1.1
  have atne : a ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le low bounds.1)
  have tmem : mid t = some zeroCell := (above t (by simp [t]) bounds.1 bt.symm
    (Nat.ne_of_lt bounds.2.2)).trans (by simp [t])
  have tc : Cell mid t := ⟨bounds.1,bounds.2.2,_,tmem,by simp [zeroCell]⟩
  have empty : ref t = none := by
    cases e : ref t with
    | none => rfl
    | some _ =>
      have eq := child.frame t (by simp [e]) atne.symm atne.symm (Nat.ne_of_lt bounds.2.2)
      rw [restore_new bounds.1 (h.stack.free _ (by omega) cap),e] at eq; contradiction
  obtain ⟨s,loc,raw,result,lookup,run,post⟩ :=
    (child.expand parent.stack low).prepare (l := l2) tc empty atne size' (nameOk.transfer rd) h2 rfl rfl
  rcases post with ⟨rfl,failed⟩ | ⟨rfl,p2,p1,ready,keep⟩
  · have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_ext.body
        (.ret (some .null)) ⟨loc,raw,false⟩ :=
      ExS.seq push (ExS.seq first (ExS.seq skip (ExS.seq lookup (ExS.seq_ret run))))
    have bad := child.shrink (inner := exts) (ok := false) h.stack low failed
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_ext) ev rfl rfl body,
      .inl ⟨rfl,plug (ok := false) (fs := exts) bad⟩⟩
  obtain ⟨vp,last,place⟩ := ready.hit (d := 2) (lc := loc) (args := [.var 2,.var 1])
    (nameOk.transfer rd) (Write.get?_setKey_same name (.object (members exts name)) exts)
    (.cons (.var p2) (.cons (.var p1) .nil))
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_ext.body
      (.ret (some (.ptr vp 0))) ⟨loc.upd 2 (.ptr vp 0),raw,false⟩ :=
    ExS.seq push (ExS.seq first (ExS.seq skip (ExS.seq lookup (ExS.seq run
      (ExS.seq last (ExS.ret (.var (by simp))))))))
  have inner : Part ref (restoreStack m raw) depth a (updated exts name) :=
    child.shrink (ok := true) h.stack low ready
  obtain ⟨base,sub,part,clear2,close⟩ := (place.move (n := restoreStack m raw)
    (fun x band => restore_heap (band.elim (fun e => by subst x; exact low) id))).openChild inner
  refine ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_ext) ev rfl rfl body,
    .inr ⟨vp,rfl,⟨(place.child.choose_spec.2.1 vp (by simp)).1.1,
      base,rd.trans sub,part,?_,?_⟩,?_⟩⟩
  · intro x high xb empty
    exact clear2 x high (by omega) (clear1 x high xb empty)
  case refine_3 =>
    intro x live high xb nm
    have xt : x ≠ t := by
      intro e
      rw [e,h.stack.free _ (Nat.le_refl _) cap] at live
      contradiction
    have hm : mid x = m x := (above x (by rw [Mem.upd_ne _ _ xt]; exact live) high xb nm).trans (Mem.upd_ne _ _ xt)
    exact (restore_live live).trans ((keep x (by rw [hm]; exact live) high (by omega) xt nm).trans hm)
  intro n fs ok post
  have done := plug (ok := ok) (fs := Write.setKey name (.object fs) (updated exts name))
    (close (ok := ok) (fs := fs) post)
  simpa only [ensureMember,updated,setAgain,putExt] using done

end GlTF.C.Proofs.Convert
