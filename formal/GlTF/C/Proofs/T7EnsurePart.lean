import GlTF.C.Proofs.T7Focus
import GlTF.WriteObj

/-! Ensure an object member, retaining the full parent on either path. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

variable {orig m n out : Mem} {b t depth i kb ko d vp : Nat} {w : Value} {ids cs : List Nat}
  {es inner : Entries} {lc : Locals} {key : Bytes} {args : List Expr} {ok : Bool}

theorem setAgain (key : Bytes) (w v : Value) (es : Entries) :
    Write.setKey key w (Write.setKey key v es) = Write.setKey key w es := by
  induction es with
  | nil => simp [Write.setKey]
  | cons e es ih =>
    by_cases eq : e.1 = key <;> simp [Write.setKey,eq,ih]

theorem setExisting (h : get? (.object es) key = some w) :
    Write.setKey key w es = es := by
  induction es with
  | nil => simp [get?] at h
  | cons e es ih =>
    obtain ⟨k,v⟩ := e
    by_cases eq : k = key
    · subst k; simp [get?] at h; simp [Write.setKey,h]
    · simp [get?,eq] at h; simp [Write.setKey,eq,ih (by simpa [get?] using h)]

theorem Key.transfer (h : Key orig kb ko key) (rd : Reads orig m) :
    Key m kb ko key := ⟨h.now rd,h.low,h.size,h.ne⟩

theorem Focus.value (h : Focus orig m b vp es key w) : ∃ xs, ValAt m vp 0 w xs := by
  obtain ⟨xs,v,_⟩ := h.child
  exact ⟨xs,v⟩

theorem Part.hit (h : Part orig m depth b es) (name : Key orig kb ko key)
    (found : get? (.object es) key = some (.object inner))
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko]) :
    ∃ vp, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 307 args) .normal
      ⟨lc.upd d (.ptr vp 0),m,false⟩ ∧ Focus orig m b vp es key (.object inner) := by
  let l := frameLocals [0,1] [.ptr b 0,.ptr kb ko]
  obtain ⟨vp,lookup,focus⟩ := h.locate (d := 2) (lc := l) (args := [.var 0,.var 1]) name found
    (.cons (.var rfl) (.cons (.var rfl) .nil))
  let l2 := l.upd 2 (.ptr vp 0)
  have hv : l2 2 = some (.ptr vp 0) := by simp [l2]
  have cmp := ContainerKind.obj.test focus.value.choose_spec hv
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_object.body
      (.ret (some (.ptr vp 0))) ⟨l2,m,false⟩ :=
    ExS.seq lookup (ExS.seq_ret (ExS.ite (bc := true) (.var hv) rfl
      (ExS.seq (ExS.ite (bc := false) cmp rfl ExS.skip) (ExS.ret (.var hv)))))
  have eq : restoreStack m m = m := funext fun _ => restore_frame rfl
  have call := ExS.callS_dst (fn := Gen.tg3__json_ensure_object) (f := 307) (d := d) ev rfl rfl body
  exact ⟨vp,by simpa [eq] using call,focus⟩

def ensureMember (es : Entries) (key : Bytes) (inner : Entries) :=
  Write.setKey key (.object inner) es

theorem Part.ensure (h : Part orig m depth b es) (room : depth < 65536)
    (size : 24*(es.length+1) < 18446744073709551616) (keyOk : Key orig kb ko key)
    (input : get? (.object es) key = some (.object inner) ∨
      (get? (.object es) key = none ∧ inner = []))
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko]) :
    ∃ r out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 307 args) .normal ⟨lc.upd d r,out,false⟩ ∧
      ((r = .null ∧ Failed orig out b b) ∨ ∃ vp, r = .ptr vp 0 ∧
        Part orig out depth b (ensureMember es key inner) ∧
        Focus orig out b vp (ensureMember es key inner) key (.object inner) ∧
        ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ allocMetaBlockId → out x = m x) := by
  rcases input with found | ⟨absent,rfl⟩
  · unfold ensureMember
    rw [setExisting found]
    obtain ⟨vp,run,focus⟩ := h.hit (d := d) keyOk found ev
    exact ⟨_,_,run,.inr ⟨vp,rfl,h,focus,fun _ _ _ _ _ => rfl⟩⟩
  let t := stackSlot depth
  let l := frameLocals [0,1] [.ptr b 0,.ptr kb ko]
  obtain ⟨_,par⟩ := h.tree
  have rep : OptChildren (fun _ => True) m (.ptr b 0) (some (.object es)) :=
    ⟨_,_,_,rfl,par.val,by simp⟩
  obtain ⟨r,get,p⟩ := get_mut_call (lc := l) (d := 2) rep (keyOk.now h.reads) keyOk.ne
    (by have := keyOk.size; omega) (.var 0) (.var 1) (EvE.var rfl) (EvE.var rfl)
  rw [absent] at p
  change r = .null at p
  subst r
  let l2 := l.upd 2 .null
  let l4 := l2.upd 4 (.ptr t 0)
  have skip : ExS Gen.prog ⟨l2,m,false⟩ (.ite (.var 2) (.seq
      (.ite (ContainerKind.obj.wrong 2) (.ret (some (.const .null))) .skip)
      (.ret (some (.var 2)))) .skip) .normal ⟨l2,m,false⟩ :=
    ExS.ite (bc := false) (EvE.var (v := .null) rfl) rfl ExS.skip
  obtain ⟨empty,bt,z⟩ := h.allocate room zeroCell
  have push := h.stack.exec (lc := l2) (d := 4) (n := 24) (p := Gen.prog) room (by decide)
  have tc : Cell (m.upd t zeroCell) t := Slot h.stack room (by simp [zeroCell])
  obtain ⟨blk,make,hv⟩ := container (lc := l4) (i := 4) .obj tc rfl
  have st : StackPrefix ((m.upd t zeroCell).upd t blk) (depth+1) := stack_upd z.stack (by simp [t])
  obtain ⟨ok,raw,take,post,above⟩ := z.take (lc := l4) (d := 3) (args := [.var 0,.var 1,.var 4])
    (w := .object []) tc bt empty keyOk size st (fun x _ xt _ _ => by simp [t,xt]) ⟨hv,by simp⟩
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
  let l3 := l4.upd 3 (status ok)
  have h3 : l3 3 = some (status ok) := rfl
  have restored := PartDone.restore h.stack (by omega) h.live h.frame post
  cases ok with
  | false =>
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_object.body
        (.ret (some .null)) ⟨l3,raw,false⟩ :=
      ExS.seq get (ExS.seq skip (ExS.seq_ret (ExS.seq push (ExS.seq make
        (ExS.seq take (ExS.ite (bc := true) (vc := boolVal true)
          (EvE.un (EvE.var h3) rfl) rfl (ExS.ret (EvE.const _))))))))
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_object) ev rfl rfl run,.inl ⟨rfl,restored⟩⟩
  | true =>
    change Part _ _ _ _ _ at post
    obtain ⟨vp,look,place⟩ := post.locate (lc := l3) (d := 2) (args := [.var 0,.var 1])
      keyOk (Write.get?_setKey_same key (.object []) es) (.cons (.var rfl) (.cons (.var rfl) .nil))
    let last := l3.upd 2 (.ptr vp 0)
    have hp : last 2 = some (.ptr vp 0) := rfl
    have cmp := ContainerKind.obj.test place.value.choose_spec hp
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_object.body
        (.ret (some (.ptr vp 0))) ⟨last,raw,false⟩ :=
      ExS.seq get (ExS.seq skip (ExS.seq
        (ExS.seq push (ExS.seq make (ExS.seq take (ExS.ite (bc := false) (vc := boolVal false)
          (EvE.un (EvE.var h3) rfl) rfl ExS.skip))))
        (ExS.seq look (ExS.seq (ExS.ite (bc := false)
          (EvE.lor_false (evLnotPtr (EvE.var hp)) rfl cmp rfl) rfl ExS.skip)
          (ExS.ret (EvE.var hp))))))
    refine ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_object) ev rfl rfl run,
      .inr ⟨vp,rfl,restored,place.move (fun x band => band.elim (fun e => by subst x; exact restore_live h.live) restore_heap),?_⟩⟩
    intro x live high xb xm
    have xt : x ≠ stackSlot depth := by
      intro e
      rw [e,h.stack.free _ (Nat.le_refl _) room] at live
      contradiction
    exact (restore_live live).trans ((above rfl x (by simp [xt,live]) high xb xt xm).trans (by simp [xt]))

end GlTF.C.Proofs.Convert
