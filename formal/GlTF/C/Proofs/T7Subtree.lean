import GlTF.C.Proofs.T7Nested

/-! A mutable JSON object can be the root on the stack or a child on the
    heap. In the latter case the reference memory excludes the child and
    its descendants, while protecting the rest of the enclosing object. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
variable {orig m n out : Mem} {b t depth i kb ko d : Nat} {w : Value} {ids cs : List Nat}
  {es : Entries} {lc : Locals} {key : Bytes} {args : List Expr} {ok : Bool}

structure Part (orig m : Mem) (depth b : Nat) (es : Entries) : Prop where
  stack : StackPrefix m depth
  base : stackBlockBase ≤ b ∨ orig b = none
  tree : ∃ ids, Tree orig m b (.object es) ids
  frame : Preserved orig m b b

def PartDone (orig m : Mem) (depth b : Nat) (es : Entries) (ok : Bool) :=
  if ok then Part orig m depth b es else Failed orig m b b

theorem Part.live (h : Part orig m depth b es) : (m b).isSome := by
  obtain ⟨_,tree⟩ := h.tree
  exact tree.live

theorem Part.reads (h : Part orig m depth b es) : Reads orig m :=
  fun x low live =>
    have ne : x ≠ b := by
      rcases h.base with high|empty
      · omega
      · intro e; simp [e,empty] at live
    h.frame x live ne ne (lowMeta low)

theorem Part.fail (h : Part orig m depth b es) : Failed orig m b b := by
  obtain ⟨_,tree⟩ := h.tree
  exact ⟨tree.dispose,h.frame⟩

theorem Part.allocate (h : Part orig m depth b es) (room : depth < 65536) (blk : Block) :
    let t := stackSlot depth
    orig t = none ∧ b ≠ t ∧ Part orig (m.upd t blk) (depth+1) b es := by
  intro t
  have fresh : m t = none := h.stack.free _ (Nat.le_refl _) room
  have bt : b ≠ t := by intro e; have := h.live; simp [e,fresh] at this
  have empty : orig t = none := by
    cases eq : orig t with
    | none => rfl
    | some v =>
      have := h.frame _ (by simp [eq]) bt.symm bt.symm (Nat.ne_of_lt (stackSlot_bounds room).2.2)
      rw [fresh,eq] at this; contradiction
  obtain ⟨ids,tree⟩ := h.tree
  refine ⟨empty,bt,h.stack.push room blk,h.base,⟨ids,
    tree.keep (stackSlot_bounds room).1 bt (fun x _ xt _ _ => by simp [t,xt])⟩,?_⟩
  intro x live xb _ xm
  have xt : x ≠ t := fun e => by simp [e,empty] at live
  exact (show (m.upd t blk) x = m x by simp [xt]).trans (h.frame _ live xb xb xm)

theorem Part.take (h : Part orig m depth b es) (tc : Cell m t) (bt : b ≠ t)
    (empty : orig t = none) (keyOk : Key orig kb ko key)
    (size : 24*(es.length+1) < 18446744073709551616)
    (st : StackPrefix n depth) (keep : Preserved m n t t) (tree : Tree m n t w cs)
    (ev : EvArgs Gen.prog ⟨lc,n,false⟩ args [.ptr b 0,.ptr kb ko,.ptr t 0]) :
    ∃ ok out, ExS Gen.prog ⟨lc,n,false⟩ (.call (some d) 293 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ PartDone orig out depth b (Write.setKey key w es) ok ∧
        (ok = true → ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = m x) := by
  obtain ⟨_,parent⟩ := h.tree
  have pair := Pair.make parent (fun x live xb _ => h.frame x live xb xb)
    h.base tc.1 bt keep tree
  obtain ⟨ok,out,ex,_,post⟩ := pair.take (d := d) st size keyOk ev
  have lift (fr : Preserved orig out b t) : Preserved orig out b b := fun x live xb _ xm =>
    fr x live xb (fun e => by simp [e,empty] at live) xm
  refine ⟨ok,out,ex,?_⟩
  cases ok with
  | false => exact ⟨⟨post.1,lift post.2⟩,by simp⟩
  | true => exact ⟨⟨post.stack,h.base,post.tree,lift post.frame⟩,
      fun _ x live high xb xt xm => (post.above x high xb xt xm).trans (keep _ live xt xt xm)⟩

theorem PartDone.restore {large : Nat} (st : StackPrefix m depth) (le : depth ≤ large)
    (live : (m b).isSome) (pre : Preserved orig m b b) (post : PartDone orig n large b es ok) :
    PartDone orig (restoreStack m n) depth b es ok := by
  have lift (fr : Preserved orig n b b) :
      Preserved orig (restoreStack m n) b b := by
    intro x old xb _ xm
    exact (restore_live (by rw [pre x old xb xb xm]; exact old)).trans (fr _ old xb xb xm)
  -- The caller owns all protected live blocks.
  cases ok with
  | true =>
    change Part _ _ _ _ _ at post
    obtain ⟨xs,tree⟩ := post.tree
    exact ⟨st.restore (fun j hj => post.stack.used _ (Nat.lt_of_lt_of_le hj le)),
      post.base,⟨xs,tree.val.congr (restore_live live)
        (fun x hx => restore_heap (tree.fresh x hx).1),tree.fresh⟩,lift post.frame⟩
  | false =>
    obtain ⟨⟨v,xs,hv,hf⟩,fr⟩ := post
    refine ⟨⟨v,xs,vfree_ValW_frame hv ⟨?_,fun x hx => restore_heap (hf _ hx).1⟩,hf⟩,lift fr⟩
    exact fun blk hm => ⟨blk,(restore_live live).trans hm,rfl,rfl⟩

theorem Part.scalarSet {fid : Nat} {x : Val}
    (h : Part orig m depth b es) (room : depth < 65536)
    (keyOk : Key orig kb ko key) (size : 24*(es.length+1) < 18446744073709551616)
    (init : ScalarInit fid x w)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,x]) :
    let f := if fid = 260 then 300 else if fid = 261 then 301 else 302
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) f args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ PartDone orig out depth b (Write.setKey key w es) ok := by
  intro f
  let t := stackSlot depth
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr kb ko,x]
  let l3 := l.upd 3 (.ptr t 0)
  let fn : Func := ⟨[0,1,2],scalarSetBody fid⟩
  have lookup : Gen.prog f = some fn := by cases init <;> rfl
  obtain ⟨empty,bt,h'⟩ := h.allocate room zeroCell
  have tc : Cell (m.upd t zeroCell) t := Slot h.stack room (by simp [zeroCell])
  have push := h.stack.exec (lc := l) (d := 3) (n := 24) (p := Gen.prog) room (by decide)
  obtain ⟨blk,make,val⟩ := scalar (lc := l3) (i := 3) (e := .var 2) init tc rfl (EvE.var rfl)
  have st : StackPrefix ((m.upd t zeroCell).upd t blk) (depth+1) :=
    stack_upd h'.stack (by simp [t])
  obtain ⟨ok,raw,take,post,_⟩ := h'.take (lc := l3) (d := 4) (args := [.var 0,.var 1,.var 3])
    tc bt empty keyOk size st (fun x _ xt _ _ => by simp [t,xt])
    ⟨val,by simp⟩ (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
  have run : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some (status ok)))
      ⟨l3.upd 4 (status ok),raw,false⟩ :=
    ExS.seq push (ExS.seq make (ExS.seq take (ExS.ret (EvE.var (by simp)))))
  exact ⟨_,_,ExS.callS_dst ev lookup rfl run,PartDone.restore h.stack (by omega) h.live h.frame post⟩


end GlTF.C.Proofs.Convert
