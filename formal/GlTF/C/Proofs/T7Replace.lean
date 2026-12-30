import GlTF.C.Proofs.T7EnsurePart

namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
variable {orig m n raw : Mem} {b t depth i kb ko d vp : Nat} {w : Value}
  {es inner : Entries} {l : Locals} {key : Bytes} {args : List Expr} {ok : Bool}

theorem Part.expand (h : Part orig (restoreStack m n) depth b es)
    (st : StackPrefix n (depth+1)) (low : b < stackBlockBase) : Part orig n (depth+1) b es := by
  obtain ⟨ids,tree⟩ := h.tree
  refine ⟨st,h.base,⟨ids,tree.val.congr (restore_heap low).symm
    (fun _ hx => (restore_heap (tree.fresh _ hx).1).symm),tree.fresh⟩,?_⟩
  intro x live xb _ nm
  have eq := h.frame x live xb xb nm
  by_cases lt : x < stackBlockBase
  · exact (restore_heap lt).symm.trans eq
  cases e : m x with
  | none => simp [restoreStack,lt,e] at eq; simp [← eq] at live
  | some _ => simpa [restoreStack,lt,e] using eq

theorem Part.shrink (h : Part orig (restoreStack m n) depth b es)
    (st : StackPrefix m depth) (low : b < stackBlockBase)
    (post : PartDone orig raw (depth+1) b inner ok) :
    PartDone orig (restoreStack m raw) depth b inner ok := by
  have lift (fr : Preserved orig raw b b) :
      Preserved orig (restoreStack m raw) b b := by
    intro x live xb _ nm
    by_cases lt : x < stackBlockBase
    · exact (restore_heap lt).trans (fr x live xb xb nm)
    cases e : m x with
    | none =>
      have eq := h.frame x live xb xb nm
      rw [restore_new (Nat.le_of_not_lt lt) e] at eq
      simp [← eq] at live
    | some _ => exact (restore_live (by simp [e])).trans (fr x live xb xb nm)
  cases ok with
  | true =>
    change Part _ _ _ _ _ at post
    obtain ⟨xs,tree⟩ := post.tree
    exact ⟨st.restore (fun j hj => post.stack.used _ (by omega)),
      post.base,⟨xs,tree.val.congr (restore_heap low)
        (fun x hx => restore_heap (tree.fresh x hx).1),tree.fresh⟩,lift post.frame⟩
  | false =>
    obtain ⟨⟨v,xs,hv,hf⟩,fr⟩ := post
    refine ⟨⟨v,xs,vfree_ValW_frame hv ⟨?_,fun x hx => restore_heap (hf _ hx).1⟩,hf⟩,lift fr⟩
    exact fun blk hm => ⟨blk,(restore_heap low).trans hm,rfl,rfl⟩

def replaceIfNeeded := Stmt.ite (.lor (.un .lnot IntTy.i32 (.var 3)) (ContainerKind.obj.wrong 3))
  (.seq (.call none 264 [.var 4]) (.seq (.call (some 5) 293 [.var 2,.var 1,.var 4])
    (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const .null))) .skip))) .skip

def members (es : Entries) (key : Bytes) := Extension.child (get? (.object es) key)
def updated (es : Entries) (key : Bytes) := Write.setKey key (.object (members es key)) es

theorem Part.prepare (h : Part orig m (depth+1) b es) (tc : Cell m t)
    (empty : orig t = none) (bt : b ≠ t) (size : 24*(es.length+1) < 18446744073709551616)
    (name : Key orig kb ko key) (h2 : l 2 = some (.ptr b 0))
    (h1 : l 1 = some (.ptr kb ko)) (h4 : l 4 = some (.ptr t 0)) :
    ∃ mid loc out result, ExS Gen.prog ⟨l,m,false⟩
      (.call (some 3) 266 [.var 2,.var 1]) .normal mid ∧ ExS Gen.prog mid replaceIfNeeded result ⟨loc,out,false⟩ ∧
      (result = .ret (some .null) ∧ Failed orig out b b ∨
       result = .normal ∧ loc 2 = some (.ptr b 0) ∧ loc 1 = some (.ptr kb ko) ∧
       Part orig out (depth+1) b (updated es key) ∧
       ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = m x) := by
  obtain ⟨_,par⟩ := h.tree
  have rep : OptChildren (fun _ => True) m (.ptr b 0) (some (.object es)) :=
    ⟨_,_,_,rfl,par.val,by simp⟩
  obtain ⟨r,get,p⟩ := get_mut_call (lc := l) (d := 3) rep (name.now h.reads) name.ne
    (by have := name.size; omega) (.var 2) (.var 1) (EvE.var h2) (EvE.var h1)
  let lc := l.upd 3 r
  have h3 : lc 3 = some r := by simp [lc]
  have decision : ∃ replace, EvE Gen.prog ⟨lc,m,false⟩
      (.lor (.un .lnot IntTy.i32 (.var 3)) (ContainerKind.obj.wrong 3)) (boolVal replace) ∧
      (if replace then members es key = [] else updated es key = es) := by
    unfold updated members
    cases eq : get? (.object es) key with
    | none =>
      rw [eq] at p
      change r = .null at p
      rw [p] at h3
      exact ⟨true,.lor_true (evLnotNull (.var h3)) rfl,rfl⟩
    | some v =>
      rw [eq] at p
      obtain ⟨_,_,_,ptr,child,_⟩ := p
      rw [ptr] at h3
      have cmp := ContainerKind.obj.test child h3
      refine ⟨_,.lor_false (evLnotPtr (.var h3)) rfl cmp (truthy_boolVal _),?_⟩
      cases v <;> first | rfl | exact setExisting eq
  obtain ⟨replace,test,choice⟩ := decision
  cases replace with
  | false =>
    rw [ite_eq_right (by decide)] at choice
    rw [choice]
    exact ⟨_,_,_,_,get,(ExS.ite (bc := false) test rfl ExS.skip),
      .inr ⟨rfl,by simp [h2],by simp [h1],h,fun _ _ _ _ _ _ => rfl⟩⟩
  | true =>
    change members es key = [] at choice
    unfold updated
    rw [choice]
    obtain ⟨blk,make,hv⟩ := container (lc := lc) (i := 4) .obj tc (by simp [lc,h4])
    have live : (m t).isSome := by obtain ⟨_,_,_,eq,_⟩ := tc; simp [eq]
    obtain ⟨ok,out,take,post,keep⟩ := h.take (lc := lc) (d := 5) (args := [.var 2,.var 1,.var 4])
      (w := .object []) tc bt empty name size (stack_upd h.stack live)
      (fun x _ xt _ _ => by simp [xt]) ⟨hv,by simp⟩
      (.cons (.var (by simp [lc,h2])) (.cons (.var (by simp [lc,h1])) (.cons (.var (by simp [lc,h4])) .nil)))
    have h5 : (lc.upd 5 (status ok)) 5 = some (status ok) := by simp
    cases ok with
    | false =>
      exact ⟨_,_,_,_,get,(ExS.ite (bc := true) test rfl (ExS.seq make (ExS.seq take
        (ExS.ite (bc := true) (.un (v := boolVal true) (.var h5) rfl) rfl (ExS.ret (.const _)))))),
        .inl ⟨rfl,post⟩⟩
    | true =>
      exact ⟨_,_,_,_,get,(ExS.ite (bc := true) test rfl (ExS.seq make (ExS.seq take
        (ExS.ite (bc := false) (.un (v := boolVal false) (.var h5) rfl) rfl ExS.skip)))),
        .inr ⟨rfl,by simp [lc,h2],by simp [lc,h1],post,keep rfl⟩⟩

end GlTF.C.Proofs.Convert
