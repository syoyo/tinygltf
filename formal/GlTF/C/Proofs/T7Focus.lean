import GlTF.C.Proofs.T7Subtree

/-! Keep the prefix and suffix around a mutable member, including the
    weak representation needed to dispose of a failed insertion. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {orig m n out : Mem} {b a vp depth i kb ko d : Nat} {w : Value} {ids cs : List Nat}
  {es : Entries} {lc : Locals} {key : Bytes} {args : List Expr} {ok : Bool}

def exclude (m : Mem) (xs : List Nat) : Mem := fun x => if x ∈ xs then none else m x

structure Focus (orig m : Mem) (b vp : Nat) (es : Entries) (key : Bytes) (v : Value) : Prop where
  child : ∃ xs, ValAt m vp 0 v xs ∧ (∀ x ∈ vp::xs, Fresh orig x ∧ x ≠ b) ∧
    ∀ {n : Mem} {w ys ok}, (∀ x, (m x).isSome → x ∉ vp::xs → (x = b ∨ x < stackBlockBase) → n x = m x) →
      Repr ok n vp w ys → (∀ x ∈ ys, Fresh orig x) →
      (∀ x ∈ ys, (m x).isSome → x ∈ xs) →
      ∃ owned, Repr ok n b (.object (Write.setKey key w es)) owned ∧ ∀ x ∈ owned, Fresh orig x

theorem Focus.move (h : Focus orig m b vp es key w)
    (eq : ∀ x, x = b ∨ x < stackBlockBase → n x = m x) : Focus orig n b vp es key w := by
  obtain ⟨xs,val,old,plug⟩ := h.child
  refine ⟨xs,val.congr (eq vp (.inr (old vp (by simp)).1.1))
    (fun x hx => eq x (.inr (old x (by simp [hx])).1.1)),old,?_⟩
  intro out v ys ok frame new fresh sub
  refine plug ?_ new fresh ?_
  · intro x live ne band
    exact (frame x (by rw [eq x band]; exact live) ne band).trans (eq x band)
  · intro x hx live
    exact sub x hx (by rw [eq x (.inr (fresh _ hx).1)]; exact live)

theorem Focus.openChild {inner : Entries} (h : Focus orig m b vp es key (.object inner))
    (par : Part orig m depth b es) :
    ∃ ref, Reads orig ref ∧ Part ref m depth vp inner ∧
      (∀ x, stackBlockBase ≤ x → x ≠ b → orig x = none → ref x = none) ∧
      ∀ {n : Mem} {fs : Entries} {ok : Bool}, PartDone ref n depth vp fs ok →
        PartDone orig n depth b (Write.setKey key (.object fs) es) ok := by
  obtain ⟨xs,val,old,plug⟩ := h.child
  let ref : Mem := fun x => if x < stackBlockBase ∨ x = b then exclude m (vp::xs) x else orig x
  have low := (old vp (by simp)).1.1
  have read : Reads orig ref := by
    intro x low live
    have skip : x ∉ vp::xs := fun hx => by simp [(old x hx).1.2] at live
    simpa only [ref,exclude,ite_eq_left (show x < stackBlockBase ∨ x = b from .inl low),ite_eq_right skip] using par.reads x low live
  refine ⟨ref,read,⟨par.stack,.inr (by simp [ref,exclude,low]),⟨xs,val,?_⟩,?_⟩,?_,?_⟩
  · exact fun x hx => ⟨(old _ (by simp [hx])).1.1,by simp [ref,exclude,hx,(old x (by simp [hx])).1.1]⟩
  · intro x live _ _ nm
    by_cases band : x < stackBlockBase ∨ x = b
    · by_cases e : x ∈ vp::xs <;> simp only [ref,exclude,ite_eq_left band, e,↓reduceIte] at live ⊢ <;> simp_all only [Option.isSome_none, Bool.false_eq_true]
    simp only [ref,ite_eq_right band] at live ⊢
    exact par.frame x live (fun e => band (.inr e)) (fun e => band (.inr e)) nm
  · intro x hi xb empty
    simp [ref,Nat.not_lt.mpr hi,xb,empty]
  intro n fs ok post
  have lift (fr : Preserved ref n vp vp) : Preserved orig n b b := by
    intro x live xb _ nm
    have skip : x ∉ vp::xs := fun hx => by simp [(old x hx).1.2] at live
    have neq : x ≠ vp := fun e => skip (by simp [e])
    have now := par.frame x live xb xb nm
    have eq : ref x = orig x := by simp only [ref,exclude,ite_eq_right skip,now,ite_self]
    exact (fr x (by rw [eq]; exact live) neq neq nm).trans eq
  have join {v ys flag} (fr : Preserved ref n vp vp) (new : Repr flag n vp v ys)
      (fresh : ∀ x ∈ ys, Fresh ref x) :
      ∃ owned, Repr flag n b (.object (Write.setKey key v es)) owned ∧ ∀ x ∈ owned, Fresh orig x := by
    refine plug ?_ new ?_ ?_
    · intro x live skip band
      have neq : x ≠ vp := fun e => skip (by simp [e])
      have eq : ref x = m x := by simp only [ref,exclude,ite_eq_right skip,ite_eq_left (Or.symm band)]
      have nm : x ≠ allocMetaBlockId := band.elim
        (fun e => e ▸ valAt_meta' par.tree.choose_spec.val) lowMeta
      exact (fr x (by rw [eq]; exact live) neq neq nm).trans eq
    · intro x hx
      obtain ⟨low,none⟩ := fresh x hx
      refine ⟨low,?_⟩
      cases e : orig x with
      | none => rfl
      | some _ => rw [read x low (by simp [e]),e] at none; contradiction
    · intro x hx live
      have none := (fresh _ hx).2
      have ne : x ≠ vp := fun e => notSelfW new.weak (e ▸ hx)
      by_cases hin : x ∈ xs
      · exact hin
      simp [ref,exclude,ne,hin,(fresh _ hx).1] at none
      simp [none] at live
  cases ok with
  | true =>
    change Part _ _ _ _ _ at post
    obtain ⟨ys,child⟩ := post.tree
    obtain ⟨own,rep,hf⟩ := join (flag := true) post.frame child.val child.fresh
    exact ⟨post.stack,par.base,⟨own,rep,hf⟩,lift post.frame⟩
  | false =>
    obtain ⟨⟨v,ys,child,fresh⟩,fr⟩ := post
    exact ⟨⟨_,join (flag := false) fr child fresh⟩,lift fr⟩

private theorem appendWeak {o : Nat} {xs ys : List Nat} {tail : Entries}
    (pre : ObjListW m a o es xs) (post : ObjListW m a (o+24*es.length) tail ys) :
    ObjListW m a o (es ++ tail) (xs ++ ys) := by
  induction es generalizing o xs with
  | nil => cases pre; simpa using post
  | cons e rest ih =>
    rw [show o + 24*(e::rest).length = o + 24 + 24*rest.length by simp; omega] at post
    cases pre with
    | cons k f l nm buf h g r =>
      simpa [List.append_assoc] using ObjListW.cons k f l nm buf h g (ih r post)


private theorem replaceWeak {j : Nat} {preIds eIds postIds : List Nat}
    (pre : ObjListAt m a 0 (es.take j) preIds)
    (one : ObjListW m a (0+24*j) [(key,w)] eIds)
    (post : ObjListAt m a (0+24*(j+1)) (es.drop (j+1)) postIds)
    (hj : j ≤ es.length) :
    ObjListW m a 0 (es.take j ++ (key,w) :: es.drop (j+1)) ((preIds ++ eIds) ++ postIds) := by
  have before := (vfree_ValAt_to_ValW (vfObjRank (es.take j))).2.2 (Nat.le_refl _) pre
  have after := (vfree_ValAt_to_ValW (vfObjRank (es.drop (j+1)))).2.2 (Nat.le_refl _) post
  have len : (es.take j).length = j := by simp [Nat.min_eq_left hj]
  have left := appendWeak before (by rw [len]; exact one : ObjListW m a (0+24*(es.take j).length) [(key,w)] eIds)
  simpa using appendWeak left (by simpa [len] using after :
    ObjListW m a (0+24*(es.take j ++ [(key,w)]).length) (es.drop (j+1)) postIds)

private theorem outside {pre post xs : List Nat} (nd : (pre ++ xs ++ post).Nodup) :
    ∀ x ∈ pre ++ post, x ∉ xs := by
  obtain ⟨left,_,dis⟩ := List.nodup_append.mp nd
  intro x hx h
  rcases List.mem_append.mp hx with a|c
  · exact (List.nodup_append.mp left).2.2 x a x h rfl
  exact dis x (by simp [h]) x c rfl

private theorem replaceIds {pre post xs ys : List Nat} (nd : (pre ++ xs ++ post).Nodup)
    (fresh : ys.Nodup) (sep : ∀ x ∈ pre ++ post, x ∉ ys) :
    (pre ++ ys ++ post).Nodup := by
  obtain ⟨left,right,dis⟩ := List.nodup_append.mp nd
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp left).1,fresh,?_⟩,right,?_⟩
  · intro x hx y hy e; subst y; exact sep x (by simp [hx]) hy
  · intro x hx y hy e; subst y
    rcases List.mem_append.mp hx with l|r
    · exact dis x (by simp [l]) x hy rfl
    exact sep x (by simp [hy]) r

theorem Part.locate (h : Part orig m depth b es) (name : Key orig kb ko key)
    (found : get? (.object es) key = some w)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko]) :
    ∃ vp, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 266 args) .normal
      ⟨lc.upd d (.ptr vp 0),m,false⟩ ∧ Focus orig m b vp es key w := by
  obtain ⟨owned,tree⟩ := h.tree
  obtain ⟨ptr,xs,⟨blk,hm,bm,space,tag,data,count,storage⟩,eq⟩ := layout tree.val
  rcases storage with ⟨_,nil,_⟩ | ⟨a,buf,rfl,low,ha,cap,list⟩
  · simp [nil,get?] at found
  subst owned
  let l := frameLocals [0,1] [.ptr b 0,.ptr kb ko]
  have p0 : l 0 = some (.ptr b 0) := rfl
  have p1 : l 1 = some (.ptr kb ko) := rfl
  obtain ⟨slice,len⟩ := name.slice h.reads p1
  obtain ⟨_,hmk,kl,bytes⟩ := slice.data
  obtain ⟨r,_,run,_,post⟩ := objGetMutN_body (ro := true) hm space tag count
    (fun _ => ⟨low,ha,data,list⟩) hmk kl bytes (.inl name.ne) (by have := name.size; omega)
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json_object_get_mut.body (.ret (some r)) ⟨l,m,false⟩ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var p1)) rfl ExS.skip)
      (ExS.ret (EvE.call (fn := Gen.tg3json_object_get_mut_n)
        (EvArgs.cons (EvE.var p0) (EvArgs.cons (EvE.var p1) (EvArgs.cons len EvArgs.nil))) rfl rfl run))
  have ex := ExS.call_dst (f := 266) (d := d) (fn := Gen.tg3json_object_get_mut) ev rfl rfl body
  rcases post with ⟨_,miss⟩ | ⟨v,j,vp,_,rfl,find,hit,lt,minimal,fld,_⟩
  · simp [get?,miss] at found
  simp [get?,find] at found
  subst v
  obtain ⟨ps,one,qs,split,pre,last,tail⟩ := ObjListAt.splitAt' list j lt
  rw [show es[j] = (key,w) by simpa [lt] using hit] at last
  cases last with
  | cons_nil => have := name.ne; contradiction
  | cons_some k1 k2 k3 k4 k5 k6 pos v1 v2 v3 child endPtr rest =>
    rename_i k vp' kblk vids rids
    cases rest
    have eq : vp' = vp := by
      obtain ⟨_,hm',f⟩ := endPtr
      cases Option.some.inj (hm'.symm.trans ha)
      simp only [Nat.zero_add] at f
      exact (ptrPack_inj (by decide) (by decide) (fld_inj' f fld)).1
    subst vp'
    let front := a :: (ps ++ [k])
    let old := front ++ (vp::vids) ++ qs
    have eq : reserveOldIds (.ptr a 0) ++ xs = old := by simp [old,front,split,reserveOldIds]
    have nd : old.Nodup := eq ▸ ValAt_nodup tree.val
    have fresh : ∀ x ∈ old, Fresh orig x := by rw [← eq]; exact tree.fresh
    have used : ∀ x ∈ old, (m x).isSome := by rw [← eq]; exact tree.val.ids_live
    have noB : b ∉ old := by rw [← eq]; exact notSelfW (vfree_ValAt_to_ValW' tree.val)
    have here (x : Nat) (hx : x ∈ vp::vids) : x ∈ old := by
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have there (x : Nat) (hx : x ∈ front ++ qs) : x ∈ old := by
      simp only [old,List.mem_append] at hx ⊢; grind
    refine ⟨vp,ex,vids,child,fun x hx => ⟨fresh x (here x hx),fun e => noB (e ▸ here x hx)⟩,?_⟩
    intro n val ys ok fr new newFresh onlyOld
    have protect (x : Nat) (hx : x ∈ front ++ qs) : n x = m x :=
      fr x (used x (there _ hx)) (outside nd x hx) (.inr (fresh _ (there _ hx)).1)
    have same := protect a (by simp [front])
    have keySame := protect k (by simp [front])
    have pre' := pre.congr same (fun x hx => protect x (by simp [front,hx]))
    have tail' := tail.congr same (fun x hx => protect x (by simp [hx]))
    have header := (fr b (by simp [hm]) (fun e => noB (here b e)) (.inl rfl)).trans hm
    have pos' : ∃ block, n a = some block ∧ 0+24*j+24 ≤ block.length ∧
        Fld block (0+24*j) (ptrPack (.ptr k 0)) ∧ Fld block (0+24*j+8) key.length := by rw [same]; exact pos
    have end' : ∃ block, n a = some block ∧
        Fld block (0+24*j+16) (ptrPack (.ptr vp 0)) := by rw [same]; exact endPtr
    have tailNd : (vp::ys).Nodup := by
      refine List.nodup_cons.mpr ⟨notSelfW new.weak,?_⟩
      have hw := new.weak
      cases hw <;> first | assumption | simp
    have allNd := replaceIds nd tailNd (by
      intro x hx hy
      apply outside nd x hx
      rcases List.mem_cons.mp hy with e|mem
      · simp [e]
      exact List.mem_cons_of_mem _ (onlyOld x mem (used x (there x hx))))
    have splitNew (x : Nat) (hx : x ∈ front ++ (vp::ys) ++ qs) : x ∈ old ∨ x ∈ ys := by
      simp only [old,List.mem_append,List.mem_cons] at hx ⊢; grind
    have allFresh := fun x hx => (splitNew x hx).elim (fresh x) (newFresh x)
    have bn : b ∉ front ++ (vp::ys) ++ qs := fun hi =>
      (splitNew _ hi).elim noB (fun hy => noB (here b (List.mem_cons_of_mem _
        (onlyOld b hy (by simp [hm])))))
    have ab : a ≠ b := fun e => noB (e ▸ there a (by simp [front]))
    have am := lowMeta (fresh a (there a (by simp [front]))).1
    let result := es.take j ++ (key,val) :: es.drop (j+1)
    have length : result.length = es.length := by simp [result,List.length_take]; omega
    have nempty : result ≠ [] := by simp [result]
    have cap' : ∃ block, n a = some block ∧ 24*result.length ≤ block.length :=
      ⟨_,same.trans ha,by rw [length]; exact cap⟩
    have count' : Fld blk (0+16) result.length := by rw [length]; exact count
    obtain ⟨_,hw,sz⟩ := vfree_ValW_block new.weak
    rw [setKey_replace es j hit minimal]
    refine ⟨_,?_,allFresh⟩
    cases ok with
    | true =>
      have last' := ObjListAt.cons_some k1 k2 k3 (keySame.trans k4) k5 k6 pos'
        v1 v2 ⟨_,hw,sz⟩ (show ValAt n vp 0 val ys from new) end' .nil
      have ls := ObjListAt.replaceSlice pre' last' tail' (Nat.le_of_lt lt)
      simp only [front,List.cons_append,List.append_assoc] at allNd bn ⊢
      simp only [List.append_assoc,List.cons_append,List.append_nil] at ls
      exact valAt_object_of_ne_nil nempty header bm space tag low ab am cap' data count' ls allNd bn
    | false =>
      have last' := ObjListW.cons (kz := false) (kb := k) (k := key)
        (.inr ⟨k1,k2,k3,keySame.trans k4,k5,k6⟩) pos' v1 v2 ⟨_,hw,sz⟩ new.weak end' .nil
      have ls := replaceWeak pre' last' tail' (Nat.le_of_lt lt)
      simp only [front,List.cons_append,List.append_assoc] at allNd bn ⊢
      simp only [List.append_assoc,List.cons_append,List.append_nil] at ls
      exact ValW.object_cons header bm space tag low ab am cap' data count' ls allNd bn

end GlTF.C.Proofs.Convert
