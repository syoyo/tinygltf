import GlTF.C.Proofs.T7Members

/-! Recover the enclosing object's representation after populating the
    newly appended extensions object through its mutable pointer. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {orig m n : Mem} {b t depth a vp : Nat} {es : Entries} {lc : Locals}

def extKey := str "extensions"
def withExt (es : Entries) (w : Value) := es ++ [(extKey,w)]
def Absent (es : Entries) := (es.find? fun e => e.1 == extKey) = none

private theorem appendW {o : Nat} {xs ys : List Nat} {tail : Entries}
    (pre : ObjListW m a o es xs) (post : ObjListW m a (o+24*es.length) tail ys) :
    ObjListW m a o (es ++ tail) (xs ++ ys) := by
  induction es generalizing o xs with
  | nil => cases pre; simpa using post
  | cons e rest ih =>
    rw [show o + 24*(e::rest).length = o + 24 + 24*rest.length by simp; omega] at post
    cases pre with
    | cons k f l nm buf h g r =>
      simpa [List.append_assoc] using ObjListW.cons k f l nm buf h g (ih r post)

theorem notSelfW {w : Value} {xs : List Nat} (h : ValW m b 0 w xs) : b ∉ xs := by
  cases h <;> first | assumption | simp

def Repr (ok : Bool) (m : Mem) (b : Nat) (v : Value) (xs : List Nat) :=
  if ok then ValAt m b 0 v xs else ValW m b 0 v xs

theorem Repr.weak {ok : Bool} {w : Value} {xs : List Nat} (h : Repr ok m b w xs) :
    ValW m b 0 w xs := by
  cases ok
  · exact h
  · exact vfree_ValAt_to_ValW' h

structure Place (orig m : Mem) (b vp : Nat) (es : Entries) : Prop where
  address : Fresh orig vp
  empty : ValAt m vp 0 (.object []) []
  plug : ∀ {n : Mem} {w xs ok}, (∀ x, (m x).isSome → x ≠ vp → (x = b ∨ x < stackBlockBase) → n x = m x) →
    Repr ok n vp w xs → (∀ x ∈ xs, Fresh (m.erase vp) x) →
    ∃ owned, Repr ok n b (.object (withExt es w)) owned ∧ ∀ x ∈ owned, Fresh orig x

private theorem lastIndex {j : Nat} {w v : Value} (absent : Absent es)
    (hit : (withExt es w)[j]? = some (extKey,v)) : j = es.length := by
  by_cases lt : j < es.length
  · rw [withExt,List.getElem?_append_left lt] at hit
    have bad := List.find?_eq_none.mp absent _ (List.mem_of_getElem? hit)
    simp at bad
  have bd : j < (withExt es w).length := by
    apply Nat.lt_of_not_ge; intro bad; rw [List.getElem?_eq_none bad] at hit; contradiction
  simp [withExt] at bd
  omega

private theorem locate (h : Obj orig m depth b (withExt es (.object [])))
    (absent : Absent es) (key : Key orig 4096 4290 extKey)
    (hp : lc 0 = some (.ptr b 0)) (hk : lc 1 = some (.ptr 4096 4290)) :
    ∃ vp, ExS Gen.prog ⟨lc,m,false⟩ (.call (some 2) 266 [.var 0,.var 1]) .normal
      ⟨lc.upd 2 (.ptr vp 0),m,false⟩ ∧ Place orig m b vp es := by
  obtain ⟨owned,tree⟩ := h.tree
  obtain ⟨ptr,xs,⟨blk,hm,bm,space,tag,data,count,storage⟩,eq⟩ := layout tree.val
  rcases storage with ⟨_,nil,_⟩ | ⟨a,buf,rfl,low,ha,cap,list⟩
  · simp [withExt] at nil
  subst owned
  let l := frameLocals [0,1] [.ptr b 0,.ptr 4096 4290]
  have p0 : l 0 = some (.ptr b 0) := rfl
  have p1 : l 1 = some (.ptr 4096 4290) := rfl
  obtain ⟨slice,len⟩ := key.slice h.reads p1
  obtain ⟨_,hmk,kl,bytes⟩ := slice.data
  obtain ⟨r,_,run,_,post⟩ := objGetMutN_body (ro := true) hm space tag count
    (fun _ => ⟨low,ha,data,list⟩) hmk kl bytes (.inl key.ne) (by have := key.size; omega)
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json_object_get_mut.body (.ret (some r)) ⟨l,m,false⟩ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var p1)) rfl ExS.skip)
      (ExS.ret (EvE.call (fn := Gen.tg3json_object_get_mut_n)
        (EvArgs.cons (EvE.var p0) (EvArgs.cons (EvE.var p1) (EvArgs.cons len EvArgs.nil))) rfl rfl run))
  have args : EvArgs Gen.prog ⟨lc,m,false⟩ [.var 0,.var 1] [.ptr b 0,.ptr 4096 4290] :=
    EvArgs.cons (EvE.var hp) (EvArgs.cons (EvE.var hk) EvArgs.nil)
  have ex := ExS.call_dst (f := 266) (d := 2) (fn := Gen.tg3json_object_get_mut) args rfl rfl body
  rcases post with ⟨_,miss⟩ | ⟨v,j,vp,_,rfl,_,hit,lt,_,fld,_⟩
  · have bad := List.find?_eq_none.mp miss (extKey,.object []) (by simp [withExt])
    simp at bad
  have je := lastIndex absent hit
  subst j
  obtain ⟨preIds,lastIds,postIds,split,pre,last,tail⟩ := ObjListAt.splitAt' list es.length lt
  simp [withExt,List.getElem_append_right] at pre last tail
  cases tail
  cases last with
  | cons_some k1 k2 k3 k4 k5 k6 pos v1 v2 v3 empty endPtr rest =>
    rename_i kb vp' kblk vids rids
    cases rest
    have eq : vp' = vp := by
      obtain ⟨_,hm',f⟩ := endPtr
      cases Option.some.inj (hm'.symm.trans ha)
      exact (ptrPack_inj (by decide) (by decide) (fld_inj' f fld)).1
    subst vp'
    have noIds : vids = [] := by cases empty; rfl
    subst vids
    simp at split
    subst xs
    let old := a :: (preIds ++ [kb,vp])
    have nd : old.Nodup := ValAt_nodup tree.val
    have fresh : ∀ x ∈ old, Fresh orig x := tree.fresh
    have used : ∀ x ∈ old, (m x).isSome := tree.val.ids_live
    have vn : vp ∉ a :: (preIds ++ [kb]) := by
      have e : old = (a :: (preIds ++ [kb])) ++ [vp] := by simp [old]
      rw [e] at nd
      exact fun hi => (List.nodup_append.mp nd).2.2 _ hi _ (by simp) rfl
    have va := fresh vp (by simp [old])
    refine ⟨vp,ex,va,empty,?_⟩
    intro n w ys ok fr new childFresh
    have oldFresh : ∀ x ∈ ys, Fresh orig x := by
      intro x hx
      have f := childFresh _ hx
      have xv : x ≠ vp := fun e => notSelfW new.weak (e ▸ hx)
      have none : m x = none := by simpa [Mem.erase,xv] using f.2
      have high := h.high
      exact h.frame.lift high high ⟨f.1,none⟩
    have dis : ∀ x ∈ ys, x ∉ old := by
      intro x hx hi
      have xv : x ≠ vp := fun e => notSelfW new.weak (e ▸ hx)
      have none := (childFresh _ hx).2
      have := used x hi
      simp [Mem.erase,xv] at none
      simp [none] at this
    have keep (x : Nat) (hx : x ∈ a :: (preIds ++ [kb])) : n x = m x := by
      have xv : x ≠ vp := fun e => vn (e ▸ hx)
      have hi : x ∈ old := by simpa [old] using (show x = a ∨ x ∈ preIds ∨ x = kb ∨ x = vp from by
        simp at hx; rcases hx with h | h | h <;> simp [h])
      exact fr _ (used _ hi) xv (.inr (fresh _ hi).1)
    have same := keep a (by simp)
    have keySame := keep kb (by simp)
    have pre' := pre.congr same (fun x hx => keep _ (by simp [hx]))
    have header : n b = some blk := by
      have bv : b ≠ vp := Nat.ne_of_gt (Nat.lt_of_lt_of_le va.1 h.high)
      exact (fr _ (by simp [hm]) bv (.inl rfl)).trans hm
    have pos' : ∃ block, n a = some block ∧ 24 * es.length + 24 ≤ block.length ∧
        Fld block (24 * es.length) (ptrPack (.ptr kb 0)) ∧
        Fld block (24 * es.length + 8) extKey.length := by rw [same]; exact pos
    have end' : ∃ block, n a = some block ∧
        Fld block (24 * es.length + 16) (ptrPack (.ptr vp 0)) := by rw [same]; exact endPtr
    have allFresh : ∀ x ∈ old ++ ys, Fresh orig x :=
      fun x hx => (List.mem_append.mp hx).elim (fresh x) (oldFresh x)
    have extra : ys.Nodup := by
      have hw := new.weak
      cases hw <;> first | assumption | simp
    have allNd : (old ++ ys).Nodup := List.nodup_append.mpr
      ⟨nd,extra,fun x hx y hy e => dis y hy (e ▸ hx)⟩
    have bn : b ∉ old ++ ys := fun hi => Nat.not_lt.mpr h.high (allFresh _ hi).1
    have ab : a ≠ b := Nat.ne_of_lt (Nat.lt_of_lt_of_le (fresh a (by simp [old])).1 h.high)
    have am := lowMeta (fresh a (by simp [old])).1
    have cap' : ∃ block, n a = some block ∧ 24*(withExt es w).length ≤ block.length :=
      ⟨_,same.trans ha,by simpa [withExt] using cap⟩
    have count' : Fld blk (0+16) (withExt es w).length := by simpa [withExt] using count
    obtain ⟨_,hw,sz⟩ := vfree_ValW_block new.weak
    refine ⟨old ++ ys,?_,allFresh⟩
    cases ok with
    | true =>
      have last' := ObjListAt.cons_some k1 k2 k3 (keySame.trans k4) k5 k6 pos'
        v1 v2 ⟨_,hw,sz⟩ (show ValAt n vp 0 w ys from new) end' .nil
      have ls : ObjListAt n a 0 (withExt es w) ((preIds ++ [kb,vp]) ++ ys) := by
        simpa [withExt,List.append_assoc] using ObjListAt.append' pre' (by simpa using last')
      exact valAt_object_of_ne_nil (by simp [withExt]) header bm space tag low ab am cap' data count' ls allNd bn
    | false =>
      have last' := ObjListW.cons (kz := false) (kb := kb) (k := extKey)
        (.inr ⟨k1,k2,k3,keySame.trans k4,k5,k6⟩) pos' v1 v2 ⟨_,hw,sz⟩ new.weak end' .nil
      have before := (vfree_ValAt_to_ValW (vfObjRank es)).2.2 (Nat.le_refl _) pre'
      have ls : ObjListW n a 0 (withExt es w) ((preIds ++ [kb,vp]) ++ ys) := by
        simpa [withExt,List.append_assoc] using appendW before (by simpa using last')
      exact ValW.object_cons header bm space tag low ab am cap' data count' ls allNd bn

theorem Place.restore (h : Place orig n b vp es) (live : (m b).isSome) :
    Place orig (restoreStack m n) b vp es := by
  refine ⟨h.address,h.empty.congr (restore_heap h.address.1) (by simp),?_⟩
  intro last w xs ok fr rep fresh
  refine h.plug (fun x used xv hx => ?_) rep ?_
  · have same : restoreStack m n x = n x := by
      rcases hx with rfl | low
      · exact restore_live live
      · exact restore_heap low
    exact (fr _ (by rw [same]; exact used) xv hx).trans same
  · intro x hx
    obtain ⟨low,none⟩ := fresh x hx
    exact ⟨low,by simpa [Mem.erase,restore_heap low] using none⟩

/-- The model serializers populate raw extensions once, before writing
    typed extensions. This call handles a parent with no extensions key. -/
theorem Obj.ensure {d : Nat} {args : List Expr}
    (h : Obj orig m depth b es) (room : depth < 65536)
    (size : 24*(es.length+1) < 18446744073709551616)
    (key : Key orig 4096 4290 extKey) (absent : Absent es)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr 4096 4290]) :
    ∃ r out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 307 args) .normal ⟨lc.upd d r,out,false⟩ ∧
      ((r = .null ∧ Failed orig out b b) ∨ ∃ vp, r = .ptr vp 0 ∧
        Obj orig out depth b (withExt es (.object [])) ∧ Place orig out b vp es ∧
        ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ allocMetaBlockId → out x = m x) := by
  let t := stackSlot depth
  let l := frameLocals [0,1] [.ptr b 0,.ptr 4096 4290]
  obtain ⟨_,par⟩ := h.tree
  have rep : OptChildren (fun _ => True) m (.ptr b 0) (some (.object es)) :=
    ⟨_,_,_,rfl,par.val,by simp⟩
  obtain ⟨r,get,p⟩ := get_mut_call (lc := l) (d := 2) rep (key.now h.reads) key.ne
    (by have := key.size; omega) (.var 0) (.var 1) (EvE.var rfl) (EvE.var rfl)
  rw [show get? (.object es) extKey = none by simp [get?,show (es.find? fun e => e.1 == extKey) = none from absent]] at p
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
    (w := .object []) tc bt empty key size st (fun x _ xt _ _ => by simp [t,xt]) ⟨hv,by simp⟩
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
  rw [setKey_none es absent] at post
  let l3 := l4.upd 3 (status ok)
  have h3 : l3 3 = some (status ok) := rfl
  have restored := Done.restore h.stack (by omega) h.live h.frame post
  cases ok with
  | false =>
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_object.body
        (.ret (some .null)) ⟨l3,raw,false⟩ :=
      ExS.seq get (ExS.seq skip (ExS.seq_ret (ExS.seq push (ExS.seq make
        (ExS.seq take (ExS.ite (bc := true) (vc := boolVal true)
          (EvE.un (EvE.var h3) rfl) rfl (ExS.ret (EvE.const _))))))))
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_object) ev rfl rfl run,.inl ⟨rfl,restored⟩⟩
  | true =>
    obtain ⟨vp,look,place⟩ := locate (lc := l3) (es := es) post absent key rfl rfl
    let last := l3.upd 2 (.ptr vp 0)
    have hp : last 2 = some (.ptr vp 0) := rfl
    have cmp := ContainerKind.obj.test place.empty hp
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_object.body
        (.ret (some (.ptr vp 0))) ⟨last,raw,false⟩ :=
      ExS.seq get (ExS.seq skip (ExS.seq
        (ExS.seq push (ExS.seq make (ExS.seq take (ExS.ite (bc := false) (vc := boolVal false)
          (EvE.un (EvE.var h3) rfl) rfl ExS.skip))))
        (ExS.seq look (ExS.seq (ExS.ite (bc := false)
          (EvE.lor_false (evLnotPtr (EvE.var hp)) rfl cmp rfl) rfl ExS.skip)
          (ExS.ret (EvE.var hp))))))
    refine ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_object) ev rfl rfl run,
      .inr ⟨vp,rfl,restored,place.restore h.live,?_⟩⟩
    intro x live high xb xm
    have xt : x ≠ stackSlot depth := by
      intro e
      rw [e,h.stack.free _ (Nat.le_refl _) room] at live
      contradiction
    exact (restore_live live).trans ((above rfl x (by simp [xt,live]) high xb xt xm).trans (by simp [xt]))

theorem Place.run {R : Val → Value → Prop} {p : Val} {entries : Entries}
    (place : Place orig m b vp es) (h : Obj orig m depth b (withExt es (.object [])))
    (stream : Mode.ext.Stream R orig p 0 entries.length entries)
    (recCall : Mode.Recurse R orig depth)
    (cell : Cell m t) (bt : b ≠ t) (empty : orig t = none)
    (vars : Mode.ext.Vars lc p vp t 0) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_extras_ext_loop0 r ⟨l,out,false⟩ ∧
      ((r = .normal ∧ Obj orig out depth b (withExt es (.object (Write.dedupEntries [] entries))) ∧
        l 0 = lc 0 ∧ l 1 = lc 1) ∨
       (r = .ret (some (status false)) ∧ Failed orig out b b)) := by
  have low := place.address.1
  have high := h.high
  have th := cell.1
  have bv : b ≠ vp := by omega
  have vt : vp ≠ t := by omega
  have fresh : (m.erase vp) vp = none := by simp [Mem.erase]
  have old : Reads orig (m.erase vp) := by
    intro x hx live
    have xv : x ≠ vp := fun e => by simp [e,place.address.2] at live
    simpa [Mem.erase,xv] using h.reads _ hx live
  have frame : Preserved (m.erase vp) m vp t := fun x _ xv _ _ => by simp [Mem.erase,xv]
  have root : Tree (m.erase vp) m vp (Mode.ext.value []) [] := ⟨place.empty,by simp⟩
  obtain ⟨l,out,r,run,post⟩ := Mode.run stream recCall old (.inr fresh) vt h.stack cell root frame vars (by simp)
  have same (fr : Preserved (m.erase vp) out vp t)
      (x : Nat) (live : (m x).isSome) (xv : x ≠ vp) (xt : x ≠ t) (xm : x ≠ allocMetaBlockId) :
      out x = m x := by
    have e : m.erase vp x = m x := by simp [Mem.erase,xv]
    exact (fr _ (by rw [e]; exact live) xv xt xm).trans e
  have parent (fr : Preserved (m.erase vp) out vp t) : Preserved orig out b b := by
    intro x live xb _ xm
    have e := h.frame _ live xb xb xm
    have xv : x ≠ vp := fun eq => by simp [eq,place.address.2] at live
    have xt : x ≠ t := fun eq => by simp [eq,empty] at live
    exact (same fr _ (by rw [e]; exact live) xv xt xm).trans e
  have protect (fr : Preserved (m.erase vp) out vp t) :
      ∀ x, (m x).isSome → x ≠ vp → (x = b ∨ x < stackBlockBase) → out x = m x := by
    intro x used xv pr
    rcases pr with rfl | hx
    · obtain ⟨_,tree⟩ := h.tree
      exact same fr _ used xv bt (valAt_meta' tree.val)
    · exact same fr _ used xv (by omega) (lowMeta hx)
  refine ⟨_,_,_,run,?_⟩
  rcases post with ⟨rfl,⟨xs,tree⟩,st,fr,keep⟩ | ⟨rfl,fail⟩
  · obtain ⟨_,rep,fresh⟩ := place.plug (ok := true) (w := Mode.ext.result [] entries) (xs := xs)
      (protect fr) tree.val tree.fresh
    exact .inl ⟨rfl,⟨st,high,⟨_,rep,fresh⟩,parent fr⟩,keep 0 (by decide) (by decide),
      keep 1 (by decide) (by decide)⟩
  · obtain ⟨⟨v,xs,hv,hf⟩,fr⟩ := fail
    obtain ⟨_,rep,fresh⟩ := place.plug (ok := false) (w := v) (xs := xs) (protect fr) hv hf
    exact .inr ⟨rfl,⟨_,_,rep,fresh⟩,parent fr⟩

end GlTF.C.Proofs.Convert
