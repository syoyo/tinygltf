import GlTF.C.Proofs.T7Strings
import GlTF.C.Proofs.T7Extension

/-! Ownership and cleanup of temporary JSON values during recursive conversion. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.C.Alloc
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev Entries := List (Bytes × Value)
abbrev status (ok : Bool) := Val.int IntTy.i32 (if ok then 1 else 0)
def Cell (m : Mem) (b : Nat) : Prop :=
  stackBlockBase ≤ b ∧ b < allocMetaBlockId ∧ ∃ blk, m b = some blk ∧ 0 + 24 ≤ blk.length

def Fresh (m : Mem) (x : Nat) := x < stackBlockBase ∧ m x = none
def Preserved (m n : Mem) (b t : Nat) :=
  ∀ x, (m x).isSome → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → n x = m x

structure Tree (orig m : Mem) (b : Nat) (v : Value) (ids : List Nat) : Prop where
  val : ValAt m b 0 v ids
  fresh : ∀ x ∈ ids, Fresh orig x

def Disposable (orig m : Mem) (b : Nat) :=
  ∃ v ids, ValW m b 0 v ids ∧ ∀ x ∈ ids, Fresh orig x

def Post (m n : Mem) (b : Nat) (v : Value) (ok : Bool) : Prop :=
  Preserved m n b b ∧ ∃ ids, Tree m n b (if ok then v else .null) ids

variable {orig m n out : Mem} {b t depth i : Nat} {v w : Value} {ids cs : List Nat}
  {es : Entries} {lc : Locals}

theorem lowMeta {x : Nat} (low : x < stackBlockBase) : x ≠ allocMetaBlockId :=
  Nat.ne_of_lt (Nat.lt_trans low (by decide))

theorem Tree.live (h : Tree orig m b v ids) : (m b).isSome := by
  obtain ⟨_,hm,_⟩ := valAt_type h.val
  simp [hm]

theorem Tree.dispose (h : Tree orig m b v ids) : Disposable orig m b :=
  ⟨_,_,vfree_ValAt_to_ValW' h.val,h.fresh⟩

theorem Tree.keep (h : Tree orig m b v ids) (ht : stackBlockBase ≤ t) (bt : b ≠ t)
    (fr : Preserved m n t t) : Tree orig n b v ids := by
  refine ⟨h.val.congr (fr b h.live bt bt (valAt_meta' h.val)) ?_,h.fresh⟩
  intro x hx
  have low := (h.fresh _ hx).1
  exact fr x (h.val.ids_live _ hx) (by omega) (by omega) (lowMeta low)

theorem Preserved.lift (fr : Preserved orig m b t) (hb : stackBlockBase ≤ b)
    (ht : stackBlockBase ≤ t) {x : Nat} (hx : Fresh m x) : Fresh orig x := by
  obtain ⟨low,empty⟩ := hx
  refine ⟨low,?_⟩
  cases e : orig x with
  | none => rfl
  | some blk =>
    have := fr x (by simp [e]) (by omega) (by omega) (lowMeta low)
    rw [e,empty] at this
    contradiction

theorem Preserved.next (fr : Preserved orig m b t) (step : Preserved m n b t) :
    Preserved orig n b t := by
  intro x live xb xt xm
  have e := fr x live xb xt xm
  exact (step x (by rw [e]; exact live) xb xt xm).trans e

theorem Preserved.child (fr : Preserved orig m b t) (step : Preserved m n t t) :
    Preserved orig n b t := fr.next fun x live _ xt xm => step x live xt xt xm

theorem Slot {blk : Block} (_stack : StackPrefix m depth) (room : depth < 65536)
    (len : 24 ≤ blk.length) : Cell (m.upd (stackSlot depth) blk) (stackSlot depth) :=
  ⟨(stackSlot_bounds room).1,(stackSlot_bounds room).2.2,blk,by simp,len⟩

theorem restorePost {ok : Bool} (_ht : stackBlockBase ≤ t) (free : m t = none)
    (live : (m b).isSome) (fr : Preserved m n b t)
    (tree : Tree m n b (if ok then v else .null) ids) :
    Post m (restoreStack m n) b v ok := by
  refine ⟨?_,ids,tree.val.congr (restore_live live) (fun x hx => restore_heap (tree.fresh x hx).1),tree.fresh⟩
  intro x used xb _ xm
  have xt : x ≠ t := by intro e; simp [e,free] at used
  exact (restore_live used).trans (fr x used xb xt xm)

theorem dispose_call (h : Disposable orig m b) (bm : b ≠ allocMetaBlockId)
    (hp : lc i = some (.ptr b 0)) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ (.call none 110 [.var i]) .normal ⟨lc,out,false⟩ ∧
      Tree orig out b .null [] ∧
      (∀ x, (orig x).isSome → x ≠ b → out x = m x) := by
  obtain ⟨v,xs,hv,fresh⟩ := h
  obtain ⟨_,out,body,post⟩ := vfree_body_aux xs.length (frameLocals [0] [.ptr b 0])
    m b 0 v xs rfl bm hv (Nat.le_refl _)
  have args : EvArgs Gen.prog ⟨lc,m,false⟩ [.var i] [.ptr b 0] := EvArgs.cons (EvE.var hp) EvArgs.nil
  refine ⟨out,ExS.call (f := 110) (fn := Gen.tg3json_value_free) args rfl rfl body (.inl rfl),
    ⟨post.1,by simp⟩,?_⟩
  intro x live xb
  exact post.2.2.2.1 x xb (fun hx => by simp [(fresh _ hx).2] at live)

theorem stack_after (stack : StackPrefix m depth) (vb : (n b).isSome) (vt : (n t).isSome)
    (oldb : (m b).isSome) (oldt : (m t).isSome)
    (fr : ∀ x, stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → n x = m x) :
    StackPrefix n depth := by
  refine ⟨stack.bound,?_,?_⟩
  · intro j hj
    by_cases eb : stackSlot j = b
    · rw [eb]; exact vb
    by_cases et : stackSlot j = t
    · rw [et]; exact vt
    have bd := stackSlot_bounds (Nat.lt_of_lt_of_le hj stack.bound)
    rw [fr _ bd.1 eb et (Nat.ne_of_lt bd.2.2)]
    exact stack.used j hj
  · intro j hj hj'
    have empty := stack.free j hj hj'
    have bd := stackSlot_bounds hj'
    apply Eq.trans _ empty
    exact fr _ bd.1 (by intro e; rw [← e,empty] at oldb; contradiction)
      (by intro e; rw [← e,empty] at oldt; contradiction) (Nat.ne_of_lt bd.2.2)

structure Pair (orig m : Mem) (b t : Nat) (v w : Value) (ids cs : List Nat) : Prop where
  parent : Tree orig m b v ids
  item : Tree orig m t w cs
  bt : b ≠ t
  high : stackBlockBase ≤ t
  disj : ∀ x ∈ cs, x ≠ b ∧ x ∉ ids
  frame : Preserved orig m b t
  base : stackBlockBase ≤ b ∨ orig b = none

theorem Pair.make (h : Tree orig m b v ids) (fr : Preserved orig m b t)
    (base : stackBlockBase ≤ b ∨ orig b = none) (ht : stackBlockBase ≤ t) (bt : b ≠ t)
    (keep : Preserved m n t t) (item : Tree m n t w cs) :
    Pair orig n b t v w ids cs := by
  refine ⟨h.keep ht bt keep,⟨item.val,?_⟩,bt,ht,?_,fr.child keep,base⟩
  · intro x hx
    have hf := item.fresh x hx
    rcases base with high | empty
    · exact fr.lift high ht hf
    by_cases e : x = b
    · exact ⟨hf.1,e.symm ▸ empty⟩
    have low := hf.1
    cases eq : orig x with
    | none => exact ⟨low,eq⟩
    | some blk =>
      have ex := fr x (by simp [eq]) e (by omega) (lowMeta low)
      rw [eq,hf.2] at ex
      contradiction
  · intro x hx
    have none := (item.fresh _ hx).2
    exact ⟨fun e => by have := h.live; simp [← e,none] at this,
      fun hi => by have := h.val.ids_live _ hi; simp [none] at this⟩

theorem Pair.lift (h : Pair orig m b t v w ids cs) {x : Nat} (hx : Fresh m x) : Fresh orig x := by
  have low := hx.1
  have xb : x ≠ b := fun e => by have := h.parent.live; simp [← e,hx.2] at this
  cases eq : orig x with
  | none => exact ⟨low,eq⟩
  | some blk =>
    have := h.high
    have ex := h.frame x (by simp [eq]) xb (by omega) (lowMeta low)
    rw [eq,hx.2] at ex
    contradiction

theorem Pair.allFresh (h : Pair orig m b t v w ids cs) :
    ∀ x ∈ ids ++ cs, Fresh orig x := fun x hx =>
  (List.mem_append.mp hx).elim (h.parent.fresh x) (h.item.fresh x)

theorem Pair.sep {ptr : Val} {xs : List Nat} (h : Pair orig m b t v w ids cs)
    (eq : ids = reserveOldIds ptr ++ xs) :
    t ∉ reserveOldIds ptr ∧ (xs ++ cs).Nodup ∧
    ∀ x ∈ xs ++ cs, x ≠ b ∧ x ≠ t ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr := by
  have nd := ValAt_nodup h.parent.val
  have nb := ValAt_not_mem_self h.parent.val
  subst ids
  obtain ⟨_,nx,dis⟩ := List.nodup_append.mp nd
  have high := h.high
  refine ⟨fun hx => Nat.not_lt.mpr high (h.parent.fresh t (List.mem_append_left _ hx)).1,
    List.nodup_append.mpr ⟨nx,ValAt_nodup h.item.val,
      fun x hx y hy e => (h.disj y hy).2 (List.mem_append_right _ (e ▸ hx))⟩,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hi | hi
  · have hx := List.mem_append_right (reserveOldIds ptr) hi
    have low := (h.parent.fresh _ hx).1
    exact ⟨fun e => nb (e ▸ hx),by omega,lowMeta low,fun hr => dis x hr x hi rfl⟩
  · have low := (h.item.fresh _ hi).1
    exact ⟨(h.disj _ hi).1,by omega,lowMeta low,fun hr => (h.disj x hi).2 (List.mem_append_left _ hr)⟩

structure Joined (orig m out : Mem) (depth b t : Nat) (v : Value) : Prop where
  tree : ∃ ids, Tree orig out b v ids
  tmp : ValAt out t 0 .null []
  stack : StackPrefix out depth
  frame : Preserved orig out b t
  above : ∀ x, stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = m x

def Failed (orig out : Mem) (b t : Nat) := Disposable orig out b ∧ Preserved orig out b t

theorem Pair.done (h : Pair orig m b t v w ids cs) {owned : List Nat} {res : Value}
    (st : StackPrefix m depth) (tmp : ValAt out t 0 .null []) (obj : ValAt out b 0 res owned)
    (effect : ObjectEffect m out b t (ids ++ cs) owned) :
    Joined orig m out depth b t res := by
  have fresh : ∀ x ∈ owned, Fresh orig x := fun x hx =>
    (effect.origin x hx).elim (h.allFresh x) h.lift
  have tree : Tree orig out b res owned := ⟨obj,fresh⟩
  have tmp' : Tree orig out t .null [] := ⟨tmp,by simp⟩
  have above : ∀ x, stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = m x := by
    intro x high xb xt xm
    exact effect.unchanged x (.inr fun hx => Nat.not_lt.mpr high (fresh x hx).1) xb xt xm
      (fun hx => Nat.not_lt.mpr high (h.allFresh x hx).1)
  refine ⟨⟨owned,tree⟩,tmp,stack_after st tree.live tmp'.live h.parent.live h.item.live above,?_,above⟩
  · intro x live xb xt xm
    have e := h.frame _ live xb xt xm
    exact (effect.frame x (by rw [e]; exact live) xb xt xm
      (fun hx => by simp [(h.allFresh x hx).2] at live)).trans e

theorem Pair.push {vs : List Value} {d a u : Nat}
    (h : Pair orig m b t (.array vs) w ids cs) (st : StackPrefix m depth)
    (small : vs.length < 4294967296) (hp : lc a = some (.ptr b 0)) (ht : lc u = some (.ptr t 0)) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 294 [.var a,.var u]) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧
      if ok then Joined orig m out depth b t (.array (vs ++ [w])) else Failed orig out b t := by
  obtain ⟨_,p,xs,a,eq⟩ := ArrayBuild.target h.parent.val (fun x hx => (h.parent.fresh _ hx).1) small
  obtain ⟨tr,nd,sep⟩ := h.sep eq
  obtain ⟨_,hs,len,_⟩ := valAt_type h.item.val
  obtain ⟨_,out,call,post⟩ := json_push_take_call_dst (lc := lc) (m := m) (d := d)
    (EvE.var hp) (EvE.var ht) a.root hs h.bt (valAt_meta' h.item.val) a.notMeta a.space len
    a.tag a.data a.count a.size a.storage h.item.val a.outside tr nd sep
  rcases post with ⟨rfl,tmp,n,empty,low,v,_,keep⟩ | ⟨rfl,free⟩
  · refine ⟨true,out,call,h.done st tmp v ?_⟩
    subst ids
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hi
      · exact .inr ⟨low,empty⟩
      · exact .inl (by rw [List.append_assoc]; exact List.mem_append_right _ hi)
    · intro x allowed xb xt xm xo
      exact keep _ xb xt (fun e => by
        subst x
        rcases allowed with live | hn
        · simp [empty] at live
        · exact hn (by simp)) (fun hi => xo (by simp [hi])) xm
  · have keep : Preserved orig out b t := by
      intro x live xb xt xm
      exact (free.2.2.2.1 x xt (fun hi => by simp [(h.item.fresh x hi).2] at live)).trans
        (h.frame _ live xb xt xm)
    have obj := h.parent.val.congr
      (free.2.2.2.1 b h.bt (fun hi => (h.disj _ hi).1 rfl))
      (fun x hx => free.2.2.2.1 x (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (h.parent.fresh x hx).1 h.high)) (fun hi => (h.disj _ hi).2 hx))
    exact ⟨false,out,call,⟨⟨_,_,vfree_ValAt_to_ValW' obj,h.parent.fresh⟩,keep⟩⟩

theorem layout {m : Mem} (h : ValAt m b 0 (.object es) ids) :
    ∃ ptr xs, ObjLayout m b 0 es ptr xs ∧ ids = reserveOldIds ptr ++ xs := by
  cases h with
  | object_nil hm bm len tag data count =>
    exact ⟨.null,[],⟨_,hm,bm,len,tag,data,count,.inl ⟨rfl,rfl,rfl⟩⟩,rfl⟩
  | @object_cons _ _ _ _ _ _ a xs hm bm len tag low _ _ buf data count list _ _ =>
    obtain ⟨_,ha,cap⟩ := buf
    exact ⟨.ptr a 0,xs,⟨_,hm,bm,len,tag,data,count,.inr ⟨_,_,rfl,low,ha,cap,list⟩⟩,rfl⟩

theorem layoutW {ptr : Val} {xs : List Nat} (h : ObjLayout m b 0 es ptr xs)
    (nd : (reserveOldIds ptr ++ xs).Nodup) (nb : b ∉ reserveOldIds ptr ++ xs) :
    ValW m b 0 (.object es) (reserveOldIds ptr ++ xs) := by
  obtain ⟨_,hm,bm,len,tag,data,count,storage⟩ := h
  rcases storage with ⟨rfl,rfl,rfl⟩ | ⟨a,buf,rfl,low,ha,cap,list⟩
  · exact .object_nil hm bm len tag data count
  · exact .object_cons hm bm len tag low (fun e => nb (by simp [reserveOldIds,e]))
      (by unfold allocMetaBlockId; omega) ⟨_,ha,cap⟩ data count
      ((vfree_ValAt_to_ValW (vfObjRank es)).2.2 (Nat.le_refl _) list) nd nb

theorem Pair.rollback {ptr : Val} {xs : List Nat}
    (h : Pair orig m b t (.object es) w ids cs)
    (eq : ids = reserveOldIds ptr ++ xs)
    (fail : InsertFailure m n b 0 es ptr xs)
    (item : ValAt n t 0 w cs)
    (ht : lc i = some (.ptr t 0)) :
    ∃ out, ExS Gen.prog ⟨lc,n,false⟩ (.call none 110 [.var i]) .normal ⟨lc,out,false⟩ ∧
      Failed orig out b t ∧ ValAt out t 0 .null [] := by
  obtain ⟨p,rep,how,fr⟩ := fail
  have nd := ValAt_nodup h.parent.val
  have nb := ValAt_not_mem_self h.parent.val
  subst ids
  have split : (reserveOldIds p ++ xs).Nodup ∧ b ∉ reserveOldIds p ++ xs ∧
      ∀ x ∈ reserveOldIds p ++ xs, Fresh orig x ∧ x ∉ cs := by
    have old (x : Nat) (hx : x ∈ reserveOldIds ptr ++ xs) : Fresh orig x ∧ x ∉ cs :=
      ⟨h.parent.fresh _ hx,fun hi => (h.disj x hi).2 hx⟩
    rcases how with rfl | ⟨d,rfl,low,empty⟩
    · exact ⟨nd,nb,old⟩
    have dx : d ∉ xs := fun hx => by
      have := h.parent.val.ids_live _ (List.mem_append_right _ hx)
      simp [empty] at this
    have bd : b ≠ d := fun e => by have := h.parent.live; simp [e,empty] at this
    change (d :: xs).Nodup ∧ b ∉ d :: xs ∧ ∀ x ∈ d :: xs, _
    refine ⟨List.nodup_cons.mpr ⟨dx,(List.nodup_append.mp nd).2.1⟩,
      by simp [bd,show b ∉ xs from fun hx => nb (List.mem_append_right _ hx)],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hi
    · exact ⟨h.lift ⟨low,empty⟩,fun hc => by have := h.item.val.ids_live _ hc; simp [empty] at this⟩
    exact old _ (List.mem_append_right _ hi)
  obtain ⟨out,ex,free⟩ := value_free_call lc n t 0 w cs (.var i) (EvE.var ht)
    (valAt_meta' item) item
  have same := free.2.2.2.1
  have tree := layoutW rep split.1 split.2.1
  refine ⟨_,ex,⟨⟨_,_,vfree_ValW_frame (m' := out) tree ?_,fun x hx => (split.2.2 _ hx).1⟩,?_⟩,free.1⟩
  · constructor
    · intro blk hb
      exact ⟨blk,(same b h.bt (fun hi => (h.disj _ hi).1 rfl)).trans hb,rfl,rfl⟩
    · intro x hx
      have low := (split.2.2 x hx).1.1
      have := h.high
      exact same x (by omega) (split.2.2 _ hx).2
  · intro x live xb xt xm
    have e := h.frame _ live xb xt xm
    have old : x ∉ reserveOldIds ptr := fun hx => by
      simp [(h.parent.fresh x (List.mem_append_left _ hx)).2] at live
    rw [same _ xt (fun hi => by simp [(h.item.fresh x hi).2] at live),
      fr _ (by rw [e]; exact live) xb xm old,e]

structure Slice (m : Mem) (b o : Nat) (key : Bytes) : Prop where
  data : ∃ blk, m b = some blk ∧ o + key.length ≤ blk.length ∧ (blk.drop o).take key.length = key
  low : b < stackBlockBase
  size : key.length + 1 < 18446744073709551616

theorem Pair.setN {kb ko d : Nat} {key : Bytes} {hp ke le : Expr}
    (h : Pair orig m b t (.object es) w ids cs) (st : StackPrefix m depth)
    (size : 24*(es.length+1) < 18446744073709551616)
    (src : Slice m kb ko key) (live : (orig kb).isSome) (ne : key ≠ [] ∨ ∀ e ∈ es, e.1 ≠ [])
    (parent : EvE Gen.prog ⟨lc,m,false⟩ hp (.ptr b 0))
    (keyEv : EvE Gen.prog ⟨lc,m,false⟩ ke (.ptr kb ko))
    (lenEv : EvE Gen.prog ⟨lc,m,false⟩ le (.int IntTy.u64 key.length))
    (ht : lc i = some (.ptr t 0)) (di : i ≠ d) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 267 [hp,ke,le,.var i]) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧
      if ok then Joined orig m out depth b t (.object (GlTF.Write.setKey key w es))
      else ∃ last, ExS Gen.prog ⟨lc.upd d (status false),out,false⟩ (.call none 110 [.var i])
        .normal ⟨lc.upd d (status false),last,false⟩ ∧ Failed orig last b t ∧ ValAt last t 0 .null [] := by
  obtain ⟨ptr,xs,⟨blk,hm,bm,len,tag,data,count,storage⟩,eq⟩ := layout h.parent.val
  obtain ⟨tr,nd,sep⟩ := h.sep eq
  obtain ⟨s,hs,sl,_⟩ := valAt_type h.item.val
  obtain ⟨buf,hk,kl,kt⟩ := src.data
  have br : b ∉ reserveOldIds ptr := by
    have := ValAt_not_mem_self h.parent.val
    rw [eq] at this
    exact fun hi => this (List.mem_append_left _ hi)
  have kb' : kb ≠ b := by
    rintro rfl
    rcases h.base with high | empty
    · exact Nat.not_lt.mpr high src.low
    · simp [empty] at live
  have kr : kb ∉ reserveOldIds ptr := by
    intro hi
    have hi' : kb ∈ ids := by rw [eq]; exact List.mem_append_left _ hi
    simp [(h.parent.fresh _ hi').2] at live
  have other : es ≠ [] → ∀ a, ptr = .ptr a 0 → a ≠ b ∧ a ≠ t ∧ a ∉ xs ∧ a ∉ cs := by
    intro _ a ha
    have ar : a ∈ reserveOldIds ptr := by simp [ha,reserveOldIds]
    exact ⟨fun e => br (e ▸ ar),fun e => tr (e ▸ ar),
      fun hi => (sep a (List.mem_append_left _ hi)).2.2.2 ar,
      fun hi => (sep a (List.mem_append_right _ hi)).2.2.2 ar⟩
  let args := [Val.ptr b 0,.ptr kb ko,.int IntTy.u64 key.length,.ptr t 0]
  obtain ⟨_,_,out,body,post⟩ := object_set_take_n_correct (frameLocals [0,1,2,3] args)
    rfl rfl rfl rfl hm hs hk h.bt (valAt_meta' h.item.val) bm (lowMeta src.low)
    len sl kl tag data count kt ne src.size size storage h.item.val br tr kb' kr nd sep other
  have ev : EvArgs Gen.prog ⟨lc,m,false⟩ [hp,ke,le,.var i] args :=
    EvArgs.cons parent (EvArgs.cons keyEv (EvArgs.cons lenEv (EvArgs.cons (EvE.var ht) EvArgs.nil)))
  have ex := ExS.call_dst (d := d) (f := 267) (fn := Gen.tg3json_object_set_take_n) ev rfl rfl body
  rcases post with ⟨rfl,fail,item⟩ | ⟨rfl,tmp,owned,obj,_,effect⟩
  · exact ⟨false,out,ex,h.rollback eq fail item (by simp [di,ht])⟩
  · rw [← List.append_assoc,← eq] at effect
    exact ⟨true,out,ex,h.done st tmp obj effect⟩

end GlTF.C.Proofs.Convert
