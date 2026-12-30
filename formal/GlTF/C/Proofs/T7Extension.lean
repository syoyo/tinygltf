import GlTF.C.Proofs.T7Ensure

/-! Nested extension-object creation and replacement. -/
namespace GlTF.C.Proofs.Extension
open GlTF GlTF.C GlTF.Json GlTF.FromJson ContainerKind
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {lc : Locals} {depth b o kb ko t : Nat}
  {key : Bytes} {es : List (Bytes × Value)} {ids : List Nat}

variable {P : Nat → Prop}

def Safe (P : Nat → Prop) (kb t x : Nat) : Prop :=
  x ≠ kb ∧ x < t ∧ x < stackBlockBase ∧ ¬ P x

theorem targetOf
    (h : ValAt m b o (.object es) ids)
    (hb : Safe P kb t b) (hi : ∀ x ∈ ids, Safe P kb t x)
    (size : 24*(es.length+1) < 18446744073709551616)
    (keyAt : KeyAt m (.ptr kb ko) key) (ne : key ≠ [])
    (len : key.length + 1 < 18446744073709551616) (km : kb ≠ allocMetaBlockId)
    (tm : t < allocMetaBlockId) :
    ∃ blk ptr children, SetTarget m b o kb ko key es blk ptr children ∧
      ids = reserveOldIds ptr ++ children := by
  cases h with
  | object_nil root hmeta space tag data count =>
    exact ⟨_,.null,[],⟨root,hmeta,space,tag,data,count,size,.inl ⟨rfl,rfl,rfl⟩,
      by simp,by simp,by simp [reserveOldIds],keyAt,ne,len,km,hb.1.symm,by simp [reserveOldIds]⟩,rfl⟩
  | @object_cons _ _ _ _ _ _ a cs root hmeta space tag low ab _ buf data count list nd sep =>
    obtain ⟨old,hm,room⟩ := buf
    obtain ⟨ac,dc⟩ := List.nodup_cons.mp nd
    refine ⟨_,.ptr a 0,cs,⟨root,hmeta,space,tag,data,count,size,
      .inr ⟨_,_,rfl,low,hm,room,list⟩,dc,?_,by simp [reserveOldIds,ab.symm],
      keyAt,ne,len,km,hb.1.symm,?_⟩,rfl⟩
    · intro x hx
      refine ⟨fun e => sep (List.mem_cons_of_mem _ (e ▸ hx)),?_,?_⟩
      · exact Nat.ne_of_lt (Nat.lt_trans (hi x (by simp [hx])).2.1 tm)
      · simp [reserveOldIds, show x ≠ a from fun e => ac (e ▸ hx)]
    · simp [reserveOldIds,(hi a (by simp)).1.symm]

private theorem hit {F : Nat → Prop} {vs : List (Bytes × Value)}
    (h : OptValIn F m (.ptr b o) (some (.object es)))
    (keyAt : KeyAt m (.ptr kb ko) key) (ne : key ≠ [])
    (len : key.length < 18446744073709551616)
    (found : get? (.object es) key = some (.object vs))
    (hp : lc 2 = some (.ptr b o)) (hk : lc 1 = some (.ptr kb ko)) :
    ∃ r, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some 2) 307 [.var 2,.var 1]) .normal
      ⟨lc.upd 2 r,m,false⟩ ∧ OptValIn F m r (some (.object vs)) := by
  let l := frameLocals [0,1] [.ptr b o,.ptr kb ko]
  obtain ⟨r,get,p⟩ := get_mut_call (lc := l) (d := 2) h.children keyAt ne len
    (.var 0) (.var 1) (EvE.var rfl) (EvE.var rfl)
  rw [found] at p
  obtain ⟨cb,co,own,rfl,child,base,inside⟩ := p
  let l' := l.upd 2 (.ptr cb co)
  have hv : l' 2 = some (.ptr cb co) := by simp [l']
  have cmp := obj.test child hv
  rw [decide_eq_false (fun he => he rfl)] at cmp
  have body : ExS Gen.prog ⟨l,m,false⟩ obj.body (.ret (some (.ptr cb co))) ⟨l',m,false⟩ :=
    ExS.seq get (ExS.seq_ret (ExS.ite (bc := true) (EvE.var hv) rfl
      (ExS.seq (ExS.ite (bc := false) cmp rfl ExS.skip) (ExS.ret (EvE.var hv)))))
  have ex := ExS.callS_dst (d := 2) (s := ⟨lc,m,false⟩)
    (EvArgs.cons (EvE.var hp) (EvArgs.cons (EvE.var hk) EvArgs.nil)) obj.translated rfl body
  have eq : restoreStack m m = m := funext fun _ => restore_frame rfl
  change ExS _ _ _ _ ⟨_,restoreStack m m,false⟩ at ex
  rw [eq] at ex
  exact ⟨_,ex,cb,co,own,rfl,child,base,inside⟩

private def need : Expr := .lor (.un .lnot IntTy.i32 (.var 3)) (obj.wrong 3)
private def replaceChild : Stmt :=
  .seq (.call none 264 [.var 4]) (.seq (.call (some 5) 293 [.var 2,.var 1,.var 4])
    (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const .null))) .skip))
private def finish : Stmt :=
  .seq (.call (some 3) 266 [.var 2,.var 1])
    (.seq (.ite need replaceChild .skip)
      (.seq (.callS (some 2) 307 [.var 2,.var 1]) (.ret (some (.var 2)))))

def child (v : Option Value) : List (Bytes × Value) :=
  match v with
  | some (.object fields) => fields
  | _ => []

def Keep (P : Nat → Prop) (m n : Mem) (t : Nat) : Prop :=
  ∀ x, (m x).isSome → x ≠ t → x ≠ allocMetaBlockId →
    (P x ∨ stackBlockBase ≤ x) → n x = m x

private theorem finish_ok (protectedLive : ∀ x, P x → (m x).isSome)
    (parent : OptValIn (Safe P kb t) m (.ptr b o) (some (.object es)))
    (size : 24*(es.length+1) < 18446744073709551616)
    (keyAt : KeyAt m (.ptr kb ko) key) (ne : key ≠ [])
    (len : key.length + 1 < 18446744073709551616) (km : kb ≠ allocMetaBlockId)
    (kt : kb ≠ t) (tm : t < allocMetaBlockId) (high : stackBlockBase ≤ t)
    (tmp : m t = some (List.replicate 24 0))
    (hp : lc 2 = some (.ptr b o)) (hk : lc 1 = some (.ptr kb ko)) (ht : lc 4 = some (.ptr t 0)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ finish (.ret (some r)) ⟨l,out,false⟩ ∧
      (r = .null ∨ OptValIn (Safe P kb t) out r
        (some (.object (child (get? (.object es) key)))) ∧ Keep P m out t) := by
  obtain ⟨r,get,p⟩ := get_mut_call (lc := lc) (d := 3) parent.children keyAt ne (by omega)
    (.var 2) (.var 1) (EvE.var hp) (EvE.var hk)
  let l := lc.upd 3 r
  have p2 : l 2 = some (.ptr b o) := by simp [l,hp]
  have p1 : l 1 = some (.ptr kb ko) := by simp [l,hk]
  have p3 : l 3 = some r := by simp [l]
  have p4 : l 4 = some (.ptr t 0) := by simp [l,ht]
  have branch :
      (∃ vs, get? (.object es) key = some (.object vs) ∧
        EvE Gen.prog ⟨l,m,false⟩ need (boolVal false)) ∨
      (child (get? (.object es) key) = [] ∧ EvE Gen.prog ⟨l,m,false⟩ need (boolVal true)) := by
    cases eq : get? (.object es) key with
    | none =>
      rw [eq] at p
      change r = .null at p
      rw [p] at p3
      exact .inr ⟨rfl,EvE.lor_true (EvE.un (EvE.var p3) rfl) rfl⟩
    | some v =>
      rw [eq] at p
      obtain ⟨cb,co,own,e,h,_⟩ := p
      rw [e] at p3
      have test := obj.test h p3
      cases v with
      | object vs => exact .inl ⟨vs,rfl,EvE.lor_false (evLnotPtr (EvE.var p3)) rfl test rfl⟩
      | _ => exact .inr ⟨rfl,EvE.lor_false (evLnotPtr (EvE.var p3)) rfl test rfl⟩
  rcases branch with ⟨vs,found,skip⟩ | ⟨missing,run⟩
  · obtain ⟨res,call,hr⟩ := hit parent keyAt ne (by omega) found p2 p1
    rw [found]
    exact ⟨_,_,res,ExS.seq get (ExS.seq (ExS.ite (bc := false) skip rfl ExS.skip)
      (ExS.seq call (ExS.ret (EvE.var (by simp))))),.inr ⟨hr,fun _ _ _ _ _ => rfl⟩⟩
  rw [missing]
  obtain ⟨_,_,own,e,h,hb,hi⟩ := parent
  cases e
  obtain ⟨blk,ptr,ids,target,eq⟩ := targetOf h hb hi size keyAt ne len km tm
  subst own
  obtain ⟨_,body,empty⟩ := value_init_object_correct (frameLocals [0] [.ptr t 0]) m t 0 _
    rfl tmp (by simp) (Nat.ne_of_lt tm)
  let mz := m.upd t (splice (valInitBlock (List.replicate 24 0) 0) 0 (encodeLE 4 6))
  have make : ExS Gen.prog ⟨l,m,false⟩ (.call none 264 [.var 4]) .normal ⟨l,mz,false⟩ :=
    ExS.call (p := Gen.prog) (s := ⟨l,m,false⟩) (f := 264) (fn := Gen.tg3json_value_init_object) (EvArgs.cons (EvE.var p4) EvArgs.nil)
      rfl rfl body (.inl rfl)
  have xt : ∀ x ∈ reserveOldIds ptr ++ ids, x ≠ t := fun x hx => Nat.ne_of_lt (hi x hx).2.1
  have same (x : Nat) (hn : x ≠ t) : mz x = m x := by simp [mz,hn]
  have key' : KeyAt mz (.ptr kb ko) key := by
    obtain ⟨_,_,bytes,he,hm,rest⟩ := keyAt
    cases he
    exact ⟨_,_,_,rfl,(same _ kt).trans hm,rest⟩
  have h' := h.congr (same b (Nat.ne_of_lt hb.2.1)) (fun x hx => same x (xt x hx))
  obtain ⟨_,_,_,target',eq⟩ := targetOf h' hb hi size key' ne len km tm
  have xt' := xt
  rw [eq] at xt'
  obtain ⟨ok,out,take,post,_,effect⟩ := target'.take (lc := l) (i := 2) (j := 4) (d := 5)
    p2 p1 p4 (Nat.ne_of_gt hb.2.1) (Nat.ne_of_lt tm)
    (fun ht => xt' _ (List.mem_append_left _ ht) rfl)
    (fun ht => xt' _ (List.mem_append_right _ ht) rfl) empty (by simp) (by simp)
  rcases post with ⟨success,_⟩ | ⟨failure,_⟩
  · subst ok
    obtain ⟨owned,objAt,delta⟩ := effect rfl
    rw [List.append_nil,← eq] at delta
    have inside : ∀ x ∈ owned, Safe P kb t x := by
      intro x hx
      rcases delta.origin x hx with old | ⟨low,fresh⟩
      · exact hi _ old
      · refine ⟨?_,by omega,low,?_⟩
        · intro e
          subst x
          obtain ⟨_,_,_,e,hm,_⟩ := key'
          cases e
          exact absurd (hm.symm.trans fresh) (by simp)
        intro px
        have := protectedLive x px
        change mz x = none at fresh
        rw [same x (by omega)] at fresh
        simp [fresh] at this
    have frame : out kb = mz kb := by
      obtain ⟨_,_,_,e,hm,_⟩ := key'
      cases e
      exact delta.frame _ (by simp [hm]) hb.1.symm kt km (fun hx => (hi _ hx).1 rfl)
    have keyOut : KeyAt out (.ptr kb ko) key := by
      obtain ⟨_,_,_,e,hm,rest⟩ := key'
      cases e
      exact ⟨_,_,_,rfl,frame.trans hm,rest⟩
    let last := l.upd 5 (.int IntTy.i32 1)
    have done : ExS Gen.prog ⟨l,m,false⟩ replaceChild .normal ⟨last,out,false⟩ :=
      ExS.seq make (ExS.seq take (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) (by simp)) rfl) rfl ExS.skip))
    obtain ⟨res,call,hr⟩ := hit (lc := last) (F := Safe P kb t)
      (b := b) (o := o) ⟨_,_,_,rfl,objAt,hb,inside⟩ keyOut ne (by omega)
      (GlTF.Write.get?_setKey_same _ _ _) (by simp [last,p2]) (by simp [last,p1])
    refine ⟨_,_,res,ExS.seq get (ExS.seq (ExS.ite (bc := true) run rfl done)
      (ExS.seq call (ExS.ret (EvE.var (by simp))))),.inr ⟨hr,?_⟩⟩
    intro x live xt xm pr
    have outside : ¬ Safe P kb t x := fun h => pr.elim h.2.2.2 (Nat.not_le.mpr h.2.2.1)
    exact (delta.frame x (by rw [same x xt]; exact live) (fun e => outside (e.symm ▸ hb))
      xt xm (fun hx => outside (hi _ hx))).trans (same _ xt)
  · subst ok
    have failed : ExS Gen.prog ⟨l,m,false⟩ replaceChild (.ret (some .null))
        ⟨l.upd 5 (.int IntTy.i32 0),out,false⟩ :=
      ExS.seq make (ExS.seq take (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var (v := .int IntTy.i32 0) (by simp)) rfl) rfl (ExS.ret (EvE.const _))))
    exact ⟨_,_,_,ExS.seq get (ExS.seq_ret (ExS.ite (bc := true) run rfl failed)),.inl rfl⟩

private theorem restored {p : Val} {v : Value} {ref : Mem}
    (h : OptValIn (Safe P kb t) m p (some v)) :
    OptValIn (Safe P kb t) (restoreStack ref m) p (some v) := by
  have eq : ∀ x, Safe P kb t x → restoreStack ref m x = m x := by
    intro x hx
    exact restore_heap hx.2.2.1
  obtain ⟨a,i,xs,e,hv,ha,hi⟩ := h
  exact ⟨a,i,xs,e,hv.congr (eq a ha) (fun x hx => eq x (hi _ hx)),ha,hi⟩

private def extensions := str "extensions"

private theorem first {blk : Block} {ptr : Val}
    (stack : StackPrefix m depth) (room : depth+1 < 65536)
    (target : SetTarget m b o 4096 4290 extensions es blk ptr ids)
    (parent : ValAt m b o (.object es) (reserveOldIds ptr ++ ids))
    (base : b ≠ kb ∧ b < stackSlot depth ∧ ¬ P b)
    (protectedLive : ∀ x, P x → (m x).isSome)
    (inside : ∀ x ∈ reserveOldIds ptr ++ ids, Safe P kb (stackSlot depth) x)
    (pm : ∀ x, P x → x ≠ allocMetaBlockId) (live : (m kb).isSome) (km : kb ≠ allocMetaBlockId)
    (hp : lc 0 = some (.ptr b o)) :
    let t := stackSlot depth
    let z := List.replicate 24 (0 : UInt8)
    ∃ out r, ExS Gen.prog ⟨lc,m.upd t z,false⟩
      (.callS (some 2) 307 [.var 0,.const (.ptr 4096 4290)]) .normal ⟨lc.upd 2 r,out,false⟩ ∧
      (r = .null ∨ (out t = some z ∧ out kb = m kb ∧
        (∀ x, P x → out x = m x) ∧ (∀ j, j < depth → (out (stackSlot j)).isSome) ∧
        OptValIn (Safe P kb t) out r (some (.object (child (get? (.object es) extensions)))))) := by
  intro t z
  let mz := m.upd t z
  let u := stackSlot (depth+1)
  have fresh : m t = none := stack.free _ (by omega) (by omega)
  have kt : kb ≠ t := by rintro rfl; simp [fresh] at live
  have mt := (stackSlot_bounds (show depth < 65536 by omega)).2.2
  have tu : t < u := by simp [t,u,stackSlot]
  have uz : mz u = none := (stack.push (by omega) z).free _ (by omega) room
  have same : ∀ x, (m x).isSome → mz x = m x := by
    intro x hx
    have e : x ≠ t := by rintro rfl; simp [fresh] at hx
    simp [mz,e]
  have target' := target.frame (fun x hx _ => same x hx)
  have parent' := parent.congr (same b (by simp [target.root]))
    (fun x hx => same x (parent.ids_live x hx))
  have newBlock : ∀ x, x < stackBlockBase → mz x = none → Safe P kb t x := by
    intro x low none
    have high : stackBlockBase ≤ t := (stackSlot_bounds (show depth < 65536 by omega)).1
    exact ⟨by rintro rfl; rw [same _ live] at none; simp [none] at live,by omega,low,by
      intro px
      rw [same _ (protectedLive _ px)] at none
      have := protectedLive _ px
      simp [none] at this⟩
  let l := frameLocals [0,1] [.ptr b o,.ptr 4096 4290]
  obtain ⟨l',raw,r,body,post⟩ := obj.correct (lc := l) (stack.push (by omega) z)
    room target' parent' inside newBlock rfl rfl
  have args : EvArgs Gen.prog ⟨lc,mz,false⟩ [.var 0,.const (.ptr 4096 4290)]
      [.ptr b o,.ptr 4096 4290] := EvArgs.cons (EvE.var hp) (EvArgs.cons (EvE.const _) EvArgs.nil)
  refine ⟨_,_,ExS.callS_dst args obj.translated rfl body,?_⟩
  have transfer {v : Value} (h : OptValIn (Safe P kb t) raw r (some v)) :
      OptValIn (Safe P kb t) (restoreStack mz raw) r (some v) := by
    have eq : ∀ x, Safe P kb t x → restoreStack mz raw x = raw x := by
      intro x hx
      exact restore_heap hx.2.2.1
    obtain ⟨a,i,xs,e,hv,ha,hi⟩ := h
    exact ⟨a,i,xs,e,hv.congr (eq a ha) (fun x hx => eq x (hi _ hx)),ha,hi⟩
  have ht : mz t = some z := by simp [mz]
  have hk := same kb live
  have hl : (mz kb).isSome := by rw [hk]; exact live
  unfold Post at post
  cases found : get? (.object es) extensions with
  | some v =>
    rw [found] at post
    obtain ⟨eq,h⟩ := post
    split at h
    · rename_i tag
      subst raw
      cases v <;> simp [ContainerKind.empty,valTypeCode] at tag
      exact .inr ⟨(restore_frame rfl).trans ht,(restore_frame rfl).trans hk,
        fun x px => (restore_frame rfl).trans (same _ (protectedLive _ px)),
        fun j hj => by rw [restore_frame (same := rfl)]; change (mz (stackSlot j)).isSome; rw [same _ (stack.used _ hj)]; exact stack.used _ hj,
        transfer h⟩
    · exact .inl h
  | none =>
    rw [found] at post
    rcases post with ⟨fail,_⟩ | ⟨hit,_,owned,ownedVal,tmp,effect⟩
    · exact .inl fail
    change ObjectEffect (mz.upd u tmp) raw b u _ owned at effect
    have frame (x : Nat) (used : (mz x).isSome) (xb : x ≠ b) (xm : x ≠ allocMetaBlockId)
        (outside : x ∉ reserveOldIds ptr ++ ids) : restoreStack mz raw x = mz x := by
      have xu : x ≠ u := by rintro rfl; simp [uz] at used
      rw [restore_live used,effect.frame x (by simp [xu,used]) xb xu xm outside]
      simp [xu]
    refine .inr ⟨(frame t (by simp [ht]) (Nat.ne_of_gt base.2.1) (Nat.ne_of_lt mt)
      (fun hx => Nat.lt_irrefl _ (inside _ hx).2.1)).trans ht,
      (frame kb hl base.1.symm km (fun hx => (inside _ hx).1 rfl)).trans hk,?_,?_,transfer hit⟩
    · intro x px
      have live := protectedLive x px
      exact (frame x (by rw [same _ live]; exact live) (fun e => base.2.2 (e ▸ px))
        (pm _ px) (fun hx => (inside _ hx).2.2.2 px)).trans (same _ live)
    · intro j hj
      have used := stack.used j hj
      have lu : (mz (stackSlot j)).isSome := by rw [same _ used]; exact used
      by_cases e : stackSlot j = b
      · obtain ⟨_,hm,_,_⟩ := valAt_type ownedVal
        rw [restore_live lu,e]; change (raw b).isSome; rw [hm]; rfl
      have bounds := stackSlot_bounds (show j < 65536 by omega)
      rw [frame _ lu e (Nat.ne_of_lt bounds.2.2) (fun hx =>
        Nat.not_le.mpr (inside _ hx).2.2.1 bounds.1)]
      exact lu

/-- Value returned by a successful ensure. Missing or non-object extension
    entries are replaced by empty objects. The outer container must itself
    be an object or absent for the call to succeed. -/
def result (es : List (Bytes × Value)) (name : Bytes) : Value :=
  .object (child (get? (.object (child (get? (.object es) extensions))) name))

/-- Function 308 at a call boundary, including both nested calls to 307.
    A non-null result points to the requested object after stack cleanup. -/
theorem call_frame {blk : Block} {ptr : Val} {args : List Expr} {d : Nat}
    (stack : StackPrefix m depth) (room : depth+1 < 65536)
    (target : SetTarget m b o 4096 4290 (str "extensions") es blk ptr ids)
    (parent : ValAt m b o (.object es) (reserveOldIds ptr ++ ids))
    (bound : b < stackBlockBase + 65536)
    (base : b ≠ kb) (inside : ∀ x ∈ reserveOldIds ptr ++ ids, x ≠ kb ∧ x < stackBlockBase)
    (size : 24*((child (get? (.object es) (str "extensions"))).length+1) < 18446744073709551616)
    (keyAt : KeyAt m (.ptr kb ko) key) (ne : key ≠ [])
    (len : key.length+1 < 18446744073709551616) (km : kb ≠ allocMetaBlockId)
    (protect : ∀ x, P x → (m x).isSome ∧ x ≠ allocMetaBlockId ∧ x ≠ b ∧ x ∉ reserveOldIds ptr ++ ids)
    (argsOk : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b o,.ptr kb ko]) :
    ∃ r raw, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 308 args) .normal
      ⟨lc.upd d r,restoreStack m raw,false⟩ ∧
      (r = .null ∨ OptValIn (Safe P kb (stackSlot depth)) (restoreStack m raw) r (some (result es key)) ∧
        StackPrefix (restoreStack m raw) depth ∧
        ∀ x, P x → restoreStack m raw x = m x) := by
  let t := stackSlot depth
  let l := frameLocals [0,1] [.ptr b o,.ptr kb ko]
  let l4 := l.upd 4 (.ptr t 0)
  have high : stackBlockBase ≤ t := (stackSlot_bounds (show depth < 65536 by omega)).1
  have tm : t < allocMetaBlockId := (stackSlot_bounds (show depth < 65536 by omega)).2.2
  have live : (m kb).isSome := by
    obtain ⟨_,_,_,e,hm,_⟩ := keyAt
    cases e
    simp [hm]
  have kt : kb ≠ t := by
    have fresh : m t = none := stack.free _ (by omega) (by omega)
    rintro rfl
    simp [fresh] at live
  have hb : b < t := by
    by_cases low : b < stackBlockBase
    · omega
    apply Classical.byContradiction; intro ge
    have fresh := stack.free (b - stackBlockBase) (by unfold t stackSlot at ge; omega) (by omega)
    rw [show stackSlot (b - stackBlockBase) = b by unfold stackSlot; omega,target.root] at fresh
    contradiction
  have push := stack.exec (lc := l) (p := Gen.prog) (d := 4) (n := 24) (by omega) (by decide)
  obtain ⟨mid,p,ensure,post⟩ := first (P := P) (lc := l4) stack room target parent
    ⟨base,hb,fun pb => (protect b pb).2.2.1 rfl⟩ (fun x px => (protect x px).1)
    (fun x hx => ⟨(inside x hx).1,Nat.lt_of_lt_of_le (inside x hx).2 high,(inside x hx).2,fun px => (protect x px).2.2.2 hx⟩)
    (fun x px => (protect x px).2.1) live km rfl
  let l2 := l4.upd 2 p
  have hp : l2 2 = some p := by simp [l2]
  rcases post with fail | ⟨tmp,frame,kept,busy,h⟩
  · subst p
    have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_ext.body (.ret (some .null))
        ⟨l2,mid,false⟩ :=
      ExS.seq push (ExS.seq ensure (ExS.seq_ret (ExS.ite (bc := true)
        (vc := boolVal true) (EvE.un (EvE.var hp) rfl) rfl (ExS.ret (EvE.const _)))))
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_ext) argsOk rfl rfl body,.inl rfl⟩
  · obtain ⟨a,i,xs,e,hv,ha,hi⟩ := h
    subst p
    have key' : KeyAt mid (.ptr kb ko) key := by
      obtain ⟨_,_,_,e,hm,rest⟩ := keyAt
      cases e
      exact ⟨_,_,_,rfl,frame.trans hm,rest⟩
    obtain ⟨last,raw,r,done,res⟩ := finish_ok (lc := l2) (P := P) (t := t)
      (b := a) (o := i) (fun x px => by rw [kept _ px]; exact (protect _ px).1) ⟨_,_,_,rfl,hv,ha,hi⟩ size key' ne len km kt tm high tmp hp rfl rfl
    have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_ensure_ext.body (.ret (some r))
        ⟨last,raw,false⟩ :=
      ExS.seq push (ExS.seq ensure (ExS.seq (ExS.ite (bc := false)
        (evLnotPtr (EvE.var hp)) rfl ExS.skip) done))
    refine ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_ensure_ext) argsOk rfl rfl body,?_⟩
    rcases res with fail | ⟨res,keep⟩
    · exact .inl fail
    refine .inr ⟨restored res,stack.restore ?_,?_⟩
    · intro j hj
      have bounds := stackSlot_bounds (show j < 65536 by omega)
      change (raw (stackSlot j)).isSome
      rw [keep _ (busy j hj) (by simp [t,stackSlot,show j ≠ depth by omega])
        (Nat.ne_of_lt bounds.2.2) (.inr bounds.1)]
      exact busy j hj
    · intro x px
      have live := (protect x px).1
      have xt : x ≠ t := by
        intro e
        rw [e,stack.free _ (by omega) (by omega)] at live
        contradiction
      rw [restore_live live]; change raw x = _; rw [keep _ (by rw [kept x px]; exact live) xt (protect _ px).2.1 (.inl px),kept _ px]

theorem call {blk : Block} {ptr : Val} {args : List Expr} {d : Nat}
    (stack : StackPrefix m depth) (room : depth+1 < 65536)
    (target : SetTarget m b o 4096 4290 (str "extensions") es blk ptr ids)
    (parent : ValAt m b o (.object es) (reserveOldIds ptr ++ ids))
    (bound : b < stackBlockBase + 65536)
    (base : b ≠ kb) (inside : ∀ x ∈ reserveOldIds ptr ++ ids, x ≠ kb ∧ x < stackBlockBase)
    (size : 24*((child (get? (.object es) (str "extensions"))).length+1) < 18446744073709551616)
    (keyAt : KeyAt m (.ptr kb ko) key) (ne : key ≠ [])
    (len : key.length+1 < 18446744073709551616) (km : kb ≠ allocMetaBlockId)
    (argsOk : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b o,.ptr kb ko]) :
    ∃ r raw, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 308 args) .normal
      ⟨lc.upd d r,restoreStack m raw,false⟩ ∧
      (r = .null ∨ OptValAt (restoreStack m raw) r (some (result es key))) := by
  obtain ⟨r,raw,ex,h⟩ := call_frame (P := fun _ => False) (d := d) stack room target
    parent bound base inside size keyAt ne len km (by simp) argsOk
  exact ⟨r,raw,ex,h.imp_right fun hh => hh.1.at⟩

end GlTF.C.Proofs.Extension
