import GlTF.C.Proofs.T7WriterKeys

/-! Build a child object in a scratch cell, then transfer ownership to
    the parent with 293. A successful transfer clears the cell for reuse. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def Child (c : Ctx) (fid : Nat) (v : Value) :=
  ∀ ⦃m l t d args⦄, Reads c.orig m → StackPrefix m c.depth → Cell m t →
    EvArgs Gen.prog ⟨l,m,false⟩ args [c.p,.int IntTy.i32 c.wd,.ptr t 0] →
    Called m c.depth t l d fid args v

def build (d fid : Nat) := Stmt.callS (some d) fid [.var 0,.var 1,.var 4]
def take (dst ko : Nat) := Stmt.call (some (dst+1)) 293 [.var dst,keyE ko,.var 4]

variable {c : Ctx} {m : Mem} {l : Locals} {t fid ko : Nat} {k : String}
  {fs : Fields} {v w : Value} {r : Stmt}

theorem producedPair {args : List Expr} (slot : c.tmp = some t) (key : key c.orig ko k)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) (make : Cell m t → Called m c.depth t l c.d fid args v)
    (vars : Vars c l) (h : Obj c.orig m c.depth c.b (emitted fs)) (tmp : Temp c m) :
    ∃ mid a out z,
      ExS Gen.prog ⟨l,m,false⟩ (.callS (some c.d) fid args) .normal ⟨l.upd c.d (status a),mid,false⟩ ∧
      ExS Gen.prog ⟨l.upd c.d (status a),mid,false⟩ (guarded c.d (take c.dst ko))
        .normal ⟨l.upd c.d (status z),out,false⟩ ∧
      StateAt c out (emitted (add fs k (some v))) z := by
  obtain ⟨empty,bt,tc⟩ := tmp t (.inl slot)
  obtain ⟨ok,mid,run,⟨keep,ids,tree⟩,st⟩ := make tc
  obtain ⟨ys,par⟩ := h.tree
  have pair := Pair.make par (fun x live xb _ => h.frame x live xb xb)
    (.inl h.high) tc.1 bt keep tree
  have lift {n : Mem} (fr : Preserved c.orig n c.b t) : Preserved c.orig n c.b c.b :=
    fun x live xb _ xm => fr x live xb (fun e => by simp [e,empty] at live) xm
  rw [emit_add ne]
  cases ok with
  | false =>
    exact ⟨_,false,_,false,run,ExS.ite (bc := false) (EvE.var (v := status false) (by simp))
      rfl ExS.skip,⟨pair.parent.dispose,lift pair.frame⟩,by simp⟩
  | true =>
    let l' := l.upd c.d (status true)
    have flag : l' c.d = some (status true) := by simp [l']
    obtain ⟨z,out,put,clear,res⟩ := pair.take (d := c.d) (lc := l')
      (args := [.var c.dst,keyE ko,.var 4]) st (by have := short len; omega) key
      (EvArgs.cons (EvE.var (vars.next true).dest) (EvArgs.cons (EvE.const _)
        (EvArgs.cons (EvE.var ((vars.next true).tmp _ slot).2) EvArgs.nil)))
    simp only [l',Locals.upd_upd] at put
    refine ⟨_,true,out,z,run,ExS.ite (bc := true) (EvE.var flag) rfl put,?_⟩
    cases z with
    | false => exact ⟨⟨res.1,lift res.2⟩,by simp⟩
    | true =>
      change Joined _ _ _ _ _ _ _ at res
      refine ⟨⟨res.stack,h.high,res.tree,lift res.frame⟩,?_⟩
      intro _ j e
      have eq : j = t := Option.some.inj ((e.resolve_right (by simp [slot])).symm.trans slot)
      subst j
      exact ⟨empty,bt,Cell.ofVal clear tc.1 tc.2.1⟩

theorem childPair (slot : c.tmp = some t) (key : key c.orig ko k)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) (child : Child c fid v)
    (vars : Vars c l) (h : Obj c.orig m c.depth c.b (emitted fs)) (tmp : Temp c m) :
    ∃ mid a out z,
      ExS Gen.prog ⟨l,m,false⟩ (build c.d fid) .normal ⟨l.upd c.d (status a),mid,false⟩ ∧
      ExS Gen.prog ⟨l.upd c.d (status a),mid,false⟩ (guarded c.d (take c.dst ko))
        .normal ⟨l.upd c.d (status z),out,false⟩ ∧
      StateAt c out (emitted (add fs k (some v))) z := by
  apply producedPair slot key ne len _ vars h tmp
  intro tc
  exact child h.reads h.stack tc
    (.cons (.var vars.input) (.cons (.var vars.wd) (.cons (.var (vars.tmp t slot).2) .nil)))

theorem childStep (slot : c.tmp = some t) (key : key c.orig ko k)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) (child : Child c fid v) :
    Step c (emitted fs) (.seq (build c.d fid) (guarded c.d (take c.dst ko)))
      (emitted (add fs k (some v))) := by
  intro m l vars h tmp
  obtain ⟨_,_,_,_,ex,put,post⟩ := childPair slot key ne len child vars h tmp
  exact ⟨_,_,ExS.seq ex put,post⟩

theorem thenChild (slot : c.tmp = some t) (key : key c.orig ko k)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) (child : Child c fid v)
    (tail : Tail c (emitted (add fs k (some v))) r w) :
    Tail c (emitted fs) (.seq (guarded c.d (build c.d fid))
        (.seq (guarded c.d (take c.dst ko)) r)) w := by
  intro l m ok vars flag state
  cases ok with
  | false =>
    obtain ⟨_,_,_,ex,post⟩ := tail (m := m) vars flag ⟨state.1,by simp⟩
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip)
      (ExS.seq (ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip) ex),post⟩
  | true =>
    obtain ⟨_,_,_,z,ex,put,post⟩ := childPair slot key ne len child vars state.1 (state.2 rfl)
    obtain ⟨_,_,_,more,res⟩ := tail (vars.next z) (by simp) post
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := true) (EvE.var flag) rfl ex) (ExS.seq put more),res⟩

def withSlot (m : Mem) (p : Val) (b depth wd : Nat) : Ctx :=
  {orig := m, p, b, depth := depth+1, wd, tmp := some (stackSlot depth)}

theorem openSlot {depth b wd : Nat} {p : Val} {s : Stmt}
    (st : StackPrefix m depth) (cap : depth < 65536) (cell : Cell m b)
    (go : ∀ {n l}, let c := withSlot m p b depth wd
      Vars c l → Obj m n c.depth b [] → Temp c n → End c n l s v) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      (.seq (.ext (.stack 24) (some 4) []) (.seq (.call none 264 [.var 2]) s)) v := by
  let lc := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  let t := stackSlot depth
  let c := withSlot m p b depth wd
  have vars : Vars c (lc.upd 4 (.ptr t 0)) :=
    ⟨rfl,rfl,rfl,by simp [c,withSlot],by simp [c,withSlot,t],.inl rfl⟩
  have fresh : m t = none := st.free _ (Nat.le_refl _) cap
  obtain ⟨hi,bm,blk,hb,space⟩ := cell
  have bt : b ≠ t := by intro e; rw [e,fresh] at hb; contradiction
  have tmp : Temp c (m.upd t zeroCell) := by
    intro j eq
    have e : j = t := Option.some.inj (eq.resolve_right (by simp [c,withSlot])).symm
    subst j
    exact ⟨fresh,bt,Slot st cap (by simp [zeroCell])⟩
  have fr : Preserved m (m.upd t zeroCell) b b := by
    intro x live _ _ _
    have xt : x ≠ t := by intro e; simp [e,fresh] at live
    simp [xt]
  let n := m.upd t zeroCell
  have cell' : Cell n b := ⟨hi,bm,blk,by simp [n,bt,hb],space⟩
  obtain ⟨buf,init,val⟩ := container .obj (lc := lc.upd 4 (.ptr t 0)) (i := 2) cell' rfl
  have obj : Obj m (n.upd b buf) c.depth b [] :=
    ⟨stack_upd (m := n) (b := b) (st.push cap zeroCell) (by simp [n,bt,hb]),hi,
      ⟨[],val,by simp⟩,fun x live xb _ xm => (Mem.upd_ne _ _ xb).trans (fr _ live xb xb xm)⟩
  have temp : Temp c (n.upd b buf) := by
    intro j eq
    obtain ⟨a,bj,high,bound,z,hz,len⟩ := tmp j eq
    exact ⟨a,bj,high,bound,z,(Mem.upd_ne _ _ (Ne.symm bj)).trans hz,len⟩
  obtain ⟨_,_,_,ex,post⟩ := go vars obj temp
  exact ⟨_,_,_,ExS.seq (st.exec cap (by decide)) (ExS.seq init ex),post⟩

theorem startSlot {depth b wd : Nat} {p : Val} {s : Stmt} {xs : Entries}
    (st : StackPrefix m depth) (cap : depth < 65536) (cell : Cell m b)
    (step : Step (withSlot m p b depth wd) [] s xs)
    (tail : Tail (withSlot m p b depth wd) xs r v) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      (.seq (.ext (.stack 24) (some 4) []) (.seq (.call none 264 [.var 2]) (.seq s r))) v := by
  refine openSlot st cap cell ?_
  intro n l c vars obj tmp
  exact cont vars (step vars obj tmp) tail

end GlTF.C.Proofs.Convert.Record
