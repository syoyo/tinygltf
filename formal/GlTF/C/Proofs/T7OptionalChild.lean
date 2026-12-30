import GlTF.C.Proofs.T7Child

/-! Build a subobject, suppressing it when all of its fields are omitted. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def hasItems := Expr.bin .gt (some IntTy.u64) (.call 143 [.var 4]) (.cast IntTy.u64 zero)

variable {c : Ctx} {m : Mem} {l : Locals} {t fid ko : Nat} {k : String}
  {fs : Fields} {v w : Value} {r : Stmt} {e : Expr} {q : Val}

theorem itemsTest {es : Entries} {ids : List Nat} (h : ValAt m t 0 (.object es) ids)
    (ptr : l 4 = some (.ptr t 0)) :
    EvE Gen.prog ⟨l,m,false⟩ hasItems (boolVal (decide (es.length > 0))) := by
  obtain ⟨_,_,_,size,_⟩ := valAt_object h
  obtain ⟨_,run⟩ := object_size_exs (ro := true) (p := .ptr t 0) (ov := some (.object es))
    (m := m) ⟨_,_,_,rfl,h⟩
  exact EvE.bin (.call (fn := Gen.tg3json_object_size) (.cons (.var ptr) .nil) rfl rfl run)
    (.cast (.const _) rfl) (evalBin_gt_u64 _ _ size.2.2 (by decide))

def Nested (c : Ctx) (fid : Nat) (q : Val) (v : Value) :=
  ∀ ⦃m l t d args⦄, Reads c.orig m → StackPrefix m c.depth → Cell m t →
    EvArgs Gen.prog ⟨l,m,false⟩ args [q,.int IntTy.i32 c.wd,.ptr t 0] →
    Called m c.depth t l d fid args v

def subBuild (d fid : Nat) (e : Expr) := Stmt.callS (some d) fid [e,.var 1,.var 4]

theorem thenOptional {es : Entries} (slot : c.tmp = some t) (key : key c.orig ko k)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) (addr : Load c.orig c.p e q)
    (child : Nested c fid q (.object es))
    (tail : Tail c (emitted (add fs k (Write.nonEmpty (.object es)))) r w) :
    Tail c (emitted fs) (.seq (guarded c.d (subBuild c.d fid e))
        (.seq (whenOk c.d hasItems (take c.dst ko)) r)) w := by
  intro l m ok vars flag state
  cases ok with
  | false =>
    obtain ⟨_,_,_,ex,post⟩ := tail (m := m) vars flag ⟨state.1,by simp⟩
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip)
      (ExS.seq (ExS.ite (bc := false) (.land_false (.var flag) rfl) rfl ExS.skip) ex),post⟩
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    obtain ⟨empty,bt,tc⟩ := state.2 rfl t (.inl slot)
    obtain ⟨_,ptr⟩ := vars.tmp t slot
    obtain ⟨ok,mid,run,⟨keep,ids,tree⟩,st⟩ := child (d := c.d)
      (args := [e,.var 1,.var 4]) h.reads h.stack tc
      (.cons (addr h.reads vars.input) (.cons (.var vars.wd) (.cons (.var ptr) .nil)))
    obtain ⟨ys,par⟩ := h.tree
    have pair := Pair.make par (fun x live xb _ => h.frame x live xb xb)
      (.inl h.high) tc.1 bt keep tree
    have lift {n : Mem} (fr : Preserved c.orig n c.b t) : Preserved c.orig n c.b c.b :=
      fun x live xb _ xm => fr x live xb (fun eq => by simp [eq,empty] at live) xm
    have first := ExS.ite (a := subBuild c.d fid e) (b := .skip) (bc := true) (EvE.var flag) rfl run
    rw [emit_add ne] at tail
    cases ok with
    | false =>
      obtain ⟨_,_,_,more,res⟩ := tail (ok := false) (m := mid) (vars.next false) (by simp)
        ⟨⟨pair.parent.dispose,lift pair.frame⟩,by simp⟩
      exact ⟨_,_,_,ExS.seq first (ExS.seq (ExS.ite (bc := false)
        (.land_false (.var (v := status false) (by simp)) rfl) rfl ExS.skip) more),res⟩
    | true =>
      let j := l.upd c.d (status true)
      have fl : j c.d = some (status true) := by simp [j]
      have test := itemsTest (es := es) tree.val ((vars.next true).tmp _ slot).2
      have gd := EvE.land_true (.var fl) rfl test (truthy_boolVal _)
      cases es with
      | nil =>
        have obj : Obj c.orig mid c.depth c.b (emitted fs) :=
          ⟨st,h.high,⟨_,pair.parent⟩,lift pair.frame⟩
        have temp : Temp c mid := by
          intro i eq
          have it : i = t := Option.some.inj ((eq.resolve_right (by simp [slot])).symm.trans slot)
          subst i
          exact ⟨empty,bt,Cell.ofVal tree.val tc.1 tc.2.1⟩
        obtain ⟨_,_,_,more,res⟩ := tail (m := mid) (vars.next true) fl ⟨obj,fun _ => temp⟩
        exact ⟨_,_,_,ExS.seq first (ExS.seq (ExS.ite (bc := false) gd rfl ExS.skip) more),res⟩
      | cons hd tl =>
        obtain ⟨z,out,put,clear,res⟩ := pair.take (d := c.d) (lc := j)
          (args := [.var c.dst,keyE ko,.var 4]) st (by have := short len; omega) key
          (.cons (.var (vars.next true).dest) (.cons (.const _)
            (.cons (.var ((vars.next true).tmp _ slot).2) .nil)))
        simp only [j,Locals.upd_upd] at put
        have post : StateAt c out (Write.setKey (str k) (.object (hd :: tl)) (emitted fs)) z := by
          cases z with
          | false => exact ⟨⟨res.1,lift res.2⟩,by simp⟩
          | true =>
            change Joined _ _ _ _ _ _ _ at res
            refine ⟨⟨res.stack,h.high,res.tree,lift res.frame⟩,?_⟩
            intro _ i eq
            have it : i = t := Option.some.inj ((eq.resolve_right (by simp [slot])).symm.trans slot)
            subst i
            exact ⟨empty,bt,Cell.ofVal clear tc.1 tc.2.1⟩
        obtain ⟨_,_,_,more,result⟩ := tail (vars.next z) (by simp) post
        exact ⟨_,_,_,ExS.seq first (ExS.seq (ExS.ite (bc := true) gd rfl put) more),result⟩

end GlTF.C.Proofs.Convert.Record
