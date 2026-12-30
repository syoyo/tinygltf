import GlTF.C.Proofs.T7Sections

/-! Assemble a model array under an existing extension object. -/
namespace GlTF.C.Proofs.Convert.Record.Model
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {m orig ref : Mem} {l : Locals} {p : Val} {a : Scratch} {c : Ctx} {k : Kind}
  {count i : Nat} {acc todo : List Value} {ids : List Nat} {R : Val → Value → Prop}

variable {n : Mem} {es : Entries} {name : String} {ok : Bool}

def childCommit (k : Kind) :=
  Stmt.ite (.var 5) (.call (some 5) 293 [.var 9,keyE k.key,.var 7]) (free 7)

theorem commitChild {vp : Nat} (slots : Slots c a) (h : Part ref m c.depth vp es)
    (low : vp < stackBlockBase) (dst : l 9 = some (.ptr vp 0))
    (empty : ∀ x, stackBlockBase ≤ x → x ≠ c.b → c.orig x = none → ref x = none)
    (tmp : Temp c m) (reg : Registers c a l) (fl : l 5 = some (status ok))
    (ky : key ref k.key name) (size : 24*(es.length+1) < 18446744073709551616)
    (fr : Preserved m n a.array a.item) (done : Finished c a m n todo ok) :
    ∃ z out, ExS Gen.prog ⟨l,n,false⟩ (childCommit k) .normal ⟨l.upd 5 (status z),out,false⟩ ∧
      PartDone ref out c.depth vp (Write.setKey (str name) (.array todo) es) z ∧
      (z = true → Temp c out) := by
  obtain ⟨ae0,ba0,ac⟩ := tmp a.array (.inr ⟨slots.none,a,slots.layout,.inl rfl⟩)
  obtain ⟨ie0,bi0,ic⟩ := tmp a.item (.inr ⟨slots.none,a,slots.layout,.inr rfl⟩)
  have ae := empty a.array ac.1 ba0.symm ae0
  have ie := empty a.item ic.1 bi0.symm ie0
  have ba := Nat.ne_of_lt (Nat.lt_of_lt_of_le low ac.1)
  have bi := Nat.ne_of_lt (Nat.lt_of_lt_of_le low ic.1)
  obtain ⟨ys,obj⟩ := h.tree
  have d : c.d = 5 := by simp [Ctx.d,slots.dst]
  cases ok with
  | false =>
    obtain ⟨out,dispose,_,keep⟩ := dispose_call done (Nat.ne_of_lt ac.2.1) reg.regs.2.2.1
    have preserve (x : Nat) (live : (m x).isSome) (xa : x ≠ a.array) (xi : x ≠ a.item)
        (xm : x ≠ allocMetaBlockId) : out x = m x :=
      (keep x live xa).trans (fr x live xa xi xm)
    have par : Tree ref out vp (.object es) ys := by
      refine ⟨obj.val.congr (preserve _ h.live ba bi (valAt_meta' obj.val)) ?_,obj.fresh⟩
      intro x hx
      have low := (obj.fresh _ hx).1
      exact preserve _ (obj.val.ids_live _ hx) (Nat.ne_of_lt (Nat.lt_of_lt_of_le low ac.1))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le low ic.1)) (lowMeta low)
    refine ⟨false,out,?_,⟨par.dispose,?_⟩,by simp⟩
    · have eq := skipFlag (c := c) (l := l) (ok := false) (by rw [d]; exact fl)
      rw [d] at eq
      rw [eq]
      exact ExS.ite (bc := false) (.var fl) rfl dispose
    · intro x live xb _ xm
      have old := h.frame x live xb xb xm
      exact (preserve x (by rw [old]; exact live) (fun e => by simp [e,ae] at live)
        (fun e => by simp [e,ie] at live) xm).trans old
  | true =>
    obtain ⟨⟨owned,tree⟩,st,cell⟩ := done
    obtain ⟨high,bound,blk,hb,len⟩ := cell
    let mid := m.upd a.item blk
    have upd : Preserved m mid a.item a.item := fun _ _ xi _ _ => by simp [mid,xi]
    have h' : Part ref mid c.depth vp es := by
      refine ⟨stack_upd h.stack ?_,h.base,⟨ys,obj.keep high bi upd⟩,?_⟩
      · obtain ⟨_,_,_,hm,_⟩ := ic; simp [hm]
      · intro x live xb _ xm
        have xi : x ≠ a.item := fun e => by simp [e,ie] at live
        exact (Mem.upd_ne _ _ xi).trans (h.frame x live xb xb xm)
    have ac' : Cell mid a.array := by
      obtain ⟨lo,ub,buf,hm,space⟩ := ac
      exact ⟨lo,ub,buf,(Mem.upd_ne _ _ slots.distinct).trans hm,space⟩
    have frame : Preserved mid n a.array a.array := by
      intro x live xa _ xm
      by_cases e : x = a.item
      · simp [e,hb,mid]
      have old : mid x = m x := Mem.upd_ne _ _ e
      rw [old] at live ⊢
      exact fr x live xa e xm
    have arr : Tree mid n a.array (.array todo) owned := by
      refine ⟨tree.val,?_⟩
      intro x hx
      obtain ⟨low,empty⟩ := tree.fresh x hx
      exact ⟨low,(Mem.upd_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le low high))).trans empty⟩
    obtain ⟨_,parent⟩ := h'.tree
    have pair := Pair.make parent (fun x live xb _ => h'.frame x live xb xb)
      h.base ac'.1 ba frame arr
    obtain ⟨z,out,take,clear,res⟩ := pair.take (d := 5) (lc := l)
      (args := [.var 9,keyE k.key,.var 7]) st size ky
      (.cons (.var dst) (.cons (.const _) (.cons (.var reg.regs.2.2.1) .nil)))
    refine ⟨z,out,?_,?_⟩
    · exact ExS.ite (bc := true) (.var fl) rfl take
    have lift (pres : Preserved ref out vp a.array) : Preserved ref out vp vp :=
      fun x live xb _ xm => pres x live xb (fun e => by simp [e,ae] at live) xm
    cases z with
    | false => exact ⟨⟨res.1,lift res.2⟩,by simp⟩
    | true =>
      change Joined _ _ _ _ _ _ _ at res
      refine ⟨⟨res.stack,h.base,res.tree,lift res.frame⟩,?_⟩
      intro _ i eq
      have which : i = a.array ∨ i = a.item := by simpa [slots.none,slots.layout] using eq
      rcases which with rfl | rfl
      · exact ⟨ae0,ba0,Cell.ofVal clear ac.1 ac.2.1⟩
      · exact ⟨ie0,bi0,high,bound,blk,(res.above _ high (Ne.symm bi)
          (Ne.symm slots.distinct) (Nat.ne_of_lt bound)).trans hb,len⟩

theorem childRun {vp : Nat} {sb off : Nat}
    (slots : Slots c a) (reg : Registers c a l) (fl : l 5 = some (status true))
    (dst : l 9 = some (.ptr vp 0)) (low : vp < stackBlockBase)
    (h : Part ref m c.depth vp es) (rd : Reads c.orig ref)
    (empty : ∀ x, stackBlockBase ≤ x → x ≠ c.b → c.orig x = none → ref x = none)
    (tmp : Temp c m) (ky : key c.orig k.key name) (size : 24*(es.length+1) < 18446744073709551616)
    (ptr : Load c.orig c.p (Primitive.ptr k.off) (.ptr sb off))
    (num : Load c.orig c.p (Primitive.count (k.off+8)) (.int IntTy.u32 todo.length))
    (small : todo.length < 4294967296) (nz : todo.length > 0)
    (rows : Rows c k R 0 todo) (writer : Writer c a k R) :
    ∃ loc out z, ExS Gen.prog ⟨l,m,false⟩ (k.write 9) .normal ⟨loc,out,false⟩ ∧
      Vars c loc ∧ loc 5 = some (status z) ∧
      PartDone ref out c.depth vp (Write.setKey (str name) (.array todo) es) z ∧
      (z = true → Temp c out) := by
  have read := rd.trans h.reads
  have cmp := Primitive.test (c := c) num small read reg.vars.input
  have test := EvE.land_true (.land_true (.var fl) rfl (ptr read reg.vars.input) rfl)
    rfl cmp (truthy_boolVal _)
  rw [decide_eq_true nz] at test
  obtain ⟨_,_,ac⟩ := tmp a.array (.inr ⟨slots.none,a,slots.layout,.inl rfl⟩)
  obtain ⟨_,_,ic⟩ := tmp a.item (.inr ⟨slots.none,a,slots.layout,.inr rfl⟩)
  obtain ⟨blk,init,val⟩ := container .arr ac reg.regs.2.2.1
  have st : StackPrefix (m.upd a.array blk) c.depth := stack_upd h.stack (by
    obtain ⟨_,_,_,hm,_⟩ := ac; simp [hm])
  have cell : Cell (m.upd a.array blk) a.item := by
    obtain ⟨lo,ub,buf,hm,len⟩ := ic
    exact ⟨lo,ub,buf,(Mem.upd_ne _ _ (Ne.symm slots.distinct)).trans hm,len⟩
  have tree : Tree m (m.upd a.array blk) a.array (.array []) [] := ⟨val,by simp⟩
  have fr : Preserved m (m.upd a.array blk) a.array a.item := fun _ _ xa _ _ => by simp [xa]
  obtain ⟨lc,n,z,loop,reg2,nine,fl',keep,post⟩ := loopRun rows writer num read ac.1 slots.distinct
    st cell tree fr (reg.next 0) (by simp) (by simp [fl]) small rfl (by simp)
  obtain ⟨ok,mid,finish,after,clear⟩ := commitChild slots h low (nine.trans (by simpa using dst))
    empty tmp reg2 fl' (Key.transfer ky rd) size keep post
  exact ⟨_,_,_,ExS.ite (bc := true) test rfl (ExS.seq init
    (ExS.seq (ExS.seq (ExS.set (.cast (.const _) rfl)) loop) finish)),
    (reg2.flag ok).vars,by simp,after,clear⟩

end GlTF.C.Proofs.Convert.Record.Model
