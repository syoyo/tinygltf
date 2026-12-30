import GlTF.C.Proofs.T7Model

/-! Record arrays at the root of the model. On either failure branch
    the loop breaks with a disposable array and a false status. -/
namespace GlTF.C.Proofs.Convert.Record.Model
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

structure Kind where
  fid : Nat
  off : Nat
  stride : Nat
  key : Nat

namespace Kind
def arg (k : Kind) := Expr.index (Primitive.ptr k.off) (.var 10) k.stride
def args (k : Kind) : List Expr :=
  if k.fid = 331 then [k.arg,.var 1,.var 3,.var 8] else
  if k.fid = 340 then [k.arg,.var 1,.var 2,.var 8] else [k.arg,.var 1,.var 8]
def vs (k : Kind) (a : Scratch) (wd : Nat) (q : Val) : List Val :=
  if k.fid = 331 then [q,.int IntTy.i32 wd,.int IntTy.i32 a.buffers,.ptr a.item 0] else
  if k.fid = 340 then [q,.int IntTy.i32 wd,.int IntTy.i32 a.images,.ptr a.item 0] else
    [q,.int IntTy.i32 wd,.ptr a.item 0]

def test (k : Kind) := Expr.bin .lt (some IntTy.u32) (.var 10) (Primitive.count (k.off+8))
def push := Stmt.call (some 5) 294 [.var 7,.var 8]
def body (k : Kind) := Stmt.seq (.callS (some 5) k.fid k.args)
  (.seq (guarded 5 push) (check 5 .brk))
def advance := Stmt.set 10 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 10)) (.const (.int IntTy.u32 1))))
def loop (k : Kind) := Stmt.loop (.ite k.test k.body .brk) advance
def write (k : Kind) (dst : Nat) :=
  Stmt.ite (sectionGuard 5 k.off)
    (.seq (.call none 263 [.var 7])
      (.seq (.seq (.set 10 countZero) k.loop)
        (.ite (.var 5) (.call (some 5) 293 [.var dst,keyE k.key,.var 7]) (free 7)))) .skip
end Kind

variable {m orig ref : Mem} {l : Locals} {p : Val} {a : Scratch} {c : Ctx} {k : Kind}
  {count i : Nat} {acc todo : List Value} {ids : List Nat} {R : Val → Value → Prop}

structure Registers (c : Ctx) (a : Scratch) (l : Locals) : Prop where
  vars : Vars c l
  regs : a.regs l
  dst : c.dst = 4

theorem Registers.flag (h : Registers c a l) (ok : Bool) :
    Registers c a (l.upd 5 (status ok)) := by
  have ev := h.vars.next ok
  rw [show c.d = 5 by simp [Ctx.d,h.dst]] at ev
  exact ⟨ev,by simpa [Scratch.regs] using h.regs,h.dst⟩

theorem Registers.next (h : Registers c a l) (i : Nat) :
    Registers c a (l.upd 10 (.int IntTy.u32 i)) := by
  obtain ⟨v,rg,ed⟩ := h
  refine ⟨⟨by simp [v.input],by simp [v.wd],?_,by simp [ed],?_,?_⟩,
    by simpa [Scratch.regs] using rg,ed⟩
  · rw [Locals.upd_ne _ _ (by omega)]; exact v.dest
  · intro t e; have := (v.tmp t e).1; omega
  · refine .inr (.inr ⟨ed,?_⟩)
    intro s eq
    rcases v.range with e | e | ⟨_,regs⟩
    · omega
    · omega
    simpa [Scratch.regs] using regs s eq

def Rows (c : Ctx) (k : Kind) (R : Val → Value → Prop) (i : Nat) (vs : List Value) :=
  ∀ j v, vs[j]? = some v → ∃ q, R q v ∧ ∀ {n : Mem} {lc : Locals}, Reads c.orig n →
    lc 0 = some c.p → lc 10 = some (.int IntTy.u32 (i+j)) →
    EvE Gen.prog ⟨lc,n,false⟩ k.arg q

def Writer (c : Ctx) (a : Scratch) (k : Kind) (R : Val → Value → Prop) :=
  ∀ ⦃q v n l⦄, R q v → Reads c.orig n → StackPrefix n c.depth → Cell n a.item →
    EvArgs Gen.prog ⟨l,n,false⟩ k.args (k.vs a c.wd q) →
    Called n c.depth a.item l 5 k.fid k.args v

theorem Registers.args {q : Val} (h : Registers c a l) (ev : EvE Gen.prog ⟨l,m,false⟩ k.arg q) :
    EvArgs Gen.prog ⟨l,m,false⟩ k.args (k.vs a c.wd q) := by
  unfold Kind.args Kind.vs
  split
  · exact .cons ev (.cons (.var h.vars.wd) (.cons (.var h.regs.2.1) (.cons (.var h.regs.2.2.2) .nil)))
  split
  · exact .cons ev (.cons (.var h.vars.wd) (.cons (.var h.regs.1) (.cons (.var h.regs.2.2.2) .nil)))
  exact .cons ev (.cons (.var h.vars.wd) (.cons (.var h.regs.2.2.2) .nil))

def Finished (c : Ctx) (a : Scratch) (orig out : Mem) (vs : List Value) (ok : Bool) :=
  if ok then (∃ ids, Tree orig out a.array (.array vs) ids) ∧
    StackPrefix out c.depth ∧ Cell out a.item
  else Disposable orig out a.array

theorem loopRun (stream : Rows c k R i todo) (writer : Writer c a k R)
    (len : Load c.orig c.p (Primitive.count (k.off+8)) (.int IntTy.u32 count))
    (rd : Reads c.orig orig) (hi : stackBlockBase ≤ a.array) (bt : a.array ≠ a.item)
    (st : StackPrefix m c.depth) (tmp : Cell m a.item)
    (tree : Tree orig m a.array (.array acc) ids) (fr : Preserved orig m a.array a.item)
    (reg : Registers c a l) (index : l 10 = some (.int IntTy.u32 i))
    (flag : l 5 = some (status true)) (small : count < 4294967296)
    (size : acc.length = i) (rem : i+todo.length = count) :
    ∃ lc out ok, ExS Gen.prog ⟨l,m,false⟩ k.loop .normal ⟨lc,out,false⟩ ∧
      Registers c a lc ∧ lc 9 = l 9 ∧ lc 5 = some (status ok) ∧ Preserved orig out a.array a.item ∧
      Finished c a orig out (acc ++ todo) ok := by
  induction todo generalizing i acc ids m l with
  | nil =>
    simp at rem
    clear size
    subst i
    have cmp : EvE Gen.prog ⟨l,m,false⟩ k.test (boolVal false) := by
      have e := evalBin_lt_u32 count count small small
      rw [decide_eq_false (Nat.lt_irrefl _)] at e
      exact EvE.bin (.var index) (len (rd.trans (fr.reads (.inl hi) tmp.1)) reg.vars.input) e
    exact ⟨_,_,true,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),reg,rfl,flag,fr,
      ⟨ids,by simpa using tree⟩,st,tmp⟩
  | cons e rest ih =>
    simp only [List.length_cons] at rem
    have read := rd.trans (fr.reads (.inl hi) tmp.1)
    have cmp : EvE Gen.prog ⟨l,m,false⟩ k.test (boolVal true) :=
      EvE.bin (.var index) (len read reg.vars.input) (by
        rw [evalBin_lt_u32 i count (by omega) small,decide_eq_true (by omega)])
    obtain ⟨q,child,addr⟩ := stream 0 e rfl
    obtain ⟨ok,n,call,⟨keep,cs,item⟩,st'⟩ :=
      writer child read st tmp (reg.args (addr read reg.vars.input index))
    have pair := Pair.make tree fr (.inl hi) tmp.1 bt keep item
    cases ok with
    | false =>
      have ex : ExS Gen.prog ⟨l,m,false⟩ k.body .brk _ :=
        ExS.seq call (ExS.seq (ExS.ite (bc := false) (.var (v := status false) (by simp)) rfl ExS.skip)
          (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl ExS.brk))
      exact ⟨_,_,false,ExS.loop_brk (ExS.ite (bc := true) cmp rfl ex),reg.flag false,by simp,by simp,
        pair.frame,pair.parent.dispose⟩
    | true =>
      have vars := reg.flag true
      obtain ⟨z,out,push,post⟩ := pair.push (d := 5) st' (by omega) vars.regs.2.2.1 vars.regs.2.2.2
      have add : ExS Gen.prog ⟨l.upd 5 (status true),n,false⟩ (guarded 5 Kind.push)
          .normal ⟨(l.upd 5 (status true)).upd 5 (status z),out,false⟩ :=
        ExS.ite (bc := true) (.var (v := status true) (by simp)) rfl push
      cases z with
      | false =>
        have ex : ExS Gen.prog ⟨l,m,false⟩ k.body .brk _ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl ExS.brk))
        exact ⟨_,_,false,ExS.loop_brk (ExS.ite (bc := true) cmp rfl ex),vars.flag false,by simp,by simp,
          post.2,post.1⟩
      | true =>
        obtain ⟨⟨owned,tree'⟩,clear,st'',fr',_⟩ := post
        let j := (l.upd 5 (status true)).upd 5 (status true)
        have ex : ExS Gen.prog ⟨l,m,false⟩ k.body .normal ⟨j,out,false⟩ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := false) (vc := boolVal false)
            (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip))
        have inc : ExS Gen.prog ⟨j,out,false⟩ Kind.advance .normal
            ⟨j.upd 10 (.int IntTy.u32 (i+1)),out,false⟩ :=
          ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var (by simp [j,index]))
            (vfree_cast_u32_self i (by omega))) (EvE.const _)
            (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
            (vfree_cast_u32_self (i+1) (by omega)))
        have tail : Rows c k R (i+1) rest := by
          intro j v hv
          rw [show i+1+j = i+(j+1) by omega]
          exact stream (j+1) v hv
        obtain ⟨lc,mem,ok,more,rg,nine,fl,fr'',res⟩ := ih tail st'' (Cell.ofVal clear tmp.1 tmp.2.1)
          tree' fr' ((vars.flag true).next (i+1)) (by simp) (by simp) (by simp [size]) (by omega)
        exact ⟨_,_,ok,ExS.loop_next (ExS.ite (bc := true) cmp rfl ex) (.inl rfl)
          inc more,rg,by simpa [j] using nine,fl,fr'',by simpa using res⟩

variable {n : Mem} {es : Entries} {name : String} {ok : Bool}

def commit (k : Kind) :=
  Stmt.ite (.var 5) (.call (some 5) 293 [.var 4,keyE k.key,.var 7]) (free 7)

structure Slots (c : Ctx) (a : Scratch) : Prop where
  layout : c.scratch = some a
  none : c.tmp = none
  dst : c.dst = 4
  distinct : a.array ≠ a.item

theorem commitArray (slots : Slots c a) (h : Obj c.orig m c.depth c.b es)
    (tmp : Temp c m) (reg : Registers c a l) (fl : l 5 = some (status ok))
    (ky : key c.orig k.key name) (size : 24*(es.length+1) < 18446744073709551616)
    (fr : Preserved m n a.array a.item) (done : Finished c a m n todo ok) :
    Action c n l (commit k) (Write.setKey (str name) (.array todo) es) := by
  obtain ⟨ae,ba,ac⟩ := tmp a.array (.inr ⟨slots.none,a,slots.layout,.inl rfl⟩)
  obtain ⟨ie,bi,ic⟩ := tmp a.item (.inr ⟨slots.none,a,slots.layout,.inr rfl⟩)
  obtain ⟨ys,obj⟩ := h.tree
  have d : c.d = 5 := by simp [Ctx.d,slots.dst]
  cases ok with
  | false =>
    obtain ⟨out,dispose,_,keep⟩ := dispose_call done (Nat.ne_of_lt ac.2.1) reg.regs.2.2.1
    have preserve (x : Nat) (live : (m x).isSome) (xa : x ≠ a.array) (xi : x ≠ a.item)
        (xm : x ≠ allocMetaBlockId) : out x = m x :=
      (keep x live xa).trans (fr x live xa xi xm)
    have par : Tree c.orig out c.b (.object es) ys := by
      refine ⟨obj.val.congr (preserve _ h.live ba bi (valAt_meta' obj.val)) ?_,obj.fresh⟩
      intro x hx
      have low := (obj.fresh _ hx).1
      exact preserve _ (obj.val.ids_live _ hx) (Nat.ne_of_lt (Nat.lt_of_lt_of_le low ac.1))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le low ic.1)) (lowMeta low)
    refine ⟨false,out,?_,⟨par.dispose,?_⟩,by simp⟩
    · rw [skipFlag (c := c) (ok := false) (by rw [d]; exact fl)]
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
    have h' : Obj c.orig mid c.depth c.b es := by
      refine ⟨stack_upd h.stack ?_,h.high,⟨ys,obj.keep high bi upd⟩,?_⟩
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
    have dest := reg.vars.dest
    rw [slots.dst] at dest
    obtain ⟨_,parent⟩ := h'.tree
    have pair := Pair.make parent (fun x live xb _ => h'.frame x live xb xb)
      (.inl h.high) ac'.1 ba frame arr
    obtain ⟨z,out,take,clear,res⟩ := pair.take (d := 5) (lc := l)
      (args := [.var 4,keyE k.key,.var 7]) st size ky
      (.cons (.var dest) (.cons (.const _) (.cons (.var reg.regs.2.2.1) .nil)))
    refine ⟨z,out,?_,?_⟩
    · rw [d]; exact ExS.ite (bc := true) (.var fl) rfl take
    have lift (pres : Preserved c.orig out c.b a.array) : Preserved c.orig out c.b c.b :=
      fun x live xb _ xm => pres x live xb (fun e => by simp [e,ae] at live) xm
    cases z with
    | false => exact ⟨⟨res.1,lift res.2⟩,by simp⟩
    | true =>
      change Joined _ _ _ _ _ _ _ at res
      refine ⟨⟨res.stack,h.high,res.tree,lift res.frame⟩,?_⟩
      intro _ i eq
      have which : i = a.array ∨ i = a.item := by simpa [slots.none,slots.layout] using eq
      rcases which with rfl | rfl
      · exact ⟨ae,ba,Cell.ofVal clear ac.1 ac.2.1⟩
      · exact ⟨ie,bi,high,bound,blk,(res.above _ high (Ne.symm bi)
          (Ne.symm slots.distinct) (Nat.ne_of_lt bound)).trans hb,len⟩

def SectionInput (c : Ctx) (k : Kind) (R : Val → Value → Prop) (vs : List Value) :=
  Primitive.Present c.orig c.p k.off (k.off+8) vs.length (fun _ => Rows c k R 0 vs)

theorem sectionTail {α : Type} {xs : List α} {f : α → Value} {fs : Fields} {r : Stmt} {w : Value}
    (slots : Slots c a) (ky : key c.orig k.key name)
    (src : SectionInput c k R (xs.map f)) (writer : Writer c a k R)
    (ne : str name ∉ names fs) (size : fs.length ≤ 32)
    (tail : Tail c (emitted (add fs name (Write.oList f xs))) r w) :
    Tail c (emitted fs) (.seq (k.write 4) r) w := by
  intro l m ok vars flag state
  have d : c.d = 5 := by simp [Ctx.d,slots.dst]
  have skip (ev : EvE Gen.prog ⟨l,m,false⟩ (sectionGuard 5 k.off) (boolVal false))
      (post : StateAt c m (emitted (add fs name (Write.oList f xs))) ok) :
      End c m l (.seq (k.write 4) r) w := by
    obtain ⟨_,_,_,ex,res⟩ := tail vars flag post
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) ev rfl ExS.skip) ex,res⟩
  have fl : l 5 = some (status ok) := by rw [← d]; exact flag
  cases ok with
  | false => exact skip (.land_false (.land_false (.var fl) rfl) rfl) ⟨state.1,by simp⟩
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have tmp := state.2 rfl
    have omitted (nil : (xs.map f).length = 0) :
        StateAt c m (emitted (add fs name (Write.oList f xs))) true := by
      have eq : xs = [] := by simpa using nil
      simpa [eq,Write.oList,add,emitted] using state
    rcases src with ⟨nil,ptr⟩ | ⟨sb,off,ptr,num,small,rows⟩
    · exact skip (.land_false (.land_true (.var fl) rfl (ptr h.reads vars.input) rfl) rfl) (omitted nil)
    have cmp := Primitive.test (c := c) num small h.reads vars.input
    have test := EvE.land_true (.land_true (.var fl) rfl (ptr h.reads vars.input) rfl)
      rfl cmp (truthy_boolVal _)
    by_cases nz : (xs.map f).length > 0
    · rw [decide_eq_true nz] at test
      have rg : Registers c a l := by
        rcases vars.range with e | e | ⟨ed,regs⟩
        · simp [slots.dst] at e
        · simp [slots.dst] at e
        exact ⟨vars,regs a slots.layout,ed⟩
      obtain ⟨_,_,ac⟩ := tmp a.array (.inr ⟨slots.none,a,slots.layout,.inl rfl⟩)
      obtain ⟨_,_,ic⟩ := tmp a.item (.inr ⟨slots.none,a,slots.layout,.inr rfl⟩)
      obtain ⟨blk,init,val⟩ := container .arr ac rg.regs.2.2.1
      have st : StackPrefix (m.upd a.array blk) c.depth := stack_upd h.stack (by
        obtain ⟨_,_,_,hm,_⟩ := ac; simp [hm])
      have cell : Cell (m.upd a.array blk) a.item := by
        obtain ⟨lo,ub,buf,hm,len⟩ := ic
        exact ⟨lo,ub,buf,(Mem.upd_ne _ _ (Ne.symm slots.distinct)).trans hm,len⟩
      have tree : Tree m (m.upd a.array blk) a.array (.array []) [] := ⟨val,by simp⟩
      have fr : Preserved m (m.upd a.array blk) a.array a.item := fun _ _ xa _ _ => by simp [xa]
      obtain ⟨lc,n,z,loop,reg,_,fl',keep,post⟩ := loopRun rows writer num h.reads ac.1 slots.distinct
        st cell tree fr (rg.next 0) (by simp) (by simp [fl]) small rfl (by simp)
      have bound : (emitted fs).length ≤ 32 := Nat.le_trans (List.length_filterMap_le _ _) size
      have act := commitArray slots h tmp reg fl' ky (by omega) keep post
      have nonempty : xs ≠ [] := List.ne_nil_of_length_pos (by simpa using nz)
      rw [emit_add ne,Write.oList,ite_eq_right nonempty] at tail
      obtain ⟨ok,mid,finish,after⟩ := act
      obtain ⟨_,_,_,more,res⟩ := tail (reg.vars.next ok) (by simp) after
      exact ⟨_,_,_,ExS.seq (ExS.ite (bc := true) test rfl (ExS.seq init
        (ExS.seq (ExS.seq (ExS.set (.cast (.const _) rfl)) loop) finish))) more,res⟩
    · rw [decide_eq_false nz] at test
      exact skip test (omitted (by omega))

end GlTF.C.Proofs.Convert.Record.Model
