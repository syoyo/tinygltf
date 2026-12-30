import GlTF.C.Proofs.T7Attributes

/-! Morph targets (348), one independent attribute map per array element. -/
namespace GlTF.C.Proofs.Convert.Record.Targets
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def countE := intE IntTy.u32 (get 40)
def condE := Expr.bin .lt (some IntTy.u32) (.var 3) countE
def itemE := Expr.load .ptr (.index (.load .ptr (get 24)) (.var 3) 8)
def sizeE := Expr.cond (.load .ptr (get 32))
  (intE IntTy.u32 (.index (.load .ptr (get 32)) (.var 3) 4)) countZero
def append := Stmt.call (some 4) 294 [.var 1,.var 2]
def fail := Stmt.seq (free 1) (ret false)
def body := Stmt.seq (.callS (some 4) 347 [itemE,sizeE,.var 2])
  (.seq (guarded 4 append) (check 4 fail))
def advance := Stmt.set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1))))
def loop := Stmt.loop (.ite condE body .brk) advance
theorem translated : loop = Gen.tg3__serialize_targets_loop0 := rfl

structure Reg (l : Locals) (p : Val) (count b t i : Nat) : Prop where
  source : l 0 = some p
  array : l 1 = some (.ptr b 0)
  temp : l 2 = some (.ptr t 0)
  index : l 3 = some (.int IntTy.u32 i)

variable {m orig ref : Mem} {l : Locals} {p : Val}
  {count b t i depth : Nat} {acc : List Value} {todo : List (List Attributes.Attr)} {ids : List Nat}

def Input (ref : Mem) (p : Val) (i : Nat) (todo : List (List Attributes.Attr)) :=
  ∀ j v, todo[j]? = some v → ∃ q, Attributes.Input ref q 0 v ∧ v.length < 4294967296 ∧
    ∀ {n : Mem} {lc : Locals}, Reads ref n → lc 0 = some p → lc 3 = some (.int IntTy.u32 (i+j)) →
    EvE Gen.prog ⟨lc,n,false⟩ itemE q ∧ EvE Gen.prog ⟨lc,n,false⟩ sizeE (.int IntTy.u32 v.length)

theorem Reg.flag (h : Reg l p count b t i) (ok : Bool) :
    Reg (l.upd 4 (status ok)) p count b t i :=
  ⟨by simp [h.source],by simp [h.array],
    by simp [h.temp],by simp [h.index]⟩

theorem Reg.next (h : Reg l p count b t i) :
    Reg (l.upd 3 (.int IntTy.u32 (i+1))) p count b t (i+1) :=
  ⟨by simp [h.source],by simp [h.array],
    by simp [h.temp],by simp⟩

theorem stop (h : Reg l p count b t i) (bm : b ≠ allocMetaBlockId)
    (bad : Failed orig m b t) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ fail (.ret (some (status false)))
      ⟨l,out,false⟩ ∧ Preserved orig out b t ∧ Tree orig out b .null [] := by
  obtain ⟨_,ex,null,keep⟩ := dispose_call bad.1 bm h.array
  exact ⟨_,ExS.seq ex (ExS.ret (EvE.const _)),(fun x live xb xt xm =>
    (keep _ live xb).trans (bad.2 _ live xb xt xm)),null⟩

theorem go (stream : Input ref p i todo) (len : Load ref p countE (.int IntTy.u32 count)) (room : depth < 65536)
    (read : Reads ref orig) (hb : stackBlockBase ≤ b) (bt : b ≠ t)
    (st : StackPrefix m depth) (tmp : Cell m t)
    (tree : Tree orig m b (.array acc) ids) (fr : Preserved orig m b t)
    (vars : Reg l p count b t i) (small : count < 4294967296)
    (bound : acc.length = i) (rem : i + todo.length = count) :
    ∃ lc out r, ExS Gen.prog ⟨l,m,false⟩ (loop) r ⟨lc,out,false⟩ ∧
      Preserved orig out b t ∧
      ((r = .normal ∧ (∃ owned, Tree orig out b (.array (acc ++ todo.map Write.wAttrs)) owned) ∧
        StackPrefix out depth ∧ lc 0 = l 0 ∧ lc 1 = l 1) ∨ (r = .ret (some (status false)) ∧ Tree orig out b .null [])) := by
  induction todo generalizing i acc ids m l with
  | nil =>
    simp at rem
    clear bound
    subst i
    have cmp : EvE Gen.prog ⟨l,m,false⟩ condE (boolVal false) := by
      have e := evalBin_lt_u32 count count small small
      rw [decide_eq_false (Nat.lt_irrefl _)] at e
      exact EvE.bin (.var vars.index) (len (read.trans (fr.reads (.inl hb) tmp.1)) vars.source) e
    exact ⟨_,_,_,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),fr,
      .inl ⟨rfl,⟨ids,by simpa using tree⟩,st,rfl,rfl⟩⟩
  | cons e rest ih =>
    simp only [List.length_cons] at rem
    have rd := read.trans (fr.reads (.inl hb) tmp.1)
    have cmp : EvE Gen.prog ⟨l,m,false⟩ condE (boolVal true) :=
      EvE.bin (.var vars.index) (len rd vars.source) (by
        rw [evalBin_lt_u32 i count (by omega) small,decide_eq_true (by omega)])
    obtain ⟨q,child,sz,addr⟩ := stream 0 e rfl
    obtain ⟨ptr,num⟩ := addr rd vars.source vars.index
    have args : EvArgs Gen.prog ⟨l,m,false⟩ [itemE,sizeE,.var 2]
        [q,.int IntTy.u32 e.length,.ptr t 0] := .cons ptr (.cons num (.cons (.var vars.temp) .nil))
    obtain ⟨ok,n,call,⟨keep,cs,item⟩,st'⟩ := Attributes.call_attrs (d := 4) child rd sz st room tmp args
    have bm := valAt_meta' tree.val
    have pair := Pair.make tree fr (.inl hb) tmp.1 bt keep item
    cases ok with
    | false =>
      obtain ⟨_,dispose,post,null⟩ := stop (vars.flag false) bm ⟨pair.parent.dispose,pair.frame⟩
      have ex : ExS Gen.prog ⟨l,m,false⟩ (body) (.ret (some (status false))) _ :=
        ExS.seq call (ExS.seq (ExS.ite (bc := false) (.var (v := status false) (by simp)) rfl ExS.skip)
          (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl dispose))
      exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),post,.inr ⟨rfl,null⟩⟩
    | true =>
      obtain ⟨z,out,push,post⟩ := pair.push (d := 4) st' (by omega)
        (vars.flag true).array (vars.flag true).temp
      have add : ExS Gen.prog ⟨l.upd 4 (status true),n,false⟩ (guarded 4 append)
          .normal ⟨(l.upd 4 (status true)).upd 4 (status z),out,false⟩ :=
        ExS.ite (bc := true) (.var (v := status true) (by simp)) rfl push
      have vs := (vars.flag true).flag z
      cases z with
      | false =>
        obtain ⟨_,dispose,last,null⟩ := stop vs bm post
        have ex : ExS Gen.prog ⟨l,m,false⟩ (body) (.ret (some (status false))) _ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl dispose))
        exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),last,.inr ⟨rfl,null⟩⟩
      | true =>
        obtain ⟨⟨owned,tree'⟩,clear,st'',fr',_⟩ := post
        let j := (l.upd 4 (status true)).upd 4 (status true)
        have ex : ExS Gen.prog ⟨l,m,false⟩ (body) .normal ⟨j,out,false⟩ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := false) (vc := boolVal false)
            (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip))
        have inc : ExS Gen.prog ⟨j,out,false⟩ advance .normal
            ⟨j.upd 3 (.int IntTy.u32 (i+1)),out,false⟩ :=
          ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var vs.index)
            (vfree_cast_u32_self i (by omega))) (EvE.const _)
            (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
            (vfree_cast_u32_self (i+1) (by omega)))
        have tail : Input ref p (i+1) rest := by
          intro j v hv
          rw [show i+1+j = i+(j+1) by omega]
          exact stream (j+1) v hv
        obtain ⟨lc,mem,r,more,fr'',res⟩ := ih tail st'' (Cell.ofVal clear tmp.1 tmp.2.1)
          tree' fr' vs.next (by simp [bound]) (by omega)
        refine ⟨_,_,_,ExS.loop_next (ExS.ite (bc := true) cmp rfl ex) (.inl rfl)
          inc more,fr'',?_⟩
        simpa using res

theorem run (src : Input ref p 0 todo) (num : Load ref p countE (.int IntTy.u32 todo.length)) (rd : Reads ref m) (small : todo.length < 4294967296)
    (st : StackPrefix m depth) (room : depth+1 < 65536) (cell : Cell m b) :
    Result m b (frameLocals [0,1] [p,.ptr b 0])
      Gen.tg3__serialize_targets.body (.array (todo.map Write.wAttrs)) := by
  let lc := frameLocals [0,1] [p,.ptr b 0]
  have cap : depth < 65536 := by omega
  let t := stackSlot depth
  let n := m.upd t zeroCell
  let j := lc.upd 2 (.ptr t 0)
  have fresh : m t = none := st.free _ (Nat.le_refl _) cap
  obtain ⟨hi,bm,buf,hm,len⟩ := cell
  have bt : b ≠ t := by intro e; rw [e,fresh] at hm; contradiction
  have par : Cell n b := ⟨hi,bm,buf,by simp [n,bt,hm],len⟩
  have tc : Cell n t := Slot st cap (by simp [zeroCell])
  have push := st.exec (p := Gen.prog) (lc := lc) (d := 2) (n := 24) cap (by decide)
  obtain ⟨blk,init,val⟩ := container .arr (lc := j) (i := 1) par rfl
  have tmp : Cell (n.upd b blk) t :=
    ⟨tc.1,tc.2.1,zeroCell,by simp [n,Ne.symm bt],by simp [zeroCell]⟩
  have tree : Tree m (n.upd b blk) b (.array []) [] := ⟨val,by simp⟩
  have fr : Preserved m (n.upd b blk) b t := by
    intro x _ xb xt _
    simp [n,xb,xt]
  have regs : Reg (j.upd 3 (.int IntTy.u32 0)) p todo.length b t 0 := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨last,out,r,ex,keep,res⟩ := go src num room rd hi bt
    (stack_upd (m := n) (b := b) (st.push cap zeroCell) (by simp [n,bt,hm]))
    tmp tree fr regs small rfl (by simp)
  have frame : Preserved m out b b := fun x live xb _ xm =>
    keep x live xb (fun e => by simp [e,fresh] at live) xm
  rcases res with ⟨rfl,⟨ids,obj⟩,_,_,_⟩ | ⟨rfl,null⟩
  · exact ⟨_,_,true,ExS.seq push (ExS.seq init (ExS.seq
      (ExS.seq (ExS.set (.cast (.const _) rfl)) ex) (ExS.ret (.const _)))),frame,ids,obj⟩
  · exact ⟨_,_,false,ExS.seq push (ExS.seq init (ExS.seq_ret
      (ExS.seq (ExS.set (.cast (.const _) rfl)) ex))),frame,[],null⟩

theorem call_targets {args : List Expr} {d : Nat} (src : Input ref p 0 todo) (num : Load ref p countE (.int IntTy.u32 todo.length)) (rd : Reads ref m)
    (small : todo.length < 4294967296) (st : StackPrefix m depth) (room : depth+1 < 65536)
    (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.ptr b 0]) :
    Called m depth b l d 348 args (.array (todo.map Write.wAttrs)) :=
  call (fn := Gen.tg3__serialize_targets) st cell ev rfl rfl (run src num rd small st room cell)

end GlTF.C.Proofs.Convert.Record.Targets
