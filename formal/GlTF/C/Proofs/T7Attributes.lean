import GlTF.C.Proofs.T7Series

/-! Attribute maps (347). The last occurrence of a key replaces its
    earlier value. The input supplies read-only keys and integer fields. -/
namespace GlTF.C.Proofs.Convert.Record.Attributes
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev Attr := Bytes × Int32
def putAttr (es : Entries) (x : Attr) := Write.setKey x.1 (Write.i32 x.2) es
def test := Expr.bin .lt (some IntTy.u32) (.var 4) (.var 1)
def pairE := Expr.index (.var 0) (.var 4) 24
def data := Expr.load .ptr (.field (.field pairE 0) 0)
def nameE := Expr.cond data data (.const (.ptr 4096 5375))
def lenE := Expr.cast IntTy.u64 (.cond data (intE IntTy.u32 (.field (.field pairE 0) 8)) countZero)
def valueE := intE IntTy.i32 (.field pairE 16)
def fail := Stmt.seq (free 2) (ret false)
def body := Stmt.seq (.call none 260 [.var 3,.cast IntTy.i64 valueE])
  (.seq (.call (some 5) 267 [.var 2,nameE,lenE,.var 3]) (check 5 (.seq (free 3) fail)))
def next := Stmt.set 4 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 4)) (.const (.int IntTy.u32 1))))
def loop := Stmt.loop (.ite test body .brk) next
theorem translated : loop = Gen.tg3__serialize_attributes_loop0 := rfl

structure Reg (l : Locals) (p : Val) (count b t i : Nat) : Prop where
  source : l 0 = some p
  length : l 1 = some (.int IntTy.u32 count)
  obj : l 2 = some (.ptr b 0)
  temp : l 3 = some (.ptr t 0)
  index : l 4 = some (.int IntTy.u32 i)

variable {m orig ref : Mem} {l : Locals} {p : Val}
  {count b t i depth : Nat} {acc : Entries} {todo : List Attr} {ids : List Nat}

def Input (m : Mem) (p : Val) (i : Nat) (xs : List Attr) :=
  ∀ j e, xs[j]? = some e → ∃ kb ko, Slice m kb ko e.1 ∧ e.1 ≠ [] ∧
    ∀ {n : Mem} {lc : Locals}, Reads m n → lc 0 = some p → lc 4 = some (.int IntTy.u32 (i+j)) →
      EvE Gen.prog ⟨lc,n,false⟩ valueE (.int IntTy.i32 (wrap32 e.2)) ∧
      EvE Gen.prog ⟨lc,n,false⟩ nameE (.ptr kb ko) ∧
      EvE Gen.prog ⟨lc,n,false⟩ lenE (.int IntTy.u64 e.1.length)

theorem bound (es : Entries) (x : Attr) : (putAttr es x).length ≤ es.length+1 := by
  unfold putAttr
  induction es with
  | nil => simp [Write.setKey]
  | cons a as ih =>
    simp only [Write.setKey,List.length_cons]
    split <;> simp <;> omega

theorem go (stream : Input ref p i todo) (read : Reads ref orig)
    (hb : stackBlockBase ≤ b) (bt : b ≠ t) (st : StackPrefix m depth) (tmp : Cell m t)
    (tree : Tree orig m b (.object acc) ids) (fr : Preserved orig m b t)
    (vars : Reg l p count b t i) (small : count < 4294967296)
    (size : acc.length ≤ i) (rem : i + todo.length = count) :
    ∃ lc out r, ExS Gen.prog ⟨l,m,false⟩ loop r ⟨lc,out,false⟩ ∧ Preserved orig out b t ∧
      ((r = .normal ∧ ∃ owned, Tree orig out b (.object (todo.foldl putAttr acc)) owned) ∨
       (r = .ret (some (status false)) ∧ Tree orig out b .null [])) := by
  induction todo generalizing i acc ids m l with
  | nil =>
    simp at rem
    subst i
    have cmp : EvE Gen.prog ⟨l,m,false⟩ test (boolVal false) := by
      have e := evalBin_lt_u32 count count small small
      rw [decide_eq_false (Nat.lt_irrefl _)] at e
      exact EvE.bin (.var vars.index) (.var vars.length) e
    exact ⟨_,_,_,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),fr,.inl ⟨rfl,ids,tree⟩⟩
  | cons e rest ih =>
    simp only [List.length_cons] at rem
    have rd := read.trans (fr.reads (.inl hb) tmp.1)
    have cmp : EvE Gen.prog ⟨l,m,false⟩ test (boolVal true) :=
      EvE.bin (.var vars.index) (.var vars.length) (by
        rw [evalBin_lt_u32 i count (by omega) small,decide_eq_true (by omega)])
    obtain ⟨kb,ko,slice,ne,fields⟩ := stream 0 e rfl
    have cast : EvE Gen.prog ⟨l,m,false⟩ (.cast IntTy.i64 valueE)
        (.int IntTy.i64 (IntTy.i64.wrap e.2.toInt)) :=
      .cast (fields rd vars.source vars.index).1 (by rw [← toInt_i32_wrap32' e.2]; rfl)
    obtain ⟨blk,init,hv⟩ := scalar (.int e.2.toInt) tmp vars.temp cast
    let n := m.upd t blk
    have keep : Preserved m n t t := fun x _ xt _ _ => by simp [n,xt]
    have item : Tree m n t (Write.i32 e.2) [] := ⟨hv,by simp⟩
    have pair := Pair.make tree fr (.inl hb) tmp.1 bt keep item
    have read' := read.trans (pair.frame.reads (.inl hb) tmp.1)
    obtain ⟨_,name,len⟩ := fields read' vars.source vars.index
    obtain ⟨buf,hm,sz,bytes⟩ := slice.data
    have old : (ref kb).isSome := by simp [hm]
    have live : (orig kb).isSome := by rw [read kb slice.low old]; exact old
    have src : Slice n kb ko e.1 :=
      { slice with data := ⟨_,(read' kb slice.low old).trans hm,sz,bytes⟩ }
    have stack : StackPrefix n depth := stack_upd st (by
      obtain ⟨_,_,_,h,_⟩ := tmp
      simp [h])
    obtain ⟨z,out,add,res⟩ := pair.setN (d := 5) stack (by omega) src live (.inl ne)
      (.var vars.obj) name len vars.temp (by decide)
    cases z with
    | false =>
      obtain ⟨last,freeItem,bad,_⟩ := res
      have obj : (l.upd 5 (status false)) 2 = some (.ptr b 0) := by simp [vars.obj]
      obtain ⟨_,dispose,null,kept⟩ := dispose_call bad.1 (valAt_meta' tree.val) obj
      have ex : ExS Gen.prog ⟨l,m,false⟩ body (.ret (some (status false))) _ :=
        ExS.seq init (ExS.seq add (ExS.ite (bc := true) (vc := boolVal true)
          (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl
          (ExS.seq freeItem (ExS.seq dispose (ExS.ret (.const _))))))
      exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),
        fun x live xb xt xm => (kept _ live xb).trans (bad.2 _ live xb xt xm),.inr ⟨rfl,null⟩⟩
    | true =>
      obtain ⟨⟨owned,tree'⟩,clear,st',fr',_⟩ := res
      let j := l.upd 5 (status true)
      have ex : ExS Gen.prog ⟨l,m,false⟩ body .normal ⟨j,out,false⟩ :=
        ExS.seq init (ExS.seq add (ExS.ite (bc := false) (vc := boolVal false)
          (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip))
      have inc : ExS Gen.prog ⟨j,out,false⟩ next .normal
          ⟨j.upd 4 (.int IntTy.u32 (i+1)),out,false⟩ :=
        ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var (by simp [j,vars.index]))
          (vfree_cast_u32_self i (by omega))) (EvE.const _)
          (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
          (vfree_cast_u32_self (i+1) (by omega)))
      have tail : Input ref p (i+1) rest := by
        intro j v hv
        rw [show i+1+j = i+(j+1) by omega]
        exact stream (j+1) v hv
      have regs : Reg (j.upd 4 (.int IntTy.u32 (i+1))) p count b t (i+1) :=
        ⟨by simp [j,vars.source],by simp [j,vars.length],by simp [j,vars.obj],
          by simp [j,vars.temp],by simp⟩
      have len' : (putAttr acc e).length ≤ i+1 := Nat.le_trans (bound acc e) (by omega)
      obtain ⟨_,_,_,more,fr'',post⟩ := ih tail st' (Cell.ofVal clear tmp.1 tmp.2.1)
        tree' fr' regs len' (by omega)
      exact ⟨_,_,_,ExS.loop_next (ExS.ite (bc := true) cmp rfl ex) (.inl rfl) inc more,fr'',post⟩

theorem run (src : Input ref p 0 todo) (rd : Reads ref m) (small : todo.length < 4294967296)
    (st : StackPrefix m depth) (room : depth < 65536) (cell : Cell m b) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.u32 todo.length,.ptr b 0])
      Gen.tg3__serialize_attributes.body (Write.wAttrs todo) := by
  let lc := frameLocals [0,1,2] [p,.int IntTy.u32 todo.length,.ptr b 0]
  let t := stackSlot depth
  let n := m.upd t zeroCell
  let j := lc.upd 3 (.ptr t 0)
  have fresh : m t = none := st.free _ (Nat.le_refl _) room
  obtain ⟨hi,bm,buf,hm,len⟩ := cell
  have bt : b ≠ t := by intro e; rw [e,fresh] at hm; contradiction
  have par : Cell n b := ⟨hi,bm,buf,by simp [n,bt,hm],len⟩
  have tc : Cell n t := Slot st room (by simp [zeroCell])
  have push := st.exec (p := Gen.prog) (lc := lc) (d := 3) (n := 24) room (by decide)
  obtain ⟨blk,init,val⟩ := container .obj (lc := j) (i := 2) par rfl
  have tmp : Cell (n.upd b blk) t :=
    ⟨tc.1,tc.2.1,zeroCell,by simp [n,Ne.symm bt],by simp [zeroCell]⟩
  have tree : Tree m (n.upd b blk) b (.object []) [] := ⟨val,by simp⟩
  have fr : Preserved m (n.upd b blk) b t := by
    intro x _ xb xt _
    simp [n,xb,xt]
  have regs : Reg (j.upd 4 (.int IntTy.u32 0)) p todo.length b t 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨last,out,r,ex,keep,res⟩ := go src rd hi bt
    (stack_upd (m := n) (b := b) (st.push room zeroCell) (by simp [n,bt,hm]))
    tmp tree fr regs small (by simp) (by simp)
  have frame : Preserved m out b b := fun x live xb _ xm =>
    keep x live xb (fun e => by simp [e,fresh] at live) xm
  rcases res with ⟨rfl,ids,obj⟩ | ⟨rfl,null⟩
  · exact ⟨_,_,true,ExS.seq push (ExS.seq init (ExS.seq
      (ExS.seq (ExS.set (.cast (.const _) rfl)) ex) (ExS.ret (.const _)))),frame,ids,obj⟩
  · exact ⟨_,_,false,ExS.seq push (ExS.seq init (ExS.seq_ret
      (ExS.seq (ExS.set (.cast (.const _) rfl)) ex))),frame,[],null⟩

theorem call_attrs {args : List Expr} {d : Nat} (src : Input ref p 0 todo) (rd : Reads ref m)
    (small : todo.length < 4294967296) (st : StackPrefix m depth) (room : depth < 65536)
    (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.u32 todo.length,.ptr b 0]) :
    Called m depth b l d 347 args (Write.wAttrs todo) :=
  call (fn := Gen.tg3__serialize_attributes) st cell ev rfl rfl (run src rd small st room cell)

end GlTF.C.Proofs.Convert.Record.Attributes
