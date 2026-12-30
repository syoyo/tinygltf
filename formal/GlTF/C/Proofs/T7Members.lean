import GlTF.C.Proofs.T7Convert
import GlTF.C.Proofs.T7Defaults

/-! Composable object writes for the model serializers. Failure leaves a
    disposable parent even if a reserve succeeded before the failure. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {orig m n out : Mem} {b t depth i kb ko d : Nat} {w : Value} {ids cs : List Nat}
  {es : Entries} {lc : Locals} {key : Bytes} {args : List Expr} {ok : Bool}

structure Key (orig : Mem) (kb ko : Nat) (key : Bytes) : Prop where
  rep : KeyAt orig (.ptr kb ko) key
  low : kb < stackBlockBase
  size : key.length+1 < 18446744073709551616
  ne : key ≠ []

theorem Key.live (h : Key orig kb ko key) : (orig kb).isSome := by
  obtain ⟨_,_,_,e,hm,_⟩ := h.rep
  cases e
  simp [hm]

theorem Key.now (h : Key orig kb ko key) (rd : Reads orig m) : KeyAt m (.ptr kb ko) key := by
  obtain ⟨_,_,_,e,hm,rest⟩ := h.rep
  cases e
  exact ⟨_,_,_,rfl,(rd _ h.low h.live).trans hm,rest⟩

theorem terminatedSlice (rep : KeyAt m (.ptr kb ko) key) (low : kb < stackBlockBase)
    (size : key.length+1 < 18446744073709551616) (hp : lc i = some (.ptr kb ko)) :
    Slice m kb ko key ∧ EvE Gen.prog ⟨lc,m,false⟩ (.strlen (.var i)) (.int IntTy.u64 key.length) := by
  obtain ⟨_,_,buf,e,hm,bytes,ne⟩ := rep
  cases e
  have len := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_append,List.length_singleton] at len
  have get : ∀ j, j < key.length + 1 → buf[ko + j]? = (key ++ [0])[j]? := by
    intro j hj
    rw [← bytes,List.getElem?_take_of_lt hj,List.getElem?_drop]
  have hs : strlenFrom buf ko = some (ko+key.length) := by
    refine strlenFrom_eq_of buf key.length ko ?_ ?_
    · rw [get _ (by omega)]; simp
    · intro j hj
      rw [get _ (by omega),List.getElem?_append_left hj]
      exact fun eq => ne (List.mem_of_getElem? eq)
  refine ⟨⟨⟨_,hm,by omega,?_⟩,low,size⟩,EvE.strlen (EvE.var hp) (by simp [strlenAt,hm,hs])⟩
  have eq := congrArg (List.take key.length) bytes
  rw [List.take_take,Nat.min_eq_left (by omega)] at eq
  simpa using eq

theorem Key.slice (h : Key orig kb ko key) (rd : Reads orig m) (hp : lc i = some (.ptr kb ko)) :
    Slice m kb ko key ∧ EvE Gen.prog ⟨lc,m,false⟩ (.strlen (.var i)) (.int IntTy.u64 key.length) :=
  terminatedSlice (h.now rd) h.low h.size hp

theorem Pair.take (h : Pair orig m b t (.object es) w ids cs) (st : StackPrefix m depth)
    (size : 24*(es.length+1) < 18446744073709551616) (keyOk : Key orig kb ko key)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,.ptr t 0]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 293 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ ValAt out t 0 .null [] ∧
      if ok then Joined orig m out depth b t (.object (Write.setKey key w es))
      else Failed orig out b t := by
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr kb ko,.ptr t 0]
  have h0 : l 0 = some (.ptr b 0) := rfl
  have h1 : l 1 = some (.ptr kb ko) := rfl
  have h2 : l 2 = some (.ptr t 0) := rfl
  obtain ⟨slice,len⟩ := keyOk.slice (h.frame.reads h.base h.high) h1
  obtain ⟨ok,mid,call,post⟩ := h.setN (hp := .var 0) (ke := .var 1) (lc := l) (i := 2) (d := 3) st size slice keyOk.live (.inl keyOk.ne)
    (EvE.var h0) (EvE.var h1) len h2 (by decide)
  let l3 := l.upd 3 (status ok)
  have h3 : l3 3 = some (status ok) := by simp [l3]
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json_object_set_take.body
      (.ret (some (status ok))) ⟨l3,mid,false⟩ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip)
      (ExS.seq call (ExS.ret (EvE.var h3)))
  have a : EvArgs Gen.prog ⟨l,m,false⟩ [.var 0,.var 1,.var 2] [.ptr b 0,.ptr kb ko,.ptr t 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have inner := ExS.call_dst (d := 3) (f := 268) (fn := Gen.tg3json_object_set_take) a rfl rfl body
  cases ok with
  | false =>
    obtain ⟨last,free,hf,tmp⟩ := post
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_set_take.body
        (.ret (some (status false))) ⟨l3,last,false⟩ :=
      ExS.seq inner (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var h3) rfl) rfl (ExS.seq free (ExS.ret (EvE.const _)))))
    exact ⟨false,last,ExS.call_dst (fn := Gen.tg3__json_set_take) ev rfl rfl run,tmp,hf⟩
  | true =>
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_set_take.body
        (.ret (some (status true))) ⟨l3,mid,false⟩ :=
      ExS.seq inner (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var h3) rfl) rfl ExS.skip) (ExS.ret (EvE.const _)))
    exact ⟨true,mid,ExS.call_dst (fn := Gen.tg3__json_set_take) ev rfl rfl run,post.tmp,post⟩

structure Obj (orig m : Mem) (depth b : Nat) (es : Entries) : Prop where
  stack : StackPrefix m depth
  high : stackBlockBase ≤ b
  tree : ∃ ids, Tree orig m b (.object es) ids
  frame : Preserved orig m b b

def Done (orig m : Mem) (depth b : Nat) (es : Entries) (ok : Bool) :=
  if ok then Obj orig m depth b es else Failed orig m b b

theorem Obj.live (h : Obj orig m depth b es) : (m b).isSome := by
  obtain ⟨_,tree⟩ := h.tree
  exact tree.live

theorem Obj.reads (h : Obj orig m depth b es) : Reads orig m :=
  h.frame.reads (.inl h.high) h.high

theorem Obj.fail (h : Obj orig m depth b es) : Failed orig m b b := by
  obtain ⟨_,tree⟩ := h.tree
  exact ⟨tree.dispose,h.frame⟩

theorem Obj.allocate (h : Obj orig m depth b es) (room : depth < 65536) (blk : Block) :
    let t := stackSlot depth
    orig t = none ∧ b ≠ t ∧ Obj orig (m.upd t blk) (depth+1) b es := by
  intro t
  have fresh : m t = none := h.stack.free _ (Nat.le_refl _) room
  have bt : b ≠ t := by intro e; have := h.live; simp [e,fresh] at this
  have empty : orig t = none := by
    cases eq : orig t with
    | none => rfl
    | some v =>
      have := h.frame _ (by simp [eq]) bt.symm bt.symm (Nat.ne_of_lt (stackSlot_bounds room).2.2)
      rw [fresh,eq] at this; contradiction
  obtain ⟨ids,tree⟩ := h.tree
  refine ⟨empty,bt,h.stack.push room blk,h.high,⟨ids,
    tree.keep (stackSlot_bounds room).1 bt (fun x _ xt _ _ => by simp [t,xt])⟩,?_⟩
  intro x live xb _ xm
  have xt : x ≠ t := fun e => by simp [e,empty] at live
  exact (show (m.upd t blk) x = m x by simp [xt]).trans (h.frame _ live xb xb xm)

theorem Obj.take (h : Obj orig m depth b es) (tc : Cell m t) (bt : b ≠ t)
    (empty : orig t = none) (keyOk : Key orig kb ko key)
    (size : 24*(es.length+1) < 18446744073709551616)
    (st : StackPrefix n depth) (keep : Preserved m n t t) (tree : Tree m n t w cs)
    (ev : EvArgs Gen.prog ⟨lc,n,false⟩ args [.ptr b 0,.ptr kb ko,.ptr t 0]) :
    ∃ ok out, ExS Gen.prog ⟨lc,n,false⟩ (.call (some d) 293 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (Write.setKey key w es) ok ∧
        (ok = true → ∀ x, (m x).isSome → stackBlockBase ≤ x → x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = m x) := by
  obtain ⟨_,parent⟩ := h.tree
  have pair := Pair.make parent (fun x live xb _ => h.frame x live xb xb)
    (.inl h.high) tc.1 bt keep tree
  obtain ⟨ok,out,ex,_,post⟩ := pair.take (d := d) st size keyOk ev
  have lift (fr : Preserved orig out b t) : Preserved orig out b b := fun x live xb _ xm =>
    fr x live xb (fun e => by simp [e,empty] at live) xm
  refine ⟨ok,out,ex,?_⟩
  cases ok with
  | false => exact ⟨⟨post.1,lift post.2⟩,by simp⟩
  | true => exact ⟨⟨post.stack,h.high,post.tree,lift post.frame⟩,
      fun _ x live high xb xt xm => (post.above x high xb xt xm).trans (keep _ live xt xt xm)⟩

theorem Done.restore {large : Nat} (st : StackPrefix m depth) (le : depth ≤ large)
    (live : (m b).isSome) (pre : Preserved orig m b b) (post : Done orig n large b es ok) :
    Done orig (restoreStack m n) depth b es ok := by
  have lift (fr : Preserved orig n b b) :
      Preserved orig (restoreStack m n) b b := by
    intro x old xb _ xm
    exact (restore_live (by rw [pre x old xb xb xm]; exact old)).trans (fr _ old xb xb xm)
  -- The caller owns all protected live blocks.
  cases ok with
  | true =>
    change Obj _ _ _ _ _ at post
    obtain ⟨xs,tree⟩ := post.tree
    exact ⟨st.restore (fun j hj => post.stack.used _ (Nat.lt_of_lt_of_le hj le)),
      post.high,⟨xs,tree.val.congr (restore_live live)
        (fun x hx => restore_heap (tree.fresh x hx).1),tree.fresh⟩,lift post.frame⟩
  | false =>
    obtain ⟨⟨v,xs,hv,hf⟩,fr⟩ := post
    refine ⟨⟨v,xs,vfree_ValW_frame hv ⟨?_,fun x hx => restore_heap (hf _ hx).1⟩,hf⟩,lift fr⟩
    exact fun blk hm => ⟨blk,(restore_live live).trans hm,rfl,rfl⟩

abbrev zeroCell : Block := List.replicate 24 0

theorem Obj.scalarSet {fid : Nat} {x : Val}
    (h : Obj orig m depth b es) (room : depth < 65536)
    (keyOk : Key orig kb ko key) (size : 24*(es.length+1) < 18446744073709551616)
    (init : ScalarInit fid x w)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,x]) :
    let f := if fid = 260 then 300 else if fid = 261 then 301 else 302
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) f args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (Write.setKey key w es) ok := by
  intro f
  let t := stackSlot depth
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr kb ko,x]
  let l3 := l.upd 3 (.ptr t 0)
  let fn : Func := ⟨[0,1,2],scalarSetBody fid⟩
  have lookup : Gen.prog f = some fn := by cases init <;> rfl
  obtain ⟨empty,bt,h'⟩ := h.allocate room zeroCell
  have tc : Cell (m.upd t zeroCell) t := Slot h.stack room (by simp [zeroCell])
  have push := h.stack.exec (lc := l) (d := 3) (n := 24) (p := Gen.prog) room (by decide)
  obtain ⟨blk,make,val⟩ := scalar (lc := l3) (i := 3) (e := .var 2) init tc rfl (EvE.var rfl)
  have st : StackPrefix ((m.upd t zeroCell).upd t blk) (depth+1) :=
    stack_upd h'.stack (by simp [t])
  obtain ⟨ok,raw,take,post,_⟩ := h'.take (lc := l3) (d := 4) (args := [.var 0,.var 1,.var 3])
    tc bt empty keyOk size st (fun x _ xt _ _ => by simp [t,xt])
    ⟨val,by simp⟩ (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
  have run : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some (status ok)))
      ⟨l3.upd 4 (status ok),raw,false⟩ :=
    ExS.seq push (ExS.seq make (ExS.seq take (ExS.ret (EvE.var (by simp)))))
  exact ⟨_,_,ExS.callS_dst ev lookup rfl run,Done.restore h.stack (by omega) h.live h.frame post⟩

def optional (skip : Bool) (key : Bytes) (w : Value) (es : Entries) :=
  if skip then es else Write.setKey key w es

theorem Obj.defaultSet {f wd : Nat} {x y : Val} {eq : Bool}
    (h : Obj orig m depth b es) (room : depth < 65536)
    (keyOk : Key orig kb ko key) (size : 24*(es.length+1) < 18446744073709551616)
    (value : DefaultScalar f x y eq w)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,x,y,.int IntTy.i32 wd]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) f args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧
      Done orig out depth b (optional (eq && !(wd != 0)) key w es) ok := by
  let l := frameLocals [0,1,2,3,4] [.ptr b 0,.ptr kb ko,x,y,.int IntTy.i32 wd]
  obtain ⟨ty,e,fid,arg,init,lookup,cmp,argEv⟩ := value.lower (lc := l) (m := m) rfl rfl
  let setter := if fid = 260 then 300 else if fid = 261 then 301 else 302
  let fn : Func := ⟨[0,1,2,3,4],defaultBody ty setter e⟩
  have guardEv : EvE Gen.prog ⟨l,m,false⟩
      (.land (.bin .eq ty (.var 2) (.var 3)) (.un .lnot IntTy.i32 (.var 4)))
      (boolVal (eq && !(wd != 0))) := by
    cases eq
    · exact EvE.land_false cmp rfl
    · exact EvE.land_true cmp rfl (EvE.un (EvE.var (v := .int IntTy.i32 wd) rfl)
        (v := boolVal (!(wd != 0))) rfl) (truthy_boolVal _)
  cases skip : eq && !(wd != 0) with
  | true =>
    rw [skip] at guardEv
    have body : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some (status true))) ⟨l,m,false⟩ :=
      ExS.seq_ret (ExS.ite (bc := true) guardEv rfl (ExS.ret (EvE.const _)))
    exact ⟨true,_,ExS.callS_dst ev lookup rfl body,Done.restore (ok := true) h.stack
      (Nat.le_refl _) h.live h.frame h⟩
  | false =>
    rw [skip] at guardEv
    obtain ⟨ok,raw,inner,post⟩ := h.scalarSet (lc := l) (d := 5) (args := [.var 0,.var 1,e])
      room keyOk size init (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons argEv EvArgs.nil)))
    have body : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some (status ok))) ⟨l.upd 5 (status ok),raw,false⟩ :=
      ExS.seq (ExS.ite (bc := false) guardEv rfl ExS.skip) (ExS.seq inner (ExS.ret (EvE.var (by simp))))
    exact ⟨ok,_,ExS.callS_dst ev lookup rfl body,Done.restore h.stack (Nat.le_refl _) h.live h.frame post⟩

theorem Obj.stringSet {a o : Nat} {s : Bytes}
    (h : Obj orig m depth b es) (room : depth < 65536)
    (keyOk : Key orig kb ko key) (size : 24*(es.length+1) < 18446744073709551616)
    (src : Slice orig a o s)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,.ptr a o,.int IntTy.u64 s.length]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 303 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (Write.setKey key (.string s) es) ok := by
  let t := stackSlot depth
  let l := frameLocals [0,1,2,3] [.ptr b 0,.ptr kb ko,.ptr a o,.int IntTy.u64 s.length]
  let l4 := l.upd 4 (.ptr t 0)
  let mz := m.upd t zeroCell
  obtain ⟨empty,bt,h'⟩ := h.allocate room zeroCell
  have tc : Cell mz t := Slot h.stack room (by simp [zeroCell])
  have push := h.stack.exec (lc := l) (d := 4) (n := 24) (p := Gen.prog) room (by decide)
  obtain ⟨_,hm,len,bytes⟩ := src.data
  have src' : Slice mz a o s :=
    {src with data := ⟨_,(h'.reads _ src.low (by simp [hm])).trans hm,len,bytes⟩}
  obtain ⟨ok,mid,make,⟨keep,xs,item⟩,high⟩ := string (lc := l4) (d := 5)
    (i := 4) (a := .var 2) (le := .var 3) tc rfl src' (EvE.var rfl) (EvE.var rfl)
  let l5 := l4.upd 5 (status ok)
  have h5 : l5 5 = some (status ok) := by simp [l5]
  cases ok with
  | false =>
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_set_string_n.body
        (.ret (some (status false))) ⟨l5,mid,false⟩ :=
      ExS.seq push (ExS.seq make (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var h5) rfl) rfl (ExS.ret (EvE.const _)))))
    obtain ⟨_,par⟩ := h'.tree
    refine ⟨false,_,ExS.callS_dst (fn := Gen.tg3__json_set_string_n) ev rfl rfl run,
      Done.restore (large := depth+1) (ok := false) h.stack (by omega) h.live h.frame ?_⟩
    refine ⟨(par.keep tc.1 bt keep).dispose,?_⟩
    intro x live xb _ xm
    have xt : x ≠ t := fun e => by simp [e,t,empty] at live
    have same : mz x = orig x := h'.frame x live xb xb xm
    exact (keep _ (by rw [same]; exact live) xt xt xm).trans same
  | true =>
    have live : (mz t).isSome := by simp [mz]
    have st := stack_after (b := t) (t := t) h'.stack item.live item.live live live
      (fun x hx xt _ => high _ hx xt)
    obtain ⟨res,raw,take,post,_⟩ := h'.take (lc := l5) (d := 5) (args := [.var 0,.var 1,.var 4])
      tc bt empty keyOk size st keep (w := .string s) item
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__json_set_string_n.body (.ret (some (status res)))
        ⟨l5.upd 5 (status res),raw,false⟩ :=
      ExS.seq push (ExS.seq make (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var h5) rfl) rfl ExS.skip) (ExS.seq take (ExS.ret (EvE.var (by simp))))))
    exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__json_set_string_n) ev rfl rfl run,
      Done.restore h.stack (by omega) h.live h.frame post⟩

end GlTF.C.Proofs.Convert
