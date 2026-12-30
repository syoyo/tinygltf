import GlTF.C.Proofs.T7Fields

/-! The three homogeneous object arrays share the same loop. A failed
    element or push releases the accumulated array before returning. -/
namespace GlTF.C.Proofs.Convert.Record.Series
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def condE := Expr.bin .lt (some IntTy.u32) (.var 6) (.var 2)
def atE (stride : Nat) := Expr.index (.var 1) (.var 6) stride
def append := Stmt.call (some 7) 294 [.var 4,.var 5]
def fail := Stmt.seq (free 4) (ret false)
def body (fid stride : Nat) := Stmt.seq (.callS (some 7) fid [atE stride,.var 3,.var 5])
  (.seq (guarded 7 append) (check 7 fail))
def advance := Stmt.set 6 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 6)) (.const (.int IntTy.u32 1))))
def loop (fid stride : Nat) := Stmt.loop (.ite condE (body fid stride) .brk) advance

theorem primitives : loop 349 120 = Gen.tg3__serialize_primitives_loop0 := rfl
theorem channels : loop 354 176 = Gen.tg3__serialize_channels_loop0 := rfl
theorem samplers : loop 355 96 = Gen.tg3__serialize_anim_samplers_loop0 := rfl

structure Reg (l : Locals) (p : Val) (count wd b t i : Nat) : Prop where
  source : l 1 = some p
  length : l 2 = some (.int IntTy.u32 count)
  defaults : l 3 = some (.int IntTy.i32 wd)
  array : l 4 = some (.ptr b 0)
  temp : l 5 = some (.ptr t 0)
  index : l 6 = some (.int IntTy.u32 i)

variable {m orig ref : Mem} {l : Locals} {p : Val}
  {count wd b t i depth fid stride : Nat} {acc todo : List Value} {ids : List Nat}
  {R : Val → Value → Prop}

def Elements (R : Val → Value → Prop) (ref : Mem) (p : Val) (stride i : Nat) (todo : List Value) :=
  ∀ j v, todo[j]? = some v → ∃ q, R q v ∧ ∀ {n : Mem} {lc : Locals}, Reads ref n →
    lc 1 = some p → lc 6 = some (.int IntTy.u32 (i+j)) →
    EvE Gen.prog ⟨lc,n,false⟩ (atE stride) q

def Writer (R : Val → Value → Prop) (ref : Mem) (fid wd depth : Nat) :=
  ∀ ⦃q v n l t d args⦄, R q v → Reads ref n → StackPrefix n depth → Cell n t →
    EvArgs Gen.prog ⟨l,n,false⟩ args [q,.int IntTy.i32 wd,.ptr t 0] →
    Called n depth t l d fid args v

theorem Reg.flag (h : Reg l p count wd b t i) (ok : Bool) :
    Reg (l.upd 7 (status ok)) p count wd b t i :=
  ⟨by simp [h.source],by simp [h.length],by simp [h.defaults],by simp [h.array],
    by simp [h.temp],by simp [h.index]⟩

theorem Reg.next (h : Reg l p count wd b t i) :
    Reg (l.upd 6 (.int IntTy.u32 (i+1))) p count wd b t (i+1) :=
  ⟨by simp [h.source],by simp [h.length],by simp [h.defaults],by simp [h.array],
    by simp [h.temp],by simp⟩

theorem stop (h : Reg l p count wd b t i) (bm : b ≠ allocMetaBlockId)
    (bad : Failed orig m b t) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ fail (.ret (some (status false)))
      ⟨l,out,false⟩ ∧ Preserved orig out b t := by
  obtain ⟨_,ex,_,keep⟩ := dispose_call bad.1 bm h.array
  exact ⟨_,ExS.seq ex (ExS.ret (EvE.const _)),fun x live xb xt xm =>
    (keep _ live xb).trans (bad.2 _ live xb xt xm)⟩

theorem run (stream : Elements R ref p stride i todo) (writer : Writer R ref fid wd depth)
    (read : Reads ref orig) (hb : stackBlockBase ≤ b) (bt : b ≠ t)
    (st : StackPrefix m depth) (tmp : Cell m t)
    (tree : Tree orig m b (.array acc) ids) (fr : Preserved orig m b t)
    (vars : Reg l p count wd b t i) (small : count < 4294967296)
    (bound : acc.length = i) (rem : i + todo.length = count) :
    ∃ lc out r, ExS Gen.prog ⟨l,m,false⟩ (loop fid stride) r ⟨lc,out,false⟩ ∧
      Preserved orig out b t ∧
      ((r = .normal ∧ (∃ owned, Tree orig out b (.array (acc ++ todo)) owned) ∧
        StackPrefix out depth ∧ lc 0 = l 0 ∧ lc 4 = l 4) ∨ r = .ret (some (status false))) := by
  induction todo generalizing i acc ids m l with
  | nil =>
    simp at rem
    clear bound
    subst i
    have cmp : EvE Gen.prog ⟨l,m,false⟩ condE (boolVal false) := by
      have e := evalBin_lt_u32 count count small small
      rw [decide_eq_false (Nat.lt_irrefl _)] at e
      exact EvE.bin (.var vars.index) (.var vars.length) e
    exact ⟨_,_,_,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),fr,
      .inl ⟨rfl,⟨ids,by simpa using tree⟩,st,rfl,rfl⟩⟩
  | cons e rest ih =>
    simp only [List.length_cons] at rem
    have rd := read.trans (fr.reads (.inl hb) tmp.1)
    have cmp : EvE Gen.prog ⟨l,m,false⟩ condE (boolVal true) :=
      EvE.bin (.var vars.index) (.var vars.length) (by
        rw [evalBin_lt_u32 i count (by omega) small,decide_eq_true (by omega)])
    obtain ⟨q,child,addr⟩ := stream 0 e rfl
    have args : EvArgs Gen.prog ⟨l,m,false⟩ [atE stride,.var 3,.var 5]
        [q,.int IntTy.i32 wd,.ptr t 0] :=
      .cons (addr rd vars.source vars.index) (.cons (.var vars.defaults) (.cons (.var vars.temp) .nil))
    obtain ⟨ok,n,call,⟨keep,cs,item⟩,st'⟩ := writer (d := 7) child rd st tmp args
    have bm := valAt_meta' tree.val
    have pair := Pair.make tree fr (.inl hb) tmp.1 bt keep item
    cases ok with
    | false =>
      obtain ⟨_,dispose,post⟩ := stop (vars.flag false) bm ⟨pair.parent.dispose,pair.frame⟩
      have ex : ExS Gen.prog ⟨l,m,false⟩ (body fid stride) (.ret (some (status false))) _ :=
        ExS.seq call (ExS.seq (ExS.ite (bc := false) (.var (v := status false) (by simp)) rfl ExS.skip)
          (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl dispose))
      exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),post,.inr rfl⟩
    | true =>
      obtain ⟨z,out,push,post⟩ := pair.push (d := 7) st' (by omega)
        (vars.flag true).array (vars.flag true).temp
      have add : ExS Gen.prog ⟨l.upd 7 (status true),n,false⟩ (guarded 7 append)
          .normal ⟨(l.upd 7 (status true)).upd 7 (status z),out,false⟩ :=
        ExS.ite (bc := true) (.var (v := status true) (by simp)) rfl push
      have vs := (vars.flag true).flag z
      cases z with
      | false =>
        obtain ⟨_,dispose,last⟩ := stop vs bm post
        have ex : ExS Gen.prog ⟨l,m,false⟩ (body fid stride) (.ret (some (status false))) _ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl dispose))
        exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),last,.inr rfl⟩
      | true =>
        obtain ⟨⟨owned,tree'⟩,clear,st'',fr',_⟩ := post
        let j := (l.upd 7 (status true)).upd 7 (status true)
        have ex : ExS Gen.prog ⟨l,m,false⟩ (body fid stride) .normal ⟨j,out,false⟩ :=
          ExS.seq call (ExS.seq add (ExS.ite (bc := false) (vc := boolVal false)
            (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip))
        have inc : ExS Gen.prog ⟨j,out,false⟩ advance .normal
            ⟨j.upd 6 (.int IntTy.u32 (i+1)),out,false⟩ :=
          ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var vs.index)
            (vfree_cast_u32_self i (by omega))) (EvE.const _)
            (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
            (vfree_cast_u32_self (i+1) (by omega)))
        have tail : Elements R ref p stride (i+1) rest := by
          intro j v hv
          rw [show i+1+j = i+(j+1) by omega]
          exact stream (j+1) v hv
        obtain ⟨lc,mem,r,more,fr'',res⟩ := ih tail st'' (Cell.ofVal clear tmp.1 tmp.2.1)
          tree' fr' vs.next (by simp [bound]) (by omega)
        refine ⟨_,_,_,ExS.loop_next (ExS.ite (bc := true) cmp rfl ex) (.inl rfl)
          inc more,fr'',?_⟩
        simpa using res

end GlTF.C.Proofs.Convert.Record.Series
