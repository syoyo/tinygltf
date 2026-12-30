import GlTF.C.Proofs.T7Scalar
import GlTF.C.Proofs.T2Spec

/-! Numeric model arrays. Each successful append replaces the item block.
    All blocks other than the root, current storage and allocator metadata
    agree with the memory before the array was initialized. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {orig m out : Mem} {b o depth : Nat} {vs : List Value} {v : Value}
  {ptr : Val} {blk : Block} {lc : Locals}

structure NumberState (orig m : Mem) (b o : Nat) (vs : List Value) (ids : List Nat) : Prop where
  val : ValAt m b o (.array vs) ids
  shape : ids = [] ∨ ∃ d, ids = [d]
  owned : ∀ d ∈ ids, d < stackBlockBase ∧ orig d = none
  frame : ∀ x, x ≠ b → x ∉ ids → x ≠ allocMetaBlockId → m x = orig x

variable {ids : List Nat}

theorem NumberState.target (h : NumberState orig m b o vs ids) (small : vs.length < 4294967296) :
    ∃ blk ptr, AppendTarget m b o vs blk ptr [] ∧ reserveOldIds ptr = ids := by
  have shape := h.shape
  cases h.val with
  | array_nil hm meta' len tag data count =>
    exact ⟨_,.null,⟨hm,meta',len,tag,data,count,by simp,.inl ⟨rfl,rfl,rfl⟩,
      by simp,by simp,by simp [reserveOldIds]⟩,rfl⟩
  | @array_cons _ _ cell x xs d children hm meta' len tag low db _ hb data count items _ _ =>
    obtain ⟨buf,hd,cap⟩ := hb
    have he : children = [] := by simpa using shape
    subst children
    exact ⟨cell,.ptr d 0,⟨hm,meta',len,tag,data,count,by omega,
      .inr ⟨d,buf,rfl,low,hd,cap,items⟩,by simp,by simp,by simp [reserveOldIds,Ne.symm db]⟩,rfl⟩

theorem NumberState.stack (h : NumberState orig m b o vs ids)
    (st : StackPrefix orig depth) (live : (orig b).isSome) : StackPrefix m depth := by
  have keep (i : Nat) (hi : i < 65536) (ne : stackSlot i ≠ b) : m (stackSlot i) = orig (stackSlot i) := by
    obtain ⟨lo,_,ub⟩ := stackSlot_bounds hi
    exact h.frame _ ne (fun hx => Nat.not_lt.mpr lo (h.owned _ hx).1) (Nat.ne_of_lt ub)
  refine ⟨st.bound,?_,?_⟩
  · intro i hi
    by_cases e : stackSlot i = b
    · obtain ⟨cell,hm,_,_⟩ := valAt_type h.val
      simp [e,hm]
    rw [keep i (by have := st.bound; omega) e]
    exact st.used i hi
  · intro i hi ub
    have free := st.free i hi ub
    have ne : stackSlot i ≠ b := by intro e; rw [e] at free; simp [free] at live
    exact (keep i ub ne).trans free

theorem NumberState.step (h : NumberState orig m b o vs ids)
    (target : AppendTarget m b o vs blk ptr []) (old : reserveOldIds ptr = ids)
    (st : StackPrefix m depth) (room : depth < 65536) {r : Val}
    (post : ScalarAppendPost m out r b o (stackSlot depth) ptr vs v []) :
    (r = .int IntTy.i32 0 ∧ restoreStack m out = m) ∨
    (r = .int IntTy.i32 1 ∧ ∃ d,
      NumberState orig (restoreStack m out) b o (vs ++ [v]) [d]) := by
  have empty := st.free depth (Nat.le_refl _) room
  rcases post with ⟨hr,_,d,hd,low,value,free,frame⟩ | ⟨hr,_,same⟩
  · have db : d ≠ b := by intro e; rw [e,target.root] at hd; contradiction
    have dm : d ≠ allocMetaBlockId := Nat.ne_of_lt (Nat.lt_trans low (by decide))
    have fresh : orig d = none := by
      by_cases hi : d ∈ ids
      · exact (h.owned d hi).2
      exact (h.frame d db hi dm).symm.trans hd
    have val := value.congr (m' := restoreStack m out)
      (restore_live (by simp [target.root])) (by
        intro x hx
        simp at hx
        subst x
        exact restore_heap low)
    refine .inr ⟨hr,d,val,.inr ⟨d,rfl⟩,?_,?_⟩
    · simp [low,fresh]
    intro x xb xd xm
    by_cases hi : x ∈ ids
    · rw [restore_heap (h.owned x hi).1, (h.owned x hi).2]
      exact free x (old.symm ▸ hi)
    rw [← h.frame x xb hi xm]
    by_cases xt : x = stackSlot depth
    · subst x
      exact (restore_new (stackSlot_bounds room).1 empty).trans empty.symm
    exact restore_frame (frame x xb xt (by simpa using xd) (by rwa [old]) xm)
  · refine .inl ⟨hr,?_⟩
    funext x
    by_cases xt : x = stackSlot depth
    · subst x
      exact (restore_new (stackSlot_bounds room).1 empty).trans empty.symm
    exact restore_frame (same x xt)

inductive NumberKind where
  | int
  | real

namespace NumberKind

def elem : NumberKind → Expr
  | .int => .cast IntTy.i64 (.load (.int IntTy.i32) (.index (.var 0) (.var 3) 4))
  | .real => .load .f64 (.index (.var 0) (.var 3) 8)
def appendId : NumberKind → Nat
  | .int => 305
  | .real => 306
def arrayId : NumberKind → Nat
  | .int => 318
  | .real => 317

def Field (k : NumberKind) (src : Block) (off i : Nat) (v : Value) : Prop :=
  match k with
  | .int => ∃ x, Fld32 src (off+i*4) x ∧ v = .int (IntTy.i32.toInt x)
  | .real => ∃ x, Fld src (off+i*8) x ∧ v = .real (Binary64.ofBits x)

private def check : Expr := .bin .lt (some IntTy.u32) (.var 3) (.var 1)
private def next : Stmt := .set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1))))
private def loopBody (k : NumberKind) : Stmt :=
  .ite check (.seq (.callS (some 4) k.appendId [.var 2,k.elem])
    (.ite (.un .lnot IntTy.i32 (.var 4))
      (.seq (.call none 110 [.var 2]) (.ret (some (.const (.int IntTy.i32 0))))) .skip)) .brk
private def body (k : NumberKind) : Stmt :=
  .seq (.call none 263 [.var 2])
    (.seq (.seq (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (.loop k.loopBody next)) (.ret (some (.const (.int IntTy.i32 1)))))

theorem translated (k : NumberKind) : Gen.prog k.arrayId = some ⟨[0,1,2],k.body⟩ := by
  cases k <;> rfl

variable {sb off i n : Nat} {src : Block}

private theorem append (k : NumberKind) (field : k.Field src off i v)
    (hs : m sb = some src) (st : StackPrefix m depth) (room : depth < 65536)
    (target : AppendTarget m b o vs blk ptr [])
    (h0 : lc 0 = some (.ptr sb off)) (h2 : lc 2 = some (.ptr b o))
    (h3 : lc 3 = some (.int IntTy.u32 i)) :
    ∃ out r, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some 4) k.appendId [.var 2,k.elem])
      .normal ⟨lc.upd 4 r,restoreStack m out,false⟩ ∧
      ScalarAppendPost m out r b o (stackSlot depth) ptr vs v [] := by
  cases k with
  | int =>
    obtain ⟨x,hf,rfl⟩ := field
    have idx := evIndexPtrVar lc m false 3 sb off i src (.var 0) 4
      (EvE.var h0) h3 (by have := hf.1; omega) hs
    obtain ⟨out,r,call,post,_⟩ := (ScalarInit.int (IntTy.i32.toInt x)).append_call
      (s := ⟨lc,m,false⟩) (d := 4) (args := [.var 2,elem .int]) (by decide) rfl st room target
      (EvArgs.cons (EvE.var h2) (EvArgs.cons (EvE.cast (evLoadI32Fld idx hs hf) rfl) EvArgs.nil))
    exact ⟨out,r,call,post⟩
  | real =>
    obtain ⟨x,hf,rfl⟩ := field
    have idx := evIndexPtrVar lc m false 3 sb off i src (.var 0) 8
      (EvE.var h0) h3 (by have := hf.1; omega) hs
    obtain ⟨out,r,call,post,_⟩ := (ScalarInit.real x hf.2.2).append_call
      (s := ⟨lc,m,false⟩) (d := 4) (args := [.var 2,elem .real]) (by decide) rfl st room target
      (EvArgs.cons (EvE.var h2) (EvArgs.cons (evLoadF64Fld idx hs hf) EvArgs.nil))
    exact ⟨out,r,call,post⟩

/-- On failure even the partially accumulated item buffer has been freed. -/
def Failed (orig out : Mem) (b o : Nat) : Prop :=
  ValAt out b o .null [] ∧ ∀ x, x ≠ b → x ≠ allocMetaBlockId → out x = orig x

private theorem loop (k : NumberKind) (todo : List Value)
    (fields : ∀ j v, todo[j]? = some v → k.Field src off (i+j) v)
    (st : StackPrefix orig depth) (room : depth < 65536)
    (live : (orig b).isSome) (hs : orig sb = some src) (sbm : sb ≠ allocMetaBlockId)
    (sbne : sb ≠ b) (small : n < 4294967296)
    (state : NumberState orig m b o vs ids)
    (count : i + todo.length = n) (index : vs.length = i)
    (h0 : lc 0 = some (.ptr sb off)) (h1 : lc 1 = some (.int IntTy.u32 n))
    (h2 : lc 2 = some (.ptr b o)) (h3 : lc 3 = some (.int IntTy.u32 i)) :
    ∃ l out result, ExS Gen.prog ⟨lc,m,false⟩ (.loop k.loopBody next) result ⟨l,out,false⟩ ∧
      ((result = .normal ∧ ∃ owned, NumberState orig out b o (vs ++ todo) owned) ∨
       (result = .ret (some (.int IntTy.i32 0)) ∧ Failed orig out b o)) := by
  induction todo generalizing i vs ids m lc with
  | nil =>
    simp at count
    subst i
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ check (boolVal false) := by
      have e := evalBin_lt_u32 n n small small
      simp only [Nat.lt_irrefl, decide_false] at e
      exact EvE.bin (EvE.var h3) (EvE.var h1) e
    exact ⟨lc,m,.normal,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),
      .inl ⟨rfl,ids,by simpa using state⟩⟩
  | cons v rest ih =>
    simp only [List.length_cons] at count
    have lt : i < n := by omega
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ check (boolVal true) :=
      EvE.bin (EvE.var h3) (EvE.var h1) (by
        rw [evalBin_lt_u32 i n (by omega) small, decide_eq_true lt])
    have sbfree : sb ∉ ids := by
      intro hx
      have he := (state.owned sb hx).2
      rw [hs] at he
      contradiction
    have srcNow := (state.frame sb sbne sbfree sbm).trans hs
    have stack := state.stack st live
    obtain ⟨cell,p,target,old⟩ := state.target (by omega)
    obtain ⟨raw,r,call,post⟩ := k.append (fields 0 v rfl) srcNow stack room target h0 h2 h3
    rcases state.step target old stack room post with ⟨hr,he⟩ | ⟨hr,d,state'⟩
    · subst r
      rw [he] at call
      let l := lc.upd 4 (.int IntTy.i32 0)
      have hp : l 2 = some (.ptr b o) := by simp [l,h2]
      obtain ⟨out,free,hf⟩ := value_free_call l m b o _ ids (.var 2)
        (EvE.var hp) target.notMeta state.val
      have fail : ExS Gen.prog ⟨lc,m,false⟩ k.loopBody (.ret (some (.int IntTy.i32 0)))
          ⟨l,out,false⟩ :=
        ExS.ite (bc := true) cmp rfl (ExS.seq call (ExS.ite (bc := true)
          (vc := boolVal true) (EvE.un (EvE.var (v := .int IntTy.i32 0) (by simp)) rfl)
          rfl (ExS.seq free (ExS.ret (EvE.const _)))))
      refine ⟨l,out,_,ExS.loop_ret fail,.inr ⟨rfl,hf.1,?_⟩⟩
      intro x xb xm
      by_cases hx : x ∈ ids
      · exact (hf.2.2.1 x hx).trans (state.owned x hx).2.symm
      exact (hf.2.2.2.1 x xb hx).trans (state.frame x xb hx xm)
    · subst r
      let l := lc.upd 4 (.int IntTy.i32 1)
      let m' := restoreStack m raw
      have step : ExS Gen.prog ⟨lc,m,false⟩ k.loopBody .normal ⟨l,m',false⟩ :=
        ExS.ite (bc := true) cmp rfl (ExS.seq call (ExS.ite (bc := false)
          (vc := boolVal false) (EvE.un (EvE.var (v := .int IntTy.i32 1) (by simp)) rfl)
          rfl ExS.skip))
      let l' := l.upd 3 (.int IntTy.u32 (i+1))
      have inc : ExS Gen.prog ⟨l,m',false⟩ next .normal ⟨l',m',false⟩ :=
        ExS.set (EvE.cast (EvE.bin
          (EvE.cast (EvE.var (by simp [l,h3])) (vfree_cast_u32_self i (by omega)))
          (EvE.const _) (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
          (vfree_cast_u32_self (i+1) (by omega)))
      have tail : ∀ j w, rest[j]? = some w → k.Field src off (i+1+j) w := by
        intro j w hj
        rw [show i+1+j = i+(j+1) by omega]
        exact fields (j+1) w (by simpa using hj)
      obtain ⟨last,out,result,run,hpost⟩ := ih (lc := l') tail state' (by omega)
        (by simp [index]) (by simp [l',l,h0]) (by simp [l',l,h1])
        (by simp [l',l,h2]) (by simp [l'])
      refine ⟨last,out,result,ExS.loop_next step (.inl rfl) inc run,?_⟩
      simpa [List.append_assoc] using hpost

theorem correct (k : NumberKind)
    (fields : ∀ j v, vs[j]? = some v → k.Field src off j v)
    (stack : StackPrefix orig depth) (room : depth < 65536)
    (hs : orig sb = some src) (sbm : sb ≠ allocMetaBlockId) (sbne : sb ≠ b)
    (small : vs.length < 4294967296)
    (hb : orig b = some blk) (space : o+24 ≤ blk.length) (bm : b ≠ allocMetaBlockId)
    (h0 : lc 0 = some (.ptr sb off)) (h1 : lc 1 = some (.int IntTy.u32 vs.length))
    (h2 : lc 2 = some (.ptr b o)) :
    ∃ l out r, ExS Gen.prog ⟨lc,orig,false⟩ k.body (.ret (some r)) ⟨l,out,false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ∃ owned, NumberState orig out b o vs owned) ∨
       (r = .int IntTy.i32 0 ∧ Failed orig out b o)) := by
  let m := orig.upd b (splice (valInitBlock blk o) o (encodeLE 4 5))
  obtain ⟨_,init,hv⟩ := value_init_array_correct (frameLocals [0] [.ptr b o])
    orig b o blk rfl hb space bm
  have start : ExS Gen.prog ⟨lc,orig,false⟩ (.call none 263 [.var 2]) .normal ⟨lc,m,false⟩ :=
    ExS.call (p := Gen.prog) (s := ⟨lc,orig,false⟩) (f := 263) (fn := Gen.tg3json_value_init_array) (EvArgs.cons (EvE.var (i := 2) h2) EvArgs.nil)
      rfl rfl init (.inl rfl)
  have state : NumberState orig m b o [] [] :=
    ⟨hv,.inl rfl,by simp,fun x hx _ _ => by simp [m,hx]⟩
  let l := lc.upd 3 (.int IntTy.u32 0)
  have zero : ExS Gen.prog ⟨lc,m,false⟩ (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨l,m,false⟩ := ExS.set (EvE.cast (EvE.const _) rfl)
  obtain ⟨last,out,result,run,post⟩ := k.loop (lc := l) (i := 0) (n := vs.length) vs
    (by simpa using fields) stack room (by simp [hb]) hs sbm sbne small state (by simp) rfl
    (by simp [l,h0]) (by simp [l,h1]) (by simp [l,h2]) (by simp [l])
  rcases post with ⟨rfl,owned,ok⟩ | ⟨rfl,fail⟩
  · exact ⟨last,out,_,ExS.seq start (ExS.seq (ExS.seq zero run) (ExS.ret (EvE.const _))),
      .inl ⟨rfl,owned,by simpa using ok⟩⟩
  · exact ⟨last,out,_,ExS.seq start (ExS.seq_ret (ExS.seq zero run)),.inr ⟨rfl,fail⟩⟩

/-- The caller keeps the root. The only newly owned block, when present,
    is a heap block, so restoring the stack preserves the entire result. -/
theorem call (k : NumberKind) {args : List Expr} {d : Nat}
    (fields : ∀ j v, vs[j]? = some v → k.Field src off j v)
    (stack : StackPrefix orig depth) (room : depth < 65536)
    (hs : orig sb = some src) (sbm : sb ≠ allocMetaBlockId) (sbne : sb ≠ b)
    (small : vs.length < 4294967296)
    (hb : orig b = some blk) (space : o+24 ≤ blk.length) (bm : b ≠ allocMetaBlockId)
    (argsOk : EvArgs Gen.prog ⟨lc,orig,false⟩ args
      [.ptr sb off,.int IntTy.u32 vs.length,.ptr b o]) :
    ∃ out r, ExS Gen.prog ⟨lc,orig,false⟩ (.callS (some d) k.arrayId args) .normal
      ⟨lc.upd d r,out,false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ∃ owned, NumberState orig out b o vs owned) ∨
       (r = .int IntTy.i32 0 ∧ Failed orig out b o)) := by
  obtain ⟨_,out,r,bodyEx,post⟩ := k.correct
    (lc := frameLocals [0,1,2] [.ptr sb off,.int IntTy.u32 vs.length,.ptr b o])
    fields stack room hs sbm sbne small hb space bm rfl rfl rfl
  refine ⟨restoreStack orig out,r,ExS.callS_dst argsOk k.translated rfl bodyEx,?_⟩
  have root : restoreStack orig out b = out b := restore_live (by simp [hb])
  rcases post with ⟨hr,owned,state⟩ | ⟨hr,hf⟩
  · exact .inl ⟨hr,owned,state.val.congr root (fun x hx => restore_heap (state.owned x hx).1),
      state.shape,state.owned,fun x xb xi xm => restore_frame (state.frame x xb xi xm)⟩
  · exact .inr ⟨hr,hf.1.congr root (by simp),fun x xb xm => restore_frame (hf.2 x xb xm)⟩

def serializeId : NumberKind → Nat
  | .int => 321
  | .real => 320

private def skipTest : Expr := .lor (.un .lnot IntTy.i32 (.var 2))
  (.bin .eq (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
def serializeBody (builder : Nat) : Stmt :=
  .seq (.ext (.stack 24) (some 4) [])
    (.seq (.ite skipTest (.ret (some (.const (.int IntTy.i32 1)))) .skip)
      (.seq (.callS (some 5) builder [.var 2,.var 3,.var 4])
        (.seq (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.seq (.call (some 5) 293 [.var 0,.var 1,.var 4]) (.ret (some (.var 5)))))))

theorem serialize_translated (k : NumberKind) :
    Gen.prog k.serializeId = some ⟨[0,1,2,3],serializeBody k.arrayId⟩ := by cases k <;> rfl

theorem skip (builder : Nat) {p : Val} (stack : StackPrefix m depth) (room : depth < 65536)
    (h2 : lc 2 = some p) (h3 : lc 3 = some (.int IntTy.u32 n))
    (omitField : p = .null ∨ (∃ a q, p = .ptr a q ∧ n = 0)) :
    ∃ l out, ExS Gen.prog ⟨lc,m,false⟩ (serializeBody builder) (.ret (some (.int IntTy.i32 1)))
      ⟨l,out,false⟩ ∧ restoreStack m out = m := by
  let t := stackSlot depth
  let l := lc.upd 4 (.ptr t 0)
  let out := m.upd t (List.replicate 24 0)
  have hp : l 2 = some p := by simp [l,h2]
  have hn : l 3 = some (.int IntTy.u32 n) := by simp [l,h3]
  have test : EvE Gen.prog ⟨l,out,false⟩ skipTest (boolVal true) := by
    rcases omitField with rfl | ⟨a,q,rfl,rfl⟩
    · exact EvE.lor_true (evLnotNull (EvE.var hp)) rfl
    · exact EvE.lor_false (evLnotPtr (EvE.var hp)) rfl
        (EvE.bin (EvE.var hn) (EvE.cast (EvE.const _) (v := .int IntTy.u32 0) rfl)
          (evalBin_eq_u32 0 0 (by decide) (by decide))) rfl
  refine ⟨l,out,ExS.seq (stack.exec room (by decide)) (ExS.seq_ret
    (ExS.ite (bc := true) test rfl (ExS.ret (EvE.const _)))),?_⟩
  funext x
  by_cases e : x = t
  · subst x
    have fresh := stack.free depth (Nat.le_refl _) room
    exact (restore_new (stackSlot_bounds room).1 fresh).trans fresh.symm
  exact restore_frame (by simp [out,e])

/-- The shared serializer needs the array and its ownership frame, regardless
    of how many input entries were skipped. -/
structure Built (orig out : Mem) (t : Nat) (vs : List Value) (ids : List Nat) : Prop where
  val : ValAt out t 0 (.array vs) ids
  owned : ∀ x ∈ ids, x < stackBlockBase ∧ orig x = none
  frame : ∀ x, x ≠ t → x ∉ ids → x ≠ allocMetaBlockId → out x = orig x

theorem serialize_using (builder : Nat) {kb ko : Nat} {key : Bytes} {es : List (Bytes × Value)}
    (stack : StackPrefix m depth) (room : depth + 1 < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (hs : m sb = some src)
    (small : n < 4294967296) (nonempty : n ≠ 0)
    (buildArray : ∀ {l : Locals},
      let t := stackSlot depth
      let mz := m.upd t (List.replicate 24 0)
      StackPrefix mz (depth+1) → mz sb = some src → sb ≠ t → t ≠ allocMetaBlockId →
      EvArgs Gen.prog ⟨l,mz,false⟩ [.var 2,.var 3,.var 4] [.ptr sb off,.int IntTy.u32 n,.ptr t 0] →
      ∃ mid ok, ExS Gen.prog ⟨l,mz,false⟩ (.callS (some 5) builder [.var 2,.var 3,.var 4])
        .normal ⟨l.upd 5 ok,mid,false⟩ ∧
        ((ok = .int IntTy.i32 1 ∧ ∃ owned, Built mz mid t vs owned) ∨
         (ok = .int IntTy.i32 0 ∧ Failed mz mid t 0)))
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.ptr sb off)) (h3 : lc 3 = some (.int IntTy.u32 n)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ (serializeBody builder) (.ret (some r)) ⟨l,out,false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ Failed m out (stackSlot depth) 0) ∨
       ∃ owned, SetPost out r b o (stackSlot depth) key es (.array vs) owned) := by
  let t := stackSlot depth
  let l := lc.upd 4 (.ptr t 0)
  let z : Block := List.replicate 24 0
  let mz := m.upd t z
  have cap : depth < 65536 := by omega
  have tm : t ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds cap).2.2
  have empty : m t = none := stack.free depth (Nat.le_refl _) cap
  have st : sb ≠ t := by intro e; rw [e,empty] at hs; contradiction
  have push := stack.exec (p := Gen.prog) (lc := lc) (d := 4) (n := 24) cap (by decide)
  have hp : l 2 = some (.ptr sb off) := by simp [l,h2]
  have hn : l 3 = some (.int IntTy.u32 n) := by simp [l,h3]
  have test : EvE Gen.prog ⟨l,mz,false⟩ skipTest (boolVal false) := by
    have cmp := evalBin_eq_u32 n 0 small (by decide)
    rw [decide_eq_false nonempty] at cmp
    exact EvE.lor_false (evLnotPtr (EvE.var hp)) rfl
      (EvE.bin (EvE.var hn) (EvE.cast (EvE.const _) rfl) cmp) rfl
  obtain ⟨mid,ok,build,post⟩ := buildArray (l := l) (stack.push cap z)
    (by change mz sb = some src; simp [mz, st, hs]) st tm
    (EvArgs.cons (EvE.var hp) (EvArgs.cons (EvE.var hn) (EvArgs.cons (EvE.var (by simp [l,t])) EvArgs.nil)))
  rcases post with ⟨hr,owned,state⟩ | ⟨hr,fail⟩
  · subst ok
    have fresh (x : Nat) (hx : x ∈ owned) : m x = none := by
      have low := (state.owned x hx).1
      have xt : x ≠ t := by have : stackBlockBase ≤ t := (stackSlot_bounds cap).1; omega
      simpa [← show t = stackSlot depth from rfl, xt] using (state.owned x hx).2
    have target' : SetTarget mid b o kb ko key es blk ptr ids := by
      apply target.frame
      intro x live xm
      have xt : x ≠ t := by intro e; simp [e,empty] at live
      have xo : x ∉ owned := by intro hi; simp [fresh x hi] at live
      exact (state.frame x xt xo xm).trans (by simp [← show t = stackSlot depth from rfl, xt])
    obtain ⟨tb,tr,ti⟩ := target.fresh empty
    obtain ⟨r,out,take,done,_⟩ := target'.take (i := 0) (lc := l.upd 5 (.int IntTy.i32 1)) (j := 4) (d := 5)
      (by simp [l,h0]) (by simp [l,h1]) (by simp [l]) tb tm tr ti state.val
      (ValAt_nodup state.val) (by
        intro x hx
        obtain ⟨xb,xr,xi⟩ := target.fresh (fresh x hx)
        have low := (state.owned x hx).1
        exact ⟨xb,by have : stackBlockBase ≤ t := (stackSlot_bounds cap).1; omega,
          Nat.ne_of_lt (Nat.lt_trans low (by decide)),xr,xi⟩)
    exact ⟨_,out,r,ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) (by simp)) rfl) rfl ExS.skip)
        (ExS.seq take (ExS.ret (EvE.var (by simp))))))),.inr ⟨owned,done⟩⟩
  · subst ok
    refine ⟨_,mid,.int IntTy.i32 0,ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var (v := .int IntTy.i32 0) (by simp)) rfl) rfl (ExS.ret (EvE.const _)))))),
      .inl ⟨rfl,fail.1,?_⟩⟩
    intro x xt xm
    exact (fail.2 x xt xm).trans (by simp [xt])

theorem serialize (k : NumberKind) {kb ko : Nat} {key : Bytes} {es : List (Bytes × Value)}
    (stack : StackPrefix m depth) (room : depth + 1 < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (fields : ∀ j v, vs[j]? = some v → k.Field src off j v)
    (hs : m sb = some src) (sbm : sb ≠ allocMetaBlockId)
    (small : vs.length < 4294967296) (nonempty : vs.length ≠ 0)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.ptr sb off)) (h3 : lc 3 = some (.int IntTy.u32 vs.length)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ (serializeBody k.arrayId) (.ret (some r)) ⟨l,out,false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ Failed m out (stackSlot depth) 0) ∨
       ∃ owned, SetPost out r b o (stackSlot depth) key es (.array vs) owned) := by
  apply serialize_using k.arrayId stack room target hs small nonempty _ h0 h1 h2 h3
  intro l t mz st hs' ne tm args
  obtain ⟨out,r,ex,post⟩ := k.call fields st room hs' sbm ne small
    (blk := List.replicate 24 0) (d := 5) (by simp [mz]) (by simp) tm args
  refine ⟨out,r,ex,?_⟩
  rcases post with ⟨hr,owned,state⟩ | hf
  · exact .inl ⟨hr,owned,state.val,state.owned,state.frame⟩
  · exact .inr hf

end NumberKind
end GlTF.C.Proofs
