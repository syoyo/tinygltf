import GlTF.C.Proofs.T7Owned

/-! The two recursive conversion loops and the extension map share an
    induction over the remaining source entries. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

/-- Read-only source blocks. Only occupied heap addresses are constrained. -/
def Reads (ref m : Mem) := ∀ x, x < stackBlockBase → (ref x).isSome → m x = ref x

variable {ref orig m n out : Mem} {b t depth i count : Nat} {v : Value} {ids cs : List Nat}
  {es : Entries} {lc : Locals} {p : Val}

theorem Reads.trans (a : Reads ref orig) (c : Reads orig m) : Reads ref m :=
  fun x low live => (c x low (by rw [a x low live]; exact live)).trans (a x low live)

theorem Preserved.reads (h : Preserved orig m b t) (hb : stackBlockBase ≤ b ∨ orig b = none)
    (ht : stackBlockBase ≤ t) : Reads orig m := by
  intro x low live
  apply h x live _ (by omega) (lowMeta low)
  intro e
  subst x
  rcases hb with high | empty
  · omega
  · simp [empty] at live

def countZero : Expr := .cast IntTy.u32 (.const (.int IntTy.i32 0))
def ret (ok : Bool) : Stmt := .ret (some (.const (status ok)))
def free (i : Nat) : Stmt := .call none 110 [.var i]
def check (i : Nat) (fail : Stmt) : Stmt := .ite (.un .lnot IntTy.i32 (.var i)) fail .skip
def slicePtr (x : Expr) : Expr :=
  let data := Expr.load .ptr (.field x 0)
  .cond data data (.const (.ptr 4096 5375))
def sliceLen (x : Expr) : Expr :=
  .cast IntTy.u64 (.cond (.load .ptr (.field x 0)) (.load (.int IntTy.u32) (.field x 8)) countZero)

def SliceEv (lc : Locals) (ref m : Mem) (x : Expr) (bytes : Bytes) :=
  ∃ kb ko, EvE Gen.prog ⟨lc,m,false⟩ (slicePtr x) (.ptr kb ko) ∧
    EvE Gen.prog ⟨lc,m,false⟩ (sliceLen x) (.int IntTy.u64 bytes.length) ∧ Slice ref kb ko bytes

inductive Mode where
  | arr | obj | ext
  deriving DecidableEq

namespace Mode
def src (k : Mode) := if k = ext then 1 else 0
def dst (k : Mode) := if k = ext then 6 else 1
def tmp (k : Mode) := if k = ext then 5 else 4
def offset : Mode → Nat | arr => 32 | obj => 48 | ext => 8
def lengthE (k : Mode) : Expr := .load (.int IntTy.u32) (.field (.var k.src) (k.offset+8))
def atIndex (k : Mode) : Expr :=
  .index (.load .ptr (.field (.var k.src) k.offset)) (.var 2) (if k = arr then 80 else 96)
def childE (k : Mode) : Expr := if k = arr then k.atIndex else .field k.atIndex 16
def keyE (k : Mode) : Expr := .field k.atIndex 0
def test (k : Mode) : Expr := .bin .lt (some IntTy.u32) (.var 2) k.lengthE
def failure (k : Mode) : Stmt := if k = ext then ret false else .seq (free 1) (ret false)
def insert (k : Mode) : Stmt := if k = arr then .call (some 3) 294 [.var 1,.var 4]
  else .call (some 3) 267 [.var k.dst,slicePtr k.keyE,sliceLen k.keyE,.var k.tmp]
def cleanup (k : Mode) := if k = arr then k.failure else .seq (free k.tmp) k.failure
def step (k : Mode) : Stmt := .seq (.callS (some 3) 324 [k.childE,.var k.tmp])
  (.seq (check 3 k.failure) (.seq k.insert (check 3 k.cleanup)))
def next : Stmt := .set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 2)) (.const (.int IntTy.u32 1))))
def loop (k : Mode) : Stmt := .loop (.ite k.test k.step .brk) next

theorem arr_loop : arr.loop = Gen.tg3__value_to_json_loop0 := rfl
theorem obj_loop : obj.loop = Gen.tg3__value_to_json_loop1 := rfl
theorem ext_loop : ext.loop = Gen.tg3__serialize_extras_ext_loop0 := rfl

def value (k : Mode) (acc : Entries) : Value :=
  if k = arr then .array (acc.map Prod.snd) else .object acc

def add (k : Mode) (acc : Entries) (e : Bytes × Value) : Entries :=
  if k = arr then acc ++ [(e.1,Write.dedup e.2)] else Write.setKey e.1 (Write.dedup e.2) acc

def result (k : Mode) (acc todo : Entries) : Value :=
  if k = arr then .array (acc.map Prod.snd ++ Write.dedupList (todo.map Prod.snd))
  else .object (Write.dedupEntries acc todo)

theorem result_cons (k : Mode) (acc todo : Entries) (e : Bytes × Value) :
    k.result acc (e::todo) = k.result (k.add acc e) todo := by
  cases e
  cases k <;> simp [result,add,Write.dedupEntries,Write.dedupList]

theorem add_length (k : Mode) (acc : Entries) (e : Bytes × Value) :
    (k.add acc e).length ≤ acc.length+1 := by
  unfold add
  split
  · simp
  · generalize Write.dedup e.2 = w
    induction acc with
    | nil => simp [Write.setKey]
    | cons a as ih =>
      simp only [Write.setKey,List.length_cons]
      split <;> simp <;> omega

/-- The source supplies reads only. No execution or postcondition of
    a recursive call is assumed by the input representation. -/
structure Stream (k : Mode) (R : Val → Value → Prop) (ref : Mem) (p : Val)
    (i count : Nat) (todo : Entries) (acc : Entries := []) : Prop where
  small : count < 4294967296
  remaining : i + todo.length = count
  length : ∀ {m : Mem} {lc : Locals}, Reads ref m → lc k.src = some p →
    EvE Gen.prog ⟨lc,m,false⟩ k.lengthE (.int IntTy.u32 count)
  entry : ∀ j e, todo[j]? = some e → ∃ q, R q e.2 ∧
    (∀ {m : Mem} {lc : Locals}, Reads ref m → lc k.src = some p → lc 2 = some (.int IntTy.u32 (i+j)) →
      EvE Gen.prog ⟨lc,m,false⟩ k.childE q) ∧
    (k ≠ arr → ∀ {m : Mem} {lc : Locals}, Reads ref m → lc k.src = some p →
      lc 2 = some (.int IntTy.u32 (i+j)) → SliceEv lc ref m k.keyE e.1)

  -- A zero-length lookup is safe when no earlier key has zero length.
  names : k ≠ arr → ∀ j e, todo[j]? = some e →
    e.1 ≠ [] ∨ ∀ x ∈ (todo.take j).foldl k.add acc, x.1 ≠ []

structure Vars (k : Mode) (lc : Locals) (p : Val) (b t i : Nat) : Prop where
  source : lc k.src = some p
  target : lc k.dst = some (.ptr b 0)
  temp : lc k.tmp = some (.ptr t 0)
  index : lc 2 = some (.int IntTy.u32 i)

variable {k : Mode} {R : Val → Value → Prop} {acc todo : Entries}

theorem Vars.status (h : k.Vars lc p b t i) (ok : Bool) :
    k.Vars (lc.upd 3 (Convert.status ok)) p b t i := by
  obtain ⟨a,c,d,e⟩ := h
  cases k <;> constructor <;> simp_all [src,dst,tmp]
theorem Vars.next (h : k.Vars lc p b t i) :
    k.Vars (lc.upd 2 (.int IntTy.u32 (i+1))) p b t (i+1) := by
  obtain ⟨a,c,d,e⟩ := h
  cases k <;> constructor <;> simp_all [src,dst,tmp]

def Aborted (k : Mode) (orig out : Mem) (b t : Nat) : Prop :=
  if k = ext then Failed orig out b t
  else Tree orig out b .null [] ∧ Preserved orig out b t

theorem abort (h : k.Vars lc p b t i) (bm : b ≠ allocMetaBlockId)
    (fail : Failed orig m b t) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ k.failure (.ret (some (status false)))
      ⟨lc,out,false⟩ ∧ k.Aborted orig out b t := by
  by_cases e : k = ext
  · rw [failure,ite_eq_left e]
    exact ⟨_,ExS.ret (EvE.const _),by simpa [Aborted,e] using fail⟩
  have hp : lc 1 = some (.ptr b 0) := by simpa [dst,e] using h.target
  obtain ⟨_,ex,tree,keep⟩ := dispose_call fail.1 bm hp
  rw [failure,ite_eq_right e]
  refine ⟨_,ExS.seq ex (ExS.ret (EvE.const _)),?_⟩
  rw [Aborted,ite_eq_right e]
  exact ⟨tree,fun x live xb xt xm => (keep _ live xb).trans (fail.2 _ live xb xt xm)⟩

theorem inserted (h : Pair orig m b t (k.value acc) (Write.dedup v) ids cs)
    (st : StackPrefix m depth) (vars : k.Vars lc p b t i)
    (small : acc.length < 4294967296) {key : Bytes}
    (keyOk : k ≠ arr → (key ≠ [] ∨ ∀ x ∈ acc, x.1 ≠ []) ∧ SliceEv lc orig m k.keyE key)
    (reads : Reads orig m) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ k.insert .normal ⟨lc.upd 3 (status ok),out,false⟩ ∧
      if ok then Joined orig m out depth b t (k.value (k.add acc (key,v)))
      else ∃ last, ExS Gen.prog ⟨lc.upd 3 (status false),out,false⟩ k.cleanup
        (.ret (some (status false))) ⟨lc.upd 3 (status false),last,false⟩ ∧ k.Aborted orig last b t := by
  have bm := valAt_meta' h.parent.val
  by_cases e : k = arr
  · subst k
    obtain ⟨ok,out,ex,post⟩ := h.push (d := 3) (vs := acc.map Prod.snd) st
      (by simpa using small) vars.target vars.temp
    refine ⟨ok,out,ex,?_⟩
    cases ok with
    | false => exact abort (vars.status false) bm post
    | true => simpa [value,add] using post
  have par : Pair orig m b t (.object acc) (Write.dedup v) ids cs := by simpa [value,e] using h
  obtain ⟨ne,kb,ko,ptr,len,slice⟩ := keyOk e
  obtain ⟨buf,hm,sz,bytes⟩ := slice.data
  have live : (orig kb).isSome := by simp [hm]
  have slice' : Slice m kb ko key :=
    {slice with data := ⟨_,(reads _ slice.low live).trans hm,sz,bytes⟩}
  obtain ⟨ok,out,ex,post⟩ := par.setN (d := 3) st (by omega) slice' live ne
    (EvE.var vars.target) ptr len vars.temp (by cases k <;> decide)
  rw [insert,ite_eq_right e]
  refine ⟨ok,out,ex,?_⟩
  cases ok with
  | true => simpa [value,add,e] using post
  | false =>
    obtain ⟨last,free,fail,_⟩ := post
    obtain ⟨_,ab,done⟩ := abort (vars.status false) bm fail
    simp only [Bool.false_eq_true,ite_false,cleanup,ite_eq_right e]
    exact ⟨_,ExS.seq free ab,done⟩

def Recurse (R : Val → Value → Prop) (ref : Mem) (depth : Nat) :=
  ∀ {q v m t lc args d}, R q v → Reads ref m → StackPrefix m depth → Cell m t →
    EvArgs Gen.prog ⟨lc,m,false⟩ args [q,.ptr t 0] →
    ∃ ok n, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 324 args) .normal
      ⟨lc.upd d (status ok),n,false⟩ ∧ Post m n t (Write.dedup v) ok ∧ StackPrefix n depth

theorem run (stream : k.Stream R ref p i count todo acc) (recCall : Recurse R ref depth)
    (read : Reads ref orig) (hb : stackBlockBase ≤ b ∨ orig b = none) (bt : b ≠ t)
    (st : StackPrefix m depth) (tmpCell : Cell m t)
    (tree : Tree orig m b (k.value acc) ids) (fr : Preserved orig m b t)
    (vars : k.Vars lc p b t i) (bound : acc.length ≤ i) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ k.loop r ⟨l,out,false⟩ ∧
      ((r = .normal ∧ (∃ owned, Tree orig out b (k.result acc todo) owned) ∧
        StackPrefix out depth ∧ Preserved orig out b t ∧ ∀ j, j ≠ 2 → j ≠ 3 → l j = lc j) ∨
       (r = .ret (some (status false)) ∧ k.Aborted orig out b t)) := by
  induction todo generalizing i acc ids m lc with
  | nil =>
    have eq := stream.remaining
    simp at eq
    subst i
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ k.test (boolVal false) := by
      have e := evalBin_lt_u32 count count stream.small stream.small
      rw [decide_eq_false (Nat.lt_irrefl _)] at e
      exact EvE.bin (EvE.var vars.index)
        (stream.length (read.trans (fr.reads hb tmpCell.1)) vars.source) e
    refine ⟨_,_,_,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),
      .inl ⟨rfl,⟨ids,?_⟩,st,fr,by simp⟩⟩
    simpa [result,value,Write.dedupEntries,Write.dedupList] using tree
  | cons e rest ih =>
    obtain ⟨small,rem,len,entry,names⟩ := stream
    simp only [List.length_cons] at rem
    have high := tmpCell.1
    have rd := read.trans (fr.reads hb high)
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ k.test (boolVal true) :=
      EvE.bin (EvE.var vars.index) (len rd vars.source) (by
        rw [evalBin_lt_u32 i count (by omega) small,decide_eq_true (by omega)])
    obtain ⟨q,child,addr,key⟩ := entry 0 e rfl
    have args : EvArgs Gen.prog ⟨lc,m,false⟩ [k.childE,.var k.tmp] [q,.ptr t 0] :=
      EvArgs.cons (addr rd vars.source vars.index) (EvArgs.cons (EvE.var vars.temp) EvArgs.nil)
    obtain ⟨ok,n,call,⟨keep,cs,item⟩,st'⟩ := recCall (d := 3) child rd st tmpCell args
    have bm := valAt_meta' tree.val
    have live := tree.keep high bt keep
    cases ok with
    | false =>
      obtain ⟨_,free,post⟩ := abort (vars.status false) bm ⟨live.dispose,fr.child keep⟩
      have run : ExS Gen.prog ⟨lc,m,false⟩ k.step (.ret (some (status false))) _ :=
        ExS.seq call (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
          (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl free))
      exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl run),.inr ⟨rfl,post⟩⟩
    | true =>
      have pair := Pair.make tree fr hb high bt keep item
      let l := lc.upd 3 (status true)
      have skip : ExS Gen.prog ⟨l,n,false⟩ (check 3 k.failure) .normal ⟨l,n,false⟩ :=
        ExS.ite (bc := false) (vc := boolVal false)
          (EvE.un (EvE.var (v := status true) (by simp [l])) rfl) rfl ExS.skip
      have rn := pair.frame.reads hb high
      have keyOk : k ≠ arr → (e.1 ≠ [] ∨ ∀ x ∈ acc, x.1 ≠ []) ∧ SliceEv l orig n k.keyE e.1 := by
        intro ne
        have nonempty := names ne 0 e rfl
        obtain ⟨a,o,ptr,le,slice⟩ := key ne (read.trans rn) (vars.status true).source (vars.status true).index
        obtain ⟨buf,hm,sz,bytes⟩ := slice.data
        exact ⟨nonempty,a,o,ptr,le,{slice with data :=
          ⟨_,(read _ slice.low (by simp [hm])).trans hm,sz,bytes⟩}⟩
      obtain ⟨ok,out,addCall,done⟩ := inserted pair st' (vars.status true) (by omega) keyOk rn
      cases ok with
      | false =>
        obtain ⟨_,free,fail⟩ := done
        have run : ExS Gen.prog ⟨lc,m,false⟩ k.step (.ret (some (status false))) _ :=
          ExS.seq call (ExS.seq skip (ExS.seq addCall (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl free)))
        exact ⟨_,_,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl run),.inr ⟨rfl,fail⟩⟩
      | true =>
        obtain ⟨⟨owned,tree'⟩,tmp,st'',fr',_⟩ := done
        have run : ExS Gen.prog ⟨lc,m,false⟩ k.step .normal ⟨l.upd 3 (status true),out,false⟩ :=
          ExS.seq call (ExS.seq skip (ExS.seq addCall (ExS.ite (bc := false) (vc := boolVal false)
            (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip)))
        have vars' := (vars.status true).status true
        have advance : ExS Gen.prog ⟨l.upd 3 (status true),out,false⟩ next .normal
            ⟨(l.upd 3 (status true)).upd 2 (.int IntTy.u32 (i+1)),out,false⟩ :=
          ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var vars'.index)
            (vfree_cast_u32_self i (by omega))) (EvE.const _)
            (evalBin_add_u32 i 1 (by omega) (by decide) (by omega)))
            (vfree_cast_u32_self (i+1) (by omega)))
        have tail : k.Stream R ref p (i+1) count rest (k.add acc e) := by
          refine ⟨small,by omega,len,?_,?_⟩
          intro j x hx
          rw [show i+1+j = i+(j+1) by omega]
          exact entry (j+1) x hx
          exact fun ne j x hx => names ne (j+1) x hx
        obtain ⟨_,hm,space,_⟩ := valAt_type tmp
        have cell : Cell out t := ⟨high,tmpCell.2.1,_,hm,space⟩
        obtain ⟨last,mem,r,ex,post⟩ := ih tail st'' cell tree' fr' vars'.next
          (Nat.le_trans (k.add_length acc e) (Nat.succ_le_succ bound))
        rw [result_cons]
        refine ⟨_,_,_,ExS.loop_next (ExS.ite (bc := true) cmp rfl run) (.inl rfl)
          advance ex,post.imp_left ?_⟩
        rintro ⟨hr,hv,hs,hf,same⟩
        exact ⟨hr,hv,hs,hf,fun j j2 j3 => (same j j2 j3).trans (by simp [j2,j3])⟩

end Mode
end GlTF.C.Proofs.Convert
