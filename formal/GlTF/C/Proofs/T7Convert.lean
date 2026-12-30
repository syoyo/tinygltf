import GlTF.C.Proofs.T7ValueLoop

/-! Recursive conversion of model values to JSON, function 324. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json GlTF.C.Alloc
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {ref orig m n out : Mem} {b t depth i count : Nat} {v : Value} {ids : List Nat}
  {es : Entries} {lc : Locals} {p : Val} {k : Mode} {R : Val → Value → Prop}

theorem Cell.ofVal {o : Nat} (h : ValAt m b o v ids) (hb : stackBlockBase ≤ b)
    (bound : b < allocMetaBlockId) : Cell m b := by
  obtain ⟨_,hm,space,_⟩ := valAt_type h
  exact ⟨hb,bound,_,hm,by omega⟩

theorem stack_upd (st : StackPrefix m depth) {blk : Block} (live : (m b).isSome) :
    StackPrefix (m.upd b blk) depth :=
  stack_after (b := b) (t := b) st (by simp) (by simp) live live (by intros; simp_all)

theorem scalar {f : Nat} {arg : Val} {e : Expr}
    (init : ScalarInit f arg v) (cell : Cell m b)
    (hp : lc i = some (.ptr b 0)) (ev : EvE Gen.prog ⟨lc,m,false⟩ e arg) :
    ∃ blk, ExS Gen.prog ⟨lc,m,false⟩ (.call none f [.var i,e]) .normal
      ⟨lc,m.upd b blk,false⟩ ∧ ValAt (m.upd b blk) b 0 v [] := by
  obtain ⟨_,bm,blk,hm,len⟩ := cell
  have args := EvArgs.cons (EvE.var hp) (EvArgs.cons ev EvArgs.nil)
  cases init with
  | bool x =>
    obtain ⟨_,ex,h⟩ := value_init_bool_correct (frameLocals [0,1] [.ptr b 0,.int IntTy.i32 x])
      m b 0 blk x rfl rfl hm len (Nat.ne_of_lt bm)
    exact ⟨_,ExS.call (f := 259) (fn := Gen.tg3json_value_init_bool) args rfl rfl ex (.inl rfl),h⟩
  | int x =>
    obtain ⟨_,ex,h⟩ := value_init_int_correct
      (frameLocals [0,1] [.ptr b 0,.int IntTy.i64 (IntTy.i64.wrap x)])
      m b 0 blk x rfl rfl hm len (Nat.ne_of_lt bm)
    exact ⟨_,ExS.call (f := 260) (fn := Gen.tg3json_value_init_int) args rfl rfl ex (.inl rfl),h⟩
  | real x bound =>
    obtain ⟨_,ex,h⟩ := value_init_real_correct (frameLocals [0,1] [.ptr b 0,.f64 x])
      m b 0 blk x bound rfl rfl hm len (Nat.ne_of_lt bm)
    exact ⟨_,ExS.call (f := 261) (fn := Gen.tg3json_value_init_real) args rfl rfl ex (.inl rfl),h⟩

def containerId (k : Mode) := if k = .arr then 263 else 264

theorem container (k : Mode) (cell : Cell m b) (hp : lc i = some (.ptr b 0)) :
    ∃ blk, ExS Gen.prog ⟨lc,m,false⟩ (.call none (containerId k) [.var i]) .normal
      ⟨lc,m.upd b blk,false⟩ ∧ ValAt (m.upd b blk) b 0 (k.value []) [] := by
  obtain ⟨_,bm,blk,hm,len⟩ := cell
  have args : EvArgs Gen.prog ⟨lc,m,false⟩ [.var i] [.ptr b 0] :=
    EvArgs.cons (EvE.var hp) EvArgs.nil
  cases k with
  | arr =>
    obtain ⟨_,ex,h⟩ := value_init_array_correct (frameLocals [0] [.ptr b 0])
      m b 0 blk rfl hm len (Nat.ne_of_lt bm)
    exact ⟨_,ExS.call (f := 263) (fn := Gen.tg3json_value_init_array) args rfl rfl ex (.inl rfl),h⟩
  | obj | ext =>
    obtain ⟨_,ex,h⟩ := value_init_object_correct (frameLocals [0] [.ptr b 0])
      m b 0 blk rfl hm len (Nat.ne_of_lt bm)
    exact ⟨_,ExS.call (f := 264) (fn := Gen.tg3json_value_init_object) args rfl rfl ex (.inl rfl),h⟩

theorem string {kb ko d : Nat} {key : Bytes} {a le : Expr}
    (cell : Cell m b) (hp : lc i = some (.ptr b 0))
    (src : Slice m kb ko key) (addr : EvE Gen.prog ⟨lc,m,false⟩ a (.ptr kb ko))
    (length : EvE Gen.prog ⟨lc,m,false⟩ le (.int IntTy.u64 key.length)) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 262 [.var i,a,le]) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Post m out b (.string key) ok ∧
      ∀ x, stackBlockBase ≤ x → x ≠ b → x ≠ allocMetaBlockId → out x = m x := by
  obtain ⟨high,bm,blk,hm,len⟩ := cell
  obtain ⟨buf,hk,space,bytes⟩ := src.data
  have low := src.low
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr kb ko,.int IntTy.u64 key.length]
  let before := m.upd b (splice (valInitBlock blk 0) 0 (encodeLE 4 4))
  have args := EvArgs.cons (EvE.var hp) (EvArgs.cons addr (EvArgs.cons length EvArgs.nil))
  obtain ⟨id,mid,ha⟩ := string_alloc_result before (key.length+1)
  cases id with
  | none =>
    obtain ⟨_,body,hv,fr⟩ := value_init_string_n_fail l m mid b 0 kb ko key.length blk
      rfl (.inl rfl) rfl hm len (Nat.ne_of_lt bm) src.size ha
    exact ⟨false,_,ExS.call_dst (d := d) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      args rfl rfl body,⟨fun x _ xb _ _ => fr x xb,[],hv,by simp⟩,fun x _ xb _ => fr x xb⟩
  | some a =>
    obtain ⟨_,body,hv⟩ := value_init_string_n_correct l m b 0 kb ko blk buf key.length
      rfl (.inl rfl) rfl hm len hk space (by omega) (Nat.ne_of_lt bm) (lowMeta low) src.size ha
    obtain ⟨empty,alow,_⟩ := allocStep_success ha
    have ab : a ≠ b := by omega
    have fresh : m a = none := by simpa [before,ab] using empty
    rw [bytes] at hv body
    refine ⟨true,_,ExS.call_dst (d := d) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      args rfl rfl body,⟨?_,[a],hv,by simpa [Fresh] using And.intro alow fresh⟩,?_⟩
    · intro x live xb _ xm
      have xa : x ≠ a := fun e => by simp [e,fresh] at live
      simp [xb,xa,allocStep_success_other ha xm xa,before]
    · intro x hx xb xm
      have xa : x ≠ a := by omega
      simp [xb,xa,allocStep_success_other ha xm xa,before]

def tagE : Expr := .cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 0) 0))
def scalarE : Nat → Expr
  | 1 => .bin .ne (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 8)) (.const (.int IntTy.i32 0))
  | 2 => .load (.int IntTy.i64) (.field (.var 0) 8)
  | _ => .load .f64 (.field (.var 0) 8)
def strE : Expr := .field (.var 0) 16
def containerStmt (k : Mode) : Stmt :=
  .seq (.call none (containerId k) [.var 1]) (.seq (.seq (.set 2 countZero) k.loop) (ret true))
def arm (tag : Nat) : Stmt :=
  if tag = 4 then .seq (.call (some 3) 262 [.var 1,slicePtr strE,sliceLen strE]) (.ret (some (.var 3)))
  else if tag = 5 then containerStmt .arr
  else if tag = 7 then containerStmt .obj
  else if tag = 0 ∨ tag = 6 then ret true
  else .seq (.call none (258+tag) [.var 1,scalarE tag]) (ret true)
def casesOf : List Nat → Stmt
  | [] => .skip
  | t::ts => .ite (.bin .eq (some IntTy.u32) tagE (.const (.int IntTy.u32 t))) (arm t) (casesOf ts)
def tags := [0,1,2,3,4,5,7,6]
def dispatch : Stmt := .seq (casesOf tags) (ret false)
def body : Stmt := .seq (.ext (.stack 24) (some 4) []) (.seq (.call none 258 [.var 1])
  (.seq (.ite (.un .lnot IntTy.i32 (.var 0)) (ret true) .skip) dispatch))
theorem translated : Gen.tg3__value_to_json.body = body := rfl

private theorem select {tag : Nat} {r : Val} {s : State}
    (ev : EvE Gen.prog ⟨lc,m,false⟩ tagE (.int IntTy.u32 tag)) (bound : tag < 4294967296)
    (ts : List Nat) (small : ∀ x ∈ ts, x < 4294967296) (mem : tag ∈ ts)
    (run : ExS Gen.prog ⟨lc,m,false⟩ (arm tag) (.ret (some r)) s) :
    ExS Gen.prog ⟨lc,m,false⟩ (casesOf ts) (.ret (some r)) s := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    have cmp := EvE.bin ev (EvE.const _) (evalBin_eq_u32 _ _ bound (small a (by simp)))
    by_cases e : tag = a
    · rw [decide_eq_true e] at cmp
      subst a
      exact ExS.ite (bc := true) cmp rfl run
    · rw [decide_eq_false e] at cmp
      exact ExS.ite (bc := false) cmp rfl (ih (fun x hx => small _ (by simp [hx])) ((List.mem_cons.mp mem).resolve_left e))

/-- A source tree with at most the given number of simultaneously active
    conversion frames. The representation uses MiniC reads of the actual
    tagged union, including its conditional string pointer and length. -/
def Load (ref : Mem) (p : Val) (a : Expr) (x : Val) :=
  ∀ {m : Mem} {l : Locals}, Reads ref m → l 0 = some p → EvE Gen.prog ⟨l,m,false⟩ a x

inductive Payload (R : Val → Value → Prop) (ref : Mem) (p : Val) : Nat → Value → Prop
  | null : Payload R ref p 0 .null
  | binary : Payload R ref p 6 .null
  | bool (x : Nat) (ev : Load ref p (scalarE 1) (.int IntTy.i32 x)) : Payload R ref p 1 (.bool (x != 0))
  | int (x : Int) (ev : Load ref p (scalarE 2) (.int IntTy.i64 (IntTy.i64.wrap x))) : Payload R ref p 2 (.int x)
  | real (x : Nat) (bound : x < 18446744073709551616) (ev : Load ref p (scalarE 3) (.f64 x)) :
      Payload R ref p 3 (.real (Binary64.ofBits x))
  | string (s : Bytes) (ev : ∀ {m : Mem} {l : Locals}, Reads ref m → l 0 = some p → SliceEv l ref m strE s) :
      Payload R ref p 4 (.string s)
  | arr (vs : List Value) (stream : Mode.arr.Stream R ref p 0 vs.length (vs.map fun v => ([],v))) :
      Payload R ref p 5 (.array vs)
  | obj (es : Entries) (stream : Mode.obj.Stream R ref p 0 es.length es) :
      Payload R ref p 7 (.object es)

def Input (ref : Mem) : Nat → Val → Value → Prop
  | 0, _, _ => False
  | fuel+1, p, v => (p = .null ∧ v = .null) ∨
    ∃ a o tag, p = .ptr a o ∧ Load ref p tagE (.int IntTy.u32 tag) ∧
      Payload (Input ref fuel) ref p tag v

private def Runs (orig m : Mem) (lc : Locals) (b t : Nat) (st : Stmt) (v : Value) :=
  ∃ l n ok, ExS Gen.prog ⟨lc,m,false⟩ st (.ret (some (status ok))) ⟨l,n,false⟩ ∧
    Preserved orig n b t ∧ ∃ ids, Tree orig n b (if ok then v else .null) ids

private theorem container_run (mode : k ≠ .ext) (stream : k.Stream R ref p 0 count es)
    (recCall : Mode.Recurse R ref depth) (read : Reads ref orig)
    (st : StackPrefix m depth) (cell : Cell m b) (tmp : Cell m t) (bt : b ≠ t)
    (fr : Preserved orig m b t) (hp : lc 0 = some p)
    (hb : lc 1 = some (.ptr b 0)) (ht : lc 4 = some (.ptr t 0)) :
    Runs orig m lc b t (containerStmt k) (k.result [] es) := by
  obtain ⟨blk,ex,hv⟩ := container k cell hb
  let m' := m.upd b blk
  have live : (m b).isSome := by obtain ⟨_,_,_,e,_⟩ := cell; simp [e]
  have tc : Cell m' t := by
    obtain ⟨high,tm,buf,hm,space⟩ := tmp
    exact ⟨high,tm,buf,by simp [m',bt.symm,hm],space⟩
  have fr' : Preserved orig m' b t := fr.next fun x _ xb _ _ => by simp [m',xb]
  let l := lc.upd 2 (.int IntTy.u32 0)
  have vars : k.Vars l p b t 0 :=
    ⟨by simp [Mode.src,mode,l,hp],by simp [Mode.dst,mode,l,hb],
     by simp [Mode.tmp,mode,l,ht],by simp [l]⟩
  have init : ExS Gen.prog ⟨lc,m',false⟩ (.set 2 countZero) .normal ⟨l,m',false⟩ :=
    ExS.set (EvE.cast (EvE.const _) rfl)
  obtain ⟨last,out,r,loop,post⟩ := Mode.run stream recCall read (.inl cell.1) bt
    (stack_upd st live) tc ⟨hv,by simp⟩ fr' vars (by simp)
  rcases post with ⟨rfl,tree,_,frame,_⟩ | ⟨rfl,fail⟩
  · exact ⟨_,_,true,ExS.seq ex (ExS.seq (ExS.seq init loop) (ExS.ret (EvE.const _))),frame,tree⟩
  · rw [Mode.Aborted,ite_eq_right mode] at fail
    exact ⟨_,_,false,ExS.seq ex (ExS.seq_ret (ExS.seq init loop)),fail.2,[],fail.1⟩

private theorem scalar_run {tag : Nat} {x : Val}
    (eq : arm tag = .seq (.call none (258+tag) [.var 1,scalarE tag]) (ret true))
    (init : ScalarInit (258+tag) x (Write.dedup v))
    (cell : Cell m b) (hb : lc 1 = some (.ptr b 0)) (fr : Preserved orig m b t)
    (ev : EvE Gen.prog ⟨lc,m,false⟩ (scalarE tag) x) :
    Runs orig m lc b t (arm tag) (Write.dedup v) := by
  obtain ⟨_,ex,h⟩ := scalar init cell hb ev
  rw [eq]
  exact ⟨_,_,true,ExS.seq ex (ExS.ret (EvE.const _)),fr.next (fun x _ xb _ _ => by simp [xb]),[],h,by simp⟩

private theorem dispatch_run {tag : Nat}
    (data : Payload R ref p tag v) (tagAt : Load ref p tagE (.int IntTy.u32 tag))
    (recCall : Mode.Recurse R ref depth) (read : Reads ref orig)
    (st : StackPrefix m depth) (cell : Cell m b) (tmp : Cell m t) (bt : b ≠ t)
    (fr : Preserved orig m b t) (hp : lc 0 = some p)
    (hb : lc 1 = some (.ptr b 0)) (ht : lc 4 = some (.ptr t 0)) (null : ValAt m b 0 .null []) :
    Runs orig m lc b t dispatch (Write.dedup v) := by
  have rd := read.trans (fr.reads (.inl cell.1) tmp.1)
  have mem : tag ∈ tags := by cases data <;> decide
  have run : Runs orig m lc b t (arm tag) (Write.dedup v) := by
    cases data with
    | null | binary => exact ⟨_,_,true,ExS.ret (EvE.const _),fr,[],null,by simp⟩
    | bool x ev => exact scalar_run rfl (.bool x) cell hb fr (ev rd hp)
    | int x ev => exact scalar_run rfl (.int x) cell hb fr (ev rd hp)
    | real x small ev => exact scalar_run rfl (.real x small) cell hb fr (ev rd hp)
    | string s ev =>
      obtain ⟨kb,ko,addr,len,slice⟩ := ev rd hp
      obtain ⟨_,hm,sz,bytes⟩ := slice.data
      have src : Slice m kb ko s :=
        {slice with data := ⟨_,(rd _ slice.low (by simp [hm])).trans hm,sz,bytes⟩}
      obtain ⟨ok,n,ex,⟨keep,ids,h⟩,_⟩ := string (d := 3) cell hb src addr len
      refine ⟨_,_,ok,ExS.seq ex (ExS.ret (EvE.var (by simp))),
        fr.next (fun x live xb _ xm => keep _ live xb xb xm),ids,h.val,?_⟩
      exact fun x hx => fr.lift cell.1 tmp.1 (h.fresh _ hx)
    | arr vs stream =>
      have e : Mode.arr.result [] (vs.map fun v => ([],v)) = Write.dedup (.array vs) := by
        simp [Mode.result,List.map_map,Function.comp_def,Write.dedup]
      rw [← e]
      exact container_run (by decide) stream recCall read st cell tmp bt fr hp hb ht
    | obj es stream => exact container_run (by decide) stream recCall read st cell tmp bt fr hp hb ht
  obtain ⟨l,n,ok,ex,h⟩ := run
  have small : ∀ x ∈ tags, x < 4294967296 := by decide
  exact ⟨_,_,ok,ExS.seq_ret (select (tagAt rd hp) (small _ mem) tags small mem ex),h⟩

/-- The depth bound is on active calls only. Siblings reuse one temporary.
    Successful results implement Write.dedup. Failure resets the output
    and preserves the caller's other live blocks. -/
theorem value_to_json (ref : Mem) (fuel depth : Nat) (room : depth + fuel ≤ 65536) :
    Mode.Recurse (Input ref fuel) ref depth := by
  induction fuel generalizing depth with
  | zero =>
    intro _ _ _ _ _ _ _ input
    exact False.elim input
  | succ fuel ih =>
    intro p v m b lc args d input read stack cell ev
    have cap : depth < 65536 := by omega
    let t := stackSlot depth
    let l := frameLocals [0,1] [p,.ptr b 0]
    let z := List.replicate 24 (0 : UInt8)
    let mz := m.upd t z
    let l4 := l.upd 4 (.ptr t 0)
    obtain ⟨high,bm,blk,hm,len⟩ := cell
    have empty : m t = none := stack.free _ (Nat.le_refl _) cap
    have bt : b ≠ t := by intro e; rw [e,empty] at hm; contradiction
    have push := stack.exec (lc := l) (p := Gen.prog) (d := 4) (n := 24) cap (by decide)
    have hmz : mz b = some blk := by simp [mz,bt,hm]
    have hp : l4 0 = some p := rfl
    have hb : l4 1 = some (.ptr b 0) := rfl
    have ht : l4 4 = some (.ptr t 0) := rfl
    obtain ⟨_,init,null,_⟩ := value_init_null_correct (frameLocals [0] [.ptr b 0])
      mz b 0 blk rfl hmz len (Nat.ne_of_lt bm)
    let n := mz.upd b (valInitBlock blk 0)
    have initCall : ExS Gen.prog ⟨l4,mz,false⟩ (.call none 258 [.var 1]) .normal ⟨l4,n,false⟩ :=
      ExS.call (p := Gen.prog) (s := ⟨l4,mz,false⟩) (f := 258) (fn := Gen.tg3json_value_init_null)
        (EvArgs.cons (EvE.var hb) EvArgs.nil) rfl rfl init (.inl rfl)
    have fr : Preserved m n b t := fun x _ xb xt _ => by simp [n,mz,xb,xt]
    have st : StackPrefix n (depth+1) := stack_upd (stack.push cap z) (by change (mz b).isSome; simp [hmz])
    have tc : Cell n t := ⟨(stackSlot_bounds cap).1,(stackSlot_bounds cap).2.2,z,
      by simp [n,mz,bt.symm],by simp [z]⟩
    have run : Runs m m l b t body (Write.dedup v) := by
      rw [Input] at input
      rcases input with ⟨e,rfl⟩ | ⟨a,o,tag,e,tagAt,data⟩
      · rw [e] at hp
        exact ⟨_,_,true,ExS.seq push (ExS.seq initCall (ExS.seq_ret (ExS.ite (bc := true)
          (evLnotNull (EvE.var hp)) rfl (ExS.ret (EvE.const _))))),fr,[],null,by simp⟩
      · obtain ⟨last,out,ok,ex,post⟩ := dispatch_run data tagAt (ih (depth+1) (by omega))
          read st (Cell.ofVal null high bm) tc bt fr hp hb ht null
        rw [e] at hp
        exact ⟨_,_,ok,ExS.seq push (ExS.seq initCall (ExS.seq
          (ExS.ite (bc := false) (evLnotPtr (EvE.var hp)) rfl ExS.skip) ex)),post⟩
    obtain ⟨last,out,ok,ex,frame,owned,tree⟩ := run
    have post := restorePost tc.1 empty (by simp [hm]) frame tree
    refine ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__value_to_json) ev rfl rfl ex,post,stack.restore ?_⟩
    intro j hj
    have live := stack.used j hj
    by_cases e : stackSlot j = b
    · rw [e]; exact tree.live
    have xt : stackSlot j ≠ t := by simp [t,stackSlot,show j ≠ depth by omega]
    change (out (stackSlot j)).isSome
    rw [frame _ live e xt (Nat.ne_of_lt (stackSlot_bounds (show j < 65536 by omega)).2.2)]
    exact live

private theorem miss {tag : Nat}
    (ev : EvE Gen.prog ⟨lc,m,false⟩ tagE (.int IntTy.u32 tag)) (bound : tag < 4294967296)
    (ts : List Nat) (small : ∀ x ∈ ts, x < 4294967296) (absent : tag ∉ ts) :
    ExS Gen.prog ⟨lc,m,false⟩ (casesOf ts) .normal ⟨lc,m,false⟩ := by
  induction ts with
  | nil => exact ExS.skip
  | cons a ts ih =>
    have cmp := EvE.bin ev (EvE.const _) (evalBin_eq_u32 _ _ bound (small a (by simp)))
    simp only [List.mem_cons,not_or] at absent
    rw [decide_eq_false absent.1] at cmp
    exact ExS.ite (bc := false) cmp rfl (ih (fun x hx => small _ (by simp [hx])) absent.2)

/-- An unsupported tag returns failure with a null output and no allocations. -/
theorem invalid_tag {a o d tag : Nat} {args : List Expr}
    (tagAt : Load m (.ptr a o) tagE (.int IntTy.u32 tag))
    (bound : tag < 4294967296) (unknown : 8 ≤ tag)
    (stack : StackPrefix m depth) (cap : depth < 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr a o,.ptr b 0]) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 324 args) .normal
      ⟨lc.upd d (status false),out,false⟩ ∧ ValAt out b 0 .null [] ∧ ∀ x, x ≠ b → out x = m x := by
  let p := Val.ptr a o
  let t := stackSlot depth
  let l := frameLocals [0,1] [p,.ptr b 0]
  let z := List.replicate 24 (0 : UInt8)
  let mz := m.upd t z
  let l4 := l.upd 4 (.ptr t 0)
  obtain ⟨high,bm,blk,hm,len⟩ := cell
  have empty : m t = none := stack.free _ (Nat.le_refl _) cap
  have bt : b ≠ t := by intro e; rw [e,empty] at hm; contradiction
  have push := stack.exec (lc := l) (p := Gen.prog) (d := 4) (n := 24) cap (by decide)
  have hmz : mz b = some blk := by simp [mz,bt,hm]
  have hp : l4 0 = some p := rfl
  have hb : l4 1 = some (.ptr b 0) := rfl
  obtain ⟨_,init,null,_⟩ := value_init_null_correct (frameLocals [0] [.ptr b 0])
    mz b 0 blk rfl hmz len (Nat.ne_of_lt bm)
  let n := mz.upd b (valInitBlock blk 0)
  have initCall : ExS Gen.prog ⟨l4,mz,false⟩ (.call none 258 [.var 1]) .normal ⟨l4,n,false⟩ :=
    ExS.call (p := Gen.prog) (s := ⟨l4,mz,false⟩) (f := 258) (fn := Gen.tg3json_value_init_null)
      (EvArgs.cons (EvE.var hb) EvArgs.nil) rfl rfl init (.inl rfl)
  have fr : Preserved m n b t := fun x _ xb xt _ => by simp [n,mz,xb,xt]
  have cmp := miss (tagAt (fr.reads (.inl high) (stackSlot_bounds cap).1) hp) bound tags
    (by decide) (by simp [tags]; omega)
  have ex : ExS Gen.prog ⟨l,m,false⟩ body (.ret (some (status false))) ⟨l4,n,false⟩ :=
    ExS.seq push (ExS.seq initCall (ExS.seq
      (ExS.ite (bc := false) (evLnotPtr (EvE.var hp)) rfl ExS.skip)
      (ExS.seq cmp (ExS.ret (EvE.const _)))))
  refine ⟨_,ExS.callS_dst (fn := Gen.tg3__value_to_json) ev rfl rfl ex,
    null.congr (restore_live (by simp [hm])) (by simp),?_⟩
  intro x xb
  by_cases xt : x = t
  · subst x
    exact (restore_new (stackSlot_bounds cap).1 empty).trans empty.symm
  exact restore_frame (by simp [n,mz,xt,xb])

end GlTF.C.Proofs.Convert
