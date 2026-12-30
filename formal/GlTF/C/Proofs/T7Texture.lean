import GlTF.C.Proofs.T7Extras
import GlTF.C.Proofs.T7ExtFields

/-! Functions 326–328. All three texture-info writers share the same
    short-circuiting sequence and cleanup. -/
namespace GlTF.C.Proofs.Convert.Texture
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

inductive Kind where | plain | normal | occlusion
  deriving DecidableEq

namespace Kind
def fid : Kind → Nat | plain => 326 | normal => 327 | occlusion => 328
def factor (k : Kind) := if k = normal then str "scale" else str "strength"
def offset (k : Kind) := if k = normal then 93 else 4412
def extra (k : Kind) : Expr := .field (.var 2) (if k = plain then 8 else 16)
end Kind

abbrev one : Nat := 4607182418800017408
def indexE : Expr := .load (.int IntTy.i32) (.field (.var 2) 0)
def coordE : Expr := .load (.int IntTy.i32) (.field (.var 2) 4)
def factorE : Expr := .load .f64 (.field (.var 2) 8)
def negative : Expr := .bin .lt (some IntTy.i32) indexE (.const (.int IntTy.i32 0))
def indexStmt : Stmt := .callS (some 5) 300 [.var 4,.const (.ptr 4096 4397),.cast IntTy.i64 indexE]
def coordStmt : Stmt := .callS (some 5) 312 [.var 4,.const (.ptr 4096 4403),coordE,
  .const (.int IntTy.i32 0),.var 3]
def factorStmt (k : Kind) : Stmt := .callS (some 5) 314 [.var 4,.const (.ptr 4096 k.offset),
  factorE,.const (.f64 one),.var 3]
def extrasStmt (k : Kind) : Stmt := .callS (some 5) 325 [.var 4,k.extra]
def takeStmt : Stmt := .call (some 5) 293 [.var 0,.var 1,.var 4]
def guarded (s : Stmt) : Stmt := .ite (.var 5) s .skip
def finish : Stmt := .seq (guarded takeStmt) (.seq (check 5 (.seq (free 4) (ret false))) (ret true))
def afterCoord (k : Kind) : Stmt :=
  let tail := Stmt.seq (guarded (extrasStmt k)) finish
  if k = .plain then tail else .seq (guarded (factorStmt k)) tail
def body (k : Kind) : Stmt :=
  .seq (.ext (.stack 24) (some 4) []) (.seq (.ite negative (ret true) .skip)
    (.seq (.call none 264 [.var 4]) (.seq indexStmt (.seq (guarded coordStmt) (afterCoord k)))))
theorem translated (k : Kind) : Gen.prog k.fid = some ⟨[0,1,2,3],body k⟩ := by cases k <;> rfl

structure Info where
  index : Nat
  coord : Nat
  bits : Nat
  ext : Write.Ext

def indexed (s : Info) : Entries := [(str "index",.int (IntTy.i32.toInt s.index))]
def omitCoord (s : Info) (wd : Nat) :=
  decide (IntTy.i32.toInt s.coord = IntTy.i32.toInt 0) && !(wd != 0)
def coords (s : Info) (wd : Nat) :=
  optional (omitCoord s wd) (str "texCoord") (.int (IntTy.i32.toInt s.coord)) (indexed s)
def omitFactor (s : Info) (wd : Nat) :=
  (!(f64IsNaN s.bits || f64IsNaN one) && decide (f64Key s.bits = f64Key one)) && !(wd != 0)
def scaled (k : Kind) (s : Info) (wd : Nat) :=
  if k = .plain then coords s wd else
    optional (omitFactor s wd) k.factor (.real (Binary64.ofBits s.bits)) (coords s wd)
def members (k : Kind) (s : Info) (wd : Nat) := Extras.result (scaled k s wd) s.ext
def result (k : Kind) (s : Info) (wd : Nat) (key : Bytes) (es : Entries) :=
  if IntTy.i32.toInt s.index < 0 then es else Write.setKey key (.object (members k s wd)) es

structure Keys (m : Mem) (k : Kind) : Prop where
  index : Key m 4096 4397 (str "index")
  coord : Key m 4096 4403 (str "texCoord")
  scale : k ≠ .plain → Key m 4096 k.offset k.factor
  extras : Extras.Keys m

def Field (m : Mem) (p : Val) (e : Expr) (v : Val) :=
  ∀ {n : Mem} {lc : Locals}, Reads m n → lc 2 = some p → EvE Gen.prog ⟨lc,n,false⟩ e v

structure Source (m : Mem) (k : Kind) (fuel : Nat) (p : Val) (s : Info) : Prop where
  coord : Field m p coordE (.int IntTy.i32 s.coord)
  bound : s.coord < 4294967296
  scale : k ≠ .plain → Field m p factorE (.f64 s.bits) ∧ s.bits < 18446744073709551616
  extra : ∃ a o, Field m p k.extra (.ptr a o) ∧ Extras.Source m fuel (.ptr a o) s.ext

variable {orig m n out : Mem} {b t depth fuel kb ko wd : Nat} {es xs : Entries}
  {key : Bytes} {lc : Locals} {k : Kind} {s : Info} {p : Val} {ok : Bool}

private theorem freshKey {name : Bytes} {v : Value}
    (ne : name ≠ extKey) (h : Absent es) : Absent (Write.setKey name v es) := by
  have e : get? (.object es) extKey = none := by
    unfold Absent at h
    simp [get?,h]
  simpa [get?,Absent] using (Write.get?_setKey_ne ne v es).trans e

theorem noExt (k : Kind) (s : Info) (wd : Nat) :
    Absent (Extras.afterExtra (scaled k s wd) s.ext) := by
  have base : Absent (indexed s) := by simp [Absent,indexed,show (str "index" == extKey) = false by decide]
  have coord : Absent (coords s wd) := by
    unfold coords optional
    split
    · exact base
    · exact freshKey (by decide) base
  have scale : Absent (scaled k s wd) := by
    unfold scaled optional
    split
    · exact coord
    · split
      · exact coord
      · exact freshKey (by cases k <;> decide) coord
  unfold Extras.afterExtra
  split
  · exact scale
  · exact freshKey (by decide) scale

theorem sizes (k : Kind) (s : Info) (wd : Nat) :
    (coords s wd).length ≤ 2 ∧ (scaled k s wd).length ≤ 3 := by
  have h : (coords s wd).length ≤ 2 := by
    unfold coords optional
    split
    · exact Nat.le_succ _
    · exact Extras.set_length _ _ _
  refine ⟨h,?_⟩
  unfold scaled optional
  split
  · omega
  · split
    · omega
    · exact Nat.le_trans (Extras.set_length _ _ _) (by omega)

structure Vars (lc : Locals) (b kb ko t wd : Nat) (p : Val) : Prop where
  parent : lc 0 = some (.ptr b 0)
  key : lc 1 = some (.ptr kb ko)
  info : lc 2 = some p
  defaults : lc 3 = some (.int IntTy.i32 wd)
  temp : lc 4 = some (.ptr t 0)

theorem Vars.next (v : Vars lc b kb ko t wd p) (ok : Bool) :
    Vars (lc.upd 5 (status ok)) b kb ko t wd p :=
  ⟨by simp [v.parent],by simp [v.key],by simp [v.info],by simp [v.defaults],by simp [v.temp]⟩

private def Action (m n : Mem) (depth t : Nat) (lc : Locals) (stmt : Stmt) (after : Entries) :=
  ∃ next last, ExS Gen.prog ⟨lc,n,false⟩ stmt .normal
    ⟨lc.upd 5 (status next),last,false⟩ ∧ Done m last depth t after next

private theorem guard_action {stmt : Stmt} {after : Entries}
    (post : Done m n depth t xs ok) (flag : lc 5 = some (status ok))
    (action : Obj m n depth t xs → Action m n depth t lc stmt after) :
    Action m n depth t lc (guarded stmt) after := by
  cases ok with
  | false =>
    have eq : lc.upd 5 (status false) = lc := by
      funext i
      by_cases e : i = 5
      · simp [e,flag]
      · simp [e]
    refine ⟨false,n,?_,post⟩
    rw [eq]
    exact ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip
  | true =>
    obtain ⟨_,_,ex,res⟩ := action post
    exact ⟨_,_,ExS.ite (bc := true) (EvE.var flag) rfl ex,res⟩

private def Runs (orig n : Mem) (lc : Locals) (depth b : Nat) (stmt : Stmt) (after : Entries) :=
  ∃ last out ok, ExS Gen.prog ⟨lc,n,false⟩ stmt (.ret (some (status ok))) ⟨last,out,false⟩ ∧
    Done orig out depth b after ok

private theorem cleanup (ht : lc 4 = some (.ptr t 0)) (flag : lc 5 = some (status false))
    (tm : t ≠ allocMetaBlockId) (tmp : Disposable m n t) :
    ∃ out, ExS Gen.prog ⟨lc,n,false⟩
      (.seq (check 5 (.seq (free 4) (ret false))) (ret true)) (.ret (some (status false)))
      ⟨lc,out,false⟩ ∧ ∀ x, (m x).isSome → x ≠ t → out x = n x := by
  obtain ⟨_,ex,_,keep⟩ := dispose_call tmp tm ht
  exact ⟨_,ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
    (EvE.un (EvE.var flag) rfl) rfl (ExS.seq ex (ExS.ret (EvE.const _)))),keep⟩

private theorem finish_ok (h : Obj orig m depth b es)
    (room : depth < 65536) (size : 24*(es.length+1) < 18446744073709551616)
    (keyOk : Key orig kb ko key) (vars : Vars lc b kb ko (stackSlot depth) wd p)
    (post : Done m n (depth+1) (stackSlot depth) xs ok) (flag : lc 5 = some (status ok)) :
    Runs orig n lc (depth+1) b finish (Write.setKey key (.object xs) es) := by
  let t := stackSlot depth
  have high : stackBlockBase ≤ t := (stackSlot_bounds room).1
  have tm : t ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds room).2.2
  obtain ⟨empty,bt,_⟩ := h.allocate room zeroCell
  obtain ⟨ids,parent⟩ := h.tree
  cases ok with
  | false =>
    obtain ⟨tmp,frame⟩ := post
    obtain ⟨out,ex,keep⟩ := cleanup vars.temp flag tm tmp
    have same : Preserved m out t t := fun x live xt _ xm =>
      (keep _ live xt).trans (frame _ live xt xt xm)
    refine ⟨_,_,false,ExS.seq (ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip) ex,
      (parent.keep high bt same).dispose,?_⟩
    intro x live xb _ xm
    have xt : x ≠ stackSlot depth := fun e => by simp [e,empty] at live
    have e := h.frame x live xb xb xm
    exact (same _ (by rw [e]; exact live) xt xt xm).trans e
  | true =>
    change Obj m n (depth+1) t xs at post
    obtain ⟨_,item⟩ := post.tree
    have pair := Pair.make parent (fun x live xb _ => h.frame x live xb xb)
      (.inl h.high) high bt post.frame item
    have ev : EvArgs Gen.prog ⟨lc,n,false⟩ [.var 0,.var 1,.var 4] [.ptr b 0,.ptr kb ko,.ptr t 0] :=
      EvArgs.cons (EvE.var vars.parent) (EvArgs.cons (EvE.var vars.key)
        (EvArgs.cons (EvE.var vars.temp) EvArgs.nil))
    obtain ⟨ok,mid,take,tmp,done⟩ := pair.take (d := 5) post.stack size keyOk ev
    let l := lc.upd 5 (status ok)
    have h5 : l 5 = some (status ok) := by simp [l]
    have run : ExS Gen.prog ⟨lc,n,false⟩ (guarded takeStmt) .normal ⟨l,mid,false⟩ :=
      ExS.ite (bc := true) (EvE.var flag) rfl take
    have lift (fr : Preserved orig mid b t) : Preserved orig mid b b := fun x live xb _ xm =>
      fr x live xb (fun e => by simp [e,t,empty] at live) xm
    cases ok with
    | true =>
      exact ⟨_,_,true,ExS.seq run (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var h5) rfl) rfl ExS.skip) (ExS.ret (EvE.const _))),
        done.stack,h.high,done.tree,lift done.frame⟩
    | false =>
      -- 293 has already consumed the item. The caller frees its null cell again.
      obtain ⟨out,ex,free⟩ := value_free_call l mid t 0 .null [] (.var 4)
        (EvE.var (vars.next false).temp) tm tmp
      have keep (x : Nat) (xt : x ≠ t) := free.2.2.2.1 x xt (by simp)
      obtain ⟨⟨v,ys,hv,fresh⟩,fr⟩ := done
      refine ⟨_,_,false,ExS.seq run (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var h5) rfl) rfl (ExS.seq ex (ExS.ret (EvE.const _))))),
        ⟨v,ys,vfree_ValW_frame hv ?_,fresh⟩,?_⟩
      · refine ⟨fun blk hm => ⟨_,(keep _ bt).trans hm,rfl,rfl⟩,?_⟩
        intro x hx
        exact keep _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (fresh x hx).1 high))
      · intro x live xb _ xm
        have xt : x ≠ t := fun e => by simp [e,t,empty] at live
        exact (keep _ xt).trans (fr _ live xb xt xm)

private theorem extras_ok (h : Obj orig m depth b es) (room : depth+fuel+4 ≤ 65536)
    (size : 24*(es.length+1) < 18446744073709551616) (keyOk : Key orig kb ko key)
    (keys : Keys m k) (src : Source m k fuel p s)
    (vars : Vars lc b kb ko (stackSlot depth) wd p)
    (post : Done m n (depth+1) (stackSlot depth) (scaled k s wd) ok) (flag : lc 5 = some (status ok)) :
    Runs orig n lc (depth+1) b (.seq (guarded (extrasStmt k)) finish)
      (Write.setKey key (.object (members k s wd)) es) := by
  have act : Action m n (depth+1) (stackSlot depth) lc (guarded (extrasStmt k)) (members k s wd) := by
    apply guard_action post flag
    intro obj
    obtain ⟨a,o,addr,extra⟩ := src.extra
    have len := (sizes k s wd).2
    exact Extras.call (d := 5) (lc := lc) (args := [.var 4,k.extra]) obj
      (by omega) (by omega) keys.extras extra (fun _ => noExt k s wd)
      (EvArgs.cons (EvE.var vars.temp) (EvArgs.cons (addr obj.reads vars.info) EvArgs.nil))
  obtain ⟨next,mid,ex,done⟩ := act
  obtain ⟨_,_,_,endEx,res⟩ := finish_ok h (by omega) size keyOk (vars.next next) done (by simp)
  exact ⟨_,_,_,ExS.seq ex endEx,res⟩

private theorem factor_ok (h : Obj orig m depth b es) (room : depth+fuel+4 ≤ 65536)
    (size : 24*(es.length+1) < 18446744073709551616) (keyOk : Key orig kb ko key)
    (keys : Keys m k) (src : Source m k fuel p s)
    (vars : Vars lc b kb ko (stackSlot depth) wd p)
    (post : Done m n (depth+1) (stackSlot depth) (coords s wd) ok) (flag : lc 5 = some (status ok)) :
    Runs orig n lc (depth+1) b (afterCoord k) (Write.setKey key (.object (members k s wd)) es) := by
  by_cases plain : k = .plain
  · subst k
    exact extras_ok h room size keyOk keys src vars post flag
  have act : Action m n (depth+1) (stackSlot depth) lc (guarded (factorStmt k)) (scaled k s wd) := by
    apply guard_action post flag
    intro obj
    obtain ⟨field,small⟩ := src.scale plain
    have len := (sizes k s wd).1
    rw [scaled,ite_eq_right plain]
    exact obj.defaultSet (lc := lc) (d := 5) (wd := wd)
      (args := [.var 4,.const (.ptr 4096 k.offset),factorE,.const (.f64 one),.var 3])
      (by omega) (keys.scale plain) (by omega) (.real s.bits one small (by decide))
      (EvArgs.cons (EvE.var vars.temp) (EvArgs.cons (EvE.const _)
        (EvArgs.cons (field obj.reads vars.info) (EvArgs.cons (EvE.const _)
          (EvArgs.cons (EvE.var vars.defaults) EvArgs.nil)))))
  obtain ⟨next,mid,ex,done⟩ := act
  obtain ⟨_,_,_,endEx,res⟩ := extras_ok h room size keyOk keys src (vars.next next) done (by simp)
  simp only [afterCoord,ite_eq_right plain]
  exact ⟨_,_,_,ExS.seq ex endEx,res⟩

private theorem coord_ok (h : Obj orig m depth b es) (room : depth+fuel+4 ≤ 65536)
    (size : 24*(es.length+1) < 18446744073709551616) (keyOk : Key orig kb ko key)
    (keys : Keys m k) (src : Source m k fuel p s)
    (vars : Vars lc b kb ko (stackSlot depth) wd p)
    (post : Done m n (depth+1) (stackSlot depth) (indexed s) ok) (flag : lc 5 = some (status ok)) :
    Runs orig n lc (depth+1) b (.seq (guarded coordStmt) (afterCoord k))
      (Write.setKey key (.object (members k s wd)) es) := by
  have act : Action m n (depth+1) (stackSlot depth) lc (guarded coordStmt) (coords s wd) := by
    apply guard_action post flag
    intro obj
    exact obj.defaultSet (lc := lc) (d := 5) (wd := wd)
      (args := [.var 4,.const (.ptr 4096 4403),coordE,.const (.int IntTy.i32 0),.var 3])
      (by omega) keys.coord (by simp [indexed]) (.int s.coord 0 src.bound (by decide))
      (EvArgs.cons (EvE.var vars.temp) (EvArgs.cons (EvE.const _)
        (EvArgs.cons (src.coord obj.reads vars.info) (EvArgs.cons (EvE.const _)
          (EvArgs.cons (EvE.var vars.defaults) EvArgs.nil)))))
  obtain ⟨next,mid,ex,done⟩ := act
  obtain ⟨_,_,_,endEx,res⟩ := factor_ok h room size keyOk keys src (vars.next next) done (by simp)
  exact ⟨_,_,_,ExS.seq ex endEx,res⟩

/-- A negative index skips all writes. On success a nonnegative index
    produces the nested object, respecting write_defaults. On failure the
    local value has been freed and the parent can still be freed. -/
theorem call (k : Kind) {args : List Expr} {d : Nat}
    (h : Obj orig m depth b es) (cap : depth < 65536)
    (index : Field m p indexE (.int IntTy.i32 s.index)) (small : s.index < 4294967296)
    (ready : 0 ≤ IntTy.i32.toInt s.index → ∃ fuel, depth+fuel+4 ≤ 65536 ∧
      24*(es.length+1) < 18446744073709551616 ∧ Key orig kb ko key ∧ Keys m k ∧ Source m k fuel p s)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr kb ko,p,.int IntTy.i32 wd]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) k.fid args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (result k s wd key es) ok := by
  let l := frameLocals [0,1,2,3] [.ptr b 0,.ptr kb ko,p,.int IntTy.i32 wd]
  let t := stackSlot depth
  let mz := m.upd t zeroCell
  let l4 := l.upd 4 (.ptr t 0)
  have vars : Vars l4 b kb ko t wd p := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have push := h.stack.exec (lc := l) (d := 4) (n := 24) (p := Gen.prog) cap (by decide)
  have cell : Cell mz t := Slot h.stack cap (by simp [zeroCell])
  have rd : Reads m mz := fun x low _ => by
    have high := cell.1
    simp [mz,show x ≠ t by omega]
  have test : EvE Gen.prog ⟨l4,mz,false⟩ negative (boolVal (decide (IntTy.i32.toInt s.index < 0))) :=
    EvE.bin (index rd vars.info) (EvE.const _) (bnEvalBin_lt_i32_zero_toInt _ small)
  unfold result
  by_cases neg : IntTy.i32.toInt s.index < 0
  · rw [decide_eq_true neg] at test
    rw [ite_eq_left neg]
    have run : ExS Gen.prog ⟨l,m,false⟩ (body k) (.ret (some (status true))) ⟨l4,mz,false⟩ :=
      ExS.seq push (ExS.seq_ret (ExS.ite (bc := true) test rfl (ExS.ret (EvE.const _))))
    obtain ⟨_,_,z⟩ := h.allocate cap zeroCell
    exact ⟨true,_,ExS.callS_dst ev (translated k) rfl run,
      Done.restore (ok := true) (large := depth+1) h.stack (by omega) h.live h.frame z⟩
  rw [decide_eq_false neg] at test
  rw [ite_eq_right neg]
  obtain ⟨fuel,room,size,keyOk,keys,src⟩ := ready (by omega)
  obtain ⟨blk,make,empty⟩ := container .obj cell vars.temp
  let n := mz.upd t blk
  have obj : Obj m n (depth+1) t [] :=
    ⟨stack_upd (h.stack.push cap zeroCell) (by simp [t]),cell.1,⟨[],empty,by simp⟩,
      fun x _ xt _ _ => by simp [n,mz,xt]⟩
  have cast : EvE Gen.prog ⟨l4,n,false⟩ (.cast IntTy.i64 indexE)
      (.int IntTy.i64 (IntTy.i64.wrap (IntTy.i32.toInt s.index))) :=
    EvE.cast (index obj.reads vars.info) rfl
  obtain ⟨ok,mid,put,post⟩ := obj.scalarSet (lc := l4) (d := 5)
    (args := [.var 4,.const (.ptr 4096 4397),.cast IntTy.i64 indexE])
    (by omega) keys.index (by decide) (.int (IntTy.i32.toInt s.index))
    (EvArgs.cons (EvE.var vars.temp) (EvArgs.cons (EvE.const _) (EvArgs.cons cast EvArgs.nil)))
  obtain ⟨last,out,res,rest,done⟩ := coord_ok h room size keyOk keys src (vars.next ok) post (by simp)
  have run : ExS Gen.prog ⟨l,m,false⟩ (body k) (.ret (some (status res))) ⟨last,out,false⟩ :=
    ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq make (ExS.seq put rest)))
  exact ⟨_,_,ExS.callS_dst ev (translated k) rfl run,Done.restore h.stack (by omega) h.live h.frame done⟩

end GlTF.C.Proofs.Convert.Texture
