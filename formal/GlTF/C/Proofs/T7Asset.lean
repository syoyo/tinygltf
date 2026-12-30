import GlTF.C.Proofs.T7SerializeString
import GlTF.C.Proofs.T7TextureSpec

/-! Function 330, the model asset writer. Compose optional strings and
    extras on a caller-owned cell, then dispose the partial tree on error. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {orig m n : Mem} {a o b depth fuel ko d i : Nat} {s : Bytes}
  {lc : Locals} {args : List Expr} {ok : Bool} {es xs : Entries} {name : String}

/-- A read-only tg3_str in a model block. Null data denotes an omitted
    string, even if the unused C length is nonzero. -/
def StringField (orig : Mem) (a o : Nat) (s : Bytes) :=
  ∃ cell p sb so src, ModelString orig a o cell p sb so s.length src ∧
    a < stackBlockBase ∧ sb < stackBlockBase ∧ (src.drop so).take s.length = s

def putString (es : Entries) (name : String) (s : Bytes) :=
  if s = [] then es else Write.setKey (str name) (.string s) es

/-- A composable call to 310. The by-value argument is represented by
    the address of its two input fields, read before invoking 303. -/
theorem Obj.optionalString (h : Obj orig m depth b es) (room : depth < 65536)
    (size : 24*(es.length+1) < 18446744073709551616)
    (key : Key orig 4096 ko (str name)) (src : StringField orig a o s)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr 4096 ko,.ptr a o]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 310 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (putString es name s) ok := by
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr 4096 ko,.ptr a o]
  obtain ⟨cell,p,sb,so,buf,rep,low,sl,bytes⟩ := src
  have cur : ModelString m a o cell p sb so s.length buf :=
    {rep with
      block := (h.reads a low (by simp [rep.block])).trans rep.block
      source := {rep.source with
        block := (h.reads sb sl (by simp [rep.source.block])).trans rep.source.block}}
  have hp : l 2 = some (.ptr a o) := rfl
  have guard := cur.guard hp
  by_cases empty : s = []
  · rw [decide_eq_true (show s.length = 0 by simp [empty])] at guard
    have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__serialize_str.body
        (.ret (some (status true))) ⟨l,m,false⟩ :=
      ExS.seq_ret (ExS.ite (bc := true) guard rfl (ExS.ret (EvE.const _)))
    rw [putString,ite_eq_left empty]
    exact ⟨true,_,ExS.callS_dst (fn := Gen.tg3__serialize_str) ev rfl rfl run,
      Done.restore (ok := true) h.stack (Nat.le_refl _) h.live h.frame h⟩
  have nz : s.length ≠ 0 := fun eq => empty (List.eq_nil_of_length_eq_zero eq)
  rw [decide_eq_false nz] at guard
  have ptr := rep.source.address.resolve_right (fun e => nz e.2.2.2)
  subst p
  obtain ⟨data,len,small⟩ := cur.read hp
  have slice : Slice orig sb so s :=
    ⟨⟨buf,rep.source.block,rep.source.space,bytes⟩,sl,rep.source.size⟩
  obtain ⟨ok,out,put,done⟩ := h.stringSet (lc := l) (d := 3)
    (args := [.var 0,.var 1,.load .ptr (.field (.var 2) 0),
      .cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 2) 8))])
    room key size slice (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
      (EvArgs.cons data (EvArgs.cons (EvE.cast (len (by simp))
        (evalCast_u64_u32 _ small)) EvArgs.nil))))
  have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__serialize_str.body
      (.ret (some (status ok))) ⟨l.upd 3 (status ok),out,false⟩ :=
    ExS.seq (ExS.ite (bc := false) guard rfl ExS.skip)
      (ExS.seq put (ExS.ret (EvE.var (by simp))))
  rw [putString,ite_eq_right empty]
  exact ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__serialize_str) ev rfl rfl run,
    Done.restore h.stack (Nat.le_refl _) h.live h.frame done⟩

namespace Asset

def field (ko off : Nat) : Stmt :=
  .callS (some 3) 310 [.var 2,.const (.ptr 4096 ko),.field (.var 0) off]
def extras : Stmt := .callS (some 3) 325 [.var 2,.field (.var 0) 64]
def guarded (st : Stmt) : Stmt := .ite (.var 3) st .skip
def finish : Stmt := .seq (check 3 (.seq (free 2) (ret false))) (ret true)
def body : Stmt :=
  .seq (.call none 264 [.var 2]) (.seq (field 4304 0)
    (.seq (guarded (field 4319 16)) (.seq (guarded (field 4329 32))
      (.seq (guarded (field 4340 48)) (.seq (guarded extras) finish)))))

theorem translated : Gen.tg3__serialize_asset.body = body := rfl

structure Keys (m : Mem) : Prop where
  version : Key m 4096 4304 (str "version")
  generator : Key m 4096 4319 (str "generator")
  minVersion : Key m 4096 4329 (str "minVersion")
  copyright : Key m 4096 4340 (str "copyright")
  ext : Extras.Keys m

private theorem literal {k : Bytes} {off : Nat} (lit : m 4096 = some Gen.literals)
    (bytes : (Gen.literals.drop off).take (k.length+1) = k ++ [0])
    (nz : 0 ∉ k) (len : k.length+1 < 18446744073709551616) (ne : k ≠ []) :
    Key m 4096 off k :=
  ⟨⟨4096,off,_,rfl,lit,bytes,nz⟩,by decide,len,ne⟩

theorem Keys.ofLiterals (lit : m 4096 = some Gen.literals) : Keys m := by
  refine ⟨?_,?_,?_,?_,⟨?_,?_,?_⟩⟩ <;>
    apply literal lit <;> first | rfl | decide

structure Source (m : Mem) (a o fuel : Nat) (v : Write.WAsset) : Prop where
  block : ∃ blk, m a = some blk ∧ o+136 ≤ blk.length
  low : a < stackBlockBase
  version : StringField m a (o+0) v.version
  generator : StringField m a (o+16) v.generator
  minVersion : StringField m a (o+32) v.minVersion
  copyright : StringField m a (o+48) v.copyright
  ext : Extras.Source m fuel (.ptr a (o+64)) v.ext

variable {v : Write.WAsset} {st : Stmt}

def v1 (v : Write.WAsset) := putString [] "version" v.version
def v2 (v : Write.WAsset) := putString (v1 v) "generator" v.generator
def v3 (v : Write.WAsset) := putString (v2 v) "minVersion" v.minVersion
def fields (v : Write.WAsset) := putString (v3 v) "copyright" v.copyright

private theorem size (es : Entries) (name : String) (s : Bytes) :
    (putString es name s).length ≤ es.length+1 := by
  unfold putString
  split
  · omega
  · exact Extras.set_length _ _ _

private theorem fresh (v : Write.WAsset) (k : Bytes)
    (ne : k = str "extras" ∨ k = str "id" ∨ k = extKey) :
    k ∉ (fields v).map Prod.fst := by
  unfold fields v3 v2 v1 putString
  rcases ne with rfl | rfl | rfl <;>
    cases v.version <;> cases v.generator <;> cases v.minVersion <;> cases v.copyright <;>
    simp [Write.setKey,extKey,str]

theorem absent (v : Write.WAsset) : Absent (Extras.afterExtra (fields v) v.ext) := by
  have h : Absent (fields v) := by
    apply List.find?_eq_none.mpr
    intro e he
    have ne : e.1 ≠ extKey := fun eq =>
      fresh v _ (.inr (.inr rfl)) (List.mem_map.mpr ⟨e,he,eq⟩)
    simpa using ne
  unfold Extras.afterExtra
  split
  · exact h
  · rename_i w _
    have e : FromJson.get? (.object (fields v)) extKey = none := by
      unfold Absent at h
      simp [FromJson.get?,h]
    simpa [FromJson.get?,Absent] using
      (Write.get?_setKey_ne (show str "extras" ≠ extKey by decide) (Write.dedup w) (fields v)).trans e

theorem spec (v : Write.WAsset) :
    Value.object (Extras.result (fields v) v.ext) = Write.wAsset v := by
  rw [Extras.result_append _ _ (fresh _ _ (.inl rfl)) (fresh _ _ (.inr (.inl rfl)))]
  unfold fields v3 v2 v1 putString Write.wAsset Write.mk Write.oStr
  cases v.version <;> cases v.generator <;> cases v.minVersion <;> cases v.copyright <;>
    rfl

private def Action (orig m : Mem) (depth b : Nat) (lc : Locals) (st : Stmt) (xs : Entries) :=
  ∃ next out, ExS Gen.prog ⟨lc,m,false⟩ st .normal ⟨lc.upd 3 (status next),out,false⟩ ∧
    Done orig out depth b xs next

private theorem guard (post : Done orig m depth b es ok) (flag : lc 3 = some (status ok))
    (step : Obj orig m depth b es → Action orig m depth b lc st xs) :
    Action orig m depth b lc (guarded st) xs := by
  cases ok with
  | false =>
    have eq : lc.upd 3 (status false) = lc := by
      funext j
      by_cases e : j = 3
      · simp [e,flag]
      · simp [e]
    refine ⟨false,m,?_,post⟩
    rw [eq]
    exact ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip
  | true =>
    obtain ⟨_,_,ex,res⟩ := step post
    exact ⟨_,_,ExS.ite (bc := true) (EvE.var flag) rfl ex,res⟩

private theorem addr (src : Source orig a o fuel v) (h : Obj orig m depth b es)
    (p : lc 0 = some (.ptr a o)) (bound : i ≤ 136) :
    EvE Gen.prog ⟨lc,m,false⟩ (.field (.var 0) i) (.ptr a (o+i)) := by
  obtain ⟨blk,hm,len⟩ := src.block
  exact evFieldShift (EvE.var p) ((h.reads _ src.low (by simp [hm])).trans hm) (by omega)

private theorem write (src : Source orig a o fuel v) (room : depth < 65536)
    (p : lc 0 = some (.ptr a o)) (target : lc 2 = some (.ptr b 0))
    (key : Key orig 4096 ko (str name)) (input : StringField orig a (o+i) s) (off : i ≤ 136)
    (len : es.length ≤ 3) (h : Obj orig m depth b es) :
    Action orig m depth b lc (field ko i) (putString es name s) :=
  h.optionalString room (by omega) key input
    (EvArgs.cons (EvE.var target) (EvArgs.cons (EvE.const _) (EvArgs.cons (addr src h p off) EvArgs.nil)))

private theorem finish_run (bm : b ≠ allocMetaBlockId)
    (target : lc 2 = some (.ptr b 0)) (flag : lc 3 = some (status ok))
    (post : Done orig m depth b es ok) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ finish (.ret (some (status ok))) ⟨lc,out,false⟩ ∧
      Post orig out b (.object es) ok := by
  cases ok with
  | false =>
    obtain ⟨tmp,frame⟩ := post
    obtain ⟨_,ex,null,keep⟩ := dispose_call tmp bm target
    exact ⟨_,ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
      (EvE.un (EvE.var flag) rfl) rfl (ExS.seq ex (ExS.ret (EvE.const _)))),
      fun x live xb _ xm => (keep x live xb).trans (frame x live xb xb xm),[],null⟩
  | true =>
    change Obj _ _ _ _ _ at post
    exact ⟨m,ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
      (EvE.un (EvE.var flag) rfl) rfl ExS.skip) (ExS.ret (EvE.const _)),post.frame,post.tree⟩

/-- The asset writer ignores wd. A successful output is exactly the
    ordered object from Write.wAsset. On failure the output is null. -/
theorem run (src : Source orig a o fuel v) (keys : Keys orig)
    (stack : StackPrefix orig depth) (room : depth+fuel+3 ≤ 65536)
    (cell : Cell orig b) (p : lc 0 = some (.ptr a o)) (target : lc 2 = some (.ptr b 0)) :
    ∃ l out ok, ExS Gen.prog ⟨lc,orig,false⟩ Gen.tg3__serialize_asset.body
      (.ret (some (status ok))) ⟨l,out,false⟩ ∧ Post orig out b (Write.wAsset v) ok := by
  have cap : depth < 65536 := by omega
  have live : (orig b).isSome := by obtain ⟨_,_,_,hm,_⟩ := cell; simp [hm]
  obtain ⟨blk,init,empty⟩ := container .obj cell target
  have obj : Obj orig (orig.upd b blk) depth b [] :=
    ⟨stack_upd stack live,cell.1,⟨[],empty,by simp⟩,fun _ _ xb _ _ => by simp [xb]⟩
  have l1 : (v1 v).length ≤ 1 := size _ _ _
  have l2 : (v2 v).length ≤ 2 := Nat.le_trans (size _ _ _) (Nat.succ_le_succ l1)
  have l3 : (v3 v).length ≤ 3 := Nat.le_trans (size _ _ _) (Nat.succ_le_succ l2)
  have l4 : (fields v).length ≤ 4 := Nat.le_trans (size _ _ _) (Nat.succ_le_succ l3)
  obtain ⟨ok1,m1,x1,h1⟩ := write src cap p target keys.version src.version (by decide) (by decide) obj
  let c1 := lc.upd 3 (status ok1)
  obtain ⟨ok2,m2,x2,h2⟩ := guard (lc := c1) h1 (by simp [c1])
    (write src cap (by simp [c1,p]) (by simp [c1,target]) keys.generator src.generator
      (by decide) (Nat.le_trans l1 (by decide)))
  let c2 := c1.upd 3 (status ok2)
  obtain ⟨ok3,m3,x3,h3⟩ := guard (lc := c2) h2 (by simp [c2])
    (write src cap (by simp [c2,c1,p]) (by simp [c2,c1,target]) keys.minVersion src.minVersion
      (by decide) (Nat.le_trans l2 (by decide)))
  let c3 := c2.upd 3 (status ok3)
  obtain ⟨ok4,m4,x4,h4⟩ := guard (lc := c3) h3 (by simp [c3])
    (write src cap (by simp [c3,c2,c1,p]) (by simp [c3,c2,c1,target]) keys.copyright src.copyright
      (by decide) l3)
  let c4 := c3.upd 3 (status ok4)
  have step : Obj orig m4 depth b (fields v) →
      Action orig m4 depth b c4 extras (Extras.result (fields v) v.ext) := by
    intro h
    exact Extras.call h room (by omega) keys.ext src.ext (fun _ => absent v)
      (EvArgs.cons (EvE.var (by simp [c4,c3,c2,c1,target]))
        (EvArgs.cons (addr src h (by simp [c4,c3,c2,c1,p]) (by decide)) EvArgs.nil))
  obtain ⟨ok5,m5,x5,h5⟩ := guard (lc := c4) h4 (by simp [c4]) step
  obtain ⟨out,done,res⟩ := finish_run (lc := c4.upd 3 (status ok5)) (Nat.ne_of_lt cell.2.1)
    (by simp [c4,c3,c2,c1,target]) (by simp) h5
  rw [translated,← spec]
  exact ⟨_,out,ok5,ExS.seq init (ExS.seq x1 (ExS.seq x2 (ExS.seq x3
    (ExS.seq x4 (ExS.seq x5 done))))),res⟩

theorem call {wd : Nat} (src : Source orig a o fuel v) (lit : orig 4096 = some Gen.literals)
    (stack : StackPrefix orig depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell orig b)
    (ev : EvArgs Gen.prog ⟨lc,orig,false⟩ args [.ptr a o,.int IntTy.i32 wd,.ptr b 0]) :
    ∃ ok out, ExS Gen.prog ⟨lc,orig,false⟩ (.callS (some d) 330 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Post orig out b (Write.wAsset v) ok ∧
      StackPrefix out depth := by
  obtain ⟨_,out,ok,ex,frame,ids,tree⟩ := run
    (lc := frameLocals [0,1,2] [.ptr a o,.int IntTy.i32 wd,.ptr b 0]) src (Keys.ofLiterals lit) stack room cell rfl rfl
  have live : (orig b).isSome := by obtain ⟨_,_,_,hm,_⟩ := cell; simp [hm]
  refine ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__serialize_asset) ev rfl rfl ex,
    ⟨fun x used xb _ xm => (restore_live used).trans (frame x used xb xb xm),
      ids,tree.val.congr (restore_live live) (fun x hx => restore_heap (tree.fresh x hx).1),
      tree.fresh⟩,stack.restore ?_⟩
  intro j hj
  by_cases e : stackSlot j = b
  · rw [e]; exact tree.live
  have used := stack.used j hj
  change (out (stackSlot j)).isSome
  rw [frame _ used e e (Nat.ne_of_lt (stackSlot_bounds (show j < 65536 by omega)).2.2)]
  exact used

theorem callFunc_asset (wd : Nat) (src : Source orig a o fuel v)
    (lit : orig 4096 = some Gen.literals) (stack : StackPrefix orig depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell orig b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 330 [.ptr a o,.int IntTy.i32 wd,.ptr b 0]
      orig = .ok (some (status ok),out)) ∧ Post orig out b (Write.wAsset v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run
    (lc := frameLocals [0,1,2] [.ptr a o,.int IntTy.i32 wd,.ptr b 0])
    src (Keys.ofLiterals lit) stack room cell rfl rfl
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_asset) (f := 330)
    (args := [.ptr a o,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩

end Asset
end GlTF.C.Proofs.Convert
