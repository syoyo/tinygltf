import GlTF.C.Proofs.T7Asset

/-! Composing model object writers. A failed member skips the remaining
    writes. The last step frees the partially built object on failure. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev Fields := List (String × Option Value)
def names (fs : Fields) := fs.map fun f => str f.1
def add (fs : Fields) (k : String) (v : Option Value) : Fields := fs ++ [(k,v)]
def put (es : Entries) (k : String) (v : Option Value) :=
  match v with
  | none => es
  | some w => Write.setKey (str k) w es

theorem absent {fs : Fields} {k : Bytes} (ne : k ∉ names fs) :
    k ∉ (emitted fs).map Prod.fst := by
  intro h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨name,opt⟩,hm,eq⟩ := List.mem_filterMap.mp he
  cases opt with
  | none => contradiction
  | some v =>
    cases eq
    exact ne (List.mem_map.mpr ⟨_,hm,rfl⟩)

theorem emit_add {fs : Fields} {k : String} (h : str k ∉ names fs) (v : Option Value) :
    emitted (add fs k v) = put (emitted fs) k v := by
  unfold add
  rw [show ∀ a b, emitted (a ++ b) = emitted a ++ emitted b from
    fun a b => List.filterMap_append]
  cases v with
  | none => exact List.append_nil _
  | some v => exact (Write.setKey_new _ _ _ (absent h)).symm

theorem short {fs : Fields} (h : fs.length ≤ 16) : (emitted fs).length ≤ 16 :=
  Nat.le_trans (List.length_filterMap_le _ _) h

structure Scratch where
  array : Nat
  item : Nat
  images : Nat
  buffers : Nat

def Scratch.regs (a : Scratch) (l : Locals) :=
  l 2 = some (.int IntTy.i32 a.images) ∧ l 3 = some (.int IntTy.i32 a.buffers) ∧
  l 7 = some (.ptr a.array 0) ∧ l 8 = some (.ptr a.item 0)

structure Ctx where
  orig : Mem
  p : Val
  b : Nat
  depth : Nat
  wd : Nat
  embed : Nat := 0
  dst : Nat := 2
  tmp : Option Nat := none
  scratch : Option Scratch := none

def Ctx.d (c : Ctx) := c.dst + 1

structure Vars (c : Ctx) (l : Locals) : Prop where
  input : l 0 = some c.p
  wd : l 1 = some (.int IntTy.i32 c.wd)
  dest : l c.dst = some (.ptr c.b 0)
  embed : c.dst = 3 → l 2 = some (.int IntTy.i32 c.embed)
  tmp : ∀ t, c.tmp = some t → c.dst = 2 ∧ l 4 = some (.ptr t 0)
  range : c.dst = 2 ∨ c.dst = 3 ∨ (c.dst = 4 ∧ ∀ a, c.scratch = some a → a.regs l)

variable {c : Ctx} {m n ref : Mem} {l : Locals} {fs : Fields} {k : String}
  {opt : Option Value} {es xs : Entries} {s r : Stmt} {ok : Bool} {v : Value}

theorem Vars.next (h : Vars c l) (z : Bool) : Vars c (l.upd c.d (status z)) := by
  have range := h.range
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Ctx.d] using h.input
  · rw [Locals.upd_ne _ _ (by unfold Ctx.d; omega)]; exact h.wd
  · rw [Locals.upd_ne _ _ (by unfold Ctx.d; omega)]; exact h.dest
  · intro e; simp [Ctx.d,e,h.embed e]
  · intro t e
    obtain ⟨d,p⟩ := h.tmp t e
    exact ⟨d,by simp [Ctx.d,d,p]⟩

  · rcases range with e | e | ⟨e,reg⟩
    · exact .inl e
    · exact .inr (.inl e)
    · refine .inr (.inr ⟨e,?_⟩)
      intro a eq
      simpa [Scratch.regs,Ctx.d,e] using reg a eq

def Temp (c : Ctx) (m : Mem) :=
  ∀ t, (c.tmp = some t ∨ (c.tmp = none ∧ ∃ a, c.scratch = some a ∧ (t = a.array ∨ t = a.item))) →
    c.orig t = none ∧ c.b ≠ t ∧ Cell m t

def StateAt (c : Ctx) (m : Mem) (es : Entries) (ok : Bool) :=
  Done c.orig m c.depth c.b es ok ∧ (ok = true → Temp c m)

def Action (c : Ctx) (m : Mem) (l : Locals) (s : Stmt) (xs : Entries) :=
  ∃ ok n, ExS Gen.prog ⟨l,m,false⟩ s .normal ⟨l.upd c.d (status ok),n,false⟩ ∧
    StateAt c n xs ok

def Step (c : Ctx) (es : Entries) (s : Stmt) (xs : Entries) :=
  ∀ ⦃m l⦄, Vars c l → Obj c.orig m c.depth c.b es → Temp c m → Action c m l s xs

/-- Pin current stack cells while a helper uses its own temporary. -/
def pin (orig m : Mem) : Mem := fun x => if x < stackBlockBase then orig x else m x

theorem pin_reads (orig m : Mem) : Reads orig (pin orig m) := fun _ low _ => by simp [pin,low]

theorem ObjPin (h : Obj c.orig m c.depth c.b es) :
    Obj (pin c.orig m) m c.depth c.b es := by
  obtain ⟨ids,tree⟩ := h.tree
  refine ⟨h.stack,h.high,⟨ids,tree.val,fun x hx => ?_⟩,?_⟩
  · obtain ⟨lo,e⟩ := tree.fresh _ hx
    exact ⟨lo,by simp [pin,lo,e]⟩
  · intro x live xb _ xm
    by_cases lo : x < stackBlockBase
    · simp [pin,lo] at live ⊢
      exact h.frame x live xb xb xm
    · simp [pin,lo]

theorem unpin (h : Obj c.orig m c.depth c.b es) (tmp : Temp c m)
    (post : Done (pin c.orig m) n c.depth c.b xs ok) : StateAt c n xs ok := by
  have fr (f : Preserved (pin c.orig m) n c.b c.b) : Preserved c.orig n c.b c.b := by
    intro x live xb _ xm
    have e : pin c.orig m x = c.orig x := by
      unfold pin
      split
      · rfl
      · exact h.frame _ live xb xb xm
    exact (f _ (by rw [e]; exact live) xb xb xm).trans e
  have lift (x) (f : Fresh (pin c.orig m) x) : Fresh c.orig x :=
    ⟨f.1,by simpa [pin,f.1] using f.2⟩
  cases ok with
  | false =>
    obtain ⟨⟨w,ids,hw,hf⟩,f⟩ := post
    exact ⟨⟨⟨w,ids,hw,fun x hx => lift x (hf x hx)⟩,fr f⟩,by simp⟩
  | true =>
    change Obj _ _ _ _ _ at post
    obtain ⟨ids,tree⟩ := post.tree
    refine ⟨⟨post.stack,post.high,⟨ids,tree.val,fun x hx => lift x (tree.fresh x hx)⟩,fr post.frame⟩,?_⟩
    intro _ t e
    obtain ⟨empty,bt,high,tm,blk,hm,len⟩ := tmp t e
    have ep : pin c.orig m t = some blk := by simp [pin,Nat.not_lt.mpr high,hm]
    exact ⟨empty,bt,high,tm,blk,(post.frame t (by simp [ep]) bt.symm bt.symm
      (Nat.ne_of_lt tm)).trans ep,len⟩

theorem basic (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (act : ∀ {ref m l}, Reads c.orig ref → Vars c l → Obj ref m c.depth c.b (emitted fs) →
      (emitted fs).length ≤ 16 →
      ∃ z n, ExS Gen.prog ⟨l,m,false⟩ s .normal ⟨l.upd c.d (status z),n,false⟩ ∧
        Done ref n c.depth c.b (put (emitted fs) k opt) z) :
    Step c (emitted fs) s (emitted (add fs k opt)) := by
  intro m l vars h tmp
  obtain ⟨z,n,ex,res⟩ := act (pin_reads _ m) vars (ObjPin h) (short len)
  rw [emit_add ne]
  exact ⟨z,n,ex,unpin h tmp res⟩

def guarded (d : Nat) (s : Stmt) := Stmt.ite (.var d) s .skip

theorem skipFlag (flag : l c.d = some (status ok)) :
    l.upd c.d (status ok) = l := by
  funext j
  by_cases e : j = c.d
  · simp [e,flag]
  · simp [e]

theorem guard (step : Step c es s xs) (vars : Vars c l)
    (flag : l c.d = some (status ok)) (post : StateAt c m es ok) :
    Action c m l (guarded c.d s) xs := by
  cases ok with
  | false =>
    refine ⟨false,m,?_,post.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip
  | true =>
    obtain ⟨_,_,ex,res⟩ := step vars post.1 (post.2 rfl)
    exact ⟨_,_,ExS.ite (bc := true) (EvE.var flag) rfl ex,res⟩

def End (c : Ctx) (m : Mem) (l : Locals) (s : Stmt) (v : Value) :=
  ∃ last out ok, ExS Gen.prog ⟨l,m,false⟩ s (.ret (some (status ok))) ⟨last,out,false⟩ ∧
    Post c.orig out c.b v ok

def Tail (c : Ctx) (es : Entries) (s : Stmt) (v : Value) :=
  ∀ ⦃l m ok⦄, Vars c l → l c.d = some (status ok) → StateAt c m es ok → End c m l s v

theorem cont (vars : Vars c l) (act : Action c m l s xs) (tail : Tail c xs r v) :
    End c m l (.seq s r) v := by
  obtain ⟨z,n,ex,res⟩ := act
  obtain ⟨_,_,_,more,post⟩ := tail (vars.next z) (by simp) res
  exact ⟨_,_,_,ExS.seq ex more,post⟩

theorem thenStep (step : Step c es s xs) (tail : Tail c xs r v) :
    Tail c es (.seq (guarded c.d s) r) v :=
  by intro l m ok vars flag post; exact cont vars (guard step vars flag post) tail

def finish (dst : Nat) := Stmt.seq (check (dst+1) (.seq (free dst) (ret false))) (ret true)

theorem finish_ok (bm : c.b ≠ allocMetaBlockId) :
    Tail c es (finish c.dst) (.object es) := by
  intro l m ok vars flag state
  cases ok with
  | false =>
    obtain ⟨tmp,frame⟩ := state.1
    obtain ⟨_,ex,null,keep⟩ := dispose_call tmp bm vars.dest
    exact ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
      (EvE.un (EvE.var flag) rfl) rfl (ExS.seq ex (ExS.ret (EvE.const _)))),
      fun x live xb _ xm => (keep x live xb).trans (frame x live xb xb xm),[],null⟩
  | true =>
    have h : Obj c.orig m c.depth c.b es := state.1
    exact ⟨_,_,true,ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
      (EvE.un (EvE.var flag) rfl) rfl ExS.skip) (ExS.ret (EvE.const _)),h.frame,h.tree⟩

def extra (dst : Nat) (e : Expr) :=
  Stmt.callS (some (dst+1)) 325 [.var dst,e]

def ExtAt (orig : Mem) (p : Val) (fuel : Nat) (e : Expr) (ext : Write.Ext) :=
  ∃ a o, Load orig p e (.ptr a o) ∧ Extras.Source orig fuel (.ptr a o) ext

theorem afterExtras {fuel : Nat} {e : Expr} {ext : Write.Ext}
    (room : c.depth+fuel+3 ≤ 65536)
    (keys : Extras.Keys c.orig) (src : ExtAt c.orig c.p fuel e ext)
    (len : fs.length ≤ 32) (ha : str "extras" ∉ names fs) (hi : str "id" ∉ names fs)
    (he : extKey ∉ names fs)
    (tail : Tail {c with tmp := none, scratch := none} (emitted (fs ++ Write.extMembers ext)) r v) :
    Tail c (emitted fs) (.seq (guarded c.d (extra c.dst e)) r) v := by
  intro l m ok vars flag state
  obtain ⟨a,o,addr,rep⟩ := src
  have noExt : Absent (Extras.afterExtra (emitted fs) ext) := by
    have h : Absent (emitted fs) := by
      apply List.find?_eq_none.mpr
      intro x hx
      have ne : x.1 ≠ extKey := fun eq => absent he (List.mem_map.mpr ⟨x,hx,eq⟩)
      simpa using ne
    unfold Extras.afterExtra
    split
    · exact h
    · rename_i w _
      have q : FromJson.get? (.object (emitted fs)) extKey = none := by
        unfold Absent at h
        simp [FromJson.get?,h]
      simpa [FromJson.get?,Absent] using
        (Write.get?_setKey_ne (show str "extras" ≠ extKey by decide) (Write.dedup w) (emitted fs)).trans q
  have spec : emitted (fs ++ Write.extMembers ext) = Extras.result (emitted fs) ext := by
    rw [Extras.result_append _ _ (absent ha) (absent hi)]
    exact List.filterMap_append
  rw [spec] at tail
  let plain := {c with tmp := none, scratch := none}
  have pv : Vars plain l := by
    refine {vars with tmp := by simp [plain], range := ?_}
    rcases vars.range with h | h | ⟨h,_⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,by simp [plain]⟩)
  refine cont (c := plain) pv ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    change ExS _ _ _ _ ⟨l.upd c.d (status false),m,false⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (EvE.var flag) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    obtain ⟨z,n,ex,res⟩ := Extras.call (d := c.d) (lc := l) (args := [.var c.dst,e])
      h room (by have : (emitted fs).length ≤ 32 := Nat.le_trans (List.length_filterMap_le _ _) len; omega) keys rep (fun _ => noExt)
      (EvArgs.cons (EvE.var vars.dest) (EvArgs.cons (addr h.reads vars.input) EvArgs.nil))
    exact ⟨z,n,ExS.ite (bc := true) (EvE.var flag) rfl ex,res,by simp [Temp,plain]⟩

theorem extras {fuel : Nat} {e : Expr} {ext : Write.Ext}
    (bm : c.b ≠ allocMetaBlockId) (room : c.depth+fuel+3 ≤ 65536)
    (keys : Extras.Keys c.orig) (src : ExtAt c.orig c.p fuel e ext)
    (len : fs.length ≤ 16) (ha : str "extras" ∉ names fs) (hi : str "id" ∉ names fs)
    (he : extKey ∉ names fs) :
    Tail c (emitted fs) (.seq (guarded c.d (extra c.dst e)) (finish c.dst))
      (Write.mk (fs ++ Write.extMembers ext)) := by
  exact afterExtras room keys src (by omega) ha hi he (finish_ok bm)

theorem start (vars : Vars c l) (stack : StackPrefix m c.depth) (cell : Cell m c.b)
    (fr : Preserved c.orig m c.b c.b) (tmp : Temp c m)
    (step : Step c [] s xs) (tail : Tail c xs r v) :
    End c m l (.seq (.call none 264 [.var c.dst]) (.seq s r)) v := by
  obtain ⟨blk,init,empty⟩ := container .obj cell vars.dest
  have live : (m c.b).isSome := by obtain ⟨_,_,_,hm,_⟩ := cell; simp [hm]
  have obj : Obj c.orig (m.upd c.b blk) c.depth c.b [] :=
    ⟨stack_upd stack live,cell.1,⟨[],empty,by simp⟩,fun x hx xb _ xm =>
      (Mem.upd_ne _ _ xb).trans (fr _ hx xb xb xm)⟩
  have tmp' : Temp c (m.upd c.b blk) := by
    intro t e
    obtain ⟨a,bt,hi,tm,buf,hm,len⟩ := tmp t e
    exact ⟨a,bt,hi,tm,buf,by simp [bt.symm,hm],len⟩
  obtain ⟨_,_,_,ex,post⟩ := cont vars (step vars obj tmp') tail
  exact ⟨_,_,_,ExS.seq init ex,post⟩

end GlTF.C.Proofs.Convert.Record

namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json

def Result (m : Mem) (b : Nat) (l : Locals) (s : Stmt) (v : Value) :=
  ∃ last out ok, ExS Gen.prog ⟨l,m,false⟩ s (.ret (some (status ok))) ⟨last,out,false⟩ ∧
    Post m out b v ok

def Called (m : Mem) (depth b : Nat) (l : Locals) (d fid : Nat) (args : List Expr) (v : Value) :=
  ∃ ok out, ExS Gen.prog ⟨l,m,false⟩ (.callS (some d) fid args) .normal
      ⟨l.upd d (status ok),out,false⟩ ∧ Post m out b v ok ∧ StackPrefix out depth

theorem call {m : Mem} {depth b d fid : Nat} {l : Locals} {args : List Expr} {vs : List Val}
    {v : Value} {fn : Func} (stack : StackPrefix m depth) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args vs) (look : Gen.prog fid = some fn)
    (len : fn.params.length = vs.length)
    (run : Result m b (frameLocals fn.params vs) fn.body v) :
    Called m depth b l d fid args v := by
  obtain ⟨_,out,ok,ex,frame,ids,tree⟩ := run
  have live : (m b).isSome := by obtain ⟨_,_,_,hm,_⟩ := cell; simp [hm]
  refine ⟨ok,_,ExS.callS_dst ev look len ex,
    ⟨fun x used xb _ xm => (restore_live used).trans (frame x used xb xb xm),
      ids,tree.val.congr (restore_live live) (fun x hx => restore_heap (tree.fresh x hx).1),
      tree.fresh⟩,stack.restore ?_⟩
  intro j hj
  by_cases e : stackSlot j = b
  · rw [e]; exact tree.live
  have used := stack.used j hj
  change (out (stackSlot j)).isSome
  rw [frame _ used e e (Nat.ne_of_lt (stackSlot_bounds (show j < 65536 by have := stack.bound; omega)).2.2)]
  exact used

end GlTF.C.Proofs.Convert.Record
