import GlTF.C.Proofs.T7Nested

/-! Function 325. The writer emits extras first, populates a fresh
    extensions map, and emits a nonempty ID last. -/
namespace GlTF.C.Proofs.Convert.Extras
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def extraPtr : Expr := .load .ptr (.field (.var 1) 0)
def mapTest : Expr := .land (.load .ptr (.field (.var 1) 8))
  (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.var 1) 16)) countZero)
def idPtr : Expr := .load .ptr (.field (.field (.var 1) 56) 0)
def idLen : Expr := .load (.int IntTy.u32) (.field (.field (.var 1) 56) 8)
def idTest : Expr := .land idPtr (.bin .gt (some IntTy.u32) idLen countZero)

def extraBody : Stmt := .seq (.callS (some 3) 324 [extraPtr,.var 4])
  (.seq (check 3 (ret false)) (.seq (.call (some 3) 293 [.var 0,.const (.ptr 4096 4283),.var 4])
    (check 3 (ret false))))
def mapBody : Stmt := .seq (.callS (some 6) 307 [.var 0,.const (.ptr 4096 4290)])
  (.seq (check 6 (ret false)) (.seq (.set 2 countZero) Gen.tg3__serialize_extras_ext_loop0))
def idBody : Stmt := .seq (.callS (some 3) 303 [.var 0,.const (.ptr 4096 4301),idPtr,.cast IntTy.u64 idLen])
  (check 3 (ret false))
def finish : Stmt := .seq (.ite idTest idBody .skip) (ret true)
def maps : Stmt := .seq (.ite mapTest mapBody .skip) finish
def work : Stmt := .seq (.ite extraPtr extraBody .skip) maps
def body : Stmt := .seq (.ext (.stack 24) (some 4) []) (.seq (.ext (.stack 24) (some 5) [])
  (.seq (check 1 (ret true)) work))
theorem translated : Gen.tg3__serialize_extras_ext.body = body := rfl

def afterExtra (es : Entries) (e : Write.Ext) : Entries :=
  match e.extras with
  | none => es
  | some v => Write.setKey (str "extras") (Write.dedup v) es

def afterMap (es : Entries) (e : Write.Ext) : Entries :=
  if e.exts = [] then es else withExt es (.object (Write.rawExts e))

def afterId (es : Entries) (e : Write.Ext) : Entries :=
  if e.id = [] then es else Write.setKey (str "id") (.string e.id) es

def result (es : Entries) (e : Write.Ext) := afterId (afterMap (afterExtra es e) e) e

structure Keys (orig : Mem) : Prop where
  extra : Key orig 4096 4283 (str "extras")
  extensions : Key orig 4096 4290 extKey
  id : Key orig 4096 4301 (str "id")

/-- Source fields are interpreted in any memory preserving the source
    heap. The guards short circuit, so omitted fields need no payload. -/
structure Source (orig : Mem) (fuel : Nat) (p : Val) (e : Write.Ext) : Prop where
  extra : ∀ {m : Mem} {l : Locals}, Reads orig m → l 1 = some p →
    match e.extras with
    | none => EvE Gen.prog ⟨l,m,false⟩ extraPtr .null
    | some v => ∃ a o, EvE Gen.prog ⟨l,m,false⟩ extraPtr (.ptr a o) ∧ Input orig fuel (.ptr a o) v
  extensions : ∀ {m : Mem} {l : Locals}, Reads orig m → l 1 = some p →
    EvE Gen.prog ⟨l,m,false⟩ mapTest (boolVal (decide (e.exts ≠ [])))
  members : e.exts ≠ [] → Mode.ext.Stream (Input orig fuel) orig p 0 e.exts.length e.exts
  id : ∀ {m : Mem} {l : Locals}, Reads orig m → l 1 = some p →
    EvE Gen.prog ⟨l,m,false⟩ idTest (boolVal (decide (e.id ≠ []))) ∧
    (e.id ≠ [] → ∃ a o, Slice orig a o e.id ∧ EvE Gen.prog ⟨l,m,false⟩ idPtr (.ptr a o) ∧
      EvE Gen.prog ⟨l,m,false⟩ (.cast IntTy.u64 idLen) (.int IntTy.u64 e.id.length))

variable {orig m : Mem} {b t u depth fuel : Nat} {es : Entries} {lc : Locals} {p : Val} {e : Write.Ext}

private def Runs (orig m : Mem) (lc : Locals) (depth b : Nat) (st : Stmt) (es : Entries) :=
  ∃ l out ok, ExS Gen.prog ⟨lc,m,false⟩ st (.ret (some (status ok))) ⟨l,out,false⟩ ∧
    Done orig out depth b es ok

private theorem finish_ok (h : Obj orig m depth b es) (room : depth < 65536)
    (sz : 24*(es.length+1) < 18446744073709551616) (keys : Keys orig)
    (src : Source orig fuel p e) (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some p) :
    Runs orig m lc depth b finish (afterId es e) := by
  obtain ⟨test,read⟩ := src.id h.reads h1
  by_cases empty : e.id = []
  · rw [decide_eq_false (fun ne => ne empty)] at test
    rw [afterId,ite_eq_left empty]
    exact ⟨_,_,true,ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) (ExS.ret (EvE.const _)),h⟩
  rw [decide_eq_true empty] at test
  rw [afterId,ite_eq_right empty]
  obtain ⟨a,o,slice,ptr,len⟩ := read empty
  obtain ⟨ok,n,ex,post⟩ := h.stringSet (lc := lc) (d := 3)
    (args := [.var 0,.const (.ptr 4096 4301),idPtr,.cast IntTy.u64 idLen])
    room keys.id sz slice (EvArgs.cons (EvE.var h0)
      (EvArgs.cons (EvE.const _) (EvArgs.cons ptr (EvArgs.cons len EvArgs.nil))))
  cases ok with
  | false =>
    have fail : ExS Gen.prog ⟨lc,m,false⟩ idBody (.ret (some (status false)))
        ⟨lc.upd 3 (status false),n,false⟩ := ExS.seq ex (ExS.ite (bc := true) (vc := boolVal true)
      (EvE.un (EvE.var (v := status false) (by simp)) rfl) rfl (ExS.ret (EvE.const _)))
    exact ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) test rfl fail),post⟩
  | true =>
    have done : ExS Gen.prog ⟨lc,m,false⟩ idBody .normal ⟨lc.upd 3 (status true),n,false⟩ :=
      ExS.seq ex (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := status true) (by simp)) rfl) rfl ExS.skip)
    exact ⟨_,_,true,ExS.seq (ExS.ite (bc := true) test rfl done) (ExS.ret (EvE.const _)),post⟩

private theorem maps_ok (h : Obj orig m depth b es) (room : depth+fuel+1 ≤ 65536)
    (sz : 24*(es.length+2) < 18446744073709551616) (keys : Keys orig)
    (src : Source orig fuel p e) (absent : e.exts ≠ [] → Absent es)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some p) (h5 : lc 5 = some (.ptr t 0))
    (tc : Cell m t) (bt : b ≠ t) (empty : orig t = none) :
    Runs orig m lc depth b maps (afterId (afterMap es e) e) := by
  have test := src.extensions h.reads h1
  by_cases skip : e.exts = []
  · rw [decide_eq_false (fun ne => ne skip)] at test
    rw [afterMap,ite_eq_left skip]
    obtain ⟨_,_,_,ex,post⟩ := finish_ok h (by omega) (by omega) keys src h0 h1
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) ex,post⟩
  rw [decide_eq_true skip] at test
  rw [afterMap,ite_eq_right skip]
  obtain ⟨r,mid,ex,post⟩ := h.ensure (lc := lc) (d := 6) (args := [.var 0,.const (.ptr 4096 4290)])
    (by omega) (by omega) keys.extensions (absent skip)
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.const _) EvArgs.nil))
  let l := lc.upd 6 r
  have h6 : l 6 = some r := by simp [l]
  rcases post with ⟨rfl,fail⟩ | ⟨vp,rfl,obj,place,above⟩
  · have bad : ExS Gen.prog ⟨lc,m,false⟩ mapBody (.ret (some (status false))) ⟨l,mid,false⟩ :=
      ExS.seq ex (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var h6)) rfl (ExS.ret (EvE.const _))))
    exact ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) test rfl bad),fail⟩
  let l2 := l.upd 2 (.int IntTy.u32 0)
  have vars : Mode.ext.Vars l2 p vp t 0 :=
    ⟨by simp [Mode.src,l2,l,h1],by simp [Mode.dst,l2,l],by simp [Mode.tmp,l2,l,h5],by simp [l2]⟩
  obtain ⟨high,tm,blk,hm,len⟩ := tc
  have cell : Cell mid t := ⟨high,tm,blk,(above t (by simp [hm]) high bt.symm (Nat.ne_of_lt tm)).trans hm,len⟩
  obtain ⟨last,out,r,loop,res⟩ := place.run obj (src.members skip)
    (value_to_json orig fuel depth (by omega)) cell bt empty vars
  have init : ExS Gen.prog ⟨l,mid,false⟩ (.set 2 countZero) .normal ⟨l2,mid,false⟩ :=
    ExS.set (EvE.cast (EvE.const _) rfl)
  have run : ExS Gen.prog ⟨lc,m,false⟩ mapBody r ⟨last,out,false⟩ :=
    ExS.seq ex (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h6)) rfl ExS.skip)
      (ExS.seq init loop))
  rcases res with ⟨rfl,done,f0,f1⟩ | ⟨rfl,fail⟩
  · obtain ⟨_,_,_,fin,post⟩ := finish_ok (lc := last) done (by omega)
      (by simp [withExt]; omega) keys src (by simp [f0,l2,l,h0]) (by simp [f1,l2,l,h1])
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := true) test rfl run) fin,post⟩
  · exact ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) test rfl run),fail⟩

theorem set_length (key : Bytes) (v : Value) (es : Entries) :
    (Write.setKey key v es).length ≤ es.length+1 := by
  induction es with
  | nil => simp [Write.setKey]
  | cons a rest ih =>
    simp only [Write.setKey,List.length_cons]
    split <;> simp <;> omega

private theorem work_ok (h : Obj orig m depth b es) (room : depth+fuel+1 ≤ 65536)
    (sz : 24*(es.length+3) < 18446744073709551616) (keys : Keys orig)
    (src : Source orig fuel p e) (absent : e.exts ≠ [] → Absent (afterExtra es e))
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some p)
    (h4 : lc 4 = some (.ptr u 0)) (h5 : lc 5 = some (.ptr t 0))
    (uc : Cell m u) (bu : b ≠ u) (fresh : orig u = none)
    (tc : Cell m t) (bt : b ≠ t) (empty : orig t = none) (tu : t ≠ u) :
    Runs orig m lc depth b work (result es e) := by
  have ptr := src.extra h.reads h1
  unfold result afterExtra
  unfold afterExtra at absent
  cases eq : e.extras with
  | none =>
    rw [eq] at ptr absent
    change EvE Gen.prog ⟨lc,m,false⟩ extraPtr .null at ptr
    obtain ⟨_,_,_,ex,post⟩ := maps_ok h room (by omega) keys src absent h0 h1 h5 tc bt empty
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) ptr rfl ExS.skip) ex,post⟩
  | some v =>
    rw [eq] at ptr absent
    obtain ⟨a,o,ev,input⟩ := ptr
    obtain ⟨ok,n,ex,⟨keep,xs,item⟩,stack⟩ := value_to_json orig fuel depth (by omega)
      (lc := lc) (args := [extraPtr,.var 4]) (d := 3) input h.reads h.stack uc
      (EvArgs.cons ev (EvArgs.cons (EvE.var h4) EvArgs.nil))
    let l := lc.upd 3 (status ok)
    have h3 : l 3 = some (status ok) := by simp [l]
    cases ok with
    | false =>
      have bad : ExS Gen.prog ⟨lc,m,false⟩ extraBody (.ret (some (status false))) ⟨l,n,false⟩ :=
        ExS.seq ex (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
          (EvE.un (EvE.var h3) rfl) rfl (ExS.ret (EvE.const _))))
      obtain ⟨_,par⟩ := h.tree
      refine ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) ev rfl bad),
        (par.keep uc.1 bu keep).dispose,?_⟩
      intro x live xb _ xm
      have xu : x ≠ u := fun e => by simp [e,fresh] at live
      have same := h.frame _ live xb xb xm
      exact (keep _ (by rw [same]; exact live) xu xu xm).trans same
    | true =>
      have pass : ExS Gen.prog ⟨l,n,false⟩ (check 3 (ret false)) .normal ⟨l,n,false⟩ :=
        ExS.ite (bc := false) (vc := boolVal false) (EvE.un (EvE.var h3) rfl) rfl ExS.skip
      obtain ⟨ok,mid,take,post,above⟩ := h.take (lc := l) (d := 3)
        (args := [.var 0,.const (.ptr 4096 4283),.var 4]) (w := Write.dedup v)
        uc bu fresh keys.extra (by omega) stack keep item
        (EvArgs.cons (EvE.var (by simp [l,h0])) (EvArgs.cons (EvE.const _)
          (EvArgs.cons (EvE.var (by simp [l,h4])) EvArgs.nil)))
      let l3 := l.upd 3 (status ok)
      have last : l3 3 = some (status ok) := by simp [l3]
      cases ok with
      | false =>
        have bad : ExS Gen.prog ⟨lc,m,false⟩ extraBody (.ret (some (status false))) ⟨l3,mid,false⟩ :=
          ExS.seq ex (ExS.seq pass (ExS.seq take (ExS.ite (bc := true) (vc := boolVal true)
            (EvE.un (EvE.var last) rfl) rfl (ExS.ret (EvE.const _)))))
        exact ⟨_,_,false,ExS.seq_ret (ExS.ite (bc := true) ev rfl bad),post⟩
      | true =>
        have done : ExS Gen.prog ⟨lc,m,false⟩ extraBody .normal ⟨l3,mid,false⟩ :=
          ExS.seq ex (ExS.seq pass (ExS.seq take (ExS.ite (bc := false) (vc := boolVal false)
            (EvE.un (EvE.var last) rfl) rfl ExS.skip)))
        obtain ⟨high,tm,buf,hm,len⟩ := tc
        have tc' : Cell mid t :=
          ⟨high,tm,buf,(above rfl t (by simp [hm]) high bt.symm tu (Nat.ne_of_lt tm)).trans hm,len⟩
        obtain ⟨_,_,_,finish,post'⟩ := maps_ok (lc := l3)
          (es := Write.setKey (str "extras") (Write.dedup v) es) post room
          (by have := set_length (str "extras") (Write.dedup v) es; omega)
          keys src absent (by simp [l3,l,h0]) (by simp [l3,l,h1]) (by simp [l3,l,h5]) tc' bt empty
        exact ⟨_,_,_,ExS.seq (ExS.ite (bc := true) ev rfl done) finish,post'⟩

/-- The non-null extras record. The parent may already have ordinary
    fields. When raw extensions are present they are the first write to
    the extensions member. -/
theorem call {a o d : Nat} {args : List Expr}
    (h : Obj orig m depth b es) (room : depth+fuel+3 ≤ 65536)
    (sz : 24*(es.length+3) < 18446744073709551616) (keys : Keys orig)
    (src : Source orig fuel (.ptr a o) e) (absent : e.exts ≠ [] → Absent (afterExtra es e))
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr a o]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 325 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (result es e) ok := by
  let u := stackSlot depth
  let t := stackSlot (depth+1)
  let l := frameLocals [0,1] [.ptr b 0,.ptr a o]
  let l4 := l.upd 4 (.ptr u 0)
  let l5 := l4.upd 5 (.ptr t 0)
  let mz := (m.upd u zeroCell).upd t zeroCell
  obtain ⟨fresh,bu,h'⟩ := h.allocate (by omega) zeroCell
  obtain ⟨empty,bt,h''⟩ := h'.allocate (by omega) zeroCell
  have push := h.stack.exec (lc := l) (d := 4) (n := 24) (p := Gen.prog) (by omega) (by decide)
  have push' := h'.stack.exec (lc := l4) (d := 5) (n := 24) (p := Gen.prog) (by omega) (by decide)
  have tu : t ≠ u := by simp [t,u,stackSlot]
  have uc : Cell mz u := ⟨(stackSlot_bounds (show depth < 65536 by omega)).1,
    (stackSlot_bounds (show depth < 65536 by omega)).2.2,zeroCell,by simp [mz,tu.symm],by simp [zeroCell]⟩
  have tc : Cell mz t := Slot h'.stack (by omega) (by simp [zeroCell])
  have h1 : l5 1 = some (.ptr a o) := rfl
  obtain ⟨last,out,ok,run,post⟩ := work_ok (lc := l5) h'' (by omega) sz keys src absent
    rfl h1 rfl rfl uc bu fresh tc bt empty tu
  have ex : ExS Gen.prog ⟨l,m,false⟩ body (.ret (some (status ok))) ⟨last,out,false⟩ :=
    ExS.seq push (ExS.seq push' (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip) run))
  exact ⟨_,_,ExS.callS_dst (fn := Gen.tg3__serialize_extras_ext) ev rfl rfl ex,
    Done.restore h.stack (by omega) h.live h.frame post⟩

theorem call_null {d : Nat} {args : List Expr} (stack : StackPrefix m depth) (room : depth+2 ≤ 65536)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [p,.null]) :
    ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 325 args) .normal
      ⟨lc.upd d (status true),m,false⟩ := by
  let u := stackSlot depth
  let t := stackSlot (depth+1)
  let l := frameLocals [0,1] [p,.null]
  let l4 := l.upd 4 (.ptr u 0)
  let l5 := l4.upd 5 (.ptr t 0)
  let mz := (m.upd u zeroCell).upd t zeroCell
  have push := stack.exec (lc := l) (d := 4) (n := 24) (p := Gen.prog) (by omega) (by decide)
  have push' := (stack.push (by omega) zeroCell).exec (lc := l4) (d := 5) (n := 24)
    (p := Gen.prog) (by omega) (by decide)
  have ex : ExS Gen.prog ⟨l,m,false⟩ body (.ret (some (status true))) ⟨l5,mz,false⟩ :=
    ExS.seq push (ExS.seq push' (ExS.seq_ret (ExS.ite (bc := true)
      (evLnotNull (EvE.var rfl)) rfl (ExS.ret (EvE.const _)))))
  have same : restoreStack m mz = m := by
    funext x
    by_cases xu : x = u
    · subst x
      have free : m u = none := stack.free _ (by omega) (by omega)
      exact (restore_new (stackSlot_bounds (show depth < 65536 by omega)).1 free).trans free.symm
    by_cases xt : x = t
    · subst x
      have free : m t = none := stack.free _ (by omega) (by omega)
      exact (restore_new (stackSlot_bounds (show depth+1 < 65536 by omega)).1 free).trans free.symm
    exact restore_frame (by simp [mz,xu,xt])
  have call := ExS.callS_dst (d := d) (f := 325) (fn := Gen.tg3__serialize_extras_ext) ev rfl rfl ex
  change ExS _ _ _ _ ⟨_,restoreStack m mz,false⟩ at call
  rw [same] at call
  exact call

end GlTF.C.Proofs.Convert.Extras
