import GlTF.C.Proofs.T7ChildSection

/-! Model sections preserve any previously supplied raw member. -/
namespace GlTF.C.Proofs.Convert.Record.Model
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {m : Mem} {l : Locals} {a : Scratch} {c : Ctx} {k : Kind}
  {todo : List Value} {R : Val → Value → Prop} {no : Nat} {fs : Fields}
  {e : Write.Ext} {xs : Entries} {nm name : String}

def addField (es : Entries) (key : Bytes) (w : Value) :=
  if (get? (.object es) key).isSome then es else Write.setKey key w es

theorem addDecorated (ne : extKey ∉ names fs) (v : Value) :
    putExt (decorated fs e xs) xs (str nm) (addField (members xs (str nm)) (str name) v) =
      decorated fs e (Write.addExt nm name (some v) xs) := by
  have eq : members xs (str nm) = Write.extEntries xs nm := by
    unfold members Extension.child Write.extEntries
    cases get? (.object xs) (str nm) with
    | none => rfl
    | some x => cases x <;> rfl
  unfold putExt
  rw [decorated_eq,decorated_eq,List.append_assoc,setBefore _ _ _ (before_ne ne),eq]
  simp only [Write.addExt,addField,Write.setKey_ne_nil,and_false,↓reduceIte]
  by_cases h : e.exts = [] ∧ xs = []
  · simp [after,h.1,h.2,Write.setKey]
  · simp [h,Write.setKey]

def extensionBody (k : Kind) (no : Nat) := Stmt.seq (.callS (some 9) 308 [.var 4,keyE no])
  (.ite (.un .lnot IntTy.i32 (.var 9)) (.set 5 (.const (status false)))
    (.ite (.un .lnot IntTy.i32 (.call 125 [.var 9,keyE k.key])) (k.write 9) .skip))

theorem Registers.edit (h : Registers c a l) (v : Val) : Registers c a (l.upd 9 v) := by
  obtain ⟨r,regs,d⟩ := h
  refine ⟨⟨by simp [r.input],by simp [r.wd],by simpa [d] using r.dest,by simp [d],?_,?_⟩,
    by simpa [Scratch.regs] using regs,d⟩
  · intro t eq; have := (r.tmp t eq).1; omega
  · rcases r.range with h | h | ⟨_,all⟩
    · omega
    · omega
    exact .inr (.inr ⟨d,fun s eq => by simpa [Scratch.regs] using all s eq⟩)

theorem addSection {sb off : Nat}
    (slots : Slots c a) (reg : Registers c a l) (fl : l 5 = some (status true))
    (h : Obj c.orig m c.depth c.b (decorated fs e xs)) (tmp : Temp c m)
    (cap : c.depth+1 < 65536) (lit : c.orig 4096 = some Gen.literals)
    (nk : key c.orig no nm) (ky : key c.orig k.key name)
    (space : OverlayRoom xs nm) (ne : extKey ∉ names fs) (len : fs.length ≤ 32)
    (ptr : Load c.orig c.p (Primitive.ptr k.off) (.ptr sb off))
    (num : Load c.orig c.p (Primitive.count (k.off+8)) (.int IntTy.u32 todo.length))
    (small : todo.length < 4294967296) (nz : todo.length > 0)
    (rows : Rows c k R 0 todo) (writer : Writer c a k R) :
    ∃ loc out z, ExS Gen.prog ⟨l,m,false⟩ (extensionBody k no) .normal ⟨loc,out,false⟩ ∧
      Vars c loc ∧ loc 5 = some (status z) ∧
      StateAt c out (decorated fs e (Write.addExt nm name (some (.array todo)) xs)) z := by
  rw [←addDecorated ne]
  have parent : Part c.orig m c.depth c.b (decorated fs e xs) := ⟨h.stack,.inl h.high,h.tree,h.frame⟩
  have limits := limitsOf (e := e) ne len space
  have dest := reg.vars.dest
  rw [slots.dst] at dest
  obtain ⟨r,mid,edit,post⟩ := parent.edit (lc := l) (d := 9) (args := [.var 4,keyE no])
    cap limits.root limits.extsSize (Keys.ofLiterals lit).ext.extensions nk limits.valid
    (.cons (.var dest) (.cons (.const _) .nil))
  rcases post with ⟨rfl,fail⟩|⟨vp,rfl,handle,keep⟩
  · exact ⟨_,_,false,ExS.seq edit (ExS.ite (bc := true) (evLnotNull (.var (by simp))) rfl
      (ExS.set (.const _))),((reg.edit .null).flag false).vars,by simp,fail,by simp⟩
  have ready : Temp c mid := by
    intro t which
    obtain ⟨empty,bt,high,bound,blk,hm,sz⟩ := tmp t which
    exact ⟨empty,bt,high,bound,blk,(keep t (by simp [hm]) high bt.symm (Nat.ne_of_lt bound)).trans hm,sz⟩
  obtain ⟨ref,rd,child,empty,close⟩ := handle.get
  let j := l.upd 9 (.ptr vp 0)
  have dst : j 9 = some (.ptr vp 0) := by simp [j]
  have rep : OptValIn (fun _ => True) mid (.ptr vp 0) (some (.object (members xs (str nm)))) :=
    ⟨_,_,_,rfl,child.tree.choose_spec.val,trivial,by simp⟩
  obtain ⟨q,ev,found⟩ := object_get_in_ev (s := ⟨j,mid,false⟩) (a := .var 9) (ke := keyE k.key)
    (.var dst) (.const _) rep (Key.now ky (rd.trans child.reads)) (Key.ne ky) (by have := Key.size ky; omega)
  simp only [Option.bind_some] at found
  unfold addField
  cases eq : get? (.object (members xs (str nm))) (str name) with
  | some v =>
    rw [eq] at found
    obtain ⟨b,o,_,rfl,_⟩ := found
    have par : Part c.orig mid c.depth c.b _ := close (ok := true) (fs := members xs (str nm)) child
    exact ⟨_,_,true,ExS.seq edit (ExS.ite (bc := false) (evLnotPtr (.var dst)) rfl
      (ExS.ite (bc := false) (evLnotPtr ev) rfl ExS.skip)),(reg.edit _).vars,by simp [fl],
      ⟨par.stack,h.high,par.tree,par.frame⟩,fun _ => ready⟩
  | none =>
    rw [eq] at found
    change q = .null at found
    subst q
    obtain ⟨loc,out,z,run,vars,flag,result,temp⟩ := childRun slots (reg.edit _) (by simp [fl])
      dst handle.low child rd empty ready ky limits.inner ptr num small nz rows writer
    refine ⟨_,_,z,ExS.seq edit (ExS.ite (bc := false) (evLnotPtr (.var dst)) rfl
      (ExS.ite (bc := true) (evLnotNull ev) rfl run)),vars,flag,?_,temp⟩
    have par := close result
    cases z with
    | false => exact par
    | true =>
      change Part _ _ _ _ _ at par
      exact ⟨par.stack,h.high,par.tree,par.frame⟩

theorem extensionTail {α : Type} {vs : List α} {f : α → Value} {r : Stmt} {w : Value}
    (slots : Slots c a) (cap : c.depth+1 < 65536) (lit : c.orig 4096 = some Gen.literals)
    (nk : key c.orig no nm) (ky : key c.orig k.key name)
    (src : SectionInput c k R (vs.map f)) (writer : Writer c a k R)
    (space : OverlayRoom xs nm) (ne : extKey ∉ names fs) (len : fs.length ≤ 32)
    (tail : Tail c (decorated fs e (Write.addExt nm name (Write.oList f vs) xs)) r w) :
    Tail c (decorated fs e xs) (.seq (.ite (sectionGuard 5 k.off) (extensionBody k no) .skip) r) w := by
  intro l m ok vars flag state
  have d : c.d = 5 := by simp [Ctx.d,slots.dst]
  have skip (ev : EvE Gen.prog ⟨l,m,false⟩ (sectionGuard 5 k.off) (boolVal false))
      (post : StateAt c m (decorated fs e (Write.addExt nm name (Write.oList f vs) xs)) ok) :
      End c m l (.seq (.ite (sectionGuard 5 k.off) (extensionBody k no) .skip) r) w := by
    obtain ⟨_,_,_,ex,res⟩ := tail vars flag post
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) ev rfl ExS.skip) ex,res⟩
  have fl : l 5 = some (status ok) := by rw [← d]; exact flag
  cases ok with
  | false => exact skip (.land_false (.land_false (.var fl) rfl) rfl) ⟨state.1,by simp⟩
  | true =>
    have h : Obj c.orig m c.depth c.b (decorated fs e xs) := state.1
    have omitted (nil : (vs.map f).length = 0) :
        StateAt c m (decorated fs e (Write.addExt nm name (Write.oList f vs) xs)) true := by
      have eq : vs = [] := by simpa using nil
      simpa [eq,Write.oList,Write.addExt] using state
    rcases src with ⟨nil,ptr⟩ | ⟨sb,off,ptr,num,small,rows⟩
    · exact skip (.land_false (.land_true (.var fl) rfl (ptr h.reads vars.input) rfl) rfl) (omitted nil)
    have cmp := Primitive.test (c := c) num small h.reads vars.input
    have test := EvE.land_true (.land_true (.var fl) rfl (ptr h.reads vars.input) rfl)
      rfl cmp (truthy_boolVal _)
    by_cases nz : (vs.map f).length > 0
    · rw [decide_eq_true nz] at test
      have rg : Registers c a l := by
        rcases vars.range with u | u | ⟨ed,regs⟩
        · simp [slots.dst] at u
        · simp [slots.dst] at u
        exact ⟨vars,regs a slots.layout,ed⟩
      have nonempty : vs ≠ [] := List.ne_nil_of_length_pos (by simpa using nz)
      rw [Write.oList,ite_eq_right nonempty] at tail
      obtain ⟨loc,out,z,run,reg,fl',post⟩ := addSection slots rg fl h (state.2 rfl) cap lit nk ky
        space ne len ptr num small nz rows writer
      obtain ⟨_,_,_,more,res⟩ := tail reg (by rw [d]; exact fl') post
      exact ⟨_,_,_,ExS.seq (ExS.ite (bc := true) test rfl run) more,res⟩
    · rw [decide_eq_false nz] at test
      exact skip test (omitted (by omega))


theorem modelExtras {fuel : Nat} {r : Stmt} {w : Value}
    (room : c.depth+fuel+3 ≤ 65536) (lit : c.orig 4096 = some Gen.literals)
    (src : ∀ {n}, Reads c.orig n → ExtAt n c.p fuel (get 464) e)
    (len : fs.length ≤ 32) (ha : str "extras" ∉ names fs) (hi : str "id" ∉ names fs)
    (he : extKey ∉ names fs)
    (tail : Tail c (decorated fs e (Write.rawExts e)) r w) :
    Tail c (emitted fs) (.seq (guarded c.d (extra c.dst (get 464))) r) w := by
  apply thenStep _ tail
  intro m l vars h tmp
  have rd := pin_reads c.orig m
  obtain ⟨a,o,addr,rep⟩ := src rd
  have noExt : Absent (Extras.afterExtra (emitted fs) e) := by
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
  have spec : emitted (fs ++ Write.extMembers e) = Extras.result (emitted fs) e := by
    rw [Extras.result_append _ _ (absent ha) (absent hi)]
    exact List.filterMap_append
  have ph := ObjPin h
  have keys := (Keys.ofLiterals ((rd 4096 (by decide) (by simp [lit])).trans lit)).ext
  obtain ⟨z,n,ex,res⟩ := Extras.call (d := c.d) (lc := l) (args := [.var c.dst,get 464])
    ph room (by have : (emitted fs).length ≤ 32 := Nat.le_trans (List.length_filterMap_le _ _) len; omega)
    keys rep (fun _ => noExt)
    (EvArgs.cons (EvE.var vars.dest) (EvArgs.cons (addr ph.reads vars.input) EvArgs.nil))
  change Action c m l _ (emitted (fs ++ Write.extMembers e))
  rw [spec]
  exact ⟨z,n,ex,unpin h tmp res⟩

end GlTF.C.Proofs.Convert.Record.Model
