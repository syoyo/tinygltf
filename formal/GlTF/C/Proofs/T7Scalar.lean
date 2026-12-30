import GlTF.C.Proofs.T7JsonTake
import GlTF.C.Proofs.T7Stack

/-! Scalar model-writer helpers. The body postconditions describe memory
    before callS releases the temporary, as in the MiniC call rule. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Link each translated initializer to its argument and mathematical value. -/
inductive ScalarInit : Nat → Val → Value → Prop
  | int (n : Int) : ScalarInit 260 (.int IntTy.i64 (IntTy.i64.wrap n)) (.int n)
  | real (bits : Nat) (bound : bits < 18446744073709551616) :
      ScalarInit 261 (.f64 bits) (.real (Binary64.ofBits bits))
  | bool (x : Nat) : ScalarInit 259 (.int IntTy.i32 x) (.bool (x != 0))

variable {m : Mem} {lc : Locals} {depth fid b o kb ko : Nat} {arg : Val} {v : Value}

theorem ScalarInit.exec {d j : Nat} (init : ScalarInit fid arg v)
    (stack : StackPrefix m depth) (room : depth < 65536)
    (val : lc j = some arg) (dj : j ≠ d) :
    let t := stackSlot depth
    let l := lc.upd d (.ptr t 0)
    ∃ tmp, ExS Gen.prog ⟨lc, m, false⟩
      (.ext (.stack 24) (some d) []) .normal
      ⟨l, m.upd t (List.replicate 24 0), false⟩ ∧
      ExS Gen.prog ⟨l, m.upd t (List.replicate 24 0), false⟩ (.call none fid [.var d, .var j])
      .normal ⟨l, m.upd t tmp, false⟩ ∧
      ValAt (m.upd t tmp) t 0 v [] := by
  intro t l
  let z : Block := List.replicate 24 0
  let mz := m.upd t z
  have hz : mz t = some z := by simp [mz]
  have len : 0 + 24 ≤ z.length := by simp [z]
  have ne : t ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds room).2.2
  have push := stack.exec (lc := lc) (p := Gen.prog) (d := d) (n := 24) room (by decide)
  have args : EvArgs Gen.prog ⟨l, mz, false⟩ [.var d, .var j] [.ptr t 0, arg] :=
    EvArgs.cons (EvE.var (by simp [l]))
      (EvArgs.cons (EvE.var (by simp [l, dj, val])) EvArgs.nil)
  have collapse (blk : Block) : mz.upd t blk = m.upd t blk := by
    funext x
    simp only [mz, Mem.upd]
    split <;> rfl
  cases init with
  | int n =>
    obtain ⟨_, body, hv⟩ := value_init_int_correct
      (frameLocals [0,1] [.ptr t 0, .int IntTy.i64 (IntTy.i64.wrap n)]) mz t 0 z n
      rfl rfl hz len ne
    rw [collapse] at body hv
    exact ⟨_, push, ExS.call (f := 260) (fn := Gen.tg3json_value_init_int)
      args rfl rfl body (.inl rfl), hv⟩
  | real bits bound =>
    obtain ⟨_, body, hv⟩ := value_init_real_correct
      (frameLocals [0,1] [.ptr t 0, .f64 bits]) mz t 0 z bits bound rfl rfl hz len ne
    rw [collapse] at body hv
    exact ⟨_, push, ExS.call (f := 261) (fn := Gen.tg3json_value_init_real)
      args rfl rfl body (.inl rfl), hv⟩
  | bool x =>
    obtain ⟨_, body, hv⟩ := value_init_bool_correct
      (frameLocals [0,1] [.ptr t 0, .int IntTy.i32 x]) mz t 0 z x rfl rfl hz len ne
    rw [collapse] at body hv
    exact ⟨_, push, ExS.call (f := 259) (fn := Gen.tg3json_value_init_bool)
      args rfl rfl body (.inl rfl), hv⟩

/-- A writable object, with the key disjoint from the header and item buffer. -/
structure SetTarget (m : Mem) (b o kb ko : Nat) (key : Bytes) (es : List (Bytes × Value))
    (blk : Block) (ptr : Val) (ids : List Nat) : Prop where
  root : m b = some blk
  notMeta : b ≠ allocMetaBlockId
  space : o+24 ≤ blk.length
  tag : Fld32 blk o 6
  data : Fld blk (o+8) (ptrPack ptr)
  count : Fld blk (o+16) es.length
  size : 24*(es.length+1) < 18446744073709551616
  storage : ObjStorage m ptr es ids
  distinct : ids.Nodup
  sep : ∀ x ∈ ids, x ≠ b ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr
  outside : b ∉ reserveOldIds ptr
  keyAt : KeyAt m (.ptr kb ko) key
  nonempty : key ≠ []
  keySize : key.length + 1 < 18446744073709551616
  keyMeta : kb ≠ allocMetaBlockId
  keyRoot : kb ≠ b
  keyOutside : kb ∉ reserveOldIds ptr

variable {key : Bytes} {es : List (Bytes × Value)} {blk : Block} {ptr : Val} {ids : List Nat}

theorem SetTarget.frame {m' : Mem} (h : SetTarget m b o kb ko key es blk ptr ids)
    (same : ∀ x, (m x).isSome → x ≠ allocMetaBlockId → m' x = m x) :
    SetTarget m' b o kb ko key es blk ptr ids := by
  refine { h with root := (same b (by simp [h.root]) h.notMeta).trans h.root, storage := ?_, keyAt := ?_ }
  · rcases h.storage with he | ⟨a, old, hp, ha, hm, hl, hv⟩
    · exact Or.inl he
    · have eq := same a (by simp [hm]) (by unfold allocMetaBlockId; omega)
      exact Or.inr ⟨a, old, hp, ha, eq.trans hm, hl,
        hv.congr eq (fun x hx => same x (hv.ids_live x hx) (h.sep x hx).2.1)⟩
  · obtain ⟨k, off, bytes, eq, hm, rest⟩ := h.keyAt
    cases eq
    exact ⟨_, _, bytes, rfl, (same _ (by simp [hm]) h.keyMeta).trans hm, rest⟩

def SetPost (out : Mem) (r : Val) (b o t : Nat) (key : Bytes)
    (es : List (Bytes × Value)) (v : Value) (children : List Nat) : Prop :=
  (r = .int IntTy.i32 1 ∧ ValAt out t 0 .null [] ∧
    ∃ owned, ValAt out b o (.object (GlTF.Write.setKey key v es)) owned) ∨
  (r = .int IntTy.i32 0 ∧
    ∃ mid, ObjFieldsAt mid b o es ∧ VFreePost mid out t 0 children)

theorem SetTarget.fresh (h : SetTarget m b o kb ko key es blk ptr ids)
    {x : Nat} (empty : m x = none) :
    x ≠ b ∧ x ∉ reserveOldIds ptr ∧ x ∉ ids := by
  have ne : ∀ y, (m y).isSome → y ≠ x := by
    rintro y live rfl
    simp [empty] at live
  refine ⟨Ne.symm (ne b (by simp [h.root])), ?_⟩
  rcases h.storage with ⟨hp, _, hi⟩ | ⟨a, old, hp, _, ha, _, hl⟩
  · simp [hp, hi, reserveOldIds]
  · have at' := ne a (by simp [ha])
    exact ⟨by simp [hp, reserveOldIds, Ne.symm at'], fun hi => ne x (hl.ids_live x hi) rfl⟩

theorem SetTarget.take {t d j i : Nat} {children : List Nat} (h : SetTarget m b o kb ko key es blk ptr ids)
    (h0 : lc i = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (hj : lc j = some (.ptr t 0)) (ht : t ≠ b) (htm : t ≠ allocMetaBlockId)
    (hro : t ∉ reserveOldIds ptr) (hti : t ∉ ids) (hv : ValAt m t 0 v children)
    (nd : children.Nodup)
    (sep : ∀ x ∈ children, x ≠ b ∧ x ≠ t ∧ x ≠ allocMetaBlockId ∧
      x ∉ reserveOldIds ptr ∧ x ∉ ids) :
    ∃ r out, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 293 [.var i,.var 1,.var j])
      .normal ⟨lc.upd d r,out,false⟩ ∧ SetPost out r b o t key es v children ∧
      (r = .int IntTy.i32 1 → (es.find? fun e => e.1 == key) = none → kb ≠ t → out kb = m kb) ∧
      (r = .int IntTy.i32 1 → ∃ owned,
        ValAt out b o (.object (GlTF.Write.setKey key v es)) owned ∧
        ObjectEffect m out b t (reserveOldIds ptr ++ (ids ++ children)) owned) := by
  obtain ⟨src, hs, len, _⟩ := valAt_type hv
  obtain ⟨r,out,call,post⟩ := json_set_take_call_dst (d := d) (a0 := .var i) (a1 := .var 1) (a2 := .var j) (lc := lc) (m := m)
    (EvE.var h0) (EvE.var h1) (EvE.var hj) (.inr rfl)
    h.root hs (Ne.symm ht) htm h.notMeta h.keyMeta h.space len h.tag h.data h.count
    h.nonempty h.keySize h.size h.storage hv h.outside hro h.keyRoot h.keyOutside
    (List.nodup_append.mpr ⟨h.distinct, nd, fun x hi y hc e => (sep y hc).2.2.2.2 (e ▸ hi)⟩)
    (by
      intro x hx
      rcases List.mem_append.mp hx with hi | hc
      · obtain ⟨hb, hm, hr⟩ := h.sep x hi
        exact ⟨hb, fun e => hti (e ▸ hi), hm, hr⟩
      · obtain ⟨hb, ht', hm, hr, _⟩ := sep x hc
        exact ⟨hb, ht', hm, hr⟩)
    (by
      intro _ a ha
      have hb := h.outside
      simp [ha, reserveOldIds] at hb hro
      refine ⟨Ne.symm hb, Ne.symm hro, ?_, fun hi => ?_⟩
      · intro hi
        have hh := (h.sep a hi).2.2
        simp [ha, reserveOldIds] at hh
      have hh := (sep a hi).2.2.2.1
      simp [ha, reserveOldIds] at hh) (fun _ => h.keyAt)
  refine ⟨r,out,call,?_⟩
  rcases post with ⟨hr,hn,owned,obj,frame,effect⟩ | fail
  · exact ⟨.inl ⟨hr,hn,owned,obj⟩, (fun _ absent => frame absent h.keyRoot),
      fun _ => ⟨owned,obj,effect⟩⟩
  · have bad : r ≠ .int IntTy.i32 1 := by rw [fail.1]; decide
    exact ⟨.inr fail,fun hr => absurd hr bad,fun hr => absurd hr bad⟩

def scalarSetBody (f : Nat) : Stmt :=
  .seq (.ext (.stack 24) (some 3) []) (.seq (.call none f [.var 3, .var 2])
    (.seq (.call (some 4) 293 [.var 0, .var 1, .var 3]) (.ret (some (.var 4)))))

theorem ScalarInit.set (init : ScalarInit fid arg v)
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko)) (h2 : lc 2 = some arg) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ (scalarSetBody fid) (.ret (some r)) ⟨l,out,false⟩ ∧
      SetPost out r b o (stackSlot depth) key es v [] := by
  obtain ⟨tmp, push, make, hv⟩ := init.exec (d := 3) stack room h2 (by decide)
  let t := stackSlot depth
  have fresh : m t = none := stack.free _ (Nat.le_refl _) room
  have ne : ∀ x, (m x).isSome → x ≠ t := by
    rintro x live rfl
    simp [fresh] at live
  have target' := target.frame (m' := m.upd t tmp)
    (fun x live _ => by simp [Mem.upd, ne x live])
  obtain ⟨ht, hro, hi⟩ := target.fresh fresh
  obtain ⟨r, out, take, post, _⟩ := target'.take (i := 0) (lc := lc.upd 3 (.ptr t 0)) (j := 3) (d := 4)
    (by simp [h0]) (by simp [h1]) (by simp) ht
    (Nat.ne_of_lt (stackSlot_bounds room).2.2) hro hi hv (by simp) (by simp)
  exact ⟨_, out, r, ExS.seq push (ExS.seq make (ExS.seq take
    (ExS.ret (EvE.var (by simp))))), post⟩

/-- IDs 300–302. -/
theorem ScalarInit.set_call {s : State} {d : Nat} {args : List Expr}
    (init : ScalarInit fid arg v) (ro : s.ro = false)
    (stack : StackPrefix s.mem depth) (room : depth < 65536)
    (target : SetTarget s.mem b o kb ko key es blk ptr ids)
    (ha : EvArgs Gen.prog s args [.ptr b o, .ptr kb ko, arg]) :
    let f := if fid = 260 then 300 else if fid = 261 then 301 else 302
    ∃ out r, ExS Gen.prog s (.callS (some d) f args) .normal
        {s with locals := s.locals.upd d r, mem := restoreStack s.mem out} ∧
      SetPost out r b o (stackSlot depth) key es v [] ∧
      restoreStack s.mem out (stackSlot depth) = none := by
  intro f
  let fn : Func := ⟨[0,1,2], scalarSetBody fid⟩
  have lookup : Gen.prog f = some fn := by cases init <;> rfl
  obtain ⟨l, out, r, body, post⟩ := init.set
    (lc := frameLocals fn.params [.ptr b o, .ptr kb ko, arg]) stack room target rfl rfl rfl
  refine ⟨out, r, ExS.callS_dst (s' := ⟨l,out,false⟩) ha lookup rfl ?_, post,
    restore_new (stackSlot_bounds room).1 (stack.free _ (Nat.le_refl _) room)⟩
  rw [ro]
  exact body

def scalarAppendBody (f : Nat) : Stmt :=
  .seq (.ext (.stack 24) (some 2) []) (.seq (.call none f [.var 2, .var 1])
    (.seq (.call (some 3) 294 [.var 0, .var 2]) (.ret (some (.var 3)))))

variable {vs : List Value}

structure AppendTarget (m : Mem) (b o : Nat) (vs : List Value)
    (blk : Block) (ptr : Val) (ids : List Nat) : Prop where
  root : m b = some blk
  notMeta : b ≠ allocMetaBlockId
  space : o+24 ≤ blk.length
  tag : Fld32 blk o 5
  data : Fld blk (o+8) (ptrPack ptr)
  count : Fld blk (o+16) vs.length
  size : 24*vs.length < 18446744073709551616
  storage : ArrayStorage m ptr vs ids
  distinct : ids.Nodup
  sep : ∀ x ∈ ids, x ≠ b ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr
  outside : b ∉ reserveOldIds ptr

def ScalarAppendPost (m out : Mem) (r : Val) (b o t : Nat) (ptr : Val)
    (vs : List Value) (v : Value) (ids : List Nat) : Prop :=
  (r = .int IntTy.i32 1 ∧ ValAt out t 0 .null [] ∧
    ∃ d, m d = none ∧ d < stackBlockBase ∧ ValAt out b o (.array (vs ++ [v])) (d :: ids) ∧
      (∀ a ∈ reserveOldIds ptr, out a = none) ∧
      (∀ x, x ≠ b → x ≠ t → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
        out x = m x)) ∨
  (r = .int IntTy.i32 0 ∧ ValAt out t 0 .null [] ∧ ∀ x, x ≠ t → out x = m x)

theorem ScalarInit.append (init : ScalarInit fid arg v)
    (stack : StackPrefix m depth) (room : depth < 65536)
    (h : AppendTarget m b o vs blk ptr ids)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some arg) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ (scalarAppendBody fid) (.ret (some r)) ⟨l,out,false⟩ ∧
      ScalarAppendPost m out r b o (stackSlot depth) ptr vs v ids := by
  obtain ⟨tmp, push, make, hv⟩ := init.exec (d := 2) stack room h1 (by decide)
  let t := stackSlot depth
  let mt := m.upd t tmp
  have fresh : m t = none := stack.free _ (Nat.le_refl _) room
  have ne : ∀ x, (m x).isSome → x ≠ t := by
    rintro x live rfl
    simp [fresh] at live
  have bt := ne b (by simp [h.root])
  have same (x : Nat) (ht : x ≠ t) : mt x = m x := by simp [mt, ht]
  have aux : ArrayStorage mt ptr vs ids ∧ t ∉ reserveOldIds ptr ∧ t ∉ ids := by
    rcases h.storage with ⟨hp, he, hi⟩ | ⟨a, old, hp, ha, hm, len, hl⟩
    · exact ⟨.inl ⟨hp,he,hi⟩, by simp [hp, reserveOldIds], by simp [hi]⟩
    · have at' := ne a (by simp [hm])
      have eq := same a at'
      exact ⟨.inr ⟨a, old, hp, ha, eq.trans hm, len,
        hl.congr eq (fun x hx => same x (ne x (hl.ids_live x hx)))⟩,
        by simp [hp, reserveOldIds, Ne.symm at'], fun hi => ne t (hl.ids_live t hi) rfl⟩
  obtain ⟨src,hs,len,_⟩ := valAt_type hv
  obtain ⟨r,out,take,post⟩ := json_push_take_call_dst
    (s := t) (lc := lc.upd 2 (.ptr t 0)) (m := mt) (d := 3) (a0 := .var 0) (a1 := .var 2)
    (EvE.var (by simp [h0])) (EvE.var (by simp)) ((same b bt).trans h.root) hs bt
    (Nat.ne_of_lt (stackSlot_bounds room).2.2) h.notMeta h.space len h.tag h.data h.count
    h.size aux.1 hv h.outside aux.2.1 (by simpa using h.distinct)
    (by
      simp only [List.append_nil]
      intro x hx
      obtain ⟨hb,hm,hr⟩ := h.sep x hx
      exact ⟨hb,fun e => aux.2.2 (e ▸ hx),hm,hr⟩)
  refine ⟨_,out,r,ExS.seq push (ExS.seq make (ExS.seq take
    (ExS.ret (EvE.var (by simp))))), ?_⟩
  rcases post with ⟨hr,hn,d,hd,low,ha,free,frame⟩ | ⟨hr,hf⟩
  · have dt : d ≠ t := by intro e; simp [mt, e] at hd
    rw [same d dt] at hd
    rw [List.append_nil] at ha
    exact .inl ⟨hr,hn,d,hd,low,ha,free,fun x hb ht he ho hm =>
      (frame x hb ht he ho hm).trans (same x ht)⟩
  · exact .inr ⟨hr,hf.1,fun x ht => (hf.2.2.2.1 x ht (by simp)).trans (same x ht)⟩

/-- IDs 305–306. Only numeric appenders are present in the C source. -/
theorem ScalarInit.append_call {s : State} {d : Nat} {args : List Expr}
    (init : ScalarInit fid arg v) (numeric : fid ≠ 259) (ro : s.ro = false)
    (stack : StackPrefix s.mem depth) (room : depth < 65536)
    (target : AppendTarget s.mem b o vs blk ptr ids)
    (ha : EvArgs Gen.prog s args [.ptr b o, arg]) :
    let f := if fid = 260 then 305 else 306
    ∃ out r, ExS Gen.prog s (.callS (some d) f args) .normal
        {s with locals := s.locals.upd d r, mem := restoreStack s.mem out} ∧
      ScalarAppendPost s.mem out r b o (stackSlot depth) ptr vs v ids ∧
      restoreStack s.mem out (stackSlot depth) = none := by
  intro f
  let fn : Func := ⟨[0,1], scalarAppendBody fid⟩
  have lookup : Gen.prog f = some fn := by cases init <;> first | rfl | contradiction
  obtain ⟨l, out, r, body, post⟩ := init.append
    (lc := frameLocals fn.params [.ptr b o, arg]) stack room target rfl rfl
  refine ⟨out, r, ExS.callS_dst (s' := ⟨l,out,false⟩) ha lookup rfl ?_, post,
    restore_new (stackSlot_bounds room).1 (stack.free _ (Nat.le_refl _) room)⟩
  rw [ro]
  exact body

end GlTF.C.Proofs
