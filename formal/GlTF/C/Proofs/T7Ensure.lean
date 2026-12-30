import GlTF.C.Proofs.T7Scalar
import GlTF.WriteObj

/-! Ensure an object or array member, returning its mutable cell. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {lc : Locals} {depth b o kb ko : Nat}
  {key : Bytes} {es : List (Bytes × Value)} {blk : Block} {ptr : Val} {ids : List Nat}

theorem get_mut_call {F : Nat → Prop} {d : Nat} {p : Val} {v : Value}
    (h : OptChildren F m p (some v)) (keyAt : KeyAt m (.ptr kb ko) key)
    (hne : key ≠ []) (hk64 : key.length < 18446744073709551616)
    (a k : Expr) (ha : EvE Gen.prog ⟨lc,m,false⟩ a p)
    (hk : EvE Gen.prog ⟨lc,m,false⟩ k (.ptr kb ko)) :
    ∃ r, ExS Gen.prog ⟨lc,m,false⟩ (.call (some d) 266 [a,k]) .normal
      ⟨lc.upd d r,m,false⟩ ∧ OptValIn F m r (get? v key) := by
  obtain ⟨_,_,kblk,he,hkb,hkt,h0key⟩ := keyAt
  cases he
  have hl := congrArg List.length hkt
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hl
  have hget : ∀ i, i < key.length + 1 → kblk[ko + i]? = (key ++ [0])[i]? := by
    intro i hi
    rw [← hkt, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hstr : strlenFrom kblk ko = some (ko + key.length) := by
    refine strlenFrom_eq_of kblk key.length ko ?_ ?_
    · rw [hget _ (by omega)]; simp
    · intro i hi
      rw [hget _ (by omega), List.getElem?_append_left hi]
      intro e; exact h0key (List.mem_of_getElem? e)
  have hkt' : (kblk.drop ko).take key.length = key := by
    have eq := congrArg (List.take key.length) hkt
    rw [List.take_take, Nat.min_eq_left (by omega)] at eq
    simpa using eq
  let l := frameLocals [0,1] [p,.ptr kb ko]
  have h0 : l 0 = some p := rfl
  have h1 : l 1 = some (.ptr kb ko) := rfl
  obtain ⟨r,hr,post⟩ := object_get_mut_n_children_ev (s := ⟨l,m,false⟩) (a := .var 0)
    (ke := .var 1) (ne := .strlen (.var 1)) (EvE.var h0) (EvE.var h1)
    (EvE.strlen (EvE.var h1) (by simp [strlenAt,hkb,hstr])) h hkb (by omega) hkt' hne hk64
  have body : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json_object_get_mut.body
      (.ret (some r)) ⟨l,m,false⟩ :=
    ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip) (ExS.ret hr)
  exact ⟨r,ExS.call_dst (fn := Gen.tg3json_object_get_mut)
    (EvArgs.cons ha (EvArgs.cons hk EvArgs.nil)) rfl rfl body,post⟩

inductive ContainerKind where
  | obj
  | arr

namespace ContainerKind
def empty : ContainerKind → Value
  | .obj => .object []
  | .arr => .array []
def initId : ContainerKind → Nat
  | .obj => 264
  | .arr => 263
def ensureId : ContainerKind → Nat
  | .obj => 307
  | .arr => 309

def wrong (k : ContainerKind) (i : Nat) : Expr :=
  .bin .ne (some IntTy.u32)
    (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var i) 0)))
    (.cast IntTy.u32 (.const (.int IntTy.i32 (valTypeCode k.empty))))

private def retNull : Stmt := .ret (some (.const .null))
private def retChild : Stmt := .ret (some (.var 2))
private def lookup : Stmt := .call (some 2) 266 [.var 0,.var 1]
private def make (k : ContainerKind) : Stmt :=
  .seq (.ext (.stack 24) (some 4) []) (.seq (.call none k.initId [.var 4])
    (.seq (.call (some 3) 293 [.var 0,.var 1,.var 4])
      (.ite (.un .lnot IntTy.i32 (.var 3)) retNull .skip)))
def body (k : ContainerKind) : Stmt :=
  .seq lookup (.seq (.ite (.var 2) (.seq (.ite (k.wrong 2) retNull .skip) retChild) .skip)
    (.seq k.make (.seq lookup (.seq
      (.ite (.lor (.un .lnot IntTy.i32 (.var 2)) (k.wrong 2)) retNull .skip) retChild))))

theorem translated (k : ContainerKind) :
    Gen.prog k.ensureId = some ⟨[0,1],k.body⟩ := by cases k <;> rfl

theorem test (k : ContainerKind) {i : Nat} {v : Value}
    (h : ValAt m b o v ids) (hp : lc i = some (.ptr b o)) :
    EvE Gen.prog ⟨lc,m,false⟩ (k.wrong i) (boolVal (decide (valTypeCode v ≠ valTypeCode k.empty))) := by
  obtain ⟨cell,hm,space,tag⟩ := valAt_type h
  have load := evLoadU32Fld (lc := lc) (ro := false)
    (evFieldShift (off := 0) (e := .var i) (EvE.var hp) hm (by omega)) hm tag
  exact EvE.bin (EvE.cast load (by simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt tag.2.2]))
    (EvE.cast (EvE.const _) (by cases k <;> rfl))
    (evalBin_ne_u32 _ _ tag.2.2 (by cases k <;> decide))

private theorem init (k : ContainerKind) (room : depth < 65536) :
    let t := stackSlot depth
    let l := lc.upd 4 (.ptr t 0)
    let mz := m.upd t (List.replicate 24 0)
    ∃ cell, ExS Gen.prog ⟨l,mz,false⟩ (.call none k.initId [.var 4]) .normal
      ⟨l,m.upd t cell,false⟩ ∧ ValAt (m.upd t cell) t 0 k.empty [] := by
  intro t l mz
  have hm : mz t = some (List.replicate 24 0) := by simp [mz]
  have tm : t ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds room).2.2
  have args : EvArgs Gen.prog ⟨l,mz,false⟩ [.var 4] [.ptr t 0] :=
    EvArgs.cons (EvE.var (by simp [l])) EvArgs.nil
  have collapse (cell : Block) : mz.upd t cell = m.upd t cell := by
    funext x
    simp only [mz, Mem.upd]
    split <;> rfl
  cases k with
  | obj =>
    obtain ⟨_,ex,h⟩ := value_init_object_correct (frameLocals [0] [.ptr t 0]) mz t 0 _
      rfl hm (by simp) tm
    rw [collapse] at ex h
    exact ⟨_,ExS.call (f := 264) (fn := Gen.tg3json_value_init_object) args rfl rfl ex (.inl rfl),h⟩
  | arr =>
    obtain ⟨_,ex,h⟩ := value_init_array_correct (frameLocals [0] [.ptr t 0]) mz t 0 _
      rfl hm (by simp) tm
    rw [collapse] at ex h
    exact ⟨_,ExS.call (f := 263) (fn := Gen.tg3json_value_init_array) args rfl rfl ex (.inl rfl),h⟩

/-- A matching existing member is returned unchanged. A type mismatch
    returns null. When absent, insertion either succeeds or frees the
    temporary and leaves a possibly reallocated parent. -/
def Post (k : ContainerKind) (F : Nat → Prop) (m out : Mem) (r : Val) (b o t : Nat) (old : List Nat)
    (key : Bytes) (es : List (Bytes × Value)) : Prop :=
  match get? (.object es) key with
  | some v => out = m ∧
      if valTypeCode v = valTypeCode k.empty then OptValIn F m r (some v) else r = .null
  | none =>
    (r = .null ∧ ∃ mid, ObjFieldsAt mid b o es ∧ VFreePost mid out t 0 []) ∨
    (OptValIn F out r (some k.empty) ∧ ValAt out t 0 .null [] ∧
      ∃ owned, ValAt out b o (.object (GlTF.Write.setKey key k.empty es)) owned ∧
        ∃ tmp, ObjectEffect (m.upd t tmp) out b t old owned)

theorem correct (k : ContainerKind) {F : Nat → Prop}
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (parent : ValAt m b o (.object es) (reserveOldIds ptr ++ ids))
    (inside : ∀ x ∈ reserveOldIds ptr ++ ids, F x)
    (newBlock : ∀ x, x < stackBlockBase → m x = none → F x)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ k.body (.ret (some r)) ⟨l,out,false⟩ ∧
      k.Post F m out r b o (stackSlot depth) (reserveOldIds ptr ++ ids) key es := by
  have small : key.length < 18446744073709551616 := by have := target.keySize; omega
  obtain ⟨r,call,hv⟩ := get_mut_call (lc := lc) (d := 2)
    (p := .ptr b o) (v := .object es) (F := F) ⟨b,o,_,rfl,parent,inside⟩ target.keyAt
    target.nonempty small (.var 0) (.var 1) (EvE.var h0) (EvE.var h1)
  unfold Post body
  cases found : get? (.object es) key with
  | some v =>
    rw [found] at hv
    obtain ⟨cb,co,own,rfl,child,cbF,ownF⟩ := hv
    let l := lc.upd 2 (.ptr cb co)
    have hp : l 2 = some (.ptr cb co) := by simp [l]
    have cmp := k.test child hp
    by_cases eq : valTypeCode v = valTypeCode k.empty
    · rw [decide_eq_false (fun ne => ne eq)] at cmp
      refine ⟨l,m,.ptr cb co,ExS.seq call (ExS.seq_ret (ExS.ite (bc := true)
        (EvE.var hp) rfl (ExS.seq (ExS.ite (bc := false) cmp rfl ExS.skip)
          (ExS.ret (EvE.var hp))))),rfl,?_⟩
      rw [ite_eq_left eq]
      exact ⟨cb,co,own,rfl,child,cbF,ownF⟩
    · rw [decide_eq_true eq] at cmp
      refine ⟨l,m,.null,ExS.seq call (ExS.seq_ret (ExS.ite (bc := true)
        (EvE.var hp) rfl (ExS.seq_ret (ExS.ite (bc := true) cmp rfl
          (ExS.ret (EvE.const _)))))),rfl,?_⟩
      simp [eq]
  | none =>
    rw [found] at hv
    change r = .null at hv
    subst r
    have absent : (es.find? fun e => e.1 == key) = none := by
      simpa [get?] using found
    let l := lc.upd 2 .null
    let t := stackSlot depth
    let l4 := l.upd 4 (.ptr t 0)
    have skip : ExS Gen.prog ⟨l,m,false⟩
        (.ite (.var 2) (.seq (.ite (k.wrong 2) retNull .skip) retChild) .skip) .normal ⟨l,m,false⟩ :=
      ExS.ite (bc := false) (EvE.var (v := .null) (by simp [l])) rfl ExS.skip
    have push := stack.exec (lc := l) (p := Gen.prog) (d := 4) (n := 24) room (by decide)
    obtain ⟨cell,makeCell,empty⟩ := k.init (m := m) (lc := l) room
    have fresh : m t = none := stack.free _ (Nat.le_refl _) room
    have ne : ∀ x, (m x).isSome → x ≠ t := by
      rintro x live rfl
      simp [fresh] at live
    have target' := target.frame (m' := m.upd t cell)
      (fun x live _ => by simp [ne x live])
    obtain ⟨tb,tr,ti⟩ := target.fresh fresh
    obtain ⟨ok,out,take,post,frame,effect⟩ := target'.take (i := 0) (lc := l4) (j := 4) (d := 3)
      (by simp [l4,l,h0]) (by simp [l4,l,h1]) (by simp [l4]) tb
      (Nat.ne_of_lt (stackSlot_bounds room).2.2) tr ti empty (by simp) (by simp)
    rcases post with ⟨success,hn,_⟩ | ⟨fail,hf⟩
    · subst ok
      obtain ⟨owned,obj,delta⟩ := effect rfl
      rw [List.append_nil] at delta
      let l3 := l4.upd 3 (.int IntTy.i32 1)
      have done : ExS Gen.prog ⟨l,m,false⟩ k.make .normal ⟨l3,out,false⟩ :=
        ExS.seq push (ExS.seq makeCell (ExS.seq take (ExS.ite (bc := false)
          (vc := boolVal false) (EvE.un (EvE.var (v := .int IntTy.i32 1) (by simp)) rfl)
          rfl ExS.skip)))
      have key' : KeyAt out (.ptr kb ko) key := by
        obtain ⟨_,_,bytes,e,hb,rest⟩ := target.keyAt
        cases e
        have kt := ne kb (by simp [hb])
        exact ⟨_,_,bytes,rfl,(frame rfl absent kt).trans (by simp [kt,hb]),rest⟩
      have inside' : ∀ x ∈ owned, F x := by
        intro x hx
        rcases delta.origin x hx with hi | ⟨low,empty⟩
        · exact inside x hi
        · have xt : x ≠ t := by have : stackBlockBase ≤ t := (stackSlot_bounds room).1; omega
          exact newBlock x low (by simpa [xt] using empty)
      obtain ⟨p,get,hit⟩ := get_mut_call (F := F) (lc := l3) (d := 2) (p := .ptr b o)
        (v := .object (GlTF.Write.setKey key k.empty es)) ⟨b,o,owned,rfl,obj,inside'⟩ key'
        target.nonempty small (.var 0) (.var 1)
        (EvE.var (by simp [l3,l4,l,h0])) (EvE.var (by simp [l3,l4,l,h1]))
      rw [GlTF.Write.get?_setKey_same] at hit
      obtain ⟨cb,co,own,rfl,child,cbF,ownF⟩ := hit
      let last := l3.upd 2 (.ptr cb co)
      have hp : last 2 = some (.ptr cb co) := by simp [last]
      have cmp := k.test child hp
      rw [decide_eq_false (fun ne => ne rfl)] at cmp
      refine ⟨last,out,.ptr cb co,ExS.seq call (ExS.seq skip (ExS.seq done (ExS.seq get
        (ExS.seq (ExS.ite (bc := false) (EvE.lor_false (evLnotPtr (EvE.var hp))
          rfl cmp rfl) rfl ExS.skip) (ExS.ret (EvE.var hp)))))),?_⟩
      exact Or.inr ⟨⟨cb,co,own,rfl,child,cbF,ownF⟩,hn,owned,obj,cell,delta⟩
    · subst ok
      have failed : ExS Gen.prog ⟨l,m,false⟩ k.make (.ret (some .null))
          ⟨l4.upd 3 (.int IntTy.i32 0),out,false⟩ :=
        ExS.seq push (ExS.seq makeCell (ExS.seq take (ExS.ite (bc := true)
          (vc := boolVal true) (EvE.un (EvE.var (v := .int IntTy.i32 0) (by simp)) rfl)
          rfl (ExS.ret (EvE.const _)))))
      exact ⟨_,out,.null,ExS.seq call (ExS.seq skip (ExS.seq_ret failed)),Or.inl ⟨rfl,hf⟩⟩

end ContainerKind
end GlTF.C.Proofs
