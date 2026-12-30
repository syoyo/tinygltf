import GlTF.C.Proofs.T7Extension
import GlTF.C.Proofs.T7Numbers
import GlTF.C.Proofs.T4BignumRound

/-! Model extension fields. The name, field key and source can share a
    read-only block, including the translated literal table. -/
namespace GlTF.C.Proofs.Extension
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev Entries := List (Bytes × Value)
def fields (es : Entries) (name : Bytes) : Entries :=
  child (get? (.object (child (get? (.object es) (str "extensions")))) name)

structure Inputs (m : Mem) (depth b o nb no kb ko : Nat) (name key : Bytes)
    (es : Entries) (P : Nat → Prop) : Prop where
  stack : StackPrefix m depth
  room : depth+1 < 65536
  root : b < stackBlockBase + 65536
  nameAt : KeyAt m (.ptr nb no) name
  nameLen : name.length+1 < 18446744073709551616
  nameNe : name ≠ []
  nm : nb ≠ allocMetaBlockId
  bn : b ≠ nb
  keyAt : KeyAt m (.ptr kb ko) key
  keyLen : key.length+1 < 18446744073709551616
  keyNe : key ≠ []
  protectedKey : P kb
  outerSize : 24*((child (get? (.object es) (str "extensions"))).length+1) < 18446744073709551616
  innerSize : 24*((fields es name).length+1) < 18446744073709551616
  parent : ∃ blk ptr ids, SetTarget m b o 4096 4290 (str "extensions") es blk ptr ids ∧
    ValAt m b o (.object es) (reserveOldIds ptr ++ ids) ∧
    (∀ x ∈ reserveOldIds ptr ++ ids, x ≠ nb ∧ x < stackBlockBase) ∧
    ∀ x, P x → (m x).isSome ∧ x ≠ allocMetaBlockId ∧ x ≠ b ∧ x ∉ reserveOldIds ptr ++ ids

variable {m : Mem} {lc : Locals} {depth b o nb no kb ko : Nat} {name key : Bytes}
    {es : Entries} {P : Nat → Prop}

private def failIfNull (i : Nat) : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var i)) (.ret (some (.const (.int IntTy.i32 0)))) .skip

private def update (i f : Nat) (args : List Expr) : Stmt :=
  .seq (.callS (some i) 308 [.var 0,.var 1]) (.seq (failIfNull i)
    (.seq (.callS (some (i+1)) f args) (.ret (some (.var (i+1))))))

def Written (depth : Nat) (out : Mem) (r : Val) (key : Bytes) (es : Entries) (v : Value) : Prop :=
  r = .int IntTy.i32 0 ∨ ∃ mid raw a i owned, out = restoreStack mid raw ∧
    SetPost raw r a i (stackSlot depth) key es v owned

private theorem Inputs.update {i f : Nat} {args : List Expr} {v : Value}
    (h : Inputs m depth b o nb no kb ko name key es P)
    (hp : lc 0 = some (.ptr b o)) (hn : lc 1 = some (.ptr nb no))
    (write : ∀ mid a j blk ptr ids, StackPrefix mid depth → (∀ x, P x → mid x = m x) →
      SetTarget mid a j kb ko key (fields es name) blk ptr ids →
      ∃ raw r, ExS Gen.prog ⟨lc.upd i (.ptr a j),mid,false⟩ (.callS (some (i+1)) f args)
        .normal ⟨(lc.upd i (.ptr a j)).upd (i+1) r,restoreStack mid raw,false⟩ ∧
        (r = .int IntTy.i32 0 ∨ ∃ owned, SetPost raw r a j (stackSlot depth) key (fields es name) v owned)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ (Extension.update i f args)
      (.ret (some r)) ⟨l,out,false⟩ ∧ Written depth out r key (fields es name) v := by
  obtain ⟨_,_,_,target,parent,inside,protect⟩ := h.parent
  obtain ⟨r,raw,call,post⟩ := call_frame (lc := lc) (d := i) h.stack h.room target parent
    h.root h.bn inside h.outerSize h.nameAt h.nameNe h.nameLen h.nm protect
    (EvArgs.cons (EvE.var hp) (EvArgs.cons (EvE.var hn) EvArgs.nil))
  let mid := restoreStack m raw
  rcases post with fail | ⟨⟨a,j,xs,e,hv,ha,hi⟩,st,frame⟩
  · subst r
    exact ⟨_,_,_,ExS.seq call (ExS.seq_ret (ExS.ite (bc := true)
      (evLnotNull (EvE.var (by simp))) rfl (ExS.ret (EvE.const _)))),.inl rfl⟩
  subst r
  have keyAt : KeyAt mid (.ptr kb ko) key := by
    obtain ⟨_,_,_,e,hm,rest⟩ := h.keyAt
    cases e
    exact ⟨_,_,_,rfl,(frame _ h.protectedKey).trans hm,rest⟩
  have safe (x : Nat) (hx : Safe P nb (stackSlot depth) x) : Safe P kb (stackSlot depth) x :=
    ⟨fun e => hx.2.2.2 (e.symm ▸ h.protectedKey),hx.2⟩
  obtain ⟨_,_,_,target',_⟩ := targetOf hv (safe _ ha) (fun x hx => safe _ (hi x hx))
    h.innerSize keyAt h.keyNe h.keyLen (protect _ h.protectedKey).2.1
    (stackSlot_bounds (show depth < 65536 by have := h.room; omega)).2.2
  obtain ⟨last,res,ex,done⟩ := write mid a j _ _ _ st frame target'
  have hv' : (lc.upd i (.ptr a j)) i = some (.ptr a j) := by simp
  refine ⟨_,_,res,ExS.seq call (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var hv')) rfl ExS.skip)
    (ExS.seq ex (ExS.ret (EvE.var (by simp))))),?_⟩
  exact done.imp_right fun ⟨xs,hx⟩ => ⟨mid,last,a,j,xs,rfl,hx⟩

theorem serialize_ext_int {x : Nat} (small : x < 4294967296)
    (hp : lc 0 = some (.ptr b o)) (hn : lc 1 = some (.ptr nb no))
    (hk : lc 2 = some (.ptr kb ko)) (hx : lc 3 = some (.int IntTy.i32 x))
    (ready : 0 ≤ IntTy.i32.toInt x → Inputs m depth b o nb no kb ko name key es P) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_ext_int.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      if IntTy.i32.toInt x < 0 then r = .int IntTy.i32 1 ∧ out = m
      else Written depth out r key (fields es name) (.int (IntTy.i32.toInt x)) := by
  have test := EvE.bin (p := Gen.prog) (s := ⟨lc,m,false⟩) (EvE.var hx) (EvE.const _)
    (bnEvalBin_lt_i32_zero_toInt x small)
  by_cases neg : IntTy.i32.toInt x < 0
  · rw [decide_eq_true neg] at test
    exact ⟨_,_,_,ExS.seq_ret (ExS.ite (bc := true) test rfl (ExS.ret (EvE.const _))),by rw [ite_eq_left neg]; exact ⟨rfl,rfl⟩⟩
  rw [decide_eq_false neg] at test
  have h := ready (by omega)
  suffices done : ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩
      (update 4 300 [.var 4,.var 2,.cast IntTy.i64 (.var 3)]) (.ret (some r)) ⟨l,out,false⟩ ∧
      Written depth out r key (fields es name) (.int (IntTy.i32.toInt x)) by
    obtain ⟨_,_,_,ex,post⟩ := done
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) ex,by simpa [neg] using post⟩
  apply h.update hp hn
  intro mid a j blk ptr ids st _ target
  let l := lc.upd 4 (.ptr a j)
  have ha : EvArgs Gen.prog ⟨l,mid,false⟩ [.var 4,.var 2,.cast IntTy.i64 (.var 3)]
      [.ptr a j,.ptr kb ko,.int IntTy.i64 (IntTy.i64.wrap (IntTy.i32.toInt x))] :=
    EvArgs.cons (EvE.var (by simp [l])) (EvArgs.cons (EvE.var (by simp [l,hk]))
      (EvArgs.cons (EvE.cast (EvE.var (v := .int IntTy.i32 x) (by simp [l,hx])) rfl) EvArgs.nil))
  obtain ⟨_,_,ex,post,_⟩ := (ScalarInit.int _).set_call (d := 5) rfl st
    (by have := h.room; omega) target ha
  exact ⟨_,_,ex,.inr ⟨[],post⟩⟩

theorem serialize_ext_int_array {sb off : Nat} {vs : List Value} {src : Block}
    (hp : lc 0 = some (.ptr b o)) (hn : lc 1 = some (.ptr nb no))
    (hk : lc 2 = some (.ptr kb ko)) (ha : lc 3 = some (.ptr sb off))
    (hc : lc 4 = some (.int IntTy.u32 vs.length)) (small : vs.length < 4294967296)
    (ready : vs.length ≠ 0 → Inputs m depth b o nb no kb ko name key es P ∧ P sb ∧
      m sb = some src ∧ ∀ i v, vs[i]? = some v → NumberKind.int.Field src off i v) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_ext_int_array.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      if vs.length = 0 then r = .int IntTy.i32 1 ∧ out = m
      else Written depth out r key (fields es name) (.array vs) := by
  have cmp := evalBin_eq_u32 vs.length 0 small (by decide)
  have test : EvE Gen.prog ⟨lc,m,false⟩ (.lor (.un .lnot IntTy.i32 (.var 3))
      (.bin .eq (some IntTy.u32) (.var 4) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))))
      (boolVal (decide (vs.length = 0))) := by
    apply EvE.lor_false (evLnotPtr (EvE.var ha)) rfl (EvE.bin (EvE.var hc) (EvE.cast (EvE.const _) rfl) cmp)
    cases decide (vs.length = 0) <;> rfl
  by_cases empty : vs.length = 0
  · rw [decide_eq_true empty] at test
    exact ⟨_,_,_,ExS.seq_ret (ExS.ite (bc := true) test rfl (ExS.ret (EvE.const _))),by simp [empty,IntTy.i32]⟩
  rw [decide_eq_false empty] at test
  obtain ⟨h,pr,hm,vals⟩ := ready empty
  suffices done : ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩
      (update 5 321 [.var 5,.var 2,.var 3,.var 4]) (.ret (some r)) ⟨l,out,false⟩ ∧
      Written depth out r key (fields es name) (.array vs) by
    obtain ⟨_,_,_,ex,post⟩ := done
    exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) ex,by simpa [empty] using post⟩
  apply h.update hp hn
  intro mid a j blk ptr ids st frame target
  let l := lc.upd 5 (.ptr a j)
  let args := [Val.ptr a j,.ptr kb ko,.ptr sb off,.int IntTy.u32 vs.length]
  have ev : EvArgs Gen.prog ⟨l,mid,false⟩ [.var 5,.var 2,.var 3,.var 4] args :=
    EvArgs.cons (EvE.var (by simp [l])) (EvArgs.cons (EvE.var (by simp [l,hk]))
      (EvArgs.cons (EvE.var (by simp [l,ha])) (EvArgs.cons (EvE.var (by simp [l,hc])) EvArgs.nil)))
  obtain ⟨_,_,_,_,_,_,protect⟩ := h.parent
  obtain ⟨_,_,_,body,post⟩ := NumberKind.int.serialize (lc := frameLocals [0,1,2,3] args)
    st h.room target vals ((frame _ pr).trans hm) (protect _ pr).2.1 small empty rfl rfl rfl rfl
  exact ⟨_,_,ExS.callS_dst ev NumberKind.int.serialize_translated rfl body,post.imp_left And.left⟩

theorem serialize_ext_int_array_null (h : lc 3 = some .null) :
    ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_ext_int_array.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc,m,false⟩ :=
  ExS.seq_ret (ExS.ite (bc := true) (EvE.lor_true (evLnotNull (EvE.var h)) rfl)
    rfl (ExS.ret (EvE.const _)))

end GlTF.C.Proofs.Extension
