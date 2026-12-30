import GlTF.C.Proofs.T7Object
import GlTF.C.Proofs.T7Array
import GlTF.C.Proofs.T4ValueFree

/-!
# T7: Fallible set-take / push-take wrappers used by the model serializer

`tg3__json_set_take` (id 293) and `tg3__json_push_take` (id 294) wrap
`tg3json_object_set_take` (268) and `tg3json_array_append_take` (269) and free
the incoming value via `tg3json_value_free` (110) on failure.

* On success the value is consumed into the target object/array and the
  caller's cell is reset to null.
* On `push_take` failure the array memory is unchanged (`out = m` from
  `array_append_take`), and the failure outcome is exactly `VFreePost m out`
  for the incoming value.
* On `set_take` failure the object fields and value are as left by
  `object_set_take` (an intermediate `out1`), and `VFreePost out1 out` frees
  the incoming value from that state.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem retI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.const (.int IntTy.i32 n)))) (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

private def setTakeIfS : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 3))
    (.seq (.call none 110 [(.var 2)]) (.ret (some (.const (.int IntTy.i32 0))))) .skip

private def pushTakeIfS : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 2))
    (.seq (.call none 110 [(.var 1)]) (.ret (some (.const (.int IntTy.i32 0))))) .skip

/-- Functional correctness of `tg3__json_set_take` (id 293). -/
theorem json_set_take_correct {b o s so kb ko : Nat} {blk src : Block} {ptr : Val}
    {kp : Val} {key : Bytes} {es : List (Bytes × Value)} {v : Value} {ids children : List Nat}
    {lc : Locals} {m : Mem}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some kp) (h2 : lc 2 = some (.ptr s so))
    (hkp : kp = .null ∨ kp = .ptr kb ko)
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hne : key ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hmul : 24*(es.length + 1) < 18446744073709551616)
    (hold : ObjStorage m ptr es ids) (hv_src : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hkb_b : kb ≠ b) (hkb_ro : kb ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr)
    (hab_sep : es ≠ [] → ∀ a0, ptr = .ptr a0 0 →
      a0 ≠ b ∧ a0 ≠ s ∧ a0 ∉ ids ∧ a0 ∉ children)
    (hkey : kp = .ptr kb ko → KeyAt m (.ptr kb ko) key) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__json_set_take.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = m kb) ∧
          ObjectEffect m out b s (reserveOldIds ptr ++ (ids ++ children)) outIds) ∨
       (r = .int IntTy.i32 0 ∧
        ∃ out1, ObjFieldsAt out1 b o es ∧ VFreePost out1 out s so children)) := by
  have hargs1 : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0), (.var 1), (.var 2)] [.ptr b o, kp, .ptr s so] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) (EvArgs.cons (evVarAt h2) EvArgs.nil))
  obtain ⟨lf1, r1, out1, hbody1, hp1⟩ := object_set_take_correct
    (lc := frameLocals [0, 1, 2] [.ptr b o, kp, .ptr s so])
    (by rfl) (by rfl) (by rfl) hkp hm hs hbs hsm hbm hkbm hlen hsrc ht h8 h16 hne hk64 hmul hold hv_src hbo hso hkb_b hkb_ro hnd hsep hab_sep hkey
  have hC268 : ExS Gen.prog ⟨lc, m, false⟩ (.call (some 3) 268 [(.var 0), (.var 1), (.var 2)])
      .normal ⟨lc.upd 3 r1, out1, false⟩ :=
    ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 3) (f := 268)
      (fn := Gen.tg3json_object_set_take) hargs1 rfl rfl hbody1
  have hBodyEq : Gen.tg3__json_set_take.body =
      .seq (.call (some 3) 268 [(.var 0), (.var 1), (.var 2)])
        (.seq setTakeIfS (.ret (some (.const (.int IntTy.i32 1))))) := rfl
  rw [hBodyEq]
  rcases hp1 with ⟨hr0, hof, hvs⟩ | ⟨hr1, hvNull, outIds, hvObj⟩
  · subst r1
    have hok3 : (lc.upd 3 (.int IntTy.i32 0)) 3 = some (.int IntTy.i32 0) := by simp
    have hnotT : EvE Gen.prog ⟨lc.upd 3 (.int IntTy.i32 0), out1, false⟩
        (.un .lnot IntTy.i32 (.var 3)) (boolVal true) := EvE.un (evVarAt hok3) (by rfl)
    obtain ⟨m2, hVF, hVPost⟩ := value_free_call (lc.upd 3 (.int IntTy.i32 0)) out1 s so v children
      (.var 2) (evVarAt (by simp [h2])) hsm hvs
    have hThen : ExS Gen.prog ⟨lc.upd 3 (.int IntTy.i32 0), out1, false⟩
        (.seq (.call none 110 [(.var 2)]) (.ret (some (.const (.int IntTy.i32 0)))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 3 (.int IntTy.i32 0), m2, false⟩ :=
      ExS.seq hVF (retI32Const 0)
    have hIf : ExS Gen.prog ⟨lc.upd 3 (.int IntTy.i32 0), out1, false⟩ setTakeIfS
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 3 (.int IntTy.i32 0), m2, false⟩ := by
      rw [setTakeIfS]
      exact ExS.ite (bc := true) hnotT (truthy_boolVal true) hThen
    exact ⟨_, _, .int IntTy.i32 0, ExS.seq hC268 (ExS.seq_ret hIf),
      Or.inr ⟨rfl, out1, hof, hVPost⟩⟩
  · subst r1
    have hok3 : (lc.upd 3 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 1) := by simp
    have hnotF : EvE Gen.prog ⟨lc.upd 3 (.int IntTy.i32 1), out1, false⟩
        (.un .lnot IntTy.i32 (.var 3)) (boolVal false) := EvE.un (evVarAt hok3) (by rfl)
    have hIf : ExS Gen.prog ⟨lc.upd 3 (.int IntTy.i32 1), out1, false⟩ setTakeIfS .normal
        ⟨lc.upd 3 (.int IntTy.i32 1), out1, false⟩ := by
      rw [setTakeIfS]
      exact ExS.ite (bc := false) hnotF (truthy_boolVal false) ExS.skip
    exact ⟨_, _, .int IntTy.i32 1,
      ExS.seq hC268 (ExS.seq hIf (retI32Const 1)), Or.inl ⟨rfl, hvNull, outIds, hvObj⟩⟩

/-- Functional correctness of `tg3__json_push_take` (id 294). -/
theorem json_push_take_correct {b o s so : Nat} {blk src : Block} {ptr : Val}
    {vs : List Value} {v : Value} {ids children : List Nat} {lc : Locals} {m : Mem}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 5) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) vs.length)
    (hmul : 24*vs.length < 18446744073709551616)
    (hold : ArrayStorage m ptr vs ids) (hv : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr) :
    ∃ lc' out r, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__json_push_take.body
      (.ret (some r)) ⟨lc', out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ d, m d = none ∧ d < stackBlockBase ∧ ValAt out b o (.array (vs ++ [v])) (d :: (ids ++ children)) ∧
        (∀ a ∈ reserveOldIds ptr, out a = none) ∧
        (∀ x, x ≠ b → x ≠ s → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
          out x = m x)) ∨
       (r = .int IntTy.i32 0 ∧ VFreePost m out s so children)) := by
  have hargs1 : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0), (.var 1)] [.ptr b o, .ptr s so] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) EvArgs.nil)
  obtain ⟨lf1, r1, out1, hbody1, hp1⟩ := array_append_take_correct
    (lc := frameLocals [0, 1] [.ptr b o, .ptr s so])
    (by rfl) (by rfl) hm hs hbs hsm hbm hlen hsrc ht h8 h16 hmul hold hv hbo hso hnd hsep
  have hC269 : ExS Gen.prog ⟨lc, m, false⟩ (.call (some 2) 269 [(.var 0), (.var 1)])
      .normal ⟨lc.upd 2 r1, out1, false⟩ :=
    ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 2) (f := 269)
      (fn := Gen.tg3json_array_append_take) hargs1 rfl rfl hbody1
  have hBodyEq : Gen.tg3__json_push_take.body =
      .seq (.call (some 2) 269 [(.var 0), (.var 1)])
        (.seq pushTakeIfS (.ret (some (.const (.int IntTy.i32 1))))) := rfl
  rw [hBodyEq]
  rcases hp1 with ⟨hr0, hout1⟩ | ⟨hr1, hvNull, d, hfd, hvArr, hrest⟩
  · subst r1
    subst out1
    have hok2 : (lc.upd 2 (.int IntTy.i32 0)) 2 = some (.int IntTy.i32 0) := by simp
    have hnotT : EvE Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩
        (.un .lnot IntTy.i32 (.var 2)) (boolVal true) := EvE.un (evVarAt hok2) (by rfl)
    obtain ⟨m2, hVF, hVPost⟩ := value_free_call (lc.upd 2 (.int IntTy.i32 0)) m s so v children
      (.var 1) (evVarAt (by simp [h1])) hsm hv
    have hThen : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩
        (.seq (.call none 110 [(.var 1)]) (.ret (some (.const (.int IntTy.i32 0)))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 2 (.int IntTy.i32 0), m2, false⟩ :=
      ExS.seq hVF (retI32Const 0)
    have hIf : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m, false⟩ pushTakeIfS
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 2 (.int IntTy.i32 0), m2, false⟩ := by
      rw [pushTakeIfS]
      exact ExS.ite (bc := true) hnotT (truthy_boolVal true) hThen
    exact ⟨_, _, .int IntTy.i32 0, ExS.seq hC269 (ExS.seq_ret hIf), Or.inr ⟨rfl, hVPost⟩⟩
  · subst r1
    have hok2 : (lc.upd 2 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 1) := by simp
    have hnotF : EvE Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩
        (.un .lnot IntTy.i32 (.var 2)) (boolVal false) := EvE.un (evVarAt hok2) (by rfl)
    have hIf : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩ pushTakeIfS .normal
        ⟨lc.upd 2 (.int IntTy.i32 1), out1, false⟩ := by
      rw [pushTakeIfS]
      exact ExS.ite (bc := false) hnotF (truthy_boolVal false) ExS.skip
    exact ⟨_, _, .int IntTy.i32 1,
      ExS.seq hC269 (ExS.seq hIf (retI32Const 1)),
      Or.inl ⟨rfl, hvNull, d, hfd, hvArr, hrest⟩⟩

/-- Lifted statement-level contract for `.call (some d) 293 [obj, key, value]`. -/
theorem json_set_take_call_dst {b o s so kb ko d : Nat} {blk src : Block} {ptr : Val}
    {kp : Val} {key : Bytes} {es : List (Bytes × Value)} {v : Value} {ids children : List Nat}
    {lc : Locals} {m : Mem} {a0 a1 a2 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 kp) (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.ptr s so))
    (hkp : kp = .null ∨ kp = .ptr kb ko)
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hkbm : kb ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 6) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) es.length)
    (hne : key ≠ []) (hk64 : key.length + 1 < 18446744073709551616)
    (hmul : 24*(es.length + 1) < 18446744073709551616)
    (hold : ObjStorage m ptr es ids) (hv_src : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hkb_b : kb ≠ b) (hkb_ro : kb ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr)
    (hab_sep : es ≠ [] → ∀ a0, ptr = .ptr a0 0 →
      a0 ≠ b ∧ a0 ≠ s ∧ a0 ∉ ids ∧ a0 ∉ children)
    (hkey : kp = .ptr kb ko → KeyAt m (.ptr kb ko) key) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 293 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ outIds, ValAt out b o (.object (GlTF.Write.setKey key v es)) outIds ∧
          ((es.find? fun e => e.1 == key) = none → kb ≠ b → kb ≠ s → out kb = m kb) ∧
          ObjectEffect m out b s (reserveOldIds ptr ++ (ids ++ children)) outIds) ∨
       (r = .int IntTy.i32 0 ∧
        ∃ out1, ObjFieldsAt out1 b o es ∧ VFreePost out1 out s so children)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2] [.ptr b o, kp, .ptr s so] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hf : Gen.prog 293 = some Gen.tg3__json_set_take := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := json_set_take_correct
    (lc := frameLocals [0, 1, 2] [.ptr b o, kp, .ptr s so])
    (by rfl) (by rfl) (by rfl) hkp hm hs hbs hsm hbm hkbm hlen hsrc ht h8 h16 hne hk64 hmul hold hv_src hbo hso hkb_b hkb_ro hnd hsep hab_sep hkey
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 293)
    (fn := Gen.tg3__json_set_take) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

/-- Lifted statement-level contract for `.call (some d) 294 [arr, value]`. -/
theorem json_push_take_call_dst {b o s so d : Nat} {blk src : Block} {ptr : Val}
    {vs : List Value} {v : Value} {ids children : List Nat} {lc : Locals} {m : Mem}
    {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b o))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 5) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) vs.length)
    (hmul : 24*vs.length < 18446744073709551616)
    (hold : ArrayStorage m ptr vs ids) (hv : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 294 [a0, a1]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ d, m d = none ∧ d < stackBlockBase ∧ ValAt out b o (.array (vs ++ [v])) (d :: (ids ++ children)) ∧
        (∀ a ∈ reserveOldIds ptr, out a = none) ∧
        (∀ x, x ≠ b → x ≠ s → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
          out x = m x)) ∨
       (r = .int IntTy.i32 0 ∧ VFreePost m out s so children)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.ptr b o, .ptr s so] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 294 = some Gen.tg3__json_push_take := rfl
  obtain ⟨lcB, out, r, hbody, hpost⟩ := json_push_take_correct
    (lc := frameLocals [0, 1] [.ptr b o, .ptr s so])
    (by rfl) (by rfl) hm hs hbs hsm hbm hlen hsrc ht h8 h16 hmul hold hv hbo hso hnd hsep
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 294)
    (fn := Gen.tg3__json_push_take) hargs hf rfl hbody
  exact ⟨r, out, hcall, hpost⟩

end GlTF.C.Proofs
