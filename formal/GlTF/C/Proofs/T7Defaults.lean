import GlTF.C.Proofs.T7Scalar
import GlTF.C.Proofs.T2Spec

/-! Default omission for the scalar model serializers. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The final two indices are the C equality test and the JSON value to emit.
    Boolean fields compare the original integers before normalization. -/
inductive DefaultScalar : Nat → Val → Val → Bool → Value → Prop
  | int (x y : Nat) (hx : x < 4294967296) (hy : y < 4294967296) :
      DefaultScalar 312 (.int IntTy.i32 x) (.int IntTy.i32 y)
        (decide (IntTy.i32.toInt x = IntTy.i32.toInt y)) (.int (IntTy.i32.toInt x))
  | uint64 (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
      DefaultScalar 313 (.int IntTy.u64 x) (.int IntTy.u64 y)
        (decide (x = y)) (.int (IntTy.i64.toInt x))
  | real (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
      DefaultScalar 314 (.f64 x) (.f64 y)
        (!(f64IsNaN x || f64IsNaN y) && decide (f64Key x = f64Key y))
        (.real (Binary64.ofBits x))
  | bool (x y : Nat) (hx : x < 4294967296) (hy : y < 4294967296) :
      DefaultScalar 316 (.int IntTy.i32 x) (.int IntTy.i32 y)
        (decide (IntTy.i32.toInt x = IntTy.i32.toInt y)) (.bool (decide (IntTy.i32.toInt x ≠ 0)))

def defaultBody (ty : Option IntTy) (f : Nat) (arg : Expr) : Stmt :=
  .seq (.ite (.land (.bin .eq ty (.var 2) (.var 3)) (.un .lnot IntTy.i32 (.var 4)))
    (.ret (some (.const (.int IntTy.i32 1)))) .skip)
    (.seq (.callS (some 5) f [.var 0, .var 1, arg]) (.ret (some (.var 5))))

variable {m : Mem} {lc : Locals} {f wd b o kb ko depth : Nat} {x y : Val}
  {eq : Bool} {v : Value} {key : Bytes} {es : List (Bytes × Value)}
  {blk : Block} {ptr : Val} {ids : List Nat}

theorem DefaultScalar.lower (h : DefaultScalar f x y eq v)
    (xv : lc 2 = some x) (yv : lc 3 = some y) :
    ∃ ty e fid arg, ScalarInit fid arg v ∧
      Gen.prog f = some ⟨[0,1,2,3,4], defaultBody ty
        (if fid = 260 then 300 else if fid = 261 then 301 else 302) e⟩ ∧
      EvE Gen.prog ⟨lc,m,false⟩ (.bin .eq ty (.var 2) (.var 3)) (boolVal eq) ∧
      EvE Gen.prog ⟨lc,m,false⟩ e arg := by
  cases h with
  | int a c ha hc =>
    exact ⟨some IntTy.i32,.cast IntTy.i64 (.var 2),_,_,.int _,rfl,
      EvE.bin (EvE.var xv) (EvE.var yv) (evalBin_eq_i32_gen a c ha hc),
      EvE.cast (EvE.var xv) rfl⟩
  | uint64 a c ha hc =>
    refine ⟨some IntTy.u64,.cast IntTy.i64 (.var 2),_,_,.int _,rfl,
      EvE.bin (EvE.var xv) (EvE.var yv) (evalBin_eq_u64_lit a c ha hc),
      EvE.cast (EvE.var xv) ?_⟩
    change Res.ok (Val.int IntTy.i64 (a % 18446744073709551616)) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap (IntTy.i64.toInt a)))
    simp [IntTy.toInt, IntTy.wrap, IntTy.i64, IntTy.modulus, Nat.mod_eq_of_lt ha]
    split <;> omega
  | real a c ha hc =>
    exact ⟨none,.var 2,_,_,.real a ha,rfl,EvE.bin (EvE.var xv) (EvE.var yv) rfl,EvE.var xv⟩
  | bool a c ha hc =>
    let z := decide (IntTy.i32.toInt a ≠ 0)
    have init : ScalarInit 259 (boolVal z) (.bool z) := by
      cases z
      · exact .bool 0
      · exact .bool 1
    exact ⟨some IntTy.i32,.bin .ne (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)),
      _,_,init,rfl,EvE.bin (EvE.var xv) (EvE.var yv) (evalBin_eq_i32_gen a c ha hc),
      EvE.bin (EvE.var xv) (EvE.const _) (evalBin_ne_i32_gen a 0 ha (by decide))⟩

/-- Every omitted field succeeds without changing memory. Otherwise the
    setter's ownership and failure contract applies after a nested call. -/
theorem DefaultScalar.call {d : Nat} {args : List Expr} (h : DefaultScalar f x y eq v)
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (argsOk : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b o,.ptr kb ko,x,y,.int IntTy.i32 wd]) :
    ∃ out r, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) f args) .normal
        ⟨lc.upd d r,out,false⟩ ∧
      (if eq && !(wd != 0) then r = .int IntTy.i32 1 ∧ out = m else
        ∃ raw, out = restoreStack m raw ∧ SetPost raw r b o (stackSlot depth) key es v []) := by
  let l := frameLocals [0,1,2,3,4] [.ptr b o,.ptr kb ko,x,y,.int IntTy.i32 wd]
  obtain ⟨ty,e,fid,arg,init,lookup,cmp,ev⟩ := h.lower (lc := l) (m := m) rfl rfl
  let setter := if fid = 260 then 300 else if fid = 261 then 301 else 302
  let fn : Func := ⟨[0,1,2,3,4], defaultBody ty setter e⟩
  have guardEv : EvE Gen.prog ⟨l,m,false⟩
      (.land (.bin .eq ty (.var 2) (.var 3)) (.un .lnot IntTy.i32 (.var 4)))
      (boolVal (eq && !(wd != 0))) := by
    cases eq
    · exact EvE.land_false cmp rfl
    · exact EvE.land_true cmp rfl (EvE.un (EvE.var (v := .int IntTy.i32 wd) rfl)
        (v := boolVal (!(wd != 0))) rfl) (truthy_boolVal _)
  cases hskip : eq && !(wd != 0) with
  | true =>
    rw [hskip] at guardEv
    have body : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some (.int IntTy.i32 1))) ⟨l,m,false⟩ :=
      ExS.seq_ret (ExS.ite (bc := true) guardEv rfl (ExS.ret (EvE.const _)))
    have call := ExS.callS_dst (d := d) argsOk lookup rfl body
    have same : restoreStack m m = m := funext fun _ => restore_frame rfl
    refine ⟨m,.int IntTy.i32 1,?_,by simp⟩
    simpa [same] using call
  | false =>
    rw [hskip] at guardEv
    obtain ⟨raw,r,inner,post,_⟩ := init.set_call (d := 5) (s := ⟨l,m,false⟩)
      (args := [.var 0,.var 1,e]) rfl stack room target
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons ev EvArgs.nil)))
    have body : ExS Gen.prog ⟨l,m,false⟩ fn.body (.ret (some r))
        ⟨l.upd 5 r,restoreStack m raw,false⟩ :=
      ExS.seq (ExS.ite (bc := false) guardEv rfl ExS.skip)
        (ExS.seq inner (ExS.ret (EvE.var (by simp))))
    have call := ExS.callS_dst (d := d) argsOk lookup rfl body
    have twice : restoreStack m (restoreStack m raw) = restoreStack m raw := by
      funext i
      unfold restoreStack
      cases m i <;> split <;> rfl
    refine ⟨restoreStack m raw,r,?_,?_⟩
    · simpa [twice] using call
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨raw,rfl,post⟩

end GlTF.C.Proofs
