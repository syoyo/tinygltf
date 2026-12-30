/-
  T7 (part): the base64 encoder `tg3__b64_char` and `tg3__b64_encode`.
-/
import GlTF.C.Alloc
import GlTF.C.Proofs.T3
import GlTF.C.Proofs.T3Data
import GlTF.C.Proofs.T3Glue
import GlTF.C.Proofs.T4Int64
import GlTF.Write

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb GlTF.Write
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Small arithmetic helpers -/

theorem evalBinLtU32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .lt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a < c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBinEqU32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .eq (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a = c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBinAddU32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hab : a + b < 4294967296) :
    evalBin .add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

theorem evalBinSubU32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hba : b ≤ a) :
    evalBin .sub (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a - b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hba]

theorem evalCastU32I32Small (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.u32 (.int IntTy.i32 v) = .ok (.int IntTy.u32 v) := by
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ (32 - 1) : Nat) = 2147483648 by decide]
    have h : ¬ (True ∧ v ≥ 2147483648) := by omega
    simp [h]
  have hev : evalCast IntTy.u32 (.int IntTy.i32 v) =
      .ok (.int IntTy.u32 (IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev, hti]
  simp only [IntTy.wrap, IntTy.u32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  have hmod : ((v : Int) % (4294967296 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  simp [hmod]

theorem evalCastI8U32 (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.i8 (.int IntTy.u32 v) = .ok (.int IntTy.i8 (v % 256)) := by
  simp [evalCast, IntTy.u32, IntTy.i8, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem evalCastI8I32Small (v : Nat) (hv : v < 128) :
    evalCast IntTy.i8 (.int IntTy.i32 v) = .ok (.int IntTy.i8 v) := by
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ (32 - 1) : Nat) = 2147483648 by decide]
    have h : ¬ (True ∧ v ≥ 2147483648) := by omega
    simp [h]
  have hev : evalCast IntTy.i8 (.int IntTy.i32 v) =
      .ok (.int IntTy.i8 (IntTy.wrap IntTy.i8 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev, hti]
  simp only [IntTy.wrap, IntTy.i8, IntTy.modulus]
  rw [show (2 ^ 8 : Nat) = 256 by decide]
  have hmod : ((v : Int) % (256 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  simp [hmod]

/-! ## `tg3__b64_char` -/

def b64cCond1 : Expr :=
  .bin .lt (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 26))
def b64cCond2 : Expr :=
  .bin .lt (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 52))
def b64cCond3 : Expr :=
  .bin .lt (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 62))
def b64cCond4 : Expr :=
  .bin .eq (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 62))

def b64cRet1 : Stmt := .ret (some (.cast IntTy.i8 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.const (.int IntTy.i32 65))) (.var 0))))
def b64cRet2 : Stmt := .ret (some (.cast IntTy.i8 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.const (.int IntTy.i32 97)))
  (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 26))))))
def b64cRet3 : Stmt := .ret (some (.cast IntTy.i8 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.const (.int IntTy.i32 48)))
  (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 52))))))
def b64cRet4 : Stmt := .ret (some (.cast IntTy.i8 (.const (.int IntTy.i32 43))))
def b64cRet5 : Stmt := .ret (some (.cast IntTy.i8 (.const (.int IntTy.i32 47))))

theorem b64_char_body_eq :
    Gen.tg3__b64_char.body =
      .seq (.ite b64cCond1 b64cRet1 .skip)
        (.seq (.ite b64cCond2 b64cRet2 .skip)
          (.seq (.ite b64cCond3 b64cRet3 .skip)
            (.seq (.ite b64cCond4 b64cRet4 .skip) b64cRet5))) := rfl

theorem b64CharToNat (v : Nat) (hv : v < 64) :
    (b64Char v).toNat =
      (if v < 26 then (65 + v)%256
       else if v < 52 then (97 + (v - 26))%256
       else if v < 62 then (48 + (v - 52))%256
       else if v = 62 then 43 else 47) := by
  have : ∀ w : Fin 64,
      (b64Char w.val).toNat =
        (if w.val < 26 then (65 + w.val)%256
         else if w.val < 52 then (97 + (w.val - 26))%256
         else if w.val < 62 then (48 + (w.val - 52))%256
         else if w.val = 62 then 43 else 47) := by decide
  exact this ⟨v, hv⟩

theorem evB64cCond1 (loc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : loc 0 = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64cCond1 (boolVal (v < 26)) :=
  EvE.bin (EvE.var h0) (EvE.const _) (evalBinLtU32 v 26 hv (by decide))

theorem evB64cCond2 (loc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : loc 0 = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64cCond2 (boolVal (v < 52)) :=
  EvE.bin (EvE.var h0) (EvE.const _) (evalBinLtU32 v 52 hv (by decide))

theorem evB64cCond3 (loc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : loc 0 = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64cCond3 (boolVal (v < 62)) :=
  EvE.bin (EvE.var h0) (EvE.const _) (evalBinLtU32 v 62 hv (by decide))

theorem evB64cCond4 (loc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : loc 0 = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64cCond4 (boolVal (v = 62)) :=
  EvE.bin (EvE.var h0) (EvE.const _) (evalBinEqU32 v 62 hv (by decide))

theorem b64_char_correct (loc : Locals) (m : Mem) (ro : Bool) (v : Nat)
    (h0 : loc 0 = some (.int IntTy.u32 v)) (hv : v < 64) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__b64_char.body
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
  have hv32 : v < 4294967296 := by omega
  have hret1 (h : v < 26) : ExS Gen.prog ⟨loc, m, ro⟩ b64cRet1
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
    have h65 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.u32 (.const (.int IntTy.i32 65))) (.int IntTy.u32 65) :=
      EvE.cast (EvE.const _) (evalCastU32I32Small 65 (by decide))
    have hadd : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 65))) (.var 0))
        (.int IntTy.u32 (65 + v)) :=
      EvE.bin h65 (EvE.var h0) (evalBinAddU32 65 v (by decide) hv32 (by omega))
    have hcast : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i8 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.const (.int IntTy.i32 65))) (.var 0)))
        (.int IntTy.i8 ((65 + v) % 256)) :=
      EvE.cast hadd (evalCastI8U32 (65 + v) (by omega))
    have hb : (b64Char v).toNat = (65 + v) % 256 := by
      rw [b64CharToNat v hv]; simp [h]
    rw [hb]
    exact ExS.ret hcast
  have hret2 (hge : 26 ≤ v) (h : v < 52) : ExS Gen.prog ⟨loc, m, ro⟩ b64cRet2
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
    have h97 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.u32 (.const (.int IntTy.i32 97))) (.int IntTy.u32 97) :=
      EvE.cast (EvE.const _) (evalCastU32I32Small 97 (by decide))
    have hsub : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 26)))
        (.int IntTy.u32 (v - 26)) :=
      EvE.bin (EvE.var h0) (EvE.const _) (evalBinSubU32 v 26 hv32 (by decide) (by omega))
    have hadd : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 97)))
          (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 26))))
        (.int IntTy.u32 (97 + (v - 26))) :=
      EvE.bin h97 hsub (evalBinAddU32 97 (v - 26) (by decide) (by omega) (by omega))
    have hcast : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i8 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.const (.int IntTy.i32 97)))
          (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 26)))))
        (.int IntTy.i8 ((97 + (v - 26)) % 256)) :=
      EvE.cast hadd (evalCastI8U32 _ (by omega))
    have hb : (b64Char v).toNat = (97 + (v - 26)) % 256 := by
      rw [b64CharToNat v hv]; simp [show ¬ v < 26 by omega, h]
    rw [hb]
    exact ExS.ret hcast
  have hret3 (hge : 52 ≤ v) (h : v < 62) : ExS Gen.prog ⟨loc, m, ro⟩ b64cRet3
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
    have h48 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.u32 (.const (.int IntTy.i32 48))) (.int IntTy.u32 48) :=
      EvE.cast (EvE.const _) (evalCastU32I32Small 48 (by decide))
    have hsub : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 52)))
        (.int IntTy.u32 (v - 52)) :=
      EvE.bin (EvE.var h0) (EvE.const _) (evalBinSubU32 v 52 hv32 (by decide) (by omega))
    have hadd : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 48)))
          (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 52))))
        (.int IntTy.u32 (48 + (v - 52))) :=
      EvE.bin h48 hsub (evalBinAddU32 48 (v - 52) (by decide) (by omega) (by omega))
    have hcast : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i8 (.bin .add (some IntTy.u32)
          (.cast IntTy.u32 (.const (.int IntTy.i32 48)))
          (.bin .sub (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 52)))))
        (.int IntTy.i8 ((48 + (v - 52)) % 256)) :=
      EvE.cast hadd (evalCastI8U32 _ (by omega))
    have hb : (b64Char v).toNat = (48 + (v - 52)) % 256 := by
      rw [b64CharToNat v hv]; simp [show ¬ v < 26 by omega, show ¬ v < 52 by omega, h]
    rw [hb]
    exact ExS.ret hcast
  have hret4 (heq : v = 62) : ExS Gen.prog ⟨loc, m, ro⟩ b64cRet4
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
    have hcast : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i8 (.const (.int IntTy.i32 43))) (.int IntTy.i8 43) :=
      EvE.cast (EvE.const _) (evalCastI8I32Small 43 (by decide))
    have hb : (b64Char v).toNat = 43 := by
      rw [b64CharToNat v hv]; simp [show ¬ v < 26 by omega, show ¬ v < 52 by omega,
        show ¬ v < 62 by omega, heq]
    rw [hb]
    exact ExS.ret hcast
  have hret5 (hge : 62 ≤ v) (hne : v ≠ 62) : ExS Gen.prog ⟨loc, m, ro⟩ b64cRet5
      (.ret (some (.int IntTy.i8 (b64Char v).toNat))) ⟨loc, m, ro⟩ := by
    have hcast : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i8 (.const (.int IntTy.i32 47))) (.int IntTy.i8 47) :=
      EvE.cast (EvE.const _) (evalCastI8I32Small 47 (by decide))
    have hb : (b64Char v).toNat = 47 := by
      rw [b64CharToNat v hv]; simp [show ¬ v < 26 by omega, show ¬ v < 52 by omega,
        show ¬ v < 62 by omega, hne]
    rw [hb]
    exact ExS.ret hcast
  rw [b64_char_body_eq]
  by_cases c1 : v < 26
  · have hc := evB64cCond1 loc m ro v h0 hv32
    simp only [c1, decide_true] at hc
    exact ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true) (hret1 c1))
  · have hc := evB64cCond1 loc m ro v h0 hv32
    simp only [c1, decide_false] at hc
    apply ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip)
    by_cases c2 : v < 52
    · have hc2 := evB64cCond2 loc m ro v h0 hv32
      simp only [c2, decide_true] at hc2
      exact ExS.seq_ret (ExS.ite (bc := true) hc2 (truthy_boolVal true) (hret2 (by omega) c2))
    · have hc2 := evB64cCond2 loc m ro v h0 hv32
      simp only [c2, decide_false] at hc2
      apply ExS.seq (ExS.ite (bc := false) hc2 (truthy_boolVal false) ExS.skip)
      by_cases c3 : v < 62
      · have hc3 := evB64cCond3 loc m ro v h0 hv32
        simp only [c3, decide_true] at hc3
        exact ExS.seq_ret (ExS.ite (bc := true) hc3 (truthy_boolVal true) (hret3 (by omega) c3))
      · have hc3 := evB64cCond3 loc m ro v h0 hv32
        simp only [c3, decide_false] at hc3
        apply ExS.seq (ExS.ite (bc := false) hc3 (truthy_boolVal false) ExS.skip)
        by_cases c4 : v = 62
        · have hc4 := evB64cCond4 loc m ro v h0 hv32
          simp only [c4, decide_true] at hc4
          exact ExS.seq_ret (ExS.ite (bc := true) hc4 (truthy_boolVal true) (hret4 c4))
        · have hc4 := evB64cCond4 loc m ro v h0 hv32
          simp only [c4, decide_false] at hc4
          exact ExS.seq (ExS.ite (bc := false) hc4 (truthy_boolVal false) ExS.skip) (hret5 (by omega) c4)

/-! ## `tg3__b64_encode` body shape -/

def encLt (e : Expr) : Expr := .bin .lt (some IntTy.u64) e (.var 1)
def encPlusI (k : Nat) : Expr :=
  .bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.u32 k)))
def encPlusJ (k : Nat) : Expr :=
  .bin .add (some IntTy.u64) (.var 6) (.cast IntTy.u64 (.const (.int IntTy.u32 k)))
def encLoadAt (off : Expr) : Expr :=
  .cast IntTy.u32 (.load (.int IntTy.u8) (.index (.var 0) off 1))

def encCond : Expr := encLt (.var 5)
def encLoadA : Expr := encLoadAt (.var 5)
def encLoadB : Expr :=
  .cond (encLt (encPlusI 1)) (encLoadAt (encPlusI 1)) (.const (.int IntTy.u32 0))
def encLoadC : Expr :=
  .cond (encLt (encPlusI 2)) (encLoadAt (encPlusI 2)) (.const (.int IntTy.u32 0))
def encShl (e : Expr) (k : Nat) : Expr :=
  .bin .shl (some IntTy.u32) e (.const (.int IntTy.u32 k))
def encTripleExpr : Expr :=
  .bin .bor (some IntTy.u32)
    (.bin .bor (some IntTy.u32) (encShl (.var 7) 16) (encShl (.var 8) 8)) (.var 9)
def encShift (k : Nat) : Expr :=
  .bin .shr (some IntTy.u32) (.var 10) (.const (.int IntTy.u32 k))
def encCharExpr (k : Nat) : Expr :=
  .bin .band (some IntTy.u32) (encShift k) (.const (.int IntTy.u32 63))
def encChar3Expr : Expr :=
  .bin .band (some IntTy.u32) (.var 10) (.const (.int IntTy.u32 63))
def encCall (e : Expr) : Expr := .call 250 [e]
def encStoreAt (k : Nat) (e : Expr) : Stmt :=
  .store (.int IntTy.i8) (.index (.var 4) (encPlusJ k) 1) e

def encSetA : Stmt := .set 7 encLoadA
def encSetB : Stmt := .set 8 encLoadB
def encSetC : Stmt := .set 9 encLoadC
def encSetTriple : Stmt := .set 10 encTripleExpr
def encStore0 : Stmt := encStoreAt 0 (encCall (encCharExpr 18))
def encStore1 : Stmt := encStoreAt 1 (encCall (encCharExpr 12))
def encVal2 : Expr :=
  .cast IntTy.i8 (.cond (encLt (encPlusI 1))
    (.cast IntTy.i32 (encCall (encCharExpr 6))) (.const (.int IntTy.i32 61)))
def encVal3 : Expr :=
  .cast IntTy.i8 (.cond (encLt (encPlusI 2))
    (.cast IntTy.i32 (encCall encChar3Expr)) (.const (.int IntTy.i32 61)))
def encStore2 : Stmt := encStoreAt 2 encVal2
def encStore3 : Stmt := encStoreAt 3 encVal3
def encIncJ : Stmt :=
  .set 6 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 6))
    (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 4))))))
def encBody : Stmt :=
  .seq encSetA (.seq encSetB (.seq encSetC (.seq encSetTriple
    (.seq encStore0 (.seq encStore1 (.seq encStore2 (.seq encStore3 encIncJ)))))))
def encStep : Stmt :=
  .set 5 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
    (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 3))))))
def encLoopStmt : Stmt := .loop (.ite encCond encBody .brk) encStep

theorem enc_loop_eq : Gen.tg3__b64_encode_loop0 = encLoopStmt := rfl

def encodedLengthExpr (i : Nat) : Expr :=
  .bin .mul (some IntTy.u64)
    (.bin .div (some IntTy.u64)
      (.bin .add (some IntTy.u64) (.var i) (.cast IntTy.u64 (.const (.int IntTy.u32 2))))
      (.cast IntTy.u64 (.const (.int IntTy.u32 3))))
    (.cast IntTy.u64 (.const (.int IntTy.u32 4)))
def encEncLenExpr := encodedLengthExpr 1
def encAllocSize : Expr :=
  .bin .add (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.u32 1)))
def encSetEncLen : Stmt := .set 3 encEncLenExpr
def encSetJ0 : Stmt := .set 6 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def encAlloc : Stmt := .alloc (some 4) encAllocSize
def encOutTest : Expr := .un .lnot IntTy.i32 (.var 4)
def encRetNull : Stmt := .ret (some (.const .null))
def encSetI0 : Stmt := .set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def encNulStore : Stmt :=
  .store (.int IntTy.i8) (.index (.var 4) (.var 6) 1)
    (.cast IntTy.i8 (.const (.int IntTy.i32 0)))
def encOutLenIte : Stmt :=
  .ite (.var 2) (.store (.int IntTy.u64) (.var 2) (.var 3)) .skip
def encRetOut : Stmt := .ret (some (.var 4))
def encFullBody : Stmt :=
  .seq encSetEncLen (.seq encSetJ0 (.seq encAlloc
    (.seq (.ite encOutTest encRetNull .skip)
      (.seq (.seq encSetI0 encLoopStmt)
        (.seq encNulStore (.seq encOutLenIte encRetOut))))))

theorem enc_body_eq : Gen.tg3__b64_encode.body = encFullBody := rfl

/-! ## `tg3__b64_encode` helper lemmas -/

theorem evalCastU32U8Val (v : Nat) (hv : v < 256) :
    evalCast IntTy.u32 (.int IntTy.u8 v) = .ok (.int IntTy.u32 v) := by
  simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt (show v < 4294967296 by omega)]

theorem load_u8_byte (m : Mem) (b : Nat) (blk : Block) (o : Nat) (c : UInt8)
    (hm : m b = some blk) (ho : o < blk.length) (hc : blk[o]? = some c) :
    load m (.int IntTy.u8) (.ptr b o) = .ok (.int IntTy.u8 c.toNat) := by
  have hce : blk[o] = c := by
    rw [List.getElem?_eq_getElem ho] at hc
    exact Option.some.inj hc
  have hdrop : blk.drop o = c :: blk.drop (o + 1) := by
    rw [List.drop_eq_getElem_cons ho, hce]
  simp [load, readBytes, hm, Ty.size, IntTy.u8, IntTy.bytes, IntTy.width, hdrop, decodeLE,
    show o + 1 ≤ blk.length by omega]

theorem evalBinAddU64NZ (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) (hab : a + b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a + b)) := by
  rw [evalBin_add_u64_t3 a b ha hb, Nat.mod_eq_of_lt hab]

theorem evalBinShlU32U32 (a k : Nat) (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 k)
      = .ok (.int IntTy.u32 (a * 2 ^ k % 4294967296)) := by
  have hti : IntTy.toInt IntTy.u32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.u32, IntTy.modulus]
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hti, Nat.mod_eq_of_lt ha, C.guard,
    show (k : Int) < 32 from by omega]

theorem evalBinShrU32U32 (a k : Nat) (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shr (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 k)
      = .ok (.int IntTy.u32 (a / 2 ^ k)) := by
  have hti : IntTy.toInt IntTy.u32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.u32, IntTy.modulus]
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hti, Nat.mod_eq_of_lt ha, C.guard,
    show (k : Int) < 32 from by omega]

theorem evalCastI32I8Small (v : Nat) (hv : v < 128) :
    evalCast IntTy.i32 (.int IntTy.i8 v) = .ok (.int IntTy.i32 v) := by
  have hti : IntTy.toInt IntTy.i8 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
    rw [show (2 ^ (8 - 1) : Nat) = 128 by decide]
    have h : ¬ (True ∧ v ≥ 128) := by omega
    simp [h]
  rw [evalCast_i32_i8 v (by omega), hti]
  simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  have hmod : ((v : Int) % (4294967296 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  simp [hmod]

theorem b64Char_lt_128 (v : Nat) (hv : v < 64) : (b64Char v).toNat < 128 := by
  rw [b64CharToNat v hv]
  by_cases h1 : v < 26
  · simp [h1]; omega
  by_cases h2 : v < 52
  · simp [h1, h2]; omega
  by_cases h3 : v < 62
  · simp [h1, h2, h3]; omega
  by_cases h4 : v = 62
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4]

theorem toUInt8_b64Char (q : Nat) : (b64Char q).toNat.toUInt8 = b64Char q :=
  u8_ofNat_toNat (b64Char q)

theorem toUInt8_61 : (61 : Nat).toUInt8 = (0x3d : UInt8) := by decide

def b64Chunk4 : List UInt8 → List UInt8
  | [] => []
  | [a] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16), 0x3d, 0x3d]
  | [a, b] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16 + b.toNat / 16),
      b64Char (b.toNat % 16 * 4), 0x3d]
  | a :: b :: c :: _ =>
      [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16 + b.toNat / 16),
       b64Char (b.toNat % 16 * 4 + c.toNat / 64), b64Char (c.toNat % 64)]

theorem b64Encode_append : ∀ (xs ys : List UInt8),
    xs.length % 3 = 0 → b64Encode (xs ++ ys) = b64Encode xs ++ b64Encode ys
  | [], ys, _ => by simp [b64Encode]
  | [_], ys, h => by simp at h
  | [_, _], ys, h => by simp at h
  | a :: b :: c :: r, ys, h => by
      have hr : r.length % 3 = 0 := by
        simp only [List.length_cons] at h
        omega
      have ih := b64Encode_append r ys hr
      simp only [List.cons_append]
      simp only [b64Encode]
      rw [ih]
      simp [List.cons_append]

theorem b64Encode_length : ∀ bs : List UInt8,
    (b64Encode bs).length = (bs.length + 2) / 3 * 4
  | [] => by simp [b64Encode]
  | [a] => by simp [b64Encode]
  | [a, b] => by simp [b64Encode]
  | a :: b :: c :: r => by
      rw [b64Encode, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
        List.length_cons]
      rw [b64Encode_length r]
      simp only [List.length_cons]
      omega

theorem b64Chunk4_length : ∀ xs : List UInt8, xs ≠ [] → (b64Chunk4 xs).length = 4
  | [], h => by contradiction
  | [_], _ => rfl
  | [_, _], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

theorem b64Chunk4_eq_b64Encode_take3 : ∀ (rest : List UInt8),
    b64Chunk4 rest = b64Encode (rest.take 3)
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: r => by
      show [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16 + b.toNat / 16),
            b64Char (b.toNat % 16 * 4 + c.toNat / 64), b64Char (c.toNat % 64)] =
        b64Encode [a, b, c]
      rfl

theorem b64Encode_append_take3 : ∀ (pre rest : List UInt8),
    pre.length % 3 = 0 → rest ≠ [] →
    b64Encode (pre ++ rest.take 3) = b64Encode pre ++ b64Chunk4 rest
  | pre, [], hpre, h => by contradiction
  | pre, [a], hpre, _ => by
      have ht : ([a] : List UInt8).take 3 = [a] := rfl
      rw [ht, b64Encode_append pre [a] hpre]
      rfl
  | pre, [a, b], hpre, _ => by
      have ht : ([a, b] : List UInt8).take 3 = [a, b] := rfl
      rw [ht, b64Encode_append pre [a, b] hpre]
      rfl
  | pre, a :: b :: c :: r, hpre, _ => by
      have ht : (a :: b :: c :: r).take 3 = [a, b, c] := rfl
      rw [ht, b64Encode_append pre [a, b, c] hpre]
      rfl

def u8At (l : List UInt8) (i : Nat) : Nat :=
  match l[i]? with
  | some x => x.toNat
  | none => 0

theorem or_mul_pow2 (a b c : Nat) (hb : b < 2 ^ c) :
    a * 2 ^ c ||| b = a * 2 ^ c + b := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := c) (b := b) hb a
  rw [Nat.mul_comm (2 ^ c) a] at h
  exact h.symm

theorem triple_value_eq (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    ((a * 65536) ||| (b * 256)) ||| c = a * 65536 + b * 256 + c := by
  have h16 : (2 : Nat) ^ 16 = 65536 := by decide
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have hb16 : b * 256 < 2 ^ 16 := by rw [h16]; omega
  have h1 : a * 65536 ||| b * 256 = a * 65536 + b * 256 := by
    rw [← h16]
    exact or_mul_pow2 a (b * 256) 16 hb16
  have hc8 : c < 2 ^ 8 := by rw [h8]; exact hc
  have heq : a * 65536 + b * 256 = (a * 256 + b) * 256 := by omega
  have h2 : (a * 256 + b) * 256 ||| c = (a * 256 + b) * 256 + c := by
    rw [← h8]; exact or_mul_pow2 (a * 256 + b) c 8 hc8
  rw [h1, heq, h2]

theorem triple_shr18 (a b c : Nat) (hb : b < 256) (hc : c < 256) :
    (a * 65536 + b * 256 + c) / 2 ^ 18 = a / 4 := by
  rw [show (2 : Nat) ^ 18 = 262144 by decide]; omega

theorem triple_shr12 (a b c : Nat) (hb : b < 256) (hc : c < 256) :
    (a * 65536 + b * 256 + c) / 2 ^ 12 = a * 16 + b / 16 := by
  rw [show (2 : Nat) ^ 12 = 4096 by decide]; omega

theorem triple_shr6 (a b c : Nat) (hb : b < 256) (hc : c < 256) :
    (a * 65536 + b * 256 + c) / 2 ^ 6 = (a * 256 + b) * 4 + c / 64 := by
  rw [show (2 : Nat) ^ 6 = 64 by decide]; omega

theorem triple_mod64_shift18 (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    ((a * 65536 + b * 256 + c) / 2 ^ 18) % 64 = a / 4 := by
  rw [triple_shr18 a b c hb hc]
  exact Nat.mod_eq_of_lt (by omega)

theorem triple_mod64_shift12 (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    ((a * 65536 + b * 256 + c) / 2 ^ 12) % 64 = a % 4 * 16 + b / 16 := by
  rw [triple_shr12 a b c hb hc]; omega

theorem triple_mod64_shift6 (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    ((a * 65536 + b * 256 + c) / 2 ^ 6) % 64 = b % 16 * 4 + c / 64 := by
  rw [triple_shr6 a b c hb hc]; omega

theorem triple_mod64 (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    (a * 65536 + b * 256 + c) % 64 = c % 64 := by omega

theorem encChunk4_spec (rest : List UInt8) (hrest : rest ≠ []) :
    let a := u8At rest 0
    let b := u8At rest 1
    let c := u8At rest 2
    let t := a * 65536 + b * 256 + c
    [b64Char (t / 2 ^ 18 % 64),
     b64Char (t / 2 ^ 12 % 64),
     (if 1 < rest.length then b64Char (t / 2 ^ 6 % 64) else 0x3d),
     (if 2 < rest.length then b64Char (t % 64) else 0x3d)] = b64Chunk4 rest := by
  intro a b c t
  cases rest with
  | nil => contradiction
  | cons x0 rest =>
    cases rest with
    | nil =>
      have ha : a = x0.toNat := rfl
      have hb : b = 0 := rfl
      have hc : c = 0 := rfl
      have hcond1 : ¬ 1 < ([x0] : List UInt8).length := by simp
      have hcond2 : ¬ 2 < ([x0] : List UInt8).length := by simp
      simp only [hcond1, hcond2, ite_false]
      show [b64Char (t / 2 ^ 18 % 64), b64Char (t / 2 ^ 12 % 64), 0x3d, 0x3d] =
        [b64Char (x0.toNat / 4), b64Char (x0.toNat % 4 * 16), 0x3d, 0x3d]
      have hx0 : x0.toNat < 256 := UInt8.toNat_lt x0
      have ht : t = x0.toNat * 65536 + 0 * 256 + 0 := by simp [t, ha, hb, hc]
      have h1 := triple_mod64_shift18 x0.toNat 0 0 (by omega) (by decide) (by decide)
      have h2 := triple_mod64_shift12 x0.toNat 0 0 (by omega) (by decide) (by decide)
      rw [ht]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_div] at h1 h2 ⊢
      rw [h1, h2]
    | cons x1 rest =>
      cases rest with
      | nil =>
        have ha : a = x0.toNat := rfl
        have hb : b = x1.toNat := rfl
        have hc : c = 0 := rfl
        have hcond1 : 1 < ([x0, x1] : List UInt8).length := by simp
        have hcond2 : ¬ 2 < ([x0, x1] : List UInt8).length := by simp
        simp only [hcond1, hcond2, ite_true, ite_false]
        show [b64Char (t / 2 ^ 18 % 64), b64Char (t / 2 ^ 12 % 64),
              b64Char (t / 2 ^ 6 % 64), 0x3d] =
          [b64Char (x0.toNat / 4), b64Char (x0.toNat % 4 * 16 + x1.toNat / 16),
           b64Char (x1.toNat % 16 * 4), 0x3d]
        have hx0 : x0.toNat < 256 := UInt8.toNat_lt x0
        have hx1 : x1.toNat < 256 := UInt8.toNat_lt x1
        have ht : t = x0.toNat * 65536 + x1.toNat * 256 + 0 := by simp [t, ha, hb, hc]
        have h1 := triple_mod64_shift18 x0.toNat x1.toNat 0 (by omega) (by omega) (by decide)
        have h2 := triple_mod64_shift12 x0.toNat x1.toNat 0 (by omega) (by omega) (by decide)
        have h3 := triple_mod64_shift6 x0.toNat x1.toNat 0 (by omega) (by omega) (by decide)
        rw [ht]
        simp only [Nat.add_zero, Nat.zero_div] at h1 h2 h3 ⊢
        rw [h1, h2, h3]
      | cons x2 rest =>
        have ha : a = x0.toNat := rfl
        have hb : b = x1.toNat := rfl
        have hc : c = x2.toNat := rfl
        have hcond1 : 1 < (x0 :: x1 :: x2 :: rest).length := by simp
        have hcond2 : 2 < (x0 :: x1 :: x2 :: rest).length := by simp
        simp only [hcond1, hcond2, ite_true]
        show [b64Char (t / 2 ^ 18 % 64), b64Char (t / 2 ^ 12 % 64),
              b64Char (t / 2 ^ 6 % 64), b64Char (t % 64)] =
          [b64Char (x0.toNat / 4), b64Char (x0.toNat % 4 * 16 + x1.toNat / 16),
           b64Char (x1.toNat % 16 * 4 + x2.toNat / 64), b64Char (x2.toNat % 64)]
        have hx0 : x0.toNat < 256 := UInt8.toNat_lt x0
        have hx1 : x1.toNat < 256 := UInt8.toNat_lt x1
        have hx2 : x2.toNat < 256 := UInt8.toNat_lt x2
        have ht : t = x0.toNat * 65536 + x1.toNat * 256 + x2.toNat := by
          simp [t, ha, hb, hc]
        have h1 := triple_mod64_shift18 x0.toNat x1.toNat x2.toNat (by omega) (by omega) (by omega)
        have h2 := triple_mod64_shift12 x0.toNat x1.toNat x2.toNat (by omega) (by omega) (by omega)
        have h3 := triple_mod64_shift6 x0.toNat x1.toNat x2.toNat (by omega) (by omega) (by omega)
        have h4 := triple_mod64 x0.toNat x1.toNat x2.toNat (by omega) (by omega) (by omega)
        rw [ht, h1, h2, h3, h4]

theorem splice_prefix_replicate (pre chunk : List UInt8) (r : Nat) :
    splice (pre ++ List.replicate r (0 : UInt8)) pre.length chunk
      = pre ++ chunk ++ List.replicate (r - chunk.length) (0 : UInt8) := by
  unfold splice
  have ht : List.take pre.length (pre ++ List.replicate r (0 : UInt8)) = pre :=
    List.take_left' (by simp)
  have hd0 : List.drop (pre.length + chunk.length)
      (pre ++ List.replicate r (0 : UInt8)) =
      List.drop chunk.length (List.drop pre.length (pre ++ List.replicate r (0 : UInt8))) :=
    (List.drop_drop (i := chunk.length) (j := pre.length)
      (l := pre ++ List.replicate r (0 : UInt8))).symm
  have hd : List.drop (pre.length + chunk.length)
      (pre ++ List.replicate r (0 : UInt8)) = List.drop chunk.length (List.replicate r (0 : UInt8)) := by
    rw [hd0, List.drop_left' (by simp)]
  rw [ht, hd, List.drop_replicate]

/-! ## Division and splice helpers for the encoder loop -/

theorem q_lt (n k : Nat) (h : k < (n + 2) / 3) : 3 * k < n := by omega
theorem q_ge (n : Nat) : n ≤ 3 * ((n + 2) / 3) := by omega
theorem take3_mul (n k : Nat) (h : 3 * k ≤ n) : (3 * k + 2) / 3 = k := by omega

theorem b64Encode_take_mul3 (input : List UInt8) (n k : Nat)
    (hlen : input.length = n) (hk : 3 * k ≤ n) :
    (b64Encode (List.take (3 * k) input)).length = 4 * k := by
  rw [b64Encode_length]
  have ht : (List.take (3 * k) input).length = 3 * k := by
    simp only [List.length_take, hlen]
    omega
  rw [ht, take3_mul n k hk]
  omega

theorem splice_four (blk : Block) (j : Nat) (b0 b1 b2 b3 : UInt8)
    (h : j + 4 ≤ blk.length) :
    splice (splice (splice (splice blk j [b0]) (j + 1) [b1]) (j + 2) [b2]) (j + 3) [b3]
      = splice blk j [b0, b1, b2, b3] := by
  have h0 : j + [b0].length ≤ blk.length := by simp; omega
  have hl0 : (splice blk j [b0]).length = blk.length := splice_length blk j [b0] h0
  have h1 : (j + 1) + [b1].length ≤ (splice blk j [b0]).length := by simp; omega
  have S1 : splice (splice blk j [b0]) (j + 1) [b1]
      = splice blk j ([b0] ++ [b1]) := by
    have := splice_append blk j [b0] [b1] (by simp; omega)
    have hone : j + [b0].length = j + 1 := by simp
    rw [hone] at this
    exact this
  have hl1 : (splice (splice blk j [b0]) (j + 1) [b1]).length = blk.length := by
    rw [S1, splice_length _ _ _ (by simp; omega)]
  have S2 : splice (splice (splice blk j [b0]) (j + 1) [b1]) (j + 2) [b2]
      = splice blk j ([b0] ++ [b1] ++ [b2]) := by
    rw [S1]
    have hx : j + ([b0] ++ [b1]).length = j + 2 := by simp
    rw [← hx]
    have := splice_append blk j ([b0] ++ [b1]) [b2] (by simp; omega)
    exact this
  rw [S2]
  have hl2 : (splice blk j ([b0] ++ [b1] ++ [b2])).length = blk.length :=
    splice_length _ _ _ (by simp; omega)
  have S3 : splice (splice blk j ([b0] ++ [b1] ++ [b2])) (j + 3) [b3]
      = splice blk j (([b0] ++ [b1] ++ [b2]) ++ [b3]) := by
    have hx : j + ([b0] ++ [b1] ++ [b2]).length = j + 3 := by simp
    rw [← hx]
    exact splice_append blk j ([b0] ++ [b1] ++ [b2]) [b3] (by simp; omega)
  rw [S3]
  congr 1

theorem splice_prefix_replicate_4 (pre : List UInt8) (r : Nat) (chunk : List UInt8)
    (hc : chunk.length = 4) :
    splice (pre ++ List.replicate r 0) pre.length chunk
      = pre ++ chunk ++ List.replicate (r - 4) 0 := by
  rw [splice_prefix_replicate, hc]


/-! ## `tg3__b64_encode` expression evaluators -/

theorem u8At_of_lt (l : List UInt8) (i : Nat) (hi : i < l.length) :
    u8At l i = l[i].toNat := by
  unfold u8At
  rw [List.getElem?_eq_getElem hi]

theorem u8At_of_ge (l : List UInt8) (i : Nat) (hi : l.length ≤ i) :
    u8At l i = 0 := by
  unfold u8At
  rw [List.getElem?_eq_none hi]

theorem u8At_drop (l : List UInt8) (i k : Nat) :
    u8At (l.drop i) k = u8At l (i + k) := by
  unfold u8At
  rw [List.getElem?_drop]

theorem u8At_lt (l : List UInt8) (i : Nat) : u8At l i < 256 := by
  unfold u8At
  split
  · rename_i x _
    exact UInt8.toNat_lt x
  · decide

theorem evEncLt (loc : Locals) (m : Mem) (ro : Bool) (x n : Nat) (e : Expr)
    (he : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.u64 x))
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (hx : x < 18446744073709551616) (hn : n < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encLt e) (boolVal (x < n)) :=
  EvE.bin he (EvE.var h1) (evalBin_lt_u64 x n hx hn)

theorem evEncPlusI (loc : Locals) (m : Mem) (ro : Bool) (i k : Nat)
    (h5 : loc 5 = some (.int IntTy.u64 i))
    (hi : i < 18446744073709551616) (hk : k < 4294967296)
    (hik : i + k < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encPlusI k) (.int IntTy.u64 (i + k)) := by
  have hk64 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 k))) (.int IntTy.u64 k) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt k hk)
  exact EvE.bin (EvE.var h5) hk64 (evalBinAddU64NZ i k hi (by omega) hik)

theorem evEncPlusJ (loc : Locals) (m : Mem) (ro : Bool) (j k : Nat)
    (h6 : loc 6 = some (.int IntTy.u64 j))
    (hj : j < 18446744073709551616) (hk : k < 4294967296)
    (hjk : j + k < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encPlusJ k) (.int IntTy.u64 (j + k)) := by
  have hk64 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 k))) (.int IntTy.u64 k) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt k hk)
  exact EvE.bin (EvE.var h6) hk64 (evalBinAddU64NZ j k hj (by omega) hjk)

theorem evEncLoadAt (loc : Locals) (m : Mem) (ro : Bool)
    (ib io n x : Nat) (E : Expr) (inblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib io))
    (hE : EvE Gen.prog ⟨loc, m, ro⟩ E (.int IntTy.u64 x))
    (hm : m ib = some inblk)
    (hio : io + n ≤ inblk.length)
    (hslice : List.take n (List.drop io inblk) = input)
    (hx : x < n) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encLoadAt E) (.int IntTy.u32 (u8At input x)) := by
  have hlen : input.length = n := by
    rw [← hslice]
    simp only [List.length_take, List.length_drop]
    omega
  have hx' : x < input.length := by omega
  have hix : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.var 0) E 1) (.ptr ib (io + x)) := by
    refine EvE.index (EvE.var h0) hE ?_
    simp [IntTy.u64, ptrAddN, hm, Nat.mul_one, show io + x ≤ inblk.length by omega]
  have hbyte : inblk[io + x]? = some input[x] := by
    rw [getElem?_take_drop_slice hslice hx, List.getElem?_eq_getElem hx']
  have hld : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.u8) (.index (.var 0) E 1))
      (.int IntTy.u8 input[x].toNat) :=
    EvE.load hix (load_u8_byte m ib inblk (io + x) input[x] hm (by omega) hbyte)
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.load (Ty.int IntTy.u8) (.index (.var 0) E 1)))
      (.int IntTy.u32 input[x].toNat) :=
    EvE.cast hld (evalCastU32U8Val input[x].toNat (UInt8.toNat_lt _))
  simpa [encLoadAt, u8At_of_lt input x hx'] using hcast

def encLoadOff (k : Nat) : Expr :=
  .cond (encLt (encPlusI k)) (encLoadAt (encPlusI k)) (.const (.int IntTy.u32 0))

theorem encLoadB_eq : encLoadB = encLoadOff 1 := rfl
theorem encLoadC_eq : encLoadC = encLoadOff 2 := rfl

theorem evEncLoadOff (loc : Locals) (m : Mem) (ro : Bool)
    (ib io n i k : Nat) (inblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib io))
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h5 : loc 5 = some (.int IntTy.u64 i))
    (hm_in : m ib = some inblk)
    (hio : io + n ≤ inblk.length)
    (hslice : List.take n (List.drop io inblk) = input)
    (hi : i < n) (hn : n + 3 < 18446744073709551616) (hk : k ≤ 2) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encLoadOff k) (.int IntTy.u32 (u8At input (i + k))) := by
  have hlen : input.length = n := by
    rw [← hslice]
    simp only [List.length_take, List.length_drop]
    omega
  have hik : i + k < 18446744073709551616 := by omega
  have hk32 : k < 4294967296 := by omega
  have hplus : EvE Gen.prog ⟨loc, m, ro⟩ (encPlusI k) (.int IntTy.u64 (i + k)) :=
    evEncPlusI loc m ro i k h5 (by omega) (by omega) hik
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI k))
      (boolVal (decide (i + k < n))) :=
    evEncLt loc m ro (i + k) n (encPlusI k) hplus h1 hik (by omega)
  by_cases hlt : i + k < n
  · have hcond' : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI k))
        (boolVal true) := by simpa [hlt] using hcond
    have hload := evEncLoadAt loc m ro ib io n (i + k) (encPlusI k) inblk input
      h0 hplus hm_in hio hslice hlt
    exact EvE.cond hcond' (truthy_boolVal true) hload
  · have hcond' : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI k))
        (boolVal false) := by
      have : decide (i + k < n) = false := decide_eq_false hlt
      simpa [this] using hcond
    have hzero : u8At input (i + k) = 0 := u8At_of_ge input (i + k) (by omega)
    have hc : EvE Gen.prog ⟨loc, m, ro⟩ (.const (.int IntTy.u32 0))
        (.int IntTy.u32 (u8At input (i + k))) := by
      rw [hzero]; exact EvE.const _
    refine EvE.cond hcond' (truthy_boolVal false) ?_
    simpa using hc

theorem evEncShlConst (loc : Locals) (m : Mem) (ro : Bool) (a k : Nat)
    (h : loc 7 = some (.int IntTy.u32 a)) (ha : a < 4294967296)
    (hk : k < 32) (hprod : a * 2 ^ k < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encShl (.var 7) k) (.int IntTy.u32 (a * 2 ^ k)) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [evalBinShlU32U32 a k ha hk, Nat.mod_eq_of_lt hprod]

theorem evEncShl8 (loc : Locals) (m : Mem) (ro : Bool) (b : Nat)
    (h : loc 8 = some (.int IntTy.u32 b)) (hb : b < 4294967296)
    (hprod : b * 256 < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encShl (.var 8) 8) (.int IntTy.u32 (b * 256)) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [evalBinShlU32U32 b 8 hb (by decide), Nat.mod_eq_of_lt hprod]

theorem evEncTripleExpr (loc : Locals) (m : Mem) (ro : Bool) (a b c : Nat)
    (h7 : loc 7 = some (.int IntTy.u32 a))
    (h8 : loc 8 = some (.int IntTy.u32 b))
    (h9 : loc 9 = some (.int IntTy.u32 c))
    (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    EvE Gen.prog ⟨loc, m, ro⟩ encTripleExpr
      (.int IntTy.u32 (a * 65536 + b * 256 + c)) := by
  have ha16 : EvE Gen.prog ⟨loc, m, ro⟩ (encShl (.var 7) 16) (.int IntTy.u32 (a * 65536)) := by
    have hprod : a * 2 ^ 16 < 4294967296 := by
      rw [show (2 : Nat) ^ 16 = 65536 by decide]; omega
    have he := evEncShlConst loc m ro a 16 h7 (by omega) (by decide) hprod
    simpa [show (2 : Nat) ^ 16 = 65536 by decide] using he
  have hb8 : EvE Gen.prog ⟨loc, m, ro⟩ (encShl (.var 8) 8) (.int IntTy.u32 (b * 256)) :=
    evEncShl8 loc m ro b h8 (by omega) (by omega)
  have hbor1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .bor (some IntTy.u32) (encShl (.var 7) 16) (encShl (.var 8) 8))
      (.int IntTy.u32 ((a * 65536) ||| (b * 256))) :=
    EvE.bin ha16 hb8 (evalBin_bor_u32 (a * 65536) (b * 256) (by omega) (by omega))
  have hval : (a * 65536) ||| (b * 256) = a * 65536 + b * 256 := by
    rw [show (65536 : Nat) = 2 ^ 16 by decide, or_mul_pow2 a (b * 256) 16 (by omega)]
  have hbor2 : EvE Gen.prog ⟨loc, m, ro⟩ encTripleExpr
      (.int IntTy.u32 (a * 65536 + b * 256 + c)) := by
    refine EvE.bin hbor1 (EvE.var h9) ?_
    rw [evalBin_bor_u32 ((a * 65536) ||| (b * 256)) c (by omega) (by omega)]
    rw [triple_value_eq a b c (by omega) (by omega) (by omega)]
  exact hbor2

theorem band63_eq (x : Nat) : x &&& 63 = x % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem evEncCharExpr (loc : Locals) (m : Mem) (ro : Bool) (t k : Nat)
    (h10 : loc 10 = some (.int IntTy.u32 t))
    (ht : t < 4294967296) (hk : k < 32) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encCharExpr k) (.int IntTy.u32 (t / 2 ^ k % 64)) := by
  have hs : EvE Gen.prog ⟨loc, m, ro⟩ (encShift k) (.int IntTy.u32 (t / 2 ^ k)) :=
    EvE.bin (EvE.var h10) (EvE.const _) (evalBinShrU32U32 t k ht hk)
  refine EvE.bin hs (EvE.const _) ?_
  rw [evalBin_band_u32 (t / 2 ^ k) 63, band63_eq]

theorem evEncChar3Expr (loc : Locals) (m : Mem) (ro : Bool) (t : Nat)
    (h10 : loc 10 = some (.int IntTy.u32 t)) :
    EvE Gen.prog ⟨loc, m, ro⟩ encChar3Expr (.int IntTy.u32 (t % 64)) := by
  refine EvE.bin (EvE.var h10) (EvE.const _) ?_
  rw [evalBin_band_u32 t 63, band63_eq]

theorem evEncCall250 (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (q : Nat)
    (he : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.u32 q)) (hq : q < 64) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encCall e) (.int IntTy.i8 (b64Char q).toNat) := by
  let vs : List Val := [.int IntTy.u32 q]
  have h0 : frameLocals Gen.tg3__b64_char.params vs 0 =
      some (.int IntTy.u32 q) := rfl
  have hbody := b64_char_correct
    (frameLocals Gen.tg3__b64_char.params vs) m true q h0 hq
  exact EvE.call (f := 250) (args := [e]) (vs := vs)
    (fn := Gen.tg3__b64_char)
    (s' := ⟨frameLocals Gen.tg3__b64_char.params vs, m, true⟩)
    (EvArgs.cons he EvArgs.nil) rfl rfl hbody

theorem evalCastU32I8Val (v : Nat) (hv : v < 128) :
    evalCast IntTy.u32 (.int IntTy.i8 v) = .ok (.int IntTy.u32 v) := by
  have hti : IntTy.toInt IntTy.i8 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
    rw [show (2 ^ (8 - 1) : Nat) = 128 by decide]
    have h : ¬ (True ∧ v ≥ 128) := by omega
    simp [h]
  have h1 : IntTy.i8.signed = true := rfl
  simp [evalCast, IntTy.i32, h1, IntTy.wrap, IntTy.u32, IntTy.modulus, hti,
    show (v : Int) % 4294967296 = (v : Int) from by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]]

theorem evalCastI8I32Val (v : Nat) (hv : v < 128) :
    evalCast IntTy.i8 (.int IntTy.i32 v) = .ok (.int IntTy.i8 v) :=
  evalCastI8I32Small v hv


theorem evEncAddU64Const (loc : Locals) (m : Mem) (ro : Bool) (id v k : Nat)
    (h : loc id = some (.int IntTy.u64 v))
    (hv : v < 18446744073709551616) (hk : k < 4294967296)
    (hvk : v + k < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var id))
        (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 k))))))
      (.int IntTy.u64 (v + k)) := by
  have hk64 : k < 18446744073709551616 := by omega
  have hconst32 : EvE Gen.prog ⟨loc, m, ro⟩ (.const (.int IntTy.u32 k))
      (.int IntTy.u32 k) := EvE.const _
  have hcast1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 k))) (.int IntTy.u64 k) :=
    EvE.cast hconst32 (evalCast_u64_u32_lt k hk)
  have hcast2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 k))))
      (.int IntTy.u64 k) :=
    EvE.cast hcast1 (evalCast_u64_u64_lt k hk64)
  have hcastv : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 (.var id))
      (.int IntTy.u64 v) :=
    EvE.cast (EvE.var h) (evalCast_u64_u64_lt v hv)
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var id))
        (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 k)))))
      (.int IntTy.u64 (v + k)) :=
    EvE.bin hcastv hcast2 (evalBinAddU64NZ v k hv (by omega) hvk)
  exact EvE.cast hadd (evalCast_u64_u64_lt (v + k) hvk)


/-! ## `tg3__b64_encode` byte-store and body lemmas -/

theorem exs_enc_store (loc : Locals) (m : Mem) (ob j k byte : Nat) (blk : Block) (e : Expr)
    (h4 : loc 4 = some (.ptr ob 0))
    (h6 : loc 6 = some (.int IntTy.u64 j))
    (hm : m ob = some blk)
    (hk : k < 4) (hjk : j + k < blk.length)
    (hj : j + 4 < 18446744073709551616)
    (hbyte : byte < 256)
    (he : EvE Gen.prog ⟨loc, m, false⟩ e (.int IntTy.i8 byte)) :
    ExS Gen.prog ⟨loc, m, false⟩ (encStoreAt k e) .normal
      ⟨loc, m.upd ob (splice blk (j + k) [byte.toUInt8]), false⟩ := by
  have hk32 : k < 4294967296 := by omega
  have hplus := evEncPlusJ loc m false j k h6 (by omega) hk32 (by omega)
  have hidx : EvE Gen.prog ⟨loc, m, false⟩
      (.index (.var 4) (encPlusJ k) 1) (.ptr ob (j + k)) := by
    refine EvE.index (EvE.var h4) hplus ?_
    simp [IntTy.u64, ptrAddN, hm, Nat.mul_one, show j + k ≤ blk.length by omega]
  have hst := store_i8_byte m ob (j + k) blk hm byte (by omega) hbyte
  exact ExS.store hidx he rfl hst

theorem evEncCallCharI8 (loc : Locals) (m : Mem) (ro : Bool) (t k : Nat)
    (h10 : loc 10 = some (.int IntTy.u32 t))
    (ht : t < 4294967296) (hk : k < 32) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encCall (encCharExpr k))
      (.int IntTy.i8 (b64Char (t / 2 ^ k % 64)).toNat) := by
  have hq : t / 2 ^ k % 64 < 64 := Nat.mod_lt _ (by decide)
  exact evEncCall250 loc m ro (encCharExpr k) _ (evEncCharExpr loc m ro t k h10 ht hk) hq

theorem evEncCallChar3I8 (loc : Locals) (m : Mem) (ro : Bool) (t : Nat)
    (h10 : loc 10 = some (.int IntTy.u32 t)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encCall encChar3Expr)
      (.int IntTy.i8 (b64Char (t % 64)).toNat) := by
  have hq : t % 64 < 64 := Nat.mod_lt _ (by decide)
  exact evEncCall250 loc m ro encChar3Expr _ (evEncChar3Expr loc m ro t h10) hq

theorem evEncVal2 (loc : Locals) (m : Mem) (ro : Bool) (n i t : Nat)
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h5 : loc 5 = some (.int IntTy.u64 i))
    (h10 : loc 10 = some (.int IntTy.u32 t))
    (hn : n + 3 < 18446744073709551616)
    (hi : i < n) (ht : t < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ encVal2
      (.int IntTy.i8 (if i + 1 < n then (b64Char (t / 2 ^ 6 % 64)).toNat else 61)) := by
  have hi1b : i + 1 < 18446744073709551616 := by omega
  have hplus := evEncPlusI loc m ro i 1 h5 (by omega) (by decide) hi1b
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 1))
      (boolVal (decide (i + 1 < n))) :=
    evEncLt loc m ro (i + 1) n (encPlusI 1) hplus h1 hi1b (by omega)
  have hq : t / 2 ^ 6 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbyte : (b64Char (t / 2 ^ 6 % 64)).toNat < 128 := b64Char_lt_128 _ hq
  by_cases hlt : i + 1 < n
  · have hcondT : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 1)) (boolVal true) := by
      simpa [hlt] using hcond
    have hcall := evEncCallCharI8 loc m ro t 6 h10 ht (by decide)
    have hcast32 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i32 (encCall (encCharExpr 6)))
        (.int IntTy.i32 (b64Char (t / 2 ^ 6 % 64)).toNat) :=
      EvE.cast hcall (evalCastI32I8Small _ hbyte)
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (encLt (encPlusI 1))
          (.cast IntTy.i32 (encCall (encCharExpr 6)))
          (.const (.int IntTy.i32 61)))
        (.int IntTy.i32 (b64Char (t / 2 ^ 6 % 64)).toNat) :=
      EvE.cond hcondT (truthy_boolVal true) hcast32
    have houter : EvE Gen.prog ⟨loc, m, ro⟩ encVal2
        (.int IntTy.i8 (b64Char (t / 2 ^ 6 % 64)).toNat) :=
      EvE.cast hinner (evalCastI8I32Small _ hbyte)
    simpa [hlt] using houter
  · have hcondF : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 1)) (boolVal false) := by
      have : decide (i + 1 < n) = false := decide_eq_false hlt
      simpa [this] using hcond
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (encLt (encPlusI 1))
          (.cast IntTy.i32 (encCall (encCharExpr 6)))
          (.const (.int IntTy.i32 61)))
        (.int IntTy.i32 61) :=
      EvE.cond hcondF (truthy_boolVal false) (EvE.const _)
    have houter : EvE Gen.prog ⟨loc, m, ro⟩ encVal2 (.int IntTy.i8 61) :=
      EvE.cast hinner (evalCastI8I32Small 61 (by decide))
    simpa [hlt] using houter

theorem evEncVal3 (loc : Locals) (m : Mem) (ro : Bool) (n i t : Nat)
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h5 : loc 5 = some (.int IntTy.u64 i))
    (h10 : loc 10 = some (.int IntTy.u32 t))
    (hn : n + 3 < 18446744073709551616)
    (hi : i < n) (ht : t < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ encVal3
      (.int IntTy.i8 (if i + 2 < n then (b64Char (t % 64)).toNat else 61)) := by
  have hi2b : i + 2 < 18446744073709551616 := by omega
  have hplus := evEncPlusI loc m ro i 2 h5 (by omega) (by decide) hi2b
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 2))
      (boolVal (decide (i + 2 < n))) :=
    evEncLt loc m ro (i + 2) n (encPlusI 2) hplus h1 hi2b (by omega)
  have hq : t % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbyte : (b64Char (t % 64)).toNat < 128 := b64Char_lt_128 _ hq
  by_cases hlt : i + 2 < n
  · have hcondT : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 2)) (boolVal true) := by
      simpa [hlt] using hcond
    have hcall := evEncCallChar3I8 loc m ro t h10
    have hcast32 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.i32 (encCall encChar3Expr))
        (.int IntTy.i32 (b64Char (t % 64)).toNat) :=
      EvE.cast hcall (evalCastI32I8Small _ hbyte)
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (encLt (encPlusI 2))
          (.cast IntTy.i32 (encCall encChar3Expr))
          (.const (.int IntTy.i32 61)))
        (.int IntTy.i32 (b64Char (t % 64)).toNat) :=
      EvE.cond hcondT (truthy_boolVal true) hcast32
    have houter : EvE Gen.prog ⟨loc, m, ro⟩ encVal3
        (.int IntTy.i8 (b64Char (t % 64)).toNat) :=
      EvE.cast hinner (evalCastI8I32Small _ hbyte)
    simpa [hlt] using houter
  · have hcondF : EvE Gen.prog ⟨loc, m, ro⟩ (encLt (encPlusI 2)) (boolVal false) := by
      have : decide (i + 2 < n) = false := decide_eq_false hlt
      simpa [this] using hcond
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (encLt (encPlusI 2))
          (.cast IntTy.i32 (encCall encChar3Expr))
          (.const (.int IntTy.i32 61)))
        (.int IntTy.i32 61) :=
      EvE.cond hcondF (truthy_boolVal false) (EvE.const _)
    have houter : EvE Gen.prog ⟨loc, m, ro⟩ encVal3 (.int IntTy.i8 61) :=
      EvE.cast hinner (evalCastI8I32Small 61 (by decide))
    simpa [hlt] using houter


theorem enc_body_exs
    (loc : Locals) (m : Mem) (ib io ob n k : Nat)
    (inblk outblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib io))
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h4 : loc 4 = some (.ptr ob 0))
    (h5 : loc 5 = some (.int IntTy.u64 (3 * k)))
    (h6 : loc 6 = some (.int IntTy.u64 (4 * k)))
    (hm_in : m ib = some inblk) (hm_out : m ob = some outblk)
    (hdisj : ib ≠ ob)
    (hin_bound : io + n ≤ inblk.length)
    (hin_take : List.take n (List.drop io inblk) = input)
    (hlen : input.length = n)
    (hk : k < (n + 2) / 3)
    (hn : n < 4611686018427387904)
    (hout : outblk = b64Encode (List.take (3 * k) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * k) 0) :
    ∃ loc',
      ExS Gen.prog ⟨loc, m, false⟩ encBody .normal
        ⟨loc', m.upd ob (b64Encode (List.take (3 * (k + 1)) input)
          ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * (k + 1)) 0), false⟩ ∧
      loc' 0 = some (.ptr ib io) ∧
      loc' 1 = some (.int IntTy.u64 n) ∧
      loc' 2 = loc 2 ∧
      loc' 3 = loc 3 ∧
      loc' 4 = some (.ptr ob 0) ∧
      loc' 5 = some (.int IntTy.u64 (3 * k)) ∧
      loc' 6 = some (.int IntTy.u64 (4 * (k + 1))) := by
  let a := u8At input (3 * k)
  let b := u8At input (3 * k + 1)
  let c := u8At input (3 * k + 2)
  let t := a * 65536 + b * 256 + c
  let rest := List.drop (3 * k) input
  let chunk := b64Chunk4 rest
  have hx : 3 * k < n := q_lt n k hk
  have ha_lt : a < 256 := u8At_lt input (3 * k)
  have hb_lt : b < 256 := u8At_lt input (3 * k + 1)
  have hc_lt : c < 256 := u8At_lt input (3 * k + 2)
  have ht_lt : t < 4294967296 := by
    dsimp [t] at *
    omega
  have hn3 : n + 3 < 18446744073709551616 := by omega
  have hkq : k + 1 ≤ (n + 2) / 3 := by omega
  have hdivle : (n + 2) / 3 ≤ n + 2 := Nat.div_le_self _ _
  have h4k_lt : 4 * (k + 1) < 18446744073709551616 := by
    have hle := Nat.mul_le_mul_left 4 hkq
    have hle2 := Nat.mul_le_mul_left 4 hdivle
    omega
  have h4k_lt' : 4 * k + 4 < 18446744073709551616 := by omega
  have hpre_len : (b64Encode (List.take (3 * k) input)).length = 4 * k :=
    b64Encode_take_mul3 input n k hlen (by omega)
  have hblen : outblk.length = (n + 2) / 3 * 4 + 1 := by
    rw [hout, List.length_append, List.length_replicate, hpre_len]
    have hrle : 4 * k ≤ (n + 2) / 3 * 4 + 1 := by
      have hle := Nat.mul_le_mul_left 4 (show k ≤ (n + 2) / 3 by omega)
      omega
    omega
  have h4bound : 4 * k + 4 ≤ outblk.length := by omega
  -- set 7 = a
  have hAev : EvE Gen.prog ⟨loc, m, false⟩ encLoadA (.int IntTy.u32 a) :=
    evEncLoadAt loc m false ib io n (3 * k) (.var 5) inblk input h0 (EvE.var h5)
      hm_in hin_bound hin_take hx
  let l7 := loc.upd 7 (.int IntTy.u32 a)
  have hsetA : ExS Gen.prog ⟨loc, m, false⟩ encSetA .normal ⟨l7, m, false⟩ :=
    ExS.set hAev
  -- set 8 = b
  have hBev : EvE Gen.prog ⟨l7, m, false⟩ encLoadB (.int IntTy.u32 b) := by
    rw [encLoadB_eq]
    exact evEncLoadOff l7 m false ib io n (3 * k) 1 inblk input
      (by simp [l7, Locals.upd, h0]) (by simp [l7, Locals.upd, h1])
      (by simp [l7, Locals.upd, h5]) hm_in hin_bound hin_take hx hn3 (by decide)
  let l8 := l7.upd 8 (.int IntTy.u32 b)
  have hsetB : ExS Gen.prog ⟨l7, m, false⟩ encSetB .normal ⟨l8, m, false⟩ :=
    ExS.set hBev
  -- set 9 = c
  have hCev : EvE Gen.prog ⟨l8, m, false⟩ encLoadC (.int IntTy.u32 c) := by
    rw [encLoadC_eq]
    exact evEncLoadOff l8 m false ib io n (3 * k) 2 inblk input
      (by simp [l8, l7, Locals.upd, h0]) (by simp [l8, l7, Locals.upd, h1])
      (by simp [l8, l7, Locals.upd, h5]) hm_in hin_bound hin_take hx hn3 (by decide)
  let l9 := l8.upd 9 (.int IntTy.u32 c)
  have hsetC : ExS Gen.prog ⟨l8, m, false⟩ encSetC .normal ⟨l9, m, false⟩ :=
    ExS.set hCev
  -- set 10 = triple
  have hl9_7 : l9 7 = some (.int IntTy.u32 a) := by simp [l9, l8, l7, Locals.upd]
  have hl9_8 : l9 8 = some (.int IntTy.u32 b) := by simp [l9, l8, l7, Locals.upd]
  have hl9_9 : l9 9 = some (.int IntTy.u32 c) := by simp [l9, l8, Locals.upd]
  have hTev : EvE Gen.prog ⟨l9, m, false⟩ encTripleExpr (.int IntTy.u32 t) :=
    evEncTripleExpr l9 m false a b c hl9_7 hl9_8 hl9_9 ha_lt hb_lt hc_lt
  let l10 := l9.upd 10 (.int IntTy.u32 t)
  have hsetT : ExS Gen.prog ⟨l9, m, false⟩ encSetTriple .normal ⟨l10, m, false⟩ :=
    ExS.set hTev
  -- local facts after all sets
  have h10_0 : l10 0 = some (.ptr ib io) := by simp [l10, l9, l8, l7, Locals.upd, h0]
  have h10_1 : l10 1 = some (.int IntTy.u64 n) := by simp [l10, l9, l8, l7, Locals.upd, h1]
  have h10_4 : l10 4 = some (.ptr ob 0) := by simp [l10, l9, l8, l7, Locals.upd, h4]
  have h10_5 : l10 5 = some (.int IntTy.u64 (3 * k)) := by
    simp [l10, l9, l8, l7, Locals.upd, h5]
  have h10_6 : l10 6 = some (.int IntTy.u64 (4 * k)) := by
    simp [l10, l9, l8, l7, Locals.upd, h6]
  have h10_10 : l10 10 = some (.int IntTy.u32 t) := by simp [l10, Locals.upd]
  -- store values
  let q0 := t / 2 ^ 18 % 64
  let q1 := t / 2 ^ 12 % 64
  let q2 := t / 2 ^ 6 % 64
  let q3 := t % 64
  let byte0 := (b64Char q0).toNat
  let byte1 := (b64Char q1).toNat
  let byte2 := if 3 * k + 1 < n then (b64Char q2).toNat else 61
  let byte3 := if 3 * k + 2 < n then (b64Char q3).toNat else 61
  have hval0 : EvE Gen.prog ⟨l10, m, false⟩ (encCall (encCharExpr 18))
      (.int IntTy.i8 byte0) :=
    evEncCallCharI8 l10 m false t 18 h10_10 ht_lt (by decide)
  have hb0lt : byte0 < 256 := UInt8.toNat_lt _
  have hb1lt : byte1 < 256 := UInt8.toNat_lt _
  have hb2lt : byte2 < 256 := by
    dsimp [byte2]
    split
    · exact UInt8.toNat_lt _
    · omega
  have hb3lt : byte3 < 256 := by
    dsimp [byte3]
    split
    · exact UInt8.toNat_lt _
    · omega
  -- four stores
  let blk1 := splice outblk (4 * k) [byte0.toUInt8]
  let blk2 := splice blk1 (4 * k + 1) [byte1.toUInt8]
  let blk3 := splice blk2 (4 * k + 2) [byte2.toUInt8]
  let blk4 := splice blk3 (4 * k + 3) [byte3.toUInt8]
  let m1 := m.upd ob blk1
  let m2 := m1.upd ob blk2
  let m3 := m2.upd ob blk3
  let m4 := m3.upd ob blk4
  have hval1 : EvE Gen.prog ⟨l10, m1, false⟩ (encCall (encCharExpr 12))
      (.int IntTy.i8 byte1) :=
    evEncCallCharI8 l10 m1 false t 12 h10_10 ht_lt (by decide)
  have hval2 : EvE Gen.prog ⟨l10, m2, false⟩ encVal2 (.int IntTy.i8 byte2) :=
    evEncVal2 l10 m2 false n (3 * k) t h10_1 h10_5 h10_10 hn3 hx ht_lt
  have hval3 : EvE Gen.prog ⟨l10, m3, false⟩ encVal3 (.int IntTy.i8 byte3) :=
    evEncVal3 l10 m3 false n (3 * k) t h10_1 h10_5 h10_10 hn3 hx ht_lt
  have hst0 : ExS Gen.prog ⟨l10, m, false⟩ encStore0 .normal ⟨l10, m1, false⟩ :=
    exs_enc_store l10 m ob (4 * k) 0 byte0 outblk
      (encCall (encCharExpr 18)) h10_4 h10_6 hm_out (by decide)
      (by omega) h4k_lt' hb0lt hval0
  have hm1 : m1 ob = some blk1 := by simp [m1, Mem.upd]
  have hblk1len : blk1.length = outblk.length :=
    splice_length outblk (4 * k) [byte0.toUInt8] (by simp; omega)
  have hst1 : ExS Gen.prog ⟨l10, m1, false⟩ encStore1 .normal ⟨l10, m2, false⟩ :=
    exs_enc_store l10 m1 ob (4 * k) 1 byte1 blk1
      (encCall (encCharExpr 12)) h10_4 h10_6 hm1 (by decide)
      (by omega) h4k_lt' hb1lt hval1
  have hm2 : m2 ob = some blk2 := by simp [m2, Mem.upd]
  have hblk2len : blk2.length = outblk.length := by
    have := splice_length blk1 (4 * k + 1) [byte1.toUInt8] (by simp; omega)
    rw [this, hblk1len]
  have hst2 : ExS Gen.prog ⟨l10, m2, false⟩ encStore2 .normal ⟨l10, m3, false⟩ :=
    exs_enc_store l10 m2 ob (4 * k) 2 byte2 blk2
      encVal2 h10_4 h10_6 hm2 (by decide)
      (by omega) h4k_lt' hb2lt hval2
  have hm3 : m3 ob = some blk3 := by simp [m3, Mem.upd]
  have hblk3len : blk3.length = outblk.length := by
    have := splice_length blk2 (4 * k + 2) [byte2.toUInt8] (by simp; omega)
    rw [this, hblk2len]
  have hst3 : ExS Gen.prog ⟨l10, m3, false⟩ encStore3 .normal ⟨l10, m4, false⟩ :=
    exs_enc_store l10 m3 ob (4 * k) 3 byte3 blk3
      encVal3 h10_4 h10_6 hm3 (by decide)
      (by omega) h4k_lt' hb3lt hval3
  -- increment j
  have hincJev : EvE Gen.prog ⟨l10, m4, false⟩
      (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 6))
        (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 4))))))
      (.int IntTy.u64 (4 * (k + 1))) := by
    have h := evEncAddU64Const l10 m4 false 6 (4 * k) 4 h10_6 (by omega) (by decide)
      (by omega)
    simpa [show 4 * k + 4 = 4 * (k + 1) by omega] using h
  let locB := l10.upd 6 (.int IntTy.u64 (4 * (k + 1)))
  have hsetJ : ExS Gen.prog ⟨l10, m4, false⟩ encIncJ .normal ⟨locB, m4, false⟩ :=
    ExS.set hincJev
  -- assemble body
  have hbody : ExS Gen.prog ⟨loc, m, false⟩ encBody .normal ⟨locB, m4, false⟩ := by
    unfold encBody
    exact ExS.seq hsetA (ExS.seq hsetB (ExS.seq hsetC (ExS.seq hsetT
      (ExS.seq hst0 (ExS.seq hst1 (ExS.seq hst2 (ExS.seq hst3 hsetJ)))))))
  -- relate bytes to b64Chunk4
  have hrest_len : rest.length = n - 3 * k := by
    simp only [rest, List.length_drop, hlen]
  have hrest_ne : rest ≠ [] := by
    have hpos : 0 < rest.length := by rw [hrest_len]; omega
    exact List.ne_nil_of_length_pos hpos
  have haa : u8At rest 0 = a := by simp [rest, a, u8At_drop]
  have hbb : u8At rest 1 = b := by simp [rest, b, u8At_drop]
  have hcc : u8At rest 2 = c := by simp [rest, c, u8At_drop]
  have hcond1 : 3 * k + 1 < n ↔ 1 < rest.length := by rw [hrest_len]; omega
  have hcond2 : 3 * k + 2 < n ↔ 2 < rest.length := by rw [hrest_len]; omega
  have h61 : (61 : Nat).toUInt8 = (0x3d : UInt8) := by decide
  have hbyte2eq : byte2.toUInt8 =
      (if 1 < rest.length then b64Char q2 else (0x3d : UInt8)) := by
    by_cases hc1 : 3 * k + 1 < n
    · have hr1 : 1 < rest.length := hcond1.mp hc1
      simp [byte2, q2, hc1, hr1, toUInt8_b64Char]
    · have hr1 : ¬ 1 < rest.length := fun h => hc1 (hcond1.mpr h)
      simp [byte2, hc1, hr1, h61]
  have hbyte3eq : byte3.toUInt8 =
      (if 2 < rest.length then b64Char q3 else (0x3d : UInt8)) := by
    by_cases hc2 : 3 * k + 2 < n
    · have hr2 : 2 < rest.length := hcond2.mp hc2
      simp [byte3, q3, hc2, hr2, toUInt8_b64Char]
    · have hr2 : ¬ 2 < rest.length := fun h => hc2 (hcond2.mpr h)
      simp [byte3, hc2, hr2, h61]
  have hspec := encChunk4_spec rest hrest_ne
  have hspec' : [b64Char q0, b64Char q1,
      (if 1 < rest.length then b64Char q2 else (0x3d : UInt8)),
      (if 2 < rest.length then b64Char q3 else (0x3d : UInt8))]
      = chunk := by
    simpa [q0, q1, q2, q3, haa, hbb, hcc, t, chunk] using hspec
  have hchunk_bytes : [byte0.toUInt8, byte1.toUInt8, byte2.toUInt8, byte3.toUInt8] = chunk := by
    rw [← hspec']
    simp only [byte0, byte1, hbyte2eq, hbyte3eq, toUInt8_b64Char]
  have hsf := splice_four outblk (4 * k)
    byte0.toUInt8 byte1.toUInt8 byte2.toUInt8 byte3.toUInt8 h4bound
  have hblk4 : blk4 = splice outblk (4 * k) chunk := by
    rw [← hchunk_bytes]
    simpa [blk1, blk2, blk3, blk4] using hsf
  have hpre_chunk : b64Encode (List.take (3 * (k + 1)) input)
      = b64Encode (List.take (3 * k) input) ++ chunk := by
    have htake_len : (List.take (3 * k) input).length = 3 * k := by
      simp only [List.length_take, hlen]
      omega
    have hpre_mod : (List.take (3 * k) input).length % 3 = 0 := by
      rw [htake_len]; omega
    have htake_add : List.take (3 * (k + 1)) input
        = List.take (3 * k) input ++ rest.take 3 := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.take_add]
    rw [htake_add]
    exact b64Encode_append_take3 (List.take (3 * k) input) rest hpre_mod hrest_ne
  have hsplice_pre : splice outblk (4 * k) chunk =
      b64Encode (List.take (3 * (k + 1)) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * (k + 1)) 0 := by
    have hchunk_len : chunk.length = 4 := b64Chunk4_length rest hrest_ne
    have hsp := splice_prefix_replicate_4 (b64Encode (List.take (3 * k) input))
      ((n + 2) / 3 * 4 + 1 - 4 * k) chunk hchunk_len
    have hsp' : splice outblk (b64Encode (List.take (3 * k) input)).length chunk =
        b64Encode (List.take (3 * k) input) ++ chunk
          ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * k - 4) 0 := by
      rw [hout]
      exact hsp
    have hsp1 : splice outblk (4 * k) chunk =
        b64Encode (List.take (3 * k) input) ++ chunk
          ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * k - 4) 0 := by
      simpa [hpre_len] using hsp' 
    rw [hsp1, hpre_chunk]
    have hr : (n + 2) / 3 * 4 + 1 - 4 * k - 4
        = (n + 2) / 3 * 4 + 1 - 4 * (k + 1) := by omega
    rw [hr]
  have hm4_eq : m4 = m.upd ob (splice outblk (4 * k) chunk) := by
    have hmerge : m4 = m.upd ob blk4 := by
      simp [m4, m3, m2, m1, Mem.upd]
    rw [hmerge, hblk4]
  have hfinal_mem : m4 = m.upd ob (b64Encode (List.take (3 * (k + 1)) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * (k + 1)) 0) := by
    rw [hm4_eq, hsplice_pre]
  refine ⟨locB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hfinal_mem] using hbody
  · simp [locB, l10, l9, l8, l7, Locals.upd, h0]
  · simp [locB, l10, l9, l8, l7, Locals.upd, h1]
  · simp [locB, l10, l9, l8, l7, Locals.upd]
  · simp [locB, l10, l9, l8, l7, Locals.upd]
  · simp [locB, l10, l9, l8, l7, Locals.upd, h4]
  · simp [locB, l10, l9, l8, l7, Locals.upd, h5]
  · simp [locB, Locals.upd]

theorem enc_loop_at
    (loc : Locals) (m : Mem) (ib io ob n k : Nat)
    (inblk outblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib io))
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h4 : loc 4 = some (.ptr ob 0))
    (h5 : loc 5 = some (.int IntTy.u64 (3 * k)))
    (h6 : loc 6 = some (.int IntTy.u64 (4 * k)))
    (hm_in : m ib = some inblk) (hm_out : m ob = some outblk)
    (hdisj : ib ≠ ob)
    (hin_bound : io + n ≤ inblk.length)
    (hin_take : List.take n (List.drop io inblk) = input)
    (hlen : input.length = n)
    (hk : k ≤ (n + 2) / 3)
    (hn : n < 4611686018427387904)
    (hout : outblk = b64Encode (List.take (3 * k) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * k) 0) :
    ∃ locT,
      ExS Gen.prog ⟨loc, m, false⟩ encLoopStmt .normal
        ⟨locT, m.upd ob (b64Encode input ++ [0]), false⟩ ∧
      locT 0 = loc 0 ∧
      locT 1 = loc 1 ∧
      locT 2 = loc 2 ∧
      locT 3 = loc 3 ∧
      locT 4 = loc 4 ∧
      locT 5 = some (.int IntTy.u64 (3 * ((n + 2) / 3))) ∧
      locT 6 = some (.int IntTy.u64 (4 * ((n + 2) / 3))) := by
  have h3q_le : 3 * ((n + 2) / 3) ≤ n + 2 := Nat.mul_div_le (n + 2) 3
  have hn64 : n < 18446744073709551616 := by omega
  have main : ∀ r (k : Nat) (loc : Locals) (m : Mem) (outblk : Block),
      r = (n + 2) / 3 - k → k ≤ (n + 2) / 3 →
      loc 0 = some (.ptr ib io) →
      loc 1 = some (.int IntTy.u64 n) →
      loc 4 = some (.ptr ob 0) →
      loc 5 = some (.int IntTy.u64 (3 * k)) →
      loc 6 = some (.int IntTy.u64 (4 * k)) →
      m ib = some inblk → m ob = some outblk →
      outblk = b64Encode (List.take (3 * k) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * k) 0 →
      ∃ locT,
        ExS Gen.prog ⟨loc, m, false⟩ encLoopStmt .normal
          ⟨locT, m.upd ob (b64Encode input ++ [0]), false⟩ ∧
        locT 0 = loc 0 ∧
        locT 1 = loc 1 ∧
        locT 2 = loc 2 ∧
        locT 3 = loc 3 ∧
        locT 4 = loc 4 ∧
        locT 5 = some (.int IntTy.u64 (3 * ((n + 2) / 3))) ∧
        locT 6 = some (.int IntTy.u64 (4 * ((n + 2) / 3))) := by
    intro r
    induction r with
    | zero =>
      intro k loc m outblk hr hk h0 h1 h4 h5 h6 hm_in hm_out hout
      have hkeq : k = (n + 2) / 3 := by omega
      have h3k64 : 3 * k < 18446744073709551616 := by
        have hmul : 3 * k ≤ 3 * ((n + 2) / 3) := Nat.mul_le_mul_left 3 hk
        omega
      have hnot : ¬ 3 * k < n := by
        rw [hkeq]
        have hge := q_ge n
        omega
      have hcond := evEncLt loc m false (3 * k) n (.var 5) (EvE.var h5) h1 h3k64 hn64
      have hcondF : EvE Gen.prog ⟨loc, m, false⟩ encCond (boolVal false) := by
        have hd : decide (3 * k < n) = false := decide_eq_false hnot
        simpa [encCond, hd] using hcond
      have hloop : ExS Gen.prog ⟨loc, m, false⟩ encLoopStmt .normal
          ⟨loc, m, false⟩ :=
        ExS.loop_brk (ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk)
      have htake_all : List.take (3 * k) input = input := by
        apply List.take_of_length_le
        rw [hlen, hkeq]
        exact q_ge n
      have hout_final : outblk = b64Encode input ++ [0] := by
        rw [hout, htake_all]
        have hrep : (n + 2) / 3 * 4 + 1 - 4 * k = 1 := by omega
        rw [hrep]
        simp
      have hmfinal : m.upd ob (b64Encode input ++ [0]) = m := by
        have hs := Mem.upd_same_val m ob outblk hm_out
        simpa [hout_final] using hs
      have hloop' : ExS Gen.prog ⟨loc, m, false⟩ encLoopStmt .normal
          ⟨loc, m.upd ob (b64Encode input ++ [0]), false⟩ := by
        rw [hmfinal]
        exact hloop
      refine ⟨loc, hloop', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · rw [← hkeq]; exact h5
      · rw [← hkeq]; exact h6
    | succ r ih =>
      intro k loc m outblk hr hk h0 h1 h4 h5 h6 hm_in hm_out hout
      have hklt : k < (n + 2) / 3 := by omega
      have hx : 3 * k < n := q_lt n k hklt
      have h3k64 : 3 * k < 18446744073709551616 := by
        have hmul : 3 * k ≤ 3 * ((n + 2) / 3) := Nat.mul_le_mul_left 3 hk
        omega
      have hk1 : k + 1 ≤ (n + 2) / 3 := by omega
      have h3k1_64 : 3 * (k + 1) < 18446744073709551616 := by
        have hmul : 3 * (k + 1) ≤ 3 * ((n + 2) / 3) := Nat.mul_le_mul_left 3 hk1
        omega
      have hcond := evEncLt loc m false (3 * k) n (.var 5) (EvE.var h5) h1 h3k64 hn64
      have hcondT : EvE Gen.prog ⟨loc, m, false⟩ encCond (boolVal true) := by
        simpa [encCond, hx] using hcond
      let newBlk := b64Encode (List.take (3 * (k + 1)) input)
        ++ List.replicate ((n + 2) / 3 * 4 + 1 - 4 * (k + 1)) 0
      let mNext := m.upd ob newBlk
      obtain ⟨locB, hbody, hB0, hB1, hB2, hB3, hB4, hB5, hB6⟩ :=
        enc_body_exs loc m ib io ob n k inblk outblk input
          h0 h1 h4 h5 h6 hm_in hm_out hdisj hin_bound hin_take hlen hklt hn hout
      have hbody' : ExS Gen.prog ⟨loc, m, false⟩ encBody .normal ⟨locB, mNext, false⟩ := by
        simpa [mNext, newBlk] using hbody
      have hite : ExS Gen.prog ⟨loc, m, false⟩ (.ite encCond encBody .brk) .normal
          ⟨locB, mNext, false⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hbody'
      have hstepEv0 := evEncAddU64Const locB mNext false 5 (3 * k) 3 hB5
        (by omega) (by decide) (by omega)
      have hstepEv : EvE Gen.prog ⟨locB, mNext, false⟩
          (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
            (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 3))))))
          (.int IntTy.u64 (3 * (k + 1))) := by
        simpa [show 3 * k + 3 = 3 * (k + 1) by omega] using hstepEv0
      let locS := locB.upd 5 (.int IntTy.u64 (3 * (k + 1)))
      have hstep : ExS Gen.prog ⟨locB, mNext, false⟩ encStep .normal
          ⟨locS, mNext, false⟩ := ExS.set hstepEv
      have hS0 : locS 0 = some (.ptr ib io) := by simp [locS, Locals.upd, hB0]
      have hS1 : locS 1 = some (.int IntTy.u64 n) := by simp [locS, Locals.upd, hB1]
      have hS4 : locS 4 = some (.ptr ob 0) := by simp [locS, Locals.upd, hB4]
      have hS5 : locS 5 = some (.int IntTy.u64 (3 * (k + 1))) := by
        simp [locS, Locals.upd]
      have hS6 : locS 6 = some (.int IntTy.u64 (4 * (k + 1))) := by
        simp [locS, Locals.upd, hB6]
      have hS0eq : locS 0 = loc 0 := by simp [locS, Locals.upd, hB0, h0]
      have hS1eq : locS 1 = loc 1 := by simp [locS, Locals.upd, hB1, h1]
      have hS2eq : locS 2 = loc 2 := by simp [locS, Locals.upd, hB2]
      have hS3eq : locS 3 = loc 3 := by simp [locS, Locals.upd, hB3]
      have hS4eq : locS 4 = loc 4 := by simp [locS, Locals.upd, hB4, h4]
      have hmNext_ib : mNext ib = some inblk := by
        simp [mNext, Mem.upd, hdisj, hm_in]
      have hmNext_ob : mNext ob = some newBlk := by simp [mNext, Mem.upd]
      obtain ⟨locT, hrec, hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩ :=
        ih (k + 1) locS mNext newBlk (by omega) hk1 hS0 hS1 hS4 hS5 hS6
          hmNext_ib hmNext_ob rfl
      have hupd_eq : mNext.upd ob (b64Encode input ++ [0])
          = m.upd ob (b64Encode input ++ [0]) := by
        have h := Mem.upd_upd_same m ob newBlk (b64Encode input ++ [0])
        simp [mNext]
      rw [hupd_eq] at hrec
      exact ⟨locT, ExS.loop_next (body := .ite encCond encBody .brk) (step := encStep)
        hite (Or.inl rfl) hstep hrec,
        hT0.trans hS0eq, hT1.trans hS1eq, hT2.trans hS2eq,
        hT3.trans hS3eq, hT4.trans hS4eq, hT5, hT6⟩
  exact main ((n + 2) / 3 - k) k loc m outblk rfl hk h0 h1 h4 h5 h6 hm_in hm_out hout

/-! ## `tg3__b64_encode` top-level helpers -/

theorem allocStep_success_block {m m' : Mem} {size id : Nat}
    (h : allocStep m size = .ok (some id, m')) :
    m id = none ∧ id < 4294967295 ∧ m' id = some (List.replicate size 0) := by
  unfold allocStep at h
  cases hm : readAllocMeta m with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨next, rem⟩ := p
    simp only [hm] at h
    by_cases cond : size > rem ∨ 4294967296 ≤ next ∨
        next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨ (m next).isSome
    · simp [cond] at h
    · simp only [cond, ite_false] at h
      simp only [Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hid, hm'⟩ := h
      have hnext : next = id := Option.some.inj hid
      subst id
      have hle : ¬ (4294967296 ≤ next) := fun hh => cond (Or.inr (Or.inl hh))
      have hneMeta : next ≠ allocMetaBlockId := by
        intro he; exact cond (by simp [he])
      have hneMeta' : next ≠ 4294967295 := by
        simpa [allocMetaBlockId] using hneMeta
      have hlt : next < 4294967295 := by omega
      have hfresh : m next = none := by
        cases hb : m next with
        | none => rfl
        | some blk =>
            have hsome : (m next).isSome = true := by simp [hb]
            exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hsome)))) cond
      refine ⟨hfresh, hlt, ?_⟩
      rw [← hm']
      simp [Mem.upd, hneMeta]

theorem enc_len_bound (n : Nat) (hn : n < 4611686018427387904) :
    ((n + 2) / 3) * 4 + 1 < 18446744073709551616 := by omega

theorem evEncodedLength (i : Nat) (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h1 : loc i = some (.int IntTy.u64 n))
    (hn : n < 4611686018427387904) :
    EvE Gen.prog ⟨loc, m, ro⟩ (encodedLengthExpr i)
      (.int IntTy.u64 (((n + 2) / 3) * 4)) := by
  have hn64 : n < 18446744073709551616 := by omega
  have hsum : n + 2 < 18446744073709551616 := by omega
  have h2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 2))) (.int IntTy.u64 2) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 2 (by decide))
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u64) (.var i) (.cast IntTy.u64 (.const (.int IntTy.u32 2))))
      (.int IntTy.u64 (n + 2)) :=
    EvE.bin (EvE.var h1) h2 (evalBinAddU64NZ n 2 hn64 (by decide) hsum)
  have h3 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 3))) (.int IntTy.u64 3) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 3 (by decide))
  have hdiv : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .div (some IntTy.u64)
        (.bin .add (some IntTy.u64) (.var i) (.cast IntTy.u64 (.const (.int IntTy.u32 2))))
        (.cast IntTy.u64 (.const (.int IntTy.u32 3))))
      (.int IntTy.u64 ((n + 2) / 3)) :=
    EvE.bin hadd h3 (evalBin_div_u64 (n + 2) 3 (by omega) (by decide) (by decide))
  have h4 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 4))) (.int IntTy.u64 4) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 4 (by decide))
  have hq64 : (n + 2) / 3 < 18446744073709551616 := by omega
  have hprod : ((n + 2) / 3) * 4 < 18446744073709551616 := by omega
  have hmul : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .mul (some IntTy.u64)
        (.bin .div (some IntTy.u64)
          (.bin .add (some IntTy.u64) (.var i) (.cast IntTy.u64 (.const (.int IntTy.u32 2))))
          (.cast IntTy.u64 (.const (.int IntTy.u32 3))))
        (.cast IntTy.u64 (.const (.int IntTy.u32 4))))
      (.int IntTy.u64 (((n + 2) / 3) * 4)) := by
    have h := EvE.bin hdiv h4
      (evalBin_mul_u64 ((n + 2) / 3) 4 hq64 (by decide))
    simpa [Nat.mod_eq_of_lt hprod] using h
  simpa [encodedLengthExpr] using hmul

theorem evEncAllocSize (loc : Locals) (m : Mem) (ro : Bool) (d : Nat)
    (h3 : loc 3 = some (.int IntTy.u64 d))
    (hd : d < 18446744073709551616) (hd1 : d + 1 < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ encAllocSize (.int IntTy.u64 (d + 1)) := by
  have hc : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  have h := EvE.bin (EvE.var h3) hc (evalBinAddU64NZ d 1 hd (by decide) hd1)
  simpa [encAllocSize] using h

theorem splice_append_zero (pre : List UInt8) :
    splice (pre ++ [0]) pre.length [0] = pre ++ [0] := by
  have ht : List.take pre.length (pre ++ [0]) = pre := List.take_left' (by simp)
  have hdrop : List.drop (pre.length + 1) (pre ++ [0]) = [] := by
    apply List.drop_eq_nil_of_le
    simp
  unfold splice
  rw [ht]
  change (pre ++ [0]) ++ List.drop (pre.length + 1) (pre ++ [0]) = pre ++ [0]
  rw [hdrop]
  simp

theorem enc_outlen_null_tail (locT : Locals) (m : Mem) (nb : Nat)
    (h2 : locT 2 = some .null) (h4 : locT 4 = some (.ptr nb 0)) :
    ExS Gen.prog ⟨locT, m, false⟩ (.seq encOutLenIte encRetOut)
      (.ret (some (.ptr nb 0))) ⟨locT, m, false⟩ := by
  have hcond : EvE Gen.prog ⟨locT, m, false⟩ (.var 2) .null := EvE.var h2
  have hite : ExS Gen.prog ⟨locT, m, false⟩ encOutLenIte .normal ⟨locT, m, false⟩ :=
    ExS.ite (a := .store (.int IntTy.u64) (.var 2) (.var 3)) (b := .skip)
      (bc := false) hcond (show truthy .null = .ok false from rfl) ExS.skip
  exact ExS.seq hite (ExS.ret (EvE.var h4))

theorem enc_outlen_ptr_tail (locT : Locals) (mCur : Mem) (nb obp oop enc_len : Nat)
    (olblk : Block)
    (h2 : locT 2 = some (.ptr obp oop))
    (h3 : locT 3 = some (.int IntTy.u64 enc_len))
    (h4 : locT 4 = some (.ptr nb 0))
    (hm : mCur obp = some olblk) (ho : oop + 8 ≤ olblk.length) :
    ExS Gen.prog ⟨locT, mCur, false⟩ (.seq encOutLenIte encRetOut)
      (.ret (some (.ptr nb 0)))
      ⟨locT, mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)), false⟩ := by
  have hcond : EvE Gen.prog ⟨locT, mCur, false⟩ (.var 2) (.ptr obp oop) := EvE.var h2
  have hval : EvE Gen.prog ⟨locT, mCur, false⟩ (.var 3) (.int IntTy.u64 enc_len) :=
    EvE.var h3
  have hstore_eq : C.store mCur (.int IntTy.u64) (.ptr obp oop) (.int IntTy.u64 enc_len)
      = .ok (mCur.upd obp (splice olblk oop (encodeLE 8 enc_len))) :=
    store_int mCur obp oop olblk hm IntTy.u64 enc_len (by simpa [IntTy.u64, IntTy.bytes] using ho)
  have hst : ExS Gen.prog ⟨locT, mCur, false⟩
      (.store (.int IntTy.u64) (.var 2) (.var 3)) .normal
      ⟨locT, mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)), false⟩ :=
    ExS.store hcond hval rfl hstore_eq
  have hite : ExS Gen.prog ⟨locT, mCur, false⟩ encOutLenIte .normal
      ⟨locT, mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)), false⟩ :=
    ExS.ite (a := .store (.int IntTy.u64) (.var 2) (.var 3)) (b := .skip)
      (bc := true) hcond (show truthy (.ptr obp oop) = .ok true from rfl) hst
  have hret : ExS Gen.prog ⟨locT, mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)), false⟩
      encRetOut (.ret (some (.ptr nb 0)))
      ⟨locT, mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)), false⟩ :=
    ExS.ret (EvE.var h4)
  exact ExS.seq hite hret

theorem enc_nul_store_after_loop (locT : Locals) (m : Mem) (ob n : Nat)
    (input : List UInt8) (outblk : Block)
    (h4 : locT 4 = some (.ptr ob 0))
    (h6 : locT 6 = some (.int IntTy.u64 (((n + 2) / 3) * 4)))
    (hm : m ob = some outblk)
    (houtblk : outblk = b64Encode input ++ [0])
    (hlen : input.length = n) :
    ExS Gen.prog ⟨locT, m, false⟩ encNulStore .normal ⟨locT, m, false⟩ := by
  let enc_len := ((n + 2) / 3) * 4
  let pre := b64Encode input
  have hprelen : pre.length = enc_len := by
    dsimp [pre, enc_len]
    rw [b64Encode_length, hlen]
  have hcur : outblk = pre ++ [0] := houtblk
  have houtlen : outblk.length = enc_len + 1 := by
    rw [hcur]
    simp [hprelen]
  have ho : enc_len < outblk.length := by omega
  have hbase : EvE Gen.prog ⟨locT, m, false⟩ (.var 4) (.ptr ob 0) := EvE.var h4
  have hidx : EvE Gen.prog ⟨locT, m, false⟩ (.var 6) (.int IntTy.u64 enc_len) := EvE.var h6
  have haddr : EvE Gen.prog ⟨locT, m, false⟩
      (.index (.var 4) (.var 6) 1) (.ptr ob enc_len) := by
    refine EvE.index hbase hidx ?_
    simp only [IntTy.u64, Bool.false_eq_true, ite_false]
    simp [ptrAddN, hm, houtlen]
  have hval : EvE Gen.prog ⟨locT, m, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
    EvE.cast (EvE.const _) evalCast_i8_i32_zero
  have hstore_splice : splice outblk enc_len [0] = outblk := by
    rw [hcur, ← hprelen]
    exact splice_append_zero pre
  have hstore_eq : C.store m (.int IntTy.i8) (.ptr ob enc_len) (.int IntTy.i8 0)
      = .ok m := by
    have hsi := store_i8_byte m ob enc_len outblk hm 0 ho (by decide)
    have hzero : (0 : Nat).toUInt8 = (0 : UInt8) := by decide
    rw [hzero] at hsi
    rw [hsi, hstore_splice, Mem.upd_same_val m ob outblk hm]
  exact ExS.store haddr hval rfl hstore_eq

theorem enc_after_alloc_loop
    (locA : Locals) (m1 : Mem) (ib io ob n : Nat)
    (inblk : Block) (input : List UInt8)
    (h0 : locA 0 = some (.ptr ib io))
    (h1 : locA 1 = some (.int IntTy.u64 n))
    (h4 : locA 4 = some (.ptr ob 0))
    (h6 : locA 6 = some (.int IntTy.u64 0))
    (hm_in : m1 ib = some inblk)
    (hm_out : m1 ob = some (List.replicate (((n + 2) / 3) * 4 + 1) 0))
    (hdisj : ib ≠ ob)
    (hin_bound : io + n ≤ inblk.length)
    (hin_take : List.take n (List.drop io inblk) = input)
    (hlen : input.length = n)
    (hn : n < 4611686018427387904) :
    ∃ locT,
      ExS Gen.prog ⟨locA, m1, false⟩ (.seq encSetI0 encLoopStmt) .normal
        ⟨locT, m1.upd ob (b64Encode input ++ [0]), false⟩ ∧
      locT 2 = locA 2 ∧
      locT 3 = locA 3 ∧
      locT 4 = locA 4 ∧
      locT 6 = some (.int IntTy.u64 (((n + 2) / 3) * 4)) := by
  have hzero : EvE Gen.prog ⟨locA, m1, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  let locI := locA.upd 5 (.int IntTy.u64 0)
  have hsetI : ExS Gen.prog ⟨locA, m1, false⟩ encSetI0 .normal ⟨locI, m1, false⟩ :=
    ExS.set hzero
  have hI0 : locI 0 = some (.ptr ib io) := by simp [locI, Locals.upd, h0]
  have hI1 : locI 1 = some (.int IntTy.u64 n) := by simp [locI, Locals.upd, h1]
  have hI4 : locI 4 = some (.ptr ob 0) := by simp [locI, Locals.upd, h4]
  have hI5 : locI 5 = some (.int IntTy.u64 (3 * 0)) := by
    simp [locI, Locals.upd]
  have hI6 : locI 6 = some (.int IntTy.u64 (4 * 0)) := by
    simp [locI, Locals.upd, h6]
  have hout0 : List.replicate (((n + 2) / 3) * 4 + 1) 0
      = b64Encode (List.take (3 * 0) input)
        ++ List.replicate (((n + 2) / 3) * 4 + 1 - 4 * 0) 0 := by
    simp [List.take_zero, b64Encode]
  obtain ⟨locT, hLoop, hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩ :=
    enc_loop_at locI m1 ib io ob n 0 inblk
      (List.replicate (((n + 2) / 3) * 4 + 1) 0) input
      hI0 hI1 hI4 hI5 hI6 hm_in hm_out hdisj hin_bound hin_take hlen (by omega) hn hout0
  refine ⟨locT, ExS.seq hsetI hLoop, ?_, ?_, ?_, ?_⟩
  · calc locT 2 = locI 2 := hT2
      _ = locA 2 := by simp [locI, Locals.upd]
  · calc locT 3 = locI 3 := hT3
      _ = locA 3 := by simp [locI, Locals.upd]
  · calc locT 4 = locI 4 := hT4
      _ = locA 4 := by simp [locI, Locals.upd]
  · simpa [show 4 * ((n + 2) / 3) = ((n + 2) / 3) * 4 by omega] using hT6

def OutLenAt (loc : Locals) (m : Mem) : Prop :=
  loc 2 = some .null ∨
  ∃ obp oop olblk,
    loc 2 = some (.ptr obp oop) ∧ m obp = some olblk ∧
    oop + 8 ≤ olblk.length ∧ obp ≠ allocMetaBlockId

def OutLenStored (loc : Locals) (m mOut : Mem) (nb enc_len : Nat) : Prop :=
  (loc 2 = some .null ∧ mOut = m) ∨
  ∃ obp oop olblk,
    loc 2 = some (.ptr obp oop) ∧ m obp = some olblk ∧ obp ≠ nb ∧
    mOut = m.upd obp (splice olblk oop (encodeLE 8 enc_len))

theorem b64_encode_body_success
    (loc : Locals) (m : Mem) (ib io n nb : Nat) (m1 : Mem)
    (inblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib io))
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (h2 : OutLenAt loc m)
    (hm_in : m ib = some inblk)
    (hbound : io + n ≤ inblk.length)
    (hslice : List.take n (List.drop io inblk) = input)
    (hlen : input.length = n)
    (hn : n < 4611686018427387904)
    (hib_meta : ib ≠ allocMetaBlockId)
    (halloc : allocStep m (((n + 2) / 3) * 4 + 1) = .ok (some nb, m1)) :
    ∃ locT mOut,
      ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_encode.body
        (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ ∧
      mOut nb = some (b64Encode input ++ [0]) ∧
      OutLenStored loc (m1.upd nb (b64Encode input ++ [0])) mOut nb
        (((n + 2) / 3) * 4) ∧
      m nb = none ∧
      m1 nb = some (List.replicate (((n + 2) / 3) * 4 + 1) 0) ∧
      (∀ x, x ≠ nb → x ≠ allocMetaBlockId → m1 x = m x) := by
  let enc_len := ((n + 2) / 3) * 4
  let size := enc_len + 1
  let curblk := b64Encode input ++ [0]
  have hsize : enc_len + 1 < 18446744073709551616 := enc_len_bound n hn
  have hEncLenEv : EvE Gen.prog ⟨loc, m, false⟩ encEncLenExpr
      (.int IntTy.u64 enc_len) := evEncodedLength 1 loc m false n h1 hn
  let loc3 := loc.upd 3 (.int IntTy.u64 enc_len)
  have hset3 : ExS Gen.prog ⟨loc, m, false⟩ encSetEncLen .normal ⟨loc3, m, false⟩ :=
    ExS.set hEncLenEv
  have hzeroEv : EvE Gen.prog ⟨loc3, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  let loc6 := loc3.upd 6 (.int IntTy.u64 0)
  have hset6 : ExS Gen.prog ⟨loc3, m, false⟩ encSetJ0 .normal ⟨loc6, m, false⟩ :=
    ExS.set hzeroEv
  have hloc6_3 : loc6 3 = some (.int IntTy.u64 enc_len) := by
    simp [loc6, loc3, Locals.upd]
  have hSizeEv : EvE Gen.prog ⟨loc6, m, false⟩ encAllocSize (.int IntTy.u64 size) :=
    evEncAllocSize loc6 m false enc_len hloc6_3 (by omega) hsize
  let locA := loc6.upd 4 (.ptr nb 0)
  have hAlloc : ExS Gen.prog ⟨loc6, m, false⟩ encAlloc .normal ⟨locA, m1, false⟩ := by
    have h := exs_alloc_dst (lc := loc6) (m := m) (d := 4) (sizeE := encAllocSize)
      (t := IntTy.u64) (n := size) (oid := some nb) (m1 := m1) hSizeEv halloc
    simpa [locA, encAlloc] using h
  have hA0 : locA 0 = some (.ptr ib io) := by
    simp [locA, loc6, loc3, Locals.upd, h0]
  have hA1 : locA 1 = some (.int IntTy.u64 n) := by
    simp [locA, loc6, loc3, Locals.upd, h1]
  have hA2 : locA 2 = loc 2 := by simp [locA, loc6, loc3, Locals.upd]
  have hA3 : locA 3 = some (.int IntTy.u64 enc_len) := by
    simp [locA, loc6, loc3, Locals.upd]
  have hA4 : locA 4 = some (.ptr nb 0) := by simp [locA, Locals.upd]
  have hA6 : locA 6 = some (.int IntTy.u64 0) := by simp [locA, loc6, Locals.upd]
  obtain ⟨hfresh, _hnb_lt, hm1_nb_rep⟩ := allocStep_success_block halloc
  have hm1_nb : m1 nb = some (List.replicate (((n + 2) / 3) * 4 + 1) 0) := by
    simpa [size, enc_len] using hm1_nb_rep
  have hib_ne_nb : ib ≠ nb := by
    intro he
    rw [he] at hm_in
    rw [hfresh] at hm_in
    simp at hm_in
  have hm1_ib : m1 ib = some inblk := by
    rw [GlTF.C.Alloc.allocStep_success_other halloc hib_meta hib_ne_nb]
    exact hm_in
  have hm1_other : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → m1 x = m x :=
    fun x hxb hxm => GlTF.C.Alloc.allocStep_success_other halloc hxm hxb
  obtain ⟨locT, hLoop, hT2, hT3, hT4, hT6⟩ :=
    enc_after_alloc_loop locA m1 ib io nb n inblk input
      hA0 hA1 hA4 hA6 hm1_ib hm1_nb hib_ne_nb hbound hslice hlen hn
  let mCur := m1.upd nb curblk
  have hT4ptr : locT 4 = some (.ptr nb 0) := by rw [hT4, hA4]
  have hT2loc : locT 2 = loc 2 := by rw [hT2, hA2]
  have hT3enc : locT 3 = some (.int IntTy.u64 enc_len) := by rw [hT3, hA3]
  have hmCur_nb : mCur nb = some curblk := by simp [mCur, Mem.upd]
  have hNul : ExS Gen.prog ⟨locT, mCur, false⟩ encNulStore .normal
      ⟨locT, mCur, false⟩ :=
    enc_nul_store_after_loop locT mCur nb n input curblk hT4ptr hT6 hmCur_nb rfl hlen
  have hOutTail : ∃ mOut,
      ExS Gen.prog ⟨locT, mCur, false⟩ (.seq encOutLenIte encRetOut)
        (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ ∧
      OutLenStored loc mCur mOut nb enc_len := by
    rcases h2 with h2null | ⟨obp, oop, olblk, h2ptr, hm_obp, ho, hobp_meta⟩
    · have hT2null : locT 2 = some .null := by rw [hT2loc, h2null]
      refine ⟨mCur, enc_outlen_null_tail locT mCur nb hT2null hT4ptr, ?_⟩
      exact Or.inl ⟨h2null, rfl⟩
    · have hobp_ne_nb : obp ≠ nb := by
        intro he
        rw [he] at hm_obp
        rw [hfresh] at hm_obp
        simp at hm_obp
      have hm1_obp : m1 obp = some olblk := by
        rw [GlTF.C.Alloc.allocStep_success_other halloc hobp_meta hobp_ne_nb]
        exact hm_obp
      have hmCur_obp : mCur obp = some olblk := by
        simp [mCur, Mem.upd, hobp_ne_nb, hm1_obp]
      have hT2ptr : locT 2 = some (.ptr obp oop) := by rw [hT2loc, h2ptr]
      refine ⟨mCur.upd obp (splice olblk oop (encodeLE 8 enc_len)),
        enc_outlen_ptr_tail locT mCur nb obp oop enc_len olblk
          hT2ptr hT3enc hT4ptr hmCur_obp ho, ?_⟩
      exact Or.inr ⟨obp, oop, olblk, h2ptr, hmCur_obp, hobp_ne_nb, rfl⟩
  obtain ⟨mOut, hTail, hOutStored⟩ := hOutTail
  have hSuffix : ExS Gen.prog ⟨locT, mCur, false⟩
      (.seq encNulStore (.seq encOutLenIte encRetOut))
      (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ :=
    ExS.seq hNul hTail
  have hAfterLoop : ExS Gen.prog ⟨locA, m1, false⟩
      (.seq (.seq encSetI0 encLoopStmt) (.seq encNulStore (.seq encOutLenIte encRetOut)))
      (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ :=
    ExS.seq hLoop hSuffix
  have hOutCond : EvE Gen.prog ⟨locA, m1, false⟩ encOutTest (boolVal false) := by
    simpa [encOutTest] using truthy_not_ptr locA m1 false nb 0 hA4
  have hIte : ExS Gen.prog ⟨locA, m1, false⟩
      (.ite encOutTest encRetNull .skip) .normal ⟨locA, m1, false⟩ :=
    ExS.ite (a := encRetNull) (b := .skip) (bc := false) hOutCond
      (truthy_boolVal false) ExS.skip
  have hAfterAlloc : ExS Gen.prog ⟨locA, m1, false⟩
      (.seq (.ite encOutTest encRetNull .skip)
        (.seq (.seq encSetI0 encLoopStmt) (.seq encNulStore (.seq encOutLenIte encRetOut))))
      (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ :=
    ExS.seq hIte hAfterLoop
  have hBody : ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_encode.body
      (.ret (some (.ptr nb 0))) ⟨locT, mOut, false⟩ := by
    rw [enc_body_eq]
    exact ExS.seq hset3 (ExS.seq hset6 (ExS.seq hAlloc hAfterAlloc))
  have hmOut_nb : mOut nb = some curblk := by
    rcases hOutStored with ⟨_h2null, hmOut⟩ | ⟨obp, oop, olblk, _h2ptr, hm_obp, hobp_ne_nb, hmOut⟩
    · rw [hmOut]
      simp [mCur, Mem.upd]
    · rw [hmOut]
      simp [Mem.upd, Ne.symm hobp_ne_nb, mCur, Mem.upd]
  refine ⟨locT, mOut, hBody, ?_, hOutStored, hfresh, hm1_nb, hm1_other⟩
  simpa [curblk] using hmOut_nb

theorem b64_encode_body_fail
    (loc : Locals) (m m1 : Mem) (n : Nat)
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (hn : n < 4611686018427387904)
    (halloc : allocStep m (((n + 2) / 3) * 4 + 1) = .ok (none, m1)) :
    ∃ locT,
      ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_encode.body
        (.ret (some .null)) ⟨locT, m1, false⟩ ∧
      m1 = m := by
  let enc_len := ((n + 2) / 3) * 4
  let size := enc_len + 1
  have hsize : enc_len + 1 < 18446744073709551616 := enc_len_bound n hn
  have hEncLenEv : EvE Gen.prog ⟨loc, m, false⟩ encEncLenExpr
      (.int IntTy.u64 enc_len) := evEncodedLength 1 loc m false n h1 hn
  let loc3 := loc.upd 3 (.int IntTy.u64 enc_len)
  have hset3 : ExS Gen.prog ⟨loc, m, false⟩ encSetEncLen .normal ⟨loc3, m, false⟩ :=
    ExS.set hEncLenEv
  have hzeroEv : EvE Gen.prog ⟨loc3, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  let loc6 := loc3.upd 6 (.int IntTy.u64 0)
  have hset6 : ExS Gen.prog ⟨loc3, m, false⟩ encSetJ0 .normal ⟨loc6, m, false⟩ :=
    ExS.set hzeroEv
  have hloc6_3 : loc6 3 = some (.int IntTy.u64 enc_len) := by
    simp [loc6, loc3, Locals.upd]
  have hSizeEv : EvE Gen.prog ⟨loc6, m, false⟩ encAllocSize (.int IntTy.u64 size) :=
    evEncAllocSize loc6 m false enc_len hloc6_3 (by omega) hsize
  let locA := loc6.upd 4 .null
  have hAlloc : ExS Gen.prog ⟨loc6, m, false⟩ encAlloc .normal ⟨locA, m1, false⟩ := by
    have h := exs_alloc_dst (lc := loc6) (m := m) (d := 4) (sizeE := encAllocSize)
      (t := IntTy.u64) (n := size) (oid := none) (m1 := m1) hSizeEv halloc
    simpa [locA, encAlloc] using h
  have hA4 : locA 4 = some .null := by simp [locA, Locals.upd]
  have hOutCond : EvE Gen.prog ⟨locA, m1, false⟩ encOutTest (boolVal true) := by
    simpa [encOutTest] using truthy_not_null locA m1 false hA4
  have hRetNull : ExS Gen.prog ⟨locA, m1, false⟩ encRetNull
      (.ret (some .null)) ⟨locA, m1, false⟩ := ExS.ret (EvE.const _)
  have hIte : ExS Gen.prog ⟨locA, m1, false⟩
      (.ite encOutTest encRetNull .skip) (.ret (some .null)) ⟨locA, m1, false⟩ :=
    ExS.ite (a := encRetNull) (b := .skip) (bc := true) hOutCond
      (truthy_boolVal true) hRetNull
  have hAfterAlloc : ExS Gen.prog ⟨locA, m1, false⟩
      (.seq (.ite encOutTest encRetNull .skip)
        (.seq (.seq encSetI0 encLoopStmt) (.seq encNulStore (.seq encOutLenIte encRetOut))))
      (.ret (some .null)) ⟨locA, m1, false⟩ :=
    ExS.seq_ret hIte
  have hBody : ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_encode.body
      (.ret (some .null)) ⟨locA, m1, false⟩ := by
    rw [enc_body_eq]
    exact ExS.seq hset3 (ExS.seq hset6 (ExS.seq hAlloc hAfterAlloc))
  exact ⟨locA, hBody, GlTF.C.Alloc.allocStep_failure halloc⟩

end GlTF.C.Proofs
