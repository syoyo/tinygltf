/-
  T5: the JSON value queries and number narrowing functions that the model
  parsers are built from, against `GlTF.FromJson`.
-/
import GlTF.C.Proofs.T5Num
import GlTF.C.Proofs.T4ValueFree

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### Representations -/

/-- A `const tg3json_value *` argument: null, or a pointer to a value. -/
def OptValAt (m : Mem) (p : Val) : Option Value → Prop
  | none => p = .null
  | some v => ∃ b o ids, p = .ptr b o ∧ ValAt m b o v ids

/-- `OptValAt`, with every block of the value satisfying `F`. Used to show that
    writing the model leaves the JSON tree alone. -/
def OptValIn (F : Nat → Prop) (m : Mem) (p : Val) : Option Value → Prop
  | none => p = .null
  | some v => ∃ b o ids, p = .ptr b o ∧ ValAt m b o v ids ∧ F b ∧ ∀ x ∈ ids, F x

theorem OptValIn.at {F : Nat → Prop} {m : Mem} {p : Val} {ov : Option Value}
    (h : OptValIn F m p ov) : OptValAt m p ov := by
  cases ov with
  | none => exact h
  | some v => obtain ⟨b, o, ids, h1, h2, _⟩ := h; exact ⟨b, o, ids, h1, h2⟩

theorem OptValAt.in {m : Mem} {p : Val} {ov : Option Value} (h : OptValAt m p ov) :
    OptValIn (fun _ => True) m p ov := by
  cases ov with
  | none => exact h
  | some v =>
    obtain ⟨b, o, ids, h1, h2⟩ := h
    exact ⟨b, o, ids, h1, h2, trivial, fun _ _ => trivial⟩

/-- The payload of a number node is a representable C number. -/
def NumFits : Value → Prop
  | .int n => -9223372036854775808 ≤ n ∧ n < 9223372036854775808
  | .real x => FitsF64 x
  | _ => True

/-- A NUL-terminated key string at `p`. -/
def KeyAt (m : Mem) (p : Val) (key : Bytes) : Prop :=
  ∃ b o blk, p = .ptr b o ∧ m b = some blk ∧
    (blk.drop o).take (key.length + 1) = key ++ [0] ∧ 0 ∉ key

/-- What every value node stores, whatever its kind. -/
theorem valAt_type {m : Mem} {b o : Nat} {v : Value} {ids : List Nat} (h : ValAt m b o v ids) :
    ∃ blk, m b = some blk ∧ o + 24 ≤ blk.length ∧ Fld32 blk o (valTypeCode v) := by
  cases h with
  | null hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | bool hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | int hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | real hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | string hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | array_nil hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | array_cons hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | object_nil hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩
  | object_cons hm hmeta hlen hf => exact ⟨_, hm, hlen, hf⟩

theorem valAt_typeEq {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {v : Value} {ids : List Nat}
    (h0 : lc 0 = some (.ptr b o)) (h : ValAt m b o v ids) (t : Nat) (ht : t < 7) :
    EvE Gen.prog ⟨lc, m, ro⟩ (vfTypeEq t) (boolVal (valTypeCode v = t)) := by
  obtain ⟨blk, hm, hlen, hf⟩ := valAt_type h
  exact vfree_evTypeEq h0 hm hlen hf (by omega) (by omega)

/-! ### Type tests -/

def isNumV : Value → Bool
  | .int _ => true
  | .real _ => true
  | _ => false
def isObjV : Value → Bool
  | .object _ => true
  | _ => false
def isArrV : Value → Bool
  | .array _ => true
  | _ => false

theorem ev_lor {s : State} {a b : Expr} {x y : Bool} (ha : EvE Gen.prog s a (boolVal x))
    (hb : x = false → EvE Gen.prog s b (boolVal y)) :
    EvE Gen.prog s (.lor a b) (boolVal (x || y)) := by
  cases x
  · simpa using EvE.lor_false ha (truthy_boolVal false) (hb rfl) (truthy_boolVal y)
  · simpa using EvE.lor_true ha (truthy_boolVal true)

theorem ev_lnot {s : State} {a : Expr} {x : Bool} (ha : EvE Gen.prog s a (boolVal x)) :
    EvE Gen.prog s (.un .lnot IntTy.i32 a) (boolVal (!x)) :=
  EvE.un ha (by simp only [evalUn, truthy_boolVal]; rfl)

theorem is_number_ev {s : State} {a : Expr} {p : Val} {ov : Option Value}
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) :
    EvE Gen.prog s (.call 116 [a]) (boolVal (ov.any isNumV)) := by
  refine EvE.call (fn := Gen.tg3__json_is_number) (EvArgs.cons ha EvArgs.nil) rfl rfl
    (ExS.ret (?_ : EvE _ _ (.land (.var 0) (.lor (vfTypeEq 2) (vfTypeEq 3))) _))
  cases ov with
  | none => rw [show p = .null from h]; exact EvE.land_false (EvE.var rfl) rfl
  | some v =>
    obtain ⟨b, o, ids, rfl, hv⟩ := h
    have h1 := ev_lor (valAt_typeEq (ro := true) (lc := frameLocals [0] [.ptr b o]) rfl hv 2 (by omega))
      (fun _ => valAt_typeEq (ro := true) (lc := frameLocals [0] [.ptr b o]) rfl hv 3 (by omega))
    have h2 := EvE.land_true (p := Gen.prog) (EvE.var (i := 0) rfl) rfl h1 (truthy_boolVal _)
    have e : (decide (valTypeCode v = 2) || decide (valTypeCode v = 3)) =
        (some v).any isNumV := by
      cases v <;> rfl
    rw [e] at h2; exact h2

private theorem is_type_ev {s : State} {a : Expr} {p : Val} {ov : Option Value} {f t : Nat}
    {fn : Func} {q : Value → Bool} (hf : Gen.prog f = some fn) (hp : fn.params = [0])
    (hbody : fn.body = .ret (some (.land (.var 0) (vfTypeEq t)))) (ht : t < 7)
    (hq : ∀ v, q v = decide (valTypeCode v = t))
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) :
    EvE Gen.prog s (.call f [a]) (boolVal (ov.any q)) := by
  have hbod : ∃ s', ExS Gen.prog ⟨frameLocals fn.params [p], s.mem, true⟩ fn.body
      (.ret (some (boolVal (ov.any q)))) s' := by
    rw [hbody, hp]
    refine ⟨_, ExS.ret ?_⟩
    cases ov with
    | none => rw [show p = .null from h]; exact EvE.land_false (EvE.var rfl) rfl
    | some v =>
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      have h1 := valAt_typeEq (ro := true) (lc := frameLocals [0] [.ptr b o]) rfl hv t ht
      have h2 := EvE.land_true (p := Gen.prog) (EvE.var (i := 0) rfl) rfl h1 (truthy_boolVal _)
      rw [← hq v] at h2; exact h2
  obtain ⟨s', hs⟩ := hbod
  exact EvE.call (EvArgs.cons ha EvArgs.nil) hf (by rw [hp]; rfl) hs

theorem is_object_ev {s : State} {a : Expr} {p : Val} {ov : Option Value}
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) :
    EvE Gen.prog s (.call 120 [a]) (boolVal (ov.any isObjV)) :=
  is_type_ev (fn := Gen.tg3__json_is_object) (t := 6) rfl rfl rfl (by omega)
    (by intro v; cases v <;> rfl) ha h

theorem is_array_ev {s : State} {a : Expr} {p : Val} {ov : Option Value}
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) :
    EvE Gen.prog s (.call 121 [a]) (boolVal (ov.any isArrV)) :=
  is_type_ev (fn := Gen.tg3__json_is_array) (t := 5) rfl rfl rfl (by omega)
    (by intro v; cases v <;> rfl) ha h

/-! ### Number payloads -/

theorem and_expMask (n : Nat) : n &&& 9218868437227405312 = n / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 9218868437227405312 = (2 ^ 11 - 1) * 2 ^ 52 by decide, Nat.testBit_and,
    Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 52 ≤ i
  · simp [h, show i - 52 + 52 = i by omega, Bool.and_comm]
  · simp [h]

theorem isfinite_ev {s : State} {a : Expr} {x : Binary64} (hx : FitsF64 x)
    (ha : EvE Gen.prog s a (.f64 (b64Bits x))) :
    EvE Gen.prog s (.call 115 [a]) (boolVal (decide (x.exp ≠ 2047))) := by
  have hlt : b64Bits x < 18446744073709551616 := by
    obtain ⟨sg, e, m⟩ := x
    obtain ⟨he, hm⟩ := hx
    simp only at he hm
    unfold b64Bits; cases sg <;> simp <;> omega
  have hexp : b64Bits x / 2 ^ 52 % 2 ^ 11 = x.exp := by
    obtain ⟨sg, e, m⟩ := x
    obtain ⟨he, hm⟩ := hx
    simp only at he hm
    unfold b64Bits; cases sg <;> simp <;> omega
  refine EvE.call (fn := Gen.tg3__isfinite) (EvArgs.cons ha EvArgs.nil) rfl rfl (ExS.ret
    (EvE.bin (EvE.bin (aevCastU64 (EvE.f64ToBits (EvE.var rfl) rfl) hlt) (EvE.const _)
      (v := .int IntTy.u64 (b64Bits x &&& 9218868437227405312)) ?_) (EvE.const _) ?_))
  · simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
  · rw [and_expMask, hexp]
    have he : x.exp < 2048 := hx.1
    have h1 : (x.exp * 2 ^ 52 = 9218868437227405312) ↔ x.exp = 2047 := by omega
    simp only [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt, IntTy.modulus,
      Bool.false_eq_true, false_and, if_false, Bool.and_self, if_true, Res.bind_eq, Res.bind_ok]
    congr 2
    apply decide_eq_decide.mpr
    omega

theorem evalBin_lt_i64_gen (a c : Nat) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.toInt IntTy.i64 a < IntTy.toInt IntTy.i64 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, show IntTy.i64.signed = true from rfl]

theorem evalBin_gt_i64_gen (a c : Nat) :
    evalBin .gt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.toInt IntTy.i64 a > IntTy.toInt IntTy.i64 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, show IntTy.i64.signed = true from rfl]

theorem evalBin_f64 {a b : Nat} (ha : f64IsNaN a = false) (hb : f64IsNaN b = false) :
    evalBin .lt none (.f64 a) (.f64 b) = .ok (boolVal (decide (f64Key a < f64Key b))) ∧
    evalBin .gt none (.f64 a) (.f64 b) = .ok (boolVal (decide (f64Key a > f64Key b))) ∧
    evalBin .ne none (.f64 a) (.f64 b) = .ok (boolVal (decide (f64Key a ≠ f64Key b))) := by
  simp [evalBin, isPtr, evalBinInt, binF64, ha, hb]

theorem evLoadF64Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat} {blk : Block}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q)) (hm : m b = some blk) (hf : Fld blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .f64 e) (.f64 v) := by
  refine EvE.load ha ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv : v < 256 ^ 8 := by have := hf.2.2; simpa using this
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]; rfl

private def intE : Expr := .load (.int IntTy.i64) (.field (.field (.var 0) 8) 0)
private def realE : Expr := .load .f64 (.field (.field (.var 0) 8) 0)

private theorem int_ev {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {n : Int} {ids : List Nat}
    (h0 : lc 0 = some (.ptr b o)) (h : ValAt m b o (.int n) ids) :
    EvE Gen.prog ⟨lc, m, ro⟩ intE (.int IntTy.i64 (IntTy.i64.wrap n)) := by
  cases h with
  | int hm hmeta hlen hf hg =>
    exact evLoadIntAt _ _ _ _ _ _ _ IntTy.i64 8 _ (vfree_evUnionAddr h0 hm hlen)
      rfl hm hg.1 (by have := hg.2.2; simpa using this) hg.2.1

private theorem real_ev {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {x : Binary64}
    {ids : List Nat} (h0 : lc 0 = some (.ptr b o)) (h : ValAt m b o (.real x) ids) :
    EvE Gen.prog ⟨lc, m, ro⟩ realE (.f64 (b64Bits x)) := by
  cases h with
  | real hm hmeta hlen hf hg =>
    exact evLoadF64Fld (vfree_evUnionAddr h0 hm hlen) hm hg

/-- **`tg3__json_number_to_double`** returns the specified double. -/
theorem number_to_double_ev {s : State} {a : Expr} {p : Val} {ov : Option Value}
    (ha : EvE Gen.prog s a p) (h : OptValAt s.mem p ov) (hfit : ∀ v ∈ ov, NumFits v) :
    EvE Gen.prog s (.call 119 [a]) (.f64 (b64Bits ((ov.map toDouble).getD ⟨false, 0, 0⟩))) := by
  have hbod : ∃ s', ExS Gen.prog ⟨frameLocals [0] [p], s.mem, true⟩ Gen.tg3__json_number_to_double.body
      (.ret (some (.f64 (b64Bits ((ov.map toDouble).getD ⟨false, 0, 0⟩))))) s' := by
    change ∃ s', ExS Gen.prog _ (.seq (.ite (.un .lnot IntTy.i32 (.var 0)) (.ret (some (.const (.f64 0)))) .skip)
      (.seq (.ite (vfTypeEq 2) (.ret (some (.f64OfInt intE))) .skip)
        (.seq (.ite (vfTypeEq 3) (.ret (some realE)) .skip) (.ret (some (.const (.f64 0))))))) _ s'
    cases ov with
    | none =>
      rw [show p = .null from h]
      exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) rfl (ExS.ret (EvE.const _)))⟩
    | some v =>
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      have t2 := valAt_typeEq (ro := true) (lc := frameLocals [0] [.ptr b o]) rfl hv 2 (by omega)
      have t3 := valAt_typeEq (ro := true) (lc := frameLocals [0] [.ptr b o]) rfl hv 3 (by omega)
      have g0 := ExS.ite (p := Gen.prog) (s := ⟨frameLocals [0] [.ptr b o], s.mem, true⟩)
        (a := .ret (some (.const (.f64 0)))) (b := .skip) (bc := false)
        (evLnotPtr (b := b) (o := o) (EvE.var (i := 0) rfl)) rfl ExS.skip
      have hfv := hfit v rfl
      cases v with
      | int n =>
        refine ⟨_, ExS.seq g0 (ExS.seq_ret (ExS.ite (bc := true) t2 rfl (ExS.ret
          (EvE.f64OfInt (int_ev rfl hv) ?_))))⟩
        simp only [castToF64, NumFits] at hfv ⊢
        rw [td_i64_toInt_wrap n hfv.1 hfv.2, f64OfInt_spec (by omega)]
        simp only [Option.map_some, Option.getD_some]
      | real x =>
        exact ⟨_, ExS.seq g0 (ExS.seq (ExS.ite (bc := false) t2 rfl ExS.skip)
          (ExS.seq_ret (ExS.ite (bc := true) t3 rfl (ExS.ret (real_ev rfl hv)))))⟩
      | _ =>
        simp only [Option.map_some, Option.getD_some, toDouble,
          show b64Bits ⟨false, 0, 0⟩ = 0 by simp [b64Bits]]
        exact ⟨_, ExS.seq g0 (ExS.seq (ExS.ite (bc := false) t2 rfl ExS.skip)
          (ExS.seq (ExS.ite (bc := false) t3 rfl ExS.skip) (ExS.ret (EvE.const _))))⟩
  obtain ⟨s', hs⟩ := hbod
  exact EvE.call (fn := Gen.tg3__json_number_to_double) (EvArgs.cons ha EvArgs.nil) rfl rfl hs

/-! ### Narrowing -/

/-- Outcome of a narrowing call with the output at `q + qo`: a rejected value
    leaves memory unchanged, an accepted one stores `w` bytes. -/
def NarrowPost (m : Mem) (q qo w : Nat) (qblk : Block) (r : Option Nat) (v : Val) (m' : Mem) :
    Prop :=
  match r with
  | none => v = boolVal false ∧ m' = m
  | some n => v = boolVal true ∧ m' = m.upd q (splice qblk qo (encodeLE w n))

private def narrowReal (t : IntTy) (rej : Expr) : Stmt :=
  .seq (.set 2 realE)
    (.seq (.ite rej (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq (.set 3 (.f64ToInt t (.var 2)))
        (.seq (.ite (.bin .ne none (.f64OfInt (.var 3)) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.seq (.store (.int t) (.var 1) (.var 3)) (.ret (some (.const (.int IntTy.i32 1))))))))

private theorem signedNat_natAbs (s : Bool) (a : Nat) : (signedNat s a).natAbs = a := by
  unfold signedNat; split <;> omega

private theorem key_ne_iff {x : Binary64} (hx : FitsF64 x) (hlt : magTrunc x.exp x.mant < 2 ^ 64) :
    f64Key (f64OfInt (signedNat x.sign (magTrunc x.exp x.mant))) ≠ f64Key (b64Bits x) ↔
      ¬ IsIntMag x.exp x.mant := by
  rw [f64Key_f64OfInt _ hlt, f64Key_b64Bits hx, ← f64OfNat_magTrunc hx.2]
  generalize f64OfNat (magTrunc x.exp x.mant) = a
  generalize x.exp * 2 ^ 52 + x.mant = b
  unfold signedNat; split <;> omega

private theorem castF64ToInt_of {t : IntTy} {b : Nat} {z : Int} (h : f64Trunc b = some z)
    (hr : t.inRange z = true) : castF64ToInt t (.f64 b) = .ok (.int t (t.wrap z)) := by
  simp only [castF64ToInt, h, hr, if_true]

private theorem cast_ok {t : IntTy} {x : Binary64} (hx : FitsF64 x) (he : x.exp ≠ 2047)
    (hr : t.inRange (signedNat x.sign (magTrunc x.exp x.mant)) = true) :
    castF64ToInt t (.f64 (b64Bits x)) =
      .ok (.int t (t.wrap (signedNat x.sign (magTrunc x.exp x.mant)))) :=
  castF64ToInt_of (by rw [f64Trunc_b64Bits hx, if_neg he]) hr

private theorem back_ne {lc : Locals} {m : Mem} {t : IntTy} {x : Binary64} {z : Int}
    (hz : signedNat x.sign (magTrunc x.exp x.mant) = z) (hround : t.toInt (t.wrap z) = z)
    (hx : FitsF64 x) (he : x.exp ≠ 2047) (hlt : magTrunc x.exp x.mant < 2 ^ 64)
    (h2 : lc 2 = some (.f64 (b64Bits x))) (h3 : lc 3 = some (.int t (t.wrap z))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ne none (.f64OfInt (.var 3)) (.var 2))
      (boolVal (!decide (IsIntMag x.exp x.mant))) := by
  have hzabs : z.natAbs < 2 ^ 64 := by rw [← hz, signedNat_natAbs]; exact hlt
  have hkey := key_ne_iff hx hlt
  rw [hz] at hkey
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (EvE.f64OfInt (EvE.var h3) (v := .f64 (f64OfInt z)) (by simp only [castToF64, hround]))
    (EvE.var h2) (evalBin_f64 (f64IsNaN_f64OfInt z hzabs) (f64IsNaN_b64Bits hx he)).2.2
  have hb : decide (f64Key (f64OfInt z) ≠ f64Key (b64Bits x)) =
      !decide (IsIntMag x.exp x.mant) := by
    by_cases hi : IsIntMag x.exp x.mant
    · rw [decide_eq_false (fun h => hkey.mp h hi), decide_eq_true hi]; rfl
    · rw [decide_eq_true (hkey.mpr hi), decide_eq_false hi]; rfl
  rw [hb] at h; exact h

/-- The tail shared by both narrowing functions, once the value is known to be
    a real: `rejB` is the outcome of the range test. -/
private theorem narrowReal_exs {lc : Locals} {m : Mem} {t : IntTy} {rej : Expr} {rejB : Bool}
    {b o q qo : Nat} {x : Binary64} {ids : List Nat} {qblk : Block} {w : Nat}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr q qo))
    (hv : ValAt m b o (.real x) ids) (hx : FitsF64 x) (hq : m q = some qblk)
    (hqo : qo + w ≤ qblk.length) (hw : t.bytes = w)
    (hrej : EvE Gen.prog ⟨lc.upd 2 (.f64 (b64Bits x)), m, false⟩ rej (boolVal rejB))
    (hin : rejB = false → x.exp ≠ 2047 ∧ magTrunc x.exp x.mant < 2 ^ 64 ∧
      t.inRange (signedNat x.sign (magTrunc x.exp x.mant)) = true ∧
      t.toInt (t.wrap (signedNat x.sign (magTrunc x.exp x.mant))) =
        signedNat x.sign (magTrunc x.exp x.mant)) :
    ∃ v s', ExS Gen.prog ⟨lc, m, false⟩ (narrowReal t rej) (.ret (some v)) s' ∧
      NarrowPost m q qo w qblk
        (if rejB = false ∧ IsIntMag x.exp x.mant then
          some (t.wrap (signedNat x.sign (magTrunc x.exp x.mant))) else none) v s'.mem := by
  have g1 := ExS.set (i := 2) (real_ev (ro := false) h0 hv)
  cases rejB with
  | true =>
    rw [if_neg (fun h => Bool.noConfusion h.1)]
    exact ⟨_, _, ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) hrej rfl (ExS.ret (EvE.const _)))),
      rfl, rfl⟩
  | false =>
    obtain ⟨he, hlt, hr, hround⟩ := hin rfl
    have hc := cast_ok hx he hr
    have g2 := ExS.ite (p := Gen.prog) (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
      (bc := false) hrej rfl ExS.skip
    have g3 := ExS.set (i := 3) (EvE.f64ToInt (EvE.var (p := Gen.prog) (i := 2)
      (s := ⟨lc.upd 2 (.f64 (b64Bits x)), m, false⟩) (by simp [Locals.upd])) hc)
    generalize hz : signedNat x.sign (magTrunc x.exp x.mant) = z at *
    have hne := back_ne (lc := (lc.upd 2 (.f64 (b64Bits x))).upd 3 (.int t (t.wrap z))) (m := m)
      hz hround hx he hlt (by simp [Locals.upd]) (by simp [Locals.upd])
    by_cases hi : IsIntMag x.exp x.mant
    · have hst : store m (.int t) (.ptr q qo) (.int t (t.wrap z)) =
          .ok (m.upd q (splice qblk qo (encodeLE w (t.wrap z)))) := by
        have hl : qo + (encodeLE w (t.wrap z)).length ≤ qblk.length := by
          rw [encodeLE_length]; exact hqo
        simp only [store, if_true, hw, writeBytes, hq, hl]; rfl
      rw [if_pos ⟨rfl, hi⟩]
      refine ⟨_, _, ExS.seq g1 (ExS.seq g2 (ExS.seq g3 (ExS.seq
        (ExS.ite (bc := false) (by simpa [hi] using hne) rfl ExS.skip)
        (ExS.seq (ExS.store (EvE.var (by simp [Locals.upd, h1]))
          (EvE.var (by simp [Locals.upd])) rfl hst) (ExS.ret (EvE.const _)))))), rfl, rfl⟩
    · rw [if_neg (by simp [hi])]
      exact ⟨_, _, ExS.seq g1 (ExS.seq g2 (ExS.seq g3 (ExS.seq_ret
        (ExS.ite (bc := true) (by simpa [hi] using hne) rfl (ExS.ret (EvE.const _)))))), rfl, rfl⟩

private def notNumE : Expr :=
  .lor (.un .lnot IntTy.i32 (.call 116 [(.var 0)])) (.un .lnot IntTy.i32 (.var 1))
private def nRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))
private def nRet1 : Stmt := .ret (some (.const (.int IntTy.i32 1)))

private theorem notNum_ev {lc : Locals} {m : Mem} {p : Val} {ov : Option Value} {q qo : Nat}
    (h0 : lc 0 = some p) (h1 : lc 1 = some (.ptr q qo)) (h : OptValAt m p ov) :
    EvE Gen.prog ⟨lc, m, false⟩ notNumE (boolVal (!(ov.any isNumV))) := by
  have := ev_lor (ev_lnot (is_number_ev (s := ⟨lc, m, false⟩) (EvE.var h0) h))
    (fun _ => evLnotPtr (EvE.var h1))
  unfold notNumE; simpa using this

private theorem store_ok {m : Mem} {t : IntTy} {q qo w n : Nat} {qblk : Block}
    (hq : m q = some qblk) (hw : t.bytes = w) (hqo : qo + w ≤ qblk.length) :
    store m (.int t) (.ptr q qo) (.int t n) = .ok (m.upd q (splice qblk qo (encodeLE w n))) := by
  have hl : qo + (encodeLE w n).length ≤ qblk.length := by rw [encodeLE_length]; exact hqo
  simp only [store, if_true, hw, writeBytes, hq, hl]; rfl

private def i32MinE : Expr :=
  .bin .sub (some IntTy.i32) (.un .neg IntTy.i32 (.const (.int IntTy.i32 2147483647)))
    (.const (.int IntTy.i32 1))

private theorem i32Min_ev (s : State) : EvE Gen.prog s i32MinE (.int IntTy.i32 2147483648) :=
  EvE.bin (EvE.un (EvE.const _) (v := .int IntTy.i32 2147483649) (by rfl)) (EvE.const _) (by rfl)

private theorem key_i32Min : f64Key (f64OfInt (-2147483648)) = -4746794007248502784 ∧
    f64Key (f64OfInt 2147483647) = 4746794007244308480 := by decide +kernel

private def rej32 : Expr :=
  .lor (.lor (.un .lnot IntTy.i32 (.call 115 [(.var 2)]))
      (.bin .lt none (.var 2) (.f64OfInt i32MinE)))
    (.bin .gt none (.var 2) (.f64OfInt (.const (.int IntTy.i32 2147483647))))

private def rej32B (x : Binary64) : Bool :=
  !decide (x.exp ≠ 2047) || decide (f64Key (b64Bits x) < -4746794007248502784) ||
    decide (f64Key (b64Bits x) > 4746794007244308480)

private theorem rej32_ev {lc : Locals} {m : Mem} {x : Binary64} (hx : FitsF64 x)
    (h2 : lc 2 = some (.f64 (b64Bits x))) :
    EvE Gen.prog ⟨lc, m, false⟩ rej32 (boolVal (rej32B x)) := by
  have hfin := ev_lnot (isfinite_ev (s := ⟨lc, m, false⟩) hx (EvE.var h2))
  unfold rej32 rej32B
  refine ev_lor (ev_lor hfin (fun hf => ?_)) (fun hf => ?_)
  · have he : x.exp ≠ 2047 := by simpa using hf
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, false⟩) (EvE.var h2)
      (EvE.f64OfInt (i32Min_ev _) (v := .f64 (f64OfInt (-2147483648))) (by rfl))
      (evalBin_f64 (f64IsNaN_b64Bits hx he) (f64IsNaN_f64OfInt _ (by decide))).1
    rwa [key_i32Min.1] at h
  · have he : x.exp ≠ 2047 := by
      intro h'; simp [h'] at hf
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, false⟩) (EvE.var h2)
      (EvE.f64OfInt (EvE.const (.int IntTy.i32 2147483647)) (v := .f64 (f64OfInt 2147483647)) (by rfl))
      (evalBin_f64 (f64IsNaN_b64Bits hx he) (f64IsNaN_f64OfInt _ (by decide))).2.1
    rwa [key_i32Min.2] at h

/-- For a real, the C range test and integrality test together decide
    `toInt32?`. -/
private theorem toInt32?_real {x : Binary64} (hx : FitsF64 x) :
    (toInt32? (.real x)).map IntTy.i32.wrap =
      if rej32B x = false ∧ IsIntMag x.exp x.mant then
        some (IntTy.i32.wrap (signedNat x.sign (magTrunc x.exp x.mant))) else none := by
  have hr : rej32B x = false ↔ x.exp ≠ 2047 ∧
      ¬ signedNat x.sign (x.exp * 2 ^ 52 + x.mant) < -4746794007248502784 ∧
      ¬ signedNat x.sign (x.exp * 2 ^ 52 + x.mant) > 4746794007244308480 := by
    simp [rej32B, f64Key_b64Bits hx, and_assoc]
  unfold toInt32? intValue?
  simp only [realInt?_eq hx]
  by_cases hi : x.exp ≠ 2047 ∧ IsIntMag x.exp x.mant
  · rw [if_pos hi]
    have h1 := mag_i32_max (e := x.exp) hx.2
    have h2 := mag_i32_min (e := x.exp) hx.2
    have hiff : (-2147483648 ≤ signedNat x.sign (magTrunc x.exp x.mant) ∧
        signedNat x.sign (magTrunc x.exp x.mant) ≤ 2147483647) ↔ rej32B x = false := by
      rw [hr]
      have h1b := h1.2 hi.2
      have h2b := h2.2 hi.2
      have h1a := h1.1
      have h2a := h2.1
      unfold signedNat
      cases x.sign
      · simp only [Bool.false_eq_true, if_false]
        constructor
        · intro h; exact ⟨hi.1, by omega, by have := h1b (by omega); omega⟩
        · intro h; have := h1a (by omega); omega
      · simp only [if_true]
        constructor
        · intro h; exact ⟨hi.1, by have := h2b (by omega); omega, by omega⟩
        · intro h; have := h2a (by omega); omega
    by_cases hc : rej32B x = false
    · rw [if_pos ⟨hc, hi.2⟩]
      simp [Option.filter, hiff.mpr hc]
    · rw [if_neg (by simp [hc])]
      have : ¬ (-2147483648 ≤ signedNat x.sign (magTrunc x.exp x.mant) ∧
        signedNat x.sign (magTrunc x.exp x.mant) ≤ 2147483647) := fun h => hc (hiff.mp h)
      simp [Option.filter, this]
  · rw [if_neg hi, if_neg (fun h => hi ⟨(hr.mp h.1).1, h.2⟩)]; rfl

/-- **`tg3__json_number_to_int32`** accepts exactly the integer-valued numbers
    in range and stores that integer; otherwise memory is unchanged. -/
theorem number_to_int32_exs {m : Mem} {p : Val} {ov : Option Value} {q qo : Nat} {qblk : Block}
    (h : OptValAt m p ov) (hfit : ∀ v ∈ ov, NumFits v)
    (hq : m q = some qblk) (hqo : qo + 4 ≤ qblk.length) :
    ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .ptr q qo], m, false⟩
        Gen.tg3__json_number_to_int32.body (.ret (some r)) s' ∧
      NarrowPost m q qo 4 qblk ((ov.bind toInt32?).map IntTy.i32.wrap) r s'.mem := by
  change ∃ r s', ExS Gen.prog _ (.seq (.ite notNumE nRet0 .skip)
    (.seq (.ite (vfTypeEq 2)
        (.seq (.ite (.lor (.bin .lt (some IntTy.i64) intE (.cast IntTy.i64 i32MinE))
            (.bin .gt (some IntTy.i64) intE (.cast IntTy.i64 (.const (.int IntTy.i32 2147483647)))))
          nRet0 .skip)
          (.seq (.store (.int IntTy.i32) (.var 1) (.cast IntTy.i32 intE)) nRet1)) .skip)
      (narrowReal IntTy.i32 rej32))) _ s' ∧ _
  generalize hlc : frameLocals [0, 1] [p, .ptr q qo] = lc
  have h0 : lc 0 = some p := by rw [← hlc]; rfl
  have h1 : lc 1 = some (.ptr q qo) := by rw [← hlc]; rfl
  have hn := notNum_ev h0 h1 h
  by_cases hnum : ov.any isNumV = true
  · cases ov with
    | none => simp at hnum
    | some v =>
      have g0 := ExS.ite (p := Gen.prog) (a := nRet0) (b := .skip) (bc := false)
        (by simpa [hnum] using hn) rfl ExS.skip
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      have t2 := valAt_typeEq (ro := false) h0 hv 2 (by omega)
      have hfv := hfit v rfl
      cases v with
      | int n =>
        have hfv' : -9223372036854775808 ≤ n ∧ n < 9223372036854775808 := hfv
        have hwr := td_i64_toInt_wrap n hfv'.1 hfv'.2
        have he := int_ev (ro := false) h0 hv
        have hrng := ev_lor (EvE.bin he (EvE.cast (i32Min_ev _)
            (v := .int IntTy.i64 18446744071562067968) (by rfl)) (evalBin_lt_i64_gen _ _))
          (fun _ => EvE.bin he (EvE.cast (EvE.const (.int IntTy.i32 2147483647))
            (v := .int IntTy.i64 2147483647) (by rfl)) (evalBin_gt_i64_gen _ _))
        rw [hwr, show IntTy.toInt IntTy.i64 18446744071562067968 = -2147483648 by rfl,
          show IntTy.toInt IntTy.i64 2147483647 = 2147483647 by rfl] at hrng
        by_cases hr : -2147483648 ≤ n ∧ n ≤ 2147483647
        · have hcast : evalCast IntTy.i32 (.int IntTy.i64 (IntTy.i64.wrap n)) =
              .ok (.int IntTy.i32 (IntTy.i32.wrap n)) := by
            simp only [evalCast, hwr]; rfl
          refine ⟨_, _, ExS.seq g0 (ExS.seq_ret (ExS.ite (bc := true) t2 rfl
            (ExS.seq (ExS.ite (bc := false) (by
              rw [show (decide (n < -2147483648) || decide (n > 2147483647)) = false by
                simp; omega] at hrng
              exact hrng) rfl ExS.skip)
              (ExS.seq (ExS.store (EvE.var h1) (EvE.cast he hcast) rfl
                (store_ok hq rfl hqo)) (ExS.ret (EvE.const _)))))), ?_⟩
          simp [toInt32?, intValue?, Option.filter, hr, NarrowPost]
          exact ⟨rfl, rfl⟩
        · refine ⟨_, _, ExS.seq g0 (ExS.seq_ret (ExS.ite (bc := true) t2 rfl
            (ExS.seq_ret (ExS.ite (bc := true) (by
              rw [show (decide (n < -2147483648) || decide (n > 2147483647)) = true by
                simp; omega] at hrng
              exact hrng) rfl (ExS.ret (EvE.const _)))))), ?_⟩
          simp [toInt32?, intValue?, Option.filter, hr, NarrowPost]
          rfl
      | real x =>
        have hx : FitsF64 x := hfv
        obtain ⟨r, s', hs, hp⟩ := narrowReal_exs (t := IntTy.i32) (w := 4) h0 h1 hv hx hq hqo rfl
          (rej32_ev hx (by simp [Locals.upd])) (by
            intro hr
            simp only [rej32B, f64Key_b64Bits hx, Bool.or_eq_false_iff, Bool.not_eq_false',
              decide_eq_true_eq, decide_eq_false_iff_not] at hr
            have h1 := (mag_i32_max (e := x.exp) hx.2).1
            have h2 := (mag_i32_min (e := x.exp) hx.2).1
            have hb : -2147483648 ≤ signedNat x.sign (magTrunc x.exp x.mant) ∧
                signedNat x.sign (magTrunc x.exp x.mant) ≤ 2147483647 ∧
                magTrunc x.exp x.mant < 2 ^ 64 := by
              obtain ⟨⟨_, ha⟩, hb⟩ := hr
              unfold signedNat at ha hb ⊢
              cases hs : x.sign
              · simp only [hs, Bool.false_eq_true, if_false] at ha hb ⊢
                have := h1 (by omega); omega
              · simp only [hs, if_true] at ha hb ⊢
                have := h2 (by omega); omega
            refine ⟨hr.1.1, hb.2.2, ?_, sx_i32_toInt_wrap _ hb.1 (by omega)⟩
            simp only [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.i32, if_true,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by simpa using hb.1, by have := hb.2.1; simp; omega⟩)
        refine ⟨r, s', ExS.seq g0 (ExS.seq (ExS.ite (bc := false) t2 rfl ExS.skip) hs), ?_⟩
        rw [Option.bind_some, toInt32?_real hx]; exact hp
      | _ => simp [isNumV] at hnum
  · have hnum' : ov.any isNumV = false := by simpa using hnum
    refine ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (by simpa [hnum'] using hn) rfl
      (ExS.ret (EvE.const _))), ?_⟩
    have : ov.bind toInt32? = none := by
      cases ov with
      | none => rfl
      | some v => cases v <;> first | rfl | simp [isNumV] at hnum'
    rw [this]; exact ⟨rfl, rfl⟩

private def rejU64 : Expr :=
  .lor (.lor (.un .lnot IntTy.i32 (.call 115 [(.var 2)])) (.bin .lt none (.var 2) (.const (.f64 0))))
    (.bin .gt none (.var 2) (.var 4))

private def rejU64B (x : Binary64) : Bool :=
  !decide (x.exp ≠ 2047) || decide (f64Key (b64Bits x) < 0) ||
    decide (f64Key (b64Bits x) > 4895412794951729151)

private theorem u64Max_facts : f64IsNaN 4895412794951729151 = false ∧
    f64Key 4895412794951729151 = 4895412794951729151 ∧ f64IsNaN 0 = false ∧ f64Key 0 = 0 := by
  decide +kernel

private theorem rejU64_ev {lc : Locals} {m : Mem} {x : Binary64} (hx : FitsF64 x)
    (h2 : lc 2 = some (.f64 (b64Bits x))) (h4 : lc 4 = some (.f64 4895412794951729151)) :
    EvE Gen.prog ⟨lc, m, false⟩ rejU64 (boolVal (rejU64B x)) := by
  have hfin := ev_lnot (isfinite_ev (s := ⟨lc, m, false⟩) hx (EvE.var h2))
  unfold rejU64 rejU64B
  refine ev_lor (ev_lor hfin (fun hf => ?_)) (fun hf => ?_)
  · have he : x.exp ≠ 2047 := by simpa using hf
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, false⟩) (EvE.var h2) (EvE.const (.f64 0))
      (evalBin_f64 (f64IsNaN_b64Bits hx he) u64Max_facts.2.2.1).1
    rwa [u64Max_facts.2.2.2] at h
  · have he : x.exp ≠ 2047 := by
      intro h'; simp [h'] at hf
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, false⟩) (EvE.var h2) (EvE.var h4)
      (evalBin_f64 (f64IsNaN_b64Bits hx he) u64Max_facts.1).2.1
    rwa [u64Max_facts.2.1] at h

private theorem rejU64B_false {x : Binary64} (hx : FitsF64 x) :
    rejU64B x = false ↔ x.exp ≠ 2047 ∧ (x.sign = true → x.exp * 2 ^ 52 + x.mant = 0) ∧
      magTrunc x.exp x.mant < 2 ^ 64 := by
  rw [← mag_u64_max hx.2]
  simp only [rejU64B, f64Key_b64Bits hx, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not]
  generalize x.exp * 2 ^ 52 + x.mant = a
  unfold signedNat
  cases hs : x.sign
  · simp only [Bool.false_eq_true, if_false, and_assoc]
    constructor
    · intro ⟨h1, _, h2⟩; exact ⟨h1, fun h => by simp at h, by omega⟩
    · intro ⟨h1, _, h2⟩; exact ⟨h1, by omega, by omega⟩
  · simp only [if_true, and_assoc]
    constructor
    · intro ⟨h1, h3, h2⟩; exact ⟨h1, fun _ => by omega, by omega⟩
    · intro ⟨h1, h3, h2⟩; have := h3 trivial; exact ⟨h1, by omega, by omega⟩

/-- An accepted real is `+0`, `-0` or positive, so its truncation is its magnitude. -/
private theorem signedNat_accepted {x : Binary64} (hx : FitsF64 x) (h : rejU64B x = false) :
    signedNat x.sign (magTrunc x.exp x.mant) = (magTrunc x.exp x.mant : Int) := by
  obtain ⟨_, h2, _⟩ := (rejU64B_false hx).mp h
  unfold signedNat
  split
  · rename_i hs
    have h0 := h2 hs
    have he : x.exp = 0 := by omega
    simp [he, magTrunc]
  · rfl

private theorem u64_wrap_nat {a : Nat} (h : a < 2 ^ 64) : IntTy.u64.wrap (a : Int) = a := by
  simp only [IntTy.wrap, IntTy.modulus, IntTy.u64]; omega

private theorem toUInt64?_real {x : Binary64} (hx : FitsF64 x) :
    toUInt64? (.real x) =
      if rejU64B x = false ∧ IsIntMag x.exp x.mant then
        some (IntTy.u64.wrap (signedNat x.sign (magTrunc x.exp x.mant))) else none := by
  unfold toUInt64? intValue?
  simp only [realInt?_eq hx]
  by_cases hc : rejU64B x = false ∧ IsIntMag x.exp x.mant
  · have hf := (rejU64B_false hx).mp hc.1
    rw [if_pos hc, if_pos ⟨hf.1, hc.2⟩, signedNat_accepted hx hc.1, u64_wrap_nat hf.2.2]
    have : (magTrunc x.exp x.mant : Int) < 18446744073709551616 := by have := hf.2.2; omega
    simp [Option.filter, this]
  · rw [if_neg hc]
    by_cases hi : x.exp ≠ 2047 ∧ IsIntMag x.exp x.mant
    · rw [if_pos hi]
      have : ¬ (0 ≤ signedNat x.sign (magTrunc x.exp x.mant) ∧
          signedNat x.sign (magTrunc x.exp x.mant) < 18446744073709551616) := by
        intro ⟨h1, h2⟩
        refine hc ⟨(rejU64B_false hx).mpr ⟨hi.1, fun hs => magTrunc_eq_zero hx.2 hi.2 ?_, ?_⟩, hi.2⟩
        · simp only [signedNat, hs, if_true] at h1; omega
        · cases hs : x.sign <;> simp only [signedNat, hs, if_true, Bool.false_eq_true, if_false] at h1 h2 <;> omega
      simp [Option.filter, this]
    · rw [if_neg hi]; rfl

/-- **`tg3__json_number_to_uint64`** accepts exactly the integer-valued numbers
    in `[0, 2^64)` and stores that integer; otherwise memory is unchanged. -/
theorem number_to_uint64_exs {m : Mem} {p : Val} {ov : Option Value} {q qo : Nat} {qblk : Block}
    (h : OptValAt m p ov) (hfit : ∀ v ∈ ov, NumFits v)
    (hq : m q = some qblk) (hqo : qo + 8 ≤ qblk.length) :
    ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .ptr q qo], m, false⟩
        Gen.tg3__json_number_to_uint64.body (.ret (some r)) s' ∧
      NarrowPost m q qo 8 qblk (ov.bind toUInt64?) r s'.mem := by
  change ∃ r s', ExS Gen.prog _ (.seq (.set 4 (.const (.f64 4895412794951729151)))
    (.seq (.ite notNumE nRet0 .skip)
    (.seq (.ite (vfTypeEq 2)
        (.seq (.ite (.bin .lt (some IntTy.i64) intE (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
          nRet0 .skip)
          (.seq (.store (.int IntTy.u64) (.var 1) (.cast IntTy.u64 intE)) nRet1)) .skip)
      (narrowReal IntTy.u64 rejU64)))) _ s' ∧ _
  have gs := ExS.set (p := Gen.prog) (s := ⟨frameLocals [0, 1] [p, .ptr q qo], m, false⟩)
    (i := 4) (EvE.const (.f64 4895412794951729151))
  simp only at gs
  have h0 : ((frameLocals [0, 1] [p, .ptr q qo]).upd 4 (.f64 4895412794951729151)) 0 = some p := rfl
  have h1 : ((frameLocals [0, 1] [p, .ptr q qo]).upd 4 (.f64 4895412794951729151)) 1 =
    some (.ptr q qo) := rfl
  have h4 : ((frameLocals [0, 1] [p, .ptr q qo]).upd 4 (.f64 4895412794951729151)) 4 =
    some (.f64 4895412794951729151) := by simp [Locals.upd]
  generalize ((frameLocals [0, 1] [p, .ptr q qo]).upd 4 (.f64 4895412794951729151)) = lc at *
  have hn := notNum_ev h0 h1 h
  by_cases hnum : ov.any isNumV = true
  · cases ov with
    | none => simp at hnum
    | some v =>
      have g0 := ExS.ite (p := Gen.prog) (a := nRet0) (b := .skip) (bc := false)
        (by simpa [hnum] using hn) rfl ExS.skip
      obtain ⟨b, o, ids, rfl, hv⟩ := h
      have t2 := valAt_typeEq (ro := false) h0 hv 2 (by omega)
      have hfv := hfit v rfl
      cases v with
      | int n =>
        have hfv' : -9223372036854775808 ≤ n ∧ n < 9223372036854775808 := hfv
        have hwr := td_i64_toInt_wrap n hfv'.1 hfv'.2
        have he := int_ev (ro := false) h0 hv
        have hrng := EvE.bin he (EvE.cast (EvE.const (.int IntTy.i32 0))
            (v := .int IntTy.i64 0) (by rfl)) (evalBin_lt_i64_gen _ _)
        rw [hwr, show IntTy.toInt IntTy.i64 0 = 0 by rfl] at hrng
        by_cases hr : 0 ≤ n
        · have hcast : evalCast IntTy.u64 (.int IntTy.i64 (IntTy.i64.wrap n)) =
              .ok (.int IntTy.u64 (IntTy.u64.wrap n)) := by
            simp only [evalCast, hwr]; rfl
          have hw : IntTy.u64.wrap n = n.toNat := by
            have := u64_wrap_nat (a := n.toNat) (by omega)
            rwa [Int.toNat_of_nonneg hr] at this
          refine ⟨_, _, ExS.seq gs (ExS.seq g0 (ExS.seq_ret (ExS.ite (bc := true) t2 rfl
            (ExS.seq (ExS.ite (bc := false) (by
              rw [show decide (n < 0) = false by simp; omega] at hrng
              exact hrng) rfl ExS.skip)
              (ExS.seq (ExS.store (EvE.var h1) (EvE.cast he hcast) rfl
                (store_ok hq rfl hqo)) (ExS.ret (EvE.const _))))))), ?_⟩
          have hlt : n < 18446744073709551616 := by omega
          simp only [Option.bind_some, toUInt64?, intValue?, Option.filter, hr, hlt, and_self,
            decide_true, if_true, Option.map_some, NarrowPost, hw]
          exact ⟨rfl, rfl⟩
        · refine ⟨_, _, ExS.seq gs (ExS.seq g0 (ExS.seq_ret (ExS.ite (bc := true) t2 rfl
            (ExS.seq_ret (ExS.ite (bc := true) (by
              rw [show decide (n < 0) = true by simp; omega] at hrng
              exact hrng) rfl (ExS.ret (EvE.const _))))))), ?_⟩
          simp [toUInt64?, intValue?, Option.filter, hr, NarrowPost]
          rfl
      | real x =>
        have hx : FitsF64 x := hfv
        obtain ⟨r, s', hs, hp⟩ := narrowReal_exs (t := IntTy.u64) (w := 8) h0 h1 hv hx hq hqo rfl
          (rejU64_ev hx (by simp [Locals.upd]) (by simp [Locals.upd, h4])) (by
            intro hr
            have hf := (rejU64B_false hx).mp hr
            rw [signedNat_accepted hx hr]
            refine ⟨hf.1, hf.2.2, ?_, ?_⟩
            · have := hf.2.2
              simp only [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.u64, IntTy.modulus,
                Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq]
              omega
            · rw [u64_wrap_nat hf.2.2]; rfl)
        refine ⟨r, s', ExS.seq gs (ExS.seq g0 (ExS.seq (ExS.ite (bc := false) t2 rfl ExS.skip) hs)), ?_⟩
        rw [Option.bind_some, toUInt64?_real hx]; exact hp
      | _ => simp [isNumV] at hnum
  · have hnum' : ov.any isNumV = false := by simpa using hnum
    refine ⟨_, _, ExS.seq gs (ExS.seq_ret (ExS.ite (bc := true) (by simpa [hnum'] using hn) rfl
      (ExS.ret (EvE.const _)))), ?_⟩
    have : ov.bind toUInt64? = none := by
      cases ov with
      | none => rfl
      | some v => cases v <;> first | rfl | simp [isNumV] at hnum'
    rw [this]; exact ⟨rfl, rfl⟩

end GlTF.C.Proofs
