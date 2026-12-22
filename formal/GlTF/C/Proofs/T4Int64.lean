/-
  T4: `tg3json__parse_int64_span` refines `Json.parseInt64Span`.
-/
import GlTF.C.Proofs.T4SkipWs
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- `(unsigned)(*p - '0')` for the byte `c`. -/
def digitRaw (c : UInt8) : Nat := IntTy.u32.wrap (IntTy.i8.toInt c.toNat - 48)

theorem digitRaw_le (c : UInt8) : digitRaw c ≤ 9 ↔ isDigit c = true := by
  have hc := UInt8.toNat_lt c
  simp only [digitRaw, isDigit, IntTy.wrap, IntTy.toInt, IntTy.i8, IntTy.u32, IntTy.modulus,
    decide_eq_true_eq]
  split <;> omega

theorem digitRaw_val {c : UInt8} (h : isDigit c = true) : digitRaw c = digitVal c := by
  have hc := UInt8.toNat_lt c
  simp only [isDigit, decide_eq_true_eq] at h
  simp only [digitRaw, digitVal, IntTy.wrap, IntTy.toInt, IntTy.i8, IntTy.u32, IntTy.modulus]
  split <;> omega

theorem i32_toInt_wrap (z : Int) (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    IntTy.i32.toInt (IntTy.i32.wrap z) = z := by
  simp only [IntTy.toInt, IntTy.wrap, IntTy.i32, IntTy.modulus]
  split <;> simp_all <;> omega

theorem i8_toInt_range (n : Nat) (hn : n < 256) :
    -128 ≤ IntTy.i8.toInt n ∧ IntTy.i8.toInt n ≤ 127 := by
  simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
  split <;> simp_all <;> omega

def i64DigitE : Expr :=
  .cast ⟨32, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.var 3)))
    (.const (.int ⟨32, true⟩ 48)))

theorem evDigit {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk) (ho : off < blk.length)
    (hc : blk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ i64DigitE (.int IntTy.u32 (digitRaw c)) := by
  have hcl := UInt8.toNat_lt c
  have hl : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int ⟨8, true⟩) (.var 3)) (.int IntTy.i8 c.toNat) :=
    EvE.load (EvE.var h3) (load_i8_byte m pb blk off c hm ho hc)
  unfold i64DigitE
  refine EvE.cast (va := .int IntTy.i32 (IntTy.i32.wrap (IntTy.i8.toInt c.toNat - 48)))
    (EvE.bin (EvE.cast hl rfl) (EvE.const _) ?_) ?_
  · obtain ⟨r1, r2⟩ := i8_toInt_range c.toNat hcl
    have e1 := i32_toInt_wrap (IntTy.i8.toInt c.toNat) (by omega) (by omega)
    have e2 : IntTy.i32.toInt 48 = 48 := rfl
    have hin : IntTy.i32.inRange (IntTy.i8.toInt c.toNat - 48) = true := by
      simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.i32]; omega
    simp only [IntTy.i32] at e1 e2 hin
    simp only [evalBin, isPtr, evalBinInt, binInt, intOf, arith]
    simp [e1, e2, hin]; exact ⟨rfl, rfl⟩
  · simp only [evalCast, digitRaw, IntTy.wrap, IntTy.toInt, IntTy.i8, IntTy.i32, IntTy.u32,
      IntTy.modulus]
    split <;> split <;> simp <;> omega

theorem digitRaw_lt (c : UInt8) : digitRaw c < 4294967296 := by
  simp only [digitRaw, IntTy.wrap, IntTy.u32, IntTy.modulus]; omega

theorem evalBin_div_u64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) (hb0 : b ≠ 0) :
    evalBin .div (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a / b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hb0]

theorem evalBin_mul_u64 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .mul (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 ((a * b) % 18446744073709551616)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evPtrLt {s : State} {a b : Expr} {pb x y : Nat}
    (ha : EvE Gen.prog s a (.ptr pb x)) (hb : EvE Gen.prog s b (.ptr pb y)) :
    EvE Gen.prog s (.bin .lt none a b) (boolVal (decide (x < y))) :=
  EvE.bin ha hb (by simp [evalBin, isPtr, ptrRel])

theorem evPtrGe {s : State} {a b : Expr} {pb x y : Nat}
    (ha : EvE Gen.prog s a (.ptr pb x)) (hb : EvE Gen.prog s b (.ptr pb y)) :
    EvE Gen.prog s (.bin .ge none a b) (boolVal (decide (x ≥ y))) :=
  EvE.bin ha hb (by simp [evalBin, isPtr, ptrRel])

theorem evCastU64ofU32 {s : State} {a : Expr} {x : Nat} (ha : EvE Gen.prog s a (.int IntTy.u32 x))
    (hx : x < 4294967296) : EvE Gen.prog s (.cast ⟨64, false⟩ a) (.int IntTy.u64 x) :=
  EvE.cast ha (by simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus]; omega)

def i64R0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def i64G1 : Stmt :=
  .ite (.bin .gt (some ⟨32, false⟩) (.var 7) (.const (.int ⟨32, false⟩ 9))) i64R0 .skip
def i64G2 : Stmt :=
  .ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.bin .div (some ⟨64, false⟩)
    (.bin .sub (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.var 7)))
    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))) i64R0 .skip
def i64U : Stmt :=
  .set 4 (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 4)
    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))) (.cast ⟨64, false⟩ (.var 7)))
def i64P : Stmt := .set 3 (.field (.var 3) 1)
def i64Body : Stmt :=
  .ite (.bin .lt none (.var 3) (.var 1))
    (.seq (.set 7 i64DigitE) (.seq i64G1 (.seq i64G2 (.seq i64U i64P)))) .brk

theorem i64_loop_eq : Gen.tg3json__parse_int64_span_loop0 = .loop i64Body .skip := rfl

/-- The digit loop computes `spanLoop`; a `none` is the C function's `return 0`. -/
theorem i64_loop (m : Mem) (pb e : Nat) (blk : Block) (hm : m pb = some blk)
    (hb : e ≤ blk.length) (limit : Nat) (hlim : limit < 18446744073709551616) (hl9 : 9 ≤ limit) :
    ∀ (r off acc : Nat) (lc : Locals), r = e - off → off ≤ e → acc ≤ limit →
      lc 1 = some (.ptr pb e) → lc 3 = some (.ptr pb off) → lc 4 = some (.int IntTy.u64 acc) →
      lc 5 = some (.int IntTy.u64 limit) →
      match spanLoop limit acc (List.take (e - off) (List.drop off blk)) with
      | none => ∃ l', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_int64_span_loop0
          (.ret (some (.int IntTy.i32 0))) ⟨l', m, false⟩
      | some v => ∃ l', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_int64_span_loop0
          .normal ⟨l', m, false⟩ ∧ l' 4 = some (.int IntTy.u64 v) ∧ l' 2 = lc 2 ∧ l' 6 = lc 6 := by
  intro r
  induction r with
  | zero =>
    intro off acc lc hr hle hacc h1 h3 h4 h5
    have hoe : off = e := by omega
    subst hoe
    simp only [Nat.sub_self, List.take_zero, spanLoop]
    refine ⟨lc, ?_, h4, rfl, rfl⟩
    rw [i64_loop_eq]
    refine ExS.loop_brk (ExS.ite (bc := false) ?_ (truthy_boolVal false) ExS.brk)
    simpa using evPtrLt (s := ⟨lc, m, false⟩) (EvE.var h3) (EvE.var h1)
  | succ k ih =>
    intro off acc lc hr hle hacc h1 h3 h4 h5
    have hlt : off < e := by omega
    have hol : off < blk.length := by omega
    let c : UInt8 := blk[off]'hol
    have hc : blk[off]? = some c := List.getElem?_eq_getElem hol
    rw [sw_slice_step blk off e hlt hb c hc]
    have hcond : EvE Gen.prog ⟨lc, m, false⟩ (.bin .lt none (.var 3) (.var 1)) (boolVal true) := by
      simpa [hlt] using evPtrLt (s := ⟨lc, m, false⟩) (EvE.var h3) (EvE.var h1)
    have hset7 : ExS Gen.prog ⟨lc, m, false⟩ (.set 7 i64DigitE) .normal
        ⟨lc.upd 7 (.int IntTy.u32 (digitRaw c)), m, false⟩ := ExS.set (evDigit h3 hm hol hc)
    let l7 := lc.upd 7 (.int IntTy.u32 (digitRaw c))
    have l77 : l7 7 = some (.int IntTy.u32 (digitRaw c)) := by simp [l7, Locals.upd]
    have l74 : l7 4 = some (.int IntTy.u64 acc) := by simp [l7, Locals.upd, h4]
    have l75 : l7 5 = some (.int IntTy.u64 limit) := by simp [l7, Locals.upd, h5]
    have l73 : l7 3 = some (.ptr pb off) := by simp [l7, Locals.upd, h3]
    have hg1 : EvE Gen.prog ⟨l7, m, false⟩
        (.bin .gt (some ⟨32, false⟩) (.var 7) (.const (.int ⟨32, false⟩ 9)))
        (boolVal (decide (digitRaw c > 9))) :=
      EvE.bin (EvE.var l77) (EvE.const _) (evalBin_gt_u32 _ 9 (digitRaw_lt c) (by decide))
    have hret0 : ∀ l : Locals, ExS Gen.prog ⟨l, m, false⟩ i64R0 (.ret (some (.int IntTy.i32 0)))
        ⟨l, m, false⟩ := fun l => ExS.ret (EvE.const _)
    cases hdig : isDigit c with
    | false =>
      simp only [spanLoop, hdig]
      have hgt : digitRaw c > 9 := by
        apply Nat.lt_of_not_le
        intro h; have := (digitRaw_le c).mp h; rw [hdig] at this; cases this
      refine ⟨l7, ?_⟩
      rw [i64_loop_eq]
      refine ExS.loop_ret (ExS.ite (bc := true) hcond (truthy_boolVal true) ?_)
      refine ExS.seq hset7 (ExS.seq_ret ?_)
      exact ExS.ite (bc := true) (gcond hg1 hgt) (truthy_boolVal true) (hret0 l7)
    | true =>
      have hd := digitRaw_val hdig
      have hd9 : digitVal c ≤ 9 := by have := digitVal_lt hdig; omega
      have hg1f : ExS Gen.prog ⟨l7, m, false⟩ i64G1 .normal ⟨l7, m, false⟩ :=
        ExS.ite (bc := false) (gcond' hg1 (by omega)) (truthy_boolVal false) ExS.skip
      have hd64 : EvE Gen.prog ⟨l7, m, false⟩ (.cast ⟨64, false⟩ (.var 7))
          (.int IntTy.u64 (digitVal c)) := by
        rw [← hd]; exact evCastU64ofU32 (EvE.var l77) (digitRaw_lt c)
      have h10 : EvE Gen.prog ⟨l7, m, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))
          (.int IntTy.u64 10) := evCastU64ofU32 (EvE.const _) (by decide)
      have hsub := aevSubU64 (EvE.var (s := ⟨l7, m, false⟩) (i := 5) l75) hd64 hlim (by omega) (by omega)
      have hdiv : EvE Gen.prog ⟨l7, m, false⟩ (.bin .div (some ⟨64, false⟩)
          (.bin .sub (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.var 7)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))
          (.int IntTy.u64 ((limit - digitVal c) / 10)) :=
        EvE.bin hsub h10 (evalBin_div_u64 _ 10 (by omega) (by decide) (by decide))
      have hg2 := aevGtU64 (EvE.var (s := ⟨l7, m, false⟩) (i := 4) l74) hdiv (by omega) (by omega)
      have hstep : spanLoop limit acc (c :: List.take (e - (off + 1)) (List.drop (off + 1) blk)) =
          if acc ≤ (limit - digitVal c) / 10 then
            spanLoop limit (acc * 10 + digitVal c) (List.take (e - (off + 1)) (List.drop (off + 1) blk))
          else none := by
        simp only [spanLoop, hdig, if_true]
      rw [hstep]
      by_cases hok : acc ≤ (limit - digitVal c) / 10
      · rw [if_pos hok]
        have hacc' : acc * 10 + digitVal c ≤ limit := by
          have := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp hok; omega
        have hg2f : ExS Gen.prog ⟨l7, m, false⟩ i64G2 .normal ⟨l7, m, false⟩ :=
          ExS.ite (bc := false) (gcond' hg2 (by omega)) (truthy_boolVal false) ExS.skip
        have hmul : EvE Gen.prog ⟨l7, m, false⟩ (.bin .mul (some ⟨64, false⟩) (.var 4)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))) (.int IntTy.u64 (acc * 10)) := by
          have := EvE.bin (EvE.var (s := ⟨l7, m, false⟩) (i := 4) l74) h10 (evalBin_mul_u64 acc 10 (by omega) (by decide))
          rwa [Nat.mod_eq_of_lt (by omega)] at this
        have hadd := aevAddU64 hmul hd64 (by omega) (by omega) (by omega)
        have hu : ExS Gen.prog ⟨l7, m, false⟩ i64U .normal
            ⟨l7.upd 4 (.int IntTy.u64 (acc * 10 + digitVal c)), m, false⟩ := ExS.set hadd
        let l8 := l7.upd 4 (.int IntTy.u64 (acc * 10 + digitVal c))
        have hfield : EvE Gen.prog ⟨l8, m, false⟩ (.field (.var 3) 1) (.ptr pb (off + 1)) := by
          have h83 : l8 3 = some (.ptr pb off) := by simp [l8, Locals.upd, l73]
          refine EvE.field (EvE.var (s := ⟨l8, m, false⟩) (i := 3) h83) ?_
          simp [ptrAddN, hm, show off + 1 ≤ blk.length by omega]
        have hp : ExS Gen.prog ⟨l8, m, false⟩ i64P .normal
            ⟨l8.upd 3 (.ptr pb (off + 1)), m, false⟩ := ExS.set hfield
        let l9 := l8.upd 3 (.ptr pb (off + 1))
        have hbody : ExS Gen.prog ⟨lc, m, false⟩ i64Body .normal ⟨l9, m, false⟩ :=
          ExS.ite (bc := true) hcond (truthy_boolVal true)
            (ExS.seq hset7 (ExS.seq hg1f (ExS.seq hg2f (ExS.seq hu hp))))
        have hrec := ih (off + 1) (acc * 10 + digitVal c) l9 (by omega) (by omega) hacc'
          (by simp [l9, l8, l7, Locals.upd, h1]) (by simp [l9, Locals.upd])
          (by simp [l9, l8, Locals.upd]) (by simp [l9, l8, l7, Locals.upd, h5])
        cases hsp : spanLoop limit (acc * 10 + digitVal c)
            (List.take (e - (off + 1)) (List.drop (off + 1) blk)) with
        | none =>
          rw [hsp] at hrec
          obtain ⟨l', hl'⟩ := hrec
          refine ⟨l', ?_⟩
          rw [i64_loop_eq]
          refine ExS.loop_next hbody (Or.inl rfl) ExS.skip ?_
          rw [← i64_loop_eq]; exact hl'
        | some v =>
          rw [hsp] at hrec
          obtain ⟨l', hl', hv, h2', h6'⟩ := hrec
          refine ⟨l', ?_, hv, ?_, ?_⟩
          · rw [i64_loop_eq]
            refine ExS.loop_next hbody (Or.inl rfl) ExS.skip ?_
            rw [← i64_loop_eq]; exact hl'
          · rw [h2']; simp [l9, l8, l7, Locals.upd]
          · rw [h6']; simp [l9, l8, l7, Locals.upd]
      · rw [if_neg hok]
        refine ⟨l7, ?_⟩
        rw [i64_loop_eq]
        refine ExS.loop_ret (ExS.ite (bc := true) hcond (truthy_boolVal true) ?_)
        refine ExS.seq hset7 (ExS.seq hg1f (ExS.seq_ret ?_))
        exact ExS.ite (bc := true) (gcond hg2 (by omega)) (truthy_boolVal true) (hret0 l7)

def i64Max : Nat := 9223372036854775807

def i64Tail : Stmt :=
  .ite (.var 6)
    (.ite (.bin .eq (some ⟨64, false⟩) (.var 4) (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.const (.int ⟨64, true⟩ 9223372036854775807)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))
      (.store (.int ⟨64, true⟩) (.var 2) (.bin .sub (some ⟨64, true⟩)
        (.un .neg ⟨64, true⟩ (.const (.int ⟨64, true⟩ 9223372036854775807)))
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))))
      (.store (.int ⟨64, true⟩) (.var 2) (.un .neg ⟨64, true⟩ (.cast ⟨64, true⟩ (.var 4)))))
    (.store (.int ⟨64, true⟩) (.var 2) (.cast ⟨64, true⟩ (.var 4)))

def i64Minus : Expr :=
  .land (.bin .lt none (.var 3) (.var 1))
    (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.var 3)))
      (.const (.int ⟨32, true⟩ 45)))

def i64MinusSet : Stmt :=
  .seq (.set 6 (.const (.int ⟨32, true⟩ 1))) (.seq (.set 5 (.cast ⟨64, false⟩
    (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5))
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) (.set 3 (.field (.var 3) 1)))

theorem i64_body_eq : Gen.tg3json__parse_int64_span.body =
    .seq (.set 3 (.var 0)) (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
    (.seq (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨64, true⟩ 9223372036854775807))))
    (.seq (.set 6 (.const (.int ⟨32, true⟩ 0)))
    (.seq (.ite i64Minus i64MinusSet .skip)
    (.seq (.ite (.bin .ge none (.var 3) (.var 1)) i64R0 .skip)
    (.seq Gen.tg3json__parse_int64_span_loop0
    (.seq i64Tail (.ret (some (.const (.int ⟨32, true⟩ 1))))))))))) := rfl

theorem evalUn_neg_i64 (v : Nat) (hv : v < 9223372036854775808) :
    evalUn .neg IntTy.i64 (.int IntTy.i64 v) = .ok (.int IntTy.i64 (IntTy.i64.wrap (-(v : Int)))) := by
  have ht : IntTy.i64.toInt v = v := by simp [IntTy.toInt, IntTy.i64]; omega
  have hr : IntTy.i64.inRange (-(v : Int)) = true := by
    simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.i64]; omega
  simp only [evalUn, intOf, if_true, Res.bind_eq, Res.bind_ok, arith, ht, hr]
  rfl

/-- The value `int64Span` produces from a successful `spanLoop`. -/
def spanResult (neg : Bool) (v : Nat) : Int :=
  if neg then (if v = 9223372036854775808 then -9223372036854775808 else -(v : Int)) else v

theorem i64_tail (l : Locals) (m : Mem) (ob oo : Nat) (oblk : Block) (hmo : m ob = some oblk)
    (hoo : oo + 8 ≤ oblk.length) (neg : Bool) (v : Nat)
    (hv : v ≤ (if neg then 9223372036854775808 else 9223372036854775807))
    (h2 : l 2 = some (.ptr ob oo)) (h4 : l 4 = some (.int IntTy.u64 v))
    (h6 : l 6 = some (boolVal neg)) :
    ExS Gen.prog ⟨l, m, false⟩ (.seq i64Tail (.ret (some (.const (.int ⟨32, true⟩ 1)))))
      (.ret (some (.int IntTy.i32 1)))
      ⟨l, m.upd ob (splice oblk oo (encodeLE 8 (IntTy.i64.wrap (spanResult neg v)))), false⟩ := by
  have hoo' : oo + IntTy.i64.bytes ≤ oblk.length := by simpa [IntTy.bytes, IntTy.i64] using hoo
  -- a store whose value expression evaluates to `x`
  have hstE : ∀ (x : Nat) (ve : Expr), EvE Gen.prog ⟨l, m, false⟩ ve (.int IntTy.i64 x) →
      ExS Gen.prog ⟨l, m, false⟩ (.store (.int ⟨64, true⟩) (.var 2) ve)
        .normal ⟨l, m.upd ob (splice oblk oo (encodeLE 8 x)), false⟩ := fun x ve he =>
    ExS.store (EvE.var (s := ⟨l, m, false⟩) (i := 2) h2) he rfl
      (store_int m ob oo oblk hmo IntTy.i64 x hoo')
  have hret : ∀ m' : Mem, ExS Gen.prog ⟨l, m', false⟩ (.ret (some (.const (.int ⟨32, true⟩ 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨l, m', false⟩ := fun m' => ExS.ret (EvE.const _)
  have hcast : EvE Gen.prog ⟨l, m, false⟩ (.cast ⟨64, true⟩ (.var 4)) (.int IntTy.i64 v) :=
    EvE.cast (EvE.var (s := ⟨l, m, false⟩) (i := 4) h4)
      (by cases neg <;> simp at hv <;> simp [evalCast, IntTy.u64, IntTy.i64, IntTy.modulus] <;> omega)
  cases neg with
  | false =>
    simp at hv
    have hw : IntTy.i64.wrap (spanResult false v) = v := by
      simp [spanResult, IntTy.wrap, IntTy.i64, IntTy.modulus]; omega
    rw [hw]
    refine ExS.seq (ExS.ite (bc := false) (EvE.var (s := ⟨l, m, false⟩) (i := 6) h6)
      (truthy_boolVal false) (hstE v _ hcast)) (hret _)
  | true =>
    simp at hv
    have hc : EvE Gen.prog ⟨l, m, false⟩ (.bin .eq (some ⟨64, false⟩) (.var 4) (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.const (.int ⟨64, true⟩ 9223372036854775807)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))
        (boolVal (decide (v = 9223372036854775808))) := by
      have hsum : EvE Gen.prog ⟨l, m, false⟩ (.bin .add (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.const (.int ⟨64, true⟩ 9223372036854775807)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.int IntTy.u64 9223372036854775808) :=
        EvE.bin (EvE.cast (EvE.const _) rfl) (EvE.cast (EvE.const _) rfl) rfl
      exact EvE.bin (EvE.var (s := ⟨l, m, false⟩) (i := 4) h4) hsum
        (evalBin_eq_u64_lit v _ (by omega) (by decide))
    refine ExS.seq (ExS.ite (bc := true) (EvE.var (s := ⟨l, m, false⟩) (i := 6) h6)
      (truthy_boolVal true) ?_) (hret _)
    by_cases hmin : v = 9223372036854775808
    · have hw : IntTy.i64.wrap (spanResult true v) = 9223372036854775808 := by
        simp [spanResult, hmin]; rfl
      rw [hw]
      refine ExS.ite (bc := true) (gcond hc hmin) (truthy_boolVal true) (hstE _ _ ?_)
      exact EvE.bin (EvE.un (EvE.const _) rfl) (EvE.cast (EvE.const _) rfl) rfl
    · have hlt : v < 9223372036854775808 := by omega
      refine ExS.ite (bc := false) (gcond' hc hmin) (truthy_boolVal false) (hstE _ _ ?_)
      refine EvE.un hcast ?_
      simp only [spanResult, if_true, hmin, if_false]
      exact evalUn_neg_i64 v hlt

def i64Lim (neg : Bool) : Nat := if neg then 9223372036854775808 else 9223372036854775807

theorem int64Span_eq (neg : Bool) (ds : Bytes) :
    int64Span neg ds = (spanLoop (i64Lim neg) 0 ds).map (spanResult neg) := by
  cases neg <;> cases h : spanLoop (i64Lim _) 0 ds <;>
    simp_all [int64Span, i64Lim, spanResult] <;> split <;> rfl

def i64Rest : Stmt :=
  .seq (.ite (.bin .ge none (.var 3) (.var 1)) i64R0 .skip)
    (.seq Gen.tg3json__parse_int64_span_loop0
      (.seq i64Tail (.ret (some (.const (.int ⟨32, true⟩ 1))))))

/-- From the `p >= end` check on: the digit loop and the store. -/
theorem i64_rest (l : Locals) (m : Mem) (pb e : Nat) (blk : Block) (hm : m pb = some blk)
    (hb : e ≤ blk.length) (ob oo : Nat) (oblk : Block) (hmo : m ob = some oblk)
    (hoo : oo + 8 ≤ oblk.length) (neg : Bool) (off : Nat) (hoff : off < e)
    (h1 : l 1 = some (.ptr pb e)) (h2 : l 2 = some (.ptr ob oo)) (h3 : l 3 = some (.ptr pb off))
    (h4 : l 4 = some (.int IntTy.u64 0)) (h5 : l 5 = some (.int IntTy.u64 (i64Lim neg)))
    (h6 : l 6 = some (boolVal neg)) :
    match spanLoop (i64Lim neg) 0 (List.take (e - off) (List.drop off blk)) with
    | none => ∃ l', ExS Gen.prog ⟨l, m, false⟩ i64Rest (.ret (some (.int IntTy.i32 0))) ⟨l', m, false⟩
    | some v => ∃ l', ExS Gen.prog ⟨l, m, false⟩ i64Rest (.ret (some (.int IntTy.i32 1)))
        ⟨l', m.upd ob (splice oblk oo (encodeLE 8 (IntTy.i64.wrap (spanResult neg v)))), false⟩ := by
  have hlim : i64Lim neg < 18446744073709551616 := by cases neg <;> decide
  have hl9 : 9 ≤ i64Lim neg := by cases neg <;> decide
  have hgeE : EvE Gen.prog ⟨l, m, false⟩ (.bin .ge none (.var 3) (.var 1)) (boolVal false) := by
    have := evPtrGe (s := ⟨l, m, false⟩) (EvE.var (s := ⟨l, m, false⟩) (i := 3) h3)
      (EvE.var (s := ⟨l, m, false⟩) (i := 1) h1)
    simpa [show ¬ off ≥ e by omega] using this
  have hge : ExS Gen.prog ⟨l, m, false⟩ (.ite (.bin .ge none (.var 3) (.var 1)) i64R0 .skip)
      .normal ⟨l, m, false⟩ := ExS.ite (bc := false) hgeE (truthy_boolVal false) ExS.skip
  have hloop := i64_loop m pb e blk hm hb (i64Lim neg) hlim hl9 (e - off) off 0 l rfl
    (by omega) (by omega) h1 h3 h4 h5
  cases hsp : spanLoop (i64Lim neg) 0 (List.take (e - off) (List.drop off blk)) with
  | none =>
    rw [hsp] at hloop
    obtain ⟨l', hl'⟩ := hloop
    exact ⟨l', ExS.seq hge (ExS.seq_ret hl')⟩
  | some v =>
    rw [hsp] at hloop
    obtain ⟨l', hl', hv, h2', h6'⟩ := hloop
    have hvle := spanLoop_le (i64Lim neg) hl9 0 _ (by omega) v hsp
    refine ⟨l', ExS.seq hge (ExS.seq hl' ?_)⟩
    exact i64_tail l' m ob oo oblk hmo hoo neg v (by cases neg <;> simpa [i64Lim] using hvle)
      (by rw [h2']; exact h2) hv (by rw [h6']; exact h6)

theorem evMinusEq {l : Locals} {m : Mem} {pb off : Nat} {blk : Block} {c : UInt8}
    (h3 : l 3 = some (.ptr pb off)) (hm : m pb = some blk) (ho : off < blk.length)
    (hc : blk[off]? = some c) :
    EvE Gen.prog ⟨l, m, false⟩ (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩
      (.load (.int ⟨8, true⟩) (.var 3))) (.const (.int ⟨32, true⟩ 45)))
      (boolVal (decide (c = 0x2D))) := by
  have hcl := UInt8.toNat_lt c
  have hl : EvE Gen.prog ⟨l, m, false⟩ (.load (.int ⟨8, true⟩) (.var 3)) (.int IntTy.i8 c.toNat) :=
    EvE.load (EvE.var h3) (load_i8_byte m pb blk off c hm ho hc)
  refine EvE.bin (EvE.cast hl rfl) (EvE.const _) ?_
  obtain ⟨r1, r2⟩ := i8_toInt_range c.toNat hcl
  have e1 := i32_toInt_wrap (IntTy.i8.toInt c.toNat) (by omega) (by omega)
  have e2 : IntTy.i32.toInt 45 = 45 := rfl
  simp only [IntTy.i32] at e1 e2
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
  simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok,
    e1, e2]
  have hiff : (IntTy.i8.toInt c.toNat = 45) ↔ (c = 0x2D) := by
    constructor
    · intro h
      have : c.toNat = 45 := by
        have hh := h
        simp only [IntTy.toInt, IntTy.i8, IntTy.modulus] at hh
        split at hh <;> omega
      exact UInt8.toNat_inj.mp (by rw [this]; rfl)
    · intro h; subst h; rfl
  have hd : decide (IntTy.i8.toInt c.toNat = 45) = decide (c = 0x2D) := decide_eq_decide.mpr hiff
  simp [hd]

/-- **`tg3json__parse_int64_span` refines `Json.parseInt64Span`.** For a span
    `[start, end)` inside one object and an 8-byte writable `*out`: on any input
    the call is UB-free and terminates; it returns 0 and leaves memory unchanged
    exactly when the spec rejects, and otherwise returns 1 having stored the
    value as an `int64_t`. -/
theorem parse_int64_span_correct (lc : Locals) (m : Mem) (pb o e : Nat) (blk : Block)
    (ob oo : Nat) (oblk : Block)
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr ob oo))
    (hm : m pb = some blk) (hb : e ≤ blk.length) (hoe : o ≤ e)
    (hmo : m ob = some oblk) (hoo : oo + 8 ≤ oblk.length) :
    match parseInt64Span (List.take (e - o) (List.drop o blk)) with
    | none => ∃ l', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_int64_span.body
        (.ret (some (.int IntTy.i32 0))) ⟨l', m, false⟩
    | some n => ∃ l', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_int64_span.body
        (.ret (some (.int IntTy.i32 1)))
        ⟨l', m.upd ob (splice oblk oo (encodeLE 8 (IntTy.i64.wrap n))), false⟩ := by
  let L4 := (((lc.upd 3 (.ptr pb o)).upd 4 (.int IntTy.u64 0)).upd 5
    (.int IntTy.u64 9223372036854775807)).upd 6 (.int IntTy.i32 0)
  have hpre : ∀ (r : Outcome) (s' : State), ExS Gen.prog ⟨L4, m, false⟩
      (.seq (.ite i64Minus i64MinusSet .skip) i64Rest) r s' →
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_int64_span.body r s' := by
    intro r s' h
    rw [i64_body_eq]
    exact ExS.seq (ExS.set (EvE.var h0)) (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl))
      (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) (ExS.seq (ExS.set (EvE.const _)) h)))
  have L1 : L4 1 = some (.ptr pb e) := by simp [L4, Locals.upd, h1]
  have L2 : L4 2 = some (.ptr ob oo) := by simp [L4, Locals.upd, h2]
  have L3 : L4 3 = some (.ptr pb o) := by simp [L4, Locals.upd]
  have L4' : L4 4 = some (.int IntTy.u64 0) := by simp [L4, Locals.upd]
  have L5 : L4 5 = some (.int IntTy.u64 9223372036854775807) := by simp [L4, Locals.upd]
  have L6 : L4 6 = some (boolVal false) := by simp [L4, Locals.upd]; rfl
  by_cases hlt : o < e
  · have hol : o < blk.length := by omega
    let c : UInt8 := blk[o]'hol
    have hc : blk[o]? = some c := List.getElem?_eq_getElem hol
    have hS := sw_slice_step blk o e hlt hb c hc
    have hltE : EvE Gen.prog ⟨L4, m, false⟩ (.bin .lt none (.var 3) (.var 1)) (boolVal true) := by
      simpa [hlt] using evPtrLt (s := ⟨L4, m, false⟩) (EvE.var (s := ⟨L4, m, false⟩) (i := 3) L3) (EvE.var (s := ⟨L4, m, false⟩) (i := 1) L1)
    have hmin := evMinusEq L3 hm hol hc
    by_cases hneg : c = 0x2D
    · -- leading '-'
      have hM : EvE Gen.prog ⟨L4, m, false⟩ i64Minus (boolVal true) := by
        have := EvE.land_true hltE (truthy_boolVal true) hmin (truthy_boolVal _)
        simpa [i64Minus, hneg] using this
      let L7 := ((L4.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 9223372036854775808)).upd 3
        (.ptr pb (o + 1))
      have hset : ExS Gen.prog ⟨L4, m, false⟩ i64MinusSet .normal ⟨L7, m, false⟩ := by
        have h65 : (L4.upd 6 (.int IntTy.i32 1)) 5 = some (.int IntTy.u64 9223372036854775807) := by
          simp [Locals.upd, L5]
        have h63 : ((L4.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 9223372036854775808)) 3 =
            some (.ptr pb o) := by simp [Locals.upd, L3]
        refine ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.cast (EvE.bin
          (EvE.cast (EvE.var (s := ⟨L4.upd 6 (.int IntTy.i32 1), m, false⟩) (i := 5) h65) rfl)
          (EvE.cast (EvE.cast (EvE.const _) rfl) rfl) rfl) rfl)) (ExS.set ?_))
        refine EvE.field (EvE.var h63) ?_
        simp [ptrAddN, hm, show o + 1 ≤ blk.length by omega]
      have hpar : parseInt64Span (List.take (e - o) (List.drop o blk)) =
          if o + 1 = e then none
          else (spanLoop (i64Lim true) 0 (List.take (e - (o + 1)) (List.drop (o + 1) blk))).map
            (spanResult true) := by
        rw [hS]
        simp only [parseInt64Span, hneg, if_true, int64Span_eq]
        by_cases he : o + 1 = e
        · subst he; simp
        · have hne : List.take (o + 1 + (e - (o + 1)) - (o + 1)) (List.drop (o + 1) blk) ≠ [] := by
            intro h0'; have := congrArg List.length h0'; simp at this; omega
          rw [if_neg he, if_neg]
          intro h0'; have := congrArg List.length h0'; simp at this; omega
      rw [hpar]
      by_cases he : o + 1 = e
      · rw [if_pos he]
        refine ⟨L7, hpre _ _ (ExS.seq (ExS.ite (bc := true) hM (truthy_boolVal true) hset) ?_)⟩
        refine ExS.seq_ret (ExS.ite (bc := true) ?_ (truthy_boolVal true) (ExS.ret (EvE.const _)))
        have h73 : L7 3 = some (.ptr pb (o + 1)) := by simp [L7, Locals.upd]
        have h71 : L7 1 = some (.ptr pb e) := by simp [L7, Locals.upd, L1]
        simpa [show o + 1 ≥ e by omega] using
          evPtrGe (s := ⟨L7, m, false⟩) (EvE.var (s := ⟨L7, m, false⟩) (i := 3) h73) (EvE.var (s := ⟨L7, m, false⟩) (i := 1) h71)
      · rw [if_neg he]
        have hr := i64_rest L7 m pb e blk hm hb ob oo oblk hmo hoo true (o + 1) (by omega)
          (by simp [L7, Locals.upd, L1]) (by simp [L7, Locals.upd, L2])
          (by simp [L7, Locals.upd]) (by simp [L7, Locals.upd, L4'])
          (by simp [L7, Locals.upd, i64Lim]) (by simp [L7, Locals.upd]; rfl)
        cases hsp : spanLoop (i64Lim true) 0 (List.take (e - (o + 1)) (List.drop (o + 1) blk)) with
        | none =>
          rw [hsp] at hr; obtain ⟨l', hl'⟩ := hr
          exact ⟨l', hpre _ _ (ExS.seq (ExS.ite (bc := true) hM (truthy_boolVal true) hset) hl')⟩
        | some v =>
          rw [hsp] at hr; obtain ⟨l', hl'⟩ := hr
          exact ⟨l', hpre _ _ (ExS.seq (ExS.ite (bc := true) hM (truthy_boolVal true) hset) hl')⟩
    · -- no sign
      have hM : EvE Gen.prog ⟨L4, m, false⟩ i64Minus (boolVal false) := by
        have := EvE.land_true hltE (truthy_boolVal true) hmin (truthy_boolVal _)
        simpa [i64Minus, hneg] using this
      have hpar : parseInt64Span (List.take (e - o) (List.drop o blk)) =
          (spanLoop (i64Lim false) 0 (List.take (e - o) (List.drop o blk))).map (spanResult false) := by
        rw [hS]; simp only [parseInt64Span, hneg, if_false, int64Span_eq]
      rw [hpar]
      have hr := i64_rest L4 m pb e blk hm hb ob oo oblk hmo hoo false o hlt L1 L2 L3 L4'
        (by simpa [i64Lim] using L5) L6
      have hskip : ExS Gen.prog ⟨L4, m, false⟩ (.ite i64Minus i64MinusSet .skip) .normal
          ⟨L4, m, false⟩ := ExS.ite (bc := false) hM (truthy_boolVal false) ExS.skip
      cases hsp : spanLoop (i64Lim false) 0 (List.take (e - o) (List.drop o blk)) with
      | none =>
        rw [hsp] at hr; obtain ⟨l', hl'⟩ := hr
        exact ⟨l', hpre _ _ (ExS.seq hskip hl')⟩
      | some v =>
        rw [hsp] at hr; obtain ⟨l', hl'⟩ := hr
        exact ⟨l', hpre _ _ (ExS.seq hskip hl')⟩
  · have hoe' : o = e := by omega
    subst hoe'
    simp only [Nat.sub_self, List.take_zero, parseInt64Span]
    have hltE : EvE Gen.prog ⟨L4, m, false⟩ (.bin .lt none (.var 3) (.var 1)) (boolVal false) := by
      simpa using evPtrLt (s := ⟨L4, m, false⟩) (EvE.var (s := ⟨L4, m, false⟩) (i := 3) L3) (EvE.var (s := ⟨L4, m, false⟩) (i := 1) L1)
    have hM : EvE Gen.prog ⟨L4, m, false⟩ i64Minus (boolVal false) :=
      EvE.land_false hltE (truthy_boolVal false)
    have hge : EvE Gen.prog ⟨L4, m, false⟩ (.bin .ge none (.var 3) (.var 1)) (boolVal true) := by
      simpa using evPtrGe (s := ⟨L4, m, false⟩) (EvE.var (s := ⟨L4, m, false⟩) (i := 3) L3) (EvE.var (s := ⟨L4, m, false⟩) (i := 1) L1)
    refine ⟨L4, hpre _ _ (ExS.seq (ExS.ite (bc := false) hM (truthy_boolVal false) ExS.skip) ?_)⟩
    exact ExS.seq_ret (ExS.ite (bc := true) hge (truthy_boolVal true) (ExS.ret (EvE.const _)))

end GlTF.C.Proofs
