import GlTF.C.Proofs.T7WriteExp

/-!
# T7: Decimal digit layout writer (`tg3json__format_decimal_digits`)

`tg3json__format_decimal_digits` (function id 275) formats `ndigits` ASCII
digits from `digits` and decimal point position `dec_exp` into the output
buffer: plain fixed notation when `-4 ≤ dec_exp + ndigits - 1 < 16`, scientific
notation via `tg3json__write_exp` (id 274) otherwise, optionally preceded by
`'-'` when `negative` is nonzero.

`format_decimal_digits_correct` proves the body contract and
`format_decimal_digits_call_dst` lifts it to a
`.call (some d) 275 [a0, a1, a2, a3, a4]` statement.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem w32exp : (2 : Nat) ^ (IntTy.i32.width - 1) = 2147483648 := by decide

private theorem toInt32_small (a : Nat) (ha : a < 2147483648) :
    IntTy.i32.toInt a = (a : Int) := by
  unfold IntTy.toInt
  rw [if_neg]
  rintro ⟨_, h⟩
  rw [w32exp] at h
  omega

private theorem toInt32_large (a : Nat) (ha : a < 4294967296) (hs : 2147483648 ≤ a) :
    IntTy.i32.toInt a = (a : Int) - 4294967296 := by
  unfold IntTy.toInt
  rw [if_pos, show ((IntTy.i32.modulus : Nat) : Int) = 4294967296 from rfl]
  exact ⟨rfl, by rw [w32exp]; exact hs⟩

private theorem wrap32_eq (z : Int) : IntTy.i32.wrap z = (z % 4294967296).toNat := by rfl

private theorem inRange32 (z : Int) (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    IntTy.i32.inRange z = true := by
  have h1' : IntTy.i32.minVal ≤ z := by
    rw [show IntTy.i32.minVal = -2147483648 from by decide]; exact h1
  have h2' : z ≤ IntTy.i32.maxVal := by
    rw [show IntTy.i32.maxVal = 2147483647 from by decide]; exact h2
  simp [IntTy.inRange, h1', h2']

private theorem evalBin_add_i32 (ab bb : Nat) (a b : Int)
    (ha : IntTy.i32.toInt ab = a) (hb : IntTy.i32.toInt bb = b)
    (hlo : -2147483648 ≤ a + b) (hhi : a + b ≤ 2147483647) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (a + b))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [ha, hb, if_pos (show IntTy.i32.signed = true from rfl)]
  unfold arith
  rw [if_pos (show IntTy.i32.signed = true from rfl), if_pos (inRange32 _ hlo hhi)]

private theorem evalBin_sub_i32 (ab bb : Nat) (a b : Int)
    (ha : IntTy.i32.toInt ab = a) (hb : IntTy.i32.toInt bb = b)
    (hlo : -2147483648 ≤ a - b) (hhi : a - b ≤ 2147483647) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (a - b))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [ha, hb, if_pos (show IntTy.i32.signed = true from rfl)]
  unfold arith
  rw [if_pos (show IntTy.i32.signed = true from rfl), if_pos (inRange32 _ hlo hhi)]

private theorem evalBin_lt_i32 (ab bb : Nat) (a b : Int)
    (ha : IntTy.i32.toInt ab = a) (hb : IntTy.i32.toInt bb = b) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (boolVal (decide (a < b))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [ha, hb, if_pos (show IntTy.i32.signed = true from rfl)]
  rfl

private theorem evalBin_lt_i32_nat (ab bb : Nat) (ha : ab < 2147483648) (hb : bb < 2147483648) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (boolVal (decide (ab < bb))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [toInt32_small ab ha, toInt32_small bb hb, if_pos (show IntTy.i32.signed = true from rfl)]
  simp

private theorem evalBin_ge_i32_fdd (ab bb : Nat) (a b : Int)
    (ha : IntTy.i32.toInt ab = a) (hb : IntTy.i32.toInt bb = b) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (boolVal (decide (a ≥ b))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [ha, hb, if_pos (show IntTy.i32.signed = true from rfl)]
  rfl

private theorem evalBin_gt_i32 (ab bb : Nat) (a b : Int)
    (ha : IntTy.i32.toInt ab = a) (hb : IntTy.i32.toInt bb = b) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 ab) (.int IntTy.i32 bb) =
      .ok (boolVal (decide (a > b))) := by
  simp only [evalBin, isPtr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalBinInt, binInt,
    intOf, Res.bind_eq, Res.bind_ok]
  rw [ha, hb, if_pos (show IntTy.i32.signed = true from rfl)]
  rfl

private theorem evalCast_i32_self (u : Nat) (hu : u < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 u) = .ok (.int IntTy.i32 u) := by
  simp only [evalCast]
  rw [if_pos (show IntTy.i32.signed = true from rfl), toInt32_small u hu, wrap32_eq,
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem wrap32_add_nat (x y : Nat) (h : x + y < 2147483648) :
    IntTy.i32.wrap ((x : Int) + (y : Int)) = x + y := by
  rw [wrap32_eq, Int.emod_eq_of_lt (by omega) (by omega), ← Int.natCast_add, Int.toNat_natCast]

private theorem wrap32_sub_nat (x y : Nat) (hxy : y ≤ x) (h : x - y < 2147483648) :
    IntTy.i32.wrap ((x : Int) - (y : Int)) = x - y := by
  rw [wrap32_eq, Int.emod_eq_of_lt (by omega) (by omega),
    show (x : Int) - (y : Int) = ((x - y : Nat) : Int) from by omega, Int.toNat_natCast]

private theorem toInt_wrap32 (z : Int) (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    IntTy.i32.toInt (IntTy.i32.wrap z) = z := by
  by_cases hz : 0 ≤ z
  · have hzt : IntTy.i32.wrap z = z.toNat := by
      rw [wrap32_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hzt, toInt32_small _ (by omega)]
    omega
  · have hzt : IntTy.i32.wrap z = (4294967296 + z).toNat := by
      rw [wrap32_eq]
      have hm : z % (4294967296 : Int) = 4294967296 + z := by omega
      rw [hm]
    rw [hzt, toInt32_large _ (by omega) (by omega)]
    omega

private theorem wrap32_lt (z : Int) : IntTy.i32.wrap z < 4294967296 := by
  rw [wrap32_eq]
  omega

private theorem u8_roundtrip (u : UInt8) : u.toNat.toUInt8 = u := u8_ofNat_toNat u

private theorem u8_lt (u : UInt8) : u.toNat < 256 := UInt8.toNat_lt u

private theorem splice_nil_eq (blk : Block) (p : Nat) : splice blk p [] = blk := by
  simp [splice, List.take_append_drop]

private theorem mem_upd_id (m : Mem) (b : Nat) (blk : Block) (hm : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases h : b' = b
  · subst h; simp [Mem.upd, hm]
  · simp [Mem.upd, h]

private theorem splice_merge (m : Mem) (ob : Nat) (blk pre tail : Block) (oo : Nat)
    (hroom : oo + pre.length + tail.length ≤ blk.length) :
    (m.upd ob (splice blk oo pre)).upd ob
        (splice (splice blk oo pre) (oo + pre.length) tail) =
      m.upd ob (splice blk oo (pre ++ tail)) := by
  rw [Mem.upd_upd]
  congr 1
  apply splice_append
  omega

private theorem fddIdxU64 {lc : Locals} {m : Mem} {ro : Bool} {b ob oo idx : Nat} {blk : Block}
    (h0 : lc b = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (idxE : Expr) (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.u64 idx)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index (.var b) idxE 1) (.ptr ob (oo + idx)) := by
  refine EvE.index (evVarAt h0) hi ?_
  simp [IntTy.u64, ptrAddN, hm, show oo + idx ≤ blk.length by omega]

private theorem fddStoreU64 {lc : Locals} {m : Mem} {ob oo idx v : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (hv : v < 256) (idxE valE : Expr)
    (hi : EvE Gen.prog ⟨lc, m, false⟩ idxE (.int IntTy.u64 idx))
    (he : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i8) (.index (.var 0) idxE 1) valE)
      .normal ⟨lc, m.upd ob (splice blk (oo + idx) [v.toUInt8]), false⟩ :=
  ExS.store (fddIdxU64 h0 hm hidx idxE hi) he rfl
    (store_i8_byte m ob (oo + idx) blk hm v (by omega) hv)

private theorem fddIdxI32 {lc : Locals} {m : Mem} {ro : Bool} {b ob oo idx : Nat} {blk : Block}
    (h1 : lc b = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (hiN : idx < 2147483648) (idxE : Expr)
    (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 idx)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index (.var b) idxE 1) (.ptr ob (oo + idx)) := by
  refine EvE.index (evVarAt h1) hi ?_
  change ptrAdd m (.ptr ob oo) (IntTy.i32.toInt idx * 1) = .ok (.ptr ob (oo + idx))
  rw [toInt32_small idx hiN]
  simp only [ptrAdd, hm, Int.mul_one]
  rw [if_pos (show (0:Int) ≤ (oo:Int) + idx ∧ (oo:Int) + idx ≤ (blk.length : Int) by
    constructor <;> omega)]
  rw [show ((oo : Int) + (idx : Int)) = ((oo + idx : Nat) : Int) from by omega, Int.toNat_natCast]

private theorem fddLoadI32 {lc : Locals} {m : Mem} {ro : Bool} {dob doo idx : Nat} {dblk : Block}
    (h1 : lc 1 = some (.ptr dob doo)) (hm : m dob = some dblk) (hidx : doo + idx < dblk.length)
    (hiN : idx < 2147483648) (idxE : Expr)
    (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 idx)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i8) (.index (.var 1) idxE 1))
      (.int IntTy.i8 (dblk[doo + idx]).toNat) := by
  have hget : dblk[doo + idx]? = some (dblk[doo + idx]) := List.getElem?_eq_getElem hidx
  exact EvE.load (fddIdxI32 h1 hm hidx hiN idxE hi)
    (load_i8_byte m dob dblk (doo + idx) (dblk[doo + idx]) hm hidx hget)

private theorem evCastI8Nat {s : State} (v : Nat) (hv : v < 128) :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 v))) (.int IntTy.i8 v) := by
  refine EvE.cast (EvE.const _) ?_
  simp only [evalCast]
  rw [if_pos (show IntTy.i32.signed = true from rfl), toInt32_small v (by omega)]
  have hwrap : IntTy.i8.wrap (v : Int) = v := by
    unfold IntTy.wrap
    rw [show ((IntTy.i8.modulus : Nat) : Int) = 256 from rfl,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [hwrap]

private def fddStep : Stmt :=
  .set 6 (.cast IntTy.i32
    (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 6)) (.const (.int IntTy.i32 1))))

private def fddCopyBody : Stmt :=
  .seq
    (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
      (.load (.int IntTy.i8) (.index (.var 1) (.var 6) 1)))
    (.set 5 (.bin .add (some IntTy.u64) (.var 5)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))

private def fddZeroBody : Stmt :=
  .seq
    (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
      (.cast IntTy.i8 (.const (.int IntTy.i32 48))))
    (.set 5 (.bin .add (some IntTy.u64) (.var 5)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))

private def fddLoopAst (boundE : Expr) (body : Stmt) : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.i32) (.var 6) boundE) body .brk) fddStep

private theorem fdd_cond_ev {lc : Locals} {m : Mem} {i N : Nat} {boundE : Expr}
    (hi : i < 2147483648) (hN : N < 2147483648)
    (h6 : lc 6 = some (.int IntTy.i32 i))
    (hb : EvE Gen.prog ⟨lc, m, false⟩ boundE (.int IntTy.i32 N)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .lt (some IntTy.i32) (.var 6) boundE)
      (boolVal (decide (i < N))) :=
  EvE.bin (evVarAt (m := m) (ro := false) h6) hb (evalBin_lt_i32_nat i N hi hN)

private theorem fdd_iStep_ex {lc : Locals} {m : Mem} {i : Nat}
    (h6 : lc 6 = some (.int IntTy.i32 i)) (hi : i < 2147483647) :
    ExS Gen.prog ⟨lc, m, false⟩ fddStep .normal
      ⟨lc.upd 6 (.int IntTy.i32 (i + 1)), m, false⟩ := by
  have hcast : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.i32 (.var 6))
      (.int IntTy.i32 i) := EvE.cast (evVarAt h6) (evalCast_i32_self i (by omega))
  have haddE : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 6)) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (i + 1)) := by
    refine EvE.bin hcast (EvE.const _) ?_
    rw [evalBin_add_i32 i 1 (i : Int) 1 (toInt32_small i (by omega)) (toInt32_small 1 (by decide))
      (by omega) (by omega)]
    rw [wrap32_eq, show ((i : Int) + 1) = ((i + 1 : Nat) : Int) from by omega,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  exact ExS.set (EvE.cast haddE (evalCast_i32_self (i + 1) (by omega)))

private theorem fdd_kInc_ex {lc : Locals} {m : Mem} {k : Nat}
    (h5 : lc 5 = some (.int IntTy.u64 k)) (hk : k + 1 < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set 5 (.bin .add (some IntTy.u64) (.var 5)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) .normal
      ⟨lc.upd 5 (.int IntTy.u64 (k + 1)), m, false⟩ :=
  ExS.set (EvE.bin (evVarAt h5) evCast1_u64 (evalAddU64 k 1 hk))

private theorem fdd_copy_loop (boundE : Expr) (N rem : Nat) :
    ∀ (i k ob oo dob doo L : Nat) (blk dblk : Block) (lc : Locals) (m : Mem),
      i + rem = N →
      N ≤ 2147483647 →
      k + rem + 2 < 18446744073709551616 →
      doo + N ≤ dblk.length →
      oo + k + rem ≤ L →
      blk.length = L →
      ob ≠ dob →
      lc 0 = some (.ptr ob oo) → lc 1 = some (.ptr dob doo) →
      lc 5 = some (.int IntTy.u64 k) → lc 6 = some (.int IntTy.i32 i) →
      m ob = some blk → m dob = some dblk →
      (∀ (m' : Mem) (lc' : Locals), (∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) →
        EvE Gen.prog ⟨lc', m', false⟩ boundE (.int IntTy.i32 N)) →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddCopyBody) .normal ⟨lc', m', false⟩ ∧
        m' = m.upd ob (splice blk (oo + k) ((dblk.drop (doo + i)).take rem)) ∧
        lc' 5 = some (.int IntTy.u64 (k + rem)) ∧
        lc' 6 = some (.int IntTy.i32 N) ∧
        (∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) := by
  induction rem with
  | zero =>
    intro i k ob oo dob doo L blk dblk lc m hsum hN hk64 hdlen hroom hL hsep h0 h1 h5 h6 hm hd hbound
    have hiN : i = N := by omega
    subst i
    have hltE := fdd_cond_ev (by omega : N < 2147483648) (by omega : N < 2147483648) h6
      (hbound m lc (fun _ _ _ => rfl))
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 6) boundE) (boolVal false) := by
      simpa using hltE
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddCopyBody) .normal ⟨lc, m, false⟩ := by
      apply ExS.loop_brk
      exact ExS.ite (bc := false) (b := .brk) hcondF (truthy_boolVal false) ExS.brk
    refine ⟨lc, m, hloop, ?_, ?_, ?_, ?_⟩
    · rw [show (dblk.drop (doo + N)).take 0 = [] from rfl, splice_nil_eq]
      exact (mem_upd_id m ob blk hm).symm
    · simpa using h5
    · exact h6
    · intro j _ _; rfl
  | succ r ih =>
    intro i k ob oo dob doo L blk dblk lc m hsum hN hk64 hdlen hroom hL hsep h0 h1 h5 h6 hm hd hbound
    have hiN : i < N := by omega
    have hilt : i < 2147483648 := by omega
    have hdooi : doo + i < dblk.length := by omega
    have hltE := fdd_cond_ev hilt (by omega : N < 2147483648) h6
      (hbound m lc (fun _ _ _ => rfl))
    have hcondT : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 6) boundE) (boolVal true) := by
      simpa [hiN] using hltE
    have hst := fddStoreU64 h0 hm (by omega : oo + k < blk.length)
      (by have := u8_lt (dblk[doo + i]); omega : (dblk[doo + i]).toNat < 256)
      (.var 5) _ (evVarAt (m := m) (ro := false) h5)
      (fddLoadI32 h1 hd hdooi hilt (.var 6) (evVarAt (m := m) (ro := false) h6))
    simp only [u8_roundtrip] at hst
    have hsetK := fdd_kInc_ex (k := k) (m := m.upd ob (splice blk (oo + k) [dblk[doo + i]])) h5 (by omega)
    let lcA := lc.upd 5 (.int IntTy.u64 (k + 1))
    let blk1 := splice blk (oo + k) [dblk[doo + i]]
    let m1 := m.upd ob blk1
    have hbody : ExS Gen.prog ⟨lc, m, false⟩ fddCopyBody .normal
        ⟨lcA, m1, false⟩ := ExS.seq hst hsetK
    have hsetI := fdd_iStep_ex (lc := lcA) (m := m1)
      (by simp [lcA, Locals.upd, h6]) (by omega : i < 2147483647)
    let lcB := lcA.upd 6 (.int IntTy.i32 (i + 1))
    have hblk1len : blk1.length = L := by
      have hs := splice_length blk (oo + k) [dblk[doo + i]] (by
        have hl : ([dblk[doo + i]] : Block).length = 1 := rfl
        omega)
      rw [hs]
      exact hL
    have hm1_ob : m1 ob = some blk1 := Mem.upd_same _ _ _
    have hm1_dob : m1 dob = some dblk := by
      simp [m1, Mem.upd, hsep, Ne.symm hsep, hd]
    have h0B : lcB 0 = some (.ptr ob oo) := by simp [lcB, lcA, h0]
    have h1B : lcB 1 = some (.ptr dob doo) := by simp [lcB, lcA, h1]
    have h5B : lcB 5 = some (.int IntTy.u64 (k + 1)) := by simp [lcB, lcA]
    have h6B : lcB 6 = some (.int IntTy.i32 (i + 1)) := by simp [lcB, lcA]
    obtain ⟨lc', m', hl, hm_eq, hl5, hl6, hframe⟩ :=
      ih (i + 1) (k + 1) ob oo dob doo L blk1 dblk lcB m1 (by omega) hN (by omega) hdlen
        (by omega) hblk1len hsep h0B h1B h5B h6B hm1_ob hm1_dob
        (by
          intro m' lc' hfr
          exact hbound m' lc' (fun j h5' h6' => by
            rw [show lc' j = lcB j from hfr j h5' h6']
            simp [lcB, lcA, h5', h6']))
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddCopyBody) .normal
        ⟨lc', m', false⟩ := by
      apply ExS.loop_next (ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hbody)
        (Or.inl rfl) hsetI hl
    refine ⟨lc', m', hloop, ?_, ?_, ?_, ?_⟩
    · rw [hm_eq]
      have hmC : m1 = m.upd ob (splice blk (oo + k) [dblk[doo + i]]) := rfl
      rw [hmC, Mem.upd_upd]
      congr 1
      have hoff : oo + (k + 1) = oo + k + ([dblk[doo + i]] : Block).length := by
        simp only [List.length_singleton]; omega
      rw [hoff, splice_append blk (oo + k) [dblk[doo + i]]
        ((dblk.drop (doo + (i + 1))).take r) (by simp; omega)]
      congr 1
      have hcons : (dblk.drop (doo + i)).take (r + 1) =
          dblk[doo + i] :: (dblk.drop (doo + (i + 1))).take r := by
        rw [List.drop_eq_getElem_cons hdooi, List.take_succ_cons]
        rw [show doo + i + 1 = doo + (i + 1) from by omega]
      exact hcons.symm
    · rw [hl5]
      congr 2
      omega
    · exact hl6
    · intro j h5' h6'
      rw [hframe j h5' h6']
      simp [lcB, lcA, h5', h6']

private theorem fdd_zero_loop (boundE : Expr) (N rem : Nat) :
    ∀ (i k ob oo L : Nat) (blk : Block) (lc : Locals) (m : Mem),
      i + rem = N →
      N ≤ 2147483647 →
      k + rem + 2 < 18446744073709551616 →
      oo + k + rem ≤ L →
      blk.length = L →
      lc 0 = some (.ptr ob oo) →
      lc 5 = some (.int IntTy.u64 k) → lc 6 = some (.int IntTy.i32 i) →
      m ob = some blk →
      (∀ (m' : Mem) (lc' : Locals), (∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) →
        EvE Gen.prog ⟨lc', m', false⟩ boundE (.int IntTy.i32 N)) →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddZeroBody) .normal ⟨lc', m', false⟩ ∧
        m' = m.upd ob (splice blk (oo + k) (List.replicate rem (48 : UInt8))) ∧
        lc' 5 = some (.int IntTy.u64 (k + rem)) ∧
        lc' 6 = some (.int IntTy.i32 N) ∧
        (∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) := by
  induction rem with
  | zero =>
    intro i k ob oo L blk lc m hsum hN hk64 hroom hL h0 h5 h6 hm hbound
    have hiN : i = N := by omega
    subst i
    have hltE := fdd_cond_ev (by omega : N < 2147483648) (by omega : N < 2147483648) h6
      (hbound m lc (fun _ _ _ => rfl))
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 6) boundE) (boolVal false) := by
      simpa using hltE
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddZeroBody) .normal ⟨lc, m, false⟩ := by
      apply ExS.loop_brk
      exact ExS.ite (bc := false) (b := .brk) hcondF (truthy_boolVal false) ExS.brk
    refine ⟨lc, m, hloop, ?_, ?_, ?_, ?_⟩
    · rw [List.replicate_zero, splice_nil_eq]
      exact (mem_upd_id m ob blk hm).symm
    · simpa using h5
    · exact h6
    · intro j _ _; rfl
  | succ r ih =>
    intro i k ob oo L blk lc m hsum hN hk64 hroom hL h0 h5 h6 hm hbound
    have hiN : i < N := by omega
    have hilt : i < 2147483648 := by omega
    have hltE := fdd_cond_ev hilt (by omega : N < 2147483648) h6
      (hbound m lc (fun _ _ _ => rfl))
    have hcondT : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 6) boundE) (boolVal true) := by
      simpa [hiN] using hltE
    have hst := fddStoreU64 h0 hm (by rw [hL]; omega)
      (by omega : 48 < 256) (.var 5)
      (.cast IntTy.i8 (.const (.int IntTy.i32 48)))
      (evVarAt (m := m) (ro := false) h5) (evCastI8Nat 48 (by omega))
    have hsetK := fdd_kInc_ex (k := k) (m := m.upd ob (splice blk (oo + k) [(48 : UInt8)])) h5 (by omega)
    let lcA := lc.upd 5 (.int IntTy.u64 (k + 1))
    let blk1 := splice blk (oo + k) [(48 : UInt8)]
    let m1 := m.upd ob blk1
    have hbody : ExS Gen.prog ⟨lc, m, false⟩ fddZeroBody .normal ⟨lcA, m1, false⟩ :=
      ExS.seq hst hsetK
    have hsetI := fdd_iStep_ex (lc := lcA) (m := m1)
      (by simp [lcA, Locals.upd, h6]) (by omega : i < 2147483647)
    let lcB := lcA.upd 6 (.int IntTy.i32 (i + 1))
    have hblk1len : blk1.length = L := by
      have hs := splice_length blk (oo + k) [(48 : UInt8)] (by
        have hl : ([(48 : UInt8)] : Block).length = 1 := rfl
        omega)
      rw [hs]
      exact hL
    have hm1_ob : m1 ob = some blk1 := Mem.upd_same _ _ _
    have h0B : lcB 0 = some (.ptr ob oo) := by simp [lcB, lcA, h0]
    have h5B : lcB 5 = some (.int IntTy.u64 (k + 1)) := by simp [lcB, lcA]
    have h6B : lcB 6 = some (.int IntTy.i32 (i + 1)) := by simp [lcB, lcA]
    obtain ⟨lc', m', hl, hm_eq, hl5, hl6, hframe⟩ :=
      ih (i + 1) (k + 1) ob oo L blk1 lcB m1 (by omega) hN (by omega) (by omega) hblk1len h0B h5B h6B hm1_ob
        (by
          intro m' lc' hfr
          exact hbound m' lc' (fun j h5' h6' => by
            rw [show lc' j = lcB j from hfr j h5' h6']
            simp [lcB, lcA, h5', h6']))
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ (fddLoopAst boundE fddZeroBody) .normal
        ⟨lc', m', false⟩ := by
      apply ExS.loop_next (ExS.ite (bc := true) (b := .brk) hcondT (truthy_boolVal true) hbody)
        (Or.inl rfl) hsetI hl
    refine ⟨lc', m', hloop, ?_, ?_, ?_, ?_⟩
    · rw [hm_eq]
      have hmC : m1 = m.upd ob (splice blk (oo + k) [(48 : UInt8)]) := rfl
      rw [hmC, Mem.upd_upd]
      congr 1
      have hoff : oo + (k + 1) = oo + k + ([(48 : UInt8)] : Block).length := by
        simp only [List.length_singleton]; omega
      rw [hoff, splice_append blk (oo + k) [(48 : UInt8)] (List.replicate r 48) (by simp; omega)]
      congr 1
    · rw [hl5]
      congr 2
      omega
    · exact hl6
    · intro j h5' h6'
      rw [hframe j h5' h6']
      simp [lcB, lcA, h5', h6']

private theorem loop_eqs :
    Gen.tg3json__format_decimal_digits_loop0 = fddLoopAst (.var 2) fddCopyBody ∧
    Gen.tg3json__format_decimal_digits_loop1 = fddLoopAst (.var 2) fddCopyBody ∧
    Gen.tg3json__format_decimal_digits_loop2 = fddLoopAst (.var 3) fddZeroBody ∧
    Gen.tg3json__format_decimal_digits_loop3 = fddLoopAst (.var 9) fddCopyBody ∧
    Gen.tg3json__format_decimal_digits_loop4 = fddLoopAst (.var 2) fddCopyBody ∧
    Gen.tg3json__format_decimal_digits_loop5 = fddLoopAst
      (.un .neg IntTy.i32 (.bin .add (some IntTy.i32) (.var 3) (.var 2))) fddZeroBody ∧
    Gen.tg3json__format_decimal_digits_loop6 = fddLoopAst (.var 2) fddCopyBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl


private theorem list_take_drop (l : Block) (n k : Nat) :
    (l.take n).drop k = (l.drop k).take (n - k) := by
  induction l generalizing n k with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases k with
      | zero => simp
      | succ k => simpa using ih n k

private theorem evSet6Zero {lc : Locals} {m : Mem} :
    ExS Gen.prog ⟨lc, m, false⟩ (.set 6 (.const (.int IntTy.i32 0))) .normal
      ⟨lc.upd 6 (.int IntTy.i32 0), m, false⟩ := ExS.set (EvE.const _)

private theorem fdd_decDigits_le_10 (v : Nat) (hv : v < 2147483648) :
    (decDigits v).length ≤ 10 := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [decDigits_zero]
    simp
  · have hl := lsdDigits_len_lt_10pow 10 v (by omega)
    rw [← lsdDigits_reverse_eq v (by omega)]
    simpa using hl

/-- Tail of `format_decimal_digits` when `dec_exp >= 0` and plain format was chosen. -/
private theorem fdd_branch_ge0 {lc : Locals} {m : Mem} {ob oo dob doo kB ndN e32 deInt L : Nat}
    {blkB dblk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN)) (h3 : lc 3 = some (.int IntTy.i32 e32))
    (h5 : lc 5 = some (.int IntTy.u64 kB)) (hkB : kB ≤ 2)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024) (hdepos : 0 ≤ deInt)
    (hde32 : e32 < 2147483648) (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blkB) (hL : blkB.length = L)
    (hroom : oo + (kB + ndN + e32) + 2 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop1)
        (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop2)
          (.ret (some (.index (.var 0) (.var 5) 1)))))
      (.ret (some (.ptr ob (oo + (kB + ndN + e32)))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blkB (oo + kB)
        (((dblk.drop doo).take ndN) ++ List.replicate e32 (48 : UInt8))) := by
  have hdeVal : (e32 : Int) = deInt := by
    rw [toInt32_small e32 hde32] at hdeint
    exact hdeint
  have hndlt : ndN ≤ 2147483647 := by omega
  have c1 : (0 : Nat) + ndN = ndN := by omega
  have c2 : kB + ndN + 2 < 18446744073709551616 := by omega
  have c3 : oo + kB + ndN ≤ L := by omega
  have hfr2 (m' : Mem) (lc' : Locals) (hfr : ∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) :
      EvE Gen.prog ⟨lc', m', false⟩ (.var 2) (.int IntTy.i32 ndN) :=
    evVarAt (by rw [hfr 2 (by decide) (by decide)]; exact h2)
  have hfr3 (m' : Mem) (lc' : Locals) (hfr : ∀ j, j ≠ 5 → j ≠ 6 → lc' j = lc j) :
      EvE Gen.prog ⟨lc', m', false⟩ (.var 3) (.int IntTy.i32 e32) :=
    evVarAt (by rw [hfr 3 (by decide) (by decide)]; exact h3)
  let lcS1 := lc.upd 6 (.int IntTy.i32 0)
  have l0S1 : lcS1 0 = some (.ptr ob oo) := by simp [lcS1, Locals.upd, h0]
  have l1S1 : lcS1 1 = some (.ptr dob doo) := by simp [lcS1, Locals.upd, h1]
  have l5S1 : lcS1 5 = some (.int IntTy.u64 kB) := by simp [lcS1, Locals.upd, h5]
  have l6S1 : lcS1 6 = some (.int IntTy.i32 0) := by simp [lcS1, Locals.upd]
  obtain ⟨lcA, mA, hloopA, hmA, hl5A, hl6A, hframeA⟩ :=
    fdd_copy_loop (.var 2) ndN ndN 0 kB ob oo dob doo L blkB dblk lcS1 m
      c1 hndlt c2 hdlen c3 hL hsep l0S1 l1S1 l5S1 l6S1 hm hd
      (fun m' lc' hfr => hfr2 m' lc' (fun j h5' h6' => by
        rw [hfr j h5' h6']; simp [lcS1, Locals.upd, h5', h6']))
  let lcS2 := lcA.upd 6 (.int IntTy.i32 0)
  have h0A : lcS2 0 = some (.ptr ob oo) := by
    rw [show lcS2 0 = lcA 0 by simp [lcS2, Locals.upd]]
    rw [hframeA 0 (by decide) (by decide)]
    exact h0
  have h5A : lcS2 5 = some (.int IntTy.u64 (kB + ndN)) := by
    rw [show lcS2 5 = lcA 5 by simp [lcS2, Locals.upd]]
    exact hl5A
  have h6S2 : lcS2 6 = some (.int IntTy.i32 0) := by simp [lcS2, Locals.upd]
  have hslice_len : ((dblk.drop (doo + 0)).take ndN).length ≤ ndN := by
    rw [List.length_take, List.length_drop]
    omega
  have hblkA_len : (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN)).length = L := by
    have hs := splice_length blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN) (by
      rw [hL]
      omega)
    omega
  have z1 : (0 : Nat) + e32 = e32 := by
    omega
  have z2 : e32 ≤ 2147483647 := by omega
  have z3 : kB + ndN + e32 + 2 < 18446744073709551616 := by omega
  have z4 : oo + (kB + ndN) + e32 ≤ L := by omega
  obtain ⟨lcE, mE, hloopB, hmB, hl5B, hl6B, hframeB⟩ :=
    fdd_zero_loop (.var 3) e32 e32 0 (kB + ndN) ob oo L
      (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN)) lcS2 mA
      z1 z2 z3 z4 hblkA_len h0A h5A h6S2
      (by rw [hmA]; exact Mem.upd_same _ _ _)
      (fun m' lc' hfr => hfr3 m' lc' (fun j h5' h6' => by
        rw [hfr j h5' h6']
        show lcA.upd 6 (.int IntTy.i32 0) j = lc j
        rw [show lcA.upd 6 (.int IntTy.i32 0) j = lcA j by simp [Locals.upd, h6'],
          hframeA j h5' h6']
        simp [lcS1, Locals.upd, h6']))
  have hmE_ob : mE ob = some (splice
      (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN))
      (oo + (kB + ndN)) (List.replicate e32 (48 : UInt8))) := by
    rw [hmB]
    exact Mem.upd_same _ _ _
  have hblkE_len : (splice (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN))
      (oo + (kB + ndN)) (List.replicate e32 (48 : UInt8))).length = L := by
    have hs := splice_length (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN))
      (oo + (kB + ndN)) (List.replicate e32 (48 : UInt8)) (by
        rw [List.length_replicate, hblkA_len]
        omega)
    omega
  have hl5E : lcE 5 = some (.int IntTy.u64 (kB + (ndN + e32))) := by
    rw [hl5B]
    congr 2
    omega
  have hl0E : lcE 0 = some (.ptr ob oo) := by
    rw [show lcE 0 = lcA 0 from hframeB 0 (by decide) (by decide)]
    rw [hframeA 0 (by decide) (by decide)]
    exact h0
  have hfinalIdx : EvE Gen.prog ⟨lcE, mE, false⟩ (.index (.var 0) (.var 5) 1)
      (.ptr ob (oo + (kB + ndN + e32))) := by
    have heq : oo + (kB + (ndN + e32)) = oo + (kB + ndN + e32) := by omega
    rw [← heq]
    exact fddIdxU64 hl0E hmE_ob (by rw [hblkE_len]; omega) (.var 5) (evVarAt hl5E)
  have hloop1E : ExS Gen.prog ⟨lcS1, m, false⟩ Gen.tg3json__format_decimal_digits_loop1
      .normal ⟨lcA, mA, false⟩ := hloopA
  have hloop2E : ExS Gen.prog ⟨lcS2, mA, false⟩ Gen.tg3json__format_decimal_digits_loop2
      .normal ⟨lcE, mE, false⟩ := hloopB
  refine ⟨lcE, mE, ?_, ?_⟩
  · exact ExS.seq (ExS.seq evSet6Zero hloop1E)
      (ExS.seq (ExS.seq evSet6Zero hloop2E) (ExS.ret hfinalIdx))
  · have hmC : mE = (m.upd ob (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN))).upd ob
        (splice (splice blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN))
          (oo + (kB + ndN)) (List.replicate e32 (48 : UInt8))) := by
      rw [hmB, hmA]
    rw [hmC, Mem.upd_upd]
    congr 1
    have hlen1 : ((dblk.drop (doo + 0)).take ndN).length = ndN := by
      rw [List.length_take, List.length_drop]
      omega
    have hoff : oo + (kB + ndN) = oo + kB + ((dblk.drop (doo + 0)).take ndN).length := by
      rw [hlen1]; omega
    rw [hoff, splice_append blkB (oo + kB) ((dblk.drop (doo + 0)).take ndN)
      (List.replicate e32 (48 : UInt8)) (by rw [hlen1, List.length_replicate, hL]; omega)]
    rw [show doo + 0 = doo from rfl]


private theorem evalUn_neg_i32_gen (u : Nat) (x : Int)
    (hx : IntTy.i32.toInt u = x) (hlo : -2147483648 ≤ -x) (hhi : -x ≤ 2147483647) :
    evalUn .neg IntTy.i32 (.int IntTy.i32 u) =
      .ok (.int IntTy.i32 (IntTy.i32.wrap (-x))) := by
  unfold evalUn intOf
  simp only [↓reduceIte, Res.bind_eq, Res.bind_ok]
  rw [hx]
  unfold arith
  rw [if_pos (show IntTy.i32.signed = true from rfl), if_pos (inRange32 _ hlo hhi)]

private theorem fdd_set9_ex {lc : Locals} {m : Mem} {e32 ndN : Nat} {deInt : Int}
    (h3 : lc 3 = some (.int IntTy.i32 e32)) (h2 : lc 2 = some (.int IntTy.i32 ndN))
    (hndN : ndN < 2147483648)
    (hdeint : IntTy.i32.toInt e32 = deInt)
    (hlo : -2147483648 ≤ deInt + (ndN : Int)) (hhi : deInt + (ndN : Int) ≤ 2147483647) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set 9 (.bin .add (some IntTy.i32) (.var 3) (.var 2))) .normal
      ⟨lc.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int)))), m, false⟩ := by
  have hndInt : IntTy.i32.toInt ndN = (ndN : Int) := toInt32_small ndN hndN
  exact ExS.set (EvE.bin (evVarAt h3) (evVarAt h2)
    (evalBin_add_i32 e32 ndN deInt (ndN : Int) hdeint hndInt hlo hhi))

private def fddMidBlock : Stmt :=
  .seq (.set 9 (.bin .add (some IntTy.i32) (.var 3) (.var 2)))
    (.seq
      (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop3)
      (.seq
        (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 46))))
        (.seq
          (.set 5 (.bin .add (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          (.seq Gen.tg3json__format_decimal_digits_loop4
            (.ret (some (.index (.var 0) (.var 5) 1)))))))

private theorem fdd_branch_mid {lc : Locals} {m : Mem} {ob oo dob doo kB ndN e32 L : Nat}
    {deInt : Int} {blkB dblk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN)) (h3 : lc 3 = some (.int IntTy.i32 e32))
    (h5 : lc 5 = some (.int IntTy.u64 kB)) (hkB : kB ≤ 2)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdeneg : deInt < 0) (hdpos : 0 < deInt + (ndN : Int))
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blkB) (hL : blkB.length = L)
    (hroom : oo + (kB + ndN) + 2 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ fddMidBlock
      (.ret (some (.ptr ob (oo + (kB + ndN + 1))))) ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blkB (oo + kB)
        (((dblk.drop doo).take (deInt + (ndN : Int)).toNat) ++ [46] ++
          (dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take
            (ndN - (deInt + (ndN : Int)).toNat))) := by
  have hndlt : ndN ≤ 2147483647 := by omega
  have hset9 := fdd_set9_ex (m := m) h3 h2 (by omega) hdeint (by omega) (by omega)
  have hIdNe : IntTy.i32.wrap (deInt + (ndN : Int)) = (deInt + (ndN : Int)).toNat := by
    rw [wrap32_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hid0 : 0 ≤ deInt + (ndN : Int) := by omega
  have hidNatN : (deInt + (ndN : Int)).toNat < ndN := by omega
  obtain ⟨lcA, mA, hloopA, hmA, hl5A, hl6A, hframeA⟩ :=
    fdd_copy_loop (.var 9) (deInt + (ndN : Int)).toNat (deInt + (ndN : Int)).toNat 0 kB ob oo dob doo L
      blkB dblk ((lc.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int))))).upd 6
        (.int IntTy.i32 0)) m
      (by omega) (by omega) (by omega) (by omega) (by omega) hL hsep
      (by simp [Locals.upd, h0]) (by simp [Locals.upd, h1])
      (by simp [Locals.upd, h5]) (by simp [Locals.upd]) hm hd
      (fun m' lc' hfr => by
        apply evVarAt
        rw [hfr 9 (by decide) (by decide)]
        have h9 : (lc.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int))))).upd 6
            (.int IntTy.i32 0) 9 = some (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int)))) := by
          simp [Locals.upd]
        rw [h9, hIdNe])
  have hloopA' : ExS Gen.prog
      ⟨(lc.upd 9 (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int))))).upd 6
        (.int IntTy.i32 0), m, false⟩ Gen.tg3json__format_decimal_digits_loop3 .normal
      ⟨lcA, mA, false⟩ := hloopA
  have hl5A' : lcA 5 = some (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat)) := hl5A
  have hblkAlen : (splice blkB (oo + kB)
      ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat)).length = L := by
    have hslice : ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat).length ≤
        (deInt + (ndN : Int)).toNat := by
      rw [List.length_take]; omega
    have hs := splice_length blkB (oo + kB) ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat)
      (by rw [hL]; omega)
    omega
  have hst46 := fddStoreU64 (lc := lcA) (m := mA) (ob := ob) (oo := oo)
    (blk := splice blkB (oo + kB) ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
    (idx := kB + (deInt + (ndN : Int)).toNat) (v := 46)
    (by
      rw [hframeA 0 (by decide) (by decide)]
      simp [Locals.upd, h0])
    (by rw [hmA]; exact Mem.upd_same _ _ _)
    (by rw [hblkAlen]; omega) (by omega) (.var 5)
    (.cast IntTy.i8 (.const (.int IntTy.i32 46))) (evVarAt hl5A') (evCastI8Nat 46 (by omega))
  have hst46' : ExS Gen.prog ⟨lcA, mA, false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) .normal
      ⟨lcA, mA.upd ob (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
        (oo + (kB + (deInt + (ndN : Int)).toNat)) [46]), false⟩ := by
    simpa using hst46
  have hsetK := fdd_kInc_ex (k := kB + (deInt + (ndN : Int)).toNat)
    (m := mA.upd ob (splice (splice blkB (oo + kB)
      ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
      (oo + (kB + (deInt + (ndN : Int)).toNat)) [46])) hl5A' (by omega)
  have hblkB2len : (splice (splice blkB (oo + kB)
      ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
      (oo + (kB + (deInt + (ndN : Int)).toNat)) [46]).length = L := by
    have hlen46 : ([46] : Block).length = 1 := rfl
    have hs := splice_length (splice blkB (oo + kB)
      ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
      (oo + (kB + (deInt + (ndN : Int)).toNat)) [46] (by rw [hblkAlen, hlen46]; omega)
    rw [hblkAlen] at hs
    exact hs
  obtain ⟨lc', m', hloopC, hmC, hl5C, hl6C, hframeC⟩ :=
    fdd_copy_loop (.var 2) ndN (ndN - (deInt + (ndN : Int)).toNat)
      (deInt + (ndN : Int)).toNat (kB + (deInt + (ndN : Int)).toNat + 1) ob oo dob doo L
      (splice (splice blkB (oo + kB)
        ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
        (oo + (kB + (deInt + (ndN : Int)).toNat)) [46]) dblk
      (lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1)))
      (mA.upd ob _)
      (by omega) hndlt (by omega) hdlen (by omega) hblkB2len hsep
      (by
        rw [show (lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1))) 0 = lcA 0 by
          simp [Locals.upd], hframeA 0 (by decide) (by decide)]
        simp [Locals.upd, h0])
      (by
        rw [show (lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1))) 1 = lcA 1 by
          simp [Locals.upd], hframeA 1 (by decide) (by decide)]
        simp [Locals.upd, h1])
      (by simp [Locals.upd]) (by simp [Locals.upd, hl6A])
      (Mem.upd_same _ _ _)
      (by
        rw [hmA]
        simp [Mem.upd, hsep, Ne.symm hsep, hd])
      (fun m' lc' hfr => by
        apply evVarAt
        rw [hfr 2 (by decide) (by decide)]
        rw [show (lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1))) 2 = lcA 2 by
          simp [Locals.upd], hframeA 2 (by decide) (by decide)]
        simp [Locals.upd, h2])
  have hloop4E : ExS Gen.prog
      ⟨lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1)),
        mA.upd ob (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
          (oo + (kB + (deInt + (ndN : Int)).toNat)) [46]), false⟩
      Gen.tg3json__format_decimal_digits_loop4 .normal ⟨lc', m', false⟩ := hloopC
  have hIdxFin : EvE Gen.prog ⟨lc', m', false⟩ (.index (.var 0) (.var 5) 1)
      (.ptr ob (oo + (kB + ndN + 1))) := by
    have hm'_ob : m' ob = some (splice (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
          (oo + (kB + (deInt + (ndN : Int)).toNat)) [46])
        (oo + (kB + (deInt + (ndN : Int)).toNat + 1))
        ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take (ndN - (deInt + (ndN : Int)).toNat))) := by
      rw [hmC]; exact Mem.upd_same _ _ _
    have hlenM : (splice (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
          (oo + (kB + (deInt + (ndN : Int)).toNat)) [46])
        (oo + (kB + (deInt + (ndN : Int)).toNat + 1))
        ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take (ndN - (deInt + (ndN : Int)).toNat))).length
        = L := by
      have hsl : ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take
          (ndN - (deInt + (ndN : Int)).toNat)).length ≤ ndN - (deInt + (ndN : Int)).toNat := by
        rw [List.length_take]; omega
      have hblkB2len' := hblkB2len
      have hs := splice_length (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
          (oo + (kB + (deInt + (ndN : Int)).toNat)) [46])
        (oo + (kB + (deInt + (ndN : Int)).toNat + 1))
        ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take (ndN - (deInt + (ndN : Int)).toNat))
        (by rw [hblkB2len]; omega)
      rw [hblkB2len] at hs
      exact hs
    have hl5' : lc' 5 = some (.int IntTy.u64 (kB + ndN + 1)) := by
      rw [hl5C]
      congr 2
      omega
    have h0' : lc' 0 = some (.ptr ob oo) := by
      rw [hframeC 0 (by decide) (by decide)]
      rw [show (lcA.upd 5 (.int IntTy.u64 (kB + (deInt + (ndN : Int)).toNat + 1))) 0 = lcA 0 by
        simp [Locals.upd], hframeA 0 (by decide) (by decide)]
      simp [Locals.upd, h0]
    exact fddIdxU64 (lc := lc') (m := m') (ob := ob) (oo := oo) (b := 0)
      (blk := splice (splice (splice blkB (oo + kB)
          ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat))
          (oo + (kB + (deInt + (ndN : Int)).toNat)) [46])
        (oo + (kB + (deInt + (ndN : Int)).toNat + 1))
        ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take (ndN - (deInt + (ndN : Int)).toNat)))
      (idx := kB + ndN + 1) h0' hm'_ob
      (by rw [hlenM]; omega) (.var 5) (evVarAt hl5')
  refine ⟨lc', m', ?_, ?_⟩
  · exact ExS.seq hset9 (ExS.seq (ExS.seq evSet6Zero hloopA')
      (ExS.seq hst46' (ExS.seq hsetK (ExS.seq hloop4E (ExS.ret hIdxFin)))))
  · rw [hmC, hmA, Mem.upd_upd, Mem.upd_upd]
    congr 1
    have hlen1 : ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat).length =
        (deInt + (ndN : Int)).toNat := by
      rw [List.length_take, List.length_drop]; omega
    have h1s := splice_append blkB (oo + kB)
      ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat) [46] (by
        rw [hlen1, List.length_singleton, hL]; omega)
    have h2s := splice_append blkB (oo + kB)
      (((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat) ++ [46])
      ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take (ndN - (deInt + (ndN : Int)).toNat)) (by
        have hs2 : ((dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take
          (ndN - (deInt + (ndN : Int)).toNat)).length ≤ ndN - (deInt + (ndN : Int)).toNat := by
          simp only [List.length_take]
          exact Nat.min_le_left _ _
        rw [List.length_append, List.length_singleton, hlen1, hL]
        omega)
    rw [show oo + (kB + (deInt + (ndN : Int)).toNat) =
        oo + kB + ((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat).length by
          rw [hlen1]; omega]
    rw [h1s]
    rw [show oo + (kB + (deInt + (ndN : Int)).toNat + 1) =
        oo + kB + (((dblk.drop (doo + 0)).take (deInt + (ndN : Int)).toNat) ++ [46]).length by
          rw [List.length_append, List.length_singleton, hlen1]; omega]
    rw [h2s, List.append_assoc]
    simp only [Nat.add_zero]
    rw [← List.append_assoc]


private theorem splice_at (blk acc tail : Block) (oo off : Nat)
    (hoff : off = oo + acc.length) (hroom : oo + acc.length + tail.length ≤ blk.length) :
    splice (splice blk oo acc) off tail = splice blk oo (acc ++ tail) := by
  rw [hoff]
  exact splice_append blk oo acc tail hroom

private def fddLe0Block : Stmt :=
  .seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
      (.cast IntTy.i8 (.const (.int IntTy.i32 48))))
    (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
      (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 46))))
        (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          (.seq
            (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop5)
            (.seq
              (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop6)
              (.ret (some (.index (.var 0) (.var 5) 1))))))))

private theorem fdd_branch_le0 {lc : Locals} {m : Mem} {ob oo dob doo kB ndN e32 L : Nat}
    {deInt : Int} {blkB dblk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN)) (h3 : lc 3 = some (.int IntTy.i32 e32))
    (h5 : lc 5 = some (.int IntTy.u64 kB)) (hkB : kB ≤ 2)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdeneg : deInt < 0) (hdle : deInt + (ndN : Int) ≤ 0)
    (hplain : -4 ≤ deInt + (ndN : Int) - 1)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blkB) (hL : blkB.length = L)
    (hroom : oo + (kB + ndN) + 8 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ fddLe0Block
      (.ret (some (.ptr ob (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat + ndN)))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blkB (oo + kB)
        ((([48, 46] : Block) ++ List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)) ++
          (dblk.drop doo).take ndN)) := by
  have hndlt : ndN ≤ 2147483647 := by omega
  have hNpos : 0 ≤ -(deInt + (ndN : Int)) := by omega
  have hNsmall : (-(deInt + (ndN : Int))).toNat ≤ 3 := by omega
  have hNwrap : IntTy.i32.wrap (-(deInt + (ndN : Int))) = (-(deInt + (ndN : Int))).toNat := by
    rw [wrap32_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hsumTo : IntTy.i32.toInt (IntTy.i32.wrap (deInt + (ndN : Int))) = deInt + (ndN : Int) :=
    toInt_wrap32 _ (by omega) (by omega)
  have hndTo : IntTy.i32.toInt ndN = (ndN : Int) := toInt32_small ndN (by omega)
  have hst48 := fddStoreU64 (lc := lc) (m := m) (ob := ob) (oo := oo) (blk := blkB)
    (idx := kB) (v := 48) h0 hm (by rw [hL]; omega) (by omega) (.var 5)
    (.cast IntTy.i8 (.const (.int IntTy.i32 48))) (evVarAt h5) (evCastI8Nat 48 (by omega))
  have hst48' : ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) .normal
      ⟨lc, m.upd ob (splice blkB (oo + kB) [48]), false⟩ := by simpa using hst48
  have hsetK1 := fdd_kInc_ex (k := kB)
    (m := m.upd ob (splice blkB (oo + kB) [48])) h5 (by omega)
  have h5A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 5 = some (.int IntTy.u64 (kB + 1)) := by
    simp [Locals.upd]
  have h0A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 0 = some (.ptr ob oo) := by simp [Locals.upd, h0]
  have hblk1len : (splice blkB (oo + kB) [48]).length = L := by
    have hs := splice_length blkB (oo + kB) [48] (by rw [hL]; simp; omega)
    rw [hL] at hs
    exact hs
  have hst46 := fddStoreU64 (lc := lc.upd 5 (.int IntTy.u64 (kB + 1)))
    (m := m.upd ob (splice blkB (oo + kB) [48])) (ob := ob) (oo := oo)
    (blk := splice blkB (oo + kB) [48]) (idx := kB + 1) (v := 46) h0A (Mem.upd_same _ _ _)
    (by rw [hblk1len]; omega) (by omega) (.var 5)
    (.cast IntTy.i8 (.const (.int IntTy.i32 46))) (evVarAt h5A) (evCastI8Nat 46 (by omega))
  have hst46' : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
      m.upd ob (splice blkB (oo + kB) [48]), false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) .normal
      ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
        (m.upd ob (splice blkB (oo + kB) [48])).upd ob
          (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46]), false⟩ := by
    simpa using hst46
  have hsetK2 := fdd_kInc_ex (k := kB + 1)
    (m := (m.upd ob (splice blkB (oo + kB) [48])).upd ob
      (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])) h5A (by omega)
  have hsA : splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46] =
      splice blkB (oo + kB) [48, 46] := by
    have h := splice_at blkB [48] [46] (oo + kB) (oo + (kB + 1))
      (by simp [List.length_singleton]; omega) (by rw [hL]; simp; omega)
    exact h
  have hmBase2 : ((m.upd ob (splice blkB (oo + kB) [48])).upd ob
      (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])) =
      m.upd ob (splice blkB (oo + kB) [48, 46]) := by
    rw [Mem.upd_upd, hsA]
  have hblk246 : (splice blkB (oo + kB) [48, 46]).length = L := by
    have hs := splice_length blkB (oo + kB) [48, 46] (by rw [hL]; simp; omega)
    rw [hL] at hs
    exact hs
  have hm2_ob : ((m.upd ob (splice blkB (oo + kB) [48])).upd ob
      (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])) ob =
      some (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46]) := Mem.upd_same _ _ _
  have hblk2len : (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46]).length = L := by
    rw [hsA]
    exact hblk246
  have hlc5_S5 : (((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5
      (.int IntTy.u64 (kB + 1 + 1))).upd 6 (.int IntTy.i32 0)) 5 =
      some (.int IntTy.u64 (kB + 2)) := by simp [Locals.upd]
  have hlc3_S5 : (((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5
      (.int IntTy.u64 (kB + 1 + 1))).upd 6 (.int IntTy.i32 0)) 3 =
      some (.int IntTy.i32 e32) := by simp [Locals.upd, h3]
  have hlc2_S5 : (((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5
      (.int IntTy.u64 (kB + 1 + 1))).upd 6 (.int IntTy.i32 0)) 2 =
      some (.int IntTy.i32 ndN) := by simp [Locals.upd, h2]
  obtain ⟨lcZ, mZ, hloopZ, hmZ, hl5Z, hl6Z, hframeZ⟩ :=
    fdd_zero_loop (.un .neg IntTy.i32 (.bin .add (some IntTy.i32) (.var 3) (.var 2)))
      (-(deInt + (ndN : Int))).toNat (-(deInt + (ndN : Int))).toNat 0 (kB + 2) ob oo L
      (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])
      (((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5
        (.int IntTy.u64 (kB + 1 + 1))).upd 6 (.int IntTy.i32 0))
      _ (by omega) (by omega) (by omega) (by omega) hblk2len
      (by simp [Locals.upd, h0]) hlc5_S5 (by simp [Locals.upd]) hm2_ob
      (fun m' lc' hfr => by
        have h3' : lc' 3 = some (.int IntTy.i32 e32) := by
          rw [hfr 3 (by decide) (by decide)]
          exact hlc3_S5
        have h2' : lc' 2 = some (.int IntTy.i32 ndN) := by
          rw [hfr 2 (by decide) (by decide)]
          exact hlc2_S5
        have hsumE : EvE Gen.prog ⟨lc', m', false⟩
            (.bin .add (some IntTy.i32) (.var 3) (.var 2))
            (.int IntTy.i32 (IntTy.i32.wrap (deInt + (ndN : Int)))) :=
          EvE.bin (evVarAt h3') (evVarAt h2')
            (evalBin_add_i32 e32 ndN deInt (ndN : Int) hdeint hndTo (by omega) (by omega))
        have hunE := EvE.un hsumE (evalUn_neg_i32_gen (IntTy.i32.wrap (deInt + (ndN : Int)))
          (deInt + (ndN : Int)) hsumTo (by omega) (by omega))
        rw [hNwrap] at hunE
        exact hunE)
  have hloop5E : ExS Gen.prog
      ⟨(((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5
        (.int IntTy.u64 (kB + 1 + 1))).upd 6 (.int IntTy.i32 0)),
        ((m.upd ob (splice blkB (oo + kB) [48])).upd ob
          (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])), false⟩
      Gen.tg3json__format_decimal_digits_loop5 .normal ⟨lcZ, mZ, false⟩ := hloopZ
  have hsB : splice (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])
      (oo + (kB + 2)) (List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)) =
      splice blkB (oo + kB) ([48, 46] ++
        List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)) := by
    rw [hsA]
    have h := splice_at blkB ([48, 46] : Block)
      (List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)) (oo + kB) (oo + (kB + 2))
      (by simp [List.length_replicate]; omega) (by rw [hL, List.length_replicate]; simp; omega)
    exact h
  have hmZclean : mZ = m.upd ob (splice blkB (oo + kB) ([48, 46] ++
      List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8))) := by
    rw [hmZ, hmBase2, hsB, Mem.upd_upd]
  have hblkZlen : (splice blkB (oo + kB) ([48, 46] ++
      List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8))).length = L := by
    have hs := splice_length blkB (oo + kB) ([48, 46] ++
      List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)) (by
        rw [hL, List.length_append, List.length_replicate]
        simp only [List.length_cons, List.length_nil]
        omega)
    rw [hL] at hs
    exact hs
  obtain ⟨lcF, mF, hloopF, hmF, hl5F, hl6F, hframeF⟩ :=
    fdd_copy_loop (.var 2) ndN ndN 0 (kB + 2 + (-(deInt + (ndN : Int))).toNat) ob oo dob doo L
      (splice (splice (splice blkB (oo + kB) [48]) (oo + (kB + 1)) [46])
        (oo + (kB + 2)) (List.replicate (-(deInt + (ndN : Int))).toNat 48)) dblk
      (lcZ.upd 6 (.int IntTy.i32 0)) mZ
      (by omega) hndlt (by omega) hdlen (by omega)
      (by rw [hsB]; exact hblkZlen) hsep
      (by
        rw [show (lcZ.upd 6 (.int IntTy.i32 0)) 0 = lcZ 0 by simp [Locals.upd]]
        rw [hframeZ 0 (by decide) (by decide)]
        simp [Locals.upd, h0])
      (by
        rw [show (lcZ.upd 6 (.int IntTy.i32 0)) 1 = lcZ 1 by simp [Locals.upd]]
        rw [hframeZ 1 (by decide) (by decide)]
        simp [Locals.upd, h1])
      (by
        rw [show (lcZ.upd 6 (.int IntTy.i32 0)) 5 = lcZ 5 by simp [Locals.upd]]
        rw [hl5Z])
      (by simp [Locals.upd])
      (by rw [hmZ]; exact Mem.upd_same _ _ _)
      (by
        rw [hmZ, hmBase2]
        simp [Mem.upd, hsep, Ne.symm hsep, hd])
      (fun m' lc' hfr => by
        apply evVarAt
        rw [hfr 2 (by decide) (by decide)]
        rw [show (lcZ.upd 6 (.int IntTy.i32 0)) 2 = lcZ 2 by simp [Locals.upd]]
        rw [hframeZ 2 (by decide) (by decide)]
        simp [Locals.upd, h2])
  have hloop6E : ExS Gen.prog
      ⟨(lcZ.upd 6 (.int IntTy.i32 0)), mZ, false⟩
      Gen.tg3json__format_decimal_digits_loop6 .normal ⟨lcF, mF, false⟩ := hloopF
  have hIdxFin : EvE Gen.prog ⟨lcF, mF, false⟩ (.index (.var 0) (.var 5) 1)
      (.ptr ob (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat + ndN))) := by
    have hmF_ob : mF ob = some (splice (splice (splice (splice blkB (oo + kB) [48])
        (oo + (kB + 1)) [46])
        (oo + (kB + 2)) (List.replicate (-(deInt + (ndN : Int))).toNat 48))
        (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat)) ((dblk.drop (doo + 0)).take ndN)) := by
      rw [hmF]; exact Mem.upd_same _ _ _
    have hlenF : (splice (splice (splice (splice blkB (oo + kB) [48])
        (oo + (kB + 1)) [46])
        (oo + (kB + 2)) (List.replicate (-(deInt + (ndN : Int))).toNat 48))
        (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat)) ((dblk.drop (doo + 0)).take ndN)).length = L := by
      have hsl : ((dblk.drop (doo + 0)).take ndN).length ≤ ndN := by
        simp only [List.length_take]
        exact Nat.min_le_left _ _
      have hbaseZlen : (splice (splice (splice blkB (oo + kB) [48])
          (oo + (kB + 1)) [46]) (oo + (kB + 2))
          (List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8))).length = L := by
        rw [hsB]; exact hblkZlen
      have hs := splice_length (splice (splice (splice blkB (oo + kB) [48])
          (oo + (kB + 1)) [46]) (oo + (kB + 2))
          (List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)))
        (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat)) ((dblk.drop (doo + 0)).take ndN)
        (by rw [hbaseZlen]; omega)
      omega
    have hl5' : lcF 5 = some (.int IntTy.u64
        (kB + 2 + (-(deInt + (ndN : Int))).toNat + ndN)) := by
      rw [hl5F]
    have h0' : lcF 0 = some (.ptr ob oo) := by
      rw [hframeF 0 (by decide) (by decide)]
      rw [show (lcZ.upd 6 (.int IntTy.i32 0)) 0 = lcZ 0 by simp [Locals.upd],
        hframeZ 0 (by decide) (by decide)]
      simp [Locals.upd, h0]
    exact fddIdxU64 (lc := lcF) (m := mF) (ob := ob) (oo := oo) (b := 0)
      (blk := splice (splice (splice (splice blkB (oo + kB) [48])
        (oo + (kB + 1)) [46])
        (oo + (kB + 2)) (List.replicate (-(deInt + (ndN : Int))).toNat 48))
        (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat)) ((dblk.drop (doo + 0)).take ndN))
      (idx := kB + 2 + (-(deInt + (ndN : Int))).toNat + ndN) h0' hmF_ob
      (by rw [hlenF]; omega) (.var 5) (evVarAt hl5')
  refine ⟨lcF, mF, ?_, ?_⟩
  · exact ExS.seq hst48' (ExS.seq hsetK1 (ExS.seq hst46' (ExS.seq hsetK2
      (ExS.seq (ExS.seq evSet6Zero hloop5E) (ExS.seq (ExS.seq evSet6Zero hloop6E) (ExS.ret hIdxFin))))))
  · have hsl : ((dblk.drop (doo + 0)).take ndN).length ≤ ndN := by
      simp only [List.length_take]
      exact Nat.min_le_left _ _
    have hoffC : oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat) =
        oo + kB + ([48, 46] ++ List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)).length := by
      simp only [List.length_append, List.length_replicate]
      simp only [List.length_cons, List.length_nil]
      omega
    have hroomC : oo + kB + ([48, 46] ++
        List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8)).length +
        ((dblk.drop (doo + 0)).take ndN).length ≤ blkB.length := by
      rw [hL, List.length_append, List.length_replicate]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hmF, hmZclean, hsB, Mem.upd_upd]
    rw [splice_at blkB ([48, 46] ++ List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8))
      ((dblk.drop (doo + 0)).take ndN) (oo + kB)
      (oo + (kB + 2 + (-(deInt + (ndN : Int))).toNat)) hoffC hroomC]
    simp only [Nat.add_zero]


private def fddSciRetDelta (u8 : Nat) : Nat :=
  (if IntTy.toInt IntTy.i32 u8 < 0 then 2 else 1) +
    (decDigits (if IntTy.toInt IntTy.i32 u8 < 0 then 4294967296 - u8 else u8)).length

private def fddSciPre (dblk : Block) (doo ndN : Nat) (hdoo : doo + 0 < dblk.length) : Block :=
  [dblk[doo + 0]] ++
    (if 1 < ndN then ([46] : Block) ++ (dblk.drop (doo + 1)).take (ndN - 1) else [])

private def fddWeBlock (u8 : Nat) : Block :=
  ([101] : Block) ++ (if IntTy.toInt IntTy.i32 u8 < 0 then ([45] : Block) else []) ++
    decDigits (if IntTy.toInt IntTy.i32 u8 < 0 then 4294967296 - u8 else u8) ++ [0]

private def fddSpec (dblk : Block) (doo ndN u8 : Nat) (hdoo : doo + 0 < dblk.length)
    (de : Int) (kB : Nat) : Block × Nat :=
  let oe := IntTy.toInt IntTy.i32 u8
  if oe < -4 ∨ oe ≥ 16 then
    (fddSciPre dblk doo ndN hdoo ++ fddWeBlock u8,
      kB + (fddSciPre dblk doo ndN hdoo).length + fddSciRetDelta u8)
  else if 0 ≤ de then
    ((dblk.drop doo).take ndN ++ List.replicate de.toNat (48 : UInt8),
      kB + ndN + de.toNat)
  else if 0 < de + (ndN : Int) then
    (((dblk.drop doo).take (de + (ndN : Int)).toNat) ++ [46] ++
      (dblk.drop (doo + (de + (ndN : Int)).toNat)).take (ndN - (de + (ndN : Int)).toNat),
      kB + ndN + 1)
  else
    (([48, 46] : Block) ++ List.replicate (-(de + (ndN : Int))).toNat (48 : UInt8) ++
      (dblk.drop doo).take ndN,
      kB + 2 + (-(de + (ndN : Int))).toNat + ndN)

private theorem fddSciPre_len (dblk : Block) (doo ndN : Nat)
    (hdlen : doo + ndN ≤ dblk.length) (hnd1 : 1 ≤ ndN) :
    (fddSciPre dblk doo ndN (by omega)).length = (if 1 < ndN then 1 + ndN else 1) := by
  unfold fddSciPre
  by_cases h : 1 < ndN
  · simp only [h, ↓reduceIte, List.length_append, List.length_singleton, List.length_take,
      List.length_drop]
    omega
  · simp [h]

private def fddSciBlock : Stmt :=
  (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.load (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 1))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .skip) (.seq (.call (some 7) 274 [(.index (.var 0) (.var 5) 1), (.var 8)]) (.ret (some (.var 7)))))))

private theorem fdd_ed_len_le (u8 : Nat) (hu8lt : u8 < 4294967296) (hu8min : u8 ≠ 2147483648) :
    (decDigits (if IntTy.toInt IntTy.i32 u8 < 0 then 4294967296 - u8 else u8)).length ≤ 10 := by
  by_cases hneg : IntTy.i32.toInt u8 < 0
  · rw [if_pos (show IntTy.toInt IntTy.i32 u8 < 0 from hneg)]
    by_cases hge : 2147483648 ≤ u8
    · rw [toInt32_large u8 hu8lt hge] at hneg
      apply fdd_decDigits_le_10
      omega
    · rw [toInt32_small u8 (by omega)] at hneg
      omega
  · rw [if_neg (show ¬ IntTy.toInt IntTy.i32 u8 < 0 from hneg)]
    by_cases hge : 2147483648 ≤ u8
    · rw [toInt32_large u8 hu8lt hge] at hneg
      omega
    · exact fdd_decDigits_le_10 u8 (by omega)

private theorem fddWeBlock_len_le (u8 : Nat) (hu8lt : u8 < 4294967296)
    (hu8min : u8 ≠ 2147483648) : (fddWeBlock u8).length ≤ 14 := by
  have hed := fdd_ed_len_le u8 hu8lt hu8min
  unfold fddWeBlock
  by_cases h : IntTy.toInt IntTy.i32 u8 < 0
  · simp only [h, ↓reduceIte] at hed ⊢
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]
    omega
  · simp only [h, ↓reduceIte] at hed ⊢
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton]
    omega

private theorem fdd_sci_tail {lc : Locals} {m : Mem} {ob oo kE u8 : Nat}
    {baseBlk : Block} {kB : Nat} {preBytes : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h5 : lc 5 = some (.int IntTy.u64 kE))
    (h8 : lc 8 = some (.int IntTy.i32 u8))
    (hu8lt : u8 < 4294967296) (hu8min : u8 ≠ 2147483648)
    (hm : m ob = some (splice baseBlk (oo + kB) preBytes))
    (hkE : kE = kB + preBytes.length)
    (hroom : oo + kE + 24 ≤ (splice baseBlk (oo + kB) preBytes).length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.call (some 7) 274 [(.index (.var 0) (.var 5) 1), (.var 8)])
        (.ret (some (.var 7))))
      (.ret (some (.ptr ob (oo + (kB + preBytes.length + fddSciRetDelta u8)))))
      ⟨lc.upd 7 (.ptr ob (oo + (kE + fddSciRetDelta u8))), m', false⟩ ∧
      m' = m.upd ob (splice (splice baseBlk (oo + kB) preBytes) (oo + kE) (fddWeBlock u8)) := by
  have hIdx : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 0) (.var 5) 1) (.ptr ob (oo + kE)) :=
    fddIdxU64 (lc := lc) (m := m) (ob := ob) (oo := oo) (b := 0) (idx := kE) h0 hm
      (by omega) (.var 5) (evVarAt h5)
  obtain ⟨m', hcall, hm'⟩ := write_exp_call_dst (d := 7) (u := u8)
    (hroom := hroom) (hm := hm) hIdx (evVarAt h8) hu8lt hu8min
  have hIdxRet : EvE Gen.prog ⟨lc.upd 7 (.ptr ob (oo + kE + fddSciRetDelta u8)), m', false⟩
      (.var 7) (.ptr ob (oo + kE + fddSciRetDelta u8)) :=
    evVarAt (by simp [Locals.upd])
  refine ⟨m', ?_, hm'⟩
  have hseq := ExS.seq hcall (ExS.ret hIdxRet)
  rw [hkE] at hseq ⊢
  simpa only [Nat.add_assoc, fddSciRetDelta] using hseq

private theorem fdd_branch_sci {lc : Locals} {m : Mem} {ob oo dob doo kB ndN u8 L : Nat}
    {oe : Int} {blkB dblk : Block} (hdoo : doo + 0 < dblk.length)
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN))
    (h5 : lc 5 = some (.int IntTy.u64 kB)) (hkB : kB ≤ 2)
    (h8 : lc 8 = some (.int IntTy.i32 u8))
    (hu8lt : u8 < 4294967296) (hu8to : IntTy.i32.toInt u8 = oe)
    (hu8min : u8 ≠ 2147483648)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hsci : oe < -4 ∨ oe ≥ 16)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blkB) (hL : blkB.length = L)
    (hroom : oo + (kB + ndN) + 64 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ fddSciBlock
      (.ret (some (.ptr ob
        (oo + (kB + (fddSciPre dblk doo ndN hdoo).length + fddSciRetDelta u8)))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo ++ fddWeBlock u8)) := by
  have hndlt : ndN ≤ 2147483647 := by omega
  have hb0 : (dblk[doo + 0]).toNat < 256 := u8_lt _
  have hst0 := fddStoreU64 (lc := lc) (m := m) (ob := ob) (oo := oo) (blk := blkB)
    (idx := kB) (v := (dblk[doo + 0]).toNat) h0 hm (by rw [hL]; omega) hb0 (.var 5)
    (.load (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1)) (evVarAt h5)
    (fddLoadI32 (dob := dob) (doo := doo) (idx := 0) h1 hd (by omega) (by omega)
      (.const (.int IntTy.i32 0)) (EvE.const _))
  have hst0' : ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
        (.load (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1))) .normal
      ⟨lc, m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩ := by
    rw [u8_roundtrip] at hst0
    exact hst0
  have hsetK1 := fdd_kInc_ex (k := kB)
    (m := m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])) h5 (by omega)
  have hB1len : (splice blkB (oo + kB) [dblk[doo + 0]]).length = L := by
    have hs := splice_length blkB (oo + kB) [dblk[doo + 0]] (by rw [hL]; simp; omega)
    rw [hL] at hs
    exact hs
  have h5A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 5 = some (.int IntTy.u64 (kB + 1)) := by
    simp [Locals.upd]
  have h0A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 0 = some (.ptr ob oo) := by simp [Locals.upd, h0]
  have h2A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 2 = some (.int IntTy.i32 ndN) := by
    simp [Locals.upd, h2]
  have h8A : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 8 = some (.int IntTy.i32 u8) := by
    simp [Locals.upd, h8]
  have hm1_ob : (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])) ob =
      some (splice blkB (oo + kB) [dblk[doo + 0]]) := Mem.upd_same _ _ _
  have hdA : (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])) dob = some dblk := by
    simp [Mem.upd, hsep, Ne.symm hsep, hd]
  have hcondRaw := EvE.bin (evVarAt (m := m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]))
    (ro := false) h2A)
    (EvE.const _)
    (evalBin_gt_i32 ndN 1 (ndN : Int) 1 (toInt32_small ndN (by omega)) (toInt32_small 1 (by decide)))
  by_cases hnd1gt : 1 < ndN
  · have hdgt : decide ((ndN : Int) > 1) = true := by
      simp only [decide_eq_true_eq]
      omega
    rw [hdgt] at hcondRaw
    have hst46 := fddStoreU64 (lc := lc.upd 5 (.int IntTy.u64 (kB + 1)))
      (m := m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])) (ob := ob) (oo := oo)
      (blk := splice blkB (oo + kB) [dblk[doo + 0]]) (idx := kB + 1) (v := 46) h0A hm1_ob
      (by rw [hB1len]; omega) (by omega) (.var 5)
      (.cast IntTy.i8 (.const (.int IntTy.i32 46))) (evVarAt h5A) (evCastI8Nat 46 (by omega))
    have hst46' : ExS Gen.prog
        ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩
        (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) .normal
        ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
            (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]), false⟩ := by
      simpa using hst46
    have hsetK2 := fdd_kInc_ex (k := kB + 1)
      (m := (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
        (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46])) h5A (by omega)
    have hset61 : ExS Gen.prog
        ⟨(lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5 (.int IntTy.u64 (kB + 1 + 1)),
          (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
            (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]), false⟩
        (.set 6 (.const (.int IntTy.i32 1))) .normal
        ⟨((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5 (.int IntTy.u64 (kB + 1 + 1))).upd 6
            (.int IntTy.i32 1),
          (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
            (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]), false⟩ :=
      ExS.set (EvE.const _)
    have hs1 : splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46] =
        splice blkB (oo + kB) ([dblk[doo + 0]] ++ [46]) :=
      splice_at blkB [dblk[doo + 0]] [46] (oo + kB) (oo + (kB + 1))
        (by simp; omega) (by rw [hL]; simp; omega)
    have hs2 : splice (splice (splice blkB (oo + kB) [dblk[doo + 0]])
        (oo + (kB + 1)) [46]) (oo + (kB + 2)) ((dblk.drop (doo + 1)).take (ndN - 1)) =
        splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo) := by
      rw [hs1]
      have hpre : fddSciPre dblk doo ndN hdoo =
          ([dblk[doo + 0]] ++ [46]) ++ (dblk.drop (doo + 1)).take (ndN - 1) := by
        unfold fddSciPre
        rw [if_pos hnd1gt, List.append_assoc]
      rw [hpre]
      exact splice_at blkB ([dblk[doo + 0]] ++ [46]) ((dblk.drop (doo + 1)).take (ndN - 1))
        (oo + kB) (oo + (kB + 2)) (by simp; omega)
        (by
          simp only [List.length_append, List.length_singleton, List.length_take,
            List.length_cons, List.length_nil, hL]
          omega)
    have hblk2len : (splice (splice blkB (oo + kB) [dblk[doo + 0]])
        (oo + (kB + 1)) [46]).length = L := by
      rw [hs1]
      have hs := splice_length blkB (oo + kB) ([dblk[doo + 0]] ++ [46]) (by rw [hL]; simp; omega)
      rw [hL] at hs
      exact hs
    obtain ⟨lcL, mL, hloop0, hmL, hl5L, hl6L, hframeL⟩ :=
      fdd_copy_loop (.var 2) ndN (ndN - 1) 1 (kB + 2) ob oo dob doo L
        (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]) dblk
        (((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5 (.int IntTy.u64 (kB + 1 + 1))).upd 6
          (.int IntTy.i32 1))
        ((m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
          (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]))
        (by omega) hndlt (by omega) (by omega) (by omega) hblk2len hsep
        (by simp [Locals.upd, h0]) (by simp [Locals.upd, h1]) (by simp [Locals.upd])
        (by simp [Locals.upd]) (Mem.upd_same _ _ _)
        (by simp [Mem.upd, hsep, Ne.symm hsep, hd])
        (fun m' lc' hfr => by
          apply evVarAt
          rw [hfr 2 (by decide) (by decide)]
          simp [Locals.upd, h2])
    have hloop0' : ExS Gen.prog
        ⟨((lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 5 (.int IntTy.u64 (kB + 1 + 1))).upd 6
            (.int IntTy.i32 1),
          (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])).upd ob
            (splice (splice blkB (oo + kB) [dblk[doo + 0]]) (oo + (kB + 1)) [46]), false⟩
        Gen.tg3json__format_decimal_digits_loop0 .normal ⟨lcL, mL, false⟩ := hloop0
    have hThen : ExS Gen.prog
        ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩
        (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .normal ⟨lcL, mL, false⟩ :=
      ExS.seq hst46' (ExS.seq hsetK2 (ExS.seq hset61 hloop0'))
    have hite : ExS Gen.prog
        ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩
        (.ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 1)))
          (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .skip)
        .normal ⟨lcL, mL, false⟩ :=
      ExS.ite (bc := true) (b := .skip) hcondRaw (truthy_boolVal true) hThen
    have hmLclean : mL = m.upd ob (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)) := by
      simp only [hmL, Mem.upd_upd, hs2]
    have hprelen : (fddSciPre dblk doo ndN hdoo).length = 1 + ndN := by
      rw [fddSciPre_len dblk doo ndN hdlen hnd1, if_pos hnd1gt]
    have hkL : lcL 5 = some (.int IntTy.u64 (kB + (fddSciPre dblk doo ndN hdoo).length)) := by
      rw [hl5L, hprelen]
      exact congrArg (fun n => some (Val.int IntTy.u64 n)) (by omega : kB + 2 + (ndN - 1) = kB + (1 + ndN))
    have hmLblk : mL ob = some (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)) := by
      rw [hmLclean]; exact Mem.upd_same _ _ _
    have hlenPre : (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)).length = L := by
      have hs := splice_length blkB (oo + kB) (fddSciPre dblk doo ndN hdoo) (by rw [hL, hprelen]; omega)
      rw [hL] at hs
      exact hs
    have hweL := fddWeBlock_len_le u8 hu8lt hu8min
    obtain ⟨mEnd, hTail, hmEnd⟩ := fdd_sci_tail
      (lc := lcL) (m := mL)
      (kE := kB + (fddSciPre dblk doo ndN hdoo).length)
      (by rw [hframeL 0 (by decide) (by decide)]; simp [Locals.upd, h0])
      hkL
      (by rw [hframeL 8 (by decide) (by decide)]; exact h8A)
      hu8lt hu8min hmLblk (by omega) (by rw [hlenPre]; omega)
    refine ⟨lcL.upd 7 (.ptr ob (oo + (kB + (fddSciPre dblk doo ndN hdoo).length + fddSciRetDelta u8))), mEnd, ?_, ?_⟩
    · exact ExS.seq hst0' (ExS.seq hsetK1 (ExS.seq hite hTail))
    · rw [hmEnd, hmLclean, Mem.upd_upd]
      congr 1
      have hweL := fddWeBlock_len_le u8 hu8lt hu8min
      have hpreL : (fddSciPre dblk doo ndN hdoo).length ≤ 1 + ndN := by
        rw [fddSciPre_len dblk doo ndN hdlen hnd1]
        split <;> omega
      exact splice_at blkB (fddSciPre dblk doo ndN hdoo) (fddWeBlock u8) (oo + kB)
        (oo + (kB + (fddSciPre dblk doo ndN hdoo).length)) (by omega)
        (by rw [hL]; omega)
  · have hdgt : decide ((ndN : Int) > 1) = false := by
      simp only [decide_eq_false_iff_not, GT.gt]
      omega
    rw [hdgt] at hcondRaw
    have hite : ExS Gen.prog
        ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩
        (.ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 1)))
          (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .skip)
        .normal ⟨lc.upd 5 (.int IntTy.u64 (kB + 1)),
          m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]), false⟩ :=
      ExS.ite (bc := false) (a := _) (b := .skip) hcondRaw (truthy_boolVal false) ExS.skip
    have hpre1 : fddSciPre dblk doo ndN hdoo = [dblk[doo + 0]] := by
      simp [fddSciPre, hnd1gt]
    have hlenPre : (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)).length = L := by
      rw [hpre1]
      exact hB1len
    have hm1pre : m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]) =
        m.upd ob (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)) := by
      rw [hpre1]
    have hk1 : (lc.upd 5 (.int IntTy.u64 (kB + 1))) 5 =
        some (.int IntTy.u64 (kB + (fddSciPre dblk doo ndN hdoo).length)) := by
      rw [hpre1]
      simp [h5A]
    have hm1ob : (m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]])) ob =
        some (splice blkB (oo + kB) (fddSciPre dblk doo ndN hdoo)) := by
      rw [hpre1]
      exact hm1_ob
    have hweL := fddWeBlock_len_le u8 hu8lt hu8min
    have hweL := fddWeBlock_len_le u8 hu8lt hu8min
    have hkEq1 : kB + 1 = kB + (fddSciPre dblk doo ndN hdoo).length := by
      rw [hpre1]; simp
    have hkEq2 : kB + (fddSciPre dblk doo ndN hdoo).length = kB + 1 := by omega
    obtain ⟨mEnd, hTail, hmEnd⟩ := fdd_sci_tail
      (lc := lc.upd 5 (.int IntTy.u64 (kB + 1)))
      (m := m.upd ob (splice blkB (oo + kB) [dblk[doo + 0]]))
      (kE := kB + (fddSciPre dblk doo ndN hdoo).length) h0A hk1
      (by rw [show (lc.upd 5 (.int IntTy.u64 (kB + 1))) 8 = lc 8 from by simp [Locals.upd]]; exact h8)
      hu8lt hu8min hm1ob (by rfl) (by rw [hlenPre]; omega)
    refine ⟨(lc.upd 5 (.int IntTy.u64 (kB + 1))).upd 7 (.ptr ob (oo + (kB + (fddSciPre dblk doo ndN hdoo).length + fddSciRetDelta u8))), mEnd, ?_, ?_⟩
    · exact ExS.seq hst0' (ExS.seq hsetK1 (ExS.seq hite hTail))
    · rw [hmEnd, hm1pre, Mem.upd_upd]
      congr 1
      have hoff : oo + (kB + (fddSciPre dblk doo ndN hdoo).length) =
          oo + kB + (fddSciPre dblk doo ndN hdoo).length := by omega
      rw [splice_at blkB (fddSciPre dblk doo ndN hdoo) (fddWeBlock u8) (oo + kB)
        (oo + (kB + (fddSciPre dblk doo ndN hdoo).length)) hoff
        (by rw [hL]; omega)]




private def fddOutputExpBits (deInt : Int) (ndN : Nat) : Nat :=
  IntTy.i32.wrap (deInt + (ndN : Int) - 1)

private def fddRestBlock : Stmt :=
  (.seq (.ite (.lor (.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4)))) (.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.load (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 1))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .skip) (.seq (.call (some 7) 274 [(.index (.var 0) (.var 5) 1), (.var 8)]) (.ret (some (.var 7))))))) .skip) (.seq (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop1) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop2) (.ret (some (.index (.var 0) (.var 5) 1))))) .skip) (.seq (.ite (.bin .gt (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 0))) (.seq (.set 9 (.bin .add (some IntTy.i32) (.var 3) (.var 2))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop3) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq Gen.tg3json__format_decimal_digits_loop4 (.ret (some (.index (.var 0) (.var 5) 1)))))))) .skip) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop5) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop6) (.ret (some (.index (.var 0) (.var 5) 1))))))))))))

private theorem fddRestBlock_eq : fddRestBlock =
    .seq (.ite (.lor (.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4)))) (.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16)))) fddSciBlock .skip)
      (.seq (.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))) ((.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop1) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop2) (.ret (some (.index (.var 0) (.var 5) 1)))))) .skip)
        (.seq (.ite (.bin .gt (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 0))) ((.seq (.set 9 (.bin .add (some IntTy.i32) (.var 3) (.var 2))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop3) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq Gen.tg3json__format_decimal_digits_loop4 (.ret (some (.index (.var 0) (.var 5) 1))))))))) .skip) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 48)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop5) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop6) (.ret (some (.index (.var 0) (.var 5) 1)))))))))))) := rfl

private theorem fdd_after_sign {lc : Locals} {m : Mem} {ob oo dob doo kB ndN u8 e32 L : Nat}
    {oe deInt : Int} {blkB dblk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN)) (h3 : lc 3 = some (.int IntTy.i32 e32))
    (h5 : lc 5 = some (.int IntTy.u64 kB)) (hkB : kB ≤ 2)
    (h8 : lc 8 = some (.int IntTy.i32 u8))
    (he32lt32 : e32 < 4294967296)
    (hu8lt : u8 < 4294967296) (hu8to : IntTy.toInt IntTy.i32 u8 = oe)
    (hoeEq : oe = deInt + (ndN : Int) - 1) (hu8min : u8 ≠ 2147483648)
    (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdeLo : -100000 ≤ deInt) (hdeHi : deInt ≤ 100000)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blkB) (hL : blkB.length = L)
    (hroom : oo + (kB + ndN) + 100200 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ fddRestBlock
      (.ret (some (.ptr ob (oo + (fddSpec dblk doo ndN u8 (by omega) deInt kB).2))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blkB (oo + kB)
        (fddSpec dblk doo ndN u8 (by omega) deInt kB).1) := by
  have hndlt : ndN < 2147483648 := by omega
  have hndTo : IntTy.i32.toInt ndN = (ndN : Int) := toInt32_small ndN hndlt
  have hUn4 : EvE Gen.prog ⟨lc, m, false⟩ ((.un .neg IntTy.i32 (.const (.int IntTy.i32 4))))
      (.int IntTy.i32 (IntTy.i32.wrap (-4))) :=
    EvE.un (EvE.const _) (evalUn_neg_i32_gen 4 4 (by decide) (by decide) (by decide))
  have he4to : IntTy.i32.toInt (IntTy.i32.wrap (-4)) = -4 :=
    toInt_wrap32 (-4) (by decide) (by decide)
  have eLt := EvE.bin (evVarAt (m := m) (ro := false) h8) hUn4
    (evalBin_lt_i32 u8 (IntTy.i32.wrap (-4)) oe (-4) hu8to he4to)
  have eGe16 := EvE.bin (evVarAt (m := m) (ro := false) h8) (EvE.const _)
    (evalBin_ge_i32_fdd u8 16 oe 16 hu8to (by decide))
  have hsciSpec : fddSpec dblk doo ndN u8 (by omega) deInt kB =
      (if IntTy.toInt IntTy.i32 u8 < -4 ∨ IntTy.toInt IntTy.i32 u8 ≥ 16 then
        (fddSciPre dblk doo ndN (by omega) ++ fddWeBlock u8,
          kB + (fddSciPre dblk doo ndN (by omega)).length + fddSciRetDelta u8)
       else if 0 ≤ deInt then
        ((dblk.drop doo).take ndN ++ List.replicate deInt.toNat (48 : UInt8),
          kB + ndN + deInt.toNat)
       else if 0 < deInt + (ndN : Int) then
        (((dblk.drop doo).take (deInt + (ndN : Int)).toNat) ++ [46] ++
          (dblk.drop (doo + (deInt + (ndN : Int)).toNat)).take
            (ndN - (deInt + (ndN : Int)).toNat), kB + ndN + 1)
       else
        (([48, 46] : Block) ++ List.replicate (-(deInt + (ndN : Int))).toNat (48 : UInt8) ++
          (dblk.drop doo).take ndN, kB + 2 + (-(deInt + (ndN : Int))).toNat + ndN)) := by
    unfold fddSpec
    rfl
  by_cases hsci : IntTy.toInt IntTy.i32 u8 < -4 ∨ IntTy.toInt IntTy.i32 u8 ≥ 16
  · have hcondEv : EvE Gen.prog ⟨lc, m, false⟩ ((.lor (.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4)))) (.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16))))) (boolVal true) := by
      by_cases hlt : IntTy.toInt IntTy.i32 u8 < -4
      · have hd1 : decide (oe < -4) = true := by
          simp only [decide_eq_true_eq]
          rw [hu8to] at hlt
          exact hlt
        have eLt' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4))))) (boolVal true) := by
          simpa only [hd1] using eLt
        exact EvE.lor_true eLt' (truthy_boolVal true)
      · have hge : oe ≥ 16 := by
          have : ¬ oe < -4 := by rw [← hu8to]; exact hlt
          omega
        have hd1 : decide (oe < -4) = false := by
          simp only [decide_eq_false_iff_not]
          rw [← hu8to]
          omega
        have hd2 : decide (oe ≥ 16) = true := by
          simp only [decide_eq_true_eq]
          exact hge
        have eLt' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4))))) (boolVal false) := by
          simpa only [hd1] using eLt
        have eGe' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16)))) (boolVal true) := by
          simpa only [hd2] using eGe16
        exact EvE.lor_false eLt' (truthy_boolVal false) eGe' (truthy_boolVal true)
    obtain ⟨lcB, mB, hB, hmB⟩ := fdd_branch_sci (doo := doo) (dblk := dblk)
      (hdoo := by omega) h0 h1 h2 h5 hkB h8 hu8lt hu8to hu8min hnd1 hndmax
      (by rw [hu8to] at hsci; exact hsci) hdlen hd hsep hm hL (by omega)
    refine ⟨lcB, mB, ?_, ?_⟩
    · rw [fddRestBlock_eq]
      simp only [hsciSpec, if_pos hsci]
      exact ExS.seq_ret (ExS.ite (bc := true) (b := .skip) hcondEv (truthy_boolVal true) hB)
    · rw [hmB, hsciSpec, if_pos hsci]
  · have hsci' : ¬ (oe < -4 ∨ oe ≥ 16) := by
      rw [← hu8to]
      exact hsci
    have hplain : -4 ≤ deInt + (ndN : Int) - 1 := by rw [← hoeEq]; omega
    have hd1 : decide (oe < -4) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    have hd2 : decide (oe ≥ 16) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    have eLt' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4))))) (boolVal false) := by
      simpa only [hd1] using eLt
    have eGe' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16)))) (boolVal false) := by
      simpa only [hd2] using eGe16
    have hcondFalse : EvE Gen.prog ⟨lc, m, false⟩ ((.lor (.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4)))) (.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16))))) (boolVal false) :=
      EvE.lor_false eLt' (truthy_boolVal false) eGe' (truthy_boolVal false)
    have hsciSkip : ExS Gen.prog ⟨lc, m, false⟩ ((.ite (.lor (.bin .lt (some IntTy.i32) (.var 8) (.un .neg IntTy.i32 (.const (.int IntTy.i32 4)))) (.bin .ge (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 16)))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.load (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 1))) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq (.set 6 (.const (.int IntTy.i32 1))) Gen.tg3json__format_decimal_digits_loop0))) .skip) (.seq (.call (some 7) 274 [(.index (.var 0) (.var 5) 1), (.var 8)]) (.ret (some (.var 7))))))) .skip)) .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) (a := _) (b := .skip) hcondFalse (truthy_boolVal false) ExS.skip
    have eGe0 := EvE.bin (evVarAt (m := m) (ro := false) h3) (EvE.const _)
      (evalBin_ge_i32_fdd e32 0 deInt 0 hdeint (by decide))
    have eMidSum := EvE.bin (evVarAt (m := m) (ro := false) h3)
      (evVarAt (m := m) (ro := false) h2)
      (evalBin_add_i32 e32 ndN deInt (ndN : Int) hdeint hndTo (by omega) (by omega))
    have hSumTo : IntTy.i32.toInt (IntTy.i32.wrap (deInt + (ndN : Int))) =
        deInt + (ndN : Int) := toInt_wrap32 _ (by omega) (by omega)
    have eMidGt := EvE.bin eMidSum (EvE.const _)
      (evalBin_gt_i32 (IntTy.i32.wrap (deInt + (ndN : Int))) 0 (deInt + (ndN : Int)) 0 hSumTo
        (by decide))
    by_cases hge0 : 0 ≤ deInt
    · have hdG : decide (deInt ≥ 0) = true := by
        simp only [decide_eq_true_eq]
        exact hge0
      have eGe0' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))) (boolVal true) := by
        simpa only [hdG] using eGe0
      have he32lt : e32 < 2147483648 := by
        by_cases hc : e32 < 2147483648
        · exact hc
        · exfalso
          have hc' : 2147483648 ≤ e32 := by omega
          rw [toInt32_large e32 he32lt32 hc'] at hdeint
          omega
      have he32eq : e32 = deInt.toNat := by
        rw [toInt32_small e32 he32lt] at hdeint
        omega
      obtain ⟨lcB, mB, hB, hmB⟩ := fdd_branch_ge0 (deInt := deInt.toNat) h0 h1 h2 h3 h5 hkB
        hnd1 hndmax (by omega) he32lt (by rw [hdeint]; omega) hdlen hd hsep hm hL (by omega)
      refine ⟨lcB, mB, ?_, ?_⟩
      · rw [fddRestBlock_eq]
        simp only [hsciSpec, if_neg hsci, if_pos hge0, ← he32eq]
        exact ExS.seq hsciSkip (ExS.seq_ret
          (ExS.ite (bc := true) (b := .skip) eGe0' (truthy_boolVal true) hB))
      · rw [hmB, hsciSpec]
        rw [if_neg hsci, if_pos hge0, ← he32eq]
    · have hdeneg : deInt < 0 := by omega
      have hdG : decide (deInt ≥ 0) = false := by
        simp only [decide_eq_false_iff_not]
        exact hge0
      have eGe0' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))) (boolVal false) := by
        simpa only [hdG] using eGe0
      have hge0Skip : ExS Gen.prog ⟨lc, m, false⟩ ((.ite (.bin .ge (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop1) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop2) (.ret (some (.index (.var 0) (.var 5) 1))))) .skip)) .normal ⟨lc, m, false⟩ :=
        ExS.ite (bc := false) (a := _) (b := .skip) eGe0' (truthy_boolVal false) ExS.skip
      by_cases hmid : deInt + (ndN : Int) > 0
      · have hdM : decide (deInt + (ndN : Int) > 0) = true := by
          simp only [decide_eq_true_eq]
          exact hmid
        have eMid' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .gt (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 0)))) (boolVal true) := by
          simpa only [hdM] using eMidGt
        obtain ⟨lcB, mB, hB, hmB⟩ := fdd_branch_mid h0 h1 h2 h3 h5 hkB hnd1 hndmax hdeint
          hdeneg hmid hdlen hd hsep hm hL (by omega)
        refine ⟨lcB, mB, ?_, ?_⟩
        · rw [fddRestBlock_eq]
          simp only [hsciSpec, if_neg hsci, if_neg hge0, if_pos (show 0 < deInt + (ndN : Int) from hmid)]
          exact ExS.seq hsciSkip (ExS.seq hge0Skip (ExS.seq_ret
            (ExS.ite (bc := true) (b := .skip) eMid' (truthy_boolVal true) hB)))
        · rw [hmB, hsciSpec, if_neg hsci, if_neg hge0]
          rw [if_pos (show 0 < deInt + (ndN : Int) from hmid)]
      · have hdM : decide (deInt + (ndN : Int) > 0) = false := by
          simp only [decide_eq_false_iff_not]
          exact hmid
        have eMid' : EvE Gen.prog ⟨lc, m, false⟩ ((.bin .gt (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 0)))) (boolVal false) := by
          simpa only [hdM] using eMidGt
        have hmidSkip : ExS Gen.prog ⟨lc, m, false⟩ ((.ite (.bin .gt (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 0))) (.seq (.set 9 (.bin .add (some IntTy.i32) (.var 3) (.var 2))) (.seq (.seq (.set 6 (.const (.int IntTy.i32 0))) Gen.tg3json__format_decimal_digits_loop3) (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 46)))) (.seq (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) (.seq Gen.tg3json__format_decimal_digits_loop4 (.ret (some (.index (.var 0) (.var 5) 1)))))))) .skip)) .normal ⟨lc, m, false⟩ :=
          ExS.ite (bc := false) (a := _) (b := .skip) eMid' (truthy_boolVal false) ExS.skip
        have hdle : deInt + (ndN : Int) ≤ 0 := by omega
        obtain ⟨lcB, mB, hB, hmB⟩ := fdd_branch_le0 h0 h1 h2 h3 h5 hkB hnd1 hndmax hdeint
          hdeneg hdle hplain hdlen hd hsep hm hL (by omega)
        refine ⟨lcB, mB, ?_, ?_⟩
        · rw [fddRestBlock_eq]
          simp only [hsciSpec, if_neg hsci, if_neg hge0,
            if_neg (show ¬ 0 < deInt + (ndN : Int) from by omega)]
          exact ExS.seq hsciSkip (ExS.seq hge0Skip (ExS.seq hmidSkip hB))
        · rw [hmB, hsciSpec, if_neg hsci, if_neg hge0]
          rw [if_neg (show ¬ 0 < deInt + (ndN : Int) from by omega)]


private theorem fddSpec_bytes_len_le (dblk : Block) (doo ndN u8 : Nat)
    (hdoo : doo + 0 < dblk.length) (hdlen : doo + ndN ≤ dblk.length) (hnd1 : 1 ≤ ndN)
    (deInt : Int) (kB : Nat) (hu8lt : u8 < 4294967296) (hu8min : u8 ≠ 2147483648) :
    (fddSpec dblk doo ndN u8 hdoo deInt kB).1.length ≤
      ndN + deInt.toNat + (-(deInt + (ndN : Int))).toNat + 32 := by
  have hwe := fddWeBlock_len_le u8 hu8lt hu8min
  unfold fddSpec
  dsimp only
  by_cases hsci : IntTy.toInt IntTy.i32 u8 < -4 ∨ IntTy.toInt IntTy.i32 u8 ≥ 16
  · rw [if_pos hsci]
    have hpre := fddSciPre_len dblk doo ndN (show doo + ndN ≤ List.length dblk from hdlen) hnd1
    simp only [List.length_append]
    by_cases hg : 1 < ndN
    · rw [if_pos hg] at hpre
      omega
    · rw [if_neg hg] at hpre
      omega
  · rw [if_neg hsci]
    by_cases hge0 : 0 ≤ deInt
    · rw [if_pos hge0]
      simp only [List.length_append, List.length_take, List.length_replicate]
      omega
    · rw [if_neg hge0]
      by_cases hmid : 0 < deInt + (ndN : Int)
      · rw [if_pos hmid]
        simp only [List.length_append, List.length_singleton, List.length_cons,
          List.length_nil, List.length_take, List.length_drop]
        omega
      · rw [if_neg hmid]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
          List.length_drop, List.length_replicate]
        omega

private theorem fddBody_eq : Gen.tg3json__format_decimal_digits.body =
    .seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.seq (.set 8 (.bin .sub (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 1))))
        (.seq (.ite (.var 4) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 45)))) (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) .skip) fddRestBlock)) := rfl

theorem format_decimal_digits_correct {lc : Locals} {m : Mem} {ob oo dob doo ndN e32 neg L : Nat}
    {deInt : Int} {blk dblk : Block}
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr dob doo))
    (h2 : lc 2 = some (.int IntTy.i32 ndN)) (h3 : lc 3 = some (.int IntTy.i32 e32))
    (h4 : lc 4 = some (.int IntTy.i32 neg))
    (he32lt32 : e32 < 4294967296) (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdeLo : -100000 ≤ deInt) (hdeHi : deInt ≤ 100000)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blk) (hL : blk.length = L)
    (hroom : oo + ndN + 100201 ≤ L) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__format_decimal_digits.body
      (.ret (some (.ptr ob (oo + (fddSpec dblk doo ndN (fddOutputExpBits deInt ndN) (by omega)
        deInt (if neg = 0 then 0 else 1)).2))))
      ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo
        ((if neg = 0 then ([] : Block) else [45]) ++
          (fddSpec dblk doo ndN (fddOutputExpBits deInt ndN) (by omega) deInt
            (if neg = 0 then 0 else 1)).1)) := by
  have hdoo : doo + 0 < dblk.length := by omega
  have hu8lt : fddOutputExpBits deInt ndN < 4294967296 :=
    wrap_lt IntTy.i32 (deInt + (ndN : Int) - 1)
  have hu8to : IntTy.toInt IntTy.i32 (fddOutputExpBits deInt ndN) = deInt + (ndN : Int) - 1 :=
    toInt_wrap32 _ (by omega) (by omega)
  have hu8min : fddOutputExpBits deInt ndN ≠ 2147483648 := by
    intro heq
    rw [heq] at hu8to
    have hval : IntTy.toInt IntTy.i32 2147483648 = -2147483648 := by decide
    rw [hval] at hu8to
    omega
  have hset5 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lc.upd 5 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set (EvE.cast (t := IntTy.u64) (EvE.const _) (by rfl))
  have h3A : (lc.upd 5 (.int IntTy.u64 0)) 3 = some (.int IntTy.i32 e32) := by simp [Locals.upd, h3]
  have h2A : (lc.upd 5 (.int IntTy.u64 0)) 2 = some (.int IntTy.i32 ndN) := by simp [Locals.upd, h2]
  have hndTo : IntTy.i32.toInt ndN = (ndN : Int) := toInt32_small ndN (by omega)
  have hSumTo : IntTy.i32.toInt (IntTy.i32.wrap (deInt + (ndN : Int))) = deInt + (ndN : Int) :=
    toInt_wrap32 _ (by omega) (by omega)
  have eAdd := EvE.bin (evVarAt (m := m) (ro := false) h3A)
    (evVarAt (m := m) (ro := false) h2A)
    (evalBin_add_i32 e32 ndN deInt (ndN : Int) hdeint hndTo (by omega) (by omega))
  have eSub := EvE.bin eAdd (EvE.const _)
    (evalBin_sub_i32 (IntTy.i32.wrap (deInt + (ndN : Int))) 1 (deInt + (ndN : Int)) 1 hSumTo
      (by decide) (by omega) (by omega))
  have hset8 : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.u64 0), m, false⟩
      (.set 8 (.bin .sub (some IntTy.i32) (.bin .add (some IntTy.i32) (.var 3) (.var 2)) (.const (.int IntTy.i32 1)))) .normal
      ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩ :=
    ExS.set eSub
  have h0C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 0 = some (.ptr ob oo) := by simp [Locals.upd, h0]
  have h1C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 1 = some (.ptr dob doo) := by simp [Locals.upd, h1]
  have h2C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 2 = some (.int IntTy.i32 ndN) := by simp [Locals.upd, h2]
  have h3C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 3 = some (.int IntTy.i32 e32) := by simp [Locals.upd, h3]
  have h4C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 4 = some (.int IntTy.i32 neg) := by simp [Locals.upd, h4]
  have h8C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 8 = some (.int IntTy.i32 (fddOutputExpBits deInt ndN)) := by simp [Locals.upd]
  rw [fddBody_eq]
  by_cases hneg : neg = 0
  · simp only [hneg, ↓reduceIte, List.nil_append]
    have hvar4 : EvE Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩ (.var 4) (.int IntTy.i32 neg) := evVarAt h4C
    have htruth : truthy (.int IntTy.i32 neg) = .ok false := by simp [truthy, hneg]
    have hskip : ExS Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩
        (.ite (.var 4) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 45)))) (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) .skip) .normal ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩ :=
      ExS.ite (bc := false) (a := _) (b := .skip) hvar4 htruth ExS.skip
    obtain ⟨lcB, mB, hB, hmB⟩ := fdd_after_sign
      (deInt := deInt) (oe := deInt + (ndN : Int) - 1) (ndN := ndN) (ob := ob) (oo := oo) (kB := 0) (blkB := blk) (lc := (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN))) (m := m)
      h0C h1C h2C h3C (by simp [Locals.upd]) (by omega) h8C
      he32lt32 hu8lt hu8to rfl hu8min hdeint hdeLo hdeHi hnd1 hndmax hdlen hd hsep hm hL (by omega)
    simp only [Nat.add_zero] at hmB
    refine ⟨lcB, mB, ExS.seq hset5 (ExS.seq hset8 (ExS.seq hskip hB)), ?_⟩
    rw [hmB]
  · simp only [hneg, ↓reduceIte]
    have h5C : (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)) 5 = some (.int IntTy.u64 0) := by simp [Locals.upd]
    have hst45 := fddStoreU64 (lc := (lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN))) (m := m) (ob := ob) (oo := oo) (blk := blk)
      (idx := 0) (v := 45) h0C hm (by rw [hL]; omega) (by omega) (.var 5)
      (.cast IntTy.i8 (.const (.int IntTy.i32 45))) (evVarAt h5C) (evCastI8Nat 45 (by omega))
    have hst45' : ExS Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩
        ((.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 45))))) .normal
        ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m.upd ob (splice blk (oo + 0) [45]), false⟩ := by
      simpa using hst45
    have hsetK := fdd_kInc_ex (k := 0)
      (m := m.upd ob (splice blk (oo + 0) [45])) h5C (by omega)
    have hnegBody : ExS Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩
        ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 45)))) (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) .normal
        ⟨((lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1)), m.upd ob (splice blk (oo + 0) [45]), false⟩ :=
      ExS.seq hst45' hsetK
    have hvar4 : EvE Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩ (.var 4) (.int IntTy.i32 neg) := evVarAt h4C
    have htruth : truthy (.int IntTy.i32 neg) = .ok true := by simp [truthy, hneg]
    have hnegIte : ExS Gen.prog ⟨(lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN)), m, false⟩
        (.ite (.var 4) ((.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 45)))) (.set 5 (.bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))) .skip) .normal
        ⟨((lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1)), m.upd ob (splice blk (oo + 0) [45]), false⟩ :=
      ExS.ite (bc := true) (b := .skip) hvar4 htruth hnegBody
    have hB1len : (splice blk (oo + 0) [45]).length = L := by
      have hs := splice_length blk (oo + 0) [45] (by rw [hL]; simp; omega)
      rw [hL] at hs
      exact hs
    have hdM : (m.upd ob (splice blk (oo + 0) [45])) dob = some dblk := by
      simp [Mem.upd, hsep, Ne.symm hsep, hd]
    have h5N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 5 =
        some (.int IntTy.u64 1) := by simp [Locals.upd]
    have h0N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 0 =
        some (.ptr ob oo) := by simp [Locals.upd, h0]
    have h1N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 1 =
        some (.ptr dob doo) := by simp [Locals.upd, h1]
    have h2N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 2 =
        some (.int IntTy.i32 ndN) := by simp [Locals.upd, h2]
    have h3N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 3 =
        some (.int IntTy.i32 e32) := by simp [Locals.upd, h3]
    have h8N : (((lc.upd 5 (.int IntTy.u64 0)).upd 8
        (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1))) 8 =
        some (.int IntTy.i32 (fddOutputExpBits deInt ndN)) := by simp [Locals.upd]
    have hroomN : oo + (1 + ndN) + 100200 ≤ L := by omega
    obtain ⟨lcB, mB, hB, hmB⟩ := fdd_after_sign
      (lc := ((lc.upd 5 (.int IntTy.u64 0)).upd 8 (.int IntTy.i32 (fddOutputExpBits deInt ndN))).upd 5 (.int IntTy.u64 (0 + 1)))
      (m := m.upd ob (splice blk (oo + 0) [45]))
      (ob := ob) (oo := oo) (dob := dob) (doo := doo) (kB := 1) (ndN := ndN)
      (u8 := fddOutputExpBits deInt ndN) (e32 := e32) (L := L)
      (oe := deInt + (ndN : Int) - 1) (deInt := deInt)
      (blkB := splice blk (oo + 0) [45]) (dblk := dblk)
      (h0 := h0N) (h1 := h1N) (h2 := h2N) (h3 := h3N) (h5 := h5N) (hkB := by omega)
      (h8 := h8N) (he32lt32 := he32lt32) (hu8lt := hu8lt) (hu8to := hu8to) (hoeEq := rfl)
      (hu8min := hu8min) (hdeint := hdeint) (hdeLo := hdeLo) (hdeHi := hdeHi)
      (hnd1 := hnd1) (hndmax := hndmax) (hdlen := hdlen) (hd := hdM) (hsep := hsep)
      (hm := Mem.upd_same _ _ _) (hL := hB1len) (hroom := hroomN)
    refine ⟨lcB, mB, ExS.seq hset5 (ExS.seq hset8 (ExS.seq hnegIte hB)), ?_⟩
    rw [hmB, Mem.upd_upd]
    congr 1
    have hbl := fddSpec_bytes_len_le dblk doo ndN (fddOutputExpBits deInt ndN) hdoo hdlen hnd1
      deInt 1 hu8lt hu8min
    have hs := splice_at blk ([45] : Block)
      (fddSpec dblk doo ndN (fddOutputExpBits deInt ndN) (by omega) deInt 1).1
      (oo + 0) (oo + 1)
      (by simp)
      (by rw [hL]; simp only [List.length_singleton]; omega)
    simpa only [Nat.add_zero] using hs

theorem format_decimal_digits_call_dst {lc : Locals} {m : Mem} {ob oo dob doo ndN e32 neg d : Nat}
    {deInt : Int} {blk dblk : Block} {a0 a1 a2 a3 a4 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr ob oo))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr dob doo))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 ndN))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.int IntTy.i32 e32))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.int IntTy.i32 neg))
    (he32lt32 : e32 < 4294967296) (hdeint : IntTy.i32.toInt e32 = deInt)
    (hdeLo : -100000 ≤ deInt) (hdeHi : deInt ≤ 100000)
    (hnd1 : 1 ≤ ndN) (hndmax : ndN ≤ 1024)
    (hdlen : doo + ndN ≤ dblk.length) (hd : m dob = some dblk)
    (hsep : ob ≠ dob) (hm : m ob = some blk)
    (hroom : oo + ndN + 100201 ≤ blk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩
      (.call (some d) 275 [a0, a1, a2, a3, a4]) .normal
      ⟨lc.upd d (.ptr ob (oo + (fddSpec dblk doo ndN (fddOutputExpBits deInt ndN) (by omega)
          deInt (if neg = 0 then 0 else 1)).2)), m', false⟩ ∧
      m' = m.upd ob (splice blk oo
        ((if neg = 0 then ([] : Block) else [45]) ++
          (fddSpec dblk doo ndN (fddOutputExpBits deInt ndN) (by omega) deInt
            (if neg = 0 then 0 else 1)).1)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3, a4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hf : Gen.prog 275 = some Gen.tg3json__format_decimal_digits := rfl
  have f0 : frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] 0 =
      some (.ptr ob oo) := rfl
  have f1 : frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] 1 =
      some (.ptr dob doo) := rfl
  have f2 : frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] 2 =
      some (.int IntTy.i32 ndN) := rfl
  have f3 : frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] 3 =
      some (.int IntTy.i32 e32) := rfl
  have f4 : frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg] 4 =
      some (.int IntTy.i32 neg) := rfl
  obtain ⟨lc', m', hbody, hmem'⟩ := format_decimal_digits_correct
    (lc := frameLocals [0, 1, 2, 3, 4]
      [.ptr ob oo, .ptr dob doo, .int IntTy.i32 ndN, .int IntTy.i32 e32, .int IntTy.i32 neg])
    f0 f1 f2 f3 f4 he32lt32 hdeint hdeLo hdeHi hnd1 hndmax hdlen hd hsep hm rfl hroom
  refine ⟨m', ?_, hmem'⟩
  exact ExS.call_dst hargs hf rfl hbody

end GlTF.C.Proofs
