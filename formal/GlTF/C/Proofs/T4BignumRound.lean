import GlTF.C.Proofs.T4Bignum
import GlTF.C.Proofs.T4BignumShlCore
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def bnRoundVal (q r d sticky : Nat) : Nat :=
  if 2 * r > d then q + 1
  else if 2 * r < d then q
  else if sticky ≠ 0 then q + 1
  else if q % 2 = 1 then q + 1
  else q

theorem bnRoundVal_of_gt {q r d sticky : Nat} (h : 2 * r > d) :
    bnRoundVal q r d sticky = q + 1 := by
  unfold bnRoundVal; simp [h]

theorem bnRoundVal_of_lt {q r d sticky : Nat} (h : 2 * r < d) :
    bnRoundVal q r d sticky = q := by
  unfold bnRoundVal
  have hng : ¬ 2 * r > d := by omega
  simp [hng, h]

theorem bnRoundVal_of_tie_sticky {q r d sticky : Nat}
    (heq : 2 * r = d) (hs : sticky ≠ 0) :
    bnRoundVal q r d sticky = q + 1 := by
  unfold bnRoundVal
  have hng : ¬ 2 * r > d := by omega
  have hnl : ¬ 2 * r < d := by omega
  simp [hng, hnl, heq, hs]

theorem bnRoundVal_of_tie_odd {q r d sticky : Nat}
    (heq : 2 * r = d) (hs : sticky = 0) (hodd : q % 2 = 1) :
    bnRoundVal q r d sticky = q + 1 := by
  unfold bnRoundVal
  have hng : ¬ 2 * r > d := by omega
  have hnl : ¬ 2 * r < d := by omega
  simp [hng, hnl, heq, hs, hodd]

theorem bnRoundVal_of_tie_even {q r d sticky : Nat}
    (heq : 2 * r = d) (hs : sticky = 0) (heven : ¬ q % 2 = 1) :
    bnRoundVal q r d sticky = q := by
  unfold bnRoundVal
  have hng : ¬ 2 * r > d := by omega
  have hnl : ¬ 2 * r < d := by omega
  simp [hng, hnl, heq, hs, heven]

theorem bnRoundVal_mod_eq_of_lt {q r d sticky : Nat}
    (hq : q + 1 < 18446744073709551616) :
    bnRoundVal q r d sticky % 18446744073709551616 = bnRoundVal q r d sticky := by
  apply Nat.mod_eq_of_lt
  unfold bnRoundVal
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

theorem bnRoundVal_sticky_zero_eq_roundQuotRem (q r d : Nat) :
    bnRoundVal q r d 0 = roundQuotRem q r d := by
  unfold bnRoundVal roundQuotRem
  by_cases hlt : 2 * r < d
  · have hgt : ¬ 2 * r > d := by omega
    simp [hlt, hgt]
  · by_cases hgt : d < 2 * r
    · have hgt' : 2 * r > d := by omega
      simp [hlt, hgt, hgt']
    · have hnotlt : ¬ 2 * r < d := hlt
      have hnotgt : ¬ d < 2 * r := hgt
      have h0 : ¬ ((0 : Nat) ≠ 0) := by intro h; exact h rfl
      by_cases hp : q % 2 = 0
      · have hodd : ¬ q % 2 = 1 := by omega
        simp [hnotlt, hnotgt, h0, hp, hodd]
      · have hodd : q % 2 = 1 := by omega
        simp [hnotlt, hnotgt, h0, hp, hodd]

theorem bnRoundVal_sticky_ne (q r d sticky : Nat) (hs : sticky ≠ 0) :
    bnRoundVal q r d sticky = if 2 * r < d then q else q + 1 := by
  unfold bnRoundVal
  by_cases hgt : 2 * r > d
  · have hlt : ¬ 2 * r < d := by omega
    simp [hgt, hlt]
  · by_cases hlt : 2 * r < d
    · simp [hgt, hlt]
    · have hs' : sticky ≠ 0 := hs
      simp [hgt, hlt, hs']

-- helpers for comparison

theorem bnVal_eq_zero_of_nil {ws : List Nat} (h : ws = []) : bnVal ws = 0 := by rw [h]; rfl

theorem bnVal_lt_pow_len_of_words {ws : List Nat} (hW : ∀ w ∈ ws, w < 4294967296) :
    bnVal ws < 4294967296 ^ ws.length := by
  exact bnVal_lt_pow hW

-- equal-length high-limb comparison
theorem cmpLimbsDown_rev_spec_aux :
    ∀ n (a b : List Nat), a.length = n → b.length = n →
    (∀ w ∈ a, w < 4294967296) → (∀ w ∈ b, w < 4294967296) →
    (cmpLimbsDown a.reverse b.reverse = 1 ∧ bnVal a > bnVal b) ∨
    (cmpLimbsDown a.reverse b.reverse = 4294967295 ∧ bnVal a < bnVal b) ∨
    (cmpLimbsDown a.reverse b.reverse = 0 ∧ bnVal a = bnVal b) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb haW hbW
    have anil : a = [] := List.eq_nil_of_length_eq_zero ha
    have bnil : b = [] := List.eq_nil_of_length_eq_zero hb
    subst anil; subst bnil
    simp [cmpLimbsDown, bnVal]
  | succ n ih =>
    intro a b ha hb haW hbW
    have hane : a ≠ [] := by intro h; simp [h] at ha
    have hbne : b ≠ [] := by intro h; simp [h] at hb
    let a' := a.dropLast
    let x := a.getLast hane
    let b' := b.dropLast
    let y := b.getLast hbne
    have haEq : a' ++ [x] = a := by simpa [a', x] using List.dropLast_concat_getLast hane
    have hbEq : b' ++ [y] = b := by simpa [b', y] using List.dropLast_concat_getLast hbne
    have ha'len : a'.length = n := by
      simp only [a', List.length_dropLast, ha]; omega
    have hb'len : b'.length = n := by
      simp only [b', List.length_dropLast, hb]; omega
    have ha'W : ∀ w ∈ a', w < 4294967296 := by
      intro w hw; apply haW; rw [← haEq]; exact List.mem_append_left _ hw
    have hb'W : ∀ w ∈ b', w < 4294967296 := by
      intro w hw; apply hbW; rw [← hbEq]; exact List.mem_append_left _ hw
    have hxW : x < 4294967296 := by
      apply haW; rw [← haEq]; exact List.mem_append_right _ (List.mem_singleton_self x)
    have hyW : y < 4294967296 := by
      apply hbW; rw [← hbEq]; exact List.mem_append_right _ (List.mem_singleton_self y)
    have hpowlen : (4294967296 : Nat) ^ a'.length = 4294967296 ^ n := by rw [ha'len]
    have hvalA : bnVal a = bnVal a' + 4294967296 ^ n * x := by
      rw [← haEq, bnVal_single, ha'len]
    have hvalB : bnVal b = bnVal b' + 4294967296 ^ n * y := by
      rw [← hbEq, bnVal_single, hb'len]
    have hltA : bnVal a' < 4294967296 ^ n := by
      simpa [ha'len] using bnVal_lt_pow ha'W
    have hltB : bnVal b' < 4294967296 ^ n := by
      simpa [hb'len] using bnVal_lt_pow hb'W
    have hcmp : cmpLimbsDown a.reverse b.reverse =
        if x < y then 4294967295 else if x > y then 1 else
          cmpLimbsDown a'.reverse b'.reverse := by
      rw [← haEq, ← hbEq]
      simp [List.reverse_append, cmpLimbsDown]
    by_cases hxy : x < y
    · have hnotgt : ¬ x > y := by omega
      have hc : cmpLimbsDown a.reverse b.reverse = 4294967295 := by
        rw [hcmp]; simp [hxy, hnotgt]
      have hval : bnVal a < bnVal b := by
        have hx1 : x + 1 ≤ y := by omega
        have hmul : 4294967296 ^ n * (x + 1) ≤ 4294967296 ^ n * y :=
          Nat.mul_le_mul_left _ hx1
        have hlt1 : bnVal a < 4294967296 ^ n * (x + 1) := by
          rw [hvalA, Nat.mul_add, Nat.mul_one]
          omega
        have hle2 : 4294967296 ^ n * y ≤ bnVal b := by
          rw [hvalB]; exact Nat.le_add_left _ _
        omega
      exact Or.inr (Or.inl ⟨hc, hval⟩)
    · by_cases hgtxy : x > y
      · have hlt' : ¬ x < y := hxy
        have hc : cmpLimbsDown a.reverse b.reverse = 1 := by
          rw [hcmp]; simp [hlt', hgtxy]
        have hval : bnVal a > bnVal b := by
          have hy1 : y + 1 ≤ x := by omega
          have hmul : 4294967296 ^ n * (y + 1) ≤ 4294967296 ^ n * x :=
            Nat.mul_le_mul_left _ hy1
          have hlt1 : bnVal b < 4294967296 ^ n * (y + 1) := by
            rw [hvalB, Nat.mul_add, Nat.mul_one]; omega
          have hle2 : 4294967296 ^ n * x ≤ bnVal a := by
            rw [hvalA]; exact Nat.le_add_left _ _
          omega
        exact Or.inl ⟨hc, hval⟩
      · have hxyEq : x = y := by omega
        have hc : cmpLimbsDown a.reverse b.reverse =
            cmpLimbsDown a'.reverse b'.reverse := by
          rw [hcmp]; simp [hxy, hgtxy, hxyEq]
        have hrec := ih a' b' ha'len hb'len ha'W hb'W
        rcases hrec with ⟨h0, hv⟩ | ⟨h0, hv⟩ | ⟨h0, hv⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rw [hc, h0]
          · rw [hvalA, hvalB, hxyEq]; omega
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · rw [hc, h0]
          · rw [hvalA, hvalB, hxyEq]; omega
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · rw [hc, h0]
          · rw [hvalA, hvalB, hxyEq]; omega


theorem cmpLimbsDown_rev_spec {a b : List Nat}
    (hlen : a.length = b.length)
    (haW : ∀ w ∈ a, w < 4294967296) (hbW : ∀ w ∈ b, w < 4294967296) :
    (cmpLimbsDown a.reverse b.reverse = 1 ∧ bnVal a > bnVal b) ∨
    (cmpLimbsDown a.reverse b.reverse = 4294967295 ∧ bnVal a < bnVal b) ∨
    (cmpLimbsDown a.reverse b.reverse = 0 ∧ bnVal a = bnVal b) :=
  cmpLimbsDown_rev_spec_aux a.length a b rfl hlen.symm haW hbW

theorem bnCmpVal_spec {a b : List Nat}
    (haC : BnCanon a) (hbC : BnCanon b)
    (haW : ∀ w ∈ a, w < 4294967296) (hbW : ∀ w ∈ b, w < 4294967296) :
    (bnCmpVal a b = 1 ∧ bnVal a > bnVal b) ∨
    (bnCmpVal a b = 4294967295 ∧ bnVal a < bnVal b) ∨
    (bnCmpVal a b = 0 ∧ bnVal a = bnVal b) := by
  by_cases hlt : a.length < b.length
  · have hbne : b ≠ [] := by
      intro h; rw [h] at hlt; simp at hlt
    have hge := bnVal_ge_pow_pred_of_canon hbC hbne
    have hlenle : a.length ≤ b.length - 1 := by omega
    have hltpow : bnVal a < 4294967296 ^ (b.length - 1) := by
      have h1 := bnVal_lt_pow haW
      have h2 : 4294967296 ^ a.length ≤ 4294967296 ^ (b.length - 1) :=
        Nat.pow_le_pow_right (by decide) hlenle
      omega
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · unfold bnCmpVal; simp [hlt]
    · omega
  · by_cases hgt : a.length > b.length
    · have hane : a ≠ [] := by
        intro h; rw [h] at hgt; simp at hgt
      have hge := bnVal_ge_pow_pred_of_canon haC hane
      have hlenle : b.length ≤ a.length - 1 := by omega
      have hltpow : bnVal b < 4294967296 ^ (a.length - 1) := by
        have h1 := bnVal_lt_pow hbW
        have h2 : 4294967296 ^ b.length ≤ 4294967296 ^ (a.length - 1) :=
          Nat.pow_le_pow_right (by decide) hlenle
        omega
      refine Or.inl ⟨?_, ?_⟩
      · unfold bnCmpVal; simp [hlt, hgt]
      · omega
    · have hlen : a.length = b.length := by omega
      have hcv : bnCmpVal a b = cmpLimbsDown a.reverse b.reverse := by
        unfold bnCmpVal; simp [hlt, hgt]
      refine ?_
      rw [hcv]
      exact cmpLimbsDown_rev_spec hlen haW hbW

theorem bnCmpVal_eq_one_of_gt {a b : List Nat}
    (haC : BnCanon a) (hbC : BnCanon b)
    (haW : ∀ w ∈ a, w < 4294967296) (hbW : ∀ w ∈ b, w < 4294967296)
    (h : bnVal a > bnVal b) : bnCmpVal a b = 1 := by
  rcases bnCmpVal_spec haC hbC haW hbW with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
  · exact h1
  · omega
  · omega

theorem bnCmpVal_eq_neg_one_of_lt {a b : List Nat}
    (haC : BnCanon a) (hbC : BnCanon b)
    (haW : ∀ w ∈ a, w < 4294967296) (hbW : ∀ w ∈ b, w < 4294967296)
    (h : bnVal a < bnVal b) : bnCmpVal a b = 4294967295 := by
  rcases bnCmpVal_spec haC hbC haW hbW with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
  · omega
  · exact h2
  · omega

theorem bnCmpVal_eq_zero_of_eq {a b : List Nat}
    (haC : BnCanon a) (hbC : BnCanon b)
    (haW : ∀ w ∈ a, w < 4294967296) (hbW : ∀ w ∈ b, w < 4294967296)
    (h : bnVal a = bnVal b) : bnCmpVal a b = 0 := by
  rcases bnCmpVal_spec haC hbC haW hbW with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
  · omega
  · omega
  · exact h3


/-! ## Evaluation helpers for the rounding decision -/

theorem bnEvalBin_band_u64 (a b : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    evalBin .band (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a &&& b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_gt_i32_zero_toInt (a : Nat) (ha : a < 4294967296) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (decide (IntTy.i32.toInt a > 0))) := by
  have h0 : IntTy.i32.toInt 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  have h := bnEvalBin_gt_i32' a 0 ha (by decide)
  rw [h0] at h
  exact h

theorem bnEvalBin_lt_i32_zero_toInt (a : Nat) (ha : a < 4294967296) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (decide (IntTy.i32.toInt a < 0))) := by
  have h0 : IntTy.i32.toInt 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  have hraw : evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (decide (IntTy.i32.toInt a < IntTy.i32.toInt 0))) := by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by decide : 0 < 4294967296), boolVal]
  rw [h0] at hraw
  exact hraw

theorem i32ToInt_one : IntTy.i32.toInt 1 = 1 := by
  rw [toInt_i32_eq 1 (by decide)]; simp

theorem i32ToInt_neg_one : IntTy.i32.toInt 4294967295 = -1 := by
  rw [toInt_i32_eq 4294967295 (by decide)]
  have hn : ¬ (4294967295 < 2147483648) := by decide
  simp [hn]

theorem bnEvalBin_gt_i32_one_zero :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 1) (.int IntTy.i32 0)
      = .ok (boolVal true) := by
  have h := bnEvalBin_gt_i32_zero_toInt 1 (by decide)
  rw [i32ToInt_one] at h
  simpa using h

theorem bnEvalBin_gt_i32_neg1_zero_round :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 4294967295) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have h := bnEvalBin_gt_i32_zero_toInt 4294967295 (by decide)
  rw [i32ToInt_neg_one] at h
  simpa using h

theorem bnEvalBin_gt_i32_zero_zero_round :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 0) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have h := bnEvalBin_gt_i32_zero_toInt 0 (by decide)
  rw [toInt_i32_eq 0 (by decide)] at h
  simpa using h

theorem bnEvalBin_lt_i32_one_zero_false :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 1) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have h := bnEvalBin_lt_i32_zero_toInt 1 (by decide)
  rw [i32ToInt_one] at h
  simpa using h

theorem bnEvalBin_lt_i32_neg1_zero_true :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 4294967295) (.int IntTy.i32 0)
      = .ok (boolVal true) := by
  have h := bnEvalBin_lt_i32_zero_toInt 4294967295 (by decide)
  rw [i32ToInt_neg_one] at h
  simpa using h

theorem bnEvalBin_lt_i32_zero_zero_false :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 0) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have h := bnEvalBin_lt_i32_zero_toInt 0 (by decide)
  rw [toInt_i32_eq 0 (by decide)] at h
  simpa using h

theorem evalUn_lnot_of_truthy (v : Val) (b : Bool) (h : truthy v = .ok b) :
    evalUn .lnot IntTy.i32 v = .ok (boolVal (!b)) := by
  simp [evalUn, h]

theorem and_one_eq_mod2 (q : Nat) : q &&& 1 = q % 2 := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem truthy_u64_and_one (q : Nat) :
    truthy (.int IntTy.u64 (q &&& 1)) = .ok (decide (q % 2 = 1)) := by
  have h1 : q &&& 1 = q % 2 := and_one_eq_mod2 q
  have hmod : q % 2 < 2 := Nat.mod_lt q (by decide)
  simp [truthy, h1]
  -- need prove (q%2 !=0) = decide(q%2=1)? maybe simp handles? 
  by_cases hp : q % 2 = 1 <;> simp [hp] <;> omega

theorem BnAt.words_lt {m b o ws} (h : BnAt m b o ws) :
    ∀ w ∈ ws, w < 4294967296 := by
  rcases h with ⟨blk, hm, hf, _⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  exact hf.1.2.2.1 i hi

theorem bnBlockSameOutsideTrans {blk blk' blk'' : Block} {lo hi : Nat}
    (h1 : BlockSameOutside blk blk' lo hi) (h2 : BlockSameOutside blk' blk'' lo hi) :
    BlockSameOutside blk blk'' lo hi := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  intro j hj
  rw [h2.2 j hj, h1.2 j hj]

theorem bnMemFrameTrans {m m' m'' : Mem} {b o : Nat}
    (h1 : MemFrame m m' b o) (h2 : MemFrame m' m'' b o) : MemFrame m m'' b o := by
  refine ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), ?_⟩
  intro blk hm
  obtain ⟨blk', hm', hs1⟩ := h1.2 blk hm
  obtain ⟨blk'', hm'', hs2⟩ := h2.2 blk' hm'
  exact ⟨blk'', hm'', hs1.trans hs2⟩


/-! ## Tail syntax and decision proof -/

def rnNotOkCond : Expr := .un .lnot IntTy.i32 (.var 6)
def rnNotOkStmt : Stmt := .ite rnNotOkCond (.ret (some (.var 2))) .skip

def rnCmpGtCond : Expr :=
  .bin .gt (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0))

def rnCmpLtCond : Expr :=
  .bin .lt (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0))

def rnIncExpr : Expr :=
  .bin .add (some IntTy.u64) (.var 2)
    (.cast IntTy.u64 (.const (.int IntTy.u32 1)))

def rnCmpGtStmt : Stmt := .ite rnCmpGtCond (.ret (some rnIncExpr)) .skip
def rnCmpLtStmt : Stmt := .ite rnCmpLtCond (.ret (some (.var 2))) .skip

def rnOddExpr : Expr :=
  .bin .band (some IntTy.u64) (.var 2)
    (.cast IntTy.u64 (.const (.int IntTy.u32 1)))

def rnStickyCond : Expr := .lor (.var 3) rnOddExpr
def rnStickyStmt : Stmt := .ite rnStickyCond (.ret (some rnIncExpr)) .skip

def rnTailStmt : Stmt :=
  .seq rnCmpGtStmt (.seq rnCmpLtStmt (.seq rnStickyStmt (.ret (some (.var 2)))))

def rnBodyStmt : Stmt :=
  .seq (.call none 84 [(.var 4), (.var 0)])
    (.seq (.call (some 6) 89 [(.var 4), (.const (.int IntTy.i32 1))])
      (.seq rnNotOkStmt
        (.seq (.call (some 5) 88 [(.var 4), (.var 1)])
          rnTailStmt)))

theorem rn_body_eq : Gen.tg3json__bn_round.body = rnBodyStmt := rfl

abbrev rnMod : Nat := 18446744073709551616

def rnDecision (q sticky c : Nat) : Nat :=
  if c = 1 then (q + 1) % rnMod
  else if c = 4294967295 then q % rnMod
  else if sticky ≠ 0 then (q + 1) % rnMod
  else if q % 2 = 1 then (q + 1) % rnMod
  else q % rnMod

theorem rnMod_eq : rnMod = 18446744073709551616 := rfl

theorem evRnInc (lc : Locals) (m : Mem) (ro : Bool) (q : Nat)
    (h2 : lc 2 = some (.int IntTy.u64 q))
    (hq : q < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnIncExpr
      (.int IntTy.u64 ((q + 1) % 18446744073709551616)) := by
  have hcast : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const (.int IntTy.u32 1)) (bnCast_u32_u64 1 (by decide))
  have hq64 : q < 18446744073709551616 := hq
  have hone64 : (1 : Nat) < 18446744073709551616 := by decide
  have hadd := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 2) h2) hcast
    (bnEvalBin_add_u64_mod q 1 hq64 hone64)
  simpa [rnIncExpr] using hadd

theorem evRnGtCond_one (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 1)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpGtCond (boolVal true) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_gt_i32_one_zero
  simpa [rnCmpGtCond] using h

theorem evRnGtCond_neg (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 4294967295)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpGtCond (boolVal false) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_gt_i32_neg1_zero_round
  simpa [rnCmpGtCond] using h

theorem evRnGtCond_zero (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 0)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpGtCond (boolVal false) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_gt_i32_zero_zero_round
  simpa [rnCmpGtCond] using h

theorem evRnLtCond_neg (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 4294967295)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpLtCond (boolVal true) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_lt_i32_neg1_zero_true
  simpa [rnCmpLtCond] using h

theorem evRnLtCond_zero (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 0)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpLtCond (boolVal false) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_lt_i32_zero_zero_false
  simpa [rnCmpLtCond] using h

theorem evRnLtCond_one (lc : Locals) (m : Mem) (ro : Bool)
    (h5 : lc 5 = some (.int IntTy.i32 1)) :
    EvE Gen.prog ⟨lc, m, ro⟩ rnCmpLtCond (boolVal false) := by
  have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
    (EvE.var (p := Gen.prog) (i := 5) h5) (EvE.const (.int IntTy.i32 0))
    bnEvalBin_lt_i32_one_zero_false
  simpa [rnCmpLtCond] using h

theorem rn_tail_correct (lc : Locals) (m : Mem) (ro : Bool)
    (q sticky c : Nat)
    (h2 : lc 2 = some (.int IntTy.u64 q))
    (h3 : lc 3 = some (.int IntTy.i32 sticky))
    (h5 : lc 5 = some (.int IntTy.i32 c))
    (hq : q < 18446744073709551616)
    (hcCases : c = 1 ∨ c = 4294967295 ∨ c = 0) :
    ExS Gen.prog ⟨lc, m, ro⟩ rnTailStmt
      (.ret (some (.int IntTy.u64 (rnDecision q sticky c)))) ⟨lc, m, ro⟩ := by
  rcases hcCases with hc | hc | hc
  · subst hc
    have hgtCond := evRnGtCond_one lc m ro h5
    have hinc := evRnInc lc m ro q h2 hq
    have hret : ExS Gen.prog ⟨lc, m, ro⟩ (.ret (some rnIncExpr))
        (.ret (some (.int IntTy.u64 ((q + 1) % 18446744073709551616)))) ⟨lc, m, ro⟩ :=
      ExS.ret hinc
    have hgtStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnCmpGtStmt
        (.ret (some (.int IntTy.u64 ((q + 1) % 18446744073709551616)))) ⟨lc, m, ro⟩ := by
      unfold rnCmpGtStmt
      exact ExS.ite (bc := true) hgtCond (truthy_boolVal true) hret
    have hdec : rnDecision q sticky 1 = (q + 1) % 18446744073709551616 := by
      simp [rnDecision, rnMod]
    rw [hdec]
    unfold rnTailStmt
    exact ExS.seq_ret hgtStmt
  · subst hc
    have hgtCond := evRnGtCond_neg lc m ro h5
    have hgtStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnCmpGtStmt .normal ⟨lc, m, ro⟩ := by
      unfold rnCmpGtStmt
      exact ExS.ite (bc := false) hgtCond (truthy_boolVal false) ExS.skip
    have hltCond := evRnLtCond_neg lc m ro h5
    have hmodq : q % 18446744073709551616 = q := Nat.mod_eq_of_lt hq
    have hvar2 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 2)
        (.int IntTy.u64 (q % 18446744073709551616)) := by
      rw [hmodq]; exact EvE.var h2
    have hltStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnCmpLtStmt
        (.ret (some (.int IntTy.u64 (q % 18446744073709551616)))) ⟨lc, m, ro⟩ := by
      unfold rnCmpLtStmt
      exact ExS.ite (bc := true) hltCond (truthy_boolVal true) (ExS.ret hvar2)
    have hdec : rnDecision q sticky 4294967295 = q % 18446744073709551616 := by
      simp [rnDecision, rnMod]
    rw [hdec]
    unfold rnTailStmt
    exact ExS.seq hgtStmt (ExS.seq_ret hltStmt)
  · subst hc
    have hgtCond := evRnGtCond_zero lc m ro h5
    have hgtStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnCmpGtStmt .normal ⟨lc, m, ro⟩ := by
      unfold rnCmpGtStmt
      exact ExS.ite (bc := false) hgtCond (truthy_boolVal false) ExS.skip
    have hltCond := evRnLtCond_zero lc m ro h5
    have hltStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnCmpLtStmt .normal ⟨lc, m, ro⟩ := by
      unfold rnCmpLtStmt
      exact ExS.ite (bc := false) hltCond (truthy_boolVal false) ExS.skip
    -- sticky statement
    have hcast : EvE Gen.prog ⟨lc, m, ro⟩
        (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
      EvE.cast (EvE.const (.int IntTy.u32 1)) (bnCast_u32_u64 1 (by decide))
    have hq64 : q < 18446744073709551616 := hq
    have hone64 : (1 : Nat) < 18446744073709551616 := by decide
    have hband := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
      (EvE.var (p := Gen.prog) (i := 2) h2) hcast
      (bnEvalBin_band_u64 q 1 hq64 hone64)
    have hoddTruthy : truthy (.int IntTy.u64 (q &&& 1)) = .ok (decide (q % 2 = 1)) :=
      truthy_u64_and_one q
    by_cases hs : sticky = 0
    · subst hs
      have h3zero : lc 3 = some (.int IntTy.i32 0) := h3
      have htruthF : truthy (.int IntTy.i32 0) = .ok false := by simp [truthy]
      have hlor := EvE.lor_false (p := Gen.prog) (s := ⟨lc, m, ro⟩)
        (a := .var 3) (b := rnOddExpr)
        (EvE.var (p := Gen.prog) (i := 3) h3zero) htruthF
        (by simpa [rnOddExpr] using hband) hoddTruthy
      have hcond : EvE Gen.prog ⟨lc, m, ro⟩ rnStickyCond
          (boolVal (decide (q % 2 = 1))) := by
        simpa [rnStickyCond] using hlor
      by_cases hp : q % 2 = 1
      · have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ rnStickyCond (boolVal true) := by
          have : decide (q % 2 = 1) = true := by simp [hp]
          simpa [this] using hcond
        have hinc := evRnInc lc m ro q h2 hq
        have hstickyStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnStickyStmt
            (.ret (some (.int IntTy.u64 ((q + 1) % 18446744073709551616)))) ⟨lc, m, ro⟩ := by
          unfold rnStickyStmt
          exact ExS.ite (bc := true) hcondT (truthy_boolVal true) (ExS.ret hinc)
        have hdec : rnDecision q 0 0 = (q + 1) % 18446744073709551616 := by
          simp [rnDecision, rnMod, hp]
        rw [hdec]
        unfold rnTailStmt
        exact ExS.seq hgtStmt (ExS.seq hltStmt (ExS.seq_ret hstickyStmt))
      · have hnotdec : decide (q % 2 = 1) = false := by simp [hp]
        have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ rnStickyCond (boolVal false) := by
          simpa [hnotdec] using hcond
        have hstickyStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnStickyStmt .normal ⟨lc, m, ro⟩ := by
          unfold rnStickyStmt
          exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
        have hmodq : q % 18446744073709551616 = q := Nat.mod_eq_of_lt hq
        have hvar2 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 2)
            (.int IntTy.u64 (q % 18446744073709551616)) := by
          rw [hmodq]; exact EvE.var h2
        have hret : ExS Gen.prog ⟨lc, m, ro⟩ (.ret (some (.var 2)))
            (.ret (some (.int IntTy.u64 (q % 18446744073709551616)))) ⟨lc, m, ro⟩ :=
          ExS.ret hvar2
        have hdec : rnDecision q 0 0 = q % 18446744073709551616 := by
          simp [rnDecision, rnMod, hp]
        rw [hdec]
        unfold rnTailStmt
        exact ExS.seq hgtStmt (ExS.seq hltStmt (ExS.seq hstickyStmt hret))
    · have hsne : sticky ≠ 0 := hs
      have h3ne : lc 3 = some (.int IntTy.i32 sticky) := h3
      have htruthT : truthy (.int IntTy.i32 sticky) = .ok true := by
        simp [truthy, hsne]
      have hlor := EvE.lor_true (p := Gen.prog) (s := ⟨lc, m, ro⟩)
        (a := .var 3) (EvE.var (p := Gen.prog) (i := 3) h3ne) (b := rnOddExpr) htruthT
      have hcond : EvE Gen.prog ⟨lc, m, ro⟩ rnStickyCond (boolVal true) := by
        simpa [rnStickyCond] using hlor
      have hinc := evRnInc lc m ro q h2 hq
      have hstickyStmt : ExS Gen.prog ⟨lc, m, ro⟩ rnStickyStmt
          (.ret (some (.int IntTy.u64 ((q + 1) % 18446744073709551616)))) ⟨lc, m, ro⟩ := by
        unfold rnStickyStmt
        exact ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.ret hinc)
      have hdec : rnDecision q sticky 0 = (q + 1) % 18446744073709551616 := by
        simp [rnDecision, rnMod, hsne]
      rw [hdec]
      unfold rnTailStmt
      exact ExS.seq hgtStmt (ExS.seq hltStmt (ExS.seq_ret hstickyStmt))


theorem cmpLimbsDown_cases : ∀ (a b : List Nat),
    cmpLimbsDown a b = 1 ∨ cmpLimbsDown a b = 4294967295 ∨ cmpLimbsDown a b = 0 := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b <;> simp [cmpLimbsDown]
  | cons x xs ih =>
    intro b
    cases b with
    | nil => simp [cmpLimbsDown]
    | cons y ys =>
      unfold cmpLimbsDown
      by_cases hlt : x < y
      · simp [hlt]
      · by_cases hgt : x > y
        · simp [hlt, hgt]
        · simp only [hlt, hgt, if_false]
          exact ih ys

theorem bnCmpVal_cases (a b : List Nat) :
    bnCmpVal a b = 1 ∨ bnCmpVal a b = 4294967295 ∨ bnCmpVal a b = 0 := by
  unfold bnCmpVal
  by_cases hlt : a.length < b.length
  · simp [hlt]
  · by_cases hgt : a.length > b.length
    · simp [hlt, hgt]
    · simp only [hlt, hgt, if_false]
      exact cmpLimbsDown_cases a.reverse b.reverse

theorem rnDecision_eq_bnRound_of_gt {q r d sticky c : Nat}
    (hc : c = 1) (h : 2 * r > d) :
    rnDecision q sticky c = bnRoundVal q r d sticky % rnMod := by
  have hb : bnRoundVal q r d sticky = q + 1 := by
    unfold bnRoundVal; simp [h]
  rw [hc, hb]
  simp [rnDecision]

theorem rnDecision_eq_bnRound_of_lt {q r d sticky c : Nat}
    (hc : c = 4294967295) (h : 2 * r < d) :
    rnDecision q sticky c = bnRoundVal q r d sticky % rnMod := by
  have hb : bnRoundVal q r d sticky = q := by
    unfold bnRoundVal
    have hng : ¬ 2 * r > d := by omega
    simp [hng, h]
  rw [hc, hb]
  simp [rnDecision]

theorem rnDecision_eq_bnRound_of_tie {q r d sticky c : Nat}
    (hq : q < 18446744073709551616) (hc : c = 0)
    (hnotgt : ¬ 2 * r > d) (hnotlt : ¬ 2 * r < d) :
    rnDecision q sticky c = bnRoundVal q r d sticky % rnMod := by
  rw [hc]
  unfold rnDecision bnRoundVal
  simp only [hnotgt, hnotlt, if_false]
  by_cases hs : sticky ≠ 0
  · simp [hs, Nat.zero_ne_one, show (0 : Nat) ≠ 4294967295 by decide]
  · have hs0 : sticky = 0 := by omega
    subst hs0
    by_cases hp : q % 2 = 1
    · simp [hs, hp, Nat.zero_ne_one, show (0 : Nat) ≠ 4294967295 by decide]
    · have hmodq : q % rnMod = q := by
        rw [rnMod]; exact Nat.mod_eq_of_lt hq
      simp [hs, hp, Nat.zero_ne_one, show (0 : Nat) ≠ 4294967295 by decide, hmodq, rnMod]


theorem tg3json__bn_round_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (bR oR bD oD bT oT : Nat) (wR wD wT : List Nat)
    (q sticky : Nat)
    (h0 : lc 0 = some (.ptr bR oR))
    (h1 : lc 1 = some (.ptr bD oD))
    (h2 : lc 2 = some (.int IntTy.u64 q))
    (h3 : lc 3 = some (.int IntTy.i32 sticky))
    (h4 : lc 4 = some (.ptr bT oT))
    (hR : BnAt m bR oR wR) (hD : BnAt m bD oD wD) (hT : BnAt m bT oT wT)
    (hdisjTR : BnDisj bT oT bR oR) (hdisjTD : BnDisj bT oT bD oD)
    (hq : q < 18446744073709551616)
    (hfit : bnShlFits wR 1)
    (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_round.body
        (.ret (some (.int IntTy.u64
          (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616))))
        ⟨lc', m', ro⟩ ∧
      BnAt m' bT oT (bnShlLimbs wR 1) ∧
      BnAt m' bR oR wR ∧
      BnAt m' bD oD wD ∧
      bnVal (bnShlLimbs wR 1) = 2 * bnVal wR ∧
      MemFrame m m' bT oT := by
  -- copy(twice, rem)
  have hargsCopy : EvArgs Gen.prog ⟨lc, m, ro⟩
      [(.var 4), (.var 0)] [.ptr bT oT, .ptr bR oR] :=
    EvArgs.cons (EvE.var h4) (EvArgs.cons (EvE.var h0) EvArgs.nil)
  obtain ⟨lcC, m1, hbodyCopy, hT1, hR1, hfrm1⟩ :=
    tg3json__bn_copy_correct (frameLocals [0, 1] [.ptr bT oT, .ptr bR oR]) m ro
      bT oT bR oR wT wR rfl rfl hT hR hdisjTR hro
  have hcallCopy : ExS Gen.prog ⟨lc, m, ro⟩
      (.call none 84 [(.var 4), (.var 0)]) .normal ⟨lc, m1, ro⟩ :=
    ExS.call (f := 84) (fn := Gen.tg3json__bn_copy) hargsCopy rfl rfl hbodyCopy
      (Or.inl rfl)
  have hD1 : BnAt m1 bD oD wD := hD.preserve hfrm1 hdisjTD
  -- ok = shl(twice, 1)
  have hargsShl : EvArgs Gen.prog ⟨lc, m1, ro⟩
      [(.var 4), (.const (.int IntTy.i32 1))]
      [.ptr bT oT, .int IntTy.i32 1] :=
    EvArgs.cons (EvE.var h4)
      (EvArgs.cons (EvE.const (.int IntTy.i32 1)) EvArgs.nil)
  obtain ⟨lcS, m2, hbodyShl, hT2, hvalShl, hfrm2⟩ :=
    tg3json__bn_shl_correct (frameLocals [0, 1] [.ptr bT oT, .int IntTy.i32 1])
      m1 ro bT oT wR 1 rfl rfl hT1 (by simp [bnCapBits]) (by decide) hfit hro
  have hcallShl : ExS Gen.prog ⟨lc, m1, ro⟩
      (.call (some 6) 89 [(.var 4), (.const (.int IntTy.i32 1))]) .normal
      ⟨lc.upd 6 (.int IntTy.i32 1), m2, ro⟩ :=
    ExS.call_dst (d := 6) (f := 89) (fn := Gen.tg3json__bn_shl)
      hargsShl rfl rfl hbodyShl
  let lc6 : Locals := lc.upd 6 (.int IntTy.i32 1)
  let stA : State := ⟨lc6, m2, ro⟩
  have h0_6 : lc6 0 = some (.ptr bR oR) := by simp [lc6, Locals.upd, h0]
  have h1_6 : lc6 1 = some (.ptr bD oD) := by simp [lc6, Locals.upd, h1]
  have h2_6 : lc6 2 = some (.int IntTy.u64 q) := by simp [lc6, Locals.upd, h2]
  have h3_6 : lc6 3 = some (.int IntTy.i32 sticky) := by simp [lc6, Locals.upd, h3]
  have h4_6 : lc6 4 = some (.ptr bT oT) := by simp [lc6, Locals.upd, h4]
  have h6_6 : lc6 6 = some (.int IntTy.i32 1) := by simp [lc6, Locals.upd]
  have hun : evalUn .lnot IntTy.i32 (.int IntTy.i32 1) = .ok (boolVal false) := by
    simp [evalUn, truthy]
  have hnotokCond : EvE Gen.prog stA rnNotOkCond (boolVal false) := by
    unfold rnNotOkCond
    exact EvE.un (p := Gen.prog) (EvE.var (p := Gen.prog) (s := stA) (i := 6) h6_6) hun
  have hnotokStmt : ExS Gen.prog stA rnNotOkStmt .normal stA := by
    unfold rnNotOkStmt
    exact ExS.ite (bc := false) hnotokCond (truthy_boolVal false) ExS.skip
  have hD2 : BnAt m2 bD oD wD := hD1.preserve hfrm2 hdisjTD
  have hR2 : BnAt m2 bR oR wR := hR1.preserve hfrm2 hdisjTR
  -- c = cmp(twice, den)
  have hargsCmp : EvArgs Gen.prog stA
      [(.var 4), (.var 1)] [.ptr bT oT, .ptr bD oD] :=
    EvArgs.cons (EvE.var h4_6) (EvArgs.cons (EvE.var h1_6) EvArgs.nil)
  obtain ⟨lcCmp', hbodyCmp⟩ :=
    tg3json__bn_cmp_correct (frameLocals [0, 1] [.ptr bT oT, .ptr bD oD]) m2 ro
      bT oT bD oD (bnShlLimbs wR 1) wD rfl rfl hT2 hD2 hro
  let cVal : Nat := bnCmpVal (bnShlLimbs wR 1) wD
  have hcallCmp : ExS Gen.prog stA
      (.call (some 5) 88 [(.var 4), (.var 1)]) .normal
      ⟨lc6.upd 5 (.int IntTy.i32 cVal), m2, ro⟩ :=
    ExS.call_dst (d := 5) (f := 88) (fn := Gen.tg3json__bn_cmp)
      hargsCmp rfl rfl hbodyCmp
  let lcB : Locals := lc6.upd 5 (.int IntTy.i32 cVal)
  let stB : State := ⟨lcB, m2, ro⟩
  have h2B : lcB 2 = some (.int IntTy.u64 q) := by simp [lcB, lc6, Locals.upd, h2]
  have h3B : lcB 3 = some (.int IntTy.i32 sticky) := by simpa [lcB, lc6, Locals.upd] using h3_6
  have h5B : lcB 5 = some (.int IntTy.i32 cVal) := by simp [lcB, Locals.upd]
  have hcCases : cVal = 1 ∨ cVal = 4294967295 ∨ cVal = 0 :=
    bnCmpVal_cases (bnShlLimbs wR 1) wD
  have htailDecision := rn_tail_correct lcB m2 ro q sticky cVal h2B h3B h5B hq hcCases
  have hval2 : bnVal (bnShlLimbs wR 1) = 2 * bnVal wR := by
    rw [hvalShl]
    simp [Nat.mul_comm]
  have hdec : rnDecision q sticky cVal =
      bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616 := by
    have htw := hT2.words_lt
    have hdw := hD2.words_lt
    have htc := hT2.canon
    have hdc := hD2.canon
    by_cases hgt : 2 * bnVal wR > bnVal wD
    · have hc : cVal = 1 := by
        apply bnCmpVal_eq_one_of_gt htc hdc htw hdw
        rw [hval2]; exact hgt
      rw [rnDecision_eq_bnRound_of_gt hc hgt]
    · by_cases hlt : 2 * bnVal wR < bnVal wD
      · have hc : cVal = 4294967295 := by
          apply bnCmpVal_eq_neg_one_of_lt htc hdc htw hdw
          rw [hval2]; exact hlt
        rw [rnDecision_eq_bnRound_of_lt hc hlt]
      · have hc : cVal = 0 := by
          apply bnCmpVal_eq_zero_of_eq htc hdc htw hdw
          rw [hval2, show 2 * bnVal wR = bnVal wD by omega]
        rw [rnDecision_eq_bnRound_of_tie hq hc hgt hlt]
  have htail : ExS Gen.prog stB rnTailStmt
      (.ret (some (.int IntTy.u64
        (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)))) stB := by
    have h := htailDecision
    rw [hdec] at h
    exact h
  have hAfterCmp : ExS Gen.prog stA
      (.seq (.call (some 5) 88 [(.var 4), (.var 1)]) rnTailStmt)
      (.ret (some (.int IntTy.u64
        (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)))) stB :=
    ExS.seq hcallCmp htail
  have hAfterNotOk : ExS Gen.prog stA
      (.seq rnNotOkStmt
        (.seq (.call (some 5) 88 [(.var 4), (.var 1)]) rnTailStmt))
      (.ret (some (.int IntTy.u64
        (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)))) stB :=
    ExS.seq hnotokStmt hAfterCmp
  have hAfterShl : ExS Gen.prog ⟨lc, m1, ro⟩
      (.seq (.call (some 6) 89 [(.var 4), (.const (.int IntTy.i32 1))])
        (.seq rnNotOkStmt
          (.seq (.call (some 5) 88 [(.var 4), (.var 1)]) rnTailStmt)))
      (.ret (some (.int IntTy.u64
        (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)))) stB :=
    ExS.seq hcallShl hAfterNotOk
  have hBody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_round.body
      (.ret (some (.int IntTy.u64
        (bnRoundVal q (bnVal wR) (bnVal wD) sticky % 18446744073709551616)))) stB := by
    rw [rn_body_eq]
    unfold rnBodyStmt
    exact ExS.seq hcallCopy hAfterShl
  exact ⟨lcB, m2, hBody, hT2, hR2, hD2, hval2, bnMemFrameTrans hfrm1 hfrm2⟩

end GlTF.C.Proofs
