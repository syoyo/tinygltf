/-
  T4: bignum division helpers for exact JSON number rounding.

  This file proves `tg3json__bn_div_rem64` and `tg3json__bn_div_rem`
  (together with the local comparison/subtraction helpers used by the binary
  long-division loop) correct against exact natural-number quotient and
  remainder.
-/
import GlTF.C.Proofs.T4BignumDiv
import GlTF.C.Proofs.T4BignumShl

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 3000

/-! ## Pure quotient/remainder specification -/

/-- Pure result of the division helpers: quotient and remainder, with the
    empty-denominator convention of the C code. -/
def bnDivRemVal (num den : Nat) : Nat × Nat :=
  if den = 0 then (0, num) else (num / den, num % den)

/-- Pure quotient/remainder theorem: two numbers satisfying
    `num = q * den + rem` with `rem < den` are the floor quotient and
    remainder. -/
theorem bnDivRemVal_spec {num den q rem : Nat} (hden : 0 < den)
    (hdecomp : num = q * den + rem) (hrem : rem < den) :
    q = num / den ∧ rem = num % den ∧ bnDivRemVal num den = (q, rem) := by
  have hdiv : num / den = q := by
    rw [hdecomp, Nat.mul_comm q den]
    rw [Nat.mul_add_div hden q rem, Nat.div_eq_of_lt hrem]
    omega
  have hmod : num % den = rem := by
    rw [hdecomp, Nat.mul_comm q den, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  refine ⟨hdiv.symm, hmod.symm, ?_⟩
  have hne : den ≠ 0 := Nat.ne_of_gt hden
  simp [bnDivRemVal, hne, hdiv, hmod]

/-! ## Remainder representation for 64-bit division -/

/-- Canonical little-endian limbs holding `r < 2^63`. -/
def bnRemLimbs (r : Nat) : List Nat :=
  if r = 0 then []
  else if r / 2 ^ 32 = 0 then [r % 2 ^ 32]
  else [r % 2 ^ 32, r / 2 ^ 32]

theorem bnRemLimbs_val (r : Nat) : bnVal (bnRemLimbs r) = r := by
  unfold bnRemLimbs
  by_cases h0 : r = 0
  · simp [h0, bnVal]
  · rw [if_neg h0]
    by_cases hhi : r / 2 ^ 32 = 0
    · rw [if_pos hhi]
      have hlt : r < 2 ^ 32 := by
        have h := Nat.div_add_mod r (2 ^ 32)
        rw [hhi] at h
        simp at h
        omega
      have hmod : r % 2 ^ 32 = r := Nat.mod_eq_of_lt hlt
      simp [bnVal, hmod]
    · rw [if_neg hhi]
      have hdecomp := Nat.div_add_mod r (2 ^ 32)
      have hcalc : bnVal [r % 2 ^ 32, r / 2 ^ 32] =
          r % 2 ^ 32 + (2 ^ 32) * (r / 2 ^ 32) := by
        simp [bnVal]
      rw [hcalc, Nat.add_comm]
      exact hdecomp

theorem bnRemLimbs_canon (r : Nat) : BnCanon (bnRemLimbs r) := by
  unfold bnRemLimbs
  by_cases h0 : r = 0
  · simp [h0, BnCanon]
  · rw [if_neg h0]
    by_cases hhi : r / 2 ^ 32 = 0
    · rw [if_pos hhi]
      have hmod : r % 2 ^ 32 = r := by
        have h := Nat.div_add_mod r (2 ^ 32)
        rw [hhi] at h
        simp at h
        omega
      intro hlast
      simp only [List.getLast?_cons, List.getLast?_nil, hmod] at hlast
      have : r = 0 := by injection hlast
      exact h0 this
    · rw [if_neg hhi]
      intro hlast
      have hval : r / 2 ^ 32 = 0 := by
        simp only [List.getLast?_cons, List.getLast?_nil, List.getLast?_cons] at hlast
        injection hlast
      exact hhi hval

theorem bnRemLimbs_len_le (r : Nat) : (bnRemLimbs r).length ≤ 2 := by
  unfold bnRemLimbs
  by_cases h0 : r = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases hhi : r / 2 ^ 32 = 0 <;> simp [hhi]

theorem nat_div_pow32_eq_zero_iff (r : Nat) :
    r / 2 ^ 32 = 0 ↔ r < 4294967296 := by
  have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [hpow]
  constructor
  · intro h
    have hd := Nat.div_add_mod r 4294967296
    rw [h] at hd
    have hmod := Nat.mod_lt r (by decide : 0 < 4294967296)
    omega
  · intro h
    exact Nat.div_eq_of_lt h

theorem bnRemLimbs_len_eq (r : Nat) :
    (bnRemLimbs r).length = if r = 0 then 0 else if 4294967296 ≤ r then 2 else 1 := by
  by_cases h0 : r = 0
  · simp [bnRemLimbs, h0]
  · by_cases hlt : r < 4294967296
    · have hdiv : r / 2 ^ 32 = 0 := (nat_div_pow32_eq_zero_iff r).mpr hlt
      have hnot : ¬ (4294967296 ≤ r) := by omega
      simp [bnRemLimbs, h0, hdiv, hnot]
    · have hne : ¬ (r / 2 ^ 32 = 0) := fun h => hlt ((nat_div_pow32_eq_zero_iff r).mp h)
      have hle : 4294967296 ≤ r := by omega
      simp [bnRemLimbs, h0, hne, hle]

theorem bnRemLimbs_words_lt {r : Nat} (hr : r < 2 ^ 63) :
    ∀ w ∈ bnRemLimbs r, w < 4294967296 := by
  intro w hw
  unfold bnRemLimbs at hw
  by_cases h0 : r = 0
  · simp [h0] at hw
  · rw [if_neg h0] at hw
    have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
    by_cases hhi : r / 2 ^ 32 = 0
    · rw [if_pos hhi] at hw
      simp only [List.mem_singleton] at hw
      subst w
      exact Nat.mod_lt r (by decide)
    · rw [if_neg hhi] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw
      · subst w; exact Nat.mod_lt r (by decide)
      · subst w
        have : r / 2 ^ 32 < 2 ^ 31 := by
          apply Nat.div_lt_of_lt_mul
          have h63 : (2 : Nat) ^ 63 = 2 ^ 32 * 2 ^ 31 := by
            rw [← Nat.pow_add]
          omega
        have h2_31 : (2 : Nat) ^ 31 < 4294967296 := by decide
        omega

/-! ## Pure arithmetic for the chunked 64-bit division loop -/

theorem pow2_div_div (N start c : Nat) :
    (N / 2 ^ start) / 2 ^ c = N / 2 ^ (start + c) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem split_div_pow (N start c : Nat) :
    N / 2 ^ start =
      (N / 2 ^ (start + c)) * 2 ^ c + (N / 2 ^ start) % 2 ^ c := by
  have h := Nat.div_add_mod (N / 2 ^ start) (2 ^ c)
  rw [pow2_div_div] at h
  rw [Nat.mul_comm] at h
  exact h.symm

theorem or_mul_pow_add (a b c : Nat) (hb : b < 2 ^ c) :
    (a * 2 ^ c) ||| b = a * 2 ^ c + b := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := c) (b := b) hb a
  rw [Nat.mul_comm (2 ^ c) a] at h
  rw [← h]

def dr64Start (pos step : Nat) : Nat :=
  if pos > step then pos - step else 0

def dr64Cbits (pos step : Nat) : Nat := pos - dr64Start pos step

theorem dr64Start_cbits (pos step : Nat) :
    dr64Start pos step + dr64Cbits pos step = pos := by
  by_cases h : pos > step
  · simp only [dr64Start, dr64Cbits, if_pos h]
    omega
  · simp only [dr64Start, dr64Cbits, if_neg h]
    omega

theorem dr64Cbits_le (pos step : Nat) : dr64Cbits pos step ≤ step := by
  by_cases h : pos > step
  · simp only [dr64Cbits, dr64Start, if_pos h]; omega
  · simp only [dr64Cbits, dr64Start, if_neg h]; omega

theorem dr64Cbits_le_pos (pos step : Nat) (hpos : 0 < pos) :
    dr64Cbits pos step ≤ pos := by
  have h := dr64Start_cbits pos step
  unfold dr64Cbits
  omega

theorem dr64Cbits_pos (pos step : Nat) (hpos : 0 < pos) (hstep : 0 < step) :
    0 < dr64Cbits pos step := by
  by_cases h : pos > step
  · simp only [dr64Cbits, dr64Start, if_pos h]; omega
  · simp only [dr64Cbits, dr64Start, if_neg h]; omega

theorem dr64Start_lt_pos (pos step : Nat) (hpos : 0 < pos)
    (hstep : 0 < step) : dr64Start pos step < pos := by
  unfold dr64Start
  by_cases h : pos > step
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

def dr64StepOf (d : Nat) : Nat :=
  if 64 - u64BitLen d > 32 then 32 else 64 - u64BitLen d

theorem dr64StepOf_bounds {d : Nat} (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    1 ≤ dr64StepOf d ∧ dr64StepOf d ≤ 32 ∧
    u64BitLen d + dr64StepOf d ≤ 64 ∧
    d * 2 ^ dr64StepOf d < 2 ^ 64 := by
  have hbl_le := td_u64BitLen_le_63 hd0 hd63
  have hbl_pos := u64BitLen_pos hd0
  have hbl_lt := td_u64BitLen_lt_pow hd0
  have h1 : 1 ≤ dr64StepOf d := by
    unfold dr64StepOf
    by_cases h : 64 - u64BitLen d > 32
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have h2 : dr64StepOf d ≤ 32 := by
    unfold dr64StepOf
    by_cases h : 64 - u64BitLen d > 32
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have h3 : u64BitLen d + dr64StepOf d ≤ 64 := by
    unfold dr64StepOf
    by_cases h : 64 - u64BitLen d > 32
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have h4 : d * 2 ^ dr64StepOf d < 2 ^ 64 := by
    have hpow : (2 : Nat) ^ u64BitLen d * 2 ^ dr64StepOf d =
        2 ^ (u64BitLen d + dr64StepOf d) := by rw [← Nat.pow_add]
    have hmul : d * 2 ^ dr64StepOf d < 2 ^ u64BitLen d * 2 ^ dr64StepOf d :=
      Nat.mul_lt_mul_of_pos_right hbl_lt (Nat.pow_pos (by decide))
    rw [hpow] at hmul
    have hle : (2 : Nat) ^ (u64BitLen d + dr64StepOf d) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) h3
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- One chunk step of the `div_rem64` loop preserves the exact division
    invariant and produces the next quotient/remainder. -/
theorem dr64_step_spec {N d pos q rem : Nat}
    (hd0 : 0 < d)
    (hstep1 : 1 ≤ dr64StepOf d) (hstep32 : dr64StepOf d ≤ 32)
    (hdstep : d * 2 ^ dr64StepOf d < 2 ^ 64)
    (hpos : 0 < pos)
    (hP : q * d + rem = N / 2 ^ pos) (hrem : rem < d)
    (hqfinal : N / d < 2 ^ 54) :
    let start := dr64Start pos (dr64StepOf d)
    let c := dr64Cbits pos (dr64StepOf d)
    let chunk := (N / 2 ^ start) % 2 ^ c
    let rpre := rem * 2 ^ c + chunk
    let q' := q * 2 ^ c + rpre / d
    let r' := rpre % d
    start + c = pos ∧ 1 ≤ c ∧ c ≤ dr64StepOf d ∧ c ≤ 32 ∧
    chunk < 2 ^ c ∧ rpre < 2 ^ 64 ∧ rpre = rem * 2 ^ c + chunk ∧
    rpre / d < 2 ^ c ∧ q' = q * 2 ^ c + rpre / d ∧
    r' = rpre % d ∧ r' < d ∧ q' * d + r' = N / 2 ^ start ∧
    q * 2 ^ c < 2 ^ 64 ∧ q' < 2 ^ 64 ∧ q' < 2 ^ 54 := by
  intro start c chunk rpre q' r'
  have hsc := dr64Start_cbits pos (dr64StepOf d)
  have hcpos := dr64Cbits_pos pos (dr64StepOf d) hpos (by omega)
  have hcle := dr64Cbits_le pos (dr64StepOf d)
  have hc32 : c ≤ 32 := by omega
  have hchunk_lt : chunk < 2 ^ c := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hrem_succ : rem + 1 ≤ d := by omega
  have hmul := Nat.mul_le_mul_right (2 ^ c) hrem_succ
  have hcomb : rem * 2 ^ c + 2 ^ c = (rem + 1) * 2 ^ c := by
    rw [Nat.add_mul, Nat.one_mul]
  have hrpre_lt_d : rpre < d * 2 ^ c := by
    dsimp [rpre]
    omega
  have hpow_le : (2 : Nat) ^ c ≤ 2 ^ dr64StepOf d :=
    Nat.pow_le_pow_right (by decide) hcle
  have hdscale_le : d * 2 ^ c ≤ d * 2 ^ dr64StepOf d :=
    Nat.mul_le_mul_left d hpow_le
  have hrpre_lt64 : rpre < 2 ^ 64 := by omega
  have hdigit_lt : rpre / d < 2 ^ c :=
    Nat.div_lt_of_lt_mul hrpre_lt_d
  have hmod_lt : r' < d := Nat.mod_lt rpre hd0
  have hsplit := split_div_pow N start c
  rw [hsc] at hsplit
  have hNstart : N / 2 ^ start = (q * d + rem) * 2 ^ c + chunk := by
    rw [hsplit, ← hP]
  have hdecomp_rpre : rpre = d * (rpre / d) + rpre % d :=
    (Nat.div_add_mod rpre d).symm
  have hq'eq : q' * d + r' = N / 2 ^ start := by
    dsimp [q', r']
    rw [Nat.add_mul]
    rw [Nat.add_assoc]
    rw [Nat.mul_comm (rpre / d) d]
    rw [← hdecomp_rpre]
    have hmid : q * 2 ^ c * d + rpre = q * d * 2 ^ c + rpre := by ac_rfl
    rw [hmid, hNstart]
    dsimp [rpre]
    rw [Nat.add_mul]
    ac_rfl
  have hq'eq_div : q' = (N / 2 ^ start) / d := by
    have hspec := bnDivRemVal_spec (num := N / 2 ^ start) (den := d)
      (q := q') (rem := r') hd0 hq'eq.symm hmod_lt
    exact hspec.1
  have hq'_le : q' ≤ N / d := by
    rw [hq'eq_div]
    exact Nat.div_le_div_right (Nat.div_le_self N (2 ^ start))
  have hq'lt54 : q' < 2 ^ 54 := Nat.lt_of_le_of_lt hq'_le hqfinal
  have hqshift_lt : q * 2 ^ c < 2 ^ 64 := by
    have hle : q * 2 ^ c ≤ q' := by
      dsimp [q']
      exact Nat.le_add_right _ _
    have hpow : (2 : Nat) ^ 54 < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by decide)
    have : q' < 2 ^ 64 := by omega
    exact Nat.lt_of_le_of_lt hle this
  have hq'lt64 : q' < 2 ^ 64 := by
    have hpow : (2 : Nat) ^ 54 < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  exact ⟨hsc, hcpos, hcle, hc32, hchunk_lt, hrpre_lt64, rfl, hdigit_lt, rfl,
    rfl, hmod_lt, hq'eq, hqshift_lt, hq'lt64, hq'lt54⟩

/-! ## Expression-call helpers for `bn_bitlen` / `bn_bits` -/

theorem evBnBitlenCall {lc : Locals} {m : Mem} {ro : Bool} {j b o : Nat} {ws : List Nat}
    (hvar : lc j = some (.ptr b o)) (hAt : BnAt m b o ws) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.call Gen.fid_tg3json__bn_bitlen [.var j])
      (.int IntTy.i32 (bnBitLen ws)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [.var j] [.ptr b o] :=
    EvArgs.cons (EvE.var hvar) EvArgs.nil
  have hfl : frameLocals Gen.tg3json__bn_bitlen.params [.ptr b o] 0 =
      some (.ptr b o) := by
    simpa [Gen.tg3json__bn_bitlen] using frameLocals1_0 (.ptr b o)
  obtain ⟨lc', hbody⟩ :=
    tg3json__bn_bitlen_correct_any (lc := frameLocals [0] [.ptr b o]) (m := m)
      (ro := true) (b := b) (o := o) (ws := ws) hfl hAt
  exact EvE.call (f := Gen.fid_tg3json__bn_bitlen) (args := [.var j])
    (vs := [.ptr b o]) (fn := Gen.tg3json__bn_bitlen) hargs rfl rfl hbody

theorem evBnBitsCall {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {ws : List Nat}
    {j0 j1 j2 lo count : Nat}
    (h0 : lc j0 = some (.ptr b o)) (h1 : lc j1 = some (.int IntTy.i32 lo))
    (h2 : lc j2 = some (.int IntTy.i32 count)) (hAt : BnAt m b o ws)
    (hlo : lo < 2147483648) (hcount : count ≤ 32) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.call Gen.fid_tg3json__bn_bits [.var j0, .var j1, .var j2])
      (.int IntTy.u64 (bnBitsVal ws lo count)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [.var j0, .var j1, .var j2]
      [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1)
      (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hfl0 : frameLocals Gen.tg3json__bn_bits.params
      [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count] 0 = some (.ptr b o) := by
    simpa [Gen.tg3json__bn_bits] using frameLocals3_0 _ _ _
  have hfl1 : frameLocals Gen.tg3json__bn_bits.params
      [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count] 1 =
      some (.int IntTy.i32 lo) := by
    simpa [Gen.tg3json__bn_bits] using frameLocals3_1 _ _ _
  have hfl2 : frameLocals Gen.tg3json__bn_bits.params
      [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count] 2 =
      some (.int IntTy.i32 count) := by
    simpa [Gen.tg3json__bn_bits] using frameLocals3_2 _ _ _
  obtain ⟨lc', hbody⟩ :=
    tg3json__bn_bits_correct (lc := frameLocals [0, 1, 2]
        [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count]) (m := m) (ro := true)
      (b := b) (o := o) (ws := ws) (lo := lo) (count := count)
      hfl0 hfl1 hfl2 hAt hlo hcount
  exact EvE.call (f := Gen.fid_tg3json__bn_bits) (args := [.var j0, .var j1, .var j2])
    (vs := [.ptr b o, .int IntTy.i32 lo, .int IntTy.i32 count])
    (fn := Gen.tg3json__bn_bits) hargs rfl rfl hbody

/-! ## Local `i32` operation helpers -/

theorem evalCast_i32_i32_u32 (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.i32 (.int IntTy.i32 v) = .ok (.int IntTy.i32 v) := by
  have h1 : IntTy.toInt IntTy.i32 v =
      if 2147483648 ≤ v then (v : Int) - 4294967296 else (v : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus, IntTy.width]
  have hwrap : IntTy.i32.wrap (IntTy.toInt IntTy.i32 v) = v := by
    rw [h1]
    unfold IntTy.wrap
    simp only [IntTy.i32, IntTy.modulus]
    rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
    by_cases h : v < 2147483648
    · have hn : ¬ 2147483648 ≤ v := by omega
      rw [if_neg hn]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · have hy : 2147483648 ≤ v := by omega
      rw [if_pos hy]
      let z : Int := (v : Int) - 4294967296
      have hz0 : z < 0 := by dsimp [z]; omega
      have hzlo : -4294967296 ≤ z := by dsimp [z]; omega
      have hem : z % (4294967296 : Int) = z + 4294967296 := by
        have hsub : (z - (z + 4294967296)) % 4294967296 = 0 := by
          have hd : z - (z + 4294967296) = -4294967296 := by omega
          rw [hd]
          exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
        have h := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
        have hpos : 0 ≤ z + 4294967296 := by omega
        have hlt : z + 4294967296 < 4294967296 := by omega
        rw [h, Int.emod_eq_of_lt hpos hlt]
      change (z % (4294967296 : Int)).toNat = v
      rw [hem]
      have : z + 4294967296 = (v : Int) := by dsimp [z]; omega
      rw [this]
      simp
  change Res.ok (Val.int IntTy.i32 (IntTy.i32.wrap (IntTy.toInt IntTy.i32 v))) =
    Res.ok (Val.int IntTy.i32 v)
  rw [hwrap]

theorem evalBin_sub_i32_underflow (a b : Nat) (ha : a < 2147483648)
    (hb : b < 2147483648) (hlt : a < b) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (4294967296 + a - b)) := by
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  have hz : ((a : Int) - (b : Int)) = ((4294967296 + a - b : Nat) : Int)
      - 4294967296 := by omega
  have hrange : IntTy.i32.inRange ((a : Int) - (b : Int)) = true := by
    apply td_inRange_i32
    · omega
    · omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) - (b : Int)) =
    .ok (.int IntTy.i32 (4294967296 + a - b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]
  unfold IntTy.wrap
  simp only [IntTy.i32, IntTy.modulus]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  let z : Int := (a : Int) - (b : Int)
  have hzneg : z < 0 := by dsimp [z]; omega
  have hem : z % (4294967296 : Int) = z + 4294967296 := by
    have hsub : (z - (z + 4294967296)) % 4294967296 = 0 := by
      have hd : z - (z + 4294967296) = -4294967296 := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
    have h := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
    have hpos : 0 ≤ z + 4294967296 := by
      dsimp [z]; omega
    have hlt : z + 4294967296 < 4294967296 := by
      dsimp [z]; omega
    rw [h, Int.emod_eq_of_lt hpos hlt]
  change Res.ok (Val.int IntTy.i32 (z % (4294967296 : Int)).toNat) =
    Res.ok (Val.int IntTy.i32 (4294967296 + a - b))
  rw [hem]
  have hzval : z + 4294967296 = ((4294967296 + a - b : Nat) : Int) := by
    dsimp [z]; omega
  rw [hzval]
  simp

theorem evalBin_gt_i32_small' (a b : Nat) (ha : a < 2147483648)
    (hb : b < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (a > b)) := td_evalBin_gt_i32 a b ha hb

/-! ## `tg3json__bn_div_rem64` statement shapes -/

def dr64Cond : Expr :=
  .bin .gt (some IntTy.i32) (.var 6) (.const (.int IntTy.i32 0))

def dr64StartE : Expr :=
  .cond (.bin .gt (some IntTy.i32) (.var 6) (.var 4))
    (.bin .sub (some IntTy.i32) (.var 6) (.var 4))
    (.const (.int IntTy.i32 0))

def dr64CbitsE : Expr :=
  .bin .sub (some IntTy.i32) (.var 6) (.var 7)

def dr64ChunkE : Expr :=
  .call Gen.fid_tg3json__bn_bits [.var 0, .var 7, .var 8]

def dr64RemPreE : Expr :=
  .bin .bor (some IntTy.u64)
    (.bin .shl (some IntTy.u64) (.var 3) (.var 8)) (.var 9)

def dr64QExpr : Expr :=
  .bin .bor (some IntTy.u64)
    (.bin .shl (some IntTy.u64) (.var 2) (.var 8))
    (.bin .div (some IntTy.u64) (.var 3) (.var 1))

def dr64RemE : Expr :=
  .bin .mod (some IntTy.u64) (.var 3) (.var 1)

def dr64LoopBody : Stmt :=
  .ite dr64Cond
    (.seq (.set 7 dr64StartE)
      (.seq (.set 8 dr64CbitsE)
        (.seq (.set 9 dr64ChunkE)
          (.seq (.set 3 dr64RemPreE)
            (.seq (.set 2 dr64QExpr)
              (.set 3 dr64RemE))))))
    .brk

def dr64StepE : Expr :=
  .cast IntTy.i32 (.bin .sub (some IntTy.i32)
    (.cast IntTy.i32 (.var 6)) (.cast IntTy.i32 (.var 4)))

def dr64LoopStep : Stmt := .set 6 dr64StepE

theorem dr64_loop_eq :
    Gen.tg3json__bn_div_rem64_loop0 = .loop dr64LoopBody dr64LoopStep := rfl

def dr64StoreW0 : Stmt :=
  .store (.int IntTy.u32)
    (.index (.field (.var 0) 0) (.const (.int IntTy.i32 0)) 4)
    (.cast IntTy.u32 (.var 3))

def dr64StoreW1 : Stmt :=
  .store (.int IntTy.u32)
    (.index (.field (.var 0) 0) (.const (.int IntTy.i32 1)) 4)
    (.cast IntTy.u32 (.bin .shr (some IntTy.u64) (.var 3)
      (.const (.int IntTy.i32 32))))

def dr64W1Cond : Expr :=
  .bin .shr (some IntTy.u64) (.var 1) (.const (.int IntTy.i32 32))

def dr64InnerExpr : Expr :=
  .cond (.bin .ne (some IntTy.u64)
      (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))

def dr64LenExpr : Expr :=
  .cond (.bin .eq (some IntTy.u64) (.var 3)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.const (.int IntTy.i32 0)) dr64InnerExpr

def dr64Tail : Stmt :=
  .seq dr64StoreW0
    (.seq (.ite dr64W1Cond dr64StoreW1 .skip)
      (.seq (.store (.int IntTy.i32) (.field (.var 0) 736) dr64LenExpr)
        (.ret (some (.var 2)))))

def dr64Body : Stmt :=
  .seq (.seq (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
  (.seq (.set 4 (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 64))
      (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 1])))
  (.seq (.set 5 (.call Gen.fid_tg3json__bn_bitlen [.var 0]))
  (.seq (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 32)))
      (.set 4 (.const (.int IntTy.i32 32))) .skip)
  (.seq (.ite (.bin .lt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1)))
      (.set 4 (.const (.int IntTy.i32 1))) .skip)
  (.seq (.seq (.set 6 (.var 5)) Gen.tg3json__bn_div_rem64_loop0)
    dr64Tail)))))

theorem dr64_body_eq : Gen.tg3json__bn_div_rem64.body = dr64Body := rfl

theorem evalBin_shl_u64_lt (a k : Nat) (ha : a < 18446744073709551616)
    (hk : k < 64) (hprod : a * 2 ^ k < 18446744073709551616) :
    evalBin .shl (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u64 (a * 2 ^ k)) := by
  rw [td_evalBin_shl_u64 a k ha hk, Nat.mod_eq_of_lt hprod]

theorem evalBin_bor_u64_shift_add (a b c : Nat)
    (hprod : a * 2 ^ c < 18446744073709551616) (hb : b < 2 ^ c)
    (hc : c < 64) :
    evalBin .bor (some IntTy.u64) (.int IntTy.u64 (a * 2 ^ c))
      (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a * 2 ^ c + b)) := by
  have hb64 : b < 18446744073709551616 := by
    have hbc : b < 2 ^ 64 := Nat.lt_of_lt_of_le hb
      (Nat.pow_le_pow_right (by decide) (by omega))
    simpa using hbc
  rw [td_evalBin_bor_u64 (a * 2 ^ c) b hprod hb64]
  rw [or_mul_pow_add a b c hb]

theorem evalBin_gt_i32_zero_neg (n : Nat) (hn1 : 2147483648 ≤ n)
    (hn : n < 4294967296) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  rw [evalBin_gt_i32_toInt n 0 hn (by decide)]
  rw [toInt_i32_eq n hn]
  have h0 : IntTy.i32.toInt 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]
    simp
  have hnot : ¬ (n < 2147483648) := by omega
  rw [if_neg hnot, h0]
  have hnotpos : ¬ ((n : Int) - 4294967296 > 0) := by omega
  rw [decide_eq_false hnotpos]

/-- Local correctness of the chunked loop, including its running invariants. -/
theorem dr64_loop_correct
    (m : Mem) (b o : Nat) (ws : List Nat) (d : Nat) (ro : Bool)
    (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (hqfinal : bnVal ws / d < 2 ^ 54)
    (hAt : BnAt m b o ws) :
    ∀ (pos : Nat) (lc : Locals) (q rem : Nat),
      0 < pos → pos ≤ bnBitLen ws → pos < 2147483648 →
      lc 0 = some (.ptr b o) → lc 1 = some (.int IntTy.u64 d) →
      lc 2 = some (.int IntTy.u64 q) → lc 3 = some (.int IntTy.u64 rem) →
      lc 4 = some (.int IntTy.i32 (dr64StepOf d)) →
      lc 6 = some (.int IntTy.i32 pos) →
      q * d + rem = bnVal ws / 2 ^ pos → rem < d →
      ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
          .normal ⟨lc', m, ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧ lc' 1 = some (.int IntTy.u64 d) ∧
        ∃ q' rem', lc' 2 = some (.int IntTy.u64 q') ∧
          lc' 3 = some (.int IntTy.u64 rem') ∧
          q' = bnVal ws / d ∧ rem' = bnVal ws % d ∧ q' < 2 ^ 54 := by
  intro pos
  induction pos using Nat.strongRecOn with
  | ind pos ih =>
    intro lc q rem hpos hpos_le_nbits hpos31 h0 h1 h2 h3 h4 h6 hP hrem
    let N := bnVal ws
    let step := dr64StepOf d
    let start := dr64Start pos step
    let c := dr64Cbits pos step
    let chunk := (N / 2 ^ start) % 2 ^ c
    let rpre := rem * 2 ^ c + chunk
    let q' := q * 2 ^ c + rpre / d
    let r' := rpre % d
    have hstep_b := dr64StepOf_bounds hd0 hd63
    obtain ⟨hstep1, hstep32, hstep_bit, hdstep⟩ := hstep_b
    have hd_lt64 : d < 18446744073709551616 := by
      have h2 : d < 2 ^ 64 := Nat.lt_of_lt_of_le hd63
        (Nat.pow_le_pow_right (by decide) (by decide))
      simpa using h2
    have hrem_lt64 : rem < 18446744073709551616 := by omega
    have hs := dr64_step_spec (N := N) (d := d) (pos := pos) (q := q) (rem := rem)
      hd0 hstep1 hstep32 hdstep hpos hP hrem hqfinal
    dsimp only at hs
    obtain ⟨hsc, hcpos, hcle, hc32, hchunk_lt, hrpre_lt64, hrpre_def,
      hdigit_lt, hqdef, hrdef, hr'_lt, hqP, hq_shift_lt, hq'_lt64, hq'_lt54⟩ := hs
    have h4' : lc 4 = some (.int IntTy.i32 step) := by simpa [step] using h4
    have hscL : start + c = pos := by simpa [start, c, step] using hsc
    have hcposL : 1 ≤ c := by simpa [c, step] using hcpos
    have hcleL : c ≤ step := by simpa [c, start, step] using hcle
    have hc32L : c ≤ 32 := by omega
    have hchunk_ltL : chunk < 2 ^ c := by
      simpa [chunk, N, start, c, step] using hchunk_lt
    have hrpre_lt64L : rpre < 2 ^ 64 := by
      simpa [rpre, chunk, N, start, c, step] using hrpre_lt64
    have hrpre_defL : rpre = rem * 2 ^ c + chunk := by
      simpa [rpre, chunk, N, start, c, step] using hrpre_def
    have hdigit_ltL : rpre / d < 2 ^ c := by
      simpa [rpre, chunk, N, start, c, step] using hdigit_lt
    have hqdefL : q' = q * 2 ^ c + rpre / d := by
      simpa [q', rpre, chunk, N, start, c, step] using hqdef
    have hrdefL : r' = rpre % d := by
      simpa [r', rpre, chunk, N, start, c, step] using hrdef
    have hr'_ltL : r' < d := by simpa [r', rpre, chunk, N, start, c, step] using hr'_lt
    have hqPL : q' * d + r' = N / 2 ^ start := by
      simpa [q', r', rpre, chunk, N, start, c, step] using hqP
    have hq_shift_ltL : q * 2 ^ c < 2 ^ 64 := by
      simpa [start, c, step] using hq_shift_lt
    have hq'_lt54L : q' < 2 ^ 54 := by
      simpa [q', rpre, chunk, N, start, c, step] using hq'_lt54

    -- loop condition is true
    have hcondE : EvE Gen.prog ⟨lc, m, ro⟩ dr64Cond (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 6) h6)
        (EvE.const (.int IntTy.i32 0)) (bnEvalBin_gt_i32_zero pos hpos31)
      simpa [dr64Cond, hpos] using hraw

    -- evaluate `start = pos > step ? pos - step : 0`
    have hpos_step31 : step < 2147483648 := by omega
    have hstart31 : start < 2147483648 := by omega
    have hstartE : EvE Gen.prog ⟨lc, m, ro⟩ dr64StartE (.int IntTy.i32 start) := by
      have hcondS : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .gt (some IntTy.i32) (.var 6) (.var 4))
          (boolVal (pos > step)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 6) h6)
          (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 4) h4')
          (td_evalBin_gt_i32 pos step hpos31 hpos_step31)
      by_cases hgt : pos > step
      · have hsub := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 6) h6)
          (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 4) h4')
          (bnEvalBin_sub_i32 pos step hpos31 hpos_step31 (by omega))
        have htrue : EvE Gen.prog ⟨lc, m, ro⟩
            (.cond (.bin .gt (some IntTy.i32) (.var 6) (.var 4))
              (.bin .sub (some IntTy.i32) (.var 6) (.var 4))
              (.const (.int IntTy.i32 0)))
            (.int IntTy.i32 (pos - step)) := by
          have hcondT : EvE Gen.prog ⟨lc, m, ro⟩
              (.bin .gt (some IntTy.i32) (.var 6) (.var 4)) (boolVal true) := by
            simpa [hgt] using hcondS
          apply EvE.cond (c := .bin .gt (some IntTy.i32) (.var 6) (.var 4))
            (a := .bin .sub (some IntTy.i32) (.var 6) (.var 4))
            (b := .const (.int IntTy.i32 0))
            (vc := boolVal true) (bc := true)
          · exact hcondT
          · exact truthy_boolVal true
          · simpa [hgt] using hsub
        simpa [dr64StartE, start, dr64Start, step, hgt] using htrue
      · have hc0 : EvE Gen.prog ⟨lc, m, ro⟩
            (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
        have hfalse : EvE Gen.prog ⟨lc, m, ro⟩
            (.cond (.bin .gt (some IntTy.i32) (.var 6) (.var 4))
              (.bin .sub (some IntTy.i32) (.var 6) (.var 4))
              (.const (.int IntTy.i32 0)))
            (.int IntTy.i32 0) := by
          have hcondF : EvE Gen.prog ⟨lc, m, ro⟩
              (.bin .gt (some IntTy.i32) (.var 6) (.var 4)) (boolVal false) := by
            simpa [hgt] using hcondS
          apply EvE.cond (c := .bin .gt (some IntTy.i32) (.var 6) (.var 4))
            (a := .bin .sub (some IntTy.i32) (.var 6) (.var 4))
            (b := .const (.int IntTy.i32 0))
            (vc := boolVal false) (bc := false)
          · exact hcondF
          · exact truthy_boolVal false
          · simpa [hgt] using hc0
        have hstart0 : start = 0 := by
          simp only [start, dr64Start, step, if_neg hgt]
        simpa [dr64StartE, hstart0] using hfalse

    let lcA := lc.upd 7 (.int IntTy.i32 start)
    have hset7 : ExS Gen.prog ⟨lc, m, ro⟩ (.set 7 dr64StartE) .normal
        ⟨lcA, m, ro⟩ := ExS.set hstartE
    have hA0 : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
    have hA1 : lcA 1 = some (.int IntTy.u64 d) := by simp [lcA, Locals.upd, h1]
    have hA2 : lcA 2 = some (.int IntTy.u64 q) := by simp [lcA, Locals.upd, h2]
    have hA3 : lcA 3 = some (.int IntTy.u64 rem) := by simp [lcA, Locals.upd, h3]
    have hA4 : lcA 4 = some (.int IntTy.i32 step) := by simp [lcA, Locals.upd, h4']
    have hA6 : lcA 6 = some (.int IntTy.i32 pos) := by simp [lcA, Locals.upd, h6]
    have hA7 : lcA 7 = some (.int IntTy.i32 start) := by simp [lcA, Locals.upd]

    -- cbits
    have hcE : EvE Gen.prog ⟨lcA, m, ro⟩ dr64CbitsE (.int IntTy.i32 c) := by
      have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) (i := 6) hA6)
        (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) (i := 7) hA7)
        (bnEvalBin_sub_i32 pos start hpos31 hstart31 (by omega))
      simpa [dr64CbitsE, c, dr64Cbits] using h
    let lcB := lcA.upd 8 (.int IntTy.i32 c)
    have hset8 : ExS Gen.prog ⟨lcA, m, ro⟩ (.set 8 dr64CbitsE) .normal
        ⟨lcB, m, ro⟩ := ExS.set hcE
    have hB0 : lcB 0 = some (.ptr b o) := by simp [lcB, lcA, Locals.upd, h0]
    have hB1 : lcB 1 = some (.int IntTy.u64 d) := by simp [lcB, lcA, Locals.upd, h1]
    have hB2 : lcB 2 = some (.int IntTy.u64 q) := by simp [lcB, lcA, Locals.upd, h2]
    have hB3 : lcB 3 = some (.int IntTy.u64 rem) := by simp [lcB, lcA, Locals.upd, h3]
    have hB4 : lcB 4 = some (.int IntTy.i32 step) := by simp [lcB, lcA, Locals.upd, h4']
    have hB6 : lcB 6 = some (.int IntTy.i32 pos) := by simp [lcB, lcA, Locals.upd, h6]
    have hB7 : lcB 7 = some (.int IntTy.i32 start) := by simp [lcB, lcA, Locals.upd]
    have hB8 : lcB 8 = some (.int IntTy.i32 c) := by simp [lcB, Locals.upd]

    -- chunk = bn_bits(num, start, c)
    have hchunkCallE : EvE Gen.prog ⟨lcB, m, ro⟩ dr64ChunkE
        (.int IntTy.u64 chunk) := by
      have hcall := evBnBitsCall (lc := lcB) (m := m) (ro := ro)
        (j0 := 0) (j1 := 7) (j2 := 8) (b := b) (o := o) (ws := ws)
        (lo := start) (count := c) hB0 hB7 hB8 hAt hstart31 hc32
      simpa [dr64ChunkE, chunk, N, bnBitsVal] using hcall
    let lcC := lcB.upd 9 (.int IntTy.u64 chunk)
    have hset9 : ExS Gen.prog ⟨lcB, m, ro⟩ (.set 9 dr64ChunkE) .normal
        ⟨lcC, m, ro⟩ := ExS.set hchunkCallE
    have hC0 : lcC 0 = some (.ptr b o) := by simp [lcC, lcB, lcA, Locals.upd, h0]
    have hC1 : lcC 1 = some (.int IntTy.u64 d) := by simp [lcC, lcB, lcA, Locals.upd, h1]
    have hC2 : lcC 2 = some (.int IntTy.u64 q) := by simp [lcC, lcB, lcA, Locals.upd, h2]
    have hC3 : lcC 3 = some (.int IntTy.u64 rem) := by simp [lcC, lcB, lcA, Locals.upd, h3]
    have hC4 : lcC 4 = some (.int IntTy.i32 step) := by simp [lcC, lcB, lcA, Locals.upd, h4']
    have hC6 : lcC 6 = some (.int IntTy.i32 pos) := by simp [lcC, lcB, lcA, Locals.upd, h6]
    have hC8 : lcC 8 = some (.int IntTy.i32 c) := by simp [lcC, lcB, Locals.upd]
    have hC9 : lcC 9 = some (.int IntTy.u64 chunk) := by simp [lcC, Locals.upd]

    -- rem = (rem << c) | chunk
    have hrem_shift_lt : rem * 2 ^ c < 18446744073709551616 := by
      have h1 : rem * 2 ^ c < d * 2 ^ c :=
        Nat.mul_lt_mul_of_pos_right hrem (Nat.pow_pos (by decide))
      have h2 : d * 2 ^ c ≤ d * 2 ^ step :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hcleL)
      omega
    have hc64 : c < 64 := by omega
    have hshl_rem : EvE Gen.prog ⟨lcC, m, ro⟩
        (.bin .shl (some IntTy.u64) (.var 3) (.var 8))
        (.int IntTy.u64 (rem * 2 ^ c)) := by
      have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 3) hC3)
        (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 8) hC8)
        (evalBin_shl_u64_lt rem c hrem_lt64 hc64 hrem_shift_lt)
      exact h
    have hor_rem := EvE.bin hshl_rem
      (EvE.var (p := Gen.prog) (s := ⟨lcC, m, ro⟩) (i := 9) hC9)
      (evalBin_bor_u64_shift_add rem chunk c hrem_shift_lt hchunk_ltL hc64)
    have hrpreE : EvE Gen.prog ⟨lcC, m, ro⟩ dr64RemPreE
        (.int IntTy.u64 rpre) := by
      simpa [dr64RemPreE, rpre, hrpre_def] using hor_rem
    let lcD := lcC.upd 3 (.int IntTy.u64 rpre)
    have hset3pre : ExS Gen.prog ⟨lcC, m, ro⟩ (.set 3 dr64RemPreE) .normal
        ⟨lcD, m, ro⟩ := ExS.set hrpreE
    have hD0 : lcD 0 = some (.ptr b o) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h0]
    have hD1 : lcD 1 = some (.int IntTy.u64 d) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h1]
    have hD2 : lcD 2 = some (.int IntTy.u64 q) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h2]
    have hD3 : lcD 3 = some (.int IntTy.u64 rpre) := by simp [lcD, Locals.upd]
    have hD4 : lcD 4 = some (.int IntTy.i32 step) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h4']
    have hD6 : lcD 6 = some (.int IntTy.i32 pos) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h6]
    have hD8 : lcD 8 = some (.int IntTy.i32 c) := by simp [lcD, lcC, lcB, Locals.upd]

    -- q = (q << c) | (rpre / d)
    have hq_lt64 : q < 18446744073709551616 := by
      have hpow : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have hle : q * 1 ≤ q * 2 ^ c := Nat.mul_le_mul_left q hpow
      have hqle : q ≤ q * 2 ^ c := by simpa using hle
      omega
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd0
    have hshl_q : EvE Gen.prog ⟨lcD, m, ro⟩
        (.bin .shl (some IntTy.u64) (.var 2) (.var 8))
        (.int IntTy.u64 (q * 2 ^ c)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 2) hD2)
        (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 8) hD8)
        (evalBin_shl_u64_lt q c hq_lt64 hc64 hq_shift_ltL)
    have hdiv_rpre : EvE Gen.prog ⟨lcD, m, ro⟩
        (.bin .div (some IntTy.u64) (.var 3) (.var 1))
        (.int IntTy.u64 (rpre / d)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 3) hD3)
        (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 1) hD1)
        (evalBin_div_u64 rpre d hrpre_lt64L hd_lt64 hd_ne)
    have hor_q : EvE Gen.prog ⟨lcD, m, ro⟩ dr64QExpr (.int IntTy.u64 q') := by
      have h := EvE.bin hshl_q hdiv_rpre
        (evalBin_bor_u64_shift_add q (rpre / d) c hq_shift_ltL hdigit_ltL hc64)
      simpa [dr64QExpr, q', hqdef] using h
    let lcE := lcD.upd 2 (.int IntTy.u64 q')
    have hset2q : ExS Gen.prog ⟨lcD, m, ro⟩ (.set 2 dr64QExpr) .normal
        ⟨lcE, m, ro⟩ := ExS.set hor_q
    have hE0 : lcE 0 = some (.ptr b o) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
    have hE1 : lcE 1 = some (.int IntTy.u64 d) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
    have hE2 : lcE 2 = some (.int IntTy.u64 q') := by simp [lcE, Locals.upd]
    have hE3 : lcE 3 = some (.int IntTy.u64 rpre) := by simp [lcE, lcD, Locals.upd]
    have hE4 : lcE 4 = some (.int IntTy.i32 step) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h4']
    have hE6 : lcE 6 = some (.int IntTy.i32 pos) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h6]

    -- rem = rpre % d
    have hmodE : EvE Gen.prog ⟨lcE, m, ro⟩ dr64RemE (.int IntTy.u64 r') := by
      have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 3) hE3)
        (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 1) hE1)
        (td_evalBin_mod_u64_small rpre d hrpre_lt64L hd_lt64 hd_ne)
      simpa [dr64RemE, r', hrdef] using h
    let lcF := lcE.upd 3 (.int IntTy.u64 r')
    have hset3mod : ExS Gen.prog ⟨lcE, m, ro⟩ (.set 3 dr64RemE) .normal
        ⟨lcF, m, ro⟩ := ExS.set hmodE
    have hF0 : lcF 0 = some (.ptr b o) := by simp [lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
    have hF1 : lcF 1 = some (.int IntTy.u64 d) := by simp [lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
    have hF2 : lcF 2 = some (.int IntTy.u64 q') := by simp [lcF, lcE, Locals.upd]
    have hF3 : lcF 3 = some (.int IntTy.u64 r') := by simp [lcF, Locals.upd]
    have hF4 : lcF 4 = some (.int IntTy.i32 step) := by simp [lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h4']
    have hF6 : lcF 6 = some (.int IntTy.i32 pos) := by
      simp [lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h6]

    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ dr64LoopBody .normal ⟨lcF, m, ro⟩ := by
      unfold dr64LoopBody
      apply ExS.ite (c := dr64Cond) (a := _) (b := .brk) (vc := boolVal true) (bc := true)
        hcondE (truthy_boolVal true)
      simp only [if_true]
      refine ExS.seq hset7 (ExS.seq hset8 (ExS.seq hset9
        (ExS.seq hset3pre (ExS.seq hset2q hset3mod))))
    -- step and recursion
    by_cases hgt : pos > step
    · -- next position is `pos - step > 0`
      have hpos2lt : pos - step < pos := by omega
      have hpos2pos : 0 < pos - step := by omega
      have hpos2le : pos - step ≤ bnBitLen ws := by omega
      have hpos2_31 : pos - step < 2147483648 := by omega
      have hstepEval : EvE Gen.prog ⟨lcF, m, ro⟩ dr64StepE
          (.int IntTy.i32 (pos - step)) := by
        unfold dr64StepE
        have hc6 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 6))
            (.int IntTy.i32 pos) :=
          EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 6) hF6)
            (td_evalCast_i32_i32 pos hpos31)
        have hc4 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 4))
            (.int IntTy.i32 step) :=
          EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 4) hF4)
            (td_evalCast_i32_i32 step hpos_step31)
        have hsub : EvE Gen.prog ⟨lcF, m, ro⟩
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
              (.cast IntTy.i32 (.var 4)))
            (.int IntTy.i32 (pos - step)) :=
          EvE.bin hc6 hc4 (bnEvalBin_sub_i32 pos step hpos31 hpos_step31 (by omega))
        exact EvE.cast hsub (evalCast_i32_i32_u32 (pos - step) (by omega))
      let lcG := lcF.upd 6 (.int IntTy.i32 (pos - step))
      have hstepS : ExS Gen.prog ⟨lcF, m, ro⟩ dr64LoopStep .normal
          ⟨lcG, m, ro⟩ := ExS.set hstepEval
      have hG0 : lcG 0 = some (.ptr b o) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
      have hG1 : lcG 1 = some (.int IntTy.u64 d) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
      have hG2 : lcG 2 = some (.int IntTy.u64 q') := by simp [lcG, lcF, lcE, Locals.upd]
      have hG3 : lcG 3 = some (.int IntTy.u64 r') := by simp [lcG, lcF, Locals.upd]
      have hG4 : lcG 4 = some (.int IntTy.i32 step) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h4']
      have hG6 : lcG 6 = some (.int IntTy.i32 (pos - step)) := by simp [lcG, Locals.upd]
      have hstart_eq : start = pos - step := by
        simp only [start, dr64Start, step, if_pos hgt]
      have hqP' : q' * d + r' = bnVal ws / 2 ^ (pos - step) := by
        simpa [hstart_eq, N] using hqPL
      obtain ⟨lc', hrec, hl0, hl1, q'', r'', hl2, hl3, hqeq, hremeq, hqlt⟩ :=
        ih (pos - step) hpos2lt lcG q' r' hpos2pos hpos2le hpos2_31
          hG0 hG1 hG2 hG3 hG4 hG6 hqP' hr'_ltL
      have hrec' : ExS Gen.prog ⟨lcG, m, ro⟩
          (.loop dr64LoopBody dr64LoopStep) .normal ⟨lc', m, ro⟩ := by
        simpa [dr64_loop_eq] using hrec
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
          .normal ⟨lc', m, ro⟩ := by
        rw [dr64_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstepS hrec'
      exact ⟨lc', hloop, hl0, hl1, q'', r'', hl2, hl3, hqeq, hremeq, hqlt⟩
    · -- last iteration: `start = 0`, and the step makes `pos <= 0`
      have hstart0 : start = 0 := by
        simp only [start, dr64Start, step, if_neg hgt]
      have hcle_step : pos ≤ step := by omega
      have hc_eq_pos : c = pos := by
        have := hscL
        rw [hstart0] at this
        omega
      have hqP_final : q' * d + r' = bnVal ws := by
        have htmp := hqPL
        rw [hstart0] at htmp
        simpa [N] using htmp
      -- evaluate the step expression
      by_cases heq : pos = step
      · have hstepEval : EvE Gen.prog ⟨lcF, m, ro⟩ dr64StepE
            (.int IntTy.i32 0) := by
          unfold dr64StepE
          have hc6 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 6))
              (.int IntTy.i32 pos) :=
            EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 6) hF6)
              (td_evalCast_i32_i32 pos hpos31)
          have hc4 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 4))
              (.int IntTy.i32 step) :=
            EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 4) hF4)
              (td_evalCast_i32_i32 step hpos_step31)
          have hsub : EvE Gen.prog ⟨lcF, m, ro⟩
              (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
                (.cast IntTy.i32 (.var 4)))
              (.int IntTy.i32 0) := by
            have h := EvE.bin hc6 hc4
              (bnEvalBin_sub_i32 pos step hpos31 hpos_step31 (by omega))
            simpa [heq] using h
          exact EvE.cast hsub (evalCast_i32_i32_u32 0 (by decide))
        let lcG := lcF.upd 6 (.int IntTy.i32 0)
        have hstepS : ExS Gen.prog ⟨lcF, m, ro⟩ dr64LoopStep .normal
            ⟨lcG, m, ro⟩ := ExS.set hstepEval
        have hG0 : lcG 0 = some (.ptr b o) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
        have hG1 : lcG 1 = some (.int IntTy.u64 d) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
        have hG2 : lcG 2 = some (.int IntTy.u64 q') := by simp [lcG, lcF, lcE, Locals.upd]
        have hG3 : lcG 3 = some (.int IntTy.u64 r') := by simp [lcG, lcF, Locals.upd]
        have hG6 : lcG 6 = some (.int IntTy.i32 0) := by simp [lcG, Locals.upd]
        have hcondF : EvE Gen.prog ⟨lcG, m, ro⟩ dr64Cond (boolVal false) := by
          have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcG, m, ro⟩) (i := 6) hG6)
            (EvE.const (.int IntTy.i32 0)) (bnEvalBin_gt_i32_zero 0 (by decide))
          simpa [dr64Cond] using hraw
        have hbodyBrk : ExS Gen.prog ⟨lcG, m, ro⟩ dr64LoopBody .brk ⟨lcG, m, ro⟩ := by
          unfold dr64LoopBody
          exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
            .normal ⟨lcG, m, ro⟩ := by
          rw [dr64_loop_eq]
          exact ExS.loop_next hbody (Or.inl rfl) hstepS
            (by
              rw [← dr64_loop_eq]
              exact ExS.loop_brk hbodyBrk)
        have hspec := bnDivRemVal_spec (num := bnVal ws) (den := d)
          (q := q') (rem := r') hd0 hqP_final.symm hr'_ltL
        obtain ⟨hqeq, hremeq, _⟩ := hspec
        exact ⟨lcG, hloop, hG0, hG1, q', r', hG2, hG3, hqeq, hremeq, hq'_lt54L⟩
      · -- pos < step: the signed subtraction underflows
        have hlt : pos < step := by omega
        have hnextval : 4294967296 + pos - step < 4294967296 := by omega
        have hnext_ge_half : 2147483648 ≤ 4294967296 + pos - step := by omega
        have hstepEval : EvE Gen.prog ⟨lcF, m, ro⟩ dr64StepE
            (.int IntTy.i32 (4294967296 + pos - step)) := by
          unfold dr64StepE
          have hc6 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 6))
              (.int IntTy.i32 pos) :=
            EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 6) hF6)
              (td_evalCast_i32_i32 pos hpos31)
          have hc4 : EvE Gen.prog ⟨lcF, m, ro⟩ (.cast IntTy.i32 (.var 4))
              (.int IntTy.i32 step) :=
            EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcF, m, ro⟩) (i := 4) hF4)
              (td_evalCast_i32_i32 step hpos_step31)
          have hsub : EvE Gen.prog ⟨lcF, m, ro⟩
              (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
                (.cast IntTy.i32 (.var 4)))
              (.int IntTy.i32 (4294967296 + pos - step)) :=
            EvE.bin hc6 hc4
              (evalBin_sub_i32_underflow pos step hpos31 hpos_step31 hlt)
          exact EvE.cast hsub
            (evalCast_i32_i32_u32 (4294967296 + pos - step) hnextval)
        let lcG := lcF.upd 6 (.int IntTy.i32 (4294967296 + pos - step))
        have hstepS : ExS Gen.prog ⟨lcF, m, ro⟩ dr64LoopStep .normal
            ⟨lcG, m, ro⟩ := ExS.set hstepEval
        have hG0 : lcG 0 = some (.ptr b o) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
        have hG1 : lcG 1 = some (.int IntTy.u64 d) := by simp [lcG, lcF, lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
        have hG2 : lcG 2 = some (.int IntTy.u64 q') := by simp [lcG, lcF, lcE, Locals.upd]
        have hG3 : lcG 3 = some (.int IntTy.u64 r') := by simp [lcG, lcF, Locals.upd]
        have hG6 : lcG 6 = some (.int IntTy.i32 (4294967296 + pos - step)) := by
          simp [lcG, Locals.upd]
        have hcondF : EvE Gen.prog ⟨lcG, m, ro⟩ dr64Cond (boolVal false) := by
          have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcG, m, ro⟩) (i := 6) hG6)
            (EvE.const (.int IntTy.i32 0))
            (evalBin_gt_i32_zero_neg (4294967296 + pos - step)
              hnext_ge_half hnextval)
          simpa [dr64Cond] using hraw
        have hbodyBrk : ExS Gen.prog ⟨lcG, m, ro⟩ dr64LoopBody .brk ⟨lcG, m, ro⟩ := by
          unfold dr64LoopBody
          exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
            .normal ⟨lcG, m, ro⟩ := by
          rw [dr64_loop_eq]
          exact ExS.loop_next hbody (Or.inl rfl) hstepS
            (by
              rw [← dr64_loop_eq]
              exact ExS.loop_brk hbodyBrk)
        have hspec := bnDivRemVal_spec (num := bnVal ws) (den := d)
          (q := q') (rem := r') hd0 hqP_final.symm hr'_ltL
        obtain ⟨hqeq, hremeq, _⟩ := hspec
        exact ⟨lcG, hloop, hG0, hG1, q', r', hG2, hG3, hqeq, hremeq, hq'_lt54L⟩

/-! ## Final block shape after storing the 64-bit remainder -/

def bnRemBlk1 (blk : Block) (o r : Nat) : Block :=
  splice blk o (encodeLE 4 (r % 2 ^ 32))

def bnRemBlk2 (blk : Block) (o r : Nat) (b : Bool) : Block :=
  if b then splice (bnRemBlk1 blk o r) (o + 4) (encodeLE 4 (r / 2 ^ 32))
  else bnRemBlk1 blk o r

def bnRemBlkF (blk : Block) (o r : Nat) (b : Bool) : Block :=
  splice (bnRemBlk2 blk o r b) (o + bnLenOff) (encodeLE 4 (bnRemLimbs r).length)

theorem bnRemBlk_lengths {blk : Block} {o : Nat} {ws : List Nat} {r : Nat} {b : Bool}
    (hf : BnFields blk o ws) :
    blk.length = (bnRemBlk1 blk o r).length ∧
    blk.length = (bnRemBlk2 blk o r b).length ∧
    blk.length = (bnRemBlkF blk o r b).length := by
  have hs := hf.1.1
  have hsz : o + bnStructSize ≤ blk.length := hs
  have hq0 : o + (encodeLE 4 (r % 2 ^ 32)).length ≤ blk.length := by
    have := encodeLE_length 4 (r % 2 ^ 32); simp only [bnStructSize] at hsz; omega
  have hlen1 : (bnRemBlk1 blk o r).length = blk.length := splice_length _ _ _ hq0
  have hq1 : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤ blk.length := by
    have := encodeLE_length 4 (r / 2 ^ 32); simp only [bnStructSize] at hsz; omega
  have hlen2 : (bnRemBlk2 blk o r b).length = blk.length := by
    unfold bnRemBlk2
    cases b
    · simp only [Bool.false_eq_true, if_false]; exact hlen1
    · simp only [if_true]
      have hq1' : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤
          (bnRemBlk1 blk o r).length := by rw [hlen1]; exact hq1
      rw [splice_length _ _ _ hq1', hlen1]
  have hqF : o + bnLenOff + (encodeLE 4 (bnRemLimbs r).length).length ≤ blk.length := by
    have := encodeLE_length 4 (bnRemLimbs r).length
    simp only [bnStructSize, bnLenOff] at hsz ⊢; omega
  have hqF' : o + bnLenOff + (encodeLE 4 (bnRemLimbs r).length).length ≤
      (bnRemBlk2 blk o r b).length := by rw [hlen2]; exact hqF
  have hlenF : (bnRemBlkF blk o r b).length = blk.length := by
    unfold bnRemBlkF
    rw [splice_length _ _ _ hqF', hlen2]
  exact ⟨hlen1.symm, hlen2.symm, hlenF.symm⟩

theorem bnRemFinalFields {blk : Block} {o : Nat} {ws : List Nat} {r d : Nat} {b : Bool}
    (hf : BnFields blk o ws) (hr63 : r < 2 ^ 63) (hrd : r < d)
    (hb : (bnRemLimbs r).length = 2 → b = true) :
    BnFields (bnRemBlkF blk o r b) o (bnRemLimbs r) := by
  have hsz : o + bnStructSize ≤ blk.length := hf.1.1
  have hq0 : o + (encodeLE 4 (r % 2 ^ 32)).length ≤ blk.length := by
    have := encodeLE_length 4 (r % 2 ^ 32); simp only [bnStructSize] at hsz; omega
  have hlen1 : (bnRemBlk1 blk o r).length = blk.length := splice_length _ _ _ hq0
  have hq1 : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤ blk.length := by
    have := encodeLE_length 4 (r / 2 ^ 32); simp only [bnStructSize] at hsz; omega
  have hlen2 : (bnRemBlk2 blk o r b).length = blk.length := by
    unfold bnRemBlk2
    cases b
    · simp only [Bool.false_eq_true, if_false]; exact hlen1
    · simp only [if_true]
      have hq1' : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤
          (bnRemBlk1 blk o r).length := by rw [hlen1]; exact hq1
      rw [splice_length _ _ _ hq1', hlen1]
  have hqF : o + bnLenOff + (encodeLE 4 (bnRemLimbs r).length).length ≤ blk.length := by
    have := encodeLE_length 4 (bnRemLimbs r).length
    simp only [bnStructSize, bnLenOff] at hsz ⊢; omega
  have hqF' : o + bnLenOff + (encodeLE 4 (bnRemLimbs r).length).length ≤
      (bnRemBlk2 blk o r b).length := by rw [hlen2]; exact hqF
  have hbound2_4 : o + bnLenOff + 4 ≤ (bnRemBlk2 blk o r b).length := by
    have := encodeLE_length 4 (bnRemLimbs r).length
    omega
  have hboundF : o + bnLenOff + (encodeLE 4 (bnRemLimbs r).length).length ≤
      (bnRemBlk2 blk o r b).length := hqF'
  -- limb 0 field after the first store and after the optional second store
  have hw0lt : r % 2 ^ 32 < 4294967296 := Nat.mod_lt r (by decide)
  have hfld0_base : Fld32 (bnRemBlk1 blk o r) o (r % 2 ^ 32) := by
    unfold bnRemBlk1
    have hle : o + 4 ≤ blk.length := by simp only [bnStructSize] at hsz; omega
    exact Fld32.splice_same (blk := blk) (o := o) (v := r % 2 ^ 32) hle hw0lt
  have hfld0_b2 : Fld32 (bnRemBlk2 blk o r b) o (r % 2 ^ 32) := by
    unfold bnRemBlk2
    cases b
    · simp only [Bool.false_eq_true, if_false]; exact hfld0_base
    · simp only [if_true]
      have hq1' : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤
          (bnRemBlk1 blk o r).length := by rw [hlen1]; exact hq1
      exact hfld0_base.splice_other hq1' (Or.inl (by omega))
  have hfld0 : Fld32 (bnRemBlkF blk o r b) o (r % 2 ^ 32) := by
    unfold bnRemBlkF
    exact hfld0_b2.splice_other hqF' (Or.inl (by simp only [bnLenOff]; omega))
  -- limb 1 field, present only in the `b = true` branch
  have hw1lt : r / 2 ^ 32 < 4294967296 := by
    have : r / 2 ^ 32 < 2 ^ 31 := by
      apply Nat.div_lt_of_lt_mul
      have h63 : (2 : Nat) ^ 63 = 2 ^ 32 * 2 ^ 31 := by rw [← Nat.pow_add]
      omega
    have h2 : (2 : Nat) ^ 31 < 4294967296 := by decide
    omega
  have hfld1_b2 : b = true → Fld32 (bnRemBlk2 blk o r b) (o + 4) (r / 2 ^ 32) := by
    intro hbT
    unfold bnRemBlk2
    rw [if_pos (by simp [hbT])]
    have hq1' : o + 4 + (encodeLE 4 (r / 2 ^ 32)).length ≤
        (bnRemBlk1 blk o r).length := by rw [hlen1]; exact hq1
    simpa using Fld32.splice_same (blk := bnRemBlk1 blk o r) (o := o + 4)
      (v := r / 2 ^ 32) hq1' hw1lt
  have hfld0R : ∀ {R : List Nat}, bnRemLimbs r = R →
      R.length = 0 ∨ R.length = 1 ∨ R.length = 2 → True := by
    intro R hR h; trivial
  have hflenR : Fld32 (bnRemBlkF blk o r b) (o + bnLenOff)
      (bnRemLimbs r).length := by
    unfold bnRemBlkF
    have hle := encodeLE_length 4 (bnRemLimbs r).length
    exact Fld32.splice_same (blk := bnRemBlk2 blk o r b) (o := o + bnLenOff)
      (v := (bnRemLimbs r).length) hbound2_4 (by
        have := bnRemLimbs_len_le r; omega)
  by_cases h0 : r = 0
  · have hR : bnRemLimbs r = [] := by simp [bnRemLimbs, h0]
    rw [hR]
    have hflen0 : Fld32 (bnRemBlkF blk o r b) (o + bnLenOff) 0 := by
      simpa [hR] using hflenR
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold bnRemBlkF
      rw [splice_length _ _ _ hqF', hlen2]; exact hsz
    · simp only [List.length_nil, bnCapLimbs]; omega
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · simpa using hflen0
  · by_cases hhi : r / 2 ^ 32 = 0
    · have hR : bnRemLimbs r = [r % 2 ^ 32] := by
        simp [bnRemLimbs, h0, hhi]
      rw [hR]
      have hflen1 : Fld32 (bnRemBlkF blk o r b) (o + bnLenOff) 1 := by
        simpa [hR] using hflenR
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · unfold bnRemBlkF
        rw [splice_length _ _ _ hqF', hlen2]; exact hsz
      · simp only [List.length_cons, List.length_nil, bnCapLimbs]; omega
      · intro i hi
        have hi0 : i = 0 := by simpa using hi
        subst i
        simpa using hw0lt
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst i
        simpa using hfld0
      · simpa using hflen1
    · have hR : bnRemLimbs r = [r % 2 ^ 32, r / 2 ^ 32] := by
        simp [bnRemLimbs, h0, hhi]
      rw [hR]
      have hlenR2 : (bnRemLimbs r).length = 2 := by simp [bnRemLimbs, h0, hhi]
      have hbT : b = true := hb hlenR2
      have hfld1_b2' := hfld1_b2 hbT
      have hfld1 : Fld32 (bnRemBlkF blk o r b) (o + 4) (r / 2 ^ 32) := by
        unfold bnRemBlkF
        exact hfld1_b2'.splice_other hqF' (Or.inl (by simp only [bnLenOff]; omega))
      have hflen2 : Fld32 (bnRemBlkF blk o r b) (o + bnLenOff) 2 := by
        simpa [hR] using hflenR
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · unfold bnRemBlkF
        rw [splice_length _ _ _ hqF', hlen2]; exact hsz
      · simp only [List.length_cons, List.length_nil, bnCapLimbs]; omega
      · intro i hi
        have hi2 : i < 2 := by simpa using hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · simpa using hw0lt
        · simpa using hw1lt
      · intro i hi
        have hi2 : i < 2 := by simpa using hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · simpa using hfld0
        · have hoff : o + 4 * 1 = o + 4 := by omega
          simpa [hoff] using hfld1
      · simpa using hflen2

theorem evBnBitlenU64Call {lc : Locals} {m : Mem} {ro : Bool} {j d : Nat}
    (hj : lc j = some (.int IntTy.u64 d))
    (hd : d < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.call Gen.fid_tg3json__bn_bitlen_u64 [.var j])
      (.int IntTy.i32 (u64BitLen d)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [.var j] [.int IntTy.u64 d] :=
    EvArgs.cons (EvE.var hj) EvArgs.nil
  have hfl : frameLocals Gen.tg3json__bn_bitlen_u64.params [.int IntTy.u64 d] 0 =
      some (.int IntTy.u64 d) := by
    simp [Gen.tg3json__bn_bitlen_u64, frameLocals]
  obtain ⟨lc', hbody, _, _⟩ :=
    tg3json__bn_bitlen_u64_correct (lc := frameLocals [0] [.int IntTy.u64 d])
      (m := m) (ro := true) (v := d) hfl hd
  exact EvE.call (f := Gen.fid_tg3json__bn_bitlen_u64) (args := [.var j])
    (vs := [.int IntTy.u64 d]) (fn := Gen.tg3json__bn_bitlen_u64)
    hargs rfl rfl hbody

theorem mem_upd_upd_same (m : Mem) (b : Nat) (x y : Block) :
    (m.upd b x).upd b y = m.upd b y := by
  funext z
  by_cases h : z = b <;> simp [Mem.upd, h]

theorem dr64_tail_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (d rem q : Nat)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 d))
    (h2 : lc 2 = some (.int IntTy.u64 q)) (h3 : lc 3 = some (.int IntTy.u64 rem))
    (hAt : BnAt m b o ws) (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (hremlt : rem < d) (hro : ro = false)
    (hqeq : q = bnVal ws / d) (hremeq : rem = bnVal ws % d) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ dr64Tail
        (.ret (some (.int IntTy.u64 q))) ⟨lc', m', ro⟩ ∧
      lc' = lc ∧
      (∃ q' , lc' 2 = some (.int IntTy.u64 q') ∧ q' = bnVal ws / d) ∧
      BnAt m' b o (bnRemLimbs rem) ∧
      bnVal (bnRemLimbs rem) = bnVal ws % d ∧
      MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hsz : o + bnStructSize ≤ blk.length := hf.1.1
  have hd64 : d < 18446744073709551616 := by
    have h2 : d < 2 ^ 64 := Nat.lt_of_lt_of_le hd63
      (Nat.pow_le_pow_right (by decide) (by decide))
    simpa using h2
  have hremlt64 : rem < 18446744073709551616 := by
    have h2 : rem < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : rem < d) (by
      have hd : d < 2 ^ 64 := Nat.lt_of_lt_of_le hd63
        (Nat.pow_le_pow_right (by decide) (by decide))
      exact Nat.le_of_lt hd)
    simpa using h2
  have hrem63 : rem < 2 ^ 63 := by omega
  let bs : Bool := decide (d / 2 ^ 32 ≠ 0)
  let blk1 : Block := bnRemBlk1 blk o rem
  let blk2 : Block := bnRemBlk2 blk o rem bs
  let blkF : Block := bnRemBlkF blk o rem bs
  let m1 : Mem := m.upd b blk1
  let m2 : Mem := m.upd b blk2
  let mF : Mem := m.upd b blkF
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  -- base pointer and limb-0 store
  have hbase0 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase (ro := ro) h0 hm hsz
  have hidx0 : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.i32 0))
      (.int IntTy.i32 0) := EvE.const _
  have haddr0raw : EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.field (.var 0) 0) (.const (.int IntTy.i32 0)) 4)
      (.ptr b (o + 4 * 0)) :=
    evIndexI32_4 hbase0 hidx0 (by decide) hm (by omega)
  have haddr0 : EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.field (.var 0) 0) (.const (.int IntTy.i32 0)) 4)
      (.ptr b o) := by simpa using haddr0raw
  have hval0 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u32 (.var 3))
      (.int IntTy.u32 (rem % 2 ^ 32)) := by
    have h := EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
      (td_evalCast_u32_u64 rem)
    simpa [hpow32] using h
  have hq0 : o + 4 ≤ blk.length := by simp only [bnStructSize] at hsz; omega
  have hstore0raw := exsStoreU32At (lc := lc) (m := m) (ro := ro)
    (addrE := (.index (.field (.var 0) 0) (.const (.int IntTy.i32 0)) 4))
    (valE := (.cast IntTy.u32 (.var 3))) haddr0 hval0 hro hm hq0
  have hstore0 : ExS Gen.prog ⟨lc, m, ro⟩ dr64StoreW0 .normal
      ⟨lc, m1, ro⟩ := by
    simpa [dr64StoreW0, m1, blk1, bnRemBlk1] using hstore0raw
  have hm1 : m1 b = some blk1 := by simp [m1, Mem.upd]
  have hlen1 : blk1.length = blk.length := by
    have := (bnRemBlk_lengths (blk := blk) (o := o) (ws := ws) (r := rem)
      (b := bs) hf).1
    exact this.symm
  -- optional limb-1 store
  have hcondVal : EvE Gen.prog ⟨lc, m1, ro⟩ dr64W1Cond
      (.int IntTy.u64 (d / 2 ^ 32)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m1, ro⟩) (i := 1) h1)
      (EvE.const (.int IntTy.i32 32))
      (td_evalBin_shr_u64 d 32 hd64 (by decide))
  have hiteEx : ExS Gen.prog ⟨lc, m1, ro⟩
      (.ite dr64W1Cond dr64StoreW1 .skip) .normal ⟨lc, m2, ro⟩ := by
    by_cases hdhi : d / 2 ^ 32 ≠ 0
    · have hbsT : bs = true := by simp [bs, hdhi]
      have htruth : truthy (.int IntTy.u64 (d / 2 ^ 32)) = .ok true := by
        simp [truthy, hdhi]
      have hsz1 : o + bnStructSize ≤ blk1.length := by rw [hlen1]; exact hsz
      have hbase1 : EvE Gen.prog ⟨lc, m1, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBase (ro := ro) h0 hm1 hsz1
      have hidx1 : EvE Gen.prog ⟨lc, m1, ro⟩ (.const (.int IntTy.i32 1))
          (.int IntTy.i32 1) := EvE.const _
      have haddr1raw : EvE Gen.prog ⟨lc, m1, ro⟩
          (.index (.field (.var 0) 0) (.const (.int IntTy.i32 1)) 4)
          (.ptr b (o + 4 * 1)) :=
        evIndexI32_4 hbase1 hidx1 (by decide) hm1 (by rw [hlen1]; omega)
      have haddr1 : EvE Gen.prog ⟨lc, m1, ro⟩
          (.index (.field (.var 0) 0) (.const (.int IntTy.i32 1)) 4)
          (.ptr b (o + 4)) := by
        have h46 : o + 4 * 1 = o + 4 := by omega
        simpa [h46] using haddr1raw
      have hval1 : EvE Gen.prog ⟨lc, m1, ro⟩
          (.cast IntTy.u32 (.bin .shr (some IntTy.u64) (.var 3)
            (.const (.int IntTy.i32 32))))
          (.int IntTy.u32 (rem / 2 ^ 32)) := by
        have hshr : EvE Gen.prog ⟨lc, m1, ro⟩
            (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
            (.int IntTy.u64 (rem / 2 ^ 32)) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m1, ro⟩) (i := 3) h3)
            (EvE.const (.int IntTy.i32 32))
            (td_evalBin_shr_u64 rem 32 hremlt64 (by decide))
        have h := EvE.cast hshr (td_evalCast_u32_u64 (rem / 2 ^ 32))
        have hdivlt : (rem / 2 ^ 32) % 4294967296 = rem / 2 ^ 32 := by
          apply Nat.mod_eq_of_lt
          have hdiv32 : rem / 2 ^ 32 < 2 ^ 32 := by
            apply Nat.div_lt_of_lt_mul
            have hpow64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by
              rw [← Nat.pow_add]
            rw [hpow64]
            exact Nat.lt_of_lt_of_le hrem63
              (Nat.pow_le_pow_right (by decide) (by decide))
          simpa [hpow32] using hdiv32
        simpa [hdivlt] using h
      have hq1 : o + 4 + 4 ≤ blk1.length := by rw [hlen1]; simp only [bnStructSize] at hsz; omega
      have hstore1raw := exsStoreU32At (lc := lc) (m := m1) (ro := ro)
        (addrE := (.index (.field (.var 0) 0) (.const (.int IntTy.i32 1)) 4))
        (valE := (.cast IntTy.u32 (.bin .shr (some IntTy.u64) (.var 3)
          (.const (.int IntTy.i32 32)))))
        haddr1 hval1 hro hm1 hq1
      have hstore1 : ExS Gen.prog ⟨lc, m1, ro⟩ dr64StoreW1 .normal
          ⟨lc, m2, ro⟩ := by
        have hupd : m1.upd b (splice blk1 (o + 4) (encodeLE 4 (rem / 2 ^ 32))) =
            m2 := by
          simp [m1, m2, blk1, blk2, bnRemBlk2, bs, hbsT, mem_upd_upd_same]
        simpa [dr64StoreW1, hupd] using hstore1raw
      apply ExS.ite (c := dr64W1Cond) (a := dr64StoreW1) (b := .skip)
        (vc := .int IntTy.u64 (d / 2 ^ 32)) (bc := true) hcondVal htruth
      simpa using hstore1
    · have hdhi0 : d / 2 ^ 32 = 0 := by omega
      have hbsF : bs = false := by simp [bs, hdhi0]
      have htruthF : truthy (.int IntTy.u64 (d / 2 ^ 32)) = .ok false := by
        simp [truthy, hdhi0]
      have hm12 : m1 = m2 := by simp [m1, m2, blk1, blk2, bnRemBlk2, bs, hbsF]
      have hskip : ExS Gen.prog ⟨lc, m1, ro⟩ .skip .normal ⟨lc, m1, ro⟩ := ExS.skip
      apply ExS.ite (c := dr64W1Cond) (a := dr64StoreW1) (b := .skip)
        (vc := .int IntTy.u64 (d / 2 ^ 32)) (bc := false) hcondVal htruthF
      simpa [hm12] using hskip
  -- evaluate `dr64LenExpr`
  have hzeroU64 : EvE Gen.prog ⟨lc, m2, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const (.int IntTy.i32 0)) (td_evalCast_u64_i32 0 (by decide))
  have heq0 : EvE Gen.prog ⟨lc, m2, ro⟩
      (.bin .eq (some IntTy.u64) (.var 3)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (rem = 0)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m2, ro⟩) (i := 3) h3)
      hzeroU64 (evalBin_eq_u64_lit rem 0 hremlt64 (by decide))
  have hshr32 : EvE Gen.prog ⟨lc, m2, ro⟩
      (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
      (.int IntTy.u64 (rem / 2 ^ 32)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m2, ro⟩) (i := 3) h3)
      (EvE.const (.int IntTy.i32 32))
      (td_evalBin_shr_u64 rem 32 hremlt64 (by decide))
  have hdivlt64 : rem / 2 ^ 32 < 18446744073709551616 := by
    have : rem / 2 ^ 32 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self rem (2 ^ 32)) (by simpa using hremlt64)
    simpa using this
  have hne0 : EvE Gen.prog ⟨lc, m2, ro⟩
      (.bin .ne (some IntTy.u64)
        (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (decide (rem / 2 ^ 32 ≠ 0))) :=
    EvE.bin hshr32 hzeroU64 (bnEvalBin_ne_u64 (rem / 2 ^ 32) 0 hdivlt64 (by decide))
  have hInner : EvE Gen.prog ⟨lc, m2, ro⟩
      (.cond (.bin .ne (some IntTy.u64)
          (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (if 4294967296 ≤ rem then 2 else 1)) := by
    by_cases hhi : rem / 2 ^ 32 = 0
    · have hlt : rem < 4294967296 := (nat_div_pow32_eq_zero_iff rem).mp hhi
      have hF : EvE Gen.prog ⟨lc, m2, ro⟩
          (.bin .ne (some IntTy.u64)
            (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (boolVal false) := by
        have hprop : ¬ (rem / 2 ^ 32 ≠ 0) := by simp [hhi]
        have hdec : decide (rem / 2 ^ 32 ≠ 0) = false := decide_eq_false hprop
        have htmp := hne0
        rw [hdec] at htmp
        exact htmp
      have hc1 : EvE Gen.prog ⟨lc, m2, ro⟩ (.const (.int IntTy.i32 1))
          (.int IntTy.i32 1) := EvE.const _
      have h := EvE.cond (c := _) (a := .const (.int IntTy.i32 2))
        (b := .const (.int IntTy.i32 1)) (vc := boolVal false) (bc := false)
        hF (truthy_boolVal false) (by simpa using hc1)
      have hnot : ¬ (4294967296 ≤ rem) := by omega
      simpa [hnot] using h
    · have hle : 4294967296 ≤ rem := by
        have hlt : ¬ rem < 4294967296 := by
          intro hlt; exact hhi ((nat_div_pow32_eq_zero_iff rem).mpr hlt)
        omega
      have hT : EvE Gen.prog ⟨lc, m2, ro⟩
          (.bin .ne (some IntTy.u64)
            (.bin .shr (some IntTy.u64) (.var 3) (.const (.int IntTy.i32 32)))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (boolVal true) := by
        have hdec : decide (rem / 2 ^ 32 ≠ 0) = true := decide_eq_true hhi
        have htmp := hne0
        rw [hdec] at htmp
        exact htmp
      have hc2 : EvE Gen.prog ⟨lc, m2, ro⟩ (.const (.int IntTy.i32 2))
          (.int IntTy.i32 2) := EvE.const _
      have h := EvE.cond (c := _) (a := .const (.int IntTy.i32 2))
        (b := .const (.int IntTy.i32 1)) (vc := boolVal true) (bc := true)
        hT (truthy_boolVal true) (by simpa using hc2)
      simpa [hle] using h
  have hLenE : EvE Gen.prog ⟨lc, m2, ro⟩ dr64LenExpr
      (.int IntTy.i32 (bnRemLimbs rem).length) := by
    by_cases hrem0 : rem = 0
    · have hT : EvE Gen.prog ⟨lc, m2, ro⟩
          (.bin .eq (some IntTy.u64) (.var 3)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) := by
        simpa [hrem0] using heq0
      have hc0 : EvE Gen.prog ⟨lc, m2, ro⟩ (.const (.int IntTy.i32 0))
          (.int IntTy.i32 0) := EvE.const _
      have hlen0 : (bnRemLimbs rem).length = 0 := by simp [bnRemLimbs, hrem0]
      have h0e : EvE Gen.prog ⟨lc, m2, ro⟩
          (.cond (.bin .eq (some IntTy.u64) (.var 3)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.const (.int IntTy.i32 0)) dr64InnerExpr)
          (.int IntTy.i32 (bnRemLimbs rem).length) := by
        refine EvE.cond (c := (.bin .eq (some IntTy.u64) (.var 3)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
          (a := (.const (.int IntTy.i32 0))) (b := dr64InnerExpr)
          (vc := boolVal true) (bc := true) hT (truthy_boolVal true) ?_
        simpa [hlen0] using hc0
      simpa [dr64LenExpr, dr64InnerExpr] using h0e
    · have hF : EvE Gen.prog ⟨lc, m2, ro⟩
          (.bin .eq (some IntTy.u64) (.var 3)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) := by
        have hdec : decide (rem = 0) = false := decide_eq_false hrem0
        have heq0' := heq0
        rw [hdec] at heq0'
        exact heq0'
      have hlenEq : (bnRemLimbs rem).length =
          (if 4294967296 ≤ rem then 2 else 1) := by
        rw [bnRemLimbs_len_eq, if_neg hrem0]
      have hInner' : EvE Gen.prog ⟨lc, m2, ro⟩ dr64InnerExpr
          (.int IntTy.i32 (bnRemLimbs rem).length) := by
        simpa [dr64InnerExpr, hlenEq] using hInner
      have h0e : EvE Gen.prog ⟨lc, m2, ro⟩
          (.cond (.bin .eq (some IntTy.u64) (.var 3)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.const (.int IntTy.i32 0)) dr64InnerExpr)
          (.int IntTy.i32 (bnRemLimbs rem).length) := by
        refine EvE.cond (c := (.bin .eq (some IntTy.u64) (.var 3)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
          (a := (.const (.int IntTy.i32 0))) (b := dr64InnerExpr)
          (vc := boolVal false) (bc := false) hF (truthy_boolVal false) ?_
        simpa using hInner'
      simpa [dr64LenExpr, dr64InnerExpr] using h0e
  -- store the length field
  have hlen2 : blk2.length = blk.length := by
    have := (bnRemBlk_lengths (blk := blk) (o := o) (ws := ws) (r := rem)
      (b := bs) hf).2.1
    exact this.symm
  have hm2 : m2 b = some blk2 := by simp [m2, Mem.upd]
  have hbaseLen : EvE Gen.prog ⟨lc, m2, ro⟩ (.field (.var 0) 736)
      (.ptr b (o + 736)) :=
    evFieldPtr lc m2 ro 0 b o blk2 h0 hm2 736 (by rw [hlen2]; simp only [bnStructSize] at hsz; omega)
  have hqLen : o + 736 + 4 ≤ blk2.length := by
    rw [hlen2]; simp only [bnStructSize] at hsz; omega
  have hstoreLenRaw := exsStoreI32At (lc := lc) (m := m2) (ro := ro)
    (addrE := (.field (.var 0) 736)) (valE := dr64LenExpr)
    hbaseLen hLenE hro hm2 hqLen
  have hmF_eq : m2.upd b (splice blk2 (o + 736)
      (encodeLE 4 (bnRemLimbs rem).length)) = mF := by
    have hblkEq : splice blk2 (o + 736) (encodeLE 4 (bnRemLimbs rem).length) = blkF := by
      simp [blkF, blk2, bnRemBlkF, bnLenOff]
    rw [hblkEq]
    simp [m2, mF, mem_upd_upd_same]
  have hstoreLen : ExS Gen.prog ⟨lc, m2, ro⟩
      (.store (.int IntTy.i32) (.field (.var 0) 736) dr64LenExpr) .normal
      ⟨lc, mF, ro⟩ := by
    have h := hstoreLenRaw
    -- rewrite address offset 736 = o+736? hstoreLenRaw used 736 and ptr b (o+736)
    simpa [hmF_eq] using h
  have hret : ExS Gen.prog ⟨lc, mF, ro⟩ (.ret (some (.var 2)))
      (.ret (some (.int IntTy.u64 q))) ⟨lc, mF, ro⟩ :=
    ExS.ret (EvE.var (p := Gen.prog) (s := ⟨lc, mF, ro⟩) (i := 2) h2)
  have htail : ExS Gen.prog ⟨lc, m, ro⟩ dr64Tail
      (.ret (some (.int IntTy.u64 q))) ⟨lc, mF, ro⟩ := by
    unfold dr64Tail
    exact ExS.seq hstore0 (ExS.seq hiteEx (ExS.seq hstoreLen hret))
  -- assemble the postcondition
  have hmF : mF b = some blkF := by simp [mF, Mem.upd]
  have hbcond : (bnRemLimbs rem).length = 2 → bs = true := by
    intro hlen2r
    have hrem0 : rem ≠ 0 := by
      intro h0r; simp [bnRemLimbs, h0r] at hlen2r
    have hhi : rem / 2 ^ 32 ≠ 0 := by
      intro hh; simp [bnRemLimbs, hrem0, hh] at hlen2r
    have hge : 2 ^ 32 ≤ rem := by
      have hqpos : 0 < rem / 2 ^ 32 := Nat.pos_of_ne_zero hhi
      have hle : 2 ^ 32 ≤ 2 ^ 32 * (rem / 2 ^ 32) := by
        have h := Nat.mul_le_mul_left (2 ^ 32) hqpos
        simpa using h
      have hdecomp := Nat.div_add_mod rem (2 ^ 32)
      omega
    have hdhi : d / 2 ^ 32 ≠ 0 := by
      have hdgt : 2 ^ 32 < d := by omega
      have hpos : 0 < d / 2 ^ 32 := Nat.div_pos (by omega) (by decide)
      omega
    simp [bs, hdhi]
  have hfF : BnFields blkF o (bnRemLimbs rem) :=
    bnRemFinalFields (blk := blk) (o := o) (ws := ws) (r := rem) (d := d)
      (b := bs) hf hrem63 hremlt hbcond
  have hAtF : BnAt mF b o (bnRemLimbs rem) :=
    BnAt.mk' hmF hfF (bnRemLimbs_canon rem)
  have hmemEq : mF = m.upd b blkF := rfl
  have hfr0 : MemFrame m m1 b o := by
    have hq0len : o + (encodeLE 4 (rem % 2 ^ 32)).length ≤ blk.length := by
      have := encodeLE_length 4 (rem % 2 ^ 32); omega
    have h := MemFrame.upd_splice_self (m := m) (b := b) (o := o) (q := o)
      (blk := blk) (bs := encodeLE 4 (rem % 2 ^ 32)) hm (by omega)
      (by have := encodeLE_length 4 (rem % 2 ^ 32); simp only [bnStructSize]; omega) hq0len
    simpa [m1, blk1, bnRemBlk1] using h
  have hfr2 : MemFrame m m2 b o := by
    by_cases hdhi : d / 2 ^ 32 ≠ 0
    · have hbsT : bs = true := by simp [bs, hdhi]
      have hq1len : o + 4 + (encodeLE 4 (rem / 2 ^ 32)).length ≤ blk1.length := by
        have := encodeLE_length 4 (rem / 2 ^ 32)
        rw [hlen1]; simp only [bnStructSize] at hsz; omega
      have h := hfr0.upd_splice (m' := m1) (blk' := blk1)
        (b := b) (o := o) (q := o + 4) (bs := encodeLE 4 (rem / 2 ^ 32))
        (by omega) (by have := encodeLE_length 4 (rem / 2 ^ 32); simp only [bnStructSize]; omega) hm1 hq1len
      have hq1' : o + 4 + (encodeLE 4 (rem / 2 ^ 32)).length ≤
          (bnRemBlk1 blk o rem).length := by
        simpa [blk1] using hq1len
      -- `m1.upd b ...` is `m2`
      have hm2eq : m1.upd b (splice blk1 (o + 4) (encodeLE 4 (rem / 2 ^ 32))) = m2 := by
        simp [m1, m2, blk1, blk2, bnRemBlk2, bs, hbsT, mem_upd_upd_same]
      rw [← hm2eq]
      exact h
    · have hdhi0 : d / 2 ^ 32 = 0 := by omega
      have hbsF : bs = false := by simp [bs, hdhi0]
      have hm12 : m1 = m2 := by simp [m1, m2, blk1, blk2, bnRemBlk2, bs, hbsF]
      rw [← hm12]
      exact hfr0
  have hfrF : MemFrame m mF b o := by
    have hqFlen : o + 736 + (encodeLE 4 (bnRemLimbs rem).length).length ≤ blk2.length := by
      have := encodeLE_length 4 (bnRemLimbs rem).length
      rw [hlen2]; simp only [bnStructSize] at hsz; omega
    have h := hfr2.upd_splice (m' := m2) (blk' := blk2)
      (b := b) (o := o) (q := o + 736) (bs := encodeLE 4 (bnRemLimbs rem).length)
      (by omega) (by have := encodeLE_length 4 (bnRemLimbs rem).length; simp only [bnStructSize, bnLenOff]; omega) hm2 hqFlen
    have hblkEq : splice blk2 (o + 736) (encodeLE 4 (bnRemLimbs rem).length) = blkF := by
      simp [blkF, blk2, bnRemBlkF, bnLenOff]
    have hm2eq : m2.upd b (splice blk2 (o + 736)
        (encodeLE 4 (bnRemLimbs rem).length)) = mF := by
      rw [hblkEq]
      simp [m2, mF, mem_upd_upd_same]
    simpa [hm2eq] using h
  have hval := bnRemLimbs_val rem
  -- final packaging
  refine ⟨lc, mF, ?_, rfl, ⟨q, h2, hqeq⟩, hAtF, ?_, hfrF⟩
  · exact htail
  · rw [hval, hremeq]

theorem bnBitLen_le_cap_local {ws : List Nat}
    (hlen : ws.length ≤ bnCapLimbs)
    (hwords : ∀ w ∈ ws, w < 4294967296) :
    bnBitLen ws ≤ 5888 := by
  unfold bnBitLen
  cases h : ws.getLast? with
  | none => simp
  | some w =>
    simp only
    have hw : w < 4294967296 := hwords w (List.mem_of_getLast? h)
    have hw32 := wordBitLen_le_32 hw
    have hne : ws ≠ [] := by intro hnil; rw [hnil] at h; simp at h
    have hlenpos : 1 ≤ ws.length := List.length_pos_iff.mpr hne
    have hlen184 : ws.length ≤ 184 := by simpa [bnCapLimbs] using hlen
    omega

theorem tg3json__bn_div_rem64_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (d : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u64 d))
    (hAt : BnAt m b o ws)
    (hd0 : 0 < d) (hd63 : d < 2 ^ 63)
    (hq : bnVal ws / d < 2 ^ 54)
    (hro : ro = false) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem64.body
        (.ret (some (.int IntTy.u64 (bnVal ws / d)))) ⟨lc', m', ro⟩ ∧
      BnAt m' b o (bnRemLimbs (bnVal ws % d)) ∧
      bnVal (bnRemLimbs (bnVal ws % d)) = bnVal ws % d ∧
      MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hAt' : BnAt m b o ws := ⟨blk, hm, hf, hcanon⟩
  have hw : ∀ w ∈ ws, w < 4294967296 := by
    intro w hwmem
    obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hwmem
    rw [← hwi]
    exact hf.1.2.2.1 i hi
  have hlen_cap : ws.length ≤ bnCapLimbs := hf.1.2.1
  have hbitcap : bnBitLen ws ≤ 5888 := bnBitLen_le_cap_local hlen_cap hw
  have hnbits31 : bnBitLen ws < 2147483648 := by omega
  have hd64 : d < 18446744073709551616 := by
    have h2 : d < 2 ^ 64 := Nat.lt_of_lt_of_le hd63
      (Nat.pow_le_pow_right (by decide) (by decide))
    simpa using h2
  have hbl_le64 := u64BitLen_le_64 hd64
  have hbl31 : u64BitLen d < 2147483648 := by omega
  -- initial q = 0, rem = 0
  let lcA := lc.upd 2 (.int IntTy.u64 0)
  have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lcA, m, ro⟩ := by
    apply ExS.set
    exact EvE.cast (EvE.const (.int IntTy.i32 0)) (td_evalCast_u64_i32 0 (by decide))
  have hA0 : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have hA1 : lcA 1 = some (.int IntTy.u64 d) := by simp [lcA, Locals.upd, h1]
  have hA2 : lcA 2 = some (.int IntTy.u64 0) := by simp [lcA, Locals.upd]
  let lcB := lcA.upd 3 (.int IntTy.u64 0)
  have hset3 : ExS Gen.prog ⟨lcA, m, ro⟩
      (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lcB, m, ro⟩ := by
    apply ExS.set
    exact EvE.cast (EvE.const (.int IntTy.i32 0)) (td_evalCast_u64_i32 0 (by decide))
  have hB0 : lcB 0 = some (.ptr b o) := by simp [lcB, lcA, Locals.upd, h0]
  have hB1 : lcB 1 = some (.int IntTy.u64 d) := by simp [lcB, lcA, Locals.upd, h1]
  have hB2 : lcB 2 = some (.int IntTy.u64 0) := by simp [lcB, lcA, Locals.upd]
  have hB3 : lcB 3 = some (.int IntTy.u64 0) := by simp [lcB, Locals.upd]
  -- step = clamp(64 - bitlen_u64 d)
  have hcall92 : EvE Gen.prog ⟨lcB, m, ro⟩
      (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 1])
      (.int IntTy.i32 (u64BitLen d)) :=
    evBnBitlenU64Call (lc := lcB) (m := m) (ro := ro) (j := 1) (d := d) hB1 hd64
  have hstep0E : EvE Gen.prog ⟨lcB, m, ro⟩
      (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 64))
        (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 1]))
      (.int IntTy.i32 (64 - u64BitLen d)) :=
    EvE.bin (EvE.const (.int IntTy.i32 64)) hcall92
      (bnEvalBin_sub_i32 64 (u64BitLen d) (by decide) hbl31 (by omega))
  let step0 := 64 - u64BitLen d
  let lcC := lcB.upd 4 (.int IntTy.i32 step0)
  have hset4a : ExS Gen.prog ⟨lcB, m, ro⟩
      (.set 4 (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 64))
        (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 1]))) .normal
      ⟨lcC, m, ro⟩ := ExS.set hstep0E
  have hC0 : lcC 0 = some (.ptr b o) := by simp [lcC, lcB, lcA, Locals.upd, h0]
  have hC1 : lcC 1 = some (.int IntTy.u64 d) := by simp [lcC, lcB, lcA, Locals.upd, h1]
  have hC2 : lcC 2 = some (.int IntTy.u64 0) := by simp [lcC, lcB, lcA, Locals.upd]
  have hC3 : lcC 3 = some (.int IntTy.u64 0) := by simp [lcC, lcB, Locals.upd]
  have hC4 : lcC 4 = some (.int IntTy.i32 step0) := by simp [lcC, Locals.upd]
  have hstep0lt31 : step0 < 2147483648 := by omega
  -- nbits = bn_bitlen(num)
  have hcall87 : EvE Gen.prog ⟨lcC, m, ro⟩
      (.call Gen.fid_tg3json__bn_bitlen [.var 0])
      (.int IntTy.i32 (bnBitLen ws)) :=
    evBnBitlenCall (lc := lcC) (m := m) (ro := ro) (j := 0) (b := b) (o := o)
      (ws := ws) hC0 hAt'
  let lcD := lcC.upd 5 (.int IntTy.i32 (bnBitLen ws))
  have hset5 : ExS Gen.prog ⟨lcC, m, ro⟩
      (.set 5 (.call Gen.fid_tg3json__bn_bitlen [.var 0])) .normal
      ⟨lcD, m, ro⟩ := ExS.set hcall87
  have hD0 : lcD 0 = some (.ptr b o) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h0]
  have hD1 : lcD 1 = some (.int IntTy.u64 d) := by simp [lcD, lcC, lcB, lcA, Locals.upd, h1]
  have hD2 : lcD 2 = some (.int IntTy.u64 0) := by simp [lcD, lcC, lcB, lcA, Locals.upd]
  have hD3 : lcD 3 = some (.int IntTy.u64 0) := by simp [lcD, lcC, lcB, Locals.upd]
  have hD4 : lcD 4 = some (.int IntTy.i32 step0) := by simp [lcD, lcC, Locals.upd]
  have hD5 : lcD 5 = some (.int IntTy.i32 (bnBitLen ws)) := by simp [lcD, Locals.upd]
  let step1 := if step0 > 32 then 32 else step0
  have hstep1_eq : step1 = dr64StepOf d := by
    rfl
  have hstep1_ge1 : 1 ≤ step1 := by
    have hb63 := td_u64BitLen_le_63 hd0 hd63
    dsimp [step1, step0]
    by_cases hgt : 64 - u64BitLen d > 32
    · rw [if_pos hgt]; omega
    · rw [if_neg hgt]; omega
  -- first clamp `if (step > 32) step = 32;`
  have hgtCond : EvE Gen.prog ⟨lcD, m, ro⟩
      (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 32)))
      (boolVal (step0 > 32)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcD, m, ro⟩) (i := 4) hD4)
      (EvE.const (.int IntTy.i32 32))
      (td_evalBin_gt_i32 step0 32 hstep0lt31 (by decide))
  let lcE := lcD.upd 4 (.int IntTy.i32 step1)
  have hif1 : ExS Gen.prog ⟨lcD, m, ro⟩
      (.ite (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 32)))
        (.set 4 (.const (.int IntTy.i32 32))) .skip) .normal
      ⟨lcE, m, ro⟩ := by
    by_cases hgt : step0 > 32
    · have hT : EvE Gen.prog ⟨lcD, m, ro⟩
          (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 32)))
          (boolVal true) := by simpa [hgt] using hgtCond
      have hE32 : EvE Gen.prog ⟨lcD, m, ro⟩ (.const (.int IntTy.i32 32))
          (.int IntTy.i32 32) := EvE.const _
      have hset32 : ExS Gen.prog ⟨lcD, m, ro⟩
          (.set 4 (.const (.int IntTy.i32 32))) .normal
          ⟨lcD.upd 4 (.int IntTy.i32 32), m, ro⟩ := ExS.set hE32
      have hlcE : lcD.upd 4 (.int IntTy.i32 32) = lcE := by
        simp [lcE, step1, hgt]
      apply ExS.ite (c := _) (a := _) (b := .skip) (vc := boolVal true) (bc := true)
        hT (truthy_boolVal true)
      simpa [hlcE] using hset32
    · have hF : EvE Gen.prog ⟨lcD, m, ro⟩
          (.bin .gt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 32)))
          (boolVal false) := by simpa [hgt] using hgtCond
      have hlcE : lcE = lcD := by
        funext j
        by_cases hj : j = 4
        · subst j
          simp [lcE, step1, hgt, Locals.upd, hD4]
        · simp [lcE, Locals.upd, hj]
      have hskip : ExS Gen.prog ⟨lcD, m, ro⟩ .skip .normal ⟨lcD, m, ro⟩ := ExS.skip
      apply ExS.ite (c := _) (a := _) (b := .skip) (vc := boolVal false) (bc := false)
        hF (truthy_boolVal false)
      simpa [hlcE] using hskip
  have hE0 : lcE 0 = some (.ptr b o) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
  have hE1 : lcE 1 = some (.int IntTy.u64 d) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
  have hE2 : lcE 2 = some (.int IntTy.u64 0) := by simp [lcE, lcD, lcC, lcB, lcA, Locals.upd]
  have hE3 : lcE 3 = some (.int IntTy.u64 0) := by simp [lcE, lcD, lcC, lcB, Locals.upd]
  have hE4 : lcE 4 = some (.int IntTy.i32 (dr64StepOf d)) := by
    simp [lcE, lcD, Locals.upd, hstep1_eq]
  have hE5 : lcE 5 = some (.int IntTy.i32 (bnBitLen ws)) := by
    simp [lcE, lcD, Locals.upd]
  have hstep1_lt31 : step1 < 2147483648 := by
    dsimp [step1]; split <;> omega
  -- second clamp is always skipped
  have hltCond : EvE Gen.prog ⟨lcE, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1)))
      (boolVal false) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 4) hE4)
      (EvE.const (.int IntTy.i32 1))
      (td_evalBin_lt_i32 (dr64StepOf d) 1 (by omega) (by decide))
    have hnot : ¬ (dr64StepOf d < 1) := by
      have : 1 ≤ dr64StepOf d := by simpa [hstep1_eq] using hstep1_ge1
      omega
    simpa [hnot] using hraw
  have hif2 : ExS Gen.prog ⟨lcE, m, ro⟩
      (.ite (.bin .lt (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 1)))
        (.set 4 (.const (.int IntTy.i32 1))) .skip) .normal
      ⟨lcE, m, ro⟩ := by
    apply ExS.ite (c := _) (a := _) (b := .skip) (vc := boolVal false) (bc := false)
      hltCond (truthy_boolVal false)
    exact ExS.skip
  -- pos = nbits
  let lcG := lcE.upd 6 (.int IntTy.i32 (bnBitLen ws))
  have hset6 : ExS Gen.prog ⟨lcE, m, ro⟩ (.set 6 (.var 5)) .normal
      ⟨lcG, m, ro⟩ :=
    ExS.set (EvE.var (p := Gen.prog) (s := ⟨lcE, m, ro⟩) (i := 5) hE5)
  have hG0 : lcG 0 = some (.ptr b o) := by simp [lcG, lcE, lcD, lcC, lcB, lcA, Locals.upd, h0]
  have hG1 : lcG 1 = some (.int IntTy.u64 d) := by simp [lcG, lcE, lcD, lcC, lcB, lcA, Locals.upd, h1]
  have hG2 : lcG 2 = some (.int IntTy.u64 0) := by simp [lcG, lcE, lcD, lcC, lcB, lcA, Locals.upd]
  have hG3 : lcG 3 = some (.int IntTy.u64 0) := by simp [lcG, lcE, lcD, lcC, lcB, Locals.upd]
  have hG4 : lcG 4 = some (.int IntTy.i32 (dr64StepOf d)) := by
    simp [lcG, lcE, lcD, Locals.upd, hstep1_eq]
  have hG6 : lcG 6 = some (.int IntTy.i32 (bnBitLen ws)) := by simp [lcG, Locals.upd]
  -- run the loop and tail in the two cases nbits = 0 and nbits > 0
  have hLoopTail : ∃ lcL lcT mT,
      ExS Gen.prog ⟨lcG, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
        .normal ⟨lcL, m, ro⟩ ∧
      ExS Gen.prog ⟨lcL, m, ro⟩ dr64Tail
        (.ret (some (.int IntTy.u64 (bnVal ws / d)))) ⟨lcT, mT, ro⟩ ∧
      BnAt mT b o (bnRemLimbs (bnVal ws % d)) ∧
      bnVal (bnRemLimbs (bnVal ws % d)) = bnVal ws % d ∧
      MemFrame m mT b o := by
    by_cases hnbits0 : bnBitLen ws = 0
    · have hN0 : bnVal ws = 0 := by
        have hlt := bnVal_lt_pow_bitlen hw
        rw [hnbits0] at hlt
        simp at hlt
        omega
      have hcondF : EvE Gen.prog ⟨lcG, m, ro⟩ dr64Cond (boolVal false) := by
        have h6zero : lcG 6 = some (.int IntTy.i32 0) := by simpa [hnbits0] using hG6
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcG, m, ro⟩) (i := 6) h6zero)
          (EvE.const (.int IntTy.i32 0)) (bnEvalBin_gt_i32_zero 0 (by decide))
        simpa [dr64Cond] using hraw
      have hbodyBrk : ExS Gen.prog ⟨lcG, m, ro⟩ dr64LoopBody .brk ⟨lcG, m, ro⟩ := by
        unfold dr64LoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop0 : ExS Gen.prog ⟨lcG, m, ro⟩ Gen.tg3json__bn_div_rem64_loop0
          .normal ⟨lcG, m, ro⟩ := by
        rw [dr64_loop_eq]
        exact ExS.loop_brk hbodyBrk
      have hqne : bnVal ws / d = 0 := by simp [hN0]
      have hrne : bnVal ws % d = 0 := by simp [hN0]
      have h2q : lcG 2 = some (.int IntTy.u64 (bnVal ws / d)) := by
        simpa [hqne] using hG2
      have hremeq : (0 : Nat) = bnVal ws % d := by simp [hN0]
      obtain ⟨lcT, mT, htail, hlceq, hqres, hAtT, hvalT, hfrT⟩ :=
        dr64_tail_correct (lc := lcG) (m := m) (ro := ro) (b := b) (o := o)
          (ws := ws) (d := d) (rem := 0) (q := bnVal ws / d)
          hG0 hG1 h2q hG3 hAt' hd0 hd63 hd0 hro rfl hremeq
      have htail' : ExS Gen.prog ⟨lcG, m, ro⟩ dr64Tail
          (.ret (some (.int IntTy.u64 (bnVal ws / d)))) ⟨lcT, mT, ro⟩ := by
        simpa [hlceq] using htail
      have hAtT' : BnAt mT b o (bnRemLimbs (bnVal ws % d)) := by
        rw [hrne]
        exact hAtT
      have hvalT' : bnVal (bnRemLimbs (bnVal ws % d)) = bnVal ws % d := by
        simpa [hrne] using hvalT
      exact ⟨lcG, lcT, mT, hloop0, htail', hAtT', hvalT', hfrT⟩
    · have hpos : 0 < bnBitLen ws := Nat.pos_of_ne_zero hnbits0
      have hP0 : (0 : Nat) * d + 0 = bnVal ws / 2 ^ (bnBitLen ws) := by
        have hlt := bnVal_lt_pow_bitlen hw
        rw [Nat.div_eq_of_lt hlt]
        simp
      obtain ⟨lcL, hloop, hL0, hL1, qf, rf, hL2, hL3, hqEq, hrEq, hqLt⟩ :=
        dr64_loop_correct (m := m) (b := b) (o := o) (ws := ws) (d := d) (ro := ro)
          hd0 hd63 hq hAt' (bnBitLen ws) lcG 0 0 hpos (Nat.le_refl _) hnbits31
          hG0 hG1 hG2 hG3 hG4 hG6 (by simpa using hP0) (by exact hd0)
      have hrf_lt : rf < d := by
        have : rf = bnVal ws % d := hrEq
        rw [this]
        exact Nat.mod_lt _ hd0
      obtain ⟨lcT, mT, htail, hlceq, hqres, hAtT, hvalT, hfrT⟩ :=
        dr64_tail_correct (lc := lcL) (m := m) (ro := ro) (b := b) (o := o)
          (ws := ws) (d := d) (rem := rf) (q := qf)
          hL0 hL1 hL2 hL3 hAt' hd0 hd63 hrf_lt hro hqEq hrEq
      have htailOut : ExS Gen.prog ⟨lcL, m, ro⟩ dr64Tail
          (.ret (some (.int IntTy.u64 (bnVal ws / d)))) ⟨lcT, mT, ro⟩ := by
        have h := htail
        rw [hqEq] at h
        exact h
      have hAtT' : BnAt mT b o (bnRemLimbs (bnVal ws % d)) := by
        rw [← hrEq]
        exact hAtT
      have hvalT' : bnVal (bnRemLimbs (bnVal ws % d)) = bnVal ws % d := by
        have harg : bnRemLimbs (bnVal ws % d) = bnRemLimbs rf := by rw [← hrEq]
        rw [harg]
        exact hvalT
      exact ⟨lcL, lcT, mT, hloop, htailOut, hAtT', hvalT', hfrT⟩
  obtain ⟨lcL, lcT, mT, hloopOnly, htailOnly, hAtT, hvalT, hfrT⟩ := hLoopTail
  -- assemble the full function body
  have hfull : ExS Gen.prog ⟨lc, m, ro⟩ dr64Body
      (.ret (some (.int IntTy.u64 (bnVal ws / d)))) ⟨lcT, mT, ro⟩ := by
    unfold dr64Body
    have h23 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) .normal
        ⟨lcB, m, ro⟩ := ExS.seq hset2 hset3
    have hloopSeq : ExS Gen.prog ⟨lcE, m, ro⟩
        (.seq (.set 6 (.var 5)) Gen.tg3json__bn_div_rem64_loop0) .normal
        ⟨lcL, m, ro⟩ := ExS.seq hset6 hloopOnly
    exact ExS.seq h23
      (ExS.seq hset4a
        (ExS.seq hset5
          (ExS.seq hif1
            (ExS.seq hif2
              (ExS.seq hloopSeq htailOnly)))))
  exact ⟨lcT, mT, by rw [dr64_body_eq]; exact hfull, hAtT, hvalT, hfrT⟩

/-! ## `tg3json__bn_div_rem` statement shapes -/

def drLoopCond : Expr :=
  .bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0))

def drCmpCallE : Expr :=
  .call Gen.fid_tg3json__bn_cmp_shl [.var 0, .var 1, .var 4]

def drCmpCond : Expr :=
  .bin .ge (some IntTy.i32) drCmpCallE (.const (.int IntTy.i32 0))

def drSubCallE : Stmt :=
  .call none Gen.fid_tg3json__bn_sub_shl [.var 0, .var 1, .var 4]

def drSetQExpr : Expr :=
  .cast IntTy.u64 (.bin .bor (some IntTy.u64) (.cast IntTy.u64 (.var 2))
    (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 4))))

def drLoopBody : Stmt :=
  .ite drLoopCond
    (.ite drCmpCond (.seq drSubCallE (.set 2 drSetQExpr)) .skip)
    .brk

def drLoopStep : Stmt :=
  .set 4 (.cast IntTy.i32 (.bin .sub (some IntTy.i32)
    (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 1))))

theorem dr_loop_eq :
    Gen.tg3json__bn_div_rem_loop0 = .loop drLoopBody drLoopStep := rfl

def drLoadLenD : Expr := .load (.int IntTy.i32) (.field (.var 1) 736)
def drLoadLenN : Expr := .load (.int IntTy.i32) (.field (.var 0) 736)

def drLoadDenW0 : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 1) 0) (.const (.int IntTy.i32 0)) 4)
def drLoadDenW1 : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 1) 0) (.const (.int IntTy.i32 1)) 4)

def drDenDExpr : Expr :=
  .cond (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 1)))
    (.cast IntTy.u64 drLoadDenW0)
    (.bin .bor (some IntTy.u64)
      (.bin .shl (some IntTy.u64) (.cast IntTy.u64 drLoadDenW1)
        (.const (.int IntTy.i32 32)))
      (.cast IntTy.u64 drLoadDenW0))

def drRetZero : Stmt :=
  .ret (some (.cast IntTy.u64 (.const (.int IntTy.i32 0))))

def drSmallDenBranch : Stmt :=
  .seq (.set 3 drDenDExpr)
    (.ite (.bin .le (some IntTy.i32)
        (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
        (.const (.int IntTy.i32 63)))
      (.seq (.call (some 2) Gen.fid_tg3json__bn_div_rem64 [.var 0, .var 3])
        (.ret (some (.var 2))))
      .skip)

def drBinLoopPart : Stmt :=
  .seq (.seq (.set 4 (.const (.int IntTy.i32 53))) Gen.tg3json__bn_div_rem_loop0)
    (.ret (some (.var 2)))

def drBody : Stmt :=
  .seq (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
  (.seq (.ite (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 0)))
      drRetZero .skip)
  (.seq (.ite (.bin .gt (some IntTy.i32) drLoadLenN
        (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2))))
      drRetZero .skip)
  (.seq (.ite (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
      drSmallDenBranch .skip)
    drBinLoopPart)))

theorem dr_body_eq : Gen.tg3json__bn_div_rem.body = drBody := rfl

/-! ## Pure arithmetic for the binary long-division loop -/

theorem dr_bin_step_spec {N D i q V : Nat} (hD0 : 0 < D)
    (hQ : q = (N / (D * 2 ^ (i + 1))) * 2 ^ (i + 1))
    (hV : V = N - q * D) :
    let bit := if D * 2 ^ i ≤ V then 1 else 0
    let q' := q + bit * 2 ^ i
    let V' := if D * 2 ^ i ≤ V then V - D * 2 ^ i else V
    V < D * 2 ^ (i + 1) ∧ V' < D * 2 ^ i ∧
    N = q' * D + V' ∧ q' = (N / (D * 2 ^ i)) * 2 ^ i ∧
    q' * D ≤ N ∧
    (D * 2 ^ i ≤ V → q' = q + 2 ^ i ∧ q ||| 2 ^ i = q') ∧
    (V < D * 2 ^ i → q' = q) := by
  intro bit q' V'
  let P := 2 ^ i
  let X := D * P
  let A := N / (D * 2 ^ (i + 1))
  have hPval : P = 2 ^ i := rfl
  have hXval : X = D * 2 ^ i := by dsimp [X, P]
  have hPpos : 0 < P := Nat.pow_pos (by decide)
  have hXpos : 0 < X := Nat.mul_pos hD0 hPpos
  have hSpos : 0 < D * 2 ^ (i + 1) := Nat.mul_pos hD0 (Nat.pow_pos (by decide))
  have hS_eq : D * 2 ^ (i + 1) = 2 * X := by
    dsimp [X, P]
    rw [Nat.pow_succ]
    ac_rfl
  have hQ' : q = A * 2 ^ (i + 1) := hQ
  have hqmul : q * D = (D * 2 ^ (i + 1)) * A := by
    rw [hQ']
    ac_rfl
  have hdmS : (D * 2 ^ (i + 1)) * A + N % (D * 2 ^ (i + 1)) = N := by
    dsimp [A]
    exact Nat.div_add_mod N (D * 2 ^ (i + 1))
  have hqD_le : q * D ≤ N := by
    rw [hqmul, ← hdmS]
    exact Nat.le_add_right _ _
  have hVlt : V < D * 2 ^ (i + 1) := by
    rw [hV]
    have hsub : N - q * D = N % (D * 2 ^ (i + 1)) := by
      rw [hqmul]
      omega
    rw [hsub]
    exact Nat.mod_lt N hSpos
  have hNdecomp : N = q * D + V := by
    rw [hV]
    omega
  by_cases hge : D * 2 ^ i ≤ V
  · have hgeX : X ≤ V := by rw [hXval]; exact hge
    have hbit : bit = 1 := by simp [bit, hge]
    have hq'eq : q' = q + 2 ^ i := by
      simp [q', hbit]
    have hV'eq : V' = V - X := by
      have : V' = V - D * 2 ^ i := by simp [V', hge]
      rw [this, hXval]
    have hV'lt : V' < X := by
      have hVlt2 : V < 2 * X := by
        rw [← hS_eq]
        exact hVlt
      rw [hV'eq]
      omega
    have hq'decomp : N = q' * D + V' := by
      rw [hV'eq, hq'eq, hXval]
      rw [Nat.add_mul, Nat.mul_comm (2 ^ i) D]
      omega
    have hq'k : q' = (2 * A + 1) * 2 ^ i := by
      rw [hq'eq, hQ']
      have hpowS : (2 : Nat) ^ (i + 1) = 2 * 2 ^ i := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hpowS]
      rw [Nat.add_mul, Nat.one_mul]
      ac_rfl
    have hNk : N = X * (2 * A + 1) + V' := by
      rw [hq'decomp, hq'k, hXval]
      ac_rfl
    have hdiv : N / X = 2 * A + 1 := by
      rw [hNk, Nat.mul_add_div hXpos, Nat.div_eq_of_lt hV'lt, Nat.add_zero]
    have hq'eqdiv : q' = (N / (D * 2 ^ i)) * 2 ^ i := by
      rw [← hXval, hdiv, hq'k]
    have hqDle : q' * D ≤ N := by omega
    have hor : q ||| 2 ^ i = q' := by
      have hPlt : (2 : Nat) ^ i < 2 ^ (i + 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have h := Nat.two_pow_add_eq_or_of_lt (i := i + 1) (b := 2 ^ i) hPlt A
      have hqeqS : q = 2 ^ (i + 1) * A := by
        rw [hQ', Nat.mul_comm]
      rw [← hqeqS] at h
      rw [hq'eq]
      exact h.symm
    refine ⟨hVlt, hV'lt, hq'decomp, hq'eqdiv, hqDle, ?_, ?_⟩
    · intro _
      exact ⟨hq'eq, hor⟩
    · intro hlt; omega
  · have hnotge : V < X := by
      rw [hXval]
      omega
    have hbit : bit = 0 := by simp [bit, hge]
    have hq'eq : q' = q := by simp [q', hbit]
    have hV'eq : V' = V := by simp [V', hge]
    have hV'lt : V' < X := by rw [hV'eq]; exact hnotge
    have hq'decomp : N = q' * D + V' := by rw [hq'eq, hV'eq]; exact hNdecomp
    have hq'k : q' = (2 * A) * 2 ^ i := by
      rw [hq'eq, hQ']
      have hpowS : (2 : Nat) ^ (i + 1) = 2 * 2 ^ i := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hpowS]
      ac_rfl
    have hNk : N = X * (2 * A) + V' := by
      rw [hq'decomp, hq'k, hXval]
      ac_rfl
    have hdiv : N / X = 2 * A := by
      rw [hNk, Nat.mul_add_div hXpos, Nat.div_eq_of_lt hV'lt, Nat.add_zero]
    have hq'eqdiv : q' = (N / (D * 2 ^ i)) * 2 ^ i := by
      rw [← hXval, hdiv, hq'k]
    have hqDle : q' * D ≤ N := by omega
    refine ⟨hVlt, hV'lt, hq'decomp, hq'eqdiv, hqDle, ?_, ?_⟩
    · intro h; omega
    · intro _; exact hq'eq


/-! ## Interfaces to `cmp_shl` and `sub_shl` -/

theorem local_bn_cmp_shl_correct
    (lc : Locals) (m : Mem) (ro : Bool) (bn on bd od : Nat)
    (wsN wsD : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr bn on))
    (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDne : wsD ≠ []) (hk : k < 64) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl.body
      (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wsN) (bnVal wsD) k))))
      ⟨lc', m, ro⟩ :=
  tg3json__bn_cmp_shl_correct lc m ro bn on bd od wsN wsD k
    h0 h1 h2 hN hD hDne hk

theorem local_bn_sub_shl_correct
    (lc : Locals) (m : Mem) (ro : Bool) (bn on bd od : Nat)
    (wsN wsD : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr bn on))
    (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDisj : BnDisj bn on bd od) (hDne : wsD ≠ []) (hk : k < 64)
    (hge : bnVal wsD * 2 ^ k ≤ bnVal wsN) (hro : ro = false) :
    ∃ lc' m' wsN',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_sub_shl.body .normal ⟨lc', m', ro⟩ ∧
      BnAt m' bn on wsN' ∧
      bnVal wsN' = bnVal wsN - bnVal wsD * 2 ^ k ∧
      BnAt m' bd od wsD ∧ MemFrame m m' bn on :=
  tg3json__bn_sub_shl_correct lc m ro bn on bd od wsN wsD k
    h0 h1 h2 hN hD hDisj hDne hk hge hro

theorem evBnCmpShlCall {lc : Locals} {m : Mem} {ro : Bool}
    {bn on bd od : Nat} {wsN wsD : List Nat} {j k : Nat}
    (h0 : lc 0 = some (.ptr bn on)) (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc j = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDne : wsD ≠ []) (hk : k < 64) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.call Gen.fid_tg3json__bn_cmp_shl [.var 0, .var 1, .var j])
      (.int IntTy.i32 (cmpShlVal (bnVal wsN) (bnVal wsD) k)) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [.var 0, .var 1, .var j]
      [.ptr bn on, .ptr bd od, .int IntTy.i32 k] :=
    EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 0) h0)
      (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 1) h1)
        (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := j) h2)
          EvArgs.nil))
  have hfl0 : frameLocals Gen.tg3json__bn_cmp_shl.params
      [.ptr bn on, .ptr bd od, .int IntTy.i32 k] 0 = some (.ptr bn on) := by
    simpa [Gen.tg3json__bn_cmp_shl] using frameLocals3_0 _ _ _
  have hfl1 : frameLocals Gen.tg3json__bn_cmp_shl.params
      [.ptr bn on, .ptr bd od, .int IntTy.i32 k] 1 = some (.ptr bd od) := by
    simpa [Gen.tg3json__bn_cmp_shl] using frameLocals3_1 _ _ _
  have hfl2 : frameLocals Gen.tg3json__bn_cmp_shl.params
      [.ptr bn on, .ptr bd od, .int IntTy.i32 k] 2 = some (.int IntTy.i32 k) := by
    simpa [Gen.tg3json__bn_cmp_shl] using frameLocals3_2 _ _ _
  obtain ⟨lc', hbody⟩ :=
    local_bn_cmp_shl_correct (lc := frameLocals [0, 1, 2]
      [.ptr bn on, .ptr bd od, .int IntTy.i32 k]) (m := m) (ro := true)
      (bn := bn) (on := on) (bd := bd) (od := od) (wsN := wsN) (wsD := wsD)
      (k := k) hfl0 hfl1 hfl2 hN hD hDne hk
  exact EvE.call (f := Gen.fid_tg3json__bn_cmp_shl)
    (args := [.var 0, .var 1, .var j])
    (vs := [.ptr bn on, .ptr bd od, .int IntTy.i32 k])
    (fn := Gen.tg3json__bn_cmp_shl) hargs rfl rfl hbody

theorem memFrame_trans_local {m1 m2 m3 : Mem} {b o : Nat}
    (h12 : MemFrame m1 m2 b o) (h23 : MemFrame m2 m3 b o) :
    MemFrame m1 m3 b o := by
  obtain ⟨hoth12, hfr12⟩ := h12
  obtain ⟨hoth23, hfr23⟩ := h23
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hoth23 x hx, hoth12 x hx]
  · intro blk hm
    obtain ⟨blk2, hm2, hs12⟩ := hfr12 blk hm
    obtain ⟨blk3, hm3, hs23⟩ := hfr23 blk2 hm2
    refine ⟨blk3, hm3, ?_⟩
    refine ⟨hs23.1.trans hs12.1, ?_⟩
    intro j hj
    rw [hs23.2 j hj, hs12.2 j hj]

theorem dr_loop_body_transition
    (lc : Locals) (mcur : Mem) (ro : Bool)
    (bN oN bD oD : Nat) (wsN wsD wsCur : List Nat) (q i : Nat)
    (hro : ro = false)
    (hDpos : 0 < bnVal wsD)
    (h0 : lc 0 = some (.ptr bN oN)) (h1 : lc 1 = some (.ptr bD oD))
    (h2 : lc 2 = some (.int IntTy.u64 q))
    (h4 : lc 4 = some (.int IntTy.i32 i))
    (hNcur : BnAt mcur bN oN wsCur) (hD : BnAt mcur bD oD wsD)
    (hDisj : BnDisj bN oN bD oD)
    (hQ : q = (bnVal wsN / (bnVal wsD * 2 ^ (i + 1))) * 2 ^ (i + 1))
    (hV : bnVal wsCur = bnVal wsN - q * bnVal wsD)
    (hqDle : q * bnVal wsD ≤ bnVal wsN)
    (hq54 : q < 2 ^ 54) (hi53 : i ≤ 53) :
    ∃ lcB mB wsB qB,
      ExS Gen.prog ⟨lc, mcur, ro⟩ drLoopBody .normal ⟨lcB, mB, ro⟩ ∧
      lcB 0 = some (.ptr bN oN) ∧ lcB 1 = some (.ptr bD oD) ∧
      lcB 2 = some (.int IntTy.u64 qB) ∧ lcB 4 = some (.int IntTy.i32 i) ∧
      BnAt mB bN oN wsB ∧ BnAt mB bD oD wsD ∧ MemFrame mcur mB bN oN ∧
      bnVal wsN = qB * bnVal wsD + bnVal wsB ∧
      qB = (bnVal wsN / (bnVal wsD * 2 ^ i)) * 2 ^ i ∧
      qB * bnVal wsD ≤ bnVal wsN := by
  let N := bnVal wsN
  let D := bnVal wsD
  let V := bnVal wsCur
  let P := 2 ^ i
  let X := D * P
  have hDne : wsD ≠ [] := by
    intro hnil
    have hz : bnVal wsD = 0 := by simp [hnil]
    omega
  have hi31 : i < 2147483648 := by omega
  have hi64 : i < 64 := by omega
  have hPpos : 0 < P := Nat.pow_pos (by decide)
  have hP64 : P < 18446744073709551616 := by
    have hle : P ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : (2 : Nat) ^ 53 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have hq64 : q < 18446744073709551616 := by
    have hlt : q < 2 ^ 64 := by
      have : (2 : Nat) ^ 54 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
    simpa using hlt
  have hcondT : EvE Gen.prog ⟨lc, mcur, ro⟩ drLoopCond (boolVal true) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, mcur, ro⟩)
        (i := 4) h4) (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_ge_i32_small i 0 hi31 (by decide))
    have hdec : decide (i ≥ 0) = true := by simp
    simpa [drLoopCond, hdec] using hraw
  have hcmpCall : EvE Gen.prog ⟨lc, mcur, ro⟩ drCmpCallE
      (.int IntTy.i32 (cmpShlVal V D i)) := by
    have h := evBnCmpShlCall (lc := lc) (m := mcur) (ro := ro)
      (bn := bN) (on := oN) (bd := bD) (od := oD)
      (wsN := wsCur) (wsD := wsD) (j := 4) (k := i)
      h0 h1 h4 hNcur hD hDne hi64
    simpa [drCmpCallE, V, D, cmpShlVal] using h
  have hspec := dr_bin_step_spec (N := N) (D := D) (i := i) (q := q) (V := V)
    hDpos hQ hV
  let bit := if X ≤ V then 1 else 0
  let q' := q + bit * P
  let V' := if X ≤ V then V - X else V
  have hspec' : V < D * 2 ^ (i + 1) ∧ V' < D * 2 ^ i ∧
      N = q' * D + V' ∧ q' = (N / (D * 2 ^ i)) * 2 ^ i ∧
      q' * D ≤ N ∧
      (D * 2 ^ i ≤ V → q' = q + 2 ^ i ∧ q ||| 2 ^ i = q') ∧
      (V < D * 2 ^ i → q' = q) := by
    simpa [bit, q', V', X, P, N, D, V] using hspec
  obtain ⟨hVlt, hV'lt, hNdecomp, hQnext, hq'Dle, horSpec, hnotSpec⟩ := hspec'
  by_cases hge : D * 2 ^ i ≤ V
  · have hgeX : X ≤ V := by dsimp [X, P, D, V]; exact hge
    have hbit : bit = 1 := by simp [bit, hgeX]
    have hq'eq : q' = q + 2 ^ i := by
      have h := horSpec hge
      exact h.1
    have hV'eq : V' = V - D * 2 ^ i := by
      have hXval : X = D * 2 ^ i := by dsimp [X, P, D]
      dsimp [V']
      rw [if_pos hgeX, hXval]
    have hcmpValEq : cmpShlVal V D i = if V > D * 2 ^ i then 1 else 0 := by
      have hnotlt : ¬ V < D * 2 ^ i := by omega
      simp [cmpShlVal, bnSignCmp, hnotlt]
    have hcmpValLt31 : cmpShlVal V D i < 2147483648 := by
      rw [hcmpValEq]; split <;> decide
    have hcmpCondT : EvE Gen.prog ⟨lc, mcur, ro⟩ drCmpCond (boolVal true) := by
      have hraw := EvE.bin (p := Gen.prog) (s := ⟨lc, mcur, ro⟩)
        (op := .ge) (t := some IntTy.i32) hcmpCall (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small (cmpShlVal V D i) 0 hcmpValLt31 (by decide))
      have hdec : decide (cmpShlVal V D i ≥ 0) = true := by
        rw [hcmpValEq]; split <;> simp
      simpa [drCmpCond, hdec] using hraw
    have hargsSub : EvArgs Gen.prog ⟨lc, mcur, ro⟩ [.var 0, .var 1, .var 4]
        [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i] :=
      EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, mcur, ro⟩) (i := 0) h0)
        (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, mcur, ro⟩) (i := 1) h1)
          (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, mcur, ro⟩) (i := 4) h4)
            EvArgs.nil))
    have hfl0 : frameLocals Gen.tg3json__bn_sub_shl.params
        [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i] 0 = some (.ptr bN oN) := by
      simpa [Gen.tg3json__bn_sub_shl] using frameLocals3_0 _ _ _
    have hfl1 : frameLocals Gen.tg3json__bn_sub_shl.params
        [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i] 1 = some (.ptr bD oD) := by
      simpa [Gen.tg3json__bn_sub_shl] using frameLocals3_1 _ _ _
    have hfl2 : frameLocals Gen.tg3json__bn_sub_shl.params
        [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i] 2 = some (.int IntTy.i32 i) := by
      simpa [Gen.tg3json__bn_sub_shl] using frameLocals3_2 _ _ _
    obtain ⟨lcS, m1, ws1, hsubBody, hAt1, hval1, hDen1, hfr1⟩ :=
      local_bn_sub_shl_correct (lc := frameLocals [0, 1, 2]
          [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i]) (m := mcur) (ro := ro)
        (bn := bN) (on := oN) (bd := bD) (od := oD)
        (wsN := wsCur) (wsD := wsD) (k := i)
        hfl0 hfl1 hfl2 hNcur hD hDisj hDne hi64 hge hro
    have hsubCall : ExS Gen.prog ⟨lc, mcur, ro⟩ drSubCallE .normal
        ⟨lc, m1, ro⟩ := by
      unfold drSubCallE
      have h := ExS.call (p := Gen.prog)
        (f := Gen.fid_tg3json__bn_sub_shl)
        (args := [.var 0, .var 1, .var 4])
        (vs := [.ptr bN oN, .ptr bD oD, .int IntTy.i32 i])
        (fn := Gen.tg3json__bn_sub_shl) hargsSub rfl rfl hsubBody (Or.inl rfl)
      simpa using h
    have hq_or := (horSpec hge).2
    have hc2 : EvE Gen.prog ⟨lc, m1, ro⟩ (.cast IntTy.u64 (.var 2))
        (.int IntTy.u64 q) :=
      EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc, m1, ro⟩)
        (i := 2) h2) (td_evalCast_u64_u64' q hq64)
    have hc1raw : EvE Gen.prog ⟨lc, m1, ro⟩ (.const (.int IntTy.i32 1))
        (.int IntTy.i32 1) := EvE.const _
    have hc1 : EvE Gen.prog ⟨lc, m1, ro⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
        (.int IntTy.u64 1) :=
      EvE.cast (p := Gen.prog) hc1raw (td_evalCast_u64_i32 1 (by decide))
    have h1_shift_lt : 1 * 2 ^ i < 18446744073709551616 := by
      simpa using hP64
    have hshlRaw : EvE Gen.prog ⟨lc, m1, ro⟩
        (.bin .shl (some IntTy.u64) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
          (.var 4))
        (.int IntTy.u64 (1 * 2 ^ i)) :=
      EvE.bin (p := Gen.prog) (s := ⟨lc, m1, ro⟩) hc1
        (EvE.var (p := Gen.prog) (s := ⟨lc, m1, ro⟩) (i := 4) h4)
        (evalBin_shl_u64_lt 1 i (by decide) hi64 h1_shift_lt)
    have hshl : EvE Gen.prog ⟨lc, m1, ro⟩
        (.bin .shl (some IntTy.u64) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
          (.var 4))
        (.int IntTy.u64 (2 ^ i)) := by
      have : 1 * 2 ^ i = 2 ^ i := Nat.one_mul _
      simpa [this] using hshlRaw
    have hshlCast : EvE Gen.prog ⟨lc, m1, ro⟩
        (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 4)))
        (.int IntTy.u64 (2 ^ i)) :=
      EvE.cast (p := Gen.prog) hshl (td_evalCast_u64_u64' (2 ^ i) hP64)
    have hborRaw := EvE.bin (p := Gen.prog) (s := ⟨lc, m1, ro⟩)
      (op := .bor) (t := some IntTy.u64) hc2 hshlCast
      (td_evalBin_bor_u64 q (2 ^ i) hq64 hP64)
    have hbor : EvE Gen.prog ⟨lc, m1, ro⟩
        (.bin .bor (some IntTy.u64) (.cast IntTy.u64 (.var 2))
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 4))))
        (.int IntTy.u64 (q ||| 2 ^ i)) := by
      simpa using hborRaw
    have hborEq : EvE Gen.prog ⟨lc, m1, ro⟩
        (.bin .bor (some IntTy.u64) (.cast IntTy.u64 (.var 2))
          (.cast IntTy.u64 (.bin .shl (some IntTy.u64)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.var 4))))
        (.int IntTy.u64 q') := by
      have : q ||| 2 ^ i = q' := by rw [hq_or, hq'eq]
      simpa [this] using hbor
    have hq_sum_lt : q' < 18446744073709551616 := by
      have hq'le : q' ≤ q + 2 ^ i := Nat.le_of_eq hq'eq
      have hPle : (2 : Nat) ^ i ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsum_le : q + 2 ^ i < 2 ^ 54 + 2 ^ 53 := by omega
      have hconst : (2 : Nat) ^ 54 + 2 ^ 53 < 2 ^ 64 := by decide
      have hsum_lt : q + 2 ^ i < 2 ^ 64 := by omega
      omega
    have hfinal : EvE Gen.prog ⟨lc, m1, ro⟩ drSetQExpr
        (.int IntTy.u64 q') := by
      unfold drSetQExpr
      exact EvE.cast (p := Gen.prog) hborEq (td_evalCast_u64_u64' q' hq_sum_lt)
    let lcB := lc.upd 2 (.int IntTy.u64 q')
    have hsetQ : ExS Gen.prog ⟨lc, m1, ro⟩ (.set 2 drSetQExpr) .normal
        ⟨lcB, m1, ro⟩ := ExS.set hfinal
    have hbody : ExS Gen.prog ⟨lc, mcur, ro⟩ drLoopBody .normal
        ⟨lcB, m1, ro⟩ := by
      unfold drLoopBody
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
        (ExS.ite (bc := true) hcmpCondT (truthy_boolVal true)
          (ExS.seq hsubCall hsetQ))
    have hB0 : lcB 0 = some (.ptr bN oN) := by simp [lcB, Locals.upd, h0]
    have hB1 : lcB 1 = some (.ptr bD oD) := by simp [lcB, Locals.upd, h1]
    have hB2 : lcB 2 = some (.int IntTy.u64 q') := by simp [lcB, Locals.upd]
    have hB4 : lcB 4 = some (.int IntTy.i32 i) := by simp [lcB, Locals.upd, h4]
    have hval1' : bnVal ws1 = V' := by
      rw [hV'eq]; exact hval1
    refine ⟨lcB, m1, ws1, q', hbody, hB0, hB1, hB2, hB4, hAt1, hDen1, hfr1,
      ?_, ?_, ?_⟩
    · rw [← hval1'] at hNdecomp
      simpa [N, D] using hNdecomp
    · simpa [N, D] using hQnext
    · simpa [N, D] using hq'Dle
  · have hXval : X = D * 2 ^ i := by dsimp [X, P, D]
    have hltX : V < X := by rw [hXval]; omega
    have hnotgeX : ¬ X ≤ V := by rw [hXval]; exact hge
    have hltV : V < D * 2 ^ i := by rw [← hXval]; exact hltX
    have hbit : bit = 0 := by dsimp [bit]; rw [if_neg hnotgeX]
    have hq'eq : q' = q := hnotSpec hltV
    have hV'eq : V' = V := by
      dsimp [V']
      rw [if_neg hge]
    have hcmpValEq : cmpShlVal V D i = 4294967295 := by
      simp [cmpShlVal, bnSignCmp, hltV]
    have hcmpCall' : EvE Gen.prog ⟨lc, mcur, ro⟩ drCmpCallE
        (.int IntTy.i32 4294967295) := by
      simpa [hcmpValEq] using hcmpCall
    have hcmpCondF : EvE Gen.prog ⟨lc, mcur, ro⟩ drCmpCond (boolVal false) := by
      have hraw := EvE.bin (p := Gen.prog) (s := ⟨lc, mcur, ro⟩)
        (op := .ge) (t := some IntTy.i32) hcmpCall'
        (EvE.const (.int IntTy.i32 0)) bnEvalBin_ge_i32_neg1_zero
      simpa [drCmpCond] using hraw
    have hbody : ExS Gen.prog ⟨lc, mcur, ro⟩ drLoopBody .normal
        ⟨lc, mcur, ro⟩ := by
      unfold drLoopBody
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
        (ExS.ite (bc := false) hcmpCondF (truthy_boolVal false) ExS.skip)
    refine ⟨lc, mcur, wsCur, q, hbody, h0, h1, h2, h4, hNcur, hD, MemFrame.refl mcur bN oN,
      ?_, ?_, ?_⟩
    · rw [hq'eq, hV'eq] at hNdecomp
      simpa [N, D, V] using hNdecomp
    · simpa [N, D, hq'eq] using hQnext
    · simpa [N, D, hq'eq] using hq'Dle

theorem dr_loop_correct
    (bN oN bD oD : Nat) (wsN wsD : List Nat) (ro : Bool)
    (hDisj : BnDisj bN oN bD oD)
    (hDpos : 0 < bnVal wsD)
    (hqmax : bnVal wsN / bnVal wsD < 2 ^ 54)
    (hro : ro = false) :
    ∀ (i : Nat) (lc : Locals) (mcur : Mem) (wsCur : List Nat) (q : Nat),
      i ≤ 53 →
      lc 0 = some (.ptr bN oN) → lc 1 = some (.ptr bD oD) →
      lc 2 = some (.int IntTy.u64 q) →
      lc 4 = some (.int IntTy.i32 i) →
      BnAt mcur bN oN wsCur → BnAt mcur bD oD wsD →
      bnVal wsCur = bnVal wsN - q * bnVal wsD →
      q = (bnVal wsN / (bnVal wsD * 2 ^ (i + 1))) * 2 ^ (i + 1) →
      q * bnVal wsD ≤ bnVal wsN → q < 2 ^ 54 →
      ∃ lc' m' wsR,
        ExS Gen.prog ⟨lc, mcur, ro⟩ Gen.tg3json__bn_div_rem_loop0 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 2 = some (.int IntTy.u64 (bnVal wsN / bnVal wsD)) ∧
        BnAt m' bN oN wsR ∧ bnVal wsR = bnVal wsN % bnVal wsD ∧
        BnAt m' bD oD wsD ∧ MemFrame mcur m' bN oN := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lc mcur wsCur q hi53 h0 h1 h2 h4 hAtN hAtD hV hQ hqDle hq54
    cases i with
    | zero =>
      obtain ⟨lcB, mB, wsB, qB, hbody, hB0, hB1, hB2, hB4,
        hAtNB, hAtDB, hfrB, hNdecomp, hQnext, hqBDle⟩ :=
        dr_loop_body_transition (lc := lc) (mcur := mcur) (ro := ro)
          (bN := bN) (oN := oN) (bD := bD) (oD := oD)
          (wsN := wsN) (wsD := wsD) (wsCur := wsCur) (q := q) (i := 0)
          hro hDpos h0 h1 h2 h4 hAtN hAtD hDisj hQ hV hqDle hq54 (by omega)
      have hQfinal : qB = bnVal wsN / bnVal wsD := by
        simpa using hQnext
      have hvalmod : bnVal wsB = bnVal wsN % bnVal wsD := by
        have hdm := Nat.div_add_mod (bnVal wsN) (bnVal wsD)
        have hmul : (bnVal wsN / bnVal wsD) * bnVal wsD =
            bnVal wsD * (bnVal wsN / bnVal wsD) := Nat.mul_comm _ _
        rw [hQfinal] at hNdecomp
        omega
      have hc4 : EvE Gen.prog ⟨lcB, mB, ro⟩ (.cast IntTy.i32 (.var 4))
          (.int IntTy.i32 0) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog)
          (s := ⟨lcB, mB, ro⟩) (i := 4) hB4)
          (td_evalCast_i32_i32 0 (by decide))
      have hsub : EvE Gen.prog ⟨lcB, mB, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 4))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin (p := Gen.prog) (s := ⟨lcB, mB, ro⟩) hc4
          (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      have hcast : EvE Gen.prog ⟨lcB, mB, ro⟩
          (.cast IntTy.i32 (.bin .sub (some IntTy.i32)
            (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 4294967295) :=
        EvE.cast (p := Gen.prog) hsub
          (evalCast_i32_i32_u32 4294967295 (by decide))
      let lcNext := lcB.upd 4 (.int IntTy.i32 4294967295)
      have hstep : ExS Gen.prog ⟨lcB, mB, ro⟩ drLoopStep .normal
          ⟨lcNext, mB, ro⟩ := by
        unfold drLoopStep
        exact ExS.set hcast
      have hN4 : lcNext 4 = some (.int IntTy.i32 4294967295) := by
        simp [lcNext, Locals.upd]
      have hcondF : EvE Gen.prog ⟨lcNext, mB, ro⟩ drLoopCond (boolVal false) := by
        have hraw := EvE.bin (p := Gen.prog) (s := ⟨lcNext, mB, ro⟩)
          (op := .ge) (t := some IntTy.i32)
          (EvE.var (p := Gen.prog) (s := ⟨lcNext, mB, ro⟩) (i := 4) hN4)
          (EvE.const (.int IntTy.i32 0)) bnEvalBin_ge_i32_neg1_zero
        simpa [drLoopCond] using hraw
      have hbodyBrk : ExS Gen.prog ⟨lcNext, mB, ro⟩ drLoopBody .brk
          ⟨lcNext, mB, ro⟩ := by
        unfold drLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, mcur, ro⟩
          Gen.tg3json__bn_div_rem_loop0 .normal ⟨lcNext, mB, ro⟩ := by
        rw [dr_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep
          (by
            rw [← dr_loop_eq]
            exact ExS.loop_brk hbodyBrk)
      have hN2 : lcNext 2 = some (.int IntTy.u64 qB) := by
        simp [lcNext, Locals.upd, hB2]
      refine ⟨lcNext, mB, wsB, hloop, ?_, hAtNB, hvalmod, hAtDB, hfrB⟩
      simpa [hQfinal] using hN2
    | succ j =>
      obtain ⟨lcB, mB, wsB, qB, hbody, hB0, hB1, hB2, hB4,
        hAtNB, hAtDB, hfrB, hNdecomp, hQnext, hqBDle⟩ :=
        dr_loop_body_transition (lc := lc) (mcur := mcur) (ro := ro)
          (bN := bN) (oN := oN) (bD := bD) (oD := oD)
          (wsN := wsN) (wsD := wsD) (wsCur := wsCur) (q := q) (i := j + 1)
          hro hDpos h0 h1 h2 h4 hAtN hAtD hDisj hQ hV hqDle hq54 (by omega)
      have hc4 : EvE Gen.prog ⟨lcB, mB, ro⟩ (.cast IntTy.i32 (.var 4))
          (.int IntTy.i32 (j + 1)) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog)
          (s := ⟨lcB, mB, ro⟩) (i := 4) hB4)
          (td_evalCast_i32_i32 (j + 1) (by omega))
      have hsub : EvE Gen.prog ⟨lcB, mB, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 4))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 j) := by
        have h := EvE.bin (p := Gen.prog) (s := ⟨lcB, mB, ro⟩) hc4
          (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 (j + 1) 1 (by omega) (by decide) (by omega))
        simpa using h
      have hcast : EvE Gen.prog ⟨lcB, mB, ro⟩
          (.cast IntTy.i32 (.bin .sub (some IntTy.i32)
            (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 j) :=
        EvE.cast (p := Gen.prog) hsub (td_evalCast_i32_i32 j (by omega))
      let lcNext := lcB.upd 4 (.int IntTy.i32 j)
      have hstep : ExS Gen.prog ⟨lcB, mB, ro⟩ drLoopStep .normal
          ⟨lcNext, mB, ro⟩ := by
        unfold drLoopStep
        exact ExS.set hcast
      have hN0 : lcNext 0 = some (.ptr bN oN) := by simp [lcNext, Locals.upd, hB0]
      have hN1 : lcNext 1 = some (.ptr bD oD) := by simp [lcNext, Locals.upd, hB1]
      have hN2 : lcNext 2 = some (.int IntTy.u64 qB) := by
        simp [lcNext, Locals.upd, hB2]
      have hN4 : lcNext 4 = some (.int IntTy.i32 j) := by simp [lcNext, Locals.upd]
      have hVnext : bnVal wsB = bnVal wsN - qB * bnVal wsD := by omega
      have hqB54 : qB < 2 ^ 54 := by
        have hle : qB ≤ bnVal wsN / bnVal wsD :=
          (Nat.le_div_iff_mul_le hDpos).mpr hqBDle
        exact Nat.lt_of_le_of_lt hle hqmax
      obtain ⟨lc', m', wsR, hloopTail, h2', hAtNR, hvalR, hAtDR, hfrTail⟩ :=
        ih j (Nat.lt_succ_self j) lcNext mB wsB qB (by omega)
          hN0 hN1 hN2 hN4 hAtNB hAtDB hVnext hQnext hqBDle hqB54
      have hloop : ExS Gen.prog ⟨lc, mcur, ro⟩
          Gen.tg3json__bn_div_rem_loop0 .normal ⟨lc', m', ro⟩ := by
        rw [dr_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep
          (by rw [← dr_loop_eq]; exact hloopTail)
      exact ⟨lc', m', wsR, hloop, h2', hAtNR, hvalR, hAtDR,
        memFrame_trans_local hfrB hfrTail⟩

theorem evBnDenDExpr
    {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {ws : List Nat}
    (h1 : lc 1 = some (.ptr b o))
    (hAt : BnAt m b o ws) (hpos : 0 < bnVal ws) (hle : ws.length ≤ 2) :
    EvE Gen.prog ⟨lc, m, ro⟩ drDenDExpr (.int IntTy.u64 (bnVal ws)) := by
  rcases hAt with ⟨blk, hm, hf, hcan⟩
  have hwords := hf.1.2.2.1
  have hsz := hf.1.1
  have hlen31 : ws.length < 2147483648 := by
    have h := hf.1.2.1; simp only [bnCapLimbs] at h; omega
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr b o) := by
    have h := evFieldPtr lc m ro 1 b o blk h1 hm 0 (by omega)
    simpa using h
  have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ drLoadLenD (.int IntTy.i32 ws.length) := by
    simpa [drLoadLenD] using evBnLenVar (ro := ro) (j := 1) h1 hm hf
  cases ws with
  | nil => simp [bnVal] at hpos
  | cons w rest =>
    have hwlt : w < 4294967296 := hwords 0 (by simp)
    by_cases hlen1 : (w :: rest).length = 1
    · have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlen1
      subst hrest
      have hlenE1 : EvE Gen.prog ⟨lc, m, ro⟩ drLoadLenD (.int IntTy.i32 1) := by
        simpa using hlenE
      have hcondTrue : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 1)))
          (boolVal true) := by
        have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
          (op := .eq) (t := some IntTy.i32) hlenE1
          (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_eq_i32 1 1 (by decide) (by decide))
        simpa using h
      have hw0 : EvE Gen.prog ⟨lc, m, ro⟩ drLoadDenW0
          (.int IntTy.u32 w) := by
        have h := evBnLimb (ro := ro) (lc := lc) (m := m)
          (b := b) (o := o) (blk := blk) (ws := [w])
          (base := .field (.var 1) 0)
          (idxE := .const (.int IntTy.i32 0)) (k := 0) hm hf hbase
          (EvE.const (.int IntTy.i32 0)) (by simp)
        simpa [drLoadDenW0] using h
      have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 drLoadDenW0) (.int IntTy.u64 w) :=
        EvE.cast (p := Gen.prog) hw0 (td_evalCast_u64_u32' w hwlt)
      have hcondE : EvE Gen.prog ⟨lc, m, ro⟩ drDenDExpr
          (.int IntTy.u64 w) := by
        unfold drDenDExpr
        exact EvE.cond (bc := true) hcondTrue (truthy_boolVal true) hcast0
      simpa using hcondE
    · have hlen2 : (w :: rest).length = 2 := by
        cases rest with
        | nil => simp at hlen1
        | cons w1 rest1 =>
          have hrest1 : rest1 = [] := by
            cases rest1 with
            | nil => rfl
            | cons _ _ => simp at hle
          subst hrest1
          simp
      cases rest with
      | nil => simp at hlen1
      | cons w1 rest1 =>
        have hrest1 : rest1 = [] := by
          cases rest1 with
          | nil => rfl
          | cons _ _ => simp at hle
        subst hrest1
        have hw1lt : w1 < 4294967296 := hwords 1 (by simp)
        have hlenE2 : EvE Gen.prog ⟨lc, m, ro⟩ drLoadLenD (.int IntTy.i32 2) := by
          simpa using hlenE
        have hcondFalse : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 1)))
            (boolVal false) := by
          have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
            (op := .eq) (t := some IntTy.i32) hlenE2
            (EvE.const (.int IntTy.i32 1))
            (bnEvalBin_eq_i32 2 1 (by decide) (by decide))
          have hto1 : IntTy.i32.toInt 1 = 1 := by
            rw [toInt_i32_eq 1 (by decide)]; simp
          have hto2 : IntTy.i32.toInt 2 = 2 := by
            rw [toInt_i32_eq 2 (by decide)]; simp
          have hdec : decide (IntTy.i32.toInt 2 = IntTy.i32.toInt 1) = false := by
            rw [hto2, hto1]; simp
          simpa [hdec] using h
        have hw0 : EvE Gen.prog ⟨lc, m, ro⟩ drLoadDenW0
            (.int IntTy.u32 w) := by
          have h := evBnLimb (ro := ro) (lc := lc) (m := m)
            (b := b) (o := o) (blk := blk) (ws := [w, w1])
            (base := .field (.var 1) 0)
            (idxE := .const (.int IntTy.i32 0)) (k := 0) hm hf hbase
            (EvE.const (.int IntTy.i32 0)) (by simp)
          simpa [drLoadDenW0] using h
        have hw1 : EvE Gen.prog ⟨lc, m, ro⟩ drLoadDenW1
            (.int IntTy.u32 w1) := by
          have h := evBnLimb (ro := ro) (lc := lc) (m := m)
            (b := b) (o := o) (blk := blk) (ws := [w, w1])
            (base := .field (.var 1) 0)
            (idxE := .const (.int IntTy.i32 1)) (k := 1) hm hf hbase
            (EvE.const (.int IntTy.i32 1)) (by simp)
          simpa [drLoadDenW1] using h
        have hcast1 : EvE Gen.prog ⟨lc, m, ro⟩
            (.cast IntTy.u64 drLoadDenW1) (.int IntTy.u64 w1) :=
          EvE.cast (p := Gen.prog) hw1 (td_evalCast_u64_u32' w1 hw1lt)
        have hshlprod : w1 * 2 ^ 32 < 18446744073709551616 := by
          have hlt : w1 < 2 ^ 32 := by
            have : (2 : Nat) ^ 32 = 4294967296 := by decide
            omega
          have hpos32 : 0 < (2 : Nat) ^ 32 := Nat.pow_pos (by decide)
          have hmul : w1 * 2 ^ 32 < (2 : Nat) ^ 32 * 2 ^ 32 :=
            Nat.mul_lt_mul_of_pos_right hlt hpos32
          have hpow : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by
            rw [← Nat.pow_add]
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
          rw [hpow] at hmul
          rw [h64] at hmul
          exact hmul
        have hshl : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .shl (some IntTy.u64) (.cast IntTy.u64 drLoadDenW1)
              (.const (.int IntTy.i32 32)))
            (.int IntTy.u64 (w1 * 2 ^ 32)) :=
          EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩) hcast1
            (EvE.const (.int IntTy.i32 32))
            (evalBin_shl_u64_lt w1 32 (by omega) (by decide) hshlprod)
        have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩
            (.cast IntTy.u64 drLoadDenW0) (.int IntTy.u64 w) :=
          EvE.cast (p := Gen.prog) hw0 (td_evalCast_u64_u32' w hwlt)
        have hbor : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .bor (some IntTy.u64)
              (.bin .shl (some IntTy.u64) (.cast IntTy.u64 drLoadDenW1)
                (.const (.int IntTy.i32 32)))
              (.cast IntTy.u64 drLoadDenW0))
            (.int IntTy.u64 (w1 * 2 ^ 32 + w)) := by
          have h := EvE.bin (p := Gen.prog) (s := ⟨lc, m, ro⟩)
            (op := .bor) (t := some IntTy.u64) hshl hcast0
            (evalBin_bor_u64_shift_add w1 w 32 hshlprod hwlt (by decide))
          exact h
        have hcondE : EvE Gen.prog ⟨lc, m, ro⟩ drDenDExpr
            (.int IntTy.u64 (bnVal [w, w1])) := by
          unfold drDenDExpr
          have h := EvE.cond
            (a := .cast IntTy.u64 drLoadDenW0)
            (b := .bin .bor (some IntTy.u64)
              (.bin .shl (some IntTy.u64) (.cast IntTy.u64 drLoadDenW1)
                (.const (.int IntTy.i32 32)))
              (.cast IntTy.u64 drLoadDenW0))
            (bc := false) hcondFalse (truthy_boolVal false) hbor
          have hval : w1 * 2 ^ 32 + w = bnVal [w, w1] := by
            simp [bnVal]
            have h32 : (4294967296 : Nat) = 2 ^ 32 := by decide
            rw [h32]
            omega
          simpa [hval] using h
        exact hcondE

theorem evalBin_le_i32_small (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .le (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (a ≤ b))) := by
  rw [bnEvalBin_le_i32 a b (by omega) (by omega)]
  have h1 := td_toInt_i32_small a ha
  have h2 := td_toInt_i32_small b hb
  rw [h1, h2]
  have hiff : ((a : Int) ≤ (b : Int)) ↔ a ≤ b := Int.ofNat_le
  exact congrArg (fun z => Res.ok (boolVal z)) (decide_eq_decide.mpr hiff)

theorem tg3json__bn_div_rem_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (bN oN bD oD : Nat) (wsN wsD : List Nat)
    (h0 : lc 0 = some (.ptr bN oN))
    (h1 : lc 1 = some (.ptr bD oD))
    (hNum : BnAt m bN oN wsN) (hDen : BnAt m bD oD wsD)
    (hDisj : BnDisj bN oN bD oD)
    (hDpos : 0 < bnVal wsD)
    (hqmax : bnVal wsN / bnVal wsD < 2 ^ 54)
    (hro : ro = false) :
    ∃ lc' m' wsR,
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem.body
        (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ ∧
      BnAt m' bN oN wsR ∧ bnVal wsR = bnVal wsN % bnVal wsD ∧
      BnAt m' bD oD wsD ∧ MemFrame m m' bN oN := by
  rcases hNum with ⟨blkN, hmN, hfN, hcanN⟩
  rcases hDen with ⟨blkD, hmD, hfD, hcanD⟩
  have hNumAt : BnAt m bN oN wsN := ⟨blkN, hmN, hfN, hcanN⟩
  have hDenAt : BnAt m bD oD wsD := ⟨blkD, hmD, hfD, hcanD⟩
  have hNwords := hfN.1.2.2.1
  have hDwords := hfD.1.2.2.1
  have hNmem : ∀ w ∈ wsN, w < 4294967296 := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    exact hNwords i hi
  have hDmem : ∀ w ∈ wsD, w < 4294967296 := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    exact hDwords i hi
  have hlenN184 : wsN.length ≤ 184 := by
    have h := hfN.1.2.1; simp only [bnCapLimbs] at h; exact h
  have hlenD184 : wsD.length ≤ 184 := by
    have h := hfD.1.2.1; simp only [bnCapLimbs] at h; exact h
  have hlenN31 : wsN.length < 2147483648 := by
    have h := hfN.1.2.1; simp only [bnCapLimbs] at h; omega
  have hlenD31 : wsD.length < 2147483648 := by
    have h := hfD.1.2.1; simp only [bnCapLimbs] at h; omega
  have hlenDne : wsD.length ≠ 0 := by
    intro hz
    have hnil : wsD = [] := List.length_eq_zero_iff.mp hz
    simp [hnil] at hDpos
  have hDne : wsD ≠ [] := by
    intro hnil
    apply hlenDne
    simp [hnil]
  have hpowlen : (4294967296 : Nat) ^ wsD.length = 2 ^ (32 * wsD.length) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
  -- initial set local 2 = 0
  have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (p := Gen.prog) (EvE.const (.int IntTy.i32 0))
      (td_evalCast_u64_i32 0 (by decide))
  let lc0 := lc.upd 2 (.int IntTy.u64 0)
  have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lc0, m, ro⟩ := ExS.set hcast0
  have h0_0 : lc0 0 = some (.ptr bN oN) := by simp [lc0, Locals.upd, h0]
  have h1_0 : lc0 1 = some (.ptr bD oD) := by simp [lc0, Locals.upd, h1]
  have h2_0 : lc0 2 = some (.int IntTy.u64 0) := by simp [lc0, Locals.upd]
  -- load lengths
  have hlenD_E : EvE Gen.prog ⟨lc0, m, ro⟩ drLoadLenD
      (.int IntTy.i32 wsD.length) := by
    simpa [drLoadLenD] using evBnLenVar (ro := ro) (j := 1) h1_0 hmD hfD
  have hlenN_E : EvE Gen.prog ⟨lc0, m, ro⟩ drLoadLenN
      (.int IntTy.i32 wsN.length) := by
    simpa [drLoadLenN] using evBnLenVar (ro := ro) (j := 0) h0_0 hmN hfN
  -- branch den.len == 0 is false
  have hcondDen0 : EvE Gen.prog ⟨lc0, m, ro⟩
      (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 0)))
      (boolVal false) := by
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc0, m, ro⟩)
      (op := .eq) (t := some IntTy.i32) hlenD_E
      (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_eq_i32 wsD.length 0 (by omega) (by decide))
    have hto : IntTy.i32.toInt wsD.length = (wsD.length : Int) :=
      td_toInt_i32_small wsD.length hlenD31
    have hto0 : IntTy.i32.toInt 0 = 0 := by
      rw [toInt_i32_eq 0 (by decide)]; simp
    have hdec : decide (IntTy.i32.toInt wsD.length = IntTy.i32.toInt 0) = false := by
      rw [hto, hto0]
      exact decide_eq_false (by omega)
    simpa [hdec] using h
  have hite1 : ExS Gen.prog ⟨lc0, m, ro⟩
      (.ite (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 0)))
        drRetZero .skip) .normal ⟨lc0, m, ro⟩ :=
    ExS.ite (bc := false) hcondDen0 (truthy_boolVal false) ExS.skip
  -- branch num.len > den.len + 2 is false
  have hnotgt : ¬ wsN.length > wsD.length + 2 := by
    intro hgt
    have hneN : wsN ≠ [] := by
      intro hnil
      simp [hnil] at hgt
    have hDlt : bnVal wsD < 2 ^ (32 * wsD.length) := by
      have h := bnVal_lt_pow hDmem
      simpa [hpowlen] using h
    have hdivlt : bnVal wsN < 2 ^ 54 * bnVal wsD :=
      (Nat.div_lt_iff_lt_mul hDpos).mp hqmax
    have hpowpos : 0 < (2 : Nat) ^ 54 := Nat.pow_pos (by decide)
    have hmul : 2 ^ 54 * bnVal wsD < 2 ^ 54 * 2 ^ (32 * wsD.length) :=
      Nat.mul_lt_mul_of_pos_left hDlt hpowpos
    have hpowadd : 2 ^ 54 * 2 ^ (32 * wsD.length) =
        2 ^ (32 * wsD.length + 54) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hNlt : bnVal wsN < 2 ^ (32 * wsD.length + 54) := by
      rw [hpowadd] at hmul
      omega
    have hgePow : 2 ^ (32 * wsD.length + 54) < 2 ^ (32 * (wsD.length + 2)) := by
      apply Nat.pow_lt_pow_right (by decide)
      omega
    have hlePow : 2 ^ (32 * (wsD.length + 2)) ≤ 2 ^ (32 * (wsN.length - 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      omega
    have hNge := bnVal_ge_pow_len hcanN hneN
    omega
  have haddE : EvE Gen.prog ⟨lc0, m, ro⟩
      (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
      (.int IntTy.i32 (wsD.length + 2)) :=
    EvE.bin (p := Gen.prog) (s := ⟨lc0, m, ro⟩)
      (op := .add) (t := some IntTy.i32) hlenD_E
      (EvE.const (.int IntTy.i32 2))
      (bnEvalBin_add_i32 wsD.length 2 hlenD31 (by decide) (by omega))
  have hcondGt : EvE Gen.prog ⟨lc0, m, ro⟩
      (.bin .gt (some IntTy.i32) drLoadLenN
        (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2))))
      (boolVal false) := by
    have h := EvE.bin (p := Gen.prog) (s := ⟨lc0, m, ro⟩)
      (op := .gt) (t := some IntTy.i32) hlenN_E haddE
      (bnEvalBin_gt_i32_small wsN.length (wsD.length + 2)
        (by omega) (by omega))
    have hdec : decide (wsN.length > wsD.length + 2) = false :=
      decide_eq_false hnotgt
    simpa [hdec] using h
  have hite2 : ExS Gen.prog ⟨lc0, m, ro⟩
      (.ite (.bin .gt (some IntTy.i32) drLoadLenN
        (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2))))
        drRetZero .skip) .normal ⟨lc0, m, ro⟩ :=
    ExS.ite (bc := false) hcondGt (truthy_boolVal false) ExS.skip
  -- helper for the binary loop tail
  have hBinPart : ∀ (lcStart : Locals),
      lcStart 0 = some (.ptr bN oN) →
      lcStart 1 = some (.ptr bD oD) →
      lcStart 2 = some (.int IntTy.u64 0) →
      ∃ lc' m' wsR,
        ExS Gen.prog ⟨lcStart, m, ro⟩ drBinLoopPart
          (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ ∧
        BnAt m' bN oN wsR ∧ bnVal wsR = bnVal wsN % bnVal wsD ∧
        BnAt m' bD oD wsD ∧ MemFrame m m' bN oN := by
    intro lcStart hS0 hS1 hS2
    have hconst53 : EvE Gen.prog ⟨lcStart, m, ro⟩
        (.const (.int IntTy.i32 53)) (.int IntTy.i32 53) := EvE.const _
    let lcI := lcStart.upd 4 (.int IntTy.i32 53)
    have hset4 : ExS Gen.prog ⟨lcStart, m, ro⟩
        (.set 4 (.const (.int IntTy.i32 53))) .normal ⟨lcI, m, ro⟩ :=
      ExS.set hconst53
    have hI0 : lcI 0 = some (.ptr bN oN) := by simp [lcI, Locals.upd, hS0]
    have hI1 : lcI 1 = some (.ptr bD oD) := by simp [lcI, Locals.upd, hS1]
    have hI2 : lcI 2 = some (.int IntTy.u64 0) := by simp [lcI, Locals.upd, hS2]
    have hI4 : lcI 4 = some (.int IntTy.i32 53) := by simp [lcI, Locals.upd]
    have hNltD : bnVal wsN / bnVal wsD < 2 ^ 54 := hqmax
    have hNlt : bnVal wsN < bnVal wsD * 2 ^ (53 + 1) := by
      have hdivlt : bnVal wsN < 2 ^ 54 * bnVal wsD :=
        (Nat.div_lt_iff_lt_mul hDpos).mp hqmax
      have hpow : (2 : Nat) ^ (53 + 1) = 2 ^ 54 := by decide
      rw [hpow, Nat.mul_comm]
      exact hdivlt
    have hdiv0 : bnVal wsN / (bnVal wsD * 2 ^ (53 + 1)) = 0 := by
      apply Nat.div_eq_of_lt
      exact hNlt
    have hQ0 : (0 : Nat) =
        (bnVal wsN / (bnVal wsD * 2 ^ (53 + 1))) * 2 ^ (53 + 1) := by
      rw [hdiv0]
    have hV0 : bnVal wsN = bnVal wsN - 0 * bnVal wsD := by simp
    have hqDle0 : 0 * bnVal wsD ≤ bnVal wsN := by simp
    obtain ⟨lcL, mL, wsR, hloop, h2L, hAtNR, hvalR, hAtDR, hfrL⟩ :=
      dr_loop_correct (bN := bN) (oN := oN) (bD := bD) (oD := oD)
        (wsN := wsN) (wsD := wsD) (ro := ro)
        hDisj hDpos hqmax hro 53 lcI m wsN 0 (by omega)
        hI0 hI1 hI2 hI4 hNumAt hDenAt hV0 hQ0 hqDle0 (by decide)
    have hret : ExS Gen.prog ⟨lcL, mL, ro⟩ (.ret (some (.var 2)))
        (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
        ⟨lcL, mL, ro⟩ :=
      ExS.ret (EvE.var (p := Gen.prog) (s := ⟨lcL, mL, ro⟩) (i := 2) h2L)
    have hinner : ExS Gen.prog ⟨lcStart, m, ro⟩
        (.seq (.set 4 (.const (.int IntTy.i32 53)))
          Gen.tg3json__bn_div_rem_loop0) .normal ⟨lcL, mL, ro⟩ :=
      ExS.seq hset4 hloop
    have hpart : ExS Gen.prog ⟨lcStart, m, ro⟩ drBinLoopPart
        (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
        ⟨lcL, mL, ro⟩ := by
      unfold drBinLoopPart
      exact ExS.seq hinner hret
    exact ⟨lcL, mL, wsR, hpart, hAtNR, hvalR, hAtDR, hfrL⟩
  -- small-denominator branch condition
  have hcondLe : EvE Gen.prog ⟨lc0, m, ro⟩
      (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
      (boolVal (decide (wsD.length ≤ 2))) :=
    EvE.bin (p := Gen.prog) (s := ⟨lc0, m, ro⟩)
      (op := .le) (t := some IntTy.i32) hlenD_E
      (EvE.const (.int IntTy.i32 2))
      (evalBin_le_i32_small wsD.length 2 (by omega) (by decide))
  -- final sequence after the two early-return checks
  have hTail : ∃ lc' m' wsR,
      ExS Gen.prog ⟨lc0, m, ro⟩
        (.seq
          (.ite (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
            drSmallDenBranch .skip)
          drBinLoopPart)
        (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ ∧
      BnAt m' bN oN wsR ∧ bnVal wsR = bnVal wsN % bnVal wsD ∧
      BnAt m' bD oD wsD ∧ MemFrame m m' bN oN := by
    by_cases hdle : wsD.length ≤ 2
    · have hcondLeT : EvE Gen.prog ⟨lc0, m, ro⟩
          (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
          (boolVal true) := by
        have hdec : decide (wsD.length ≤ 2) = true := decide_eq_true hdle
        simpa [hdec] using hcondLe
      have hD64 : bnVal wsD < 18446744073709551616 := by
        have hlt := bnVal_lt_pow hDmem
        rw [hpowlen] at hlt
        have hle64 : 32 * wsD.length ≤ 64 := by omega
        have hpowle : (2 : Nat) ^ (32 * wsD.length) ≤ 2 ^ 64 :=
          Nat.pow_le_pow_right (by decide) hle64
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        omega
      have hdenE : EvE Gen.prog ⟨lc0, m, ro⟩ drDenDExpr
          (.int IntTy.u64 (bnVal wsD)) :=
        evBnDenDExpr (lc := lc0) (m := m) (ro := ro) (b := bD) (o := oD)
          (ws := wsD) h1_0 hDenAt hDpos hdle
      let lc3 := lc0.upd 3 (.int IntTy.u64 (bnVal wsD))
      have hset3 : ExS Gen.prog ⟨lc0, m, ro⟩ (.set 3 drDenDExpr) .normal
          ⟨lc3, m, ro⟩ := ExS.set hdenE
      have h3_0 : lc3 0 = some (.ptr bN oN) := by simp [lc3, lc0, Locals.upd, h0]
      have h3_1 : lc3 1 = some (.ptr bD oD) := by simp [lc3, lc0, Locals.upd, h1]
      have h3_2 : lc3 2 = some (.int IntTy.u64 0) := by
        simp [lc3, lc0, Locals.upd]
      have h3_3 : lc3 3 = some (.int IntTy.u64 (bnVal wsD)) := by
        simp [lc3, Locals.upd]
      have hblCall : EvE Gen.prog ⟨lc3, m, ro⟩
          (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
          (.int IntTy.i32 (u64BitLen (bnVal wsD))) :=
        evBnBitlenU64Call (lc := lc3) (m := m) (ro := ro) (j := 3)
          (d := bnVal wsD) h3_3 hD64
      have hblLe : u64BitLen (bnVal wsD) ≤ 64 := u64BitLen_le_64 hD64
      by_cases hbl63 : u64BitLen (bnVal wsD) ≤ 63
      · have hbleEval : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .le (some IntTy.i32)
              (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
              (.const (.int IntTy.i32 63)))
            (boolVal true) := by
          have h := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, ro⟩)
            (op := .le) (t := some IntTy.i32) hblCall
            (EvE.const (.int IntTy.i32 63))
            (evalBin_le_i32_small (u64BitLen (bnVal wsD)) 63
              (by omega) (by decide))
          have hdec : decide (u64BitLen (bnVal wsD) ≤ 63) = true :=
            decide_eq_true hbl63
          simpa [hdec] using h
        have hd0 : 0 < bnVal wsD := hDpos
        have hd63 : bnVal wsD < 2 ^ 63 := by
          have hpowlt := td_u64BitLen_lt_pow hd0
          have hle : (2 : Nat) ^ u64BitLen (bnVal wsD) ≤ 2 ^ 63 :=
            Nat.pow_le_pow_right (by decide) hbl63
          omega
        have hargsDiv : EvArgs Gen.prog ⟨lc3, m, ro⟩ [.var 0, .var 3]
            [.ptr bN oN, .int IntTy.u64 (bnVal wsD)] :=
          EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (i := 0) h3_0)
            (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (i := 3) h3_3)
              EvArgs.nil)
        have hfl0 : frameLocals Gen.tg3json__bn_div_rem64.params
            [.ptr bN oN, .int IntTy.u64 (bnVal wsD)] 0 = some (.ptr bN oN) := by
          simpa [Gen.tg3json__bn_div_rem64] using
            frameLocals2_0 (.ptr bN oN) (.int IntTy.u64 (bnVal wsD))
        have hfl1 : frameLocals Gen.tg3json__bn_div_rem64.params
            [.ptr bN oN, .int IntTy.u64 (bnVal wsD)] 1 =
            some (.int IntTy.u64 (bnVal wsD)) := by
          simpa [Gen.tg3json__bn_div_rem64] using
            frameLocals2_1 (.ptr bN oN) (.int IntTy.u64 (bnVal wsD))
        obtain ⟨lcCal, m', hdivBody, hAtRem, hvalRem, hfrDiv⟩ :=
          tg3json__bn_div_rem64_correct (lc := frameLocals [0, 1]
              [.ptr bN oN, .int IntTy.u64 (bnVal wsD)]) (m := m) (ro := ro)
            (b := bN) (o := oN) (ws := wsN) (d := bnVal wsD)
            hfl0 hfl1 hNumAt hd0 hd63 hqmax hro
        -- the theorem returns remainder list separately; repackage
        have hcallDiv : ExS Gen.prog ⟨lc3, m, ro⟩
            (.call (some 2) Gen.fid_tg3json__bn_div_rem64 [.var 0, .var 3])
            .normal
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ := by
          have h := ExS.call_dst (p := Gen.prog)
            (d := 2) (f := Gen.fid_tg3json__bn_div_rem64)
            (args := [.var 0, .var 3])
            (vs := [.ptr bN oN, .int IntTy.u64 (bnVal wsD)])
            (fn := Gen.tg3json__bn_div_rem64)
            hargsDiv rfl rfl hdivBody
          simpa using h
        have hretVar : ExS Gen.prog
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩
            (.ret (some (.var 2)))
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ :=
          ExS.ret (EvE.var (p := Gen.prog)
            (s := ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩)
            (i := 2) (by simp [Locals.upd]))
        have hinnerRet : ExS Gen.prog ⟨lc3, m, ro⟩
            (.seq (.call (some 2) Gen.fid_tg3json__bn_div_rem64 [.var 0, .var 3])
              (.ret (some (.var 2))))
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ :=
          ExS.seq hcallDiv hretVar
        have hinnerIte : ExS Gen.prog ⟨lc3, m, ro⟩
            (.ite (.bin .le (some IntTy.i32)
              (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
              (.const (.int IntTy.i32 63)))
              (.seq (.call (some 2) Gen.fid_tg3json__bn_div_rem64 [.var 0, .var 3])
                (.ret (some (.var 2)))) .skip)
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ :=
          ExS.ite (bc := true) hbleEval (truthy_boolVal true) hinnerRet
        have hsmallRet : ExS Gen.prog ⟨lc0, m, ro⟩ drSmallDenBranch
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ := by
          unfold drSmallDenBranch
          exact ExS.seq hset3 hinnerIte
        have hite3Ret : ExS Gen.prog ⟨lc0, m, ro⟩
            (.ite (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
              drSmallDenBranch .skip)
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ :=
          ExS.ite (bc := true) hcondLeT (truthy_boolVal true) hsmallRet
        have hlast : ExS Gen.prog ⟨lc0, m, ro⟩
            (.seq
              (.ite (.bin .le (some IntTy.i32) drLoadLenD
                (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
              drBinLoopPart)
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m', ro⟩ :=
          ExS.seq_ret hite3Ret
        -- instantiate div_rem64 theorem output (it was obtained as a pair list)
        -- the theorem's remainder list is `bnRemLimbs (bnVal wsN % bnVal wsD)`
        have hAtRem' : BnAt m' bN oN (bnRemLimbs (bnVal wsN % bnVal wsD)) := hAtRem
        have hvalRem' : bnVal (bnRemLimbs (bnVal wsN % bnVal wsD)) =
            bnVal wsN % bnVal wsD := hvalRem
        have hDenPres : BnAt m' bD oD wsD :=
          BnAt.preserve (m := m) (m' := m') (b := bN) (o := oN)
            (b' := bD) (o' := oD) (ws := wsD) hDenAt hfrDiv hDisj
        exact ⟨lc3.upd 2 (.int IntTy.u64 (bnVal wsN / bnVal wsD)), m',
          bnRemLimbs (bnVal wsN % bnVal wsD), hlast, hAtRem', hvalRem',
          hDenPres, hfrDiv⟩
      · have hbl63F : ¬ u64BitLen (bnVal wsD) ≤ 63 := hbl63
        have hbleEval : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .le (some IntTy.i32)
              (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
              (.const (.int IntTy.i32 63)))
            (boolVal false) := by
          have h := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, ro⟩)
            (op := .le) (t := some IntTy.i32) hblCall
            (EvE.const (.int IntTy.i32 63))
            (evalBin_le_i32_small (u64BitLen (bnVal wsD)) 63
              (by omega) (by decide))
          have hdec : decide (u64BitLen (bnVal wsD) ≤ 63) = false :=
            decide_eq_false hbl63F
          simpa [hdec] using h
        have hinnerSkip : ExS Gen.prog ⟨lc3, m, ro⟩
            (.ite (.bin .le (some IntTy.i32)
              (.call Gen.fid_tg3json__bn_bitlen_u64 [.var 3])
              (.const (.int IntTy.i32 63)))
              (.seq (.call (some 2) Gen.fid_tg3json__bn_div_rem64 [.var 0, .var 3])
                (.ret (some (.var 2)))) .skip) .normal ⟨lc3, m, ro⟩ :=
          ExS.ite (bc := false) hbleEval (truthy_boolVal false) ExS.skip
        have hsmallNorm : ExS Gen.prog ⟨lc0, m, ro⟩ drSmallDenBranch
            .normal ⟨lc3, m, ro⟩ := by
          unfold drSmallDenBranch
          exact ExS.seq hset3 hinnerSkip
        have hite3Norm : ExS Gen.prog ⟨lc0, m, ro⟩
            (.ite (.bin .le (some IntTy.i32) drLoadLenD
              (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
            .normal ⟨lc3, m, ro⟩ :=
          ExS.ite (bc := true) hcondLeT (truthy_boolVal true) hsmallNorm
        obtain ⟨lc', m', wsR, hbin, hAtNR, hvalR, hAtDR, hfr⟩ :=
          hBinPart lc3 h3_0 h3_1 h3_2
        have hlast : ExS Gen.prog ⟨lc0, m, ro⟩
            (.seq
              (.ite (.bin .le (some IntTy.i32) drLoadLenD
                (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
              drBinLoopPart)
            (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
            ⟨lc', m', ro⟩ :=
          ExS.seq hite3Norm hbin
        exact ⟨lc', m', wsR, hlast, hAtNR, hvalR, hAtDR, hfr⟩
    · have hcondLeF : EvE Gen.prog ⟨lc0, m, ro⟩
          (.bin .le (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2)))
          (boolVal false) := by
        have hdec : decide (wsD.length ≤ 2) = false := decide_eq_false hdle
        simpa [hdec] using hcondLe
      have hite3Norm : ExS Gen.prog ⟨lc0, m, ro⟩
          (.ite (.bin .le (some IntTy.i32) drLoadLenD
            (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
          .normal ⟨lc0, m, ro⟩ :=
        ExS.ite (bc := false) hcondLeF (truthy_boolVal false) ExS.skip
      obtain ⟨lc', m', wsR, hbin, hAtNR, hvalR, hAtDR, hfr⟩ :=
        hBinPart lc0 h0_0 h1_0 h2_0
      have hlast : ExS Gen.prog ⟨lc0, m, ro⟩
          (.seq
            (.ite (.bin .le (some IntTy.i32) drLoadLenD
              (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
            drBinLoopPart)
          (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD))))
          ⟨lc', m', ro⟩ :=
        ExS.seq hite3Norm hbin
      exact ⟨lc', m', wsR, hlast, hAtNR, hvalR, hAtDR, hfr⟩
  obtain ⟨lc', m', wsR, hlast, hAtNR, hvalR, hAtDR, hfr⟩ := hTail
  have hseq2 : ExS Gen.prog ⟨lc0, m, ro⟩
      (.seq
        (.ite (.bin .gt (some IntTy.i32) drLoadLenN
          (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2))))
          drRetZero .skip)
        (.seq
          (.ite (.bin .le (some IntTy.i32) drLoadLenD
            (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
          drBinLoopPart))
      (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ :=
    ExS.seq hite2 hlast
  have hseq1 : ExS Gen.prog ⟨lc0, m, ro⟩
      (.seq
        (.ite (.bin .eq (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 0)))
          drRetZero .skip)
        (.seq
          (.ite (.bin .gt (some IntTy.i32) drLoadLenN
            (.bin .add (some IntTy.i32) drLoadLenD (.const (.int IntTy.i32 2))))
            drRetZero .skip)
          (.seq
            (.ite (.bin .le (some IntTy.i32) drLoadLenD
              (.const (.int IntTy.i32 2))) drSmallDenBranch .skip)
            drBinLoopPart)))
      (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ :=
    ExS.seq hite1 hseq2
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_div_rem.body
      (.ret (some (.int IntTy.u64 (bnVal wsN / bnVal wsD)))) ⟨lc', m', ro⟩ := by
    rw [dr_body_eq]
    unfold drBody
    exact ExS.seq hset2 hseq1
  exact ⟨lc', m', wsR, hbody, hAtNR, hvalR, hAtDR, hfr⟩
