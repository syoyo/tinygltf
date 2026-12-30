/-
  T4: bignum comparison and subtraction with a shifted operand.

  This file proves `tg3json__bn_cmp_shl` (Gen fid 90) and
  `tg3json__bn_sub_shl` (Gen fid 91), together with the pure arithmetic
  specification of shifting a little-endian limb list left by `k` bits.
-/
import GlTF.C.Proofs.T4Bignum

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 3000

/-! ## Pure limb-level shift specification -/

/-- Process a little-endian limb list from the low end, shifting by `bits`
    (`0 ≤ bits < 32`) and propagating `carry` from the previous limb.
    The final carry is omitted when zero, matching a canonical limb list. -/
def shlBitsFrom : List Nat → Nat → Nat → List Nat
  | [], _bits, carry => if carry = 0 then [] else [carry]
  | w :: ws, bits, carry =>
      (((w * 2 ^ bits) % 4294967296) + carry) ::
        shlBitsFrom ws bits (w / 2 ^ (32 - bits))

/-- Carry out of the top limb when shifting by `bits`. -/
def shlTopCarry (ws : List Nat) (bits : Nat) : Nat :=
  match ws.getLast? with
  | none => 0
  | some w => w / 2 ^ (32 - bits)

/-- Canonical little-endian limbs of `bnVal ws * 2^k` for a canonical nonempty
    limb list `ws`.  When `ws = []` this is a (possibly nonempty) zero list;
    its value is still `0`. -/
def shiftLimbList (ws : List Nat) (k : Nat) : List Nat :=
  List.replicate (k / 32) 0 ++ shlBitsFrom ws (k % 32) 0

/-- Value comparison used by `tg3json__bn_cmp_shl`: a signed i32 result
    encoded as a `Nat` (so `-1` is `4294967295`). -/
def bnSignCmp (x y : Nat) : Nat :=
  if x < y then 4294967295 else if x > y then 1 else 0

/-- Compare `wa` with `wb << k`, returning the i32 encoding used by the C
    functions. -/
def cmpShlVal (wa wb k : Nat) : Nat := bnSignCmp wa (wb * 2 ^ k)

/-- Expected updated value of `wa - (wb << k)`. -/
def subShlVal (wa wb k : Nat) : Nat := wa - wb * 2 ^ k

theorem bnSignCmp_eq_zero_iff (x y : Nat) :
    bnSignCmp x y = 0 ↔ x = y := by
  unfold bnSignCmp
  by_cases hlt : x < y
  · simp only [if_pos hlt]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases hgt : x > y
    · simp only [if_neg hlt, if_pos hgt]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · simp only [if_neg hlt, if_neg hgt]
      constructor
      · intro _
        exact Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
      · intro _; trivial

theorem bnSignCmp_eq_one_iff (x y : Nat) :
    bnSignCmp x y = 1 ↔ x > y := by
  unfold bnSignCmp
  by_cases hlt : x < y
  · simp only [if_pos hlt]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases hgt : x > y
    · simp only [if_neg hlt, if_pos hgt]
      constructor
      · intro _; exact hgt
      · intro _; trivial
    · simp only [if_neg hlt, if_neg hgt]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega

theorem bnSignCmp_eq_neg_one_iff (x y : Nat) :
    bnSignCmp x y = 4294967295 ↔ x < y := by
  unfold bnSignCmp
  by_cases hlt : x < y
  · simp only [if_pos hlt]
    constructor
    · intro _; exact hlt
    · intro _; trivial
  · by_cases hgt : x > y
    · simp only [if_neg hlt, if_pos hgt]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · simp only [if_neg hlt, if_neg hgt]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega

theorem bnSignCmp_i32_toInt_ge_zero_iff (x y : Nat) :
    IntTy.i32.toInt (bnSignCmp x y) ≥ 0 ↔ x ≥ y := by
  unfold bnSignCmp
  have hneg : IntTy.toInt IntTy.i32 4294967295 = -1 := by
    rw [toInt_i32_eq 4294967295 (by decide)]
    have hn : ¬ (4294967295 < 2147483648) := by decide
    simp [hn]
  have hone : IntTy.toInt IntTy.i32 1 = 1 := by
    rw [toInt_i32_eq 1 (by decide)]; simp
  have hzero : IntTy.toInt IntTy.i32 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  by_cases hlt : x < y
  · simp only [if_pos hlt, hneg]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases hgt : x > y
    · simp only [if_neg hlt, if_pos hgt, hone]
      constructor
      · intro _; exact Nat.le_of_lt hgt
      · intro _; decide
    · simp only [if_neg hlt, if_neg hgt, hzero]
      constructor
      · intro _; exact Nat.le_of_not_lt hlt
      · intro _; decide

theorem cmpShlVal_eq_zero_iff (wa wb k : Nat) :
    cmpShlVal wa wb k = 0 ↔ wa = wb * 2 ^ k :=
  bnSignCmp_eq_zero_iff wa (wb * 2 ^ k)

theorem cmpShlVal_eq_one_iff (wa wb k : Nat) :
    cmpShlVal wa wb k = 1 ↔ wa > wb * 2 ^ k :=
  bnSignCmp_eq_one_iff wa (wb * 2 ^ k)

theorem cmpShlVal_eq_neg_one_iff (wa wb k : Nat) :
    cmpShlVal wa wb k = 4294967295 ↔ wa < wb * 2 ^ k :=
  bnSignCmp_eq_neg_one_iff wa (wb * 2 ^ k)

theorem cmpShlVal_i32_toInt_ge_zero_iff (wa wb k : Nat) :
    IntTy.i32.toInt (cmpShlVal wa wb k) ≥ 0 ↔ wa ≥ wb * 2 ^ k :=
  bnSignCmp_i32_toInt_ge_zero_iff wa (wb * 2 ^ k)

/-! ## Arithmetic of `shlBitsFrom` -/

/-- One limb step of a left shift by `bits < 32`. -/
theorem shl_step_spec (w bits carry : Nat) (hbits : bits < 32)
    (hw : w < 4294967296) (hcarry : carry < 2 ^ bits) :
    (((w * 2 ^ bits) % 4294967296) + carry < 4294967296) ∧
    (w / 2 ^ (32 - bits) < 2 ^ bits) ∧
    (w * 2 ^ bits + carry =
      (((w * 2 ^ bits) % 4294967296) + carry) +
        4294967296 * (w / 2 ^ (32 - bits))) := by
  have hB : (4294967296 : Nat) = 2 ^ 32 := by decide
  have hdivpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
  have hpow : (2 : Nat) ^ (32 - bits) * 2 ^ bits = 4294967296 := by
    rw [← Nat.pow_add, show (32 - bits) + bits = 32 by omega]
  let d := (2 : Nat) ^ (32 - bits)
  let q := w / d
  let r := w % d
  have hwd : w = d * q + r := (Nat.div_add_mod w d).symm
  have hr : r < d := Nat.mod_lt w hdivpos
  have hqr : q < 2 ^ bits := by
    have hlt : w < 2 ^ bits * d := by
      rw [Nat.mul_comm, hpow]; exact hw
    exact (Nat.div_lt_iff_lt_mul hdivpos).mpr hlt
  have hqeq : w / 2 ^ (32 - bits) = q := rfl
  have hmul : d * q * 2 ^ bits = 4294967296 * q := by
    calc d * q * 2 ^ bits = (d * 2 ^ bits) * q := by ac_rfl
      _ = 4294967296 * q := by rw [hpow]
  have hw2 : w * 2 ^ bits = r * 2 ^ bits + 4294967296 * q := by
    rw [hwd, Nat.add_mul, hmul, Nat.add_comm]
  have hrlt : r * 2 ^ bits < 4294967296 := by
    have hpowpos : 0 < (2 : Nat) ^ bits := Nat.pow_pos (by decide)
    have h := Nat.mul_lt_mul_of_pos_right hr hpowpos
    calc r * 2 ^ bits < d * 2 ^ bits := h
      _ = 4294967296 := hpow
  have hlow : w * 2 ^ bits % 4294967296 = r * 2 ^ bits := by
    rw [hw2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hrlt
  have hsum : w * 2 ^ bits = r * 2 ^ bits + 4294967296 * q := hw2
  have hbound : r * 2 ^ bits + 2 ^ bits ≤ 4294967296 := by
    have hle : r + 1 ≤ d := by omega
    have hmul_le : (r + 1) * 2 ^ bits ≤ d * 2 ^ bits :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hmul_le
    rw [hpow] at hmul_le
    exact hmul_le
  have hout : r * 2 ^ bits + carry < 4294967296 := by
    have hcarry' : carry < 2 ^ bits := hcarry
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hlow]; exact hout
  · rw [hqeq]; exact hqr
  · rw [hlow, hsum, hqeq]
    ac_rfl

theorem shlBitsFrom_spec (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32)
    (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    bnVal (shlBitsFrom ws bits carry) = bnVal ws * 2 ^ bits + carry ∧
    (∀ v ∈ shlBitsFrom ws bits carry, v < 4294967296) := by
  induction ws generalizing carry with
  | nil =>
    by_cases hc : carry = 0
    · subst hc
      simp [shlBitsFrom]
    · have hsf : shlBitsFrom [] bits carry = [carry] := by simp [shlBitsFrom, hc]
      constructor
      · rw [hsf]; simp [bnVal_cons]
      · intro v hv
        rw [hsf] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        subst hv
        have hpowlt : (2 : Nat) ^ bits < 4294967296 := by
          have h31 : (2 : Nat) ^ 31 < 4294967296 := by decide
          have hle : (2 : Nat) ^ bits ≤ 2 ^ 31 :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
  | cons w ws ih =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ ws, v < 4294967296 := fun v hv => hws v (by simp [hv])
    obtain ⟨hlt, hcarry', hval⟩ := shl_step_spec w bits carry hbits hw hcarry
    have ih' := ih (w / 2 ^ (32 - bits)) hws' hcarry'
    constructor
    · change bnVal (shlBitsFrom (w :: ws) bits carry) = _
      simp only [shlBitsFrom, bnVal_cons]
      rw [ih'.1]
      calc (((w * 2 ^ bits) % 4294967296) + carry) +
            4294967296 * (bnVal ws * 2 ^ bits + w / 2 ^ (32 - bits))
          = (((w * 2 ^ bits) % 4294967296) + carry +
              4294967296 * (w / 2 ^ (32 - bits))) +
              4294967296 * (bnVal ws * 2 ^ bits) := by
              rw [Nat.mul_add]; ac_rfl
        _ = (w * 2 ^ bits + carry) + 4294967296 * (bnVal ws * 2 ^ bits) := by
              rw [← hval]
        _ = (w + 4294967296 * bnVal ws) * 2 ^ bits + carry := by
              rw [Nat.add_mul, Nat.mul_assoc]
              ac_rfl
    · intro v hv
      simp only [shlBitsFrom] at hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst hv; exact hlt
      · exact ih'.2 v hv

theorem shlBitsFrom_lt_top (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    ∀ v ∈ shlBitsFrom ws bits carry, v < 4294967296 :=
  (shlBitsFrom_spec ws bits carry hbits hws hcarry).2

theorem shlBitsFrom_val (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    bnVal (shlBitsFrom ws bits carry) = bnVal ws * 2 ^ bits + carry :=
  (shlBitsFrom_spec ws bits carry hbits hws hcarry).1

/-- The top carry of a nonempty list is independent of the incoming carry,
    and the length of `shlBitsFrom` is the list length plus one for it. -/
theorem shlBitsFrom_length_cons (w : Nat) (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hw : w < 4294967296)
    (hws : ∀ v ∈ ws, v < 4294967296) :
    (shlBitsFrom (w :: ws) bits carry).length =
      (w :: ws).length +
        (if shlTopCarry (w :: ws) bits = 0 then 0 else 1) := by
  induction ws generalizing w carry with
  | nil =>
    have htop : shlTopCarry [w] bits = w / 2 ^ (32 - bits) := by
      simp [shlTopCarry]
    by_cases hc : w / 2 ^ (32 - bits) = 0
    · simp [shlBitsFrom, hc, htop]
    · simp [shlBitsFrom, hc, htop]
  | cons w2 ws ih =>
    have hw2 : w2 < 4294967296 := hws w2 (by simp)
    have hws2 : ∀ v ∈ ws, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have htop : shlTopCarry (w :: w2 :: ws) bits = shlTopCarry (w2 :: ws) bits := by
      simp [shlTopCarry, List.getLast?_cons]
    rw [show shlBitsFrom (w :: w2 :: ws) bits carry =
      (((w * 2 ^ bits) % 4294967296) + carry) ::
        shlBitsFrom (w2 :: ws) bits (w / 2 ^ (32 - bits)) from rfl]
    simp only [List.length_cons]
    have hrec := ih w2 (w / 2 ^ (32 - bits)) hw2 hws2
    rw [hrec, htop]
    simp only [List.length_cons]
    omega

theorem sxl_bnVal_replicate_zero (q : Nat) :
    bnVal (List.replicate q 0) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, bnVal_cons, ih, Nat.mul_zero, Nat.add_zero]

theorem sxl_mul_pow_mod (w b : Nat) (hb : b < 32) :
    (w * 2 ^ b) % 4294967296 = (w % 2 ^ (32 - b)) * 2 ^ b := by
  have hden : 2 ^ (32 - b) * 2 ^ b = 4294967296 := by
    rw [← Nat.pow_add]
    have hexp : 32 - b + b = 32 := by omega
    rw [hexp]
  rw [← hden, Nat.mul_mod_mul_right]

theorem shiftLimbList_val (ws : List Nat) (k : Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    bnVal (shiftLimbList ws k) = bnVal ws * 2 ^ k := by
  unfold shiftLimbList
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hcarry : 0 < (2 : Nat) ^ (k % 32) := Nat.pow_pos (by decide)
  have hval := shlBitsFrom_val ws (k % 32) 0 hbits hws hcarry
  rw [bnVal_append, sxl_bnVal_replicate_zero, Nat.zero_add, List.length_replicate]
  rw [hval, Nat.add_zero]
  have hk : 32 * (k / 32) + k % 32 = k := Nat.div_add_mod k 32
  have hpowleft : (4294967296 : Nat) ^ (k / 32) = 2 ^ (32 * (k / 32)) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
  rw [hpowleft]
  calc (2 : Nat) ^ (32 * (k / 32)) * (bnVal ws * 2 ^ (k % 32))
      = bnVal ws * (2 ^ (32 * (k / 32)) * 2 ^ (k % 32)) := by ac_rfl
    _ = bnVal ws * 2 ^ (32 * (k / 32) + k % 32) := by rw [← Nat.pow_add]
    _ = bnVal ws * 2 ^ k := by rw [hk]

theorem shiftLimbList_lt (ws : List Nat) (k : Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    ∀ v ∈ shiftLimbList ws k, v < 4294967296 := by
  intro v hv
  unfold shiftLimbList at hv
  rcases List.mem_append.mp hv with hv | hv
  · rw [List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩
    decide
  · have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hcarry : 0 < (2 : Nat) ^ (k % 32) := Nat.pow_pos (by decide)
    exact shlBitsFrom_lt_top ws (k % 32) 0 hbits hws hcarry v hv

/-- Limb length computed by `tg3json__bn_cmp_shl` (after the empty-`b` early
    return). -/
def cmpShlBlen (ws : List Nat) (k : Nat) : Nat :=
  let words := k / 32
  let bits := k % 32
  let blen0 := ws.length + words + (if bits = 0 then 0 else 1)
  if bits ≠ 0 ∧ shlTopCarry ws bits = 0 then blen0 - 1 else blen0

theorem shlTopCarry_zero_of_b0 {ws : List Nat}
    (hmem : ∀ v ∈ ws, v < 4294967296) :
    shlTopCarry ws 0 = 0 := by
  unfold shlTopCarry
  cases hlast : ws.getLast? with
  | none => rfl
  | some x =>
    have hx : x ∈ ws := List.mem_of_getLast? hlast
    have hlt : x < 2 ^ 32 := by
      have := hmem x hx
      simpa using this
    have h32 : 32 - 0 = 32 := rfl
    rw [h32]
    exact Nat.div_eq_of_lt hlt

theorem shiftLimbList_length_nonempty (w : Nat) (ws : List Nat) (k : Nat)
    (hw : w < 4294967296) (hws : ∀ v ∈ ws, v < 4294967296) :
    (shiftLimbList (w :: ws) k).length = cmpShlBlen (w :: ws) k := by
  have hmem : ∀ v ∈ w :: ws, v < 4294967296 := by
    intro v hv; rcases List.mem_cons.mp hv with rfl | hv
    · exact hw
    · exact hws v hv
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  unfold shiftLimbList cmpShlBlen
  rw [List.length_append, List.length_replicate]
  rw [shlBitsFrom_length_cons w ws (k % 32) 0 hbits hw hws]
  by_cases hb0 : k % 32 = 0
  · have htop0 : shlTopCarry (w :: ws) (k % 32) = 0 := by
      rw [hb0]; exact shlTopCarry_zero_of_b0 hmem
    have htop0' : shlTopCarry (w :: ws) 0 = 0 := by simpa [hb0] using htop0
    simp only [hb0, htop0', if_true, Nat.sub_zero, ne_eq, not_true_eq_false,
      false_and, false_iff, if_false]
    omega
  · by_cases htop : shlTopCarry (w :: ws) (k % 32) = 0
    · simp only [hb0, if_false, if_true, htop, ne_eq, not_false_eq_true,
        true_and, and_true]
      omega
    · simp only [hb0, if_false, htop, ne_eq, not_false_eq_true,
        true_and, and_false, if_false]
      omega

/-- Pointwise value read from the source limbs when shifting by `bits`, at
    word index `idx` of the shifted result. -/
def shlLimbAt (ws : List Nat) (bits idx : Nat) : Nat :=
  (if bits = 0 then ws.getD idx 0
   else (ws.getD idx 0 * 2 ^ bits) % 4294967296) +
  (if bits ≠ 0 ∧ 1 ≤ idx then ws.getD (idx - 1) 0 / 2 ^ (32 - bits) else 0)

/-- Word `i` of `bnVal ws * 2^k`. -/
def shlWordAt (ws : List Nat) (k i : Nat) : Nat :=
  if i < k / 32 then 0
  else shlLimbAt ws (k % 32) (i - k / 32)

theorem shlBitsFrom_getD (ws : List Nat) (bits carry idx : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296) :
    (shlBitsFrom ws bits carry).getD idx 0 =
      shlLimbAt ws bits idx + (if idx = 0 then carry else 0) := by
  induction ws generalizing carry idx with
  | nil =>
    unfold shlLimbAt
    have hget0 : ([] : List Nat).getD idx 0 = 0 := by
      cases idx <;> rfl
    by_cases hc : carry = 0
    · simp [shlBitsFrom, hc, hget0]
    · cases idx with
      | zero => simp [shlBitsFrom, hc]
      | succ n =>
        have hsf : shlBitsFrom [] bits carry = [carry] := by simp [shlBitsFrom, hc]
        simp [hsf, hget0]
  | cons w ws ih =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ ws, v < 4294967296 := fun v hv => hws v (by simp [hv])
    cases idx with
    | zero =>
      unfold shlLimbAt
      simp only [shlBitsFrom, List.getD_cons_zero, List.getD_cons_succ]
      have h00 : (w :: ws).getD 0 0 = w := rfl
      rw [h00]
      by_cases hb0 : bits = 0
      · subst bits
        simp [Nat.mod_eq_of_lt hw]
      · simp [hb0]
    | succ n =>
      simp only [shlBitsFrom, List.getD_cons_succ]
      have hrec := ih (w / 2 ^ (32 - bits)) n hws'
      rw [hrec]
      unfold shlLimbAt
      cases n with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero,
          Nat.zero_le, Nat.le_refl, if_true, Nat.not_succ_le_zero, false_and,
          and_false, if_false, Nat.add_zero, Nat.succ_ne_zero]
        -- Need compare w/2^(32-bits) with bits=0 division by 2^32
        by_cases hb0 : bits = 0
        · subst bits
          have hdiv : w / 2 ^ 32 = 0 := Nat.div_eq_of_lt hw
          simp [hdiv]
        · simp [hb0]
      | succ m =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.le_refl,
          if_true, Nat.succ_ne_zero, if_false, Nat.add_zero, Nat.add_sub_cancel]
        by_cases hb0 : bits = 0
        · subst bits
          simp
        · simp [hb0]

theorem getD_replicate_zero (n i : Nat) :
    (List.replicate n 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i < n <;> simp [h]

theorem getD_append_zero (l1 l2 : List Nat) (i : Nat) :
    (l1 ++ l2).getD i 0 =
      if i < l1.length then l1.getD i 0 else l2.getD (i - l1.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < l1.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

theorem shlWordAt_eq_shiftLimbList_getD (ws : List Nat) (k i : Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    shlWordAt ws k i = (shiftLimbList ws k).getD i 0 := by
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  unfold shlWordAt shiftLimbList
  rw [getD_append_zero, List.length_replicate]
  by_cases hi : i < k / 32
  · simp [hi, getD_replicate_zero]
  · have hnot : ¬ i < k / 32 := hi
    simp only [hnot, if_false]
    rw [shlBitsFrom_getD ws (k % 32) 0 (i - k / 32) hbits hws]
    simp

/-! ## Zero/length facts for shifted limb lists -/

theorem shl_low_ne_zero (w bits : Nat) (hbits : bits < 32)
    (hw : w < 4294967296) (hw0 : w ≠ 0)
    (htop : w / 2 ^ (32 - bits) = 0) :
    (w * 2 ^ bits) % 4294967296 ≠ 0 := by
  by_cases hb0 : bits = 0
  · subst bits
    have hmod : w * 2 ^ 0 % 4294967296 = w := by
      rw [show (2 : Nat) ^ 0 = 1 by decide, Nat.mul_one]
      exact Nat.mod_eq_of_lt hw
    rw [hmod]
    exact hw0
  · have hdpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
    have hlt : w < 2 ^ (32 - bits) := Nat.lt_of_div_eq_zero hdpos htop
    have hpowpos : 0 < (2 : Nat) ^ bits := Nat.pow_pos (by decide)
    have hm := Nat.mul_lt_mul_of_pos_right hlt hpowpos
    have hpow_eq : 2 ^ (32 - bits) * 2 ^ bits = 4294967296 := by
      rw [← Nat.pow_add, show 32 - bits + bits = 32 by omega]
    rw [hpow_eq] at hm
    rw [Nat.mod_eq_of_lt hm]
    exact Nat.mul_ne_zero hw0 (Nat.pos_iff_ne_zero.mp hpowpos)

theorem shlBitsFrom_last_ne_zero (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hne : ws ≠ []) (hcanon : BnCanon ws) :
    (shlBitsFrom ws bits carry).getLast? ≠ some 0 := by
  induction ws generalizing carry with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    cases rest with
    | nil =>
      have hw0 : w ≠ 0 := by
        unfold BnCanon at hcanon
        simpa using hcanon
      let carry' := w / 2 ^ (32 - bits)
      let out := ((w * 2 ^ bits) % 4294967296) + carry
      by_cases hc : carry' = 0
      · have houtne : out ≠ 0 := by
          have hlow := shl_low_ne_zero w bits hbits hw hw0 hc
          unfold out
          omega
        have hres : shlBitsFrom [w] bits carry = [out] := by
          simp [shlBitsFrom, carry', hc, out]
        rw [hres]
        simp [houtne]
      · have hcarryne : carry' ≠ 0 := hc
        have hres : shlBitsFrom [w] bits carry = [out, carry'] := by
          simp [shlBitsFrom, carry', hc, out]
        rw [hres]
        simp [hcarryne]
    | cons w2 tail =>
      have hrestne : w2 :: tail ≠ [] := by simp
      have hcanonRest : BnCanon (w2 :: tail) := by
        unfold BnCanon at hcanon ⊢
        simpa using hcanon
      have hrestshlne : shlBitsFrom (w2 :: tail) bits (w / 2 ^ (32 - bits)) ≠ [] := by
        simp [shlBitsFrom]
      have hih := ih (w / 2 ^ (32 - bits)) hws' hrestne hcanonRest
      rw [show shlBitsFrom (w :: w2 :: tail) bits carry =
        (((w * 2 ^ bits) % 4294967296) + carry) ::
          shlBitsFrom (w2 :: tail) bits (w / 2 ^ (32 - bits)) from rfl]
      rw [List.getLast?_cons_of_ne_nil hrestshlne]
      exact hih

theorem shiftLimbList_ne_nil {ws : List Nat} (k : Nat) (hne : ws ≠ []) :
    shiftLimbList ws k ≠ [] := by
  unfold shiftLimbList
  intro h
  rw [List.append_eq_nil_iff] at h
  have hshl : shlBitsFrom ws (k % 32) 0 = [] := h.2
  cases ws with
  | nil => exact hne rfl
  | cons w rest => simp [shlBitsFrom] at hshl

theorem shiftLimbList_canon {ws : List Nat} (k : Nat)
    (hwords : ∀ w ∈ ws, w < 4294967296)
    (hne : ws ≠ []) (hcanon : BnCanon ws) :
    BnCanon (shiftLimbList ws k) := by
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hlast := shlBitsFrom_last_ne_zero ws (k % 32) 0 hbits hwords hne hcanon
  have hneL : shlBitsFrom ws (k % 32) 0 ≠ [] := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons w rest => simp [shlBitsFrom]
  unfold shiftLimbList BnCanon
  rw [List.getLast?_append]
  cases hget : (shlBitsFrom ws (k % 32) 0).getLast? with
  | none =>
    have hemp : shlBitsFrom ws (k % 32) 0 = [] := List.getLast?_eq_none_iff.mp hget
    exact absurd hemp hneL
  | some v =>
    have hv : v ≠ 0 := by
      intro hv0
      apply hlast
      rw [hget, hv0]
    simp [hget, hv]

theorem cmpShlBlen_ge_one {ws : List Nat} {k : Nat} (hne : ws ≠ []) :
    1 ≤ cmpShlBlen ws k := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w rest =>
    unfold cmpShlBlen
    dsimp only
    have hlen : 1 ≤ (w :: rest).length := by simp
    by_cases hbits : k % 32 = 0
    · have hcondF : ¬ (k % 32 ≠ 0 ∧ shlTopCarry (w :: rest) (k % 32) = 0) := by
        intro h; exact h.1 hbits
      rw [if_neg hcondF, if_pos hbits]
      omega
    · by_cases htop : shlTopCarry (w :: rest) (k % 32) = 0
      · rw [if_pos ⟨hbits, htop⟩, if_neg hbits]
        omega
      · have hcondF : ¬ (k % 32 ≠ 0 ∧ shlTopCarry (w :: rest) (k % 32) = 0) := by
          intro h; exact htop h.2
        rw [if_neg hcondF, if_neg hbits]
        omega

/-- A canonical nonzero bignum's value is at least `2^(32*(len-1))`. -/
theorem shl_bnVal_ge_pow_len {ws : List Nat} (hc : BnCanon ws) (hne : ws ≠ []) :
    2 ^ (32 * (ws.length - 1)) ≤ bnVal ws := by
  have hlast := List.getLast?_eq_getLast hne
  have hcanon := hc
  unfold BnCanon at hcanon
  rw [hlast] at hcanon
  have htop : ws.getLast hne ≠ 0 := by
    intro h0
    exact hcanon (by rw [h0])
  have hval2 : bnVal ws = bnVal ws.dropLast +
      4294967296 ^ ws.dropLast.length * ws.getLast hne := by
    have hcong := congrArg bnVal (List.dropLast_concat_getLast hne).symm
    exact hcong.trans (bnVal_single ws.dropLast (ws.getLast hne))
  have hge1 : 1 ≤ ws.getLast hne := Nat.succ_le_of_lt (Nat.pos_of_ne_zero htop)
  have hmul : 4294967296 ^ ws.dropLast.length ≤
      4294967296 ^ ws.dropLast.length * ws.getLast hne := by
    calc 4294967296 ^ ws.dropLast.length =
        4294967296 ^ ws.dropLast.length * 1 := by rw [Nat.mul_one]
      _ ≤ 4294967296 ^ ws.dropLast.length * ws.getLast hne :=
          Nat.mul_le_mul_left _ hge1
  have hlen' : ws.dropLast.length = ws.length - 1 := List.length_dropLast
  have heq : 4294967296 ^ ws.dropLast.length =
      2 ^ (32 * (ws.length - 1)) := by
    rw [hlen', show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
  rw [heq] at hmul
  rw [heq] at hval2
  rw [hval2]
  exact Nat.le_trans hmul (Nat.le_add_left _ _)

theorem bnVal_lt_pow_len {ws : List Nat}
    (hws : ∀ w ∈ ws, w < 4294967296) :
    bnVal ws < 4294967296 ^ ws.length :=
  bnVal_lt_pow hws

theorem shiftLimbList_len_mono {ws : List Nat} {k : Nat}
    (hwords : ∀ w ∈ ws, w < 4294967296) (hne : ws ≠ []) :
    (shiftLimbList ws k).length = cmpShlBlen ws k := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w rest =>
    have hw : w < 4294967296 := hwords w (by simp)
    have hrest : ∀ v ∈ rest, v < 4294967296 := fun v hv => hwords v (by simp [hv])
    exact shiftLimbList_length_nonempty w rest k hw hrest

/-! ## Comparing values by reversed limb lists -/

theorem bnSignCmp_add_right (x y c : Nat) :
    bnSignCmp (x + c) (y + c) = bnSignCmp x y := by
  unfold bnSignCmp
  by_cases hlt : x < y
  · have hlt' : x + c < y + c := by omega
    simp [hlt, hlt']
  · by_cases hgt : x > y
    · have hgt' : x + c > y + c := by omega
      have hnlt : ¬ x + c < y + c := by omega
      simp [hlt, hgt, hnlt, hgt']
    · have heq : x = y := by omega
      subst heq
      simp

theorem bnVal_reverse_cons (u : Nat) (us : List Nat) :
    bnVal (u :: us).reverse =
      bnVal us.reverse + 4294967296 ^ us.length * u := by
  rw [List.reverse_cons, bnVal_append, List.length_reverse]
  simp [bnVal_cons]

theorem cmpLimbsDown_reverse_sign (xr yr : List Nat)
    (hx : ∀ w ∈ xr, w < 4294967296)
    (hy : ∀ w ∈ yr, w < 4294967296)
    (hlen : xr.length = yr.length) :
    cmpLimbsDown xr yr = bnSignCmp (bnVal xr.reverse) (bnVal yr.reverse) := by
  induction xr generalizing yr with
  | nil =>
    have hyr : yr = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hyr
    simp [cmpLimbsDown, bnSignCmp]
  | cons u us ih =>
    cases yr with
    | nil => simp at hlen
    | cons v vs =>
      have hlen' : us.length = vs.length := by simpa using hlen
      have hu : u < 4294967296 := hx u (by simp)
      have hv : v < 4294967296 := hy v (by simp)
      have hxs : ∀ w ∈ us, w < 4294967296 := fun w hw => hx w (by simp [hw])
      have hys : ∀ w ∈ vs, w < 4294967296 := fun w hw => hy w (by simp [hw])
      have hbUs : bnVal us.reverse < 4294967296 ^ us.length := by
        have h := bnVal_lt_pow (ws := us.reverse) (fun w hw => by
          rw [List.mem_reverse] at hw
          exact hxs w hw)
        rw [List.length_reverse] at h
        exact h
      have hbVs : bnVal vs.reverse < 4294967296 ^ vs.length := by
        have h := bnVal_lt_pow (ws := vs.reverse) (fun w hw => by
          rw [List.mem_reverse] at hw
          exact hys w hw)
        rw [List.length_reverse] at h
        exact h
      rw [bnVal_reverse_cons u us, bnVal_reverse_cons v vs]
      by_cases huv : u < v
      · have hcmp : cmpLimbsDown (u :: us) (v :: vs) = 4294967295 := by
          simp [cmpLimbsDown, huv]
        have hltval : bnVal us.reverse + 4294967296 ^ us.length * u <
            bnVal vs.reverse + 4294967296 ^ vs.length * v := by
          have hle : u + 1 ≤ v := by omega
          have hpow : 4294967296 ^ us.length = 4294967296 ^ vs.length := by rw [hlen']
          calc bnVal us.reverse + 4294967296 ^ us.length * u
              < 4294967296 ^ us.length + 4294967296 ^ us.length * u := by
                have := hbUs; omega
            _ = 4294967296 ^ us.length * (u + 1) := by
                rw [Nat.mul_add, Nat.mul_comm (4294967296 ^ us.length) u, Nat.mul_one]
                omega
            _ ≤ 4294967296 ^ us.length * v := Nat.mul_le_mul_left _ hle
            _ = 4294967296 ^ vs.length * v := by rw [hpow]
            _ ≤ bnVal vs.reverse + 4294967296 ^ vs.length * v := Nat.le_add_left _ _
        have hsign : bnSignCmp (bnVal us.reverse + 4294967296 ^ us.length * u)
            (bnVal vs.reverse + 4294967296 ^ vs.length * v) = 4294967295 := by
          unfold bnSignCmp
          simp [hltval]
        rw [hcmp, hsign]
      · by_cases huvgt : u > v
        · have hcmp : cmpLimbsDown (u :: us) (v :: vs) = 1 := by
            simp [cmpLimbsDown, huv, huvgt]
          have hgtval : bnVal vs.reverse + 4294967296 ^ vs.length * v <
              bnVal us.reverse + 4294967296 ^ us.length * u := by
            have hle : v + 1 ≤ u := by omega
            have hpow : 4294967296 ^ us.length = 4294967296 ^ vs.length := by rw [hlen']
            calc bnVal vs.reverse + 4294967296 ^ vs.length * v
                < 4294967296 ^ vs.length + 4294967296 ^ vs.length * v := by
                  have := hbVs; omega
              _ = 4294967296 ^ vs.length * (v + 1) := by
                  rw [Nat.mul_add, Nat.mul_comm (4294967296 ^ vs.length) v, Nat.mul_one]
                  omega
              _ ≤ 4294967296 ^ vs.length * u := Nat.mul_le_mul_left _ hle
              _ = 4294967296 ^ us.length * u := by rw [← hpow]
              _ ≤ bnVal us.reverse + 4294967296 ^ us.length * u := Nat.le_add_left _ _
          have hsign : bnSignCmp (bnVal us.reverse + 4294967296 ^ us.length * u)
              (bnVal vs.reverse + 4294967296 ^ vs.length * v) = 1 := by
            unfold bnSignCmp
            have hnlt : ¬ (bnVal us.reverse + 4294967296 ^ us.length * u <
                bnVal vs.reverse + 4294967296 ^ vs.length * v) := by omega
            simp [hgtval, hnlt]
          rw [hcmp, hsign]
        · have hueq : u = v := by omega
          subst v
          have hcmp : cmpLimbsDown (u :: us) (u :: vs) = cmpLimbsDown us vs := by
            simp [cmpLimbsDown]
          have hrec := ih vs hxs hys hlen'
          rw [hcmp, hrec]
          have hadd := bnSignCmp_add_right (bnVal us.reverse) (bnVal vs.reverse)
            (4294967296 ^ us.length * u)
          rw [← hadd]
          congr 1
          rw [hlen']

/-! ## Scalar evaluation helpers -/

theorem sx_inRange_i32 (z : Int) (h1 : -2147483648 ≤ z) (h2 : z < 2147483648) :
    IntTy.i32.inRange z = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i32 IntTy.width
  simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

theorem sx_i32_toInt_wrap (z : Int)
    (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    IntTy.toInt IntTy.i32 (IntTy.i32.wrap z) = z := by
  unfold IntTy.toInt IntTy.wrap
  simp only [IntTy.modulus, IntTy.i32, show 32 - 1 = 31 from rfl]
  rw [show (2 : Nat) ^ 32 = 4294967296 by decide,
    show (2 : Nat) ^ 31 = 2147483648 by decide]
  simp only [true_and]
  let B : Int := 4294967296
  change (if (z % B).toNat ≥ 2147483648 then ((z % B).toNat : Int) - B
          else ((z % B).toNat : Int)) = z
  by_cases hz : 0 ≤ z
  · have hzltB : z < B := by change z < (4294967296 : Int); omega
    rw [Int.emod_eq_of_lt hz hzltB]
    have hzto := Int.toNat_of_nonneg hz
    have hnot : ¬ z.toNat ≥ 2147483648 := by omega
    simp only [hnot, if_false]
    exact hzto
  · have hzneg : z < 0 := by omega
    have hsub : (z - (z + B)) % B = 0 := by
      have hd : z - (z + B) = -B := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
    have hem : z % B = (z + B) % B :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
    have hpos2 : 0 ≤ z + B := by omega
    have hlt2 : z + B < B := by omega
    rw [hem, Int.emod_eq_of_lt hpos2 hlt2]
    have hto : ((z + B).toNat : Int) = z + B := Int.toNat_of_nonneg hpos2
    have hge : (z + B).toNat ≥ 2147483648 := by omega
    simp only [hge, if_true]
    rw [hto]
    omega

theorem sx_evalBin_sub_i32_wrap (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (IntTy.i32.wrap ((a : Int) - (b : Int)))) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have hrange : IntTy.i32.inRange ((a : Int) - (b : Int)) = true :=
    sx_inRange_i32 ((a : Int) - (b : Int)) (by omega) (by omega)
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) - (b : Int)) =
    .ok (.int IntTy.i32 (IntTy.i32.wrap ((a : Int) - (b : Int)))))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem sx_evalBin_lt_i32_toInt (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.toInt IntTy.i32 a <
          IntTy.toInt IntTy.i32 b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, boolVal]

theorem sx_toInt_i64_small (n : Nat) (hn : n < 9223372036854775808) :
    IntTy.toInt IntTy.i64 n = (n : Int) := by
  simp [IntTy.toInt, IntTy.i64, IntTy.modulus]
  omega

theorem sx_inRange_i64 (z : Int) (h1 : -9223372036854775808 ≤ z)
    (h2 : z < 9223372036854775808) : IntTy.i64.inRange z = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i64 IntTy.width
  simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

theorem sx_wrap_i64_small (z : Int)
    (h0 : 0 ≤ z) (h1 : z < 18446744073709551616) :
    IntTy.i64.wrap z = z.toNat := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.i64, IntTy.width]
  rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
  rw [Int.emod_eq_of_lt h0 h1]

theorem sx_wrap_u32_small (z : Int)
    (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    IntTy.u32.wrap z = z.toNat := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.u32, IntTy.width]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  rw [Int.emod_eq_of_lt h0 h1]

theorem sx_i64_toInt_wrap (z : Int)
    (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    IntTy.toInt IntTy.i64 (IntTy.i64.wrap z) = z := by
  unfold IntTy.toInt IntTy.wrap
  simp only [IntTy.modulus, IntTy.i64, show 64 - 1 = 63 from rfl]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide,
      show (2 : Nat) ^ 63 = 9223372036854775808 by decide]
  simp only [true_and]
  let B : Int := 18446744073709551616
  change (if (z % B).toNat ≥ 9223372036854775808 then
      ((z % B).toNat : Int) - B else ((z % B).toNat : Int)) = z
  by_cases hz : 0 ≤ z
  · have hzltB : z < B := by change z < (18446744073709551616 : Int); omega
    rw [Int.emod_eq_of_lt hz hzltB]
    have hzto := Int.toNat_of_nonneg hz
    have hnot : ¬ z.toNat ≥ 9223372036854775808 := by omega
    simp only [hnot, if_false]
    exact hzto
  · have hzneg : z < 0 := by omega
    have hsub : (z - (z + B)) % B = 0 := by
      have hd : z - (z + B) = -B := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
    have hem : z % B = (z + B) % B :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
    have hpos2 : 0 ≤ z + B := by omega
    have hlt2 : z + B < B := by omega
    rw [hem, Int.emod_eq_of_lt hpos2 hlt2]
    have hto : ((z + B).toNat : Int) = z + B := Int.toNat_of_nonneg hpos2
    have hge : (z + B).toNat ≥ 9223372036854775808 := by omega
    simp only [hge, if_true]
    rw [hto]
    omega

theorem sx_evalBin_sub_i64_rep {za zb : Int}
    (ha : -9223372036854775808 ≤ za ∧ za < 9223372036854775808)
    (hb : -9223372036854775808 ≤ zb ∧ zb < 9223372036854775808)
    (hr : -9223372036854775808 ≤ za - zb ∧ za - zb < 9223372036854775808) :
    evalBin .sub (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap za)) (.int IntTy.i64 (IntTy.i64.wrap zb))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))) := by
  have h1 := sx_i64_toInt_wrap za ha.1 ha.2
  have h2 := sx_i64_toInt_wrap zb hb.1 hb.2
  have hrange : IntTy.i64.inRange (za - zb) = true :=
    sx_inRange_i64 _ hr.1 hr.2
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  change (arith IntTy.i64 (za - zb) = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))))
  unfold arith
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem sx_evalBin_add_i64_rep {za zb : Int}
    (ha : -9223372036854775808 ≤ za ∧ za < 9223372036854775808)
    (hb : -9223372036854775808 ≤ zb ∧ zb < 9223372036854775808)
    (hr : -9223372036854775808 ≤ za + zb ∧ za + zb < 9223372036854775808) :
    evalBin .add (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap za)) (.int IntTy.i64 (IntTy.i64.wrap zb))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (za + zb))) := by
  have h1 := sx_i64_toInt_wrap za ha.1 ha.2
  have h2 := sx_i64_toInt_wrap zb hb.1 hb.2
  have hrange : IntTy.i64.inRange (za + zb) = true :=
    sx_inRange_i64 _ hr.1 hr.2
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  change (arith IntTy.i64 (za + zb) = .ok (.int IntTy.i64 (IntTy.i64.wrap (za + zb))))
  unfold arith
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem sx_evalBin_lt_i64_toInt (a c : Nat)
    (ha : a < 18446744073709551616) (hc : c < 18446744073709551616) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.toInt IntTy.i64 a < IntTy.toInt IntTy.i64 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt,
    IntTy.modulus, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem sx_evalBin_lt_i64_wrap_zero {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 (IntTy.i64.wrap z))
        (.int IntTy.i64 0)
      = .ok (boolVal (decide (z < 0))) := by
  have hwlt : IntTy.i64.wrap z < 18446744073709551616 := by
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64, IntTy.width]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    have hnonneg : 0 ≤ z % (18446744073709551616 : Int) :=
      Int.emod_nonneg z (by decide)
    exact (Int.toNat_lt (n := 18446744073709551616)
      (z := z % (18446744073709551616 : Int)) hnonneg).mpr
      (Int.emod_lt_of_pos z (by decide))
  rw [sx_evalBin_lt_i64_toInt _ 0 hwlt (by decide)]
  rw [sx_i64_toInt_wrap z hz.1 hz.2]
  have h0 : IntTy.toInt IntTy.i64 0 = 0 := by simp [IntTy.toInt, IntTy.i64]
  rw [h0]

theorem sx_evalCast_i64_i32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i64 (.int IntTy.i32 v) = .ok (.int IntTy.i64 v) := by
  have htv := bnToInt_i32_lt_half hv
  have hwrap : IntTy.i64.wrap (IntTy.toInt IntTy.i32 v) = v := by
    rw [htv]
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  change Res.ok (Val.int IntTy.i64
    (IntTy.i64.wrap (IntTy.toInt IntTy.i32 v))) = Res.ok (Val.int IntTy.i64 v)
  rw [hwrap]

theorem sx_evalCast_i64_i64_wrap {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalCast IntTy.i64 (.int IntTy.i64 (IntTy.i64.wrap z)) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap z)) := by
  change Res.ok (Val.int IntTy.i64
    (IntTy.i64.wrap (IntTy.toInt IntTy.i64 (IntTy.i64.wrap z)))) =
      Res.ok (Val.int IntTy.i64 (IntTy.i64.wrap z))
  rw [sx_i64_toInt_wrap z hz.1 hz.2]

theorem sx_evalCast_i64_i64_small (v : Nat)
    (hv : v < 9223372036854775808) :
    evalCast IntTy.i64 (.int IntTy.i64 v) = .ok (.int IntTy.i64 v) := by
  have htv := sx_toInt_i64_small v hv
  have hwrap : IntTy.i64.wrap (IntTy.toInt IntTy.i64 v) = v := by
    rw [htv]
    unfold IntTy.wrap
    simp only [IntTy.modulus, IntTy.i64]
    rw [show (((2 ^ 64 : Nat)) : Int) = 18446744073709551616 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  change Res.ok (Val.int IntTy.i64
    (IntTy.i64.wrap (IntTy.toInt IntTy.i64 v))) = Res.ok (Val.int IntTy.i64 v)
  rw [hwrap]

theorem sx_evalCast_u32_i64_wrap {z : Int}
    (hz : 0 ≤ z ∧ z < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.i64 (IntTy.i64.wrap z)) =
      .ok (.int IntTy.u32 z.toNat) := by
  have hto := sx_i64_toInt_wrap z (by
      have := hz.1; have := hz.2; omega)
    (by have := hz.2; omega)
  have hwrap : IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i64 (IntTy.i64.wrap z)) =
      z.toNat := by
    rw [hto]; exact sx_wrap_u32_small z hz.1 hz.2
  change Res.ok (Val.int IntTy.u32
    (IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i64 (IntTy.i64.wrap z)))) =
      Res.ok (Val.int IntTy.u32 z.toNat)
  rw [hwrap]

theorem sx_evalBin_shl_i64_one_32 :
    evalBin .shl (some IntTy.i64) (.int IntTy.i64 1) (.int IntTy.i32 32)
      = .ok (.int IntTy.i64 4294967296) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.i32,
    IntTy.modulus, IntTy.toInt, arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal,
    IntTy.wrap, GlTF.C.guard]

theorem sx_i32_wrap_lt (z : Int) : IntTy.i32.wrap z < 4294967296 := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  have hnonneg : 0 ≤ z % (4294967296 : Int) :=
    Int.emod_nonneg z (by decide)
  exact (Int.toNat_lt (n := 4294967296)
    (z := z % (4294967296 : Int)) hnonneg).mpr
    (Int.emod_lt_of_pos z (by decide))

theorem sx_i32_wrap_small (z : Int)
    (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    IntTy.i32.wrap z = z.toNat := by
  unfold IntTy.wrap
  simp only [IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat)) : Int) = 4294967296 by decide]
  rw [Int.emod_eq_of_lt h0 h1]

theorem sx_evalBin_ge_i32_zero_neg {a : Nat} (ha : a < 4294967296)
    (hlt : IntTy.toInt IntTy.i32 a < 0) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a)
        (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have hraw := bnEvalBin_ge_i32 a 0 ha (by decide)
  have h0 : IntTy.toInt IntTy.i32 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  have hdec : ¬ (IntTy.toInt IntTy.i32 a ≥
      IntTy.toInt IntTy.i32 0) := by
    rw [h0]; omega
  simpa [hdec] using hraw

theorem sx_evalBin_ge_i32_zero_pos {a : Nat}
    (ha : a < 2147483648) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a)
        (.int IntTy.i32 0)
      = .ok (boolVal (decide (a ≥ 0))) :=
  bnEvalBin_ge_i32_small a 0 ha (by decide)

theorem sx_truthy_int_i32 (n : Nat) :
    truthy (.int IntTy.i32 n) = .ok (n != 0) := rfl

theorem shlLimbByWords_eq_shift_getD (ws : List Nat) (words bits i : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296) :
    (if i < words then (0 : Nat) else shlLimbAt ws bits (i - words)) =
      (shiftLimbList ws (32 * words + bits)).getD i 0 := by
  have hkdiv : (32 * words + bits) / 32 = words := by
    rw [Nat.mul_add_div (by decide : 32 > 0)]
    rw [Nat.div_eq_of_lt hbits, Nat.add_zero]
  have hkmod : (32 * words + bits) % 32 = bits := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hbits
  have h := shlWordAt_eq_shiftLimbList_getD ws (32 * words + bits) i hws
  simpa [shlWordAt, hkdiv, hkmod] using h

theorem shl_or_add_and_lt (w wprev bits : Nat) (hbits : bits < 32)
    (hw : w < 4294967296) (hp : wprev < 4294967296) :
    (((w * 2 ^ bits) % 4294967296) ||| (wprev / 2 ^ (32 - bits)) =
        ((w * 2 ^ bits) % 4294967296) + (wprev / 2 ^ (32 - bits))) ∧
      ((w * 2 ^ bits) % 4294967296) + (wprev / 2 ^ (32 - bits)) < 4294967296 := by
  have hdpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
  have hpow : (2 : Nat) ^ (32 - bits) * 2 ^ bits = 4294967296 := by
    rw [← Nat.pow_add, show 32 - bits + bits = 32 by omega]
  obtain ⟨_, hhigh, _⟩ := shl_step_spec wprev bits 0 hbits hp (Nat.pow_pos (by decide))
  have hlow : (w * 2 ^ bits) % 4294967296 =
      (w % 2 ^ (32 - bits)) * 2 ^ bits := sxl_mul_pow_mod w bits hbits
  have hrlt : w % 2 ^ (32 - bits) < 2 ^ (32 - bits) := Nat.mod_lt w hdpos
  have hbound : (w % 2 ^ (32 - bits)) * 2 ^ bits + 2 ^ bits ≤ 4294967296 := by
    have hle : w % 2 ^ (32 - bits) + 1 ≤ 2 ^ (32 - bits) := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ bits) hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [hpow] at hmul
    exact hmul
  have hsumlt : (w * 2 ^ bits) % 4294967296 +
      wprev / 2 ^ (32 - bits) < 4294967296 := by
    rw [hlow]
    have hh := hhigh
    omega
  have hor : ((w * 2 ^ bits) % 4294967296) |||
      (wprev / 2 ^ (32 - bits)) =
      ((w * 2 ^ bits) % 4294967296) + (wprev / 2 ^ (32 - bits)) := by
    rw [hlow]
    rw [Nat.or_comm, Nat.add_comm]
    exact or_mul_two_pow hhigh
  exact ⟨hor, hsumlt⟩

theorem shl_top_lt (w bits : Nat) (hbits : bits < 32)
    (hw : w < 4294967296) :
    w / 2 ^ (32 - bits) < 4294967296 := by
  have hdpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
  have := Nat.div_le_self w (2 ^ (32 - bits))
  omega

theorem sx_getD_eq_getElem {l : List Nat} {i : Nat} (h : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem sx_getD_eq_zero_of_ge {l : List Nat} {i : Nat} (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-! ## Semantic shapes of `tg3json__bn_cmp_shl` and `tg3json__bn_sub_shl` -/

def shlLenExpr (j : Nat) : Expr :=
  .load (.int IntTy.i32) (.field (.var j) 736)

def shlBaseExpr (j : Nat) : Expr :=
  .field (.var j) 0

def shlLoadU32 (j : Nat) (idxE : Expr) : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var j) 0) idxE 4)

def shlIdxValidCond (idxVar : Nat) : Expr :=
  .land (.bin .ge (some IntTy.i32) (.var idxVar)
      (.const (.int IntTy.i32 0)))
    (.bin .lt (some IntTy.i32) (.var idxVar) (shlLenExpr 1))

def shlSetLowExpr (idxVar : Nat) : Expr :=
  .cond (.var 4)
    (.bin .shl (some IntTy.u32) (shlLoadU32 1 (.var idxVar)) (.var 4))
    (shlLoadU32 1 (.var idxVar))

def shlHighCond (idxVar : Nat) : Expr :=
  .land (.bin .ne (some IntTy.i32) (.var 4)
      (.const (.int IntTy.i32 0)))
    (.bin .ge (some IntTy.i32)
      (.bin .sub (some IntTy.i32) (.var idxVar)
        (.const (.int IntTy.i32 1)))
      (.const (.int IntTy.i32 0)))

def shlSetHighStmt (idxVar vVar : Nat) : Stmt :=
  .set vVar
    (.cast IntTy.u32
      (.bin .bor (some IntTy.u32)
        (.cast IntTy.u32 (.var vVar))
        (.cast IntTy.u32
          (.bin .shr (some IntTy.u32)
            (shlLoadU32 1
              (.bin .sub (some IntTy.i32) (.var idxVar)
                (.const (.int IntTy.i32 1))))
            (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32))
              (.var 4))))))

def shlThenStmt (idxVar vVar : Nat) : Stmt :=
  .seq (.set vVar (shlSetLowExpr idxVar))
    (.ite (shlHighCond idxVar) (shlSetHighStmt idxVar vVar) .skip)

def shlTopCond (idxVar : Nat) : Expr :=
  .land (.bin .ne (some IntTy.i32) (.var 4)
      (.const (.int IntTy.i32 0)))
    (.bin .eq (some IntTy.i32) (.var idxVar) (shlLenExpr 1))

def shlSetTopStmt (vVar : Nat) : Stmt :=
  .set vVar
    (.bin .shr (some IntTy.u32)
      (shlLoadU32 1
        (.bin .sub (some IntTy.i32) (shlLenExpr 1)
          (.const (.int IntTy.i32 1))))
      (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32))
        (.var 4)))

def shlSetVInit (iVar idxVar vVar : Nat) : Stmt :=
  .seq (.set idxVar
      (.bin .sub (some IntTy.i32) (.var iVar) (.var 3)))
    (.seq (.set vVar (.const (.int IntTy.u32 0)))
      (.seq
        (.ite (shlIdxValidCond idxVar)
          (shlThenStmt idxVar vVar)
          (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip))
        .skip))

-- Note: the trailing `.skip` above is not part of the AST; we define the
-- compute section exactly below without it.

def shlComputeVIte (idxVar vVar : Nat) : Stmt :=
  .ite (shlIdxValidCond idxVar)
    (shlThenStmt idxVar vVar)
    (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip)

/-- `int iVar - words` followed by the initialisation of `v` and the word
    computation branch. -/
def shlSetIdxAndV (iVar idxVar vVar : Nat) : Stmt :=
  .seq (.set idxVar
      (.bin .sub (some IntTy.i32) (.var iVar) (.var 3)))
    (.seq (.set vVar (.const (.int IntTy.u32 0)))
      (shlComputeVIte idxVar vVar))

/-! ### `cmp_shl` AST -/

def cshlLoopCond : Expr :=
  .bin .ge (some IntTy.i32) (.var 6) (.const (.int IntTy.i32 0))

def cshlLenExpr : Expr := shlLenExpr 0

def cshlCmpCond : Expr :=
  .bin .ne (some IntTy.u32)
    (shlLoadU32 0 (.var 6))
    (.var 8)

def cshlCmpRetExpr : Expr :=
  .cond
    (.bin .gt (some IntTy.u32) (shlLoadU32 0 (.var 6)) (.var 8))
    (.const (.int IntTy.i32 1))
    (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))

def cshlCmpIte : Stmt :=
  .ite cshlCmpCond (.ret (some cshlCmpRetExpr)) .skip

def cshlLoopBody : Stmt :=
  .ite cshlLoopCond
    (.seq (.set 7 (.bin .sub (some IntTy.i32) (.var 6) (.var 3)))
      (.seq (.set 8 (.const (.int IntTy.u32 0)))
        (.seq (shlComputeVIte 7 8) cshlCmpIte)))
    .brk

def cshlLoopStep : Stmt :=
  .set 6
    (.cast IntTy.i32
      (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
        (.const (.int IntTy.i32 1))))

theorem cshl_loop_eq :
    Gen.tg3json__bn_cmp_shl_loop0 = .loop cshlLoopBody cshlLoopStep := rfl

def cshlTopCheckCond : Expr :=
  .land
    (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
    (.bin .eq (some IntTy.u32)
      (.bin .shr (some IntTy.u32)
        (shlLoadU32 1
          (.bin .sub (some IntTy.i32) (shlLenExpr 1)
            (.const (.int IntTy.i32 1))))
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
      (.const (.int IntTy.u32 0)))

def cshlTopDecrStmt : Stmt :=
  .set 5
    (.cast IntTy.i32
      (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 5))
        (.cast IntTy.i32 (.const (.int IntTy.i32 1)))))

def cshlBEmptyIte : Stmt :=
  .ite
    (.bin .eq (some IntTy.i32) (shlLenExpr 1) (.const (.int IntTy.i32 0)))
    (.ret (some
      (.cond
        (.bin .eq (some IntTy.i32) cshlLenExpr (.const (.int IntTy.i32 0)))
        (.const (.int IntTy.i32 0))
        (.const (.int IntTy.i32 1)))))
    .skip

def cshlLenMismatchIte : Stmt :=
  .ite
    (.bin .ne (some IntTy.i32) cshlLenExpr (.var 5))
    (.ret (some
      (.cond
        (.bin .gt (some IntTy.i32) cshlLenExpr (.var 5))
        (.const (.int IntTy.i32 1))
        (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))))
    .skip

def cshlBlenInitExpr : Expr :=
  .bin .add (some IntTy.i32)
    (.bin .add (some IntTy.i32) (shlLenExpr 1) (.var 3))
    (.cond
      (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
      (.const (.int IntTy.i32 1))
      (.const (.int IntTy.i32 0)))

def cshlSetIStmt : Stmt :=
  .set 6
    (.bin .sub (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 1)))

def cshlRetZero : Stmt :=
  .ret (some (.const (.int IntTy.i32 0)))

def cshlBodyStmt : Stmt :=
  .seq (.set 3 (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
    (.seq (.set 4 (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
      (.seq (.set 5 cshlBlenInitExpr)
        (.seq cshlBEmptyIte
          (.seq
            (.ite cshlTopCheckCond cshlTopDecrStmt .skip)
            (.seq cshlLenMismatchIte
              (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
                cshlRetZero))))))

theorem cshl_body_eq :
    Gen.tg3json__bn_cmp_shl.body = cshlBodyStmt := rfl

/-! ### `sub_shl` AST -/

def ssubLoopCond : Expr :=
  .bin .lt (some IntTy.i32) (.var 7) (.var 5)

def ssubCurSubExpr : Expr :=
  .bin .sub (some IntTy.i64)
    (.bin .sub (some IntTy.i64)
      (.cast IntTy.i64 (shlLoadU32 0 (.var 7)))
      (.cast IntTy.i64 (.var 9)))
    (.var 6)

def ssubCurLtZeroCond : Expr :=
  .bin .lt (some IntTy.i64) (.var 10)
    (.cast IntTy.i64 (.const (.int IntTy.i32 0)))

def ssubCurAddExpr : Expr :=
  .cast IntTy.i64
    (.bin .add (some IntTy.i64)
      (.cast IntTy.i64 (.var 10))
      (.cast IntTy.i64
        (.bin .shl (some IntTy.i64)
          (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
          (.const (.int IntTy.i32 32)))))

def ssubSetBorrow1 : Stmt :=
  .set 6 (.cast IntTy.i64 (.const (.int IntTy.i32 1)))

def ssubSetBorrow0 : Stmt :=
  .set 6 (.cast IntTy.i64 (.const (.int IntTy.i32 0)))

def ssubCurIte : Stmt :=
  .ite ssubCurLtZeroCond
    (.seq (.set 10 ssubCurAddExpr) ssubSetBorrow1)
    ssubSetBorrow0

def ssubStoreA : Stmt :=
  .store (.int IntTy.u32)
    (.index (.field (.var 0) 0) (.var 7) 4)
    (.cast IntTy.u32 (.var 10))

def ssubLoopBody : Stmt :=
  .ite ssubLoopCond
    (.seq (.set 8 (.bin .sub (some IntTy.i32) (.var 7) (.var 3)))
      (.seq (.set 9 (.const (.int IntTy.u32 0)))
        (.seq (shlComputeVIte 8 9)
          (.seq (.set 10 ssubCurSubExpr)
            (.seq ssubCurIte ssubStoreA)))))
    .brk

def ssubLoopStep : Stmt :=
  .set 7 (bnIncExpr 7)

theorem ssub_loop_eq :
    Gen.tg3json__bn_sub_shl_loop0 = .loop ssubLoopBody ssubLoopStep := rfl

def ssubBodyStmt : Stmt :=
  .seq (.set 3 (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
    (.seq (.set 4 (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
      (.seq (.set 5 (shlLenExpr 0))
        (.seq (.set 6 (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
          (.seq (.seq (.set 7 (.const (.int IntTy.i32 0)))
                      Gen.tg3json__bn_sub_shl_loop0)
            (.call none 83 [(.var 0)])))))

theorem ssub_body_eq :
    Gen.tg3json__bn_sub_shl.body = ssubBodyStmt := rfl

theorem ev_shlLoadB {lc : Locals} {m : Mem} {ro : Bool} {bs os : Nat}
    {blkS : Block} {ws : List Nat} {idxVar k : Nat}
    (h1 : lc 1 = some (.ptr bs os)) (hidx : lc idxVar = some (.int IntTy.i32 k))
    (hmS : m bs = some blkS) (hfS : BnFields blkS os ws)
    (hk : k < ws.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (shlLoadU32 1 (.var idxVar))
      (.int IntTy.u32 ws[k]) := by
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
    evBnBaseVar h1 hmS hfS.1.1
  exact evBnLimb (ro := ro) (base := .field (.var 1) 0) (idxE := .var idxVar)
    hmS hfS hbase (EvE.var hidx) hk


def shlLimbByWords (ws : List Nat) (words bits i : Nat) : Nat :=
  if i < words then 0 else shlLimbAt ws bits (i - words)

theorem shl_then_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (idxVar vVar bs os : Nat) (blkS : Block) (ws : List Nat)
    (bits z : Nat)
    (h1 : lc 1 = some (.ptr bs os))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (hidx : lc idxVar = some (.int IntTy.i32 z))
    (hv_idx : vVar ≠ idxVar) (hv1 : vVar ≠ 1) (hv4 : vVar ≠ 4)
    (hmS : m bs = some blkS) (hfS : BnFields blkS os ws)
    (hbits : bits < 32) (hz31 : z < 2147483648)
    (hzlen : z < ws.length) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ (shlThenStmt idxVar vVar) .normal
        ⟨lc', m, ro⟩ ∧
      lc' vVar = some (.int IntTy.u32 (shlLimbAt ws bits z)) ∧
      ∀ j, j ≠ vVar → lc' j = lc j := by
  have hwordz : ws[z] < 4294967296 := hfS.1.2.2.1 z hzlen
  have hlowz : ws.getD z 0 = ws[z] := sx_getD_eq_getElem hzlen
  have hload := ev_shlLoadB (ro := ro) (idxVar := idxVar)
    (h1 := h1) (hidx := hidx) (hmS := hmS) (hfS := hfS) (hk := hzlen)
  have hvar4 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 4) (.int IntTy.i32 bits) :=
    EvE.var h4
  -- evaluate the low limb into lc1
  let lowVal := (if bits = 0 then ws.getD z 0
    else (ws.getD z 0 * 2 ^ bits) % 4294967296)
  have hsetLow : ∃ lc1 : Locals,
      ExS Gen.prog ⟨lc, m, ro⟩
        (.set vVar (shlSetLowExpr idxVar)) .normal ⟨lc1, m, ro⟩ ∧
      lc1 vVar = some (.int IntTy.u32 lowVal) ∧
      (∀ j, j ≠ vVar → lc1 j = lc j) ∧
      lc1 1 = some (.ptr bs os) ∧
      lc1 4 = some (.int IntTy.i32 bits) ∧
      lc1 idxVar = some (.int IntTy.i32 z) := by
    by_cases hb0 : bits = 0
    · have htruth : truthy (.int IntTy.i32 bits) = .ok false := by
        simp [truthy, hb0]
      have hlowEv : EvE Gen.prog ⟨lc, m, ro⟩ (shlSetLowExpr idxVar)
          (.int IntTy.u32 (ws.getD z 0)) := by
        have hcond := EvE.cond
          (a := .bin .shl (some IntTy.u32)
            (shlLoadU32 1 (.var idxVar)) (.var 4))
          (b := shlLoadU32 1 (.var idxVar))
          hvar4 htruth hload
        have hval : ws[z] = ws.getD z 0 := hlowz.symm
        rw [hval] at hcond
        simpa [shlSetLowExpr, hb0] using hcond
      let lc1 := lc.upd vVar (.int IntTy.u32 (ws.getD z 0))
      have hset : ExS Gen.prog ⟨lc, m, ro⟩
          (.set vVar (shlSetLowExpr idxVar)) .normal ⟨lc1, m, ro⟩ :=
        ExS.set hlowEv
      refine ⟨lc1, hset, ?_, ?_, ?_, ?_, ?_⟩
      · simp [lc1, lowVal, hb0]
      · intro j hj; simp [lc1, Locals.upd, hj]
      · simp [lc1, Locals.upd, Ne.symm hv1, h1]
      · simp [lc1, Locals.upd, Ne.symm hv4, h4]
      · simp [lc1, Locals.upd, Ne.symm hv_idx, hidx]
    · have hbool : (bits != 0) = true := by simp [hb0]
      have htruth : truthy (.int IntTy.i32 bits) = .ok true := by
        simp [truthy, hbool]
      have hshlRaw := EvE.bin hload hvar4
        (bnEvalBin_shl_u32' ws[z] bits hwordz hbits)
      have hshlEv : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .shl (some IntTy.u32) (shlLoadU32 1 (.var idxVar)) (.var 4))
          (.int IntTy.u32 ((ws[z] * 2 ^ bits) % 4294967296)) := by
        simpa [shlLoadU32] using hshlRaw
      have hlowEv : EvE Gen.prog ⟨lc, m, ro⟩ (shlSetLowExpr idxVar)
          (.int IntTy.u32 ((ws.getD z 0 * 2 ^ bits) % 4294967296)) := by
        have hcond := EvE.cond
          (a := .bin .shl (some IntTy.u32)
            (shlLoadU32 1 (.var idxVar)) (.var 4))
          (b := shlLoadU32 1 (.var idxVar))
          hvar4 htruth hshlEv
        have hcond' : EvE Gen.prog ⟨lc, m, ro⟩ (shlSetLowExpr idxVar)
            (.int IntTy.u32 ((ws[z] * 2 ^ bits) % 4294967296)) := by
          simpa [shlSetLowExpr, hb0] using hcond
        have hzlow : (ws.getD z 0 * 2 ^ bits) % 4294967296 =
            (ws[z] * 2 ^ bits) % 4294967296 := by rw [hlowz]
        rw [hzlow]
        exact hcond'
      let lc1 := lc.upd vVar
        (.int IntTy.u32 ((ws.getD z 0 * 2 ^ bits) % 4294967296))
      have hset : ExS Gen.prog ⟨lc, m, ro⟩
          (.set vVar (shlSetLowExpr idxVar)) .normal ⟨lc1, m, ro⟩ :=
        ExS.set hlowEv
      refine ⟨lc1, hset, ?_, ?_, ?_, ?_, ?_⟩
      · simp [lc1, lowVal, hb0]
      · intro j hj; simp [lc1, Locals.upd, hj]
      · simp [lc1, Locals.upd, Ne.symm hv1, h1]
      · simp [lc1, Locals.upd, Ne.symm hv4, h4]
      · simp [lc1, Locals.upd, Ne.symm hv_idx, hidx]
  rcases hsetLow with ⟨lc1, hsetLowExs, hlc1v, hlc1other, hlc1_1, hlc1_4, hlc1_idx⟩
  have hvar4_1 : EvE Gen.prog ⟨lc1, m, ro⟩ (.var 4) (.int IntTy.i32 bits) :=
    EvE.var hlc1_4
  by_cases hb0 : bits = 0
  · have hneRaw := EvE.bin hvar4_1 (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
    have hneF : EvE Gen.prog ⟨lc1, m, ro⟩
        (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      have hdec : decide (bits ≠ 0) = false := by simp [hb0]
      simpa [hdec] using hneRaw
    have hcondF : EvE Gen.prog ⟨lc1, m, ro⟩ (shlHighCond idxVar) (boolVal false) := by
      unfold shlHighCond
      exact EvE.land_false hneF (truthy_boolVal false)
    have hskip : ExS Gen.prog ⟨lc1, m, ro⟩
        (.ite (shlHighCond idxVar) (shlSetHighStmt idxVar vVar) .skip)
        .normal ⟨lc1, m, ro⟩ :=
      ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    refine ⟨lc1, ExS.seq hsetLowExs hskip, ?_, hlc1other⟩
    rw [hlc1v]
    simp [lowVal, shlLimbAt, hb0]
  · have hneRaw := EvE.bin hvar4_1 (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
    have hneT : EvE Gen.prog ⟨lc1, m, ro⟩
        (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (boolVal true) := by
      have hdec : decide (bits ≠ 0) = true := by simp [hb0]
      simpa [hdec] using hneRaw
    by_cases hz0 : z = 0
    · subst z
      have hsubEv : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .sub (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc1, m, ro⟩) hlc1_idx)
          (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      have hgeF : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .ge (some IntTy.i32)
            (.bin .sub (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 1)))
            (.const (.int IntTy.i32 0))) (boolVal false) :=
        EvE.bin hsubEv (EvE.const (.int IntTy.i32 0)) bnEvalBin_ge_i32_neg1_zero
      have hcondF : EvE Gen.prog ⟨lc1, m, ro⟩ (shlHighCond idxVar) (boolVal false) := by
        unfold shlHighCond
        exact EvE.land_true hneT (truthy_boolVal true) hgeF (truthy_boolVal false)
      have hskip : ExS Gen.prog ⟨lc1, m, ro⟩
          (.ite (shlHighCond idxVar) (shlSetHighStmt idxVar vVar) .skip)
          .normal ⟨lc1, m, ro⟩ :=
        ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
      refine ⟨lc1, ExS.seq hsetLowExs hskip, ?_, hlc1other⟩
      rw [hlc1v]
      simp [lowVal, shlLimbAt, hb0]
    · have hzpos : 1 ≤ z := by omega
      have hsubEv : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .sub (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (z - 1)) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc1, m, ro⟩) hlc1_idx)
          (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 z 1 hz31 (by decide) (by omega))
      have hgeRaw := EvE.bin hsubEv (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_zero (z - 1) (by omega))
      have hgeT : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .ge (some IntTy.i32)
            (.bin .sub (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 1)))
            (.const (.int IntTy.i32 0))) (boolVal true) := by
        have hpos : (z - 1) ≥ 0 := by omega
        simpa [hpos] using hgeRaw
      have hcondT : EvE Gen.prog ⟨lc1, m, ro⟩ (shlHighCond idxVar) (boolVal true) := by
        unfold shlHighCond
        exact EvE.land_true hneT (truthy_boolVal true) hgeT (truthy_boolVal true)
      -- evaluate the high limb
      have hbase1 : EvE Gen.prog ⟨lc1, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
        evBnBaseVar (ro := ro) hlc1_1 hmS hfS.1.1
      have hkprev : z - 1 < ws.length := by omega
      have hwordPrev : ws[z - 1] < 4294967296 := hfS.1.2.2.1 (z - 1) hkprev
      have hloadPrev : EvE Gen.prog ⟨lc1, m, ro⟩
          (shlLoadU32 1
            (.bin .sub (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 1))))
          (.int IntTy.u32 ws[z - 1]) :=
        evBnLimb (ro := ro) (base := .field (.var 1) 0)
          (idxE := .bin .sub (some IntTy.i32) (.var idxVar)
            (.const (.int IntTy.i32 1)))
          hmS hfS hbase1 hsubEv hkprev
      have hsub32Ev : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4))
          (.int IntTy.i32 (32 - bits)) :=
        EvE.bin (EvE.const (.int IntTy.i32 32)) hvar4_1
          (bnEvalBin_sub_i32 32 bits (by decide) (by omega) (by omega))
      have hshiftlt : 32 - bits < 32 := by omega
      have hshrRaw := EvE.bin hloadPrev hsub32Ev
        (bnEvalBin_shr_u32_by_i32 ws[z - 1] (32 - bits) hwordPrev hshiftlt)
      have hshrEv : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .shr (some IntTy.u32)
            (shlLoadU32 1 (.bin .sub (some IntTy.i32) (.var idxVar)
              (.const (.int IntTy.i32 1))))
            (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
          (.int IntTy.u32 (ws[z - 1] / 2 ^ (32 - bits))) := by
        simpa [shlLoadU32] using hshrRaw
      have hlowVal : lowVal = (ws.getD z 0 * 2 ^ bits) % 4294967296 := by
        simp [lowVal, hb0]
      have hlc1v' : lc1 vVar =
          some (.int IntTy.u32 ((ws.getD z 0 * 2 ^ bits) % 4294967296)) := by
        simpa [lowVal, hb0] using hlc1v
      have hlowLt : (ws.getD z 0 * 2 ^ bits) % 4294967296 < 4294967296 :=
        Nat.mod_lt _ (by decide)
      have hhighLt : ws[z - 1] / 2 ^ (32 - bits) < 4294967296 :=
        shl_top_lt ws[z - 1] bits hbits hwordPrev
      have hcastVar : EvE Gen.prog ⟨lc1, m, ro⟩
          (.cast IntTy.u32 (.var vVar))
          (.int IntTy.u32 ((ws.getD z 0 * 2 ^ bits) % 4294967296)) :=
        EvE.cast (EvE.var hlc1v') (bnCast_u32_u32 _ hlowLt)
      have hcastShr : EvE Gen.prog ⟨lc1, m, ro⟩
          (.cast IntTy.u32
            (.bin .shr (some IntTy.u32)
              (shlLoadU32 1 (.bin .sub (some IntTy.i32) (.var idxVar)
                (.const (.int IntTy.i32 1))))
              (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4))))
          (.int IntTy.u32 (ws[z - 1] / 2 ^ (32 - bits))) :=
        EvE.cast hshrEv (bnCast_u32_u32 _ hhighLt)
      have hborRaw := EvE.bin hcastVar hcastShr
        (bnEvalBin_bor_u32 ((ws.getD z 0 * 2 ^ bits) % 4294967296)
          (ws[z - 1] / 2 ^ (32 - bits)) hlowLt hhighLt)
      have horProps := shl_or_add_and_lt ws[z] ws[z - 1] bits hbits hwordz hwordPrev
      have horEq : ((ws.getD z 0 * 2 ^ bits) % 4294967296) |||
            (ws[z - 1] / 2 ^ (32 - bits)) =
          ((ws.getD z 0 * 2 ^ bits) % 4294967296) +
            (ws[z - 1] / 2 ^ (32 - bits)) := by
        have h := horProps.1
        rw [← hlowz] at h
        exact h
      have hsumLt : ((ws.getD z 0 * 2 ^ bits) % 4294967296) +
            (ws[z - 1] / 2 ^ (32 - bits)) < 4294967296 := by
        have h := horProps.2
        rw [← hlowz] at h
        exact h
      have hborEqVal : Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
            (ws[z - 1] / 2 ^ (32 - bits)) =
          ((ws.getD z 0 * 2 ^ bits) % 4294967296) +
            (ws[z - 1] / 2 ^ (32 - bits)) := by
        simpa using horEq
      have hborLt : Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
            (ws[z - 1] / 2 ^ (32 - bits)) < 4294967296 := by
        rw [hborEqVal]; exact hsumLt
      have hborEv : EvE Gen.prog ⟨lc1, m, ro⟩
          (.bin .bor (some IntTy.u32)
            (.cast IntTy.u32 (.var vVar))
            (.cast IntTy.u32
              (.bin .shr (some IntTy.u32)
                (shlLoadU32 1 (.bin .sub (some IntTy.i32) (.var idxVar)
                  (.const (.int IntTy.i32 1))))
                (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))))
          (.int IntTy.u32 (Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
            (ws[z - 1] / 2 ^ (32 - bits)))) := by
        simpa using hborRaw
      have hcastOut : EvE Gen.prog ⟨lc1, m, ro⟩
          (.cast IntTy.u32
            (.bin .bor (some IntTy.u32)
              (.cast IntTy.u32 (.var vVar))
              (.cast IntTy.u32
                (.bin .shr (some IntTy.u32)
                  (shlLoadU32 1 (.bin .sub (some IntTy.i32) (.var idxVar)
                    (.const (.int IntTy.i32 1))))
                  (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4))))))
          (.int IntTy.u32 (Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
            (ws[z - 1] / 2 ^ (32 - bits)))) :=
        EvE.cast hborEv (bnCast_u32_u32 _ hborLt)
      have hsetHigh : ExS Gen.prog ⟨lc1, m, ro⟩
          (shlSetHighStmt idxVar vVar) .normal
          ⟨lc1.upd vVar (.int IntTy.u32
            (Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
              (ws[z - 1] / 2 ^ (32 - bits)))), m, ro⟩ := by
        unfold shlSetHighStmt
        exact ExS.set hcastOut
      have hhighExs : ExS Gen.prog ⟨lc1, m, ro⟩
          (.ite (shlHighCond idxVar) (shlSetHighStmt idxVar vVar) .skip)
          .normal
          ⟨lc1.upd vVar (.int IntTy.u32
            (Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
              (ws[z - 1] / 2 ^ (32 - bits)))), m, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hsetHigh
      let lc2 := lc1.upd vVar (.int IntTy.u32
        (Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
          (ws[z - 1] / 2 ^ (32 - bits))))
      refine ⟨lc2, ?_, ?_, ?_⟩
      · -- shlThenStmt = seq set-low (ite high ...)
        unfold shlThenStmt
        exact ExS.seq hsetLowExs (by simpa [lc2] using hhighExs)
      · have hvalEq : shlLimbAt ws bits z =
            Nat.lor ((ws.getD z 0 * 2 ^ bits) % 4294967296)
              (ws[z - 1] / 2 ^ (32 - bits)) := by
          unfold shlLimbAt
          rw [if_neg hb0, if_pos ⟨hb0, hzpos⟩]
          have hprev : ws.getD (z - 1) 0 = ws[z - 1] := sx_getD_eq_getElem hkprev
          rw [hprev]
          exact hborEqVal.symm
        simp [lc2, hvalEq]
      · intro j hj
        simp [lc2, Locals.upd, hj, hlc1other j hj]

theorem shl_top_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (vVar bs os : Nat) (blkS : Block) (ws : List Nat) (bits : Nat)
    (h1 : lc 1 = some (.ptr bs os))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (hmS : m bs = some blkS) (hfS : BnFields blkS os ws)
    (hbits : bits < 32) (hb0 : bits ≠ 0) (hne : ws ≠ []) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ (shlSetTopStmt vVar) .normal
        ⟨lc', m, ro⟩ ∧
      lc' vVar = some (.int IntTy.u32
        (ws.getD (ws.length - 1) 0 / 2 ^ (32 - bits))) ∧
      ∀ j, j ≠ vVar → lc' j = lc j := by
  have hlen31 : ws.length < 2147483648 := by
    have := hfS.1.2.1; simp only [bnCapLimbs] at this; omega
  have hlenpos : 1 ≤ ws.length := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons w rest => simp
  have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ (shlLenExpr 1)
      (.int IntTy.i32 ws.length) :=
    evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
  have hsubEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (shlLenExpr 1)
        (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (ws.length - 1)) :=
    EvE.bin hlenEv (EvE.const (.int IntTy.i32 1))
      (bnEvalBin_sub_i32 ws.length 1 hlen31 (by decide) (by omega))
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
    evBnBaseVar (ro := ro) h1 hmS hfS.1.1
  have hkprev : ws.length - 1 < ws.length := by omega
  have hloadPrev : EvE Gen.prog ⟨lc, m, ro⟩
      (shlLoadU32 1
        (.bin .sub (some IntTy.i32) (shlLenExpr 1) (.const (.int IntTy.i32 1))))
      (.int IntTy.u32 ws[ws.length - 1]) :=
    evBnLimb (ro := ro) (base := .field (.var 1) 0)
      (idxE := .bin .sub (some IntTy.i32) (shlLenExpr 1)
        (.const (.int IntTy.i32 1)))
      hmS hfS hbase hsubEv hkprev
  have hsub32Ev : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4))
      (.int IntTy.i32 (32 - bits)) :=
    EvE.bin (EvE.const (.int IntTy.i32 32)) (EvE.var h4)
      (bnEvalBin_sub_i32 32 bits (by decide) (by omega) (by omega))
  have hwordPrev : ws[ws.length - 1] < 4294967296 :=
    hfS.1.2.2.1 (ws.length - 1) hkprev
  have hshiftlt : 32 - bits < 32 := by omega
  have hshrRaw := EvE.bin hloadPrev hsub32Ev
    (bnEvalBin_shr_u32_by_i32 ws[ws.length - 1] (32 - bits)
      hwordPrev hshiftlt)
  have hgetprev : ws.getD (ws.length - 1) 0 = ws[ws.length - 1] :=
    sx_getD_eq_getElem hkprev
  have hshrEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .shr (some IntTy.u32)
        (shlLoadU32 1
          (.bin .sub (some IntTy.i32) (shlLenExpr 1)
            (.const (.int IntTy.i32 1))))
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
      (.int IntTy.u32 (ws.getD (ws.length - 1) 0 / 2 ^ (32 - bits))) := by
    have hvalEq : ws.getD (ws.length - 1) 0 / 2 ^ (32 - bits) =
        ws[ws.length - 1] / 2 ^ (32 - bits) := by rw [hgetprev]
    rw [hvalEq]
    simpa [shlLoadU32] using hshrRaw
  refine ⟨lc.upd vVar (.int IntTy.u32
      (ws.getD (ws.length - 1) 0 / 2 ^ (32 - bits))),
    ?_, ?_, ?_⟩
  · unfold shlSetTopStmt
    exact ExS.set hshrEv
  · simp [Locals.upd]
  · intro j hj
    simp [Locals.upd, hj]

theorem shl_compute_ite_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (iVar idxVar vVar bs os : Nat) (blkS : Block) (ws : List Nat)
    (words bits i idxRep : Nat)
    (h1 : lc 1 = some (.ptr bs os))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (hidx : lc idxVar = some (.int IntTy.i32 idxRep))
    (hv0 : lc vVar = some (.int IntTy.u32 0))
    (hv_idx : vVar ≠ idxVar) (hv1 : vVar ≠ 1) (hv4 : vVar ≠ 4)
    (hmS : m bs = some blkS) (hfS : BnFields blkS os ws)
    (hbits : bits < 32) (hwords31 : words < 2147483648)
    (hi31 : i < 2147483648)
    (hidxRep : idxRep = IntTy.i32.wrap ((i : Int) - (words : Int)))
    (hne : bits ≠ 0 → ws ≠ []) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ (shlComputeVIte idxVar vVar) .normal
        ⟨lc', m, ro⟩ ∧
      lc' vVar = some (.int IntTy.u32 (shlLimbByWords ws words bits i)) ∧
      ∀ j, j ≠ vVar → lc' j = lc j := by
  have hlen31 : ws.length < 2147483648 := by
    have := hfS.1.2.1; simp only [bnCapLimbs] at this; omega
  have hlen32 : ws.length < 4294967296 := by omega
  have hIdxLt32 : idxRep < 4294967296 := by
    rw [hidxRep]; exact sx_i32_wrap_lt _
  have hIdxToInt : IntTy.i32.toInt idxRep = (i : Int) - (words : Int) := by
    rw [hidxRep]
    exact sx_i32_toInt_wrap ((i : Int) - (words : Int)) (by omega) (by omega)
  have hto0 : IntTy.i32.toInt (0 : Nat) = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  have hlenToInt : IntTy.i32.toInt ws.length = (ws.length : Int) :=
    bnToInt_i32_lt_half hlen31
  have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ (shlLenExpr 1)
      (.int IntTy.i32 ws.length) :=
    evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
  by_cases hltw : i < words
  · -- negative index: v stays 0
    have hneg : IntTy.i32.toInt idxRep < 0 := by
      rw [hIdxToInt]; omega
    have hgeF : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ge (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 0)))
        (boolVal false) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidx)
        (EvE.const (.int IntTy.i32 0))
        (sx_evalBin_ge_i32_zero_neg hIdxLt32 hneg)
    have hvalidF : EvE Gen.prog ⟨lc, m, ro⟩ (shlIdxValidCond idxVar) (boolVal false) := by
      unfold shlIdxValidCond
      exact EvE.land_false hgeF (truthy_boolVal false)
    have hneRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
      (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
    have htopF : EvE Gen.prog ⟨lc, m, ro⟩ (shlTopCond idxVar) (boolVal false) := by
      unfold shlTopCond
      by_cases hb0 : bits = 0
      · have hdec : decide (bits ≠ 0) = false := by simp [hb0]
        have hneF : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          simpa [hdec] using hneRaw
        exact EvE.land_false hneF (truthy_boolVal false)
      · have hdec : decide (bits ≠ 0) = true := by simp [hb0]
        have hneT : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
            (boolVal true) := by
          simpa [hdec] using hneRaw
        have hneq : idxRep ≠ ws.length := by
          intro heq
          rw [heq, hlenToInt] at hIdxToInt
          omega
        have hdecEq : decide (IntTy.i32.toInt idxRep =
            IntTy.i32.toInt ws.length) = false := by
          apply decide_eq_false
          intro heq
          rw [hlenToInt] at heq
          have := congrArg (fun z : Int => z) heq
          rw [hIdxToInt] at heq
          omega
        have heqRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidx)
          hlenEv (bnEvalBin_eq_i32 idxRep ws.length hIdxLt32 hlen32)
        have heqF : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .eq (some IntTy.i32) (.var idxVar) (shlLenExpr 1))
            (boolVal false) := by
          simpa [shlLenExpr, hdecEq] using heqRaw
        exact EvE.land_true hneT (truthy_boolVal true) heqF (truthy_boolVal false)
    have helse : ExS Gen.prog ⟨lc, m, ro⟩
        (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip)
        .normal ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) htopF (truthy_boolVal false) ExS.skip
    have hite : ExS Gen.prog ⟨lc, m, ro⟩ (shlComputeVIte idxVar vVar)
        .normal ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hvalidF (truthy_boolVal false) helse
    refine ⟨lc, hite, ?_, fun _ _ => rfl⟩
    rw [hv0]
    simp [shlLimbByWords, hltw]
  · -- nonnegative index z = i - words
    have hlewi : words ≤ i := Nat.le_of_not_lt hltw
    let z := i - words
    have hz31 : z < 2147483648 := by dsimp [z]; omega
    have hz32 : z < 4294967296 := by omega
    have hzi : z + words = i := by dsimp [z]; omega
    have hzcast : ((i : Int) - (words : Int)) = (z : Int) := by
      dsimp [z]; omega
    have hIdxEqNat : idxRep = z := by
      rw [hidxRep, hzcast]
      exact sx_i32_wrap_small (z : Int) (by exact Int.natCast_nonneg z)
        (Int.ofNat_lt.mpr hz32)
    have hidxZ : lc idxVar = some (.int IntTy.i32 z) := by
      simpa [hIdxEqNat] using hidx
    have hzToInt : IntTy.i32.toInt z = (z : Int) := bnToInt_i32_lt_half hz31
    have hgeT : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ge (some IntTy.i32) (.var idxVar) (.const (.int IntTy.i32 0)))
        (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidxZ)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small z 0 hz31 (by decide))
      have hdec : decide (z ≥ 0) = true := by simp
      simpa [hdec] using hraw
    by_cases hzlen : z < ws.length
    · -- first branch: 0 <= idx < b->len
      have hltT : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .lt (some IntTy.i32) (.var idxVar) (shlLenExpr 1))
          (boolVal true) := by
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidxZ)
          hlenEv (evalBin_lt_i32_small z ws.length hz31 hlen31)
        have hlt' : z < ws.length := hzlen
        simpa [shlLenExpr, hlt'] using hraw
      have hvalidT : EvE Gen.prog ⟨lc, m, ro⟩ (shlIdxValidCond idxVar) (boolVal true) := by
        unfold shlIdxValidCond
        exact EvE.land_true hgeT (truthy_boolVal true) hltT (truthy_boolVal true)
      obtain ⟨lc', hthen, hthenVal, hthenOther⟩ :=
        shl_then_correct lc m ro idxVar vVar bs os blkS ws bits z
          h1 h4 hidxZ hv_idx hv1 hv4 hmS hfS hbits hz31 hzlen
      refine ⟨lc', ExS.ite (bc := true) hvalidT (truthy_boolVal true) hthen, ?_, hthenOther⟩
      rw [hthenVal]
      simp [shlLimbByWords, hltw, z]
    · -- idx >= b->len: no low branch
      have hltF : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .lt (some IntTy.i32) (.var idxVar) (shlLenExpr 1))
          (boolVal false) := by
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidxZ)
          hlenEv (evalBin_lt_i32_small z ws.length hz31 hlen31)
        have hnot : ¬ z < ws.length := hzlen
        simpa [shlLenExpr, hnot] using hraw
      have hvalidF : EvE Gen.prog ⟨lc, m, ro⟩ (shlIdxValidCond idxVar) (boolVal false) := by
        unfold shlIdxValidCond
        exact EvE.land_true hgeT (truthy_boolVal true) hltF (truthy_boolVal false)
      have hzge : ws.length ≤ z := Nat.le_of_not_lt hzlen
      have hgetz0 : ws.getD z 0 = 0 := sx_getD_eq_zero_of_ge hzge
      have hneRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
      by_cases hb0 : bits = 0
      · -- bits == 0: top condition is false, v stays 0
        have hdec : decide (bits ≠ 0) = false := by simp [hb0]
        have hneF : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          simpa [hdec] using hneRaw
        have htopF : EvE Gen.prog ⟨lc, m, ro⟩ (shlTopCond idxVar) (boolVal false) := by
          unfold shlTopCond
          exact EvE.land_false hneF (truthy_boolVal false)
        have helse : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip)
            .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := false) htopF (truthy_boolVal false) ExS.skip
        have hite : ExS Gen.prog ⟨lc, m, ro⟩ (shlComputeVIte idxVar vVar)
            .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := false) hvalidF (truthy_boolVal false) helse
        refine ⟨lc, hite, ?_, fun _ _ => rfl⟩
        rw [hv0]
        have hvalz : shlLimbAt ws bits z = 0 := by
          unfold shlLimbAt
          rw [if_pos hb0]
          have hcond : ¬ (bits ≠ 0 ∧ 1 ≤ z) := by
            intro h; exact h.1 hb0
          rw [if_neg hcond, hgetz0]
        have hbw : shlLimbByWords ws words bits i = shlLimbAt ws bits z := by
          rw [shlLimbByWords, if_neg hltw]
        rw [hbw, hvalz]
      · -- bits != 0
        have hdec : decide (bits ≠ 0) = true := by simp [hb0]
        have hne := hne hb0
        have hlenpos : 1 ≤ ws.length := by
          cases ws with
          | nil => exact absurd rfl hne
          | cons w rest => simp
        have hneT : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
            (boolVal true) := by
          simpa [hdec] using hneRaw
        by_cases hzEq : z = ws.length
        · -- top carry limb
          have hdecEq : decide (IntTy.i32.toInt z =
              IntTy.i32.toInt ws.length) = true := by
            simp [hzEq]
          have heqRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidxZ)
            hlenEv (bnEvalBin_eq_i32 z ws.length hz32 hlen32)
          have heqT : EvE Gen.prog ⟨lc, m, ro⟩
              (.bin .eq (some IntTy.i32) (.var idxVar) (shlLenExpr 1))
              (boolVal true) := by
            simpa [shlLenExpr, hdecEq] using heqRaw
          have htopT : EvE Gen.prog ⟨lc, m, ro⟩ (shlTopCond idxVar) (boolVal true) := by
            unfold shlTopCond
            exact EvE.land_true hneT (truthy_boolVal true) heqT (truthy_boolVal true)
          obtain ⟨lc', htopExs, htopVal, htopOther⟩ :=
            shl_top_correct lc m ro vVar bs os blkS ws bits
              h1 h4 hmS hfS hbits hb0 hne
          have helse : ExS Gen.prog ⟨lc, m, ro⟩
              (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip)
              .normal ⟨lc', m, ro⟩ :=
            ExS.ite (bc := true) htopT (truthy_boolVal true) htopExs
          refine ⟨lc', ExS.ite (bc := false) hvalidF (truthy_boolVal false) helse,
            ?_, htopOther⟩
          have hvalEq : shlLimbAt ws bits z =
              ws.getD (ws.length - 1) 0 / 2 ^ (32 - bits) := by
            rw [hzEq]
            unfold shlLimbAt
            have hgetlen : ws.getD ws.length 0 = 0 :=
              sx_getD_eq_zero_of_ge (Nat.le_refl _)
            have hpos : 1 ≤ ws.length := hlenpos
            simp [hb0, hgetlen, hpos]
          rw [htopVal]
          have hbw : shlLimbByWords ws words bits i = shlLimbAt ws bits z := by
            rw [shlLimbByWords, if_neg hltw]
          rw [hbw, hvalEq]
        · -- z > len: v stays 0
          have hdecEq : decide (IntTy.i32.toInt z =
              IntTy.i32.toInt ws.length) = false := by
            apply decide_eq_false
            intro heq
            rw [hzToInt, hlenToInt] at heq
            omega
          have heqRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) hidxZ)
            hlenEv (bnEvalBin_eq_i32 z ws.length hz32 hlen32)
          have heqF : EvE Gen.prog ⟨lc, m, ro⟩
              (.bin .eq (some IntTy.i32) (.var idxVar) (shlLenExpr 1))
              (boolVal false) := by
            simpa [shlLenExpr, hdecEq] using heqRaw
          have htopF : EvE Gen.prog ⟨lc, m, ro⟩ (shlTopCond idxVar) (boolVal false) := by
            unfold shlTopCond
            exact EvE.land_true hneT (truthy_boolVal true) heqF (truthy_boolVal false)
          have helse : ExS Gen.prog ⟨lc, m, ro⟩
              (.ite (shlTopCond idxVar) (shlSetTopStmt vVar) .skip)
              .normal ⟨lc, m, ro⟩ :=
            ExS.ite (bc := false) htopF (truthy_boolVal false) ExS.skip
          have hite : ExS Gen.prog ⟨lc, m, ro⟩ (shlComputeVIte idxVar vVar)
              .normal ⟨lc, m, ro⟩ :=
            ExS.ite (bc := false) hvalidF (truthy_boolVal false) helse
          refine ⟨lc, hite, ?_, fun _ _ => rfl⟩
          rw [hv0]
          have hzgt : ws.length < z := by omega
          have hgetprev0 : ws.getD (z - 1) 0 = 0 := by
            apply sx_getD_eq_zero_of_ge
            omega
          have hz1 : 1 ≤ z := by omega
          have hvalz : shlLimbAt ws bits z = 0 := by
            unfold shlLimbAt
            rw [if_neg hb0, if_pos ⟨hb0, hz1⟩, hgetz0, hgetprev0]
            simp
          have hbw : shlLimbByWords ws words bits i = shlLimbAt ws bits z := by
            rw [shlLimbByWords, if_neg hltw]
          rw [hbw, hvalz]

theorem shl_prepare_v_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (iVar idxVar vVar bs os : Nat) (blkS : Block) (ws : List Nat)
    (words bits i : Nat)
    (h1 : lc 1 = some (.ptr bs os))
    (h3 : lc 3 = some (.int IntTy.i32 words))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (hiVar : lc iVar = some (.int IntTy.i32 i))
    (hv_idx : vVar ≠ idxVar)
    (hidx1 : idxVar ≠ 1) (hv1 : vVar ≠ 1)
    (hidx4 : idxVar ≠ 4) (hv4 : vVar ≠ 4)
    (hmS : m bs = some blkS) (hfS : BnFields blkS os ws)
    (hbits : bits < 32) (hwords31 : words < 2147483648)
    (hi31 : i < 2147483648) (hne : bits ≠ 0 → ws ≠ []) :
    ∃ lcA lcB lcC,
      ExS Gen.prog ⟨lc, m, ro⟩
        (.set idxVar (.bin .sub (some IntTy.i32) (.var iVar) (.var 3)))
        .normal ⟨lcA, m, ro⟩ ∧
      ExS Gen.prog ⟨lcA, m, ro⟩
        (.set vVar (.const (.int IntTy.u32 0)))
        .normal ⟨lcB, m, ro⟩ ∧
      ExS Gen.prog ⟨lcB, m, ro⟩ (shlComputeVIte idxVar vVar)
        .normal ⟨lcC, m, ro⟩ ∧
      lcC vVar = some (.int IntTy.u32 (shlLimbByWords ws words bits i)) ∧
      (∀ j, j ≠ idxVar → j ≠ vVar → lcC j = lc j) := by
  let idxRep := IntTy.i32.wrap ((i : Int) - (words : Int))
  have hsubEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.var iVar) (.var 3))
      (.int IntTy.i32 idxRep) :=
    EvE.bin (EvE.var hiVar) (EvE.var h3)
      (sx_evalBin_sub_i32_wrap i words hi31 hwords31)
  let lcA := lc.upd idxVar (.int IntTy.i32 idxRep)
  have hsetIdx : ExS Gen.prog ⟨lc, m, ro⟩
      (.set idxVar (.bin .sub (some IntTy.i32) (.var iVar) (.var 3)))
      .normal ⟨lcA, m, ro⟩ :=
    ExS.set hsubEv
  let lcB := lcA.upd vVar (.int IntTy.u32 0)
  have hsetV : ExS Gen.prog ⟨lcA, m, ro⟩
      (.set vVar (.const (.int IntTy.u32 0)))
      .normal ⟨lcB, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.u32 0))
  have h1B : lcB 1 = some (.ptr bs os) := by
    have h1A : lcA 1 = lc 1 := by
      simp [lcA, Locals.upd, Ne.symm hidx1]
    have h1B' : lcB 1 = lcA 1 := by
      simp [lcB, Locals.upd, Ne.symm hv1]
    rw [h1B', h1A, h1]
  have h4B : lcB 4 = some (.int IntTy.i32 bits) := by
    have h4A : lcA 4 = lc 4 := by
      simp [lcA, Locals.upd, Ne.symm hidx4]
    have h4B' : lcB 4 = lcA 4 := by
      simp [lcB, Locals.upd, Ne.symm hv4]
    rw [h4B', h4A, h4]
  have hidxB : lcB idxVar = some (.int IntTy.i32 idxRep) := by
    have hB : lcB idxVar = lcA idxVar := by
      simp [lcB, Locals.upd, Ne.symm hv_idx]
    rw [hB]
    simp [lcA, Locals.upd]
  have hv0B : lcB vVar = some (.int IntTy.u32 0) := by
    simp [lcB, Locals.upd]
  obtain ⟨lcC, hcomp, hvalC, hotherC⟩ :=
    shl_compute_ite_correct lcB m ro iVar idxVar vVar bs os blkS ws
      words bits i idxRep h1B h4B hidxB hv0B hv_idx hv1 hv4
      hmS hfS hbits hwords31 hi31 rfl hne
  refine ⟨lcA, lcB, lcC, hsetIdx, hsetV, hcomp, hvalC, ?_⟩
  intro j hji hjv
  rw [hotherC j hjv]
  have hB : lcB j = lcA j := by
    simp [lcB, Locals.upd, hjv]
  have hA : lcA j = lc j := by
    simp [lcA, Locals.upd, hji]
  rw [hB, hA]

theorem cmpLimbsDown_take_reverse_sign {x y : List Nat} {i : Nat}
    (hx : i < x.length) (hy : i < y.length) (hne : x[i] ≠ y[i]) :
    cmpLimbsDown (x.take (i + 1)).reverse (y.take (i + 1)).reverse =
      if x[i] > y[i] then 1 else 4294967295 := by
  rw [List.take_succ_eq_append_getElem hx, List.take_succ_eq_append_getElem hy,
    List.reverse_append, List.reverse_append]
  by_cases hlt : x[i] < y[i]
  · have hgt : ¬ x[i] > y[i] := by omega
    simp [cmpLimbsDown, hlt, hgt]
  · have hgt : x[i] > y[i] := by omega
    simp [cmpLimbsDown, hlt, hgt]

theorem cmpLimbsDown_take_succ_eq_of_eq {x y : List Nat} {i : Nat}
    (hx : i < x.length) (hy : i < y.length) (heq : x[i] = y[i]) :
    cmpLimbsDown (x.take (i + 1)).reverse (y.take (i + 1)).reverse =
      cmpLimbsDown (x.take i).reverse (y.take i).reverse := by
  rw [List.take_succ_eq_append_getElem hx, List.take_succ_eq_append_getElem hy,
    List.reverse_append, List.reverse_append, heq]
  simp [cmpLimbsDown]

theorem cshl_loop_neg_exit (ro : Bool) (lc : Locals) (m : Mem)
    (h6 : lc 6 = some (.int IntTy.i32 4294967295)) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0 .normal
      ⟨lc, m, ro⟩ := by
  have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ cshlLoopCond (boolVal false) := by
    unfold cshlLoopCond
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h6)
      (EvE.const (.int IntTy.i32 0)) bnEvalBin_ge_i32_neg1_zero
    simpa using hraw
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cshlLoopBody .brk
      ⟨lc, m, ro⟩ := by
    unfold cshlLoopBody
    exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
  rw [cshl_loop_eq]
  exact ExS.loop_brk hbody

theorem cshl_cmp_ite_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (bd od : Nat) (blkD : Block) (wd y : List Nat) (i : Nat)
    (h0 : lc 0 = some (.ptr bd od))
    (hyi : i < y.length)
    (h6 : lc 6 = some (.int IntTy.i32 i))
    (h8 : lc 8 = some (.int IntTy.u32 y[i]))
    (hmD : m bd = some blkD) (hfD : BnFields blkD od wd)
    (hi : i < wd.length)
    (hydlt : y[i] < 4294967296) :
    (wd[i] ≠ y[i] ∧
      ∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ cshlCmpIte
        (.ret (some (.int IntTy.i32 (if wd[i] > y[i] then 1 else 4294967295))))
        ⟨lf, m, ro⟩) ∨
    (wd[i] = y[i] ∧
      ExS Gen.prog ⟨lc, m, ro⟩ cshlCmpIte .normal ⟨lc, m, ro⟩) := by
  have hwdlt : wd[i] < 4294967296 := hfD.1.2.2.1 i hi
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr bd od) :=
    evBnBaseVar h0 hmD hfD.1.1
  have hloadA : EvE Gen.prog ⟨lc, m, ro⟩ (shlLoadU32 0 (.var 6))
      (.int IntTy.u32 wd[i]) :=
    evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := .var 6)
      hmD hfD hbase (EvE.var h6) hi
  have hvar8 : EvE Gen.prog ⟨lc, m, ro⟩ (.var 8)
      (.int IntTy.u32 y[i]) := EvE.var h8
  have hneRaw := EvE.bin hloadA hvar8
    (bnEvalBin_ne_u32 wd[i] y[i] hwdlt hydlt)
  by_cases hneq : wd[i] ≠ y[i]
  · have hdec : decide (wd[i] ≠ y[i]) = true := by simp [hneq]
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cshlCmpCond (boolVal true) := by
      simpa [cshlCmpCond, hdec] using hneRaw
    have hgtRaw := EvE.bin hloadA hvar8
      (bnEvalBin_gt_u32 wd[i] y[i] hwdlt hydlt)
    have hretEv : EvE Gen.prog ⟨lc, m, ro⟩ cshlCmpRetExpr
        (.int IntTy.i32 (if wd[i] > y[i] then 1 else 4294967295)) := by
      unfold cshlCmpRetExpr
      by_cases hgt : wd[i] > y[i]
      · have hdecg : decide (wd[i] > y[i]) = true := by simp [hgt]
        have hgtT : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .gt (some IntTy.u32) (shlLoadU32 0 (.var 6)) (.var 8))
            (boolVal true) := by
          simpa [hdecg] using hgtRaw
        have h := EvE.cond (a := .const (.int IntTy.i32 1))
          (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          hgtT (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
        simpa [hgt] using h
      · have hdecg : decide (wd[i] > y[i]) = false := by simp [hgt]
        have hgtF : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .gt (some IntTy.u32) (shlLoadU32 0 (.var 6)) (.var 8))
            (boolVal false) := by
          simpa [hdecg] using hgtRaw
        have hneg : EvE Gen.prog ⟨lc, m, ro⟩
            (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
            (.int IntTy.i32 4294967295) :=
          EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
        have h := EvE.cond (a := .const (.int IntTy.i32 1))
          (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          hgtF (truthy_boolVal false) hneg
        simpa [hgt] using h
    have hret : ExS Gen.prog ⟨lc, m, ro⟩ cshlCmpIte
        (.ret (some (.int IntTy.i32
          (if wd[i] > y[i] then 1 else 4294967295))))
        ⟨lc, m, ro⟩ := by
      unfold cshlCmpIte
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true) (ExS.ret hretEv)
    exact Or.inl ⟨hneq, lc, hret⟩
  · have hnod : ¬ (wd[i] ≠ y[i]) := hneq
    have heq : wd[i] = y[i] := by omega
    have hdec : decide (wd[i] ≠ y[i]) = false := by simp [heq]
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ cshlCmpCond (boolVal false) := by
      simpa [cshlCmpCond, hdec] using hneRaw
    have hskip : ExS Gen.prog ⟨lc, m, ro⟩ cshlCmpIte .normal ⟨lc, m, ro⟩ := by
      unfold cshlCmpIte
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    exact Or.inr ⟨heq, hskip⟩

theorem cshl_loop_correct
    (ro : Bool) (m : Mem)
    (bd od bs os : Nat) (blkD blkS : Block) (wd ws y : List Nat)
    (words bits : Nat)
    (hmD : m bd = some blkD) (hmS : m bs = some blkS)
    (hfD : BnFields blkD od wd) (hfS : BnFields blkS os ws)
    (hne : ws ≠ [])
    (hy : y = shiftLimbList ws (32 * words + bits))
    (hlenEq : wd.length = y.length)
    (hbits : bits < 32) (hwords31 : words < 2147483648) :
    ∀ (i : Nat) (lc : Locals),
      i < wd.length →
      i < 2147483648 →
      lc 0 = some (.ptr bd od) →
      lc 1 = some (.ptr bs os) →
      lc 3 = some (.int IntTy.i32 words) →
      lc 4 = some (.int IntTy.i32 bits) →
      lc 6 = some (.int IntTy.i32 i) →
      cmpLimbsDown wd.reverse y.reverse =
        cmpLimbsDown (wd.take (i + 1)).reverse (y.take (i + 1)).reverse →
      (∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0
          (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse y.reverse))))
          ⟨lf, m, ro⟩)
      ∨ (∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0 .normal
          ⟨lf, m, ro⟩ ∧ cmpLimbsDown wd.reverse y.reverse = 0) := by
  have hwslt : ∀ w ∈ ws, w < 4294967296 := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, hjw⟩
    rw [← hjw]
    exact hfS.1.2.2.1 j hj
  have hylt : ∀ v ∈ y, v < 4294967296 := by
    intro v hv
    rw [hy] at hv
    exact shiftLimbList_lt ws (32 * words + bits) hwslt v hv
  intro i
  induction i with
  | zero =>
    intro lc hi hi31 h0 h1 h3 h4 h6 hcmpInv
    have hy0 : 0 < y.length := by omega
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cshlLoopCond (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h6)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small 0 0 (by decide) (by decide))
      have hpos : (0 : Nat) ≥ 0 := Nat.zero_le _
      simpa [cshlLoopCond, hpos] using hraw
    obtain ⟨lcA, lcB, lcC, hsetIdx, hsetV, hcomp, hvalC, hotherC⟩ :=
      shl_prepare_v_correct lc m ro 6 7 8 bs os blkS ws words bits 0
        h1 h3 h4 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
        hmS hfS hbits hwords31 hi31 (fun _ => hne)
    have h0C : lcC 0 = some (.ptr bd od) := by
      have h := hotherC 0 (by decide) (by decide)
      rw [h, h0]
    have h6C : lcC 6 = some (.int IntTy.i32 0) := by
      have h := hotherC 6 (by decide) (by decide)
      rw [h, h6]
    have hvalEq : shlLimbByWords ws words bits 0 = y[0] := by
      have hget := shlLimbByWords_eq_shift_getD ws words bits 0 hbits hwslt
      have hyget := sx_getD_eq_getElem (l := y) (i := 0) hy0
      rw [← hy] at hget
      unfold shlLimbByWords
      rw [hget, hyget]
    have h8C : lcC 8 = some (.int IntTy.u32 y[0]) := by
      rw [hvalC, hvalEq]
    have hydlt0 : y[0] < 4294967296 :=
      hylt y[0] (List.mem_iff_getElem.mpr ⟨0, hy0, rfl⟩)
    obtain hcmpRes := cshl_cmp_ite_correct lcC m ro bd od blkD wd y 0
      h0C hy0 h6C h8C hmD hfD hi hydlt0
    rcases hcmpRes with ⟨hneq, lf, hcmpExs⟩ | ⟨heq, hcmpNorm⟩
    · have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cshlLoopBody
          (.ret (some (.int IntTy.i32
            (if wd[0] > y[0] then 1 else 4294967295)))) ⟨lf, m, ro⟩ := by
        unfold cshlLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetIdx (ExS.seq hsetV (ExS.seq hcomp hcmpExs)))
      have hloopRet : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0
          (.ret (some (.int IntTy.i32
            (if wd[0] > y[0] then 1 else 4294967295)))) ⟨lf, m, ro⟩ := by
        rw [cshl_loop_eq]
        exact ExS.loop_ret hbody
      have hsign := cmpLimbsDown_take_reverse_sign
        (x := wd) (y := y) (i := 0) hi hy0 hneq
      have hcmpVal : cmpLimbsDown wd.reverse y.reverse =
          (if wd[0] > y[0] then 1 else 4294967295) := by
        rw [hcmpInv]
        exact hsign
      refine Or.inl ⟨lf, ?_⟩
      simpa [hcmpVal] using hloopRet
    · have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cshlLoopBody .normal
          ⟨lcC, m, ro⟩ := by
        unfold cshlLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetIdx (ExS.seq hsetV (ExS.seq hcomp hcmpNorm)))
      have hcast0 : EvE Gen.prog ⟨lcC, m, ro⟩ (.cast IntTy.i32 (.var 6))
          (.int IntTy.i32 0) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog)
          (s := ⟨lcC, m, ro⟩) h6C) (evalCast_i32_i32_lt 0 (by decide))
      have hsub0 : EvE Gen.prog ⟨lcC, m, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin hcast0 (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      have hcastOut : EvE Gen.prog ⟨lcC, m, ro⟩
          (.cast IntTy.i32
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
              (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 4294967295) :=
        EvE.cast (p := Gen.prog) hsub0 bnCast_i32_i32_neg1
      let lcS := lcC.upd 6 (.int IntTy.i32 4294967295)
      have hstep : ExS Gen.prog ⟨lcC, m, ro⟩ cshlLoopStep .normal
          ⟨lcS, m, ro⟩ := by
        unfold cshlLoopStep lcS
        exact ExS.set hcastOut
      have hneg := cshl_loop_neg_exit ro lcS m (by simp [lcS, Locals.upd])
      have hloopNorm : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0
          .normal ⟨lcS, m, ro⟩ := by
        rw [cshl_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hneg
      have hstepEq := cmpLimbsDown_take_succ_eq_of_eq
        (x := wd) (y := y) (i := 0) hi hy0 heq
      have hfull0 : cmpLimbsDown wd.reverse y.reverse = 0 := by
        rw [hcmpInv, hstepEq]
        simp [cmpLimbsDown]
      exact Or.inr ⟨lcS, hloopNorm, hfull0⟩
  | succ k ih =>
    intro lc hi hi31 h0 h1 h3 h4 h6 hcmpInv
    have hyk : k + 1 < y.length := by omega
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cshlLoopCond (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h6)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small (k + 1) 0 (by omega) (by decide))
      have hpos : (k + 1 : Nat) ≥ 0 := Nat.zero_le _
      simpa [cshlLoopCond, hpos] using hraw
    obtain ⟨lcA, lcB, lcC, hsetIdx, hsetV, hcomp, hvalC, hotherC⟩ :=
      shl_prepare_v_correct lc m ro 6 7 8 bs os blkS ws words bits (k + 1)
        h1 h3 h4 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
        hmS hfS hbits hwords31 hi31 (fun _ => hne)
    have h0C : lcC 0 = some (.ptr bd od) := by
      have h := hotherC 0 (by decide) (by decide)
      rw [h, h0]
    have h1C : lcC 1 = some (.ptr bs os) := by
      have h := hotherC 1 (by decide) (by decide)
      rw [h, h1]
    have h3C : lcC 3 = some (.int IntTy.i32 words) := by
      have h := hotherC 3 (by decide) (by decide)
      rw [h, h3]
    have h4C : lcC 4 = some (.int IntTy.i32 bits) := by
      have h := hotherC 4 (by decide) (by decide)
      rw [h, h4]
    have h6C : lcC 6 = some (.int IntTy.i32 (k + 1)) := by
      have h := hotherC 6 (by decide) (by decide)
      rw [h, h6]
    have hvalEq : shlLimbByWords ws words bits (k + 1) = y[k + 1] := by
      have hget := shlLimbByWords_eq_shift_getD ws words bits (k + 1) hbits hwslt
      have hyget := sx_getD_eq_getElem (l := y) (i := k + 1) hyk
      rw [← hy] at hget
      unfold shlLimbByWords
      rw [hget, hyget]
    have h8C : lcC 8 = some (.int IntTy.u32 y[k + 1]) := by
      rw [hvalC, hvalEq]
    have hydlt : y[k + 1] < 4294967296 :=
      hylt y[k + 1] (List.mem_iff_getElem.mpr ⟨k + 1, hyk, rfl⟩)
    obtain hcmpRes := cshl_cmp_ite_correct lcC m ro bd od blkD wd y (k + 1)
      h0C hyk h6C h8C hmD hfD hi hydlt
    rcases hcmpRes with ⟨hneq, lf, hcmpExs⟩ | ⟨heq, hcmpNorm⟩
    · have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cshlLoopBody
          (.ret (some (.int IntTy.i32
            (if wd[k + 1] > y[k + 1] then 1 else 4294967295))))
          ⟨lf, m, ro⟩ := by
        unfold cshlLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetIdx (ExS.seq hsetV (ExS.seq hcomp hcmpExs)))
      have hloopRet : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl_loop0
          (.ret (some (.int IntTy.i32
            (if wd[k + 1] > y[k + 1] then 1 else 4294967295))))
          ⟨lf, m, ro⟩ := by
        rw [cshl_loop_eq]
        exact ExS.loop_ret hbody
      have hsign := cmpLimbsDown_take_reverse_sign
        (x := wd) (y := y) (i := k + 1) hi hyk hneq
      have hcmpVal : cmpLimbsDown wd.reverse y.reverse =
          (if wd[k + 1] > y[k + 1] then 1 else 4294967295) := by
        rw [hcmpInv]
        exact hsign
      refine Or.inl ⟨lf, ?_⟩
      simpa [hcmpVal] using hloopRet
    · have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cshlLoopBody .normal
          ⟨lcC, m, ro⟩ := by
        unfold cshlLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetIdx (ExS.seq hsetV (ExS.seq hcomp hcmpNorm)))
      have hcastK : EvE Gen.prog ⟨lcC, m, ro⟩ (.cast IntTy.i32 (.var 6))
          (.int IntTy.i32 (k + 1)) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog)
          (s := ⟨lcC, m, ro⟩) h6C) (evalCast_i32_i32_lt (k + 1) (by omega))
      have hsub : EvE Gen.prog ⟨lcC, m, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (k + 1 - 1)) :=
        EvE.bin hcastK (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 (k + 1) 1 (by omega) (by decide) (by omega))
      have hsubEq : k + 1 - 1 = k := by omega
      have hcastOut : EvE Gen.prog ⟨lcC, m, ro⟩
          (.cast IntTy.i32
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
              (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 k) := by
        have hsub' : EvE Gen.prog ⟨lcC, m, ro⟩
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 6))
              (.const (.int IntTy.i32 1))) (.int IntTy.i32 k) := by
          simpa [hsubEq] using hsub
        exact EvE.cast (p := Gen.prog) hsub' (evalCast_i32_i32_lt k (by omega))
      let lcS := lcC.upd 6 (.int IntTy.i32 k)
      have hstep : ExS Gen.prog ⟨lcC, m, ro⟩ cshlLoopStep .normal
          ⟨lcS, m, ro⟩ := by
        unfold cshlLoopStep lcS
        exact ExS.set hcastOut
      have hs0 : lcS 0 = some (.ptr bd od) := by
        simp [lcS, Locals.upd, h0C]
      have hs1 : lcS 1 = some (.ptr bs os) := by
        simp [lcS, Locals.upd, h1C]
      have hs3 : lcS 3 = some (.int IntTy.i32 words) := by
        simp [lcS, Locals.upd, h3C]
      have hs4 : lcS 4 = some (.int IntTy.i32 bits) := by
        simp [lcS, Locals.upd, h4C]
      have hs6 : lcS 6 = some (.int IntTy.i32 k) := by
        simp [lcS, Locals.upd]
      have hstepEq := cmpLimbsDown_take_succ_eq_of_eq
        (x := wd) (y := y) (i := k + 1) hi hyk heq
      have hcmpInv' : cmpLimbsDown wd.reverse y.reverse =
          cmpLimbsDown (wd.take (k + 1)).reverse (y.take (k + 1)).reverse := by
        rw [hcmpInv]
        exact hstepEq
      have hk' : k < wd.length := by omega
      have hk31 : k < 2147483648 := by omega
      obtain hrec := ih lcS hk' hk31 hs0 hs1 hs3 hs4 hs6 hcmpInv'
      rcases hrec with hret | hnorm
      · obtain ⟨lf, hEx⟩ := hret
        refine Or.inl ⟨lf, ?_⟩
        rw [cshl_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hEx
      · obtain ⟨lf, hEx, hzero⟩ := hnorm
        refine Or.inr ⟨lf, ?_, hzero⟩
        rw [cshl_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hEx

theorem sxl_evalBin_eq_i32_small (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (a = b))) := by
  rw [bnEvalBin_eq_i32 a b (by omega) (by omega)]
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have hiff : ((a : Int) = (b : Int)) ↔ a = b := by
    constructor
    · intro h; omega
    · intro h; subst b; rfl
  rw [h1, h2]
  exact congrArg (fun z => Res.ok (boolVal z)) (decide_eq_decide.mpr hiff)

def cshlSet3Stmt : Stmt :=
  .set 3 (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))

def cshlSet4Stmt : Stmt :=
  .set 4 (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))

def cshlSet5Stmt : Stmt := .set 5 cshlBlenInitExpr

def cshlTopIteStmt : Stmt := .ite cshlTopCheckCond cshlTopDecrStmt .skip

theorem cshlBodyShape :
    cshlBodyStmt =
      .seq cshlSet3Stmt
        (.seq cshlSet4Stmt
          (.seq cshlSet5Stmt
            (.seq cshlBEmptyIte
              (.seq cshlTopIteStmt
                (.seq cshlLenMismatchIte
                  (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
                    cshlRetZero)))))) := rfl

theorem exs_cshl_body_ret
    (lc lc1 lc2 lc3 : Locals) (m : Mem) (ro : Bool)
    (lf : Locals) (v : Val)
    (h3 : ExS Gen.prog ⟨lc, m, ro⟩ cshlSet3Stmt .normal ⟨lc1, m, ro⟩)
    (h4 : ExS Gen.prog ⟨lc1, m, ro⟩ cshlSet4Stmt .normal ⟨lc2, m, ro⟩)
    (h5 : ExS Gen.prog ⟨lc2, m, ro⟩ cshlSet5Stmt .normal ⟨lc3, m, ro⟩)
    (htail : ExS Gen.prog ⟨lc3, m, ro⟩
      (.seq cshlBEmptyIte
        (.seq cshlTopIteStmt
          (.seq cshlLenMismatchIte
            (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
              cshlRetZero))))
      (.ret (some v)) ⟨lf, m, ro⟩) :
    ExS Gen.prog ⟨lc, m, ro⟩ cshlBodyStmt (.ret (some v)) ⟨lf, m, ro⟩ := by
  rw [cshlBodyShape]
  exact ExS.seq h3 (ExS.seq h4 (ExS.seq h5 htail))

theorem sxl_length_pos {l : List Nat} (hne : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

theorem sxl_topCarry_getElem (wb : List Nat) (bits : Nat) (hne : wb ≠ []) :
    shlTopCarry wb bits =
      wb[wb.length - 1]'(by have := sxl_length_pos hne; omega) /
        2 ^ (32 - bits) := by
  unfold shlTopCarry
  rw [List.getLast?_eq_getLast hne, List.getLast_eq_getElem hne]

theorem cshl_top_ite_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (bb ob : Nat) (blkS : Block) (wb : List Nat)
    (bits blen0 : Nat)
    (h1 : lc 1 = some (.ptr bb ob))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (h5 : lc 5 = some (.int IntTy.i32 blen0))
    (hmS : m bb = some blkS) (hfS : BnFields blkS ob wb)
    (hne : wb ≠ []) (hbits : bits < 32)
    (hblen31 : blen0 < 2147483648) (hblenpos : 1 ≤ blen0) :
    (bits ≠ 0 ∧ shlTopCarry wb bits = 0 ∧
      ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ cshlTopIteStmt .normal
          ⟨lc', m, ro⟩ ∧
        lc' 5 = some (.int IntTy.i32 (blen0 - 1)) ∧
        ∀ j, j ≠ 5 → lc' j = lc j) ∨
    ((bits = 0 ∨ shlTopCarry wb bits ≠ 0) ∧
      ExS Gen.prog ⟨lc, m, ro⟩ cshlTopIteStmt .normal ⟨lc, m, ro⟩) := by
  have hlenpos : 1 ≤ wb.length := sxl_length_pos hne
  have hlen31 : wb.length < 2147483648 := by
    have h := hfS.1.2.1
    simp only [bnCapLimbs] at h
    omega
  have hneRaw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
    (EvE.const (.int IntTy.i32 0))
    (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
  by_cases hb0 : bits = 0
  · have hdec : decide (bits ≠ 0) = false := by simp [hb0]
    have hneF : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      simpa [hdec] using hneRaw
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ cshlTopCheckCond (boolVal false) :=
      EvE.land_false hneF (truthy_boolVal false)
    have hskip : ExS Gen.prog ⟨lc, m, ro⟩ cshlTopIteStmt .normal ⟨lc, m, ro⟩ := by
      unfold cshlTopIteStmt
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    exact Or.inr ⟨Or.inl hb0, hskip⟩
  · have hdec : decide (bits ≠ 0) = true := by simp [hb0]
    have hneT : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (boolVal true) := by
      simpa [hdec] using hneRaw
    -- top limb load: w->w[w->len - 1]
    have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (shlLenExpr 1)
        (.int IntTy.i32 wb.length) :=
      evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
    have hsubIdx : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .sub (some IntTy.i32) (shlLenExpr 1)
          (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (wb.length - 1)) :=
      EvE.bin hlenE (EvE.const (.int IntTy.i32 1))
        (bnEvalBin_sub_i32 wb.length 1 hlen31 (by decide) hlenpos)
    have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bb ob) :=
      evBnBaseVar h1 hmS hfS.1.1
    have hidxlt : wb.length - 1 < wb.length := by omega
    have htopLoad : EvE Gen.prog ⟨lc, m, ro⟩
        (shlLoadU32 1
          (.bin .sub (some IntTy.i32) (shlLenExpr 1)
            (.const (.int IntTy.i32 1))))
        (.int IntTy.u32 (wb[wb.length - 1]'hidxlt)) :=
      evBnLimb (ro := ro) (base := .field (.var 1) 0)
        (idxE := .bin .sub (some IntTy.i32) (shlLenExpr 1)
          (.const (.int IntTy.i32 1)))
        hmS hfS hbase hsubIdx hidxlt
    have htopLt : wb[wb.length - 1]'hidxlt < 4294967296 :=
      hfS.1.2.2.1 (wb.length - 1) hidxlt
    have hshiftAmt : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4))
        (.int IntTy.i32 (32 - bits)) :=
      EvE.bin (EvE.const (.int IntTy.i32 32)) (EvE.var h4)
        (bnEvalBin_sub_i32 32 bits (by decide) (by omega) (by omega))
    have hshr : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .shr (some IntTy.u32)
          (shlLoadU32 1
            (.bin .sub (some IntTy.i32) (shlLenExpr 1)
              (.const (.int IntTy.i32 1))))
          (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
        (.int IntTy.u32 (wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits))) :=
      EvE.bin htopLoad hshiftAmt
        (bnEvalBin_shr_u32_by_i32 (wb[wb.length - 1]'hidxlt) (32 - bits)
          htopLt (by omega))
    have hshrLt : wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits) < 4294967296 :=
      shl_top_lt (wb[wb.length - 1]'hidxlt) bits hbits htopLt
    have hshiftRw : shlTopCarry wb bits =
        wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits) :=
      sxl_topCarry_getElem wb bits hne
    have hbeqRaw := EvE.bin hshr (EvE.const (.int IntTy.u32 0))
      (bnEvalBin_eq_u32 (wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits)) 0
        hshrLt (by decide))
    by_cases htc : shlTopCarry wb bits = 0
    · have hdecTc : decide (shlTopCarry wb bits = 0) = true := by simp [htc]
      have hbeqT : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .eq (some IntTy.u32)
            (.bin .shr (some IntTy.u32)
              (shlLoadU32 1
                (.bin .sub (some IntTy.i32) (shlLenExpr 1)
                  (.const (.int IntTy.i32 1))))
              (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
            (.const (.int IntTy.u32 0)))
          (boolVal true) := by
        have hrew : wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits) =
            shlTopCarry wb bits := hshiftRw.symm
        simpa [hrew, hdecTc] using hbeqRaw
      have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cshlTopCheckCond (boolVal true) :=
        EvE.land_true hneT (truthy_boolVal true) hbeqT (truthy_boolVal true)
      -- evaluate blen0 - 1
      have hcast5 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var 5))
          (.int IntTy.i32 blen0) :=
        EvE.cast (EvE.var h5) (evalCast_i32_i32_lt blen0 hblen31)
      have hcast1 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 1) :=
        EvE.cast (EvE.const (.int IntTy.i32 1)) (evalCast_i32_i32_lt 1 (by decide))
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 5))
            (.cast IntTy.i32 (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (blen0 - 1)) :=
        EvE.bin hcast5 hcast1
          (bnEvalBin_sub_i32 blen0 1 hblen31 (by decide) hblenpos)
      have hcastOut : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.i32
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 5))
              (.cast IntTy.i32 (.const (.int IntTy.i32 1)))))
          (.int IntTy.i32 (blen0 - 1)) :=
        EvE.cast hsub (evalCast_i32_i32_lt (blen0 - 1) (by omega))
      let lc' := lc.upd 5 (.int IntTy.i32 (blen0 - 1))
      have hdecr : ExS Gen.prog ⟨lc, m, ro⟩ cshlTopDecrStmt .normal
          ⟨lc', m, ro⟩ := by
        unfold cshlTopDecrStmt lc'
        exact ExS.set hcastOut
      have hite : ExS Gen.prog ⟨lc, m, ro⟩ cshlTopIteStmt .normal
          ⟨lc', m, ro⟩ := by
        unfold cshlTopIteStmt
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hdecr
      exact Or.inl ⟨hb0, htc, lc', hite, by simp [lc', Locals.upd],
        fun j hj => by simp [lc', Locals.upd, hj]⟩
    · have hdecTc : decide (shlTopCarry wb bits = 0) = false := by simp [htc]
      have hbeqF : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .eq (some IntTy.u32)
            (.bin .shr (some IntTy.u32)
              (shlLoadU32 1
                (.bin .sub (some IntTy.i32) (shlLenExpr 1)
                  (.const (.int IntTy.i32 1))))
              (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 4)))
            (.const (.int IntTy.u32 0)))
          (boolVal false) := by
        have hrew : wb[wb.length - 1]'hidxlt / 2 ^ (32 - bits) =
            shlTopCarry wb bits := hshiftRw.symm
        simpa [hrew, hdecTc] using hbeqRaw
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ cshlTopCheckCond (boolVal false) :=
        EvE.land_true hneT (truthy_boolVal true) hbeqF (truthy_boolVal false)
      have hskip : ExS Gen.prog ⟨lc, m, ro⟩ cshlTopIteStmt .normal
          ⟨lc, m, ro⟩ := by
        unfold cshlTopIteStmt
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
      exact Or.inr ⟨Or.inr htc, hskip⟩

theorem sxl_mem_words_of_indexed {l : List Nat}
    (h : ∀ i (hi : i < l.length), l[i] < 4294967296) :
    ∀ w ∈ l, w < 4294967296 := by
  intro w hw
  rcases List.mem_iff_getElem.mp hw with ⟨i, hi, hiw⟩
  rw [← hiw]
  exact h i hi

theorem bnSignCmp_len_gt {x y : List Nat}
    (hcanonx : BnCanon x) (hwx : ∀ w ∈ x, w < 4294967296)
    (hwy : ∀ w ∈ y, w < 4294967296)
    (hlen : y.length < x.length) :
    bnSignCmp (bnVal x) (bnVal y) = 1 := by
  have hxne : x ≠ [] := by
    intro h; subst x; simp at hlen
  have hxval := shl_bnVal_ge_pow_len hcanonx hxne
  have hylt := bnVal_lt_pow_len hwy
  have hpowle : 4294967296 ^ y.length ≤ 2 ^ (32 * (x.length - 1)) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hlt : bnVal y < bnVal x := by
    calc bnVal y < 4294967296 ^ y.length := hylt
      _ ≤ 2 ^ (32 * (x.length - 1)) := hpowle
      _ ≤ bnVal x := hxval
  unfold bnSignCmp
  have hnlt : ¬ bnVal x < bnVal y := by omega
  simp [hnlt, hlt]

theorem bnSignCmp_len_lt {x y : List Nat}
    (hcanony : BnCanon y) (hwx : ∀ w ∈ x, w < 4294967296)
    (hwy : ∀ w ∈ y, w < 4294967296)
    (hlen : x.length < y.length) :
    bnSignCmp (bnVal x) (bnVal y) = 4294967295 := by
  have hyne : y ≠ [] := by
    intro h; subst y; simp at hlen
  have hyval := shl_bnVal_ge_pow_len hcanony hyne
  have hxlt := bnVal_lt_pow_len hwx
  have hpowle : 4294967296 ^ x.length ≤ 2 ^ (32 * (y.length - 1)) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hlt : bnVal x < bnVal y := by
    calc bnVal x < 4294967296 ^ x.length := hxlt
      _ ≤ 2 ^ (32 * (y.length - 1)) := hpowle
      _ ≤ bnVal y := hyval
  unfold bnSignCmp
  simp [hlt]

theorem cshl_len_mismatch_ite_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (ba oa : Nat) (blkA : Block) (wa : List Nat)
    (blen : Nat)
    (h0 : lc 0 = some (.ptr ba oa))
    (h5 : lc 5 = some (.int IntTy.i32 blen))
    (hmA : m ba = some blkA) (hfA : BnFields blkA oa wa)
    (hla31 : wa.length < 2147483648) (hblen31 : blen < 2147483648) :
    (wa.length ≠ blen ∧
      ∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ cshlLenMismatchIte
        (.ret (some (.int IntTy.i32
          (if wa.length > blen then 1 else 4294967295))))
        ⟨lf, m, ro⟩) ∨
    (wa.length = blen ∧
      ExS Gen.prog ⟨lc, m, ro⟩ cshlLenMismatchIte .normal ⟨lc, m, ro⟩) := by
  have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ cshlLenExpr
      (.int IntTy.i32 wa.length) :=
    evBnLenVar (ro := ro) (j := 0) h0 hmA hfA
  have hneRaw := EvE.bin hlenE (EvE.var h5)
    (bnEvalBin_ne_i32_small wa.length blen hla31 hblen31)
  by_cases hneq : wa.length ≠ blen
  · have hdec : decide (wa.length ≠ blen) = true := by simp [hneq]
    have hneT : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ne (some IntTy.i32) cshlLenExpr (.var 5))
        (boolVal true) := by
      simpa [cshlLenExpr, hdec] using hneRaw
    have hgtRaw := EvE.bin hlenE (EvE.var h5)
      (bnEvalBin_gt_i32_small wa.length blen hla31 hblen31)
    have hretEv : EvE Gen.prog ⟨lc, m, ro⟩
        (.cond
          (.bin .gt (some IntTy.i32) cshlLenExpr (.var 5))
          (.const (.int IntTy.i32 1))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.int IntTy.i32 (if wa.length > blen then 1 else 4294967295)) := by
      by_cases hgt : wa.length > blen
      · have hdecg : decide (wa.length > blen) = true := by simp [hgt]
        have hgtT : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .gt (some IntTy.i32) cshlLenExpr (.var 5))
            (boolVal true) := by
          simpa [cshlLenExpr, hdecg] using hgtRaw
        have h := EvE.cond (a := .const (.int IntTy.i32 1))
          (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          hgtT (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
        simpa [hgt] using h
      · have hdecg : decide (wa.length > blen) = false := by simp [hgt]
        have hgtF : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .gt (some IntTy.i32) cshlLenExpr (.var 5))
            (boolVal false) := by
          simpa [cshlLenExpr, hdecg] using hgtRaw
        have hneg : EvE Gen.prog ⟨lc, m, ro⟩
            (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
            (.int IntTy.i32 4294967295) :=
          EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
        have h := EvE.cond (a := .const (.int IntTy.i32 1))
          (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          hgtF (truthy_boolVal false) hneg
        simpa [hgt] using h
    have hret : ExS Gen.prog ⟨lc, m, ro⟩ cshlLenMismatchIte
        (.ret (some (.int IntTy.i32
          (if wa.length > blen then 1 else 4294967295))))
        ⟨lc, m, ro⟩ := by
      unfold cshlLenMismatchIte
      exact ExS.ite (bc := true) hneT (truthy_boolVal true) (ExS.ret hretEv)
    exact Or.inl ⟨hneq, lc, hret⟩
  · have heq : wa.length = blen := by omega
    have hdec : decide (wa.length ≠ blen) = false := by simp [heq]
    have hneF : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .ne (some IntTy.i32) cshlLenExpr (.var 5))
        (boolVal false) := by
      simpa [cshlLenExpr, hdec] using hneRaw
    have hskip : ExS Gen.prog ⟨lc, m, ro⟩ cshlLenMismatchIte .normal
        ⟨lc, m, ro⟩ := by
      unfold cshlLenMismatchIte
      exact ExS.ite (bc := false) hneF (truthy_boolVal false) ExS.skip
    exact Or.inr ⟨heq, hskip⟩

theorem cshl_preamble_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (ba oa bb ob : Nat) (blkA blkB : Block)
    (wa wb : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr ba oa))
    (h1 : lc 1 = some (.ptr bb ob))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hmA : m ba = some blkA) (hfA : BnFields blkA oa wa)
    (hmB : m bb = some blkB) (hfB : BnFields blkB ob wb)
    (hk : k < 2147483648)
    (hkfit : wb.length + k / 32 + 1 < 2147483648) :
    ∃ lc1 lc2 lc3,
      ExS Gen.prog ⟨lc, m, ro⟩ cshlSet3Stmt .normal ⟨lc1, m, ro⟩ ∧
      ExS Gen.prog ⟨lc1, m, ro⟩ cshlSet4Stmt .normal ⟨lc2, m, ro⟩ ∧
      ExS Gen.prog ⟨lc2, m, ro⟩ cshlSet5Stmt .normal ⟨lc3, m, ro⟩ ∧
      lc3 0 = some (.ptr ba oa) ∧
      lc3 1 = some (.ptr bb ob) ∧
      lc3 2 = some (.int IntTy.i32 k) ∧
      lc3 3 = some (.int IntTy.i32 (k / 32)) ∧
      lc3 4 = some (.int IntTy.i32 (k % 32)) ∧
      lc3 5 = some (.int IntTy.i32
        (wb.length + k / 32 + (if k % 32 = 0 then 0 else 1))) := by
  let words := k / 32
  let bits := k % 32
  let blen0 := wb.length + words + (if bits = 0 then 0 else 1)
  have hbits32 : bits < 32 := Nat.mod_lt k (by decide)
  have hwords31 : words < 2147483648 := by
    have hle : words ≤ k := Nat.div_le_self k 32
    omega
  have hdivEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 words) :=
    EvE.bin (EvE.var h2) (EvE.const (.int IntTy.i32 32))
      (bnEvalBin_div_i32 k 32 hk (by decide) (by decide))
  let lc1 := lc.upd 3 (.int IntTy.i32 words)
  have hset3 : ExS Gen.prog ⟨lc, m, ro⟩ cshlSet3Stmt .normal
      ⟨lc1, m, ro⟩ := by
    unfold cshlSet3Stmt lc1
    exact ExS.set hdivEv
  have h2_1 : lc1 2 = some (.int IntTy.i32 k) := by
    simp [lc1, Locals.upd, h2]
  have hmodEv : EvE Gen.prog ⟨lc1, m, ro⟩
      (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 bits) :=
    EvE.bin (EvE.var h2_1) (EvE.const (.int IntTy.i32 32))
      (bnEvalBin_mod_i32 k 32 hk (by decide) (by decide))
  let lc2 := lc1.upd 4 (.int IntTy.i32 bits)
  have hset4 : ExS Gen.prog ⟨lc1, m, ro⟩ cshlSet4Stmt .normal
      ⟨lc2, m, ro⟩ := by
    unfold cshlSet4Stmt lc2
    exact ExS.set hmodEv
  have h1_2 : lc2 1 = some (.ptr bb ob) := by
    simp [lc2, lc1, Locals.upd, h1]
  have h3_2 : lc2 3 = some (.int IntTy.i32 words) := by
    simp [lc2, lc1, Locals.upd]
  have h4_2 : lc2 4 = some (.int IntTy.i32 bits) := by
    simp [lc2, Locals.upd]
  have hlenEv : EvE Gen.prog ⟨lc2, m, ro⟩ (shlLenExpr 1)
      (.int IntTy.i32 wb.length) :=
    evBnLenVar (ro := ro) (j := 1) h1_2 hmB hfB
  have hlen31 : wb.length < 2147483648 := by
    have h := hfB.1.2.1
    simp only [bnCapLimbs] at h
    omega
  have hsum1 : wb.length + words < 2147483648 := by omega
  have hadd1 : EvE Gen.prog ⟨lc2, m, ro⟩
      (.bin .add (some IntTy.i32) (shlLenExpr 1) (.var 3))
      (.int IntTy.i32 (wb.length + words)) :=
    EvE.bin hlenEv (EvE.var h3_2)
      (bnEvalBin_add_i32 wb.length words hlen31 hwords31 hsum1)
  have hneRaw : EvE Gen.prog ⟨lc2, m, ro⟩
      (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
      (boolVal (decide (bits ≠ 0))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc2, m, ro⟩) (i := 4) h4_2)
      (EvE.const (.int IntTy.i32 0))
      (bnEvalBin_ne_i32_small bits 0 (by omega) (by decide))
  have hcondEv : EvE Gen.prog ⟨lc2, m, ro⟩
      (.cond
        (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (.const (.int IntTy.i32 1))
        (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 (if bits = 0 then 0 else 1)) := by
    by_cases hb0 : bits = 0
    · have hdec : decide (bits ≠ 0) = false := by simp [hb0]
      have hneF : EvE Gen.prog ⟨lc2, m, ro⟩
          (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
          (boolVal false) := by
        simpa [hdec] using hneRaw
      have h := EvE.cond (a := .const (.int IntTy.i32 1))
        (b := .const (.int IntTy.i32 0))
        hneF (truthy_boolVal false) (EvE.const (.int IntTy.i32 0))
      simpa [hb0] using h
    · have hdec : decide (bits ≠ 0) = true := by simp [hb0]
      have hneT : EvE Gen.prog ⟨lc2, m, ro⟩
          (.bin .ne (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
          (boolVal true) := by
        simpa [hdec] using hneRaw
      have h := EvE.cond (a := .const (.int IntTy.i32 1))
        (b := .const (.int IntTy.i32 0))
        hneT (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
      simpa [hb0] using h
  have hsum2 : wb.length + words + (if bits = 0 then 0 else 1) < 2147483648 := by
    by_cases hb0 : bits = 0
    · simp [hb0]; omega
    · simp [hb0]; omega
  have hadd2 : EvE Gen.prog ⟨lc2, m, ro⟩ cshlBlenInitExpr
      (.int IntTy.i32 blen0) := by
    unfold cshlBlenInitExpr
    exact EvE.bin hadd1 hcondEv
      (bnEvalBin_add_i32 (wb.length + words) (if bits = 0 then 0 else 1)
        (by omega) (by by_cases hb0 : bits=0 <;> simp [hb0]) hsum2)
  let lc3 := lc2.upd 5 (.int IntTy.i32 blen0)
  have hset5 : ExS Gen.prog ⟨lc2, m, ro⟩ cshlSet5Stmt .normal
      ⟨lc3, m, ro⟩ := by
    unfold cshlSet5Stmt lc3
    exact ExS.set hadd2
  refine ⟨lc1, lc2, lc3, hset3, hset4, hset5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lc3, lc2, lc1, Locals.upd, h0]
  · simp [lc3, lc2, lc1, Locals.upd, h1]
  · simp [lc3, lc2, lc1, Locals.upd, h2]
  · simp [lc3, lc2, lc1, Locals.upd, words]
  · simp [lc3, lc2, lc1, Locals.upd, bits]
  · simp [lc3, Locals.upd, blen0, words, bits]

theorem cmpShlVal_eq_of_wb_ne {wa wb : List Nat} {k : Nat}
    (hcanonA : BnCanon wa) (hwordA : ∀ w ∈ wa, w < 4294967296)
    (hwordB : ∀ w ∈ wb, w < 4294967296)
    (hcanonB : BnCanon wb) (hwbne : wb ≠ [])
    (hneLen : wa.length ≠ (shiftLimbList wb k).length) :
    cmpShlVal (bnVal wa) (bnVal wb) k =
      if wa.length > (shiftLimbList wb k).length then 1 else 4294967295 := by
  unfold cmpShlVal
  rw [← shiftLimbList_val wb k hwordB]
  by_cases hgt : wa.length > (shiftLimbList wb k).length
  · have hsign := bnSignCmp_len_gt hcanonA hwordA
      (shiftLimbList_lt wb k hwordB) (by omega : (shiftLimbList wb k).length < wa.length)
    rw [hsign]
    simp [hgt]
  · have hlt : wa.length < (shiftLimbList wb k).length := by omega
    have hsign := bnSignCmp_len_lt
      (shiftLimbList_canon (ws := wb) k hwordB hwbne hcanonB) hwordA
      (shiftLimbList_lt wb k hwordB) hlt
    rw [hsign]
    simp [hgt]

theorem cshl_loop_value_sign {wa wb y : List Nat} {k : Nat}
    (hwordA : ∀ w ∈ wa, w < 4294967296)
    (hwordB : ∀ w ∈ wb, w < 4294967296)
    (hy : y = shiftLimbList wb k)
    (hlen : wa.length = y.length) :
    cmpLimbsDown wa.reverse y.reverse = cmpShlVal (bnVal wa) (bnVal wb) k := by
  have hwordY : ∀ v ∈ y, v < 4294967296 := by
    intro v hv
    rw [hy] at hv
    exact shiftLimbList_lt wb k hwordB v hv
  have hxr : ∀ v ∈ wa.reverse, v < 4294967296 := by
    intro v hv
    rw [List.mem_reverse] at hv
    exact hwordA v hv
  have hyr : ∀ v ∈ y.reverse, v < 4294967296 := by
    intro v hv
    rw [List.mem_reverse] at hv
    exact hwordY v hv
  have hlenR : (wa.reverse).length = (y.reverse).length := by simp [hlen]
  have h := cmpLimbsDown_reverse_sign wa.reverse y.reverse hxr hyr hlenR
  rw [List.reverse_reverse, List.reverse_reverse] at h
  rw [h]
  unfold cmpShlVal
  have hyval : bnVal y = bnVal wb * 2 ^ k := by
    rw [hy, shiftLimbList_val wb k hwordB]
  rw [hyval]

theorem cshl_after_top_correct
    (lcT : Locals) (m : Mem) (ro : Bool)
    (ba oa bb ob : Nat) (blkA blkB : Block) (wa wb : List Nat)
    (k blen : Nat)
    (h0T : lcT 0 = some (.ptr ba oa))
    (h1T : lcT 1 = some (.ptr bb ob))
    (h3T : lcT 3 = some (.int IntTy.i32 (k / 32)))
    (h4T : lcT 4 = some (.int IntTy.i32 (k % 32)))
    (h5T : lcT 5 = some (.int IntTy.i32 blen))
    (hmA : m ba = some blkA) (hfA : BnFields blkA oa wa)
    (hmB : m bb = some blkB) (hfB : BnFields blkB ob wb)
    (hwbne : wb ≠ [])
    (hbits32 : k % 32 < 32) (hwords31 : k / 32 < 2147483648)
    (hblenEq : cmpShlBlen wb k = blen)
    (hwa31 : wa.length < 2147483648)
    (hblen31 : blen < 2147483648)
    (hcanonA : BnCanon wa) (hwordA : ∀ w ∈ wa, w < 4294967296)
    (hwordB : ∀ w ∈ wb, w < 4294967296) (hcanonB : BnCanon wb) :
    ∃ lf, ExS Gen.prog ⟨lcT, m, ro⟩
      (.seq cshlLenMismatchIte
        (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero))
      (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
      ⟨lf, m, ro⟩ := by
  have hlenShift : (shiftLimbList wb k).length = blen := by
    rw [shiftLimbList_len_mono (ws := wb) (k := k) hwordB hwbne, hblenEq]
  obtain hMisRes := cshl_len_mismatch_ite_correct lcT m ro ba oa blkA wa blen
    h0T h5T hmA hfA hwa31 hblen31
  rcases hMisRes with ⟨hneBl, lfM, hMisRet⟩ | ⟨heqBl, hMisNorm⟩
  · have hneLen : wa.length ≠ (shiftLimbList wb k).length := by omega
    have hsign := cmpShlVal_eq_of_wb_ne hcanonA hwordA hwordB hcanonB hwbne hneLen
    have hifEq : (if wa.length > (shiftLimbList wb k).length then (1 : Nat)
          else 4294967295) =
        (if wa.length > blen then (1 : Nat) else 4294967295) := by
      rw [hlenShift]
    have hsign' : cmpShlVal (bnVal wa) (bnVal wb) k =
        (if wa.length > blen then (1 : Nat) else 4294967295) :=
      hsign.trans hifEq
    have hEx : ExS Gen.prog ⟨lcT, m, ro⟩
        (.seq cshlLenMismatchIte
          (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero))
        (.ret (some (.int IntTy.i32
          (if wa.length > blen then 1 else 4294967295))))
        ⟨lfM, m, ro⟩ := ExS.seq_ret hMisRet
    refine ⟨lfM, ?_⟩
    simpa [hsign'] using hEx
  · have hwa_len : wa.length = blen := heqBl
    let y := shiftLimbList wb k
    have hylen : y.length = blen := hlenShift
    have hlenY : wa.length = y.length := by omega
    have harg : 32 * (k / 32) + k % 32 = k := Nat.div_add_mod k 32
    have hyLoop : y = shiftLimbList wb (32 * (k / 32) + k % 32) := by
      unfold y
      rw [harg]
    have hblenpos : 1 ≤ blen := by
      have := cmpShlBlen_ge_one (ws := wb) (k := k) hwbne
      omega
    have hsubI : EvE Gen.prog ⟨lcT, m, ro⟩
        (.bin .sub (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (blen - 1)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcT, m, ro⟩) (i := 5) h5T)
        (EvE.const (.int IntTy.i32 1))
        (bnEvalBin_sub_i32 blen 1 hblen31 (by decide) hblenpos)
    let lc6 := lcT.upd 6 (.int IntTy.i32 (blen - 1))
    have hSetI : ExS Gen.prog ⟨lcT, m, ro⟩ cshlSetIStmt .normal
        ⟨lc6, m, ro⟩ := by
      unfold cshlSetIStmt lc6
      exact ExS.set hsubI
    have h0_6 : lc6 0 = some (.ptr ba oa) := by simp [lc6, Locals.upd, h0T]
    have h1_6 : lc6 1 = some (.ptr bb ob) := by simp [lc6, Locals.upd, h1T]
    have h3_6 : lc6 3 = some (.int IntTy.i32 (k / 32)) := by
      simp [lc6, Locals.upd, h3T]
    have h4_6 : lc6 4 = some (.int IntTy.i32 (k % 32)) := by
      simp [lc6, Locals.upd, h4T]
    have h6_6 : lc6 6 = some (.int IntTy.i32 (blen - 1)) := by
      simp [lc6, Locals.upd]
    have hsubsucc : (blen - 1) + 1 = blen := by omega
    have htakeA : wa.take ((blen - 1) + 1) = wa := by
      rw [hsubsucc, ← hwa_len]
      exact List.take_length
    have htakeY : y.take ((blen - 1) + 1) = y := by
      rw [hsubsucc, ← hylen]
      exact List.take_length
    have hcmpInv : cmpLimbsDown wa.reverse y.reverse =
        cmpLimbsDown (wa.take ((blen - 1) + 1)).reverse
          (y.take ((blen - 1) + 1)).reverse := by
      rw [htakeA, htakeY]
    have hiLoop : blen - 1 < wa.length := by omega
    have h31Loop : blen - 1 < 2147483648 := by omega
    obtain hloopRes := cshl_loop_correct ro m ba oa bb ob blkA blkB wa wb y
      (k / 32) (k % 32) hmA hmB hfA hfB hwbne hyLoop hlenY hbits32 hwords31
      (blen - 1) lc6 hiLoop h31Loop h0_6 h1_6 h3_6 h4_6 h6_6 hcmpInv
    have hsignRaw := cshl_loop_value_sign (wa := wa) (wb := wb) (y := y)
      (k := 32 * (k / 32) + k % 32) hwordA hwordB hyLoop hlenY
    have hsignLoop : cmpLimbsDown wa.reverse y.reverse =
        cmpShlVal (bnVal wa) (bnVal wb) k := by
      rw [hsignRaw, harg]
    rcases hloopRes with hret | hnorm
    · obtain ⟨lf, hLoopRet⟩ := hret
      have hLoopRet' : ExS Gen.prog ⟨lc6, m, ro⟩
          Gen.tg3json__bn_cmp_shl_loop0
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ := by
        simpa [hsignLoop] using hLoopRet
      have hSetILoopRet : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hSetI hLoopRet'
      have hLoopStmtRet : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero)
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq_ret hSetILoopRet
      have hAll : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq cshlLenMismatchIte
            (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero))
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hMisNorm hLoopStmtRet
      exact ⟨lf, hAll⟩
    · obtain ⟨lf, hLoopNorm, hzero⟩ := hnorm
      have hcmp0 : cmpShlVal (bnVal wa) (bnVal wb) k = 0 := by
        rw [← hsignLoop]
        exact hzero
      have hRet0 : ExS Gen.prog ⟨lf, m, ro⟩ cshlRetZero
          (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ := by
        unfold cshlRetZero
        exact ExS.ret (EvE.const (.int IntTy.i32 0))
      have hSetILoopNorm : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) .normal
          ⟨lf, m, ro⟩ :=
        ExS.seq hSetI hLoopNorm
      have hLoopStmt0 : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero)
          (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ :=
        ExS.seq hSetILoopNorm hRet0
      have hLoopStmtRet : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero)
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ := by
        simpa [hcmp0] using hLoopStmt0
      have hAll : ExS Gen.prog ⟨lcT, m, ro⟩
          (.seq cshlLenMismatchIte
            (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0) cshlRetZero))
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hMisNorm hLoopStmtRet
      exact ⟨lf, hAll⟩

def cshlTailStmt : Stmt :=
  .seq cshlBEmptyIte
    (.seq cshlTopIteStmt
      (.seq cshlLenMismatchIte
        (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
          cshlRetZero)))

theorem tg3json__bn_cmp_shl_correct_general
    (lc : Locals) (m : Mem) (ro : Bool)
    (ba oa bb ob : Nat) (wa wb : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr ba oa))
    (h1 : lc 1 = some (.ptr bb ob))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hA : BnAt m ba oa wa) (hB : BnAt m bb ob wb)
    (hk : k < 2147483648)
    (hkfit : wb.length + k / 32 + 1 < 2147483648) :
    ∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl.body
      (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
      ⟨lf, m, ro⟩ := by
  rcases hA with ⟨blkA, hmA, hfA, hcanA⟩
  rcases hB with ⟨blkB, hmB, hfB, hcanB⟩
  have hwordA : ∀ w ∈ wa, w < 4294967296 :=
    sxl_mem_words_of_indexed hfA.1.2.2.1
  have hwordB : ∀ w ∈ wb, w < 4294967296 :=
    sxl_mem_words_of_indexed hfB.1.2.2.1
  have hwa31 : wa.length < 2147483648 := by
    have h := hfA.1.2.1; simp only [bnCapLimbs] at h; omega
  have hwb31 : wb.length < 2147483648 := by
    have h := hfB.1.2.1; simp only [bnCapLimbs] at h; omega
  have hbits32 : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hwords31 : k / 32 < 2147483648 := by
    have h := Nat.div_le_self k 32; omega
  let blen0 := wb.length + k / 32 + (if k % 32 = 0 then 0 else 1)
  have hblen31 : blen0 < 2147483648 := by
    by_cases hb0 : k % 32 = 0
    · simp [blen0, hb0]; omega
    · simp [blen0, hb0]; omega
  obtain ⟨lc1, lc2, lc3, hset3, hset4, hset5, h0_3, h1_3, h2_3, h3_3,
      h4_3, h5_3⟩ :=
    cshl_preamble_correct lc m ro ba oa bb ob blkA blkB wa wb k
      h0 h1 h2 hmA hfA hmB hfB hk hkfit
  have h5_3b : lc3 5 = some (.int IntTy.i32 blen0) := by
    simpa [blen0] using h5_3
  have hlenB3 : EvE Gen.prog ⟨lc3, m, ro⟩ (shlLenExpr 1)
      (.int IntTy.i32 wb.length) :=
    evBnLenVar (ro := ro) (j := 1) h1_3 hmB hfB
  have hEqRawB0 : EvE Gen.prog ⟨lc3, m, ro⟩
      (.bin .eq (some IntTy.i32) (shlLenExpr 1)
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (wb.length = 0))) :=
    EvE.bin hlenB3 (EvE.const (.int IntTy.i32 0))
      (sxl_evalBin_eq_i32_small wb.length 0 hwb31 (by decide))
  have hEqRawB : EvE Gen.prog ⟨lc3, m, ro⟩
      (.bin .eq (some IntTy.i32) (shlLenExpr 1)
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (wb = []))) := by
    have heq : decide (wb.length = 0) = decide (wb = []) :=
      decide_eq_decide.mpr List.length_eq_zero_iff
    simpa [heq] using hEqRawB0
  by_cases hwb0 : wb.length = 0
  · have hwbnil : wb = [] := List.length_eq_zero_iff.mp hwb0
    have hdecB : decide (wb = []) = true := by simp [hwbnil]
    have hcondT : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .eq (some IntTy.i32) (shlLenExpr 1)
          (.const (.int IntTy.i32 0))) (boolVal true) := by
      simpa [hdecB] using hEqRawB
    have hlenA3 : EvE Gen.prog ⟨lc3, m, ro⟩ (shlLenExpr 0)
        (.int IntTy.i32 wa.length) :=
      evBnLenVar (ro := ro) (j := 0) h0_3 hmA hfA
    have hEqRawA : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .eq (some IntTy.i32) (shlLenExpr 0)
          (.const (.int IntTy.i32 0)))
        (boolVal (decide (wa.length = 0))) :=
      EvE.bin hlenA3 (EvE.const (.int IntTy.i32 0))
        (sxl_evalBin_eq_i32_small wa.length 0 hwa31 (by decide))
    have hretEv : EvE Gen.prog ⟨lc3, m, ro⟩
        (.cond
          (.bin .eq (some IntTy.i32) (shlLenExpr 0)
            (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 0))
          (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (if wa.length = 0 then 0 else 1)) := by
      by_cases hwa0 : wa.length = 0
      · have hwanil : wa = [] := List.length_eq_zero_iff.mp hwa0
        have hdecA : decide (wa = []) = true := by simp [hwanil]
        have hcondA : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .eq (some IntTy.i32) (shlLenExpr 0)
              (.const (.int IntTy.i32 0))) (boolVal true) := by
          simpa [hdecA] using hEqRawA
        have h := EvE.cond (a := .const (.int IntTy.i32 0))
          (b := .const (.int IntTy.i32 1))
          hcondA (truthy_boolVal true) (EvE.const (.int IntTy.i32 0))
        simpa [hwa0] using h
      · have hwane : wa ≠ [] := by intro h; exact hwa0 (by simp [h])
        have hdecA : decide (wa = []) = false := by simp [hwane]
        have hcondA : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .eq (some IntTy.i32) (shlLenExpr 0)
              (.const (.int IntTy.i32 0))) (boolVal false) := by
          simpa [hdecA] using hEqRawA
        have h := EvE.cond (a := .const (.int IntTy.i32 0))
          (b := .const (.int IntTy.i32 1))
          hcondA (truthy_boolVal false) (EvE.const (.int IntTy.i32 1))
        simpa [hwa0] using h
    have hBRet : ExS Gen.prog ⟨lc3, m, ro⟩ cshlBEmptyIte
        (.ret (some (.int IntTy.i32 (if wa.length = 0 then 0 else 1))))
        ⟨lc3, m, ro⟩ := by
      unfold cshlBEmptyIte
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true) (ExS.ret hretEv)
    have htail : ExS Gen.prog ⟨lc3, m, ro⟩ cshlTailStmt
        (.ret (some (.int IntTy.i32 (if wa.length = 0 then 0 else 1))))
        ⟨lc3, m, ro⟩ := ExS.seq_ret hBRet
    have hbody := exs_cshl_body_ret lc lc1 lc2 lc3 m ro lc3
      (.int IntTy.i32 (if wa.length = 0 then 0 else 1))
      hset3 hset4 hset5 htail
    have hsign : cmpShlVal (bnVal wa) (bnVal wb) k =
        (if wa.length = 0 then (0 : Nat) else 1) := by
      by_cases hwa0 : wa.length = 0
      · have hwanil : wa = [] := List.length_eq_zero_iff.mp hwa0
        simp [cmpShlVal, bnSignCmp, bnVal, hwbnil, hwanil, hwa0]
      · have hwane : wa ≠ [] := by
          intro h; exact hwa0 (by simp [h])
        have hge := shl_bnVal_ge_pow_len hcanA hwane
        have hpowpos : 0 < 2 ^ (32 * (wa.length - 1)) := Nat.pow_pos (by decide)
        have hpos : 0 < bnVal wa := by omega
        have hsign1 : cmpShlVal (bnVal wa) (bnVal wb) k = 1 := by
          unfold cmpShlVal bnSignCmp
          rw [hwbnil]
          simp [bnVal, show ¬ bnVal wa < 0 by omega, hpos]
        rw [hsign1]
        simp [hwa0]
    refine ⟨lc3, ?_⟩
    rw [cshl_body_eq]
    simpa [hsign] using hbody
  · have hwbne : wb ≠ [] := by
      intro h; exact hwb0 (by simp [h])
    have hblenpos : 1 ≤ blen0 := by
      have hpos := sxl_length_pos hwbne
      unfold blen0
      by_cases hb0 : k % 32 = 0 <;> simp [hb0] <;> omega
    have hdecB : decide (wb = []) = false := by simp [hwbne]
    have hcondF : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .eq (some IntTy.i32) (shlLenExpr 1)
          (.const (.int IntTy.i32 0))) (boolVal false) := by
      simpa [hdecB] using hEqRawB
    have hBEmptyNorm : ExS Gen.prog ⟨lc3, m, ro⟩ cshlBEmptyIte .normal
        ⟨lc3, m, ro⟩ := by
      unfold cshlBEmptyIte
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    obtain htopRes := cshl_top_ite_correct lc3 m ro bb ob blkB wb
      (k % 32) blen0 h1_3 h4_3 h5_3b hmB hfB hwbne hbits32 hblen31 hblenpos
    rcases htopRes with ⟨hb0ne, htc0, lc4, hTopExs, h5_4, hOther4⟩ |
        ⟨hcondFalseTop, hTopNorm⟩
    · have h0_4 : lc4 0 = some (.ptr ba oa) := by
        have h := hOther4 0 (by decide); rw [h, h0_3]
      have h1_4 : lc4 1 = some (.ptr bb ob) := by
        have h := hOther4 1 (by decide); rw [h, h1_3]
      have h3_4 : lc4 3 = some (.int IntTy.i32 (k / 32)) := by
        have h := hOther4 3 (by decide); rw [h, h3_3]
      have h4_4 : lc4 4 = some (.int IntTy.i32 (k % 32)) := by
        have h := hOther4 4 (by decide); rw [h, h4_3]
      have hblenEq4 : cmpShlBlen wb k = blen0 - 1 := by
        unfold cmpShlBlen
        dsimp only
        rw [if_pos ⟨hb0ne, htc0⟩]
      have hblen31_4 : blen0 - 1 < 2147483648 := by omega
      obtain ⟨lf, hAfter⟩ := cshl_after_top_correct lc4 m ro ba oa bb ob
        blkA blkB wa wb k (blen0 - 1) h0_4 h1_4 h3_4 h4_4 h5_4
        hmA hfA hmB hfB hwbne hbits32 hwords31 hblenEq4 hwa31 hblen31_4
        hcanA hwordA hwordB hcanB
      have hTopTail : ExS Gen.prog ⟨lc3, m, ro⟩
          (.seq cshlTopIteStmt
            (.seq cshlLenMismatchIte
              (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
                cshlRetZero)))
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hTopExs hAfter
      have hTail : ExS Gen.prog ⟨lc3, m, ro⟩ cshlTailStmt
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hBEmptyNorm hTopTail
      have hbody := exs_cshl_body_ret lc lc1 lc2 lc3 m ro lf
        (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))
        hset3 hset4 hset5 hTail
      refine ⟨lf, ?_⟩
      rw [cshl_body_eq]
      exact hbody
    · have hblenEq0 : cmpShlBlen wb k = blen0 := by
        unfold cmpShlBlen
        dsimp only
        rcases hcondFalseTop with hb0 | htcne
        · have hcondF' : ¬ (k % 32 ≠ 0 ∧ shlTopCarry wb (k % 32) = 0) := by
            intro h; exact h.1 hb0
          rw [if_neg hcondF']
        · have hcondF' : ¬ (k % 32 ≠ 0 ∧ shlTopCarry wb (k % 32) = 0) := by
            intro h; exact htcne h.2
          rw [if_neg hcondF']
      obtain ⟨lf, hAfter⟩ := cshl_after_top_correct lc3 m ro ba oa bb ob
        blkA blkB wa wb k blen0 h0_3 h1_3 h3_3 h4_3 h5_3b
        hmA hfA hmB hfB hwbne hbits32 hwords31 hblenEq0 hwa31 hblen31
        hcanA hwordA hwordB hcanB
      have hTopTail : ExS Gen.prog ⟨lc3, m, ro⟩
          (.seq cshlTopIteStmt
            (.seq cshlLenMismatchIte
              (.seq (.seq cshlSetIStmt Gen.tg3json__bn_cmp_shl_loop0)
                cshlRetZero)))
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hTopNorm hAfter
      have hTail : ExS Gen.prog ⟨lc3, m, ro⟩ cshlTailStmt
          (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))))
          ⟨lf, m, ro⟩ :=
        ExS.seq hBEmptyNorm hTopTail
      have hbody := exs_cshl_body_ret lc lc1 lc2 lc3 m ro lf
        (.int IntTy.i32 (cmpShlVal (bnVal wa) (bnVal wb) k))
        hset3 hset4 hset5 hTail
      refine ⟨lf, ?_⟩
      rw [cshl_body_eq]
      exact hbody

/-! ## Pure subtraction-with-borrow model for `sub_shl` -/

theorem sx_i64_wrap_nat (n : Nat) (hn : n < 9223372036854775808) :
    IntTy.i64.wrap (n : Int) = n := by
  rw [sx_wrap_i64_small (n : Int) (by omega) (by omega)]
  exact Int.toNat_natCast n

theorem sx_evalCast_i64_i32_wrap (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i64 (.int IntTy.i32 v) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap (v : Int))) := by
  have h := sx_evalCast_i64_i32 v hv
  have hw := sx_i64_wrap_nat v (by omega)
  simpa [hw] using h

theorem sx_evalCast_i64_u32_wrap (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.i64 (.int IntTy.u32 v) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap (v : Int))) := by
  have hw := sx_i64_wrap_nat v (by omega)
  have hmod : v % IntTy.i64.modulus = v := by
    simp only [IntTy.i64, IntTy.modulus, IntTy.width]
    exact Nat.mod_eq_of_lt (by omega)
  simp [evalCast, IntTy.u32, IntTy.i64, IntTy.modulus, hmod, hw]

theorem sx_evalCast_i64_i64_small_wrap (v : Nat)
    (hv : v < 9223372036854775808) :
    evalCast IntTy.i64 (.int IntTy.i64 v) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap (v : Int))) := by
  have h := sx_evalCast_i64_i64_small v hv
  have hw := sx_i64_wrap_nat v hv
  simpa [hw] using h

theorem sx_evalBin_lt_i64_wrap_zero_wrap {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalBin .lt (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap z))
        (.int IntTy.i64 (IntTy.i64.wrap (0 : Int)))
      = .ok (boolVal (decide (z < 0))) := by
  have h := sx_evalBin_lt_i64_wrap_zero hz
  have hw : IntTy.i64.wrap (0 : Int) = 0 := sx_i64_wrap_nat 0 (by decide)
  simpa [hw] using h

theorem sx_evalBin_shl_i64_wrap_one_32 :
    evalBin .shl (some IntTy.i64)
        (.int IntTy.i64 (IntTy.i64.wrap (1 : Int)))
        (.int IntTy.i32 32)
      = .ok (.int IntTy.i64 4294967296) := by
  have h := sx_evalBin_shl_i64_one_32
  have hw : IntTy.i64.wrap (1 : Int) = 1 := sx_i64_wrap_nat 1 (by decide)
  simpa [hw] using h

def subLimb (a v borrow : Nat) : Nat :=
  if a < v + borrow then a + 4294967296 - v - borrow else a - v - borrow

def subBorrow (a v borrow : Nat) : Nat :=
  if a < v + borrow then 1 else 0

theorem sub_step_spec (a v borrow : Nat)
    (ha : a < 4294967296) (hv : v < 4294967296) (hb : borrow ≤ 1) :
    subLimb a v borrow < 4294967296 ∧
    subBorrow a v borrow ≤ 1 ∧
    subLimb a v borrow + v + borrow =
      a + subBorrow a v borrow * 4294967296 := by
  unfold subLimb subBorrow
  by_cases h : a < v + borrow
  · simp only [if_pos h]
    refine ⟨by omega, by omega, ?_⟩
    omega
  · simp only [if_neg h]
    refine ⟨by omega, by omega, ?_⟩
    omega

def subBorrowAt (wa y : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => subBorrow (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)

def subRaw (wa y : List Nat) : Nat → List Nat
  | 0 => []
  | i + 1 =>
      subRaw wa y i ++
        [subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)]

theorem subBorrowAt_le_one (wa y : List Nat) :
    ∀ i, subBorrowAt wa y i ≤ 1 := by
  intro i
  induction i with
  | zero => simp [subBorrowAt]
  | succ i ih =>
    simp only [subBorrowAt]
    unfold subBorrow
    by_cases h : wa.getD i 0 < y.getD i 0 + subBorrowAt wa y i
    · simp only [if_pos h]; omega
    · simp only [if_neg h]; omega

theorem subRaw_length (wa y : List Nat) :
    ∀ i, (subRaw wa y i).length = i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [subRaw, ih]

theorem getD_lt_of_words {l : List Nat}
    (hl : ∀ w ∈ l, w < 4294967296) (i : Nat) :
    l.getD i 0 < 4294967296 := by
  by_cases hi : i < l.length
  · rw [sx_getD_eq_getElem hi]
    exact hl l[i] (List.getElem_mem hi)
  · have hge : l.length ≤ i := by omega
    rw [sx_getD_eq_zero_of_ge hge]
    decide

theorem bnVal_take_succ_getD (y : List Nat) (i : Nat) :
    bnVal (y.take (i + 1)) =
      bnVal (y.take i) + 4294967296 ^ i * y.getD i 0 := by
  by_cases hi : i < y.length
  · rw [List.take_succ_eq_append_getElem hi]
    have hgd : y.getD i 0 = y[i] := sx_getD_eq_getElem hi
    rw [hgd, bnVal_single]
    have htake : (y.take i).length = i := by
      rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt hi)
    rw [htake]
  · have hge : y.length ≤ i := by omega
    have htake1 : y.take i = y := List.take_of_length_le hge
    have htake2 : y.take (i + 1) = y := List.take_of_length_le (by omega)
    have hgd : y.getD i 0 = 0 := sx_getD_eq_zero_of_ge hge
    rw [htake1, htake2, hgd, Nat.mul_zero, Nat.add_zero]

theorem subRaw_val_invariant (wa y : List Nat)
    (hwa : ∀ w ∈ wa, w < 4294967296)
    (hy : ∀ w ∈ y, w < 4294967296) :
    ∀ i, i ≤ wa.length →
      bnVal (subRaw wa y i) + bnVal (y.take i) =
        bnVal (wa.take i) + subBorrowAt wa y i * 4294967296 ^ i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [subRaw, subBorrowAt, bnVal]
  | succ i ih =>
    intro hile
    have hi : i < wa.length := by omega
    have ih' := ih (by omega)
    have ha : wa.getD i 0 < 4294967296 := getD_lt_of_words hwa i
    have hv : y.getD i 0 < 4294967296 := getD_lt_of_words hy i
    have hb : subBorrowAt wa y i ≤ 1 := subBorrowAt_le_one wa y i
    obtain ⟨hdlt, hble, hstep⟩ := sub_step_spec (wa.getD i 0) (y.getD i 0)
      (subBorrowAt wa y i) ha hv hb
    have hraw : bnVal (subRaw wa y (i + 1)) =
        bnVal (subRaw wa y i) +
          4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) := by
      rw [show subRaw wa y (i + 1) = subRaw wa y i ++
        [subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)] from rfl]
      rw [bnVal_single, subRaw_length]
    have hytake := bnVal_take_succ_getD y i
    have hwatake := bnVal_take_succ_getD wa i
    have hborrowRw : subBorrowAt wa y (i + 1) =
        subBorrow (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) := rfl
    rw [hraw, hytake, hwatake, hborrowRw]
    have hpow : 4294967296 ^ (i + 1) = 4294967296 * 4294967296 ^ i := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow]
    have hmul := congrArg (fun z => 4294967296 ^ i * z) hstep
    have hmul_eq :
        4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
          4294967296 ^ i * y.getD i 0 +
          4294967296 ^ i * subBorrowAt wa y i =
        4294967296 ^ i * wa.getD i 0 +
          (4294967296 ^ i * subBorrow (wa.getD i 0) (y.getD i 0)
            (subBorrowAt wa y i)) * 4294967296 := by
      calc
        4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
            4294967296 ^ i * y.getD i 0 +
            4294967296 ^ i * subBorrowAt wa y i
          = 4294967296 ^ i *
              (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
                y.getD i 0 + subBorrowAt wa y i) := by
              rw [Nat.mul_add, Nat.mul_add]
        _ = 4294967296 ^ i *
              (wa.getD i 0 +
                subBorrow (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) *
                  4294967296) := hmul
        _ = 4294967296 ^ i * wa.getD i 0 +
              4294967296 ^ i * subBorrow (wa.getD i 0) (y.getD i 0)
                (subBorrowAt wa y i) * 4294967296 := by
              rw [Nat.mul_add, Nat.mul_assoc]
    have ihc : bnVal (subRaw wa y i) + bnVal (y.take i) =
        bnVal (wa.take i) + 4294967296 ^ i * subBorrowAt wa y i := by
      rw [ih', Nat.mul_comm]
    have hpow' : subBorrow (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) *
          (4294967296 * 4294967296 ^ i) =
        (4294967296 ^ i * subBorrow (wa.getD i 0) (y.getD i 0)
          (subBorrowAt wa y i)) * 4294967296 := by ac_rfl
    rw [hpow']
    calc
      (bnVal (subRaw wa y i) +
          4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)) +
        (bnVal (y.take i) + 4294967296 ^ i * y.getD i 0)
        = (bnVal (subRaw wa y i) + bnVal (y.take i)) +
            (4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
              4294967296 ^ i * y.getD i 0) := by ac_rfl
      _ = (bnVal (wa.take i) +
            4294967296 ^ i * subBorrowAt wa y i) +
            (4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
              4294967296 ^ i * y.getD i 0) := by rw [ihc]
      _ = bnVal (wa.take i) +
            (4294967296 ^ i * subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) +
              4294967296 ^ i * y.getD i 0 +
              4294967296 ^ i * subBorrowAt wa y i) := by ac_rfl
      _ = bnVal (wa.take i) +
            (4294967296 ^ i * wa.getD i 0 +
              (4294967296 ^ i * subBorrow (wa.getD i 0) (y.getD i 0)
                (subBorrowAt wa y i)) * 4294967296) := by rw [hmul_eq]
      _ = (bnVal (wa.take i) + 4294967296 ^ i * wa.getD i 0) +
            (4294967296 ^ i * subBorrow (wa.getD i 0) (y.getD i 0)
              (subBorrowAt wa y i)) * 4294967296 := by ac_rfl

theorem bnVal_take_eq_of_lt_pow (y : List Nat) (n : Nat)
    (hlt : bnVal y < 4294967296 ^ n) :
    bnVal (y.take n) = bnVal y := by
  by_cases hle : y.length ≤ n
  · rw [List.take_of_length_le hle]
  · have hgt : n < y.length := by omega
    have hsplit := List.take_append_drop n y
    have hlen : (y.take n).length = n := by
      rw [List.length_take]
      omega
    have hyval : bnVal y = bnVal (y.take n) +
        4294967296 ^ (y.take n).length * bnVal (y.drop n) := by
      simpa [hsplit] using bnVal_append (y.take n) (y.drop n)
    have hdrop0 : bnVal (y.drop n) = 0 := by
      by_cases hzero : bnVal (y.drop n) = 0
      · exact hzero
      · exfalso
        have hpos : 0 < bnVal (y.drop n) := Nat.pos_of_ne_zero hzero
        have hge : 4294967296 ^ n ≤ bnVal y := by
          rw [hyval, hlen]
          have hmul : 4294967296 ^ n ≤ 4294967296 ^ n * bnVal (y.drop n) := by
            have h1 := Nat.mul_le_mul_left (4294967296 ^ n) (Nat.succ_le_of_lt hpos)
            simpa [Nat.mul_one] using h1
          exact Nat.le_trans hmul (Nat.le_add_left _ _)
        omega
    rw [hyval, hlen, hdrop0]
    simp

theorem subRaw_succ_eq (wa y : List Nat) (i : Nat) :
    subRaw wa y (i + 1) = subRaw wa y i ++
      [subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)] := rfl

theorem subRaw_update_eq (wa y : List Nat) (i : Nat)
    (hi : i < wa.length) :
    (subRaw wa y i ++ wa.drop i).set i
        (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)) =
      subRaw wa y (i + 1) ++ wa.drop (i + 1) := by
  have hpref : (subRaw wa y i).length = i := subRaw_length wa y i
  have hdrop := List.drop_eq_getElem_cons (l := wa) hi
  calc
    (subRaw wa y i ++ wa.drop i).set i
        (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i))
      = subRaw wa y i ++ (wa.drop i).set (i - (subRaw wa y i).length)
          (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)) :=
          List.set_append_right i _ (by omega)
    _ = subRaw wa y i ++ (wa.drop i).set 0
          (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)) := by
          rw [hpref, Nat.sub_self]
    _ = subRaw wa y i ++
          (subLimb (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) ::
            wa.drop (i + 1)) := by
          rw [hdrop, List.set_cons_zero]
    _ = subRaw wa y (i + 1) ++ wa.drop (i + 1) := by
          rw [subRaw_succ_eq]
          simp

theorem subRaw_words (wa y : List Nat)
    (hwa : ∀ w ∈ wa, w < 4294967296)
    (hy : ∀ w ∈ y, w < 4294967296) :
    ∀ i, ∀ w ∈ subRaw wa y i, w < 4294967296 := by
  intro i
  induction i with
  | zero =>
    intro w hw
    simp [subRaw] at hw
  | succ i ih =>
    intro w hw
    rw [subRaw_succ_eq] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ih w hw
    · rcases List.mem_singleton.mp hw with rfl
      exact (sub_step_spec (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i)
        (getD_lt_of_words hwa i) (getD_lt_of_words hy i)
        (subBorrowAt_le_one wa y i)).1

theorem subRaw_final (wa y : List Nat)
    (hwa : ∀ w ∈ wa, w < 4294967296)
    (hy : ∀ w ∈ y, w < 4294967296)
    (hge : bnVal y ≤ bnVal wa)
    (hprefix : bnVal (y.take wa.length) = bnVal y) :
    subBorrowAt wa y wa.length = 0 ∧
    bnVal (subRaw wa y wa.length) = bnVal wa - bnVal y := by
  let n := wa.length
  have hinv := subRaw_val_invariant wa y hwa hy n (by unfold n; exact Nat.le_refl _)
  rw [List.take_length] at hinv
  rw [show y.take n = y.take wa.length from rfl, hprefix] at hinv
  have hrawlt : bnVal (subRaw wa y n) < 4294967296 ^ n := by
    have hw := subRaw_words wa y hwa hy n
    have hlt := bnVal_lt_pow_len hw
    rw [subRaw_length] at hlt
    exact hlt
  have hbor01 : subBorrowAt wa y n = 0 ∨ subBorrowAt wa y n = 1 := by
    have := subBorrowAt_le_one wa y n
    omega
  rcases hbor01 with hb0 | hb1
  · refine ⟨by simpa [n] using hb0, ?_⟩
    rw [hb0, Nat.zero_mul, Nat.add_zero] at hinv
    have hgoal : bnVal (subRaw wa y n) = bnVal wa - bnVal y := by omega
    simpa [n] using hgoal
  · exfalso
    rw [hb1, Nat.one_mul] at hinv
    omega

theorem ssub_cast_val_neg (a v borrow : Nat)
    (ha : a < 4294967296) (hv : v < 4294967296) (hb : borrow ≤ 1)
    (hneg : (a : Int) - (v : Int) - (borrow : Int) < 0) :
    (((a : Int) - (v : Int) - (borrow : Int) + 4294967296).toNat) =
      subLimb a v borrow := by
  unfold subLimb
  have hposcond : a < v + borrow := by omega
  rw [if_pos hposcond]
  have hz0 : 0 ≤ (a : Int) - (v : Int) - (borrow : Int) + 4294967296 := by omega
  have hzlt : (a : Int) - (v : Int) - (borrow : Int) + 4294967296 < 4294967296 := by omega
  have hcast : ((((a : Int) - (v : Int) - (borrow : Int) + 4294967296).toNat : Nat) : Int) =
      (a : Int) - (v : Int) - (borrow : Int) + 4294967296 := Int.toNat_of_nonneg hz0
  omega

theorem ssub_cast_val_nonneg (a v borrow : Nat)
    (ha : a < 4294967296) (hv : v < 4294967296) (hb : borrow ≤ 1)
    (hnneg : ¬ ((a : Int) - (v : Int) - (borrow : Int) < 0)) :
    (((a : Int) - (v : Int) - (borrow : Int)).toNat) =
      subLimb a v borrow := by
  unfold subLimb
  have hnot : ¬ a < v + borrow := by omega
  rw [if_neg hnot]
  have hz0 : 0 ≤ (a : Int) - (v : Int) - (borrow : Int) := by omega
  have hcast : ((((a : Int) - (v : Int) - (borrow : Int)).toNat : Nat) : Int) =
      (a : Int) - (v : Int) - (borrow : Int) := Int.toNat_of_nonneg hz0
  omega

theorem ssub_eval_cur_store_correct
    (lc : Locals) (m : Mem)
    (ba oa : Nat) (blkA : Block) (curList : List Nat)
    (i a v borrow : Nat)
    (h0 : lc 0 = some (.ptr ba oa))
    (h7 : lc 7 = some (.int IntTy.i32 i))
    (h9 : lc 9 = some (.int IntTy.u32 v))
    (h6 : lc 6 = some (.int IntTy.i64 (IntTy.i64.wrap (borrow : Int))))
    (hmA : m ba = some blkA)
    (hfA : BnFields blkA oa curList)
    (hi : i < curList.length)
    (hcur : curList[i] = a)
    (ha : a < 4294967296) (hv : v < 4294967296) (hb : borrow ≤ 1)
    (hi31 : i < 2147483648) :
    ∃ lc' m' blkA',
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA))
        .normal ⟨lc', m', false⟩ ∧
      lc' 6 = some (.int IntTy.i64
        (IntTy.i64.wrap (subBorrow a v borrow : Int))) ∧
      (∀ j, j ≠ 6 → j ≠ 10 → lc' j = lc j) ∧
      m' ba = some blkA' ∧
      BnFields blkA' oa (curList.set i (subLimb a v borrow)) ∧
      MemFrame m m' ba oa := by
  have hbase : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr ba oa) :=
    evBnBaseVar h0 hmA hfA.1.1
  have hloadARaw : EvE Gen.prog ⟨lc, m, false⟩ (shlLoadU32 0 (.var 7))
      (.int IntTy.u32 curList[i]) :=
    evBnLimb (ro := false) (base := .field (.var 0) 0) (idxE := .var 7)
      hmA hfA hbase (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (i := 7) h7) hi
  have hloadA : EvE Gen.prog ⟨lc, m, false⟩ (shlLoadU32 0 (.var 7))
      (.int IntTy.u32 a) := by simpa [hcur] using hloadARaw
  have hcastA : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i64 (shlLoadU32 0 (.var 7)))
      (.int IntTy.i64 (IntTy.i64.wrap (a : Int))) :=
    EvE.cast hloadA (sx_evalCast_i64_u32_wrap a ha)
  have hvar9 : EvE Gen.prog ⟨lc, m, false⟩ (.var 9)
      (.int IntTy.u32 v) := EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (i := 9) h9
  have hcastV : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i64 (.var 9))
      (.int IntTy.i64 (IntTy.i64.wrap (v : Int))) :=
    EvE.cast hvar9 (sx_evalCast_i64_u32_wrap v hv)
  have haR : -9223372036854775808 ≤ (a : Int) ∧ (a : Int) < 9223372036854775808 := by
    omega
  have hvR : -9223372036854775808 ≤ (v : Int) ∧ (v : Int) < 9223372036854775808 := by
    omega
  have hsubR : -9223372036854775808 ≤ (a : Int) - (v : Int) ∧
      (a : Int) - (v : Int) < 9223372036854775808 := by omega
  have hinner : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .sub (some IntTy.i64)
        (.cast IntTy.i64 (shlLoadU32 0 (.var 7)))
        (.cast IntTy.i64 (.var 9)))
      (.int IntTy.i64 (IntTy.i64.wrap ((a : Int) - (v : Int)))) :=
    EvE.bin hcastA hcastV (sx_evalBin_sub_i64_rep haR hvR hsubR)
  have hborrowR : -9223372036854775808 ≤ (borrow : Int) ∧
      (borrow : Int) < 9223372036854775808 := by omega
  let cur : Int := (a : Int) - (v : Int) - (borrow : Int)
  have hcurR : -9223372036854775808 ≤ cur ∧ cur < 9223372036854775808 := by
    dsimp [cur]; omega
  have hvar6 : EvE Gen.prog ⟨lc, m, false⟩ (.var 6)
      (.int IntTy.i64 (IntTy.i64.wrap (borrow : Int))) :=
    EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 6) h6
  have hcurEv : EvE Gen.prog ⟨lc, m, false⟩ ssubCurSubExpr
      (.int IntTy.i64 (IntTy.i64.wrap cur)) := by
    unfold ssubCurSubExpr
    exact EvE.bin hinner hvar6 (sx_evalBin_sub_i64_rep hsubR hborrowR hcurR)
  let lcD := lc.upd 10 (.int IntTy.i64 (IntTy.i64.wrap cur))
  have hSet10 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 10 ssubCurSubExpr) .normal ⟨lcD, m, false⟩ := by
    unfold lcD
    exact ExS.set hcurEv
  have h10D : lcD 10 = some (.int IntTy.i64 (IntTy.i64.wrap cur)) := by
    simp [lcD, Locals.upd]
  have hcastZero : EvE Gen.prog ⟨lcD, m, false⟩
      (.cast IntTy.i64 (.const (.int IntTy.i32 0)))
      (.int IntTy.i64 (IntTy.i64.wrap (0 : Int))) :=
    EvE.cast (EvE.const (.int IntTy.i32 0))
      (sx_evalCast_i64_i32_wrap 0 (by decide))
  have hltRaw : EvE Gen.prog ⟨lcD, m, false⟩
      (.bin .lt (some IntTy.i64) (.var 10)
        (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
      (boolVal (decide (cur < 0))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcD, m, false⟩) (i := 10) h10D)
      hcastZero (sx_evalBin_lt_i64_wrap_zero_wrap (z := cur) hcurR)
  have hstep := sub_step_spec a v borrow ha hv hb
  have hsize := hfA.1.1
  have hclen184 : curList.length ≤ 184 := by
    have h := hfA.1.2.1; simp only [bnCapLimbs] at h; exact h
  have hbound : oa + 4 * i + 4 ≤ blkA.length := by
    simp only [bnStructSize] at hsize; omega
  have hi184 : i < 184 := by omega
  have hleBS := encodeLE_length 4 (subLimb a v borrow)
  have hframeStep : MemFrame m (m.upd ba (splice blkA (oa + 4 * i)
      (encodeLE 4 (subLimb a v borrow)))) ba oa := by
    refine MemFrame.upd_splice_self (m := m) (b := ba) (o := oa)
      (q := oa + 4 * i) (blk := blkA)
      (bs := encodeLE 4 (subLimb a v borrow)) hmA (by omega) ?_ ?_
    · simp only [bnStructSize]; omega
    · omega
  by_cases hneg : cur < 0
  · have hdec : decide (cur < 0) = true := by simp [hneg]
    have hcondT : EvE Gen.prog ⟨lcD, m, false⟩ ssubCurLtZeroCond
        (boolVal true) := by
      unfold ssubCurLtZeroCond
      simpa [hdec] using hltRaw
    have hconst1Cast : EvE Gen.prog ⟨lcD, m, false⟩
        (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
        (.int IntTy.i64 (IntTy.i64.wrap (1 : Int))) :=
      EvE.cast (EvE.const (.int IntTy.i32 1))
        (sx_evalCast_i64_i32_wrap 1 (by decide))
    have hshl : EvE Gen.prog ⟨lcD, m, false⟩
        (.bin .shl (some IntTy.i64)
          (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
          (.const (.int IntTy.i32 32)))
        (.int IntTy.i64 4294967296) :=
      EvE.bin hconst1Cast (EvE.const (.int IntTy.i32 32))
        sx_evalBin_shl_i64_wrap_one_32
    have hconst1R : -9223372036854775808 ≤ (1 : Int) ∧
        (1 : Int) < 9223372036854775808 := by decide
    let curB : Int := cur + 4294967296
    have hcurBR : -9223372036854775808 ≤ curB ∧ curB < 9223372036854775808 := by
      dsimp [curB]; omega
    have hshlCast : EvE Gen.prog ⟨lcD, m, false⟩
        (.cast IntTy.i64
          (.bin .shl (some IntTy.i64)
            (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
            (.const (.int IntTy.i32 32))))
        (.int IntTy.i64 (IntTy.i64.wrap (4294967296 : Int))) := by
      have h := EvE.cast hshl (sx_evalCast_i64_i64_small 4294967296 (by decide))
      have hw : IntTy.i64.wrap (4294967296 : Int) = 4294967296 :=
        sx_i64_wrap_nat 4294967296 (by decide)
      simpa [hw] using h
    have hconst4294R : -9223372036854775808 ≤ (4294967296 : Int) ∧
        (4294967296 : Int) < 9223372036854775808 := by decide
    have hcast10D : EvE Gen.prog ⟨lcD, m, false⟩
        (.cast IntTy.i64 (.var 10))
        (.int IntTy.i64 (IntTy.i64.wrap cur)) :=
      EvE.cast (EvE.var (p := Gen.prog) (s := ⟨lcD, m, false⟩)
        (i := 10) h10D) (sx_evalCast_i64_i64_wrap hcurR)
    have hAdd : EvE Gen.prog ⟨lcD, m, false⟩
        (.bin .add (some IntTy.i64)
          (.cast IntTy.i64 (.var 10))
          (.cast IntTy.i64
            (.bin .shl (some IntTy.i64)
              (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
              (.const (.int IntTy.i32 32)))))
        (.int IntTy.i64 (IntTy.i64.wrap curB)) :=
      EvE.bin hcast10D hshlCast
        (sx_evalBin_add_i64_rep hcurR hconst4294R hcurBR)
    have hcurAddEv : EvE Gen.prog ⟨lcD, m, false⟩ ssubCurAddExpr
        (.int IntTy.i64 (IntTy.i64.wrap curB)) := by
      unfold ssubCurAddExpr
      exact EvE.cast hAdd (sx_evalCast_i64_i64_wrap hcurBR)
    let lcE := lcD.upd 10 (.int IntTy.i64 (IntTy.i64.wrap curB))
    have hSet10E : ExS Gen.prog ⟨lcD, m, false⟩
        (.set 10 ssubCurAddExpr) .normal ⟨lcE, m, false⟩ := by
      unfold lcE
      exact ExS.set hcurAddEv
    have hcastBorrow1 : EvE Gen.prog ⟨lcE, m, false⟩
        (.cast IntTy.i64 (.const (.int IntTy.i32 1)))
        (.int IntTy.i64 (IntTy.i64.wrap (1 : Int))) :=
      EvE.cast (EvE.const (.int IntTy.i32 1))
        (sx_evalCast_i64_i32_wrap 1 (by decide))
    let lcF := lcE.upd 6 (.int IntTy.i64 (IntTy.i64.wrap (1 : Int)))
    have hSetBorrow1 : ExS Gen.prog ⟨lcE, m, false⟩ ssubSetBorrow1 .normal
        ⟨lcF, m, false⟩ := by
      unfold ssubSetBorrow1 lcF
      exact ExS.set hcastBorrow1
    have h0F : lcF 0 = some (.ptr ba oa) := by
      simp [lcF, lcE, lcD, Locals.upd, h0]
    have h7F : lcF 7 = some (.int IntTy.i32 i) := by
      simp [lcF, lcE, lcD, Locals.upd, h7]
    have h10F : lcF 10 = some (.int IntTy.i64 (IntTy.i64.wrap curB)) := by
      simp [lcF, lcE, lcD, Locals.upd]
    have hzRange : 0 ≤ curB ∧ curB < 4294967296 := by
      dsimp [curB, cur]; omega
    have hcastVal : EvE Gen.prog ⟨lcF, m, false⟩
        (.cast IntTy.u32 (.var 10))
        (.int IntTy.u32 (subLimb a v borrow)) := by
      have hraw := EvE.cast (EvE.var (p := Gen.prog)
        (s := ⟨lcF, m, false⟩) (i := 10) h10F)
        (sx_evalCast_u32_i64_wrap hzRange)
      have hd : curB.toNat = subLimb a v borrow := by
        dsimp [curB, cur]
        exact ssub_cast_val_neg a v borrow ha hv hb hneg
      simpa [hd] using hraw
    have hbaseF : EvE Gen.prog ⟨lcF, m, false⟩ (.field (.var 0) 0) (.ptr ba oa) :=
      evBnBaseVar h0F hmA hfA.1.1
    let d := subLimb a v borrow
    have hstore : ExS Gen.prog ⟨lcF, m, false⟩ ssubStoreA .normal
        ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)), false⟩ :=
      exsBnStoreLimb (lc := lcF) (m := m) (ro := false) (b := ba) (o := oa)
        (blk := blkA) (base := .field (.var 0) 0) (idxE := .var 7)
        (valE := .cast IntTy.u32 (.var 10)) (k := i) (v := d)
        hbaseF (EvE.var (p := Gen.prog) (s := ⟨lcF, m, false⟩)
          (i := 7) h7F) hi31 hcastVal rfl hmA hbound
    have hThen : ExS Gen.prog ⟨lcD, m, false⟩
        (.seq (.set 10 ssubCurAddExpr) ssubSetBorrow1) .normal
        ⟨lcF, m, false⟩ := ExS.seq hSet10E hSetBorrow1
    have hIte : ExS Gen.prog ⟨lcD, m, false⟩ ssubCurIte .normal
        ⟨lcF, m, false⟩ := by
      unfold ssubCurIte
      exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hThen
    have hSuffix : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA))
        .normal ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)), false⟩ :=
      ExS.seq hSet10 (ExS.seq hIte hstore)
    have hborrowVal : subBorrow a v borrow = 1 := by
      unfold subBorrow
      have hcond : a < v + borrow := by dsimp [cur] at hneg; omega
      rw [if_pos hcond]
    have hfNew : BnFields (splice blkA (oa + 4 * i) (encodeLE 4 d)) oa
        (curList.set i (subLimb a v borrow)) :=
      hfA.spliceLimb i hi d hstep.1
    refine ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)),
      splice blkA (oa + 4 * i) (encodeLE 4 d), hSuffix, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lcF, Locals.upd, hborrowVal]
    · intro j hj6 hj10
      simp [lcF, lcE, lcD, Locals.upd, hj6, hj10]
    · exact Mem.upd_same m ba _
    · exact hfNew
    · exact hframeStep
  · have hdec : decide (cur < 0) = false := by simp [hneg]
    have hcondF : EvE Gen.prog ⟨lcD, m, false⟩ ssubCurLtZeroCond
        (boolVal false) := by
      unfold ssubCurLtZeroCond
      simpa [hdec] using hltRaw
    have hcastBorrow0 : EvE Gen.prog ⟨lcD, m, false⟩
        (.cast IntTy.i64 (.const (.int IntTy.i32 0)))
        (.int IntTy.i64 (IntTy.i64.wrap (0 : Int))) :=
      EvE.cast (EvE.const (.int IntTy.i32 0))
        (sx_evalCast_i64_i32_wrap 0 (by decide))
    let lcF := lcD.upd 6 (.int IntTy.i64 (IntTy.i64.wrap (0 : Int)))
    have hSetBorrow0 : ExS Gen.prog ⟨lcD, m, false⟩ ssubSetBorrow0 .normal
        ⟨lcF, m, false⟩ := by
      unfold ssubSetBorrow0 lcF
      exact ExS.set hcastBorrow0
    have hIte : ExS Gen.prog ⟨lcD, m, false⟩ ssubCurIte .normal
        ⟨lcF, m, false⟩ := by
      unfold ssubCurIte
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) hSetBorrow0
    have h0F : lcF 0 = some (.ptr ba oa) := by
      simp [lcF, lcD, Locals.upd, h0]
    have h7F : lcF 7 = some (.int IntTy.i32 i) := by
      simp [lcF, lcD, Locals.upd, h7]
    have h10F : lcF 10 = some (.int IntTy.i64 (IntTy.i64.wrap cur)) := by
      simp [lcF, lcD, Locals.upd]
    have hzRange : 0 ≤ cur ∧ cur < 4294967296 := by
      dsimp [cur]; omega
    have hcastVal : EvE Gen.prog ⟨lcF, m, false⟩
        (.cast IntTy.u32 (.var 10))
        (.int IntTy.u32 (subLimb a v borrow)) := by
      have hraw := EvE.cast (EvE.var (p := Gen.prog)
        (s := ⟨lcF, m, false⟩) (i := 10) h10F)
        (sx_evalCast_u32_i64_wrap hzRange)
      have hd : cur.toNat = subLimb a v borrow := by
        dsimp [cur]
        exact ssub_cast_val_nonneg a v borrow ha hv hb hneg
      simpa [hd] using hraw
    have hbaseF : EvE Gen.prog ⟨lcF, m, false⟩ (.field (.var 0) 0) (.ptr ba oa) :=
      evBnBaseVar h0F hmA hfA.1.1
    let d := subLimb a v borrow
    have hstore : ExS Gen.prog ⟨lcF, m, false⟩ ssubStoreA .normal
        ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)), false⟩ :=
      exsBnStoreLimb (lc := lcF) (m := m) (ro := false) (b := ba) (o := oa)
        (blk := blkA) (base := .field (.var 0) 0) (idxE := .var 7)
        (valE := .cast IntTy.u32 (.var 10)) (k := i) (v := d)
        hbaseF (EvE.var (p := Gen.prog) (s := ⟨lcF, m, false⟩)
          (i := 7) h7F) hi31 hcastVal rfl hmA hbound
    have hSuffix : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA))
        .normal ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)), false⟩ :=
      ExS.seq hSet10 (ExS.seq hIte hstore)
    have hborrowVal : subBorrow a v borrow = 0 := by
      unfold subBorrow
      have hnot : ¬ a < v + borrow := by dsimp [cur] at hneg; omega
      rw [if_neg hnot]
    have hfNew : BnFields (splice blkA (oa + 4 * i) (encodeLE 4 d)) oa
        (curList.set i (subLimb a v borrow)) :=
      hfA.spliceLimb i hi d hstep.1
    refine ⟨lcF, m.upd ba (splice blkA (oa + 4 * i) (encodeLE 4 d)),
      splice blkA (oa + 4 * i) (encodeLE 4 d), hSuffix, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lcF, Locals.upd, hborrowVal]
    · intro j hj6 hj10
      simp [lcF, lcD, Locals.upd, hj6, hj10]
    · exact Mem.upd_same m ba _
    · exact hfNew
    · exact hframeStep

theorem ssub_body_step_correct
    (lc : Locals) (m : Mem)
    (ba oa bb ob : Nat) (blkA : Block) (wa wb y : List Nat)
    (words bits i : Nat)
    (hdisj : BnDisj ba oa bb ob)
    (hwordA : ∀ w ∈ wa, w < 4294967296)
    (hwordB : ∀ w ∈ wb, w < 4294967296)
    (hy : y = shiftLimbList wb (32 * words + bits))
    (hwbne : bits ≠ 0 → wb ≠ [])
    (hbits : bits < 32) (hwords31 : words < 2147483648)
    (h0 : lc 0 = some (.ptr ba oa))
    (h1 : lc 1 = some (.ptr bb ob))
    (h3 : lc 3 = some (.int IntTy.i32 words))
    (h4 : lc 4 = some (.int IntTy.i32 bits))
    (h5 : lc 5 = some (.int IntTy.i32 wa.length))
    (h6 : lc 6 = some (.int IntTy.i64
      (IntTy.i64.wrap (subBorrowAt wa y i : Int))))
    (h7 : lc 7 = some (.int IntTy.i32 i))
    (hi : i < wa.length)
    (hmA : m ba = some blkA)
    (hfA : BnFields blkA oa (subRaw wa y i ++ wa.drop i))
    (hB : BnAt m bb ob wb) :
    ∃ lc' m' blkA',
      ExS Gen.prog ⟨lc, m, false⟩ ssubLoopBody .normal ⟨lc', m', false⟩ ∧
      lc' 0 = some (.ptr ba oa) ∧
      lc' 1 = some (.ptr bb ob) ∧
      lc' 3 = some (.int IntTy.i32 words) ∧
      lc' 4 = some (.int IntTy.i32 bits) ∧
      lc' 5 = some (.int IntTy.i32 wa.length) ∧
      lc' 6 = some (.int IntTy.i64
        (IntTy.i64.wrap (subBorrowAt wa y (i + 1) : Int))) ∧
      lc' 7 = some (.int IntTy.i32 i) ∧
      m' ba = some blkA' ∧
      BnFields blkA' oa (subRaw wa y (i + 1) ++ wa.drop (i + 1)) ∧
      BnAt m' bb ob wb ∧
      MemFrame m m' ba oa := by
  have hlistlen : (subRaw wa y i ++ wa.drop i).length = wa.length := by
    rw [List.length_append, subRaw_length, List.length_drop]
    omega
  have hwa31 : wa.length < 2147483648 := by
    have h := hfA.1.2.1
    simp only [bnCapLimbs] at h
    omega
  have hi31 : i < 2147483648 := by omega
  have hcondRaw := EvE.bin
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 7) h7)
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 5) h5)
    (evalBin_lt_i32_small i wa.length hi31 hwa31)
  have hcondT : EvE Gen.prog ⟨lc, m, false⟩ ssubLoopCond (boolVal true) := by
    have hdec : decide (i < wa.length) = true := by simp [hi]
    simpa [ssubLoopCond, hdec] using hcondRaw
  rcases hB with ⟨blkS, hmS, hfS, hcanonS⟩
  have hBcur : BnAt m bb ob wb := ⟨blkS, hmS, hfS, hcanonS⟩
  obtain ⟨lcA, lcB, lcC, hsetIdx, hsetV, hcomp, hvalC, hotherC⟩ :=
    shl_prepare_v_correct lc m false 7 8 9 bb ob blkS wb words bits i
      h1 h3 h4 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
      hmS hfS hbits hwords31 hi31 hwbne
  have hwordY : ∀ w ∈ y, w < 4294967296 := by
    intro w hw
    rw [hy] at hw
    exact shiftLimbList_lt wb (32 * words + bits) hwordB w hw
  let v := y.getD i 0
  have hvalEqV : shlLimbByWords wb words bits i = v := by
    have hget := shlLimbByWords_eq_shift_getD wb words bits i hbits hwordB
    rw [← hy] at hget
    unfold shlLimbByWords v
    rw [hget]
  have h0C : lcC 0 = some (.ptr ba oa) := by
    have h := hotherC 0 (by decide) (by decide); rw [h, h0]
  have h1C : lcC 1 = some (.ptr bb ob) := by
    have h := hotherC 1 (by decide) (by decide); rw [h, h1]
  have h3C : lcC 3 = some (.int IntTy.i32 words) := by
    have h := hotherC 3 (by decide) (by decide); rw [h, h3]
  have h4C : lcC 4 = some (.int IntTy.i32 bits) := by
    have h := hotherC 4 (by decide) (by decide); rw [h, h4]
  have h5C : lcC 5 = some (.int IntTy.i32 wa.length) := by
    have h := hotherC 5 (by decide) (by decide); rw [h, h5]
  have h6C : lcC 6 = some (.int IntTy.i64
      (IntTy.i64.wrap (subBorrowAt wa y i : Int))) := by
    have h := hotherC 6 (by decide) (by decide); rw [h, h6]
  have h7C : lcC 7 = some (.int IntTy.i32 i) := by
    have h := hotherC 7 (by decide) (by decide); rw [h, h7]
  have h9C : lcC 9 = some (.int IntTy.u32 v) := by
    rw [hvalC, hvalEqV]
  have hiCur : i < (subRaw wa y i ++ wa.drop i).length := by
    rw [hlistlen]; exact hi
  have hcurGet : (subRaw wa y i ++ wa.drop i)[i]'hiCur = wa.getD i 0 := by
    have hpref : (subRaw wa y i).length = i := subRaw_length wa y i
    rw [List.getElem_append (h := hiCur)]
    have hnot : ¬ i < (subRaw wa y i).length := by omega
    simp only [hnot, ↓reduceDIte, List.getElem_drop, hpref, Nat.sub_self,
      Nat.add_zero]
    rw [sx_getD_eq_getElem hi]
    simp
  have ha : wa.getD i 0 < 4294967296 := getD_lt_of_words hwordA i
  have hv : v < 4294967296 := getD_lt_of_words hwordY i
  have hb : subBorrowAt wa y i ≤ 1 := subBorrowAt_le_one wa y i
  obtain ⟨lcF, mStep, blkA', hSuffix, h6F, hOtherF, hmA', hfA', hSuffixFrame⟩ :=
    ssub_eval_cur_store_correct lcC m ba oa blkA
      (subRaw wa y i ++ wa.drop i) i (wa.getD i 0) v (subBorrowAt wa y i)
      h0C h7C h9C h6C hmA hfA hiCur hcurGet ha hv hb hi31
  have hBodyThen : ExS Gen.prog ⟨lcB, m, false⟩
      (.seq (shlComputeVIte 8 9)
        (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA)))
      .normal ⟨lcF, mStep, false⟩ :=
    ExS.seq hcomp hSuffix
  have hBodyThen2 : ExS Gen.prog ⟨lcA, m, false⟩
      (.seq (.set 9 (.const (.int IntTy.u32 0)))
        (.seq (shlComputeVIte 8 9)
          (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA))))
      .normal ⟨lcF, mStep, false⟩ :=
    ExS.seq hsetV hBodyThen
  have hBodyThen3 : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 8 (.bin .sub (some IntTy.i32) (.var 7) (.var 3)))
        (.seq (.set 9 (.const (.int IntTy.u32 0)))
          (.seq (shlComputeVIte 8 9)
            (.seq (.set 10 ssubCurSubExpr) (.seq ssubCurIte ssubStoreA)))))
      .normal ⟨lcF, mStep, false⟩ :=
    ExS.seq hsetIdx hBodyThen2
  have hBodyExs : ExS Gen.prog ⟨lc, m, false⟩ ssubLoopBody .normal
      ⟨lcF, mStep, false⟩ := by
    unfold ssubLoopBody
    exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hBodyThen3
  have h0F : lcF 0 = some (.ptr ba oa) := by
    rw [hOtherF 0 (by decide) (by decide)]; exact h0C
  have h1F : lcF 1 = some (.ptr bb ob) := by
    rw [hOtherF 1 (by decide) (by decide)]; exact h1C
  have h3F : lcF 3 = some (.int IntTy.i32 words) := by
    rw [hOtherF 3 (by decide) (by decide)]; exact h3C
  have h4F : lcF 4 = some (.int IntTy.i32 bits) := by
    rw [hOtherF 4 (by decide) (by decide)]; exact h4C
  have h5F : lcF 5 = some (.int IntTy.i32 wa.length) := by
    rw [hOtherF 5 (by decide) (by decide)]; exact h5C
  have h7F : lcF 7 = some (.int IntTy.i32 i) := by
    rw [hOtherF 7 (by decide) (by decide)]; exact h7C
  have h6F' : lcF 6 = some (.int IntTy.i64
      (IntTy.i64.wrap (subBorrowAt wa y (i + 1) : Int))) := by
    have hborrowDef : subBorrowAt wa y (i + 1) =
        subBorrow (wa.getD i 0) (y.getD i 0) (subBorrowAt wa y i) := rfl
    rw [hborrowDef]
    simpa [v] using h6F
  have hfA'' : BnFields blkA' oa (subRaw wa y (i + 1) ++ wa.drop (i + 1)) := by
    have hupd := subRaw_update_eq wa y i hi
    rw [← hupd]
    exact hfA'
  have hBnew : BnAt mStep bb ob wb := hBcur.preserve hSuffixFrame hdisj
  refine ⟨lcF, mStep, blkA', hBodyExs, h0F, h1F, h3F, h4F, h5F,
    h6F', h7F, hmA', hfA'', hBnew, hSuffixFrame⟩

theorem sxl_MemFrame_trans {m1 m2 m3 : Mem} {b o : Nat}
    (h12 : MemFrame m1 m2 b o) (h23 : MemFrame m2 m3 b o) :
    MemFrame m1 m3 b o := by
  rcases h12 with ⟨h12o, h12f⟩
  rcases h23 with ⟨h23o, h23f⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h23o x hx, h12o x hx]
  · intro blk hm1
    obtain ⟨blk2, hm2, hs12⟩ := h12f blk hm1
    obtain ⟨blk3, hm3, hs23⟩ := h23f blk2 hm2
    refine ⟨blk3, hm3, ?_⟩
    refine ⟨hs23.1.trans hs12.1, fun j hj => ?_⟩
    exact (hs23.2 j hj).trans (hs12.2 j hj)

theorem ssub_loop_correct
    (ba oa bb ob : Nat) (wa wb y : List Nat) (words bits : Nat)
    (hdisj : BnDisj ba oa bb ob)
    (hwordA : ∀ w ∈ wa, w < 4294967296)
    (hwordB : ∀ w ∈ wb, w < 4294967296)
    (hy : y = shiftLimbList wb (32 * words + bits))
    (hwbne : bits ≠ 0 → wb ≠ [])
    (hbits : bits < 32) (hwords31 : words < 2147483648)
    (hwa31 : wa.length < 2147483648) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem) (blkA : Block) (orig : Mem),
      i + fuel = wa.length →
      lc 0 = some (.ptr ba oa) →
      lc 1 = some (.ptr bb ob) →
      lc 3 = some (.int IntTy.i32 words) →
      lc 4 = some (.int IntTy.i32 bits) →
      lc 5 = some (.int IntTy.i32 wa.length) →
      lc 6 = some (.int IntTy.i64
        (IntTy.i64.wrap (subBorrowAt wa y i : Int))) →
      lc 7 = some (.int IntTy.i32 i) →
      m ba = some blkA →
      BnFields blkA oa (subRaw wa y i ++ wa.drop i) →
      BnAt m bb ob wb →
      MemFrame orig m ba oa →
      ∃ lc' m' blkA',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__bn_sub_shl_loop0 .normal
          ⟨lc', m', false⟩ ∧
        lc' 0 = some (.ptr ba oa) ∧
        lc' 1 = some (.ptr bb ob) ∧
        lc' 3 = some (.int IntTy.i32 words) ∧
        lc' 4 = some (.int IntTy.i32 bits) ∧
        lc' 5 = some (.int IntTy.i32 wa.length) ∧
        lc' 6 = some (.int IntTy.i64
          (IntTy.i64.wrap (subBorrowAt wa y wa.length : Int))) ∧
        lc' 7 = some (.int IntTy.i32 wa.length) ∧
        m' ba = some blkA' ∧
        BnFields blkA' oa (subRaw wa y wa.length ++ wa.drop wa.length) ∧
        BnAt m' bb ob wb ∧
        MemFrame orig m' ba oa := by
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m blkA orig hEq h0 h1 h3 h4 h5 h6 h7 hmA hfA hB hframe
    have hiEq : i = wa.length := by omega
    subst i
    have hcondRaw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 7) h7)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 5) h5)
      (evalBin_lt_i32_small wa.length wa.length hwa31 hwa31)
    have hnot : ¬ wa.length < wa.length := by omega
    have hdec : decide (wa.length < wa.length) = false := by simp [hnot]
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ ssubLoopCond (boolVal false) := by
      simpa [ssubLoopCond, hdec] using hcondRaw
    have hbodyBrk : ExS Gen.prog ⟨lc, m, false⟩ ssubLoopBody .brk
        ⟨lc, m, false⟩ := by
      unfold ssubLoopBody
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__bn_sub_shl_loop0 .normal
        ⟨lc, m, false⟩ := by
      rw [ssub_loop_eq]
      exact ExS.loop_brk hbodyBrk
    exact ⟨lc, m, blkA, hloop, h0, h1, h3, h4, h5, h6, h7, hmA, hfA, hB, hframe⟩
  | succ fuel ih =>
    intro i lc m blkA orig hEq h0 h1 h3 h4 h5 h6 h7 hmA hfA hB hframe
    have hi : i < wa.length := by omega
    have hi2147 : i < 2147483647 := by
      have h := hfA.1.2.1
      simp only [bnCapLimbs] at h
      have hlistlen : (subRaw wa y i ++ wa.drop i).length = wa.length := by
        rw [List.length_append, subRaw_length, List.length_drop]
        omega
      rw [hlistlen] at h
      omega
    obtain ⟨lcB, mB, blkAB, hBody, h0B, h1B, h3B, h4B, h5B, h6B, h7B,
        hmAB, hfAB, hBB, hbodyFrame⟩ :=
      ssub_body_step_correct lc m ba oa bb ob blkA wa wb y words bits i
        hdisj hwordA hwordB hy hwbne hbits hwords31 h0 h1 h3 h4 h5 h6 h7 hi
        hmA hfA hB
    have hinc : EvE Gen.prog ⟨lcB, mB, false⟩ (bnIncExpr 7)
        (.int IntTy.i32 (i + 1)) :=
      evI32AddOne (lc := lcB) (m := mB) (ro := false) (j := 7) (i := i)
        h7B hi2147
    let lcNext := lcB.upd 7 (.int IntTy.i32 (i + 1))
    have hstep : ExS Gen.prog ⟨lcB, mB, false⟩ ssubLoopStep .normal
        ⟨lcNext, mB, false⟩ := by
      unfold ssubLoopStep lcNext
      exact ExS.set hinc
    have h0Next : lcNext 0 = some (.ptr ba oa) := by
      simp [lcNext, Locals.upd, h0B]
    have h1Next : lcNext 1 = some (.ptr bb ob) := by
      simp [lcNext, Locals.upd, h1B]
    have h3Next : lcNext 3 = some (.int IntTy.i32 words) := by
      simp [lcNext, Locals.upd, h3B]
    have h4Next : lcNext 4 = some (.int IntTy.i32 bits) := by
      simp [lcNext, Locals.upd, h4B]
    have h5Next : lcNext 5 = some (.int IntTy.i32 wa.length) := by
      simp [lcNext, Locals.upd, h5B]
    have h6Next : lcNext 6 = some (.int IntTy.i64
        (IntTy.i64.wrap (subBorrowAt wa y (i + 1) : Int))) := by
      simp [lcNext, Locals.upd, h6B]
    have h7Next : lcNext 7 = some (.int IntTy.i32 (i + 1)) := by
      simp [lcNext, Locals.upd]
    have hEqNext : (i + 1) + fuel = wa.length := by omega
    have hbodyFrame' : MemFrame orig mB ba oa := sxl_MemFrame_trans hframe hbodyFrame
    obtain ⟨lcN, mN, blkN, hLoopN, h0N, h1N, h3N, h4N, h5N, h6N, h7N,
        hmAN, hfAN, hBN, hframeN⟩ :=
      ih (i + 1) lcNext mB blkAB orig hEqNext h0Next h1Next h3Next h4Next
        h5Next h6Next h7Next hmAB hfAB hBB hbodyFrame'
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__bn_sub_shl_loop0 .normal
        ⟨lcN, mN, false⟩ := by
      rw [ssub_loop_eq]
      exact ExS.loop_next hBody (Or.inl rfl) hstep hLoopN
    exact ⟨lcN, mN, blkN, hloop, h0N, h1N, h3N, h4N, h5N, h6N, h7N,
      hmAN, hfAN, hBN, hframeN⟩

theorem tg3json__bn_cmp_shl_correct
    (lc : Locals) (m : Mem) (ro : Bool) (bn on bd od : Nat)
    (wsN wsD : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr bn on))
    (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDne : wsD ≠ []) (hk : k < 64) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_shl.body
      (.ret (some (.int IntTy.i32 (cmpShlVal (bnVal wsN) (bnVal wsD) k))))
      ⟨lc', m, ro⟩ := by
  rcases hD with ⟨blkD, hmD, hfD, hcanonD⟩
  have hlen184 : wsD.length ≤ 184 := by
    have h := hfD.1.2.1
    simp only [bnCapLimbs] at h
    exact h
  have hk31 : k < 2147483648 := by omega
  have hkfit : wsD.length + k / 32 + 1 < 2147483648 := by
    have hdiv : k / 32 ≤ k := Nat.div_le_self k 32
    omega
  exact tg3json__bn_cmp_shl_correct_general lc m ro bn on bd od wsN wsD k
    h0 h1 h2 hN ⟨blkD, hmD, hfD, hcanonD⟩ hk31 hkfit

theorem tg3json__bn_sub_shl_general
    (lc : Locals) (m : Mem) (ro : Bool) (bn on bd od : Nat)
    (wsN wsD : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr bn on))
    (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDisj : BnDisj bn on bd od) (hDne : k % 32 ≠ 0 → wsD ≠ []) (hk : k < 64)
    (hge : bnVal wsD * 2 ^ k ≤ bnVal wsN) (hro : ro = false) :
    ∃ lc' m' wsN',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_sub_shl.body .normal
        ⟨lc', m', ro⟩ ∧
      BnAt m' bn on wsN' ∧
      bnVal wsN' = bnVal wsN - bnVal wsD * 2 ^ k ∧
      BnAt m' bd od wsD ∧ MemFrame m m' bn on := by
  subst ro
  rcases hN with ⟨blkA, hmA, hfA, hcanonA⟩
  rcases hD with ⟨blkB, hmB, hfB, hcanonB⟩
  have hwordA : ∀ w ∈ wsN, w < 4294967296 :=
    sxl_mem_words_of_indexed hfA.1.2.2.1
  have hwordB : ∀ w ∈ wsD, w < 4294967296 :=
    sxl_mem_words_of_indexed hfB.1.2.2.1
  have hwa31 : wsN.length < 2147483648 := by
    have h := hfA.1.2.1; simp only [bnCapLimbs] at h; omega
  let words := k / 32
  let bits := k % 32
  let y := shiftLimbList wsD k
  have hk31 : k < 2147483648 := by omega
  have hwords31 : words < 2147483648 := by
    have hdiv : words ≤ k := Nat.div_le_self k 32
    omega
  have hbits32 : bits < 32 := Nat.mod_lt k (by decide)
  have harg : 32 * words + bits = k := by
    dsimp [words, bits]
    exact Nat.div_add_mod k 32
  have hyLoop : y = shiftLimbList wsD (32 * words + bits) := by
    dsimp [y]
    rw [harg]
  have hdivEv : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 words) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 2) h2)
      (EvE.const (.int IntTy.i32 32))
      (bnEvalBin_div_i32 k 32 hk31 (by decide) (by decide))
  let lc1 := lc.upd 3 (.int IntTy.i32 words)
  have hSet3 : ExS Gen.prog ⟨lc, m, false⟩
      (.set 3 (.bin .div (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
      .normal ⟨lc1, m, false⟩ := by
    unfold lc1
    exact ExS.set hdivEv
  have h2_1 : lc1 2 = some (.int IntTy.i32 k) := by
    simp [lc1, Locals.upd, h2]
  have hmodEv : EvE Gen.prog ⟨lc1, m, false⟩
      (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 bits) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc1, m, false⟩) (i := 2) h2_1)
      (EvE.const (.int IntTy.i32 32))
      (bnEvalBin_mod_i32 k 32 hk31 (by decide) (by decide))
  let lc2 := lc1.upd 4 (.int IntTy.i32 bits)
  have hSet4 : ExS Gen.prog ⟨lc1, m, false⟩
      (.set 4 (.bin .mod (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 32))))
      .normal ⟨lc2, m, false⟩ := by
    unfold lc2
    exact ExS.set hmodEv
  have h0_2 : lc2 0 = some (.ptr bn on) := by
    simp [lc2, lc1, Locals.upd, h0]
  have hlenEv : EvE Gen.prog ⟨lc2, m, false⟩ (shlLenExpr 0)
      (.int IntTy.i32 wsN.length) :=
    evBnLenVar (ro := false) (j := 0) h0_2 hmA hfA
  let lc3 := lc2.upd 5 (.int IntTy.i32 wsN.length)
  have hSet5 : ExS Gen.prog ⟨lc2, m, false⟩
      (.set 5 (shlLenExpr 0)) .normal ⟨lc3, m, false⟩ := by
    unfold lc3
    exact ExS.set hlenEv
  have hcast0 : EvE Gen.prog ⟨lc3, m, false⟩
      (.cast IntTy.i64 (.const (.int IntTy.i32 0)))
      (.int IntTy.i64 (IntTy.i64.wrap (0 : Int))) :=
    EvE.cast (EvE.const (.int IntTy.i32 0))
      (sx_evalCast_i64_i32_wrap 0 (by decide))
  let lc4 := lc3.upd 6 (.int IntTy.i64 (IntTy.i64.wrap (0 : Int)))
  have hSet6 : ExS Gen.prog ⟨lc3, m, false⟩
      (.set 6 (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
      .normal ⟨lc4, m, false⟩ := by
    unfold lc4
    exact ExS.set hcast0
  let lc5 := lc4.upd 7 (.int IntTy.i32 0)
  have hSet7 : ExS Gen.prog ⟨lc4, m, false⟩
      (.set 7 (.const (.int IntTy.i32 0))) .normal ⟨lc5, m, false⟩ := by
    unfold lc5
    exact ExS.set (EvE.const (.int IntTy.i32 0))
  have h0_5 : lc5 0 = some (.ptr bn on) := by
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd, h0]
  have h1_5 : lc5 1 = some (.ptr bd od) := by
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd, h1]
  have h3_5 : lc5 3 = some (.int IntTy.i32 words) := by
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd]
  have h4_5 : lc5 4 = some (.int IntTy.i32 bits) := by
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd]
  have h5_5 : lc5 5 = some (.int IntTy.i32 wsN.length) := by
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd]
  have h6_5 : lc5 6 = some (.int IntTy.i64
      (IntTy.i64.wrap (subBorrowAt wsN y 0 : Int))) := by
    have hb0 : subBorrowAt wsN y 0 = 0 := rfl
    rw [hb0]
    simp [lc5, lc4, lc3, lc2, lc1, Locals.upd]
  have h7_5 : lc5 7 = some (.int IntTy.i32 0) := by
    simp [lc5, Locals.upd]
  have hfA0 : BnFields blkA on (subRaw wsN y 0 ++ wsN.drop 0) := by
    simpa [subRaw] using hfA
  have hDAt : BnAt m bd od wsD := ⟨blkB, hmB, hfB, hcanonB⟩
  obtain ⟨lcLoop, mLoop, blkALoop, hLoopExs, h0L, h1L, h3L, h4L, h5L, h6L,
      h7L, hmAL, hfAL, hBLoop, hframeLoop⟩ :=
    ssub_loop_correct bn on bd od wsN wsD y words bits
      hDisj hwordA hwordB hyLoop hDne hbits32 hwords31 hwa31
      wsN.length 0 lc5 m blkA m (by omega) h0_5 h1_5 h3_5 h4_5 h5_5
      h6_5 h7_5 hmA hfA0 hDAt (MemFrame.refl m bn on)
  let rawList := subRaw wsN y wsN.length ++ wsN.drop wsN.length
  have hfl0 : frameLocals Gen.tg3json__bn_norm.params [.ptr bn on] 0 =
      some (.ptr bn on) := by
    simp [Gen.tg3json__bn_norm, frameLocals]
  obtain ⟨lcNorm, mNorm, hNormBody, hLcNorm, blkNorm, hmNorm, hfNorm,
      hvalNorm, hframeNorm⟩ :=
    tg3json__bn_norm_core (lc := frameLocals Gen.tg3json__bn_norm.params
        [.ptr bn on]) (m := mLoop) (ro := false) (b := bn) (o := on)
      (blk := blkALoop) (ws := rawList) hfl0 hmAL hfAL rfl
  have hargsNorm : EvArgs Gen.prog ⟨lcLoop, mLoop, false⟩ [.var 0]
      [.ptr bn on] :=
    EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lcLoop, mLoop, false⟩)
      (i := 0) h0L) EvArgs.nil
  have hcall : ExS Gen.prog ⟨lcLoop, mLoop, false⟩
      (.call none 83 [(.var 0)]) .normal ⟨lcLoop, mNorm, false⟩ :=
    ExS.call (p := Gen.prog) (f := 83) (args := [.var 0])
      (vs := [.ptr bn on]) (fn := Gen.tg3json__bn_norm)
      hargsNorm (by rfl) (by rfl) hNormBody (Or.inl rfl)
  have hSet7Loop := ExS.seq hSet7 hLoopExs
  have hSet7LoopCall := ExS.seq hSet7Loop hcall
  have hSet6Tail := ExS.seq hSet6 hSet7LoopCall
  have hSet5Tail := ExS.seq hSet5 hSet6Tail
  have hSet4Tail := ExS.seq hSet4 hSet5Tail
  have hBodyStmt : ExS Gen.prog ⟨lc, m, false⟩ ssubBodyStmt .normal
      ⟨lcLoop, mNorm, false⟩ := by
    unfold ssubBodyStmt
    exact ExS.seq hSet3 hSet4Tail
  have hwordY : ∀ w ∈ y, w < 4294967296 := by
    intro w hw
    dsimp [y] at hw
    exact shiftLimbList_lt wsD k hwordB w hw
  have hyVal : bnVal y = bnVal wsD * 2 ^ k := by
    dsimp [y]
    exact shiftLimbList_val wsD k hwordB
  have hgeY : bnVal y ≤ bnVal wsN := by rw [hyVal]; exact hge
  have hyLt : bnVal y < 4294967296 ^ wsN.length :=
    Nat.lt_of_le_of_lt hgeY (bnVal_lt_pow_len hwordA)
  have hprefix : bnVal (y.take wsN.length) = bnVal y :=
    bnVal_take_eq_of_lt_pow y wsN.length hyLt
  have hfinalRaw := subRaw_final wsN y hwordA hwordY hgeY hprefix
  have hdropNil : wsN.drop wsN.length = [] :=
    List.drop_eq_nil_of_le (Nat.le_refl _)
  have hvalFinal : bnVal (trimZeros rawList) =
      bnVal wsN - bnVal wsD * 2 ^ k := by
    rw [hvalNorm]
    dsimp [rawList]
    rw [hdropNil, List.append_nil, hfinalRaw.2, hyVal]
  have hAtFinal : BnAt mNorm bn on (trimZeros rawList) :=
    ⟨blkNorm, hmNorm, hfNorm, trimZeros_canon rawList⟩
  have hBfinal : BnAt mNorm bd od wsD := hBLoop.preserve hframeNorm hDisj
  have hframeFinal : MemFrame m mNorm bn on :=
    sxl_MemFrame_trans hframeLoop hframeNorm
  refine ⟨lcLoop, mNorm, trimZeros rawList, ?_, hAtFinal, hvalFinal,
    hBfinal, hframeFinal⟩
  rw [ssub_body_eq]
  exact hBodyStmt

theorem tg3json__bn_sub_shl_correct
    (lc : Locals) (m : Mem) (ro : Bool) (bn on bd od : Nat)
    (wsN wsD : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr bn on))
    (h1 : lc 1 = some (.ptr bd od))
    (h2 : lc 2 = some (.int IntTy.i32 k))
    (hN : BnAt m bn on wsN) (hD : BnAt m bd od wsD)
    (hDisj : BnDisj bn on bd od) (hDne : wsD ≠ []) (hk : k < 64)
    (hge : bnVal wsD * 2 ^ k ≤ bnVal wsN) (hro : ro = false) :
    ∃ lc' m' wsN',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_sub_shl.body .normal
        ⟨lc', m', ro⟩ ∧
      BnAt m' bn on wsN' ∧
      bnVal wsN' = bnVal wsN - bnVal wsD * 2 ^ k ∧
      BnAt m' bd od wsD ∧ MemFrame m m' bn on :=
  tg3json__bn_sub_shl_general lc m ro bn on bd od wsN wsD k h0 h1 h2 hN hD
    hDisj (fun _ => hDne) hk hge hro

end GlTF.C.Proofs
