/-
  T4: left shift of a `tg3json__bn`.

  This file proves `tg3json__bn_shl` (Gen fid 89) correct against the
  mathematical value `bnVal`, together with the pure limb-level specification
  `bnShlLimbs` of the shifted, normalised limb list.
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
    (`bits < 32`) and threading `carry` from the previous limb.  The final
    carry is included only when nonzero, matching the C code's conditional
    top-limb store. -/
def coreShlBits : List Nat → Nat → Nat → List Nat
  | [], _bits, carry => if carry = 0 then [] else [carry]
  | w :: ws, bits, carry =>
      (((w * 2 ^ bits) % 4294967296) + carry) ::
        coreShlBits ws bits (w / 2 ^ (32 - bits))

/-- Carry out of the top limb when shifting by `bits`. -/
def coreShlTopCarry (ws : List Nat) (bits : Nat) : Nat :=
  match ws.getLast? with
  | none => 0
  | some w => w / 2 ^ (32 - bits)

/-- Carry into limb `k` (0-based) when shifting `ws` by `bits`. -/
def coreShlCarryAt (ws : List Nat) (bits k : Nat) : Nat :=
  if k = 0 then 0 else ws.getD (k - 1) 0 / 2 ^ (32 - bits)

/-- Canonical little-endian limbs of `bnVal ws * 2^k` as produced by
    `tg3json__bn_shl` (word shift, bit shift, then normalisation). -/
def bnShlLimbs (ws : List Nat) (k : Nat) : List Nat :=
  trimZeros (List.replicate (k / 32) 0 ++ coreShlBits ws (k % 32) 0)

theorem coreShlBits_step_spec (w bits carry : Nat) (hbits : bits < 32)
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
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hlow]; exact hout
  · rw [hqeq]; exact hqr
  · rw [hlow, hsum, hqeq]
    ac_rfl

theorem coreShlBits_spec (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32)
    (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    bnVal (coreShlBits ws bits carry) = bnVal ws * 2 ^ bits + carry ∧
    (∀ v ∈ coreShlBits ws bits carry, v < 4294967296) := by
  induction ws generalizing carry with
  | nil =>
    by_cases hc : carry = 0
    · subst hc
      simp [coreShlBits]
    · have hsf : coreShlBits [] bits carry = [carry] := by simp [coreShlBits, hc]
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
    obtain ⟨hlt, hcarry', hval⟩ := coreShlBits_step_spec w bits carry hbits hw hcarry
    have ih' := ih (w / 2 ^ (32 - bits)) hws' hcarry'
    constructor
    · change bnVal (coreShlBits (w :: ws) bits carry) = _
      simp only [coreShlBits, bnVal_cons]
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
      simp only [coreShlBits] at hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst hv; exact hlt
      · exact ih'.2 v hv

theorem coreShlBits_val (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    bnVal (coreShlBits ws bits carry) = bnVal ws * 2 ^ bits + carry :=
  (coreShlBits_spec ws bits carry hbits hws hcarry).1

theorem coreShlBits_lt (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    ∀ v ∈ coreShlBits ws bits carry, v < 4294967296 :=
  (coreShlBits_spec ws bits carry hbits hws hcarry).2

theorem coreShlBits_length_cons (w : Nat) (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hw : w < 4294967296)
    (hws : ∀ v ∈ ws, v < 4294967296) :
    (coreShlBits (w :: ws) bits carry).length =
      (w :: ws).length +
        (if coreShlTopCarry (w :: ws) bits = 0 then 0 else 1) := by
  induction ws generalizing w carry with
  | nil =>
    have htop : coreShlTopCarry [w] bits = w / 2 ^ (32 - bits) := by
      simp [coreShlTopCarry]
    by_cases hc : w / 2 ^ (32 - bits) = 0
    · simp [coreShlBits, hc, htop]
    · simp [coreShlBits, hc, htop]
  | cons w2 ws ih =>
    have hw2 : w2 < 4294967296 := hws w2 (by simp)
    have hws2 : ∀ v ∈ ws, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have htop : coreShlTopCarry (w :: w2 :: ws) bits =
        coreShlTopCarry (w2 :: ws) bits := by
      simp [coreShlTopCarry, List.getLast?_cons]
    rw [show coreShlBits (w :: w2 :: ws) bits carry =
      (((w * 2 ^ bits) % 4294967296) + carry) ::
        coreShlBits (w2 :: ws) bits (w / 2 ^ (32 - bits)) from rfl]
    simp only [List.length_cons]
    have hrec := ih w2 (w / 2 ^ (32 - bits)) hw2 hws2
    rw [hrec, htop]
    simp only [List.length_cons]
    omega

theorem coreShlBits_length_any (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ v ∈ ws, v < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    (coreShlBits ws bits carry).length ≤
      ws.length + (if ws = [] then (if carry = 0 then 0 else 1) else
        (if coreShlTopCarry ws bits = 0 then 0 else 1)) := by
  cases ws with
  | nil =>
    simp only [coreShlBits]
    by_cases hc : carry = 0
    · simp [hc]
    · simp [hc]
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hlen := coreShlBits_length_cons w rest bits carry hbits hw hws'
    simp only [List.cons_ne_nil, if_false]
    omega

theorem bshl_bnVal_replicate_zero (q : Nat) :
    bnVal (List.replicate q 0) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ, bnVal_cons, ih, Nat.mul_zero, Nat.add_zero]

theorem bshl_mul_pow_mod (w b : Nat) (hb : b < 32) :
    (w * 2 ^ b) % 4294967296 = (w % 2 ^ (32 - b)) * 2 ^ b := by
  have hden : 2 ^ (32 - b) * 2 ^ b = 4294967296 := by
    rw [← Nat.pow_add]
    have hexp : 32 - b + b = 32 := by omega
    rw [hexp]
  rw [← hden, Nat.mul_mod_mul_right]

theorem bshl_or_add_lt (w carry bits : Nat) (hbits : bits < 32)
    (hw : w < 4294967296) (hcarry : carry < 2 ^ bits) :
    (Nat.lor ((w * 2 ^ bits) % 4294967296) carry =
        ((w * 2 ^ bits) % 4294967296) + carry) ∧
      (((w * 2 ^ bits) % 4294967296) + carry < 4294967296) := by
  have hlow := bshl_mul_pow_mod w bits hbits
  have hdivpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
  have hpow : (2 : Nat) ^ (32 - bits) * 2 ^ bits = 4294967296 := by
    rw [← Nat.pow_add, show (32 - bits) + bits = 32 by omega]
  have hr : w % 2 ^ (32 - bits) < 2 ^ (32 - bits) := Nat.mod_lt w hdivpos
  have hpowpos : 0 < (2 : Nat) ^ bits := Nat.pow_pos (by decide)
  have hbound : (w % 2 ^ (32 - bits)) * 2 ^ bits < 4294967296 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hr hpowpos
    calc (w % 2 ^ (32 - bits)) * 2 ^ bits
        < 2 ^ (32 - bits) * 2 ^ bits := hmul
      _ = 4294967296 := hpow
  have hsum_le : (w % 2 ^ (32 - bits)) * 2 ^ bits + 2 ^ bits ≤ 4294967296 := by
    have hle' : w % 2 ^ (32 - bits) + 1 ≤ 2 ^ (32 - bits) := by omega
    have hm := Nat.mul_le_mul_right (2 ^ bits) hle'
    rw [Nat.add_mul, Nat.one_mul, hpow] at hm
    exact hm
  have hor : Nat.lor ((w * 2 ^ bits) % 4294967296) carry =
      ((w * 2 ^ bits) % 4294967296) + carry := by
    rw [hlow]
    rw [Nat.mul_comm (w % 2 ^ (32 - bits)) (2 ^ bits)]
    exact (Nat.two_pow_add_eq_or_of_lt hcarry (w % 2 ^ (32 - bits))).symm
  have hsum : (w * 2 ^ bits) % 4294967296 + carry < 4294967296 := by
    rw [hlow]
    omega
  exact ⟨hor, hsum⟩

theorem bshl_bnVal_append_zero_words (words : Nat) (ws : List Nat) :
    bnVal (List.replicate words 0 ++ ws) =
      4294967296 ^ words * bnVal ws := by
  rw [bnVal_append, bshl_bnVal_replicate_zero, Nat.zero_add, List.length_replicate]

theorem bnShlLimbs_val (ws : List Nat) (k : Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    bnVal (bnShlLimbs ws k) = bnVal ws * 2 ^ k := by
  unfold bnShlLimbs
  rw [bnVal_trimZeros]
  rw [bshl_bnVal_append_zero_words]
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hcarry : 0 < (2 : Nat) ^ (k % 32) := Nat.pow_pos (by decide)
  have hval := coreShlBits_val ws (k % 32) 0 hbits hws hcarry
  rw [hval, Nat.add_zero]
  have hk : 32 * (k / 32) + k % 32 = k := Nat.div_add_mod k 32
  have hpowleft : (4294967296 : Nat) ^ (k / 32) = 2 ^ (32 * (k / 32)) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_mul]
  rw [hpowleft]
  calc (2 : Nat) ^ (32 * (k / 32)) * (bnVal ws * 2 ^ (k % 32))
      = bnVal ws * (2 ^ (32 * (k / 32)) * 2 ^ (k % 32)) := by ac_rfl
    _ = bnVal ws * 2 ^ (32 * (k / 32) + k % 32) := by rw [← Nat.pow_add]
    _ = bnVal ws * 2 ^ k := by rw [hk]

theorem bnShlLimbs_canon (ws : List Nat) (k : Nat) :
    BnCanon (bnShlLimbs ws k) :=
  trimZeros_canon _

theorem trimZeros_length_le (ws : List Nat) :
    (trimZeros ws).length ≤ ws.length := by
  induction ws with
  | nil => simp [trimZeros]
  | cons w rest ih =>
    have hstep : trimZeros (w :: rest) =
        if trimZeros rest = [] ∧ w = 0 then [] else w :: trimZeros rest := rfl
    rw [hstep]
    by_cases h : trimZeros rest = [] ∧ w = 0
    · rw [if_pos h]; simp
    · rw [if_neg h]; simp only [List.length_cons]; omega

theorem coreShlTopCarry_zero_of_b0 {ws : List Nat}
    (hws : ∀ v ∈ ws, v < 4294967296) :
    coreShlTopCarry ws 0 = 0 := by
  unfold coreShlTopCarry
  cases hlast : ws.getLast? with
  | none => simp
  | some w =>
    have hw : w ∈ ws := List.mem_of_getLast? hlast
    have hlt : w < 2 ^ 32 := by
      have := hws w hw
      simpa using this
    simp only
    rw [show 32 - 0 = 32 by rfl, Nat.div_eq_of_lt hlt]

theorem bnShlLimbs_length_le (ws : List Nat) (k : Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    (bnShlLimbs ws k).length ≤
      ws.length + k / 32 + (if k % 32 = 0 then 0 else 1) := by
  unfold bnShlLimbs
  have htrim : (trimZeros (List.replicate (k / 32) 0 ++
      coreShlBits ws (k % 32) 0)).length ≤
      (List.replicate (k / 32) 0 ++ coreShlBits ws (k % 32) 0).length :=
    trimZeros_length_le _
  rw [List.length_append, List.length_replicate] at htrim
  have hbits : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hcarry : (0 : Nat) < 2 ^ (k % 32) := Nat.pow_pos (by decide)
  have htop_le : (if coreShlTopCarry ws (k % 32) = 0 then 0 else 1) ≤
      (if k % 32 = 0 then 0 else 1) := by
    by_cases hb0 : k % 32 = 0
    · have htop0 : coreShlTopCarry ws (k % 32) = 0 := by
        simpa [hb0] using coreShlTopCarry_zero_of_b0 (ws := ws) hws
      rw [if_pos htop0, if_pos hb0]
      exact Nat.zero_le 0
    · by_cases htop : coreShlTopCarry ws (k % 32) = 0 <;> simp [hb0, htop]
  cases ws with
  | nil =>
    have hcb : coreShlBits [] (k % 32) 0 = [] := by simp [coreShlBits]
    rw [show List.replicate (k / 32) 0 ++ coreShlBits [] (k % 32) 0 =
      List.replicate (k / 32) 0 by rw [hcb, List.append_nil]]
    simp only [List.length_nil, Nat.zero_add]
    have htrim2 := trimZeros_length_le (List.replicate (k / 32) 0)
    rw [List.length_replicate] at htrim2
    by_cases hb0 : k % 32 = 0 <;> simp [hb0] <;> omega
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hlen := coreShlBits_length_cons w rest (k % 32) 0 hbits hw hws'
    have hlen' : (coreShlBits (w :: rest) (k % 32) 0).length ≤
        (w :: rest).length + (if k % 32 = 0 then 0 else 1) := by
      rw [hlen]
      exact Nat.add_le_add_left htop_le _
    omega

theorem trimZeros_replicate_zero (n : Nat) :
    trimZeros (List.replicate n 0) = [] := by
  induction n with
  | zero => simp [trimZeros]
  | succ n ih =>
    rw [List.replicate_succ, trimZeros]
    simp [ih]

theorem bnShlLimbs_nil (k : Nat) : bnShlLimbs [] k = [] := by
  unfold bnShlLimbs
  have hcb : coreShlBits [] (k % 32) 0 = [] := by simp [coreShlBits]
  rw [hcb, List.append_nil]
  exact trimZeros_replicate_zero _


/-! ## Limb-range memory relation -/

/-- A consecutive list of limb fields starting at limb index `start`. -/
def BnRange (blk : Block) (o start : Nat) : List Nat → Prop
  | [] => True
  | v :: vs => Fld32 blk (o + 4 * start) v ∧ BnRange blk o (start + 1) vs

theorem BnRange.nil (blk : Block) (o start : Nat) : BnRange blk o start [] := trivial

theorem BnRange.get {blk : Block} {o start : Nat} {vals : List Nat}
    (hr : BnRange blk o start vals) {k : Nat} (hk : k < vals.length) :
    Fld32 blk (o + 4 * (start + k)) vals[k] := by
  induction vals generalizing start k with
  | nil => simp at hk
  | cons v vs ih =>
    cases k with
    | zero =>
      simp only [List.length_cons] at hk
      simpa using hr.1
    | succ k' =>
      have hk' : k' < vs.length := by simp at hk; omega
      have ht := ih hr.2 hk'
      have hoff : o + 4 * (start + Nat.succ k') =
          o + 4 * ((start + 1) + k') := by omega
      rw [hoff]
      simpa using ht

theorem BnRange.splice_outside {blk : Block} {o start p v : Nat} {vals : List Nat}
    (hr : BnRange blk o start vals)
    (hout : p < start ∨ start + vals.length ≤ p)
    (hqlen : (o + 4 * p) + (encodeLE 4 v).length ≤ blk.length) :
    BnRange (splice blk (o + 4 * p) (encodeLE 4 v)) o start vals := by
  induction vals generalizing start with
  | nil => trivial
  | cons x xs ih =>
    have hle := encodeLE_length 4 v
    constructor
    · refine Fld32.splice_other (hf := hr.1) (hl := hqlen) ?_
      rcases hout with hlt | hge
      · right; omega
      · left; simp at hge; omega
    · have hout' : p < start + 1 ∨ (start + 1) + xs.length ≤ p := by
        rcases hout with hlt | hge
        · left; omega
        · right; simp at hge ⊢; omega
      exact ih hr.2 hout'

theorem BnRange.splice_head {blk : Block} {o start v : Nat} {vals : List Nat}
    (hr : BnRange blk o (start + 1) vals) (hv : v < 4294967296)
    (hbound : o + 4 * start + 4 ≤ blk.length) :
    BnRange (splice blk (o + 4 * start) (encodeLE 4 v)) o start (v :: vals) := by
  have hle := encodeLE_length 4 v
  have hqlen : (o + 4 * start) + (encodeLE 4 v).length ≤ blk.length := by omega
  refine ⟨Fld32.splice_same hbound hv, ?_⟩
  exact hr.splice_outside (p := start) (v := v) (Or.inl (by omega)) hqlen

theorem BnRange.splice_append_one {blk : Block} {o start v : Nat} {vals : List Nat}
    (hr : BnRange blk o start vals) (hv : v < 4294967296)
    (hbound : o + 4 * (start + vals.length) + 4 ≤ blk.length) :
    BnRange (splice blk (o + 4 * (start + vals.length)) (encodeLE 4 v))
      o start (vals ++ [v]) := by
  induction vals generalizing start with
  | nil =>
    have hle := encodeLE_length 4 v
    have hbs : o + 4 * (start + 0) + 4 ≤ blk.length := by simpa using hbound
    have hf := Fld32.splice_same (blk := blk) (o := o + 4 * (start + 0))
      (v := v) hbs hv
    have hoff : o + 4 * (start + 0) = o + 4 * start := by omega
    rw [hoff] at hf
    exact ⟨hf, trivial⟩
  | cons x xs ih =>
    have hle := encodeLE_length 4 v
    have hqlen : (o + 4 * (start + (xs.length + 1))) + (encodeLE 4 v).length ≤
        blk.length := by
      simp at hbound ⊢; omega
    constructor
    · refine Fld32.splice_other (hf := hr.1) (hl := hqlen) ?_
      left
      simp only [List.length_cons]
      omega
    · have hb' : o + 4 * ((start + 1) + xs.length) + 4 ≤ blk.length := by
        simp only [List.length_cons] at hbound
        rw [show start + 1 + xs.length = start + (xs.length + 1) by omega]
        exact hbound
      have htail := ih hr.2 hb'
      have hoff : o + 4 * (start + (x :: xs).length) =
          o + 4 * ((start + 1) + xs.length) := by
        simp only [List.length_cons]; omega
      rw [hoff]
      exact htail

theorem BnRange.append {blk : Block} {o start : Nat} {a b : List Nat}
    (ha : BnRange blk o start a) (hb : BnRange blk o (start + a.length) b) :
    BnRange blk o start (a ++ b) := by
  induction a generalizing start with
  | nil => simpa using hb
  | cons x xs ih =>
    constructor
    · exact ha.1
    · have hb' : BnRange blk o ((start + 1) + xs.length) b := by
        have hoff : start + (x :: xs).length = (start + 1) + xs.length := by
          simp; omega
        rwa [hoff] at hb
      simpa using ih ha.2 hb'

theorem BnRange.take {blk : Block} {o start : Nat} {vals : List Nat}
    (hr : BnRange blk o start vals) (k : Nat) :
    BnRange blk o start (vals.take k) := by
  induction vals generalizing start k with
  | nil => simpa using (BnRange.nil blk o start)
  | cons v vs ih =>
    cases k with
    | zero => simpa using (BnRange.nil blk o start)
    | succ k' =>
      simp only [List.take_succ_cons]
      exact ⟨hr.1, ih hr.2 k'⟩

theorem BnRange.toBnBody {blk : Block} {o : Nat} {vals : List Nat}
    (hr : BnRange blk o 0 vals) (hsize : o + bnStructSize ≤ blk.length)
    (hlen : vals.length ≤ bnCapLimbs)
    (hwords : ∀ v ∈ vals, v < 4294967296) :
    BnBody blk o vals := by
  refine ⟨hsize, hlen, ?_, ?_⟩
  · intro i hi
    exact hwords vals[i] (List.getElem_mem hi)
  · intro i hi
    have h := hr.get hi
    simpa using h

theorem BnFields.toRange {blk : Block} {o : Nat} {ws : List Nat}
    (hf : BnFields blk o ws) {start : Nat} {l : List Nat}
    (hlen : start + l.length ≤ ws.length)
    (hval : ∀ k (hk : k < l.length), l[k] = ws[start + k]) :
    BnRange blk o start l := by
  induction l generalizing start with
  | nil => trivial
  | cons v vs ih =>
    constructor
    · have hstart : start < ws.length := by
        simp only [List.length_cons] at hlen; omega
      have hfld := hf.1.2.2.2 start hstart
      have hv : v = ws[start] := by
        have h := hval 0 (by simp)
        simpa using h
      rw [hv]
      simpa using hfld
    · refine ih (start := start + 1) ?_ ?_
      · have h := hlen
        simp only [List.length_cons] at h
        omega
      · intro k hk
        have h := hval (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have harg : start + (k + 1) = (start + 1) + k := by omega
        simpa [harg] using h

theorem BnFields.toRangeSelf {blk : Block} {o : Nat} {ws : List Nat}
    (hf : BnFields blk o ws) : BnRange blk o 0 ws :=
  hf.toRange (start := 0) (l := ws)
    (by simpa using Nat.le_refl ws.length)
    (by intro k hk; simp)

/-! ## Frame transitivity -/

theorem BlockSameOutside.trans {blk1 blk2 blk3 : Block} {lo hi : Nat}
    (h12 : BlockSameOutside blk1 blk2 lo hi)
    (h23 : BlockSameOutside blk2 blk3 lo hi) :
    BlockSameOutside blk1 blk3 lo hi := by
  refine ⟨h23.1.trans h12.1, ?_⟩
  intro j hj
  rw [h23.2 j hj, h12.2 j hj]

theorem MemFrame.trans {m1 m2 m3 : Mem} {b o : Nat}
    (h12 : MemFrame m1 m2 b o) (h23 : MemFrame m2 m3 b o) :
    MemFrame m1 m3 b o := by
  obtain ⟨hoth12, hfr12⟩ := h12
  obtain ⟨hoth23, hfr23⟩ := h23
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hoth23 x hx, hoth12 x hx]
  · intro blk hm
    obtain ⟨blk2, hm2, hs12⟩ := hfr12 blk hm
    obtain ⟨blk3, hm3, hs23⟩ := hfr23 blk2 hm2
    exact ⟨blk3, hm3, hs12.trans hs23⟩


/-! ## Semantic shapes of `tg3json__bn_shl` -/

def bshlLenExpr : Expr := .load (.int IntTy.i32) (.field (.var 0) 736)

def bshlDecrExpr (j : Nat) : Expr :=
  .cast IntTy.i32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var j))
    (.const (.int IntTy.i32 1)))

def bshlLoop0Body : Stmt :=
  .ite (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
    (.store (.int IntTy.u32)
      (.index (.field (.var 0) 0)
        (.bin .add (some IntTy.i32) (.var 4) (.var 2)) 4)
      (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
    .brk

theorem bshl_loop0_eq :
    Gen.tg3json__bn_shl_loop0 = .loop bshlLoop0Body (.set 4 (bshlDecrExpr 4)) := rfl

def bshlLoop1Body : Stmt :=
  .ite (.bin .lt (some IntTy.i32) (.var 4) (.var 2))
    (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
      (.const (.int IntTy.u32 0)))
    .brk

theorem bshl_loop1_eq :
    Gen.tg3json__bn_shl_loop1 = .loop bshlLoop1Body (.set 4 (bnIncExpr 4)) := rfl

def bshlLoop2Body : Stmt :=
  .ite (.bin .lt (some IntTy.i32) (.var 4) (.load (.int IntTy.i32) (.field (.var 0) 736)))
    (.seq (.set 6 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
      (.seq
        (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
          (.bin .bor (some IntTy.u32)
            (.bin .shl (some IntTy.u32) (.var 6) (.var 3))
            (.var 5)))
        (.set 5 (.bin .shr (some IntTy.u32) (.var 6)
          (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))))))
    .brk

theorem bshl_loop2_eq :
    Gen.tg3json__bn_shl_loop2 = .loop bshlLoop2Body (.set 4 (bnIncExpr 4)) := rfl

def bshlEarlyCond : Expr :=
  .lor (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
    (.bin .eq (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 0)))

def bshlRetOne : Stmt := .ret (some (.const (.int IntTy.i32 1)))
def bshlRetZero : Stmt := .ret (some (.const (.int IntTy.i32 0)))

def bshlEarlyStmt : Stmt := .ite bshlEarlyCond bshlRetOne .skip

def bshlBitCapCond : Expr :=
  .bin .gt (some IntTy.i32)
    (.bin .add (some IntTy.i32) (.call 87 [(.var 0)]) (.var 1))
    (.bin .mul (some IntTy.i32) (.const (.int IntTy.i32 184))
      (.const (.int IntTy.i32 32)))

def bshlBitCapStmt : Stmt := .ite bshlBitCapCond bshlRetZero .skip

def bshlCondBitSet : Expr :=
  .cond (.bin .ne (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
    (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))

def bshlLimbCapCond : Expr :=
  .bin .gt (some IntTy.i32)
    (.bin .add (some IntTy.i32)
      (.bin .add (some IntTy.i32) bshlLenExpr (.var 2))
      bshlCondBitSet)
    (.const (.int IntTy.i32 184))

def bshlLimbCapStmt : Stmt := .ite bshlLimbCapCond bshlRetZero .skip

def bshlL0Init : Stmt :=
  .set 4 (.bin .sub (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 1)))

def bshlL1Init : Stmt := .set 4 (.const (.int IntTy.i32 0))

def bshlStoreLenPlusWords : Stmt :=
  .store (.int IntTy.i32) (.field (.var 0) 736)
    (.cast IntTy.i32
      (.bin .add (some IntTy.i32)
        (.cast IntTy.i32 bshlLenExpr)
        (.cast IntTy.i32 (.var 2))))

def bshlWordsStmt : Stmt :=
  .ite (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
    (.seq (.seq bshlL0Init Gen.tg3json__bn_shl_loop0)
      (.seq (.seq bshlL1Init Gen.tg3json__bn_shl_loop1)
        bshlStoreLenPlusWords))
    .skip

def bshlCarryCond : Expr :=
  .bin .ne (some IntTy.u32) (.var 5) (.const (.int IntTy.u32 0))

def bshlStoreTop : Stmt :=
  .store (.int IntTy.u32) (.index (.field (.var 0) 0) bshlLenExpr 4) (.var 5)

def bshlIncLen : Stmt :=
  .store (.int IntTy.i32) (.field (.var 0) 736)
    (.cast IntTy.i32
      (.bin .add (some IntTy.i32)
        (.cast IntTy.i32 bshlLenExpr)
        (.const (.int IntTy.i32 1))))

def bshlBitsStmt : Stmt :=
  .ite (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
    (.seq (.set 5 (.const (.int IntTy.u32 0)))
      (.seq (.seq (.set 4 (.var 2)) Gen.tg3json__bn_shl_loop2)
        (.ite bshlCarryCond (.seq bshlStoreTop bshlIncLen) .skip)))
    .skip

def bshlTailStmt : Stmt := .seq (.call none 83 [(.var 0)]) bshlRetOne

def bshlBodyStmt : Stmt :=
  .seq bshlEarlyStmt
    (.seq bshlBitCapStmt
      (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
        (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
          (.seq bshlLimbCapStmt
            (.seq bshlWordsStmt
              (.seq bshlBitsStmt bshlTailStmt))))))

theorem bshl_body_eq : Gen.tg3json__bn_shl.body = bshlBodyStmt := rfl


/-! ## Evaluation and memory helpers -/

theorem bshl_bnBitLen_le {ws : List Nat}
    (hlen : ws.length ≤ bnCapLimbs)
    (hwords : ∀ w ∈ ws, w < 4294967296) :
    bnBitLen ws ≤ bnCapBits := by
  unfold bnBitLen bnCapBits bnCapLimbs at *
  cases hlast : ws.getLast? with
  | none => simp
  | some w =>
    have hwmem : w ∈ ws := List.mem_of_getLast? hlast
    have hw := wordBitLen_le_32 (hwords w hwmem)
    have hpos : 1 ≤ ws.length := by
      cases ws with
      | nil => simp at hlast
      | cons _ _ => simp
    simp only
    omega

theorem bshl_evLoadLimb {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat}
    {blk : Block} {idxE : Expr} {c v : Nat}
    (hm : m b = some blk)
    (hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o))
    (hidx : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 c))
    (hc31 : c < 2147483648)
    (hf : Fld32 blk (o + 4 * c) v) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.load (.int IntTy.u32) (.index (.field (.var 0) 0) idxE 4))
      (.int IntTy.u32 v) := by
  have hbfield := hf.1
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.field (.var 0) 0) idxE 4) (.ptr b (o + 4 * c)) :=
    evIndexI32_4 hbase hidx hc31 hm (by omega)
  exact evLoadU32Fld hptr hm hf

theorem bshl_exsStoreLimb {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat}
    {blk : Block} {idxE valE : Expr} {c v : Nat}
    (hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o))
    (hidx : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 c))
    (hc31 : c < 2147483648)
    (hval : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.u32 v))
    (hro : ro = false) (hm : m b = some blk)
    (hbound : o + 4 * c + 4 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.u32) (.index (.field (.var 0) 0) idxE 4) valE) .normal
      ⟨lc, m.upd b (splice blk (o + 4 * c) (encodeLE 4 v)), ro⟩ :=
  exsBnStoreLimb hbase hidx hc31 hval hro hm hbound

theorem bshl_evLen {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat}
    {blk : Block} {len : Nat}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) len) :
    EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr (.int IntTy.i32 len) := by
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 736) (.ptr b (o + 736)) :=
    evFieldPtr lc m ro 0 b o blk h0 hm 736 (by
      simp only [bnStructSize] at hsize; omega)
  have hlenf' : Fld32 blk (o + 736) len := by simpa [bnLenOff] using hlenf
  exact evLoadI32Fld hptr hm hlenf'

theorem bshl_exsStoreLen {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat}
    {blk : Block} {valE : Expr} {len : Nat}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hval : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.i32 len))
    (hro : ro = false) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.i32) (.field (.var 0) 736) valE) .normal
      ⟨lc, m.upd b (splice blk (o + bnLenOff) (encodeLE 4 len)), ro⟩ := by
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 736)
      (.ptr b (o + bnLenOff)) := by
    have h := evFieldPtr lc m ro 0 b o blk h0 hm 736 (by
      simp only [bnStructSize] at hsize; omega)
    simpa [bnLenOff] using h
  have hq : o + bnLenOff + 4 ≤ blk.length := by
    simp only [bnStructSize, bnLenOff] at hsize ⊢; omega
  exact exsStoreI32At hptr hval hro hm hq

theorem Fld32.spliceLimb_len {blk : Block} {o p v len : Nat}
    (hlenf : Fld32 blk (o + bnLenOff) len) (hp : p < bnCapLimbs)
    (hqlen : (o + 4 * p) + (encodeLE 4 v).length ≤ blk.length) :
    Fld32 (splice blk (o + 4 * p) (encodeLE 4 v)) (o + bnLenOff) len := by
  refine hlenf.splice_other hqlen ?_
  right
  have hle := encodeLE_length 4 v
  simp only [bnLenOff, bnCapLimbs] at hp ⊢
  omega

theorem bshl_evDecr_pos {lc : Locals} {m : Mem} {ro : Bool} {j i : Nat}
    (hj : lc j = some (.int IntTy.i32 i)) (hi : i < 2147483648) (hpos : 0 < i) :
    EvE Gen.prog ⟨lc, m, ro⟩ (bshlDecrExpr j) (.int IntTy.i32 (i - 1)) := by
  have hvar : EvE Gen.prog ⟨lc, m, ro⟩ (.var j) (.int IntTy.i32 i) := EvE.var hj
  have hcj : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var j))
      (.int IntTy.i32 i) :=
    EvE.cast hvar (evalCast_i32_i32_lt i hi)
  have hone : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.i32 1))
      (.int IntTy.i32 1) := EvE.const _
  have hsub : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var j))
        (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (i - 1)) :=
    EvE.bin hcj hone (bnEvalBin_sub_i32 i 1 hi (by decide) (by omega))
  exact EvE.cast hsub (evalCast_i32_i32_lt (i - 1) (by omega))

theorem bshl_evDecr_zero {lc : Locals} {m : Mem} {ro : Bool} {j : Nat}
    (hj : lc j = some (.int IntTy.i32 0)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (bshlDecrExpr j) (.int IntTy.i32 4294967295) := by
  have hvar : EvE Gen.prog ⟨lc, m, ro⟩ (.var j) (.int IntTy.i32 0) := EvE.var hj
  have hcj : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var j))
      (.int IntTy.i32 0) :=
    EvE.cast hvar (evalCast_i32_i32_lt 0 (by decide))
  have hone : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.i32 1))
      (.int IntTy.i32 1) := EvE.const _
  have hsub : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var j))
        (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 4294967295) :=
    EvE.bin hcj hone bnEvalBin_sub_i32_zero_one
  exact EvE.cast hsub bnCast_i32_i32_neg1


/-! ## Loop 0: word copy (descending) -/

theorem bshl_loop0_stop (ro : Bool) (lc : Locals) (m : Mem)
    (h4 : lc 4 = some (.int IntTy.i32 4294967295)) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop0 .normal
        ⟨lc', m, ro⟩ ∧ lc' = lc := by
  have hge : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
      (boolVal false) :=
    EvE.bin (EvE.var h4) (EvE.const (.int IntTy.i32 0))
      bnEvalBin_ge_i32_neg1_zero
  have hbrk : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (.store (.int IntTy.u32)
          (.index (.field (.var 0) 0)
            (.bin .add (some IntTy.i32) (.var 4) (.var 2)) 4)
          (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
        .brk) .brk ⟨lc, m, ro⟩ :=
    ExS.ite (bc := false) hge (truthy_boolVal false) ExS.brk
  refine ⟨lc, ?_, rfl⟩
  rw [bshl_loop0_eq]
  exact ExS.loop_brk hbrk

theorem bshl_loop0_iter
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hcapw : ws.length + words ≤ bnCapLimbs) (hwords_pos : 0 < words)
    (c : Nat) (hc : c < ws.length) (lc : Locals) (m : Mem) (blk : Block)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h4 : lc 4 = some (.int IntTy.i32 c))
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) ws.length)
    (hpref : BnRange blk o 0 (ws.take (c + 1)))
    (hcopy : BnRange blk o (c + 1 + words) (ws.drop (c + 1)))
    (hframe : MemFrame orig m b o) :
    ∃ m1 : Mem,
      ExS Gen.prog ⟨lc, m, ro⟩
        (.ite (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
          (.store (.int IntTy.u32)
            (.index (.field (.var 0) 0)
              (.bin .add (some IntTy.i32) (.var 4) (.var 2)) 4)
            (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
          .brk) .normal ⟨lc, m1, ro⟩ ∧
      MemFrame orig m1 b o ∧
      ∃ blk1 : Block, m1 b = some blk1 ∧ o + bnStructSize ≤ blk1.length ∧
        Fld32 blk1 (o + bnLenOff) ws.length ∧
        BnRange blk1 o 0 (ws.take c) ∧
        BnRange blk1 o (c + words) (ws.drop c) := by
  have hc31 : c < 2147483648 := by
    simp only [bnCapLimbs] at hcapw; omega
  have hw184 : words ≤ bnCapLimbs := by
    have h := hcapw; simp only [bnCapLimbs] at h ⊢; omega
  have hw31 : words < 2147483648 := by
    have h : words ≤ 184 := by simpa only [bnCapLimbs] using hw184
    omega
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0 hm hsize
  have htake_lt : c < (ws.take (c + 1)).length := by
    rw [List.length_take]; omega
  have htake_val : (ws.take (c + 1))[c] = ws[c] := by
    have h := List.getElem_take (xs := ws) (j := c + 1) (i := c)
      (h := by rw [List.length_take]; omega)
    simpa using h
  have hsrcF := hpref.get (k := c) htake_lt
  have hsrcF' : Fld32 blk (o + 4 * c) ws[c] := by
    rw [htake_val] at hsrcF
    simpa using hsrcF
  have hload : EvE Gen.prog ⟨lc, m, ro⟩
      (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4))
      (.int IntTy.u32 ws[c]) :=
    bshl_evLoadLimb hm hbase (EvE.var h4) hc31 hsrcF'
  have hsum31 : c + words < 2147483648 := by
    simp only [bnCapLimbs] at hcapw; omega
  have hidx : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .add (some IntTy.i32) (.var 4) (.var 2))
      (.int IntTy.i32 (c + words)) :=
    EvE.bin (EvE.var h4) (EvE.var h2)
      (bnEvalBin_add_i32 c words hc31 hw31 hsum31)
  have hp184 : c + words < bnCapLimbs := by
    simp only [bnCapLimbs] at hcapw ⊢; omega
  have hbound : o + 4 * (c + words) + 4 ≤ blk.length := by
    have hs := hsize; simp only [bnStructSize] at hs; simp only [bnCapLimbs] at hp184
    omega
  have hstore : ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.u32)
        (.index (.field (.var 0) 0)
          (.bin .add (some IntTy.i32) (.var 4) (.var 2)) 4)
        (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
      .normal
      ⟨lc, m.upd b (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c])), ro⟩ :=
    bshl_exsStoreLimb hbase hidx hsum31 hload hro hm hbound
  have hcond : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
      (boolVal true) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
      (bnEvalBin_ge_i32_small c 0 hc31 (by decide))
    have hdec : decide (c ≥ 0) = true := decide_eq_true (Nat.zero_le c)
    simpa [hdec] using hraw
  let m1 : Mem := m.upd b (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]))
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .ge (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 0)))
        (.store (.int IntTy.u32)
          (.index (.field (.var 0) 0)
            (.bin .add (some IntTy.i32) (.var 4) (.var 2)) 4)
          (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
        .brk) .normal ⟨lc, m1, ro⟩ :=
    ExS.ite (bc := true) hcond (truthy_boolVal true) hstore
  have hle := encodeLE_length 4 ws[c]
  have hqlen : (o + 4 * (c + words)) + (encodeLE 4 ws[c]).length ≤ blk.length := by
    omega
  have hm1 : m1 b = some (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c])) :=
    Mem.upd_same m b _
  have hsize1 : o + bnStructSize ≤
      (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c])).length := by
    rw [splice_length _ _ _ hqlen]; exact hsize
  have hlenf1 : Fld32 (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]))
      (o + bnLenOff) ws.length :=
    hlenf.spliceLimb_len hp184 hqlen
  have hframe1 : MemFrame orig m1 b o := by
    have hlo : o ≤ o + 4 * (c + words) := by omega
    have hhi : (o + 4 * (c + words)) + (encodeLE 4 ws[c]).length ≤
        o + bnStructSize := by
      have hle := encodeLE_length 4 ws[c]
      have hp184n : c + words < 184 := by simpa only [bnCapLimbs] using hp184
      simp only [bnStructSize]
      omega
    have h := hframe.upd_splice (b := b) (o := o) (q := o + 4 * (c + words))
      (blk' := blk) (bs := encodeLE 4 ws[c]) hlo hhi hm hqlen
    simpa [m1] using h
  -- preserved prefix range, then truncate to `take c`
  have hprefPres : BnRange (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]))
      o 0 (ws.take (c + 1)) := by
    have hout : c + words < 0 ∨ 0 + (ws.take (c + 1)).length ≤ c + words := by
      right
      rw [List.length_take]
      omega
    exact hpref.splice_outside hout hqlen
  have hprefNext : BnRange (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]))
      o 0 (ws.take c) := by
    have ht := hprefPres.take c
    have heq : (ws.take (c + 1)).take c = ws.take c := by
      rw [List.take_take, show min c (c + 1) = c by omega]
    rwa [heq] at ht
  -- new copied range
  have hcopy' : BnRange blk o ((c + words) + 1) (ws.drop (c + 1)) := by
    have hoff : (c + words) + 1 = c + 1 + words := by omega
    rwa [hoff]
  have hcv : ws[c] < 4294967296 := hwords ws[c] (List.getElem_mem hc)
  have hsh := hcopy'.splice_head (blk := blk) (o := o) (start := c + words)
    (v := ws[c]) hcv hbound
  have hcopyNext : BnRange (splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]))
      o (c + words) (ws.drop c) := by
    rw [List.drop_eq_getElem_cons hc]
    exact hsh
  exact ⟨m1, hbody, hframe1,
    splice blk (o + 4 * (c + words)) (encodeLE 4 ws[c]), hm1, hsize1, hlenf1,
    hprefNext, hcopyNext⟩

theorem bshl_loop0_correct
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hcapw : ws.length + words ≤ bnCapLimbs) (hwords_pos : 0 < words) :
    ∀ (c : Nat) (lc : Locals) (m : Mem) (blk : Block),
      c < ws.length →
      lc 0 = some (.ptr b o) →
      lc 2 = some (.int IntTy.i32 words) →
      lc 4 = some (.int IntTy.i32 c) →
      m b = some blk →
      o + bnStructSize ≤ blk.length →
      Fld32 blk (o + bnLenOff) ws.length →
      BnRange blk o 0 (ws.take (c + 1)) →
      BnRange blk o (c + 1 + words) (ws.drop (c + 1)) →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop0 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧
        lc' 4 = some (.int IntTy.i32 4294967295) ∧
        lc' 2 = lc 2 ∧
        lc' 3 = lc 3 ∧
        MemFrame orig m' b o ∧
        ∃ blk', m' b = some blk' ∧ o + bnStructSize ≤ blk'.length ∧
          Fld32 blk' (o + bnLenOff) ws.length ∧
          BnRange blk' o words ws := by
  intro c
  induction c with
  | zero =>
    intro lc m blk hc h0 h2 h4 hm hsize hlenf hpref hcopy hframe
    obtain ⟨m1, hbody, hframe1, blk1, hm1, hsize1, hlenf1, _, hcopy1⟩ :=
      bshl_loop0_iter ro orig b o ws words hro hwords hcapw hwords_pos
        0 hc lc m blk h0 h2 h4 hm hsize hlenf hpref hcopy hframe
    have hdecr : EvE Gen.prog ⟨lc, m1, ro⟩ (bshlDecrExpr 4)
        (.int IntTy.i32 4294967295) :=
      bshl_evDecr_zero (j := 4) h4
    let lc2 : Locals := lc.upd 4 (.int IntTy.i32 4294967295)
    have hstep : ExS Gen.prog ⟨lc, m1, ro⟩ (.set 4 (bshlDecrExpr 4)) .normal
        ⟨lc2, m1, ro⟩ := ExS.set hdecr
    have h42 : lc2 4 = some (.int IntTy.i32 4294967295) := by simp [lc2, Locals.upd]
    obtain ⟨lcStop, hstop, hlcStopEq⟩ := bshl_loop0_stop ro lc2 m1 h42
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop0 .normal
        ⟨lcStop, m1, ro⟩ := by
      have hs := hstop
      rw [bshl_loop0_eq] at hs
      rw [bshl_loop0_eq]
      refine ExS.loop_next hbody (Or.inl rfl) hstep ?_
      simpa [hlcStopEq] using hs
    have hcopyWord : BnRange blk1 o words ws := by
      have hoff : 0 + words = words := by omega
      have hdrop0 : ws.drop 0 = ws := rfl
      have h := hcopy1
      rw [hdrop0] at h
      simpa only [Nat.zero_add] using h
    have hl0 : lcStop 0 = some (.ptr b o) := by
      rw [hlcStopEq]
      simp [lc2, Locals.upd, h0]
    have hl4 : lcStop 4 = some (.int IntTy.i32 4294967295) := by
      rw [hlcStopEq]; exact h42
    have hl2 : lcStop 2 = lc 2 := by
      rw [hlcStopEq]; simp [lc2, Locals.upd]
    have hl3 : lcStop 3 = lc 3 := by
      rw [hlcStopEq]; simp [lc2, Locals.upd]
    exact ⟨lcStop, m1, hloop, hl0, hl4, hl2, hl3, hframe1, blk1, hm1, hsize1, hlenf1, hcopyWord⟩
  | succ c ih =>
    intro lc m blk hc h0 h2 h4 hm hsize hlenf hpref hcopy hframe
    have hc' : c < ws.length := by omega
    obtain ⟨m1, hbody, hframe1, blk1, hm1, hsize1, hlenf1, hpref1, hcopy1⟩ :=
      bshl_loop0_iter ro orig b o ws words hro hwords hcapw hwords_pos
        (c + 1) hc lc m blk h0 h2 h4 hm hsize hlenf hpref hcopy hframe
    have hdecr : EvE Gen.prog ⟨lc, m1, ro⟩ (bshlDecrExpr 4)
        (.int IntTy.i32 c) :=
      bshl_evDecr_pos (j := 4) h4 (by
        simp only [bnCapLimbs] at hcapw; omega) (by omega)
    let lc2 : Locals := lc.upd 4 (.int IntTy.i32 c)
    have hstep : ExS Gen.prog ⟨lc, m1, ro⟩ (.set 4 (bshlDecrExpr 4)) .normal
        ⟨lc2, m1, ro⟩ := ExS.set hdecr
    have h0_2 : lc2 0 = some (.ptr b o) := by simp [lc2, Locals.upd, h0]
    have h2_2 : lc2 2 = some (.int IntTy.i32 words) := by simp [lc2, Locals.upd, h2]
    have h4_2 : lc2 4 = some (.int IntTy.i32 c) := by simp [lc2, Locals.upd]
    obtain ⟨lc', m', hloop, hl0, hl4, hl2', hl3', hframe', blk', hm', hsize', hlenf', hcopy'⟩ :=
      ih lc2 m1 blk1 hc' h0_2 h2_2 h4_2 hm1 hsize1 hlenf1 hpref1 hcopy1 hframe1
    have hloop0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop0 .normal
        ⟨lc', m', ro⟩ := by
      rw [bshl_loop0_eq]
      exact ExS.loop_next hbody (Or.inl rfl) hstep hloop
    have hl2 : lc' 2 = lc 2 := by
      rw [hl2']; simp [lc2, Locals.upd]
    have hl3 : lc' 3 = lc 3 := by
      rw [hl3']; simp [lc2, Locals.upd]
    exact ⟨lc', m', hloop0, hl0, hl4, hl2, hl3, hframe', blk', hm', hsize', hlenf', hcopy'⟩


/-! ## Loop 1: zero low words -/

theorem bshl_loop1_iter
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hcapw : ws.length + words ≤ bnCapLimbs)
    (i : Nat) (hiw : i < words) (lc : Locals) (m : Mem) (blk : Block)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h4 : lc 4 = some (.int IntTy.i32 i))
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) ws.length)
    (hzero : BnRange blk o 0 (List.replicate i 0))
    (hcopy : BnRange blk o words ws)
    (hframe : MemFrame orig m b o) :
    ∃ m1 : Mem,
      ExS Gen.prog ⟨lc, m, ro⟩
        (.ite (.bin .lt (some IntTy.i32) (.var 4) (.var 2))
          (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
            (.const (.int IntTy.u32 0))) .brk) .normal ⟨lc, m1, ro⟩ ∧
      MemFrame orig m1 b o ∧
      ∃ blk1 : Block, m1 b = some blk1 ∧ o + bnStructSize ≤ blk1.length ∧
        Fld32 blk1 (o + bnLenOff) ws.length ∧
        BnRange blk1 o 0 (List.replicate (i + 1) 0) ∧
        BnRange blk1 o words ws := by
  have hcap184 : ws.length + words ≤ 184 := by simpa only [bnCapLimbs] using hcapw
  have hi31 : i < 2147483648 := by omega
  have hw31 : words < 2147483648 := by omega
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0 hm hsize
  have hval : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.u32 0))
      (.int IntTy.u32 0) := EvE.const _
  have hbound : o + 4 * i + 4 ≤ blk.length := by
    have hs := hsize; simp only [bnStructSize] at hs; simp only [bnCapLimbs] at hcapw
    omega
  have hstore : ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
        (.const (.int IntTy.u32 0))) .normal
      ⟨lc, m.upd b (splice blk (o + 4 * i) (encodeLE 4 0)), ro⟩ :=
    bshl_exsStoreLimb hbase (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
      hi31 hval hro hm hbound
  have hcond : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 4) (.var 2)) (boolVal true) := by
    have hraw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
      (evalBin_lt_i32_small i words hi31 hw31)
    simpa [hiw] using hraw
  let m1 : Mem := m.upd b (splice blk (o + 4 * i) (encodeLE 4 0))
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .lt (some IntTy.i32) (.var 4) (.var 2))
        (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
          (.const (.int IntTy.u32 0))) .brk) .normal ⟨lc, m1, ro⟩ :=
    ExS.ite (bc := true) hcond (truthy_boolVal true) hstore
  have hle := encodeLE_length 4 (0 : Nat)
  have hqlen : (o + 4 * i) + (encodeLE 4 (0 : Nat)).length ≤ blk.length := by omega
  have hm1 : m1 b = some (splice blk (o + 4 * i) (encodeLE 4 0)) :=
    Mem.upd_same m b _
  have hsize1 : o + bnStructSize ≤
      (splice blk (o + 4 * i) (encodeLE 4 0)).length := by
    rw [splice_length _ _ _ hqlen]; exact hsize
  have hi184 : i < bnCapLimbs := by simp only [bnCapLimbs] at hcapw ⊢; omega
  have hlenf1 : Fld32 (splice blk (o + 4 * i) (encodeLE 4 0))
      (o + bnLenOff) ws.length :=
    hlenf.spliceLimb_len hi184 hqlen
  have hframe1 : MemFrame orig m1 b o := by
    have hlo : o ≤ o + 4 * i := by omega
    have hhi : (o + 4 * i) + (encodeLE 4 (0 : Nat)).length ≤ o + bnStructSize := by
      have hle' := encodeLE_length 4 (0 : Nat)
      simp only [bnStructSize]
      have hcap : i < 184 := by simpa only [bnCapLimbs] using hi184
      omega
    have h := hframe.upd_splice (b := b) (o := o) (q := o + 4 * i)
      (blk' := blk) (bs := encodeLE 4 0) hlo hhi hm hqlen
    simpa [m1] using h
  have hzero1 : BnRange (splice blk (o + 4 * i) (encodeLE 4 0))
      o 0 (List.replicate (i + 1) 0) := by
    have hbound' : o + 4 * (0 + (List.replicate i 0).length) + 4 ≤ blk.length := by
      rw [List.length_replicate, Nat.zero_add]; exact hbound
    have hsp := hzero.splice_append_one (v := (0 : Nat)) (by decide) hbound'
    rw [List.replicate_succ' (n := i) (a := 0)]
    simpa only [List.length_replicate, Nat.zero_add] using hsp
  have hcopy1 : BnRange (splice blk (o + 4 * i) (encodeLE 4 0))
      o words ws := by
    have hout : i < words ∨ words + ws.length ≤ i := Or.inl hiw
    exact hcopy.splice_outside hout hqlen
  exact ⟨m1, hbody, hframe1,
    splice blk (o + 4 * i) (encodeLE 4 0), hm1, hsize1, hlenf1, hzero1, hcopy1⟩

theorem bshl_loop1_exit (ro : Bool) (lc : Locals) (m : Mem) (words : Nat)
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h4 : lc 4 = some (.int IntTy.i32 words))
    (hw31 : words < 2147483648) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop1 .normal
        ⟨lc', m, ro⟩ ∧ lc' = lc := by
  have hcondF : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 4) (.var 2)) (boolVal false) := by
    have hraw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
      (evalBin_lt_i32_small words words hw31 hw31)
    have hnot : ¬ words < words := by omega
    simpa [hnot] using hraw
  have hbrk : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .lt (some IntTy.i32) (.var 4) (.var 2))
        (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
          (.const (.int IntTy.u32 0))) .brk) .brk ⟨lc, m, ro⟩ :=
    ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
  refine ⟨lc, ?_, rfl⟩
  rw [bshl_loop1_eq]
  exact ExS.loop_brk hbrk

theorem bshl_loop1_correct
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hcapw : ws.length + words ≤ bnCapLimbs) (hwords_pos : 0 < words) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem) (blk : Block),
      words - i ≤ fuel →
      i ≤ words →
      lc 0 = some (.ptr b o) →
      lc 2 = some (.int IntTy.i32 words) →
      lc 4 = some (.int IntTy.i32 i) →
      m b = some blk →
      o + bnStructSize ≤ blk.length →
      Fld32 blk (o + bnLenOff) ws.length →
      BnRange blk o 0 (List.replicate i 0) →
      BnRange blk o words ws →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop1 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧
        lc' 2 = some (.int IntTy.i32 words) ∧
        lc' 3 = lc 3 ∧
        MemFrame orig m' b o ∧
        ∃ blk', m' b = some blk' ∧ o + bnStructSize ≤ blk'.length ∧
          Fld32 blk' (o + bnLenOff) ws.length ∧
          BnRange blk' o 0 (List.replicate words 0) ∧
          BnRange blk' o words ws ∧
          BnRange blk' o 0 (List.replicate words 0 ++ ws) := by
  have hcap184 : ws.length + words ≤ 184 := by simpa only [bnCapLimbs] using hcapw
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m blk hfuel hile h0 h2 h4 hm hsize hlenf hzero hcopy hframe
    have hiEq : i = words := by omega
    subst i
    have hw31 : words < 2147483648 := by omega
    obtain ⟨lc', hloop, hlcEq⟩ := bshl_loop1_exit ro lc m words h2 h4 hw31
    have hl0 : lc' 0 = some (.ptr b o) := by rw [hlcEq]; exact h0
    have hl2 : lc' 2 = some (.int IntTy.i32 words) := by rw [hlcEq]; exact h2
    have hl3 : lc' 3 = lc 3 := by rw [hlcEq]
    have hcomb : BnRange blk o 0 (List.replicate words 0 ++ ws) := by
      have hcopy' : BnRange blk o (0 + (List.replicate words 0).length) ws := by
        rw [List.length_replicate, Nat.zero_add]; exact hcopy
      exact hzero.append hcopy'
    exact ⟨lc', m, hloop, hl0, hl2, hl3, hframe, blk, hm, hsize, hlenf,
      hzero, hcopy, hcomb⟩
  | succ f ih =>
    intro i lc m blk hfuel hile h0 h2 h4 hm hsize hlenf hzero hcopy hframe
    by_cases hiEq : i = words
    · subst i
      have hw31 : words < 2147483648 := by omega
      obtain ⟨lc', hloop, hlcEq⟩ := bshl_loop1_exit ro lc m words h2 h4 hw31
      have hl0 : lc' 0 = some (.ptr b o) := by rw [hlcEq]; exact h0
      have hl2 : lc' 2 = some (.int IntTy.i32 words) := by rw [hlcEq]; exact h2
      have hl3 : lc' 3 = lc 3 := by rw [hlcEq]
      have hcomb : BnRange blk o 0 (List.replicate words 0 ++ ws) := by
        have hcopy' : BnRange blk o (0 + (List.replicate words 0).length) ws := by
          rw [List.length_replicate, Nat.zero_add]; exact hcopy
        exact hzero.append hcopy'
      exact ⟨lc', m, hloop, hl0, hl2, hl3, hframe, blk, hm, hsize, hlenf,
      hzero, hcopy, hcomb⟩
    · have hiw : i < words := by omega
      obtain ⟨m1, hbody, hframe1, blk1, hm1, hsize1, hlenf1, hzero1, hcopy1⟩ :=
        bshl_loop1_iter ro orig b o ws words hro hwords hcapw
          i hiw lc m blk h0 h2 h4 hm hsize hlenf hzero hcopy hframe
      have hi31 : i < 2147483648 := by omega
      have hinc : EvE Gen.prog ⟨lc, m1, ro⟩ (bnIncExpr 4)
          (.int IntTy.i32 (i + 1)) :=
        evI32AddOne (j := 4) h4 (by omega)
      let lc2 : Locals := lc.upd 4 (.int IntTy.i32 (i + 1))
      have hstep : ExS Gen.prog ⟨lc, m1, ro⟩ (.set 4 (bnIncExpr 4)) .normal
          ⟨lc2, m1, ro⟩ := ExS.set hinc
      have h0_2 : lc2 0 = some (.ptr b o) := by simp [lc2, Locals.upd, h0]
      have h2_2 : lc2 2 = some (.int IntTy.i32 words) := by simp [lc2, Locals.upd, h2]
      have h4_2 : lc2 4 = some (.int IntTy.i32 (i + 1)) := by simp [lc2, Locals.upd]
      have hfuel' : words - (i + 1) ≤ f := by omega
      obtain ⟨lc', m', hloop, hl0', hl2', hl3', hframe', blk', hm', hsize', hlenf',
          hzero', hcopy', hcomb'⟩ :=
        ih (i + 1) lc2 m1 blk1 hfuel' (by omega) h0_2 h2_2 h4_2 hm1 hsize1 hlenf1
          hzero1 hcopy1 hframe1
      have hloop1 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop1 .normal
          ⟨lc', m', ro⟩ := by
        have hloop' := hloop
        rw [bshl_loop1_eq] at hloop'
        rw [bshl_loop1_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hloop'
      have hl3rew : lc' 3 = lc 3 := by
        rw [hl3']
        simp [lc2, Locals.upd]
      exact ⟨lc', m', hloop1, hl0', hl2', hl3rew, hframe', blk', hm', hsize', hlenf',
        hzero', hcopy', hcomb'⟩


/-! ## Pointwise properties of `coreShlBits` -/

theorem coreShlCarryAt_lt {ws : List Nat} {bits k : Nat}
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hk : k < ws.length) :
    coreShlCarryAt ws bits k < 2 ^ bits := by
  unfold coreShlCarryAt
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    exact Nat.pow_pos (by decide)
  · rw [if_neg hk0]
    have hkpos : 0 < k := by omega
    have hidx : k - 1 < ws.length := by omega
    have hget : ws.getD (k - 1) 0 = ws[k - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [hget]
    have hw : ws[k - 1] < 4294967296 := hws _ (List.getElem_mem hidx)
    have hpow : 2 ^ (32 - bits) * 2 ^ bits = 2 ^ 32 := by
      rw [← Nat.pow_add, show (32 - bits) + bits = 32 by omega]
    have hB : (4294967296 : Nat) = 2 ^ 32 := by decide
    have hdivpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
    have hlt : ws[k - 1] < 2 ^ bits * 2 ^ (32 - bits) := by
      rw [Nat.mul_comm, hpow, ← hB]; exact hw
    exact (Nat.div_lt_iff_lt_mul hdivpos).mpr hlt

theorem coreShlTopCarry_eq_carryAt (ws : List Nat) (bits : Nat) :
    coreShlTopCarry ws bits = coreShlCarryAt ws bits ws.length := by
  unfold coreShlTopCarry coreShlCarryAt
  cases ws with
  | nil => simp
  | cons w rest =>
    have hpos : (w :: rest).length ≠ 0 := by simp
    rw [if_neg hpos]
    rw [List.getLast?_eq_getElem?]
    have hidx : (w :: rest).length - 1 < (w :: rest).length := by simp
    rw [List.getElem?_eq_getElem hidx]
    have hget : (w :: rest).getD ((w :: rest).length - 1) 0 =
        (w :: rest)[(w :: rest).length - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [hget]

theorem coreShlBits_length_ge (ws : List Nat) (bits carry : Nat) :
    ws.length ≤ (coreShlBits ws bits carry).length := by
  induction ws generalizing carry with
  | nil => simp only [List.length_nil]; exact Nat.zero_le _
  | cons w rest ih =>
    simp only [coreShlBits, List.length_cons]
    have h := ih (w / 2 ^ (32 - bits))
    omega

theorem coreShlBits_getElem? (ws : List Nat) (bits carry k : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) (hk : k < ws.length) :
    (coreShlBits ws bits carry)[k]? =
      some (((ws.getD k 0 * 2 ^ bits) % 4294967296) +
        (if k = 0 then carry else ws.getD (k - 1) 0 / 2 ^ (32 - bits))) := by
  induction k generalizing ws carry with
  | zero =>
    cases ws with
    | nil => simp at hk
    | cons w rest =>
      simp [coreShlBits, List.getD_cons_zero]
  | succ k ih =>
    cases ws with
    | nil => simp at hk
    | cons w rest =>
      have hk' : k < rest.length := by simp at hk; omega
      have hw : w < 4294967296 := hws w (by simp)
      have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
      have hcarry' : w / 2 ^ (32 - bits) < 2 ^ bits := by
        have hwpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
        have hpow : 2 ^ (32 - bits) * 2 ^ bits = 2 ^ 32 := by
          rw [← Nat.pow_add, show (32 - bits) + bits = 32 by omega]
        have hB : (4294967296 : Nat) = 2 ^ 32 := by decide
        have hlt : w < 2 ^ bits * 2 ^ (32 - bits) := by
          rw [Nat.mul_comm, hpow, ← hB]; exact hw
        exact (Nat.div_lt_iff_lt_mul hwpos).mpr hlt
      have hih := ih rest (w / 2 ^ (32 - bits)) hws' hcarry' hk'
      have hkne : k + 1 ≠ 0 := by omega
      have hk1 : k + 1 - 1 = k := by omega
      simp only [coreShlBits, List.getElem?_cons_succ]
      rw [hih]
      congr 1
      rw [if_neg hkne, hk1]
      have hgetDsucc : (w :: rest).getD (k + 1) 0 = rest.getD k 0 := by
        rw [List.getD_cons_succ]
      rw [hgetDsucc]
      by_cases hk0 : k = 0
      · subst k
        simp
      · rw [if_neg hk0]
        have hsub : (k - 1) + 1 = k := by omega
        have hprev : (w :: rest).getD k 0 = rest.getD (k - 1) 0 := by
          have h := List.getD_cons_succ (x := w) (xs := rest) (n := k - 1) (d := 0)
          rw [hsub] at h
          exact h
        rw [hprev]

theorem coreShlBits_getElem (ws : List Nat) (bits carry k : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) (hk : k < ws.length) :
    (coreShlBits ws bits carry)[k]'(by
      have := coreShlBits_length_ge ws bits carry; omega) =
      ((ws.getD k 0 * 2 ^ bits) % 4294967296) +
        (if k = 0 then carry else ws.getD (k - 1) 0 / 2 ^ (32 - bits)) := by
  have hopt := coreShlBits_getElem? ws bits carry k hbits hws hcarry hk
  have hlen := coreShlBits_length_ge ws bits carry
  have hkraw : k < (coreShlBits ws bits carry).length := by omega
  rw [List.getElem?_eq_getElem hkraw] at hopt
  exact Option.some.inj hopt

theorem coreShlBits_take_append (ws : List Nat) (bits carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    coreShlBits ws bits carry =
      (coreShlBits ws bits carry).take ws.length ++
        (match ws with
         | [] => if carry = 0 then [] else [carry]
         | _ :: _ => if coreShlTopCarry ws bits = 0 then []
                     else [coreShlTopCarry ws bits]) := by
  induction ws generalizing carry with
  | nil =>
    simp only [coreShlBits, List.length_nil, List.take_zero, List.nil_append]
  | cons w rest ih =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hcarry' : w / 2 ^ (32 - bits) < 2 ^ bits := by
      have hwpos : 0 < (2 : Nat) ^ (32 - bits) := Nat.pow_pos (by decide)
      have hpow : 2 ^ (32 - bits) * 2 ^ bits = 2 ^ 32 := by
        rw [← Nat.pow_add, show (32 - bits) + bits = 32 by omega]
      have hB : (4294967296 : Nat) = 2 ^ 32 := by decide
      have hlt : w < 2 ^ bits * 2 ^ (32 - bits) := by
        rw [Nat.mul_comm, hpow, ← hB]; exact hw
      exact (Nat.div_lt_iff_lt_mul hwpos).mpr hlt
    cases rest with
    | nil =>
      have htop : coreShlTopCarry [w] bits = w / 2 ^ (32 - bits) := by
        simp [coreShlTopCarry]
      by_cases hc : w / 2 ^ (32 - bits) = 0
      · have hraw : coreShlBits [w] bits carry =
            [((w * 2 ^ bits) % 4294967296 + carry)] := by
          simp [coreShlBits, hc]
        rw [hraw, htop, if_pos hc]
        simp
      · have hraw : coreShlBits [w] bits carry =
            [((w * 2 ^ bits) % 4294967296 + carry), w / 2 ^ (32 - bits)] := by
          simp [coreShlBits, hc]
        rw [hraw, htop, if_neg hc]
        simp
    | cons w2 ws2 =>
      have hrec := ih (w / 2 ^ (32 - bits)) hws' hcarry'
      have htop : coreShlTopCarry (w :: w2 :: ws2) bits =
          coreShlTopCarry (w2 :: ws2) bits := by
        simp [coreShlTopCarry, List.getLast?_cons]
      have hstep : coreShlBits (w :: w2 :: ws2) bits carry =
          (((w * 2 ^ bits) % 4294967296 + carry)) ::
            coreShlBits (w2 :: ws2) bits (w / 2 ^ (32 - bits)) := rfl
      rw [hstep]
      have hlen : (w :: w2 :: ws2).length = (w2 :: ws2).length + 1 := rfl
      rw [hlen, List.take_succ_cons, List.cons_append]
      simp only [htop]
      rw [← hrec]


/-! ## Loop 2: bit shift -/

theorem bshl_loop2_iter
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words bits : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hbits31 : bits < 32) (hbitspos : 0 < bits)
    (hcapb : ws.length + words + 1 ≤ bnCapLimbs)
    (k : Nat) (hk : k < ws.length) (lc : Locals) (m : Mem) (blk : Block)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h3 : lc 3 = some (.int IntTy.i32 bits))
    (h4 : lc 4 = some (.int IntTy.i32 (words + k)))
    (h5 : lc 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits k)))
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) (words + ws.length))
    (hlow : BnRange blk o 0 (List.replicate words 0))
    (hproc : BnRange blk o words ((coreShlBits ws bits 0).take k))
    (hunproc : BnRange blk o (words + k) (ws.drop k))
    (hframe : MemFrame orig m b o) :
    ∃ lcB m1,
      ExS Gen.prog ⟨lc, m, ro⟩
        (.ite (.bin .lt (some IntTy.i32) (.var 4) bshlLenExpr)
          (.seq (.set 6 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
            (.seq
              (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
                (.bin .bor (some IntTy.u32)
                  (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.var 5)))
              (.set 5 (.bin .shr (some IntTy.u32) (.var 6)
                (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))))))
          .brk) .normal ⟨lcB, m1, ro⟩ ∧
      lcB 0 = some (.ptr b o) ∧
      lcB 2 = some (.int IntTy.i32 words) ∧
      lcB 3 = some (.int IntTy.i32 bits) ∧
      lcB 4 = some (.int IntTy.i32 (words + k)) ∧
      lcB 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1))) ∧
      MemFrame orig m1 b o ∧
      ∃ blk1 : Block, m1 b = some blk1 ∧ o + bnStructSize ≤ blk1.length ∧
        Fld32 blk1 (o + bnLenOff) (words + ws.length) ∧
        BnRange blk1 o 0 (List.replicate words 0) ∧
        BnRange blk1 o words ((coreShlBits ws bits 0).take (k + 1)) ∧
        BnRange blk1 o (words + (k + 1)) (ws.drop (k + 1)) := by
  have hcap184 : ws.length + words + 1 ≤ 184 := by simpa only [bnCapLimbs] using hcapb
  have hkraw : k < (coreShlBits ws bits 0).length := by
    have := coreShlBits_length_ge ws bits 0; omega
  have hi31 : words + k < 2147483648 := by omega
  have hlen31 : words + ws.length < 2147483648 := by omega
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0 hm hsize
  have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
      (.int IntTy.i32 (words + ws.length)) :=
    bshl_evLen h0 hm hsize hlenf
  have hcond : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 4) bshlLenExpr) (boolVal true) := by
    have hraw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4) hlenEv
      (evalBin_lt_i32_small (words + k) (words + ws.length) hi31 hlen31)
    have hlt : words + k < words + ws.length := by omega
    simpa [hlt] using hraw
  -- current limb is the head of the unprocessed range
  have hdropk : ws.drop k = ws[k] :: ws.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  have hun : BnRange blk o (words + k) (ws[k] :: ws.drop (k + 1)) := by
    have h := hunproc
    rw [hdropk] at h
    exact h
  have hcurlt : ws[k] < 4294967296 := hwords ws[k] (List.getElem_mem hk)
  have hload : EvE Gen.prog ⟨lc, m, ro⟩
      (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4))
      (.int IntTy.u32 ws[k]) :=
    bshl_evLoadLimb hm hbase
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4) hi31 hun.1
  let lcA : Locals := lc.upd 6 (.int IntTy.u32 ws[k])
  have hset6 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 6 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
      .normal ⟨lcA, m, ro⟩ := ExS.set hload
  have h0A : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have h2A : lcA 2 = some (.int IntTy.i32 words) := by simp [lcA, Locals.upd, h2]
  have h3A : lcA 3 = some (.int IntTy.i32 bits) := by simp [lcA, Locals.upd, h3]
  have h4A : lcA 4 = some (.int IntTy.i32 (words + k)) := by simp [lcA, Locals.upd, h4]
  have h5A : lcA 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits k)) := by
    simp [lcA, Locals.upd, h5]
  have h6A : lcA 6 = some (.int IntTy.u32 ws[k]) := by simp [lcA, Locals.upd]
  let carry : Nat := coreShlCarryAt ws bits k
  have hcarrylt : carry < 2 ^ bits :=
    coreShlCarryAt_lt hbits31 hwords hk
  have hcarryB : carry < 4294967296 := by
    have hle : (2 : Nat) ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hB : (4294967296 : Nat) = 2 ^ 32 := by decide
    omega
  let low : Nat := (ws[k] * 2 ^ bits) % 4294967296
  have hlowlt : low < 4294967296 := Nat.mod_lt _ (by decide)
  have hshlEv : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.int IntTy.u32 low) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h6A)
      (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h3A)
      (bnEvalBin_shl_u32' ws[k] bits hcurlt hbits31)
  have hor := bshl_or_add_lt ws[k] carry bits hbits31 hcurlt hcarrylt
  have hborEv : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .bor (some IntTy.u32)
        (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.var 5))
      (.int IntTy.u32 (low + carry)) := by
    have h5Ev : EvE Gen.prog ⟨lcA, m, ro⟩ (.var 5) (.int IntTy.u32 carry) := by
      simpa [carry] using (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h5A)
    have hraw := EvE.bin hshlEv h5Ev
      (bnEvalBin_bor_u32 low carry hlowlt hcarryB)
    have hor' : ((ws[k] * 2 ^ bits) % 4294967296) ||| carry = low + carry := by
      change Nat.lor ((ws[k] * 2 ^ bits) % 4294967296) carry = low + carry
      exact hor.1
    simpa [low, carry, hor'] using hraw
  have hbound : o + 4 * (words + k) + 4 ≤ blk.length := by
    have hs := hsize; simp only [bnStructSize] at hs
    omega
  have hbaseA : EvE Gen.prog ⟨lcA, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0A hm hsize
  have hstore : ExS Gen.prog ⟨lcA, m, ro⟩
      (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
        (.bin .bor (some IntTy.u32)
          (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.var 5)))
      .normal
      ⟨lcA, m.upd b (splice blk (o + 4 * (words + k))
        (encodeLE 4 (low + carry))), ro⟩ :=
    bshl_exsStoreLimb hbaseA
      (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h4A) hi31
      hborEv hro hm hbound
  -- carry update
  have hsubEv : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))
      (.int IntTy.i32 (32 - bits)) :=
    EvE.bin (EvE.const (p := Gen.prog) (s := ⟨lcA, m, ro⟩) (.int IntTy.i32 32))
      (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h3A)
      (bnEvalBin_sub_i32 32 bits (by decide) (by omega) (by omega))
  have hshrEv : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .shr (some IntTy.u32) (.var 6)
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3)))
      (.int IntTy.u32 (ws[k] / 2 ^ (32 - bits))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h6A) hsubEv
      (bnEvalBin_shr_u32_by_i32 ws[k] (32 - bits) hcurlt (by omega))
  have hnextCarry : coreShlCarryAt ws bits (k + 1) = ws[k] / 2 ^ (32 - bits) := by
    unfold coreShlCarryAt
    have hne : ¬ (k + 1 = 0) := by omega
    rw [if_neg hne, show k + 1 - 1 = k by omega]
    have hget : ws.getD k 0 = ws[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hget]
  have hshrEv' : EvE Gen.prog ⟨lcA, m, ro⟩
      (.bin .shr (some IntTy.u32) (.var 6)
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3)))
      (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1))) := by
    simpa [hnextCarry] using hshrEv
  let lcB : Locals := lcA.upd 5 (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1)))
  let m1 : Mem := m.upd b (splice blk (o + 4 * (words + k)) (encodeLE 4 (low + carry)))
  have hshrEvM : EvE Gen.prog ⟨lcA, m1, ro⟩
      (.bin .shr (some IntTy.u32) (.var 6)
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3)))
      (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1))) := by
    have h6M : EvE Gen.prog ⟨lcA, m1, ro⟩ (.var 6)
        (.int IntTy.u32 ws[k]) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m1, ro⟩) h6A
    have h3M : EvE Gen.prog ⟨lcA, m1, ro⟩ (.var 3)
        (.int IntTy.i32 bits) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m1, ro⟩) h3A
    have hsubM : EvE Gen.prog ⟨lcA, m1, ro⟩
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))
        (.int IntTy.i32 (32 - bits)) :=
      EvE.bin (EvE.const (p := Gen.prog) (s := ⟨lcA, m1, ro⟩) (.int IntTy.i32 32))
        h3M (bnEvalBin_sub_i32 32 bits (by decide) (by omega) (by omega))
    have hraw := EvE.bin h6M hsubM
      (bnEvalBin_shr_u32_by_i32 ws[k] (32 - bits) hcurlt (by omega))
    simpa [hnextCarry] using hraw
  have hset5 : ExS Gen.prog ⟨lcA, m1, ro⟩
      (.set 5 (.bin .shr (some IntTy.u32) (.var 6)
        (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))))
      .normal ⟨lcB, m1, ro⟩ :=
    ExS.set hshrEvM
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .lt (some IntTy.i32) (.var 4) bshlLenExpr)
        (.seq (.set 6 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
          (.seq
            (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
              (.bin .bor (some IntTy.u32)
                (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.var 5)))
            (.set 5 (.bin .shr (some IntTy.u32) (.var 6)
              (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))))))
        .brk) .normal ⟨lcB, m1, ro⟩ :=
    ExS.ite (bc := true) hcond (truthy_boolVal true)
      (ExS.seq hset6 (ExS.seq hstore hset5))
  -- locals projections
  have hl0 : lcB 0 = some (.ptr b o) := by simp [lcB, lcA, Locals.upd, h0]
  have hl2 : lcB 2 = some (.int IntTy.i32 words) := by simp [lcB, lcA, Locals.upd, h2]
  have hl3 : lcB 3 = some (.int IntTy.i32 bits) := by simp [lcB, lcA, Locals.upd, h3]
  have hl4 : lcB 4 = some (.int IntTy.i32 (words + k)) := by
    simp [lcB, lcA, Locals.upd, h4]
  have hl5 : lcB 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1))) := by
    simp [lcB, Locals.upd]
  -- memory facts
  have hle := encodeLE_length 4 (low + carry)
  have hqlen : (o + 4 * (words + k)) + (encodeLE 4 (low + carry)).length ≤
      blk.length := by omega
  have hm1 : m1 b = some (splice blk (o + 4 * (words + k))
      (encodeLE 4 (low + carry))) := Mem.upd_same m b _
  have hsize1 : o + bnStructSize ≤
      (splice blk (o + 4 * (words + k)) (encodeLE 4 (low + carry))).length := by
    rw [splice_length _ _ _ hqlen]; exact hsize
  have hpk184 : words + k < bnCapLimbs := by simp only [bnCapLimbs]; omega
  have hlenf1 : Fld32 (splice blk (o + 4 * (words + k))
      (encodeLE 4 (low + carry))) (o + bnLenOff) (words + ws.length) :=
    hlenf.spliceLimb_len hpk184 hqlen
  have hframe1 : MemFrame orig m1 b o := by
    have hlo : o ≤ o + 4 * (words + k) := by omega
    have hhi : (o + 4 * (words + k)) + (encodeLE 4 (low + carry)).length ≤
        o + bnStructSize := by
      have hp184 : words + k < 184 := by simpa only [bnCapLimbs] using hpk184
      simp only [bnStructSize]; omega
    have h := hframe.upd_splice (b := b) (o := o) (q := o + 4 * (words + k))
      (blk' := blk) (bs := encodeLE 4 (low + carry)) hlo hhi hm hqlen
    simpa [m1] using h
  have hlow1 : BnRange (splice blk (o + 4 * (words + k)) (encodeLE 4 (low + carry)))
      o 0 (List.replicate words 0) := by
    have hout : (words + k) < 0 ∨ 0 + (List.replicate words 0).length ≤
        words + k := by
      right; rw [List.length_replicate]; omega
    exact hlow.splice_outside hout hqlen
  -- processed range extended
  have hprocLen : ((coreShlBits ws bits 0).take k).length = k := by
    rw [List.length_take]
    have hkge : k ≤ (coreShlBits ws bits 0).length := by omega
    simp [hkge]
  have hstepVal : (coreShlBits ws bits 0)[k]'(hkraw) = low + carry := by
    have hget := coreShlBits_getElem ws bits 0 k hbits31 hwords
      (Nat.pow_pos (by decide)) hk
    have hgetDk : ws.getD k 0 = ws[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hgetDk] at hget
    simpa [low, carry, coreShlCarryAt] using hget
  have hproc1 : BnRange (splice blk (o + 4 * (words + k))
      (encodeLE 4 (low + carry))) o words
      ((coreShlBits ws bits 0).take (k + 1)) := by
    have hbound' : o + 4 * (words + ((coreShlBits ws bits 0).take k).length) + 4 ≤
        blk.length := by rw [hprocLen]; exact hbound
    have hsp := hproc.splice_append_one (v := low + carry) hor.2 hbound'
    have hoff_eq : o + 4 * (words + ((coreShlBits ws bits 0).take k).length) =
        o + 4 * (words + k) := by rw [hprocLen]
    rw [hoff_eq] at hsp
    have htakeEq : (coreShlBits ws bits 0).take (k + 1) =
        (coreShlBits ws bits 0).take k ++ [(coreShlBits ws bits 0)[k]'(hkraw)] :=
      List.take_succ_eq_append_getElem hkraw
    rw [htakeEq, hstepVal]
    exact hsp
  -- unprocessed range tail
  have hunTail : BnRange blk o (words + (k + 1)) (ws.drop (k + 1)) := by
    have hstart : (words + k) + 1 = words + (k + 1) := by omega
    have h := hun.2
    rwa [hstart] at h
  have hunproc1 : BnRange (splice blk (o + 4 * (words + k))
      (encodeLE 4 (low + carry))) o (words + (k + 1)) (ws.drop (k + 1)) := by
    have hout : (words + k) < words + (k + 1) ∨
        (words + (k + 1)) + (ws.drop (k + 1)).length ≤ words + k :=
      Or.inl (by omega)
    exact hunTail.splice_outside hout hqlen
  exact ⟨lcB, m1, hbody, hl0, hl2, hl3, hl4, hl5, hframe1,
    splice blk (o + 4 * (words + k)) (encodeLE 4 (low + carry)),
    hm1, hsize1, hlenf1, hlow1, hproc1, hunproc1⟩


theorem bshl_loop2_exit (ro : Bool) (lc : Locals) (m : Mem) (blk : Block)
    (b o words : Nat) (ws : List Nat) (bits : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h3 : lc 3 = some (.int IntTy.i32 bits))
    (h4 : lc 4 = some (.int IntTy.i32 (words + ws.length)))
    (h5 : lc 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits ws.length)))
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) (words + ws.length))
    (hcapb : ws.length + words + 1 ≤ bnCapLimbs)
    (hi31 : words + ws.length < 2147483648) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop2 .normal
        ⟨lc', m, ro⟩ ∧ lc' = lc := by
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0 hm hsize
  have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
      (.int IntTy.i32 (words + ws.length)) :=
    bshl_evLen h0 hm hsize hlenf
  have hcondF : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 4) bshlLenExpr) (boolVal false) := by
    have hraw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h4) hlenEv
      (evalBin_lt_i32_small (words + ws.length) (words + ws.length) hi31 hi31)
    have hnot : ¬ (words + ws.length < words + ws.length) := by omega
    simpa [hnot] using hraw
  have hbrk : ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.bin .lt (some IntTy.i32) (.var 4) bshlLenExpr)
        (.seq (.set 6 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)))
          (.seq
            (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 4) 4)
              (.bin .bor (some IntTy.u32)
                (.bin .shl (some IntTy.u32) (.var 6) (.var 3)) (.var 5)))
            (.set 5 (.bin .shr (some IntTy.u32) (.var 6)
              (.bin .sub (some IntTy.i32) (.const (.int IntTy.i32 32)) (.var 3))))))
        .brk) .brk ⟨lc, m, ro⟩ :=
    ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
  refine ⟨lc, ?_, rfl⟩
  rw [bshl_loop2_eq]
  exact ExS.loop_brk hbrk

theorem bshl_loop2_correct
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words bits : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hbits31 : bits < 32) (hbitspos : 0 < bits)
    (hcapb : ws.length + words + 1 ≤ bnCapLimbs) :
    ∀ (fuel k : Nat) (lc : Locals) (m : Mem) (blk : Block),
      ws.length - k ≤ fuel →
      k ≤ ws.length →
      lc 0 = some (.ptr b o) →
      lc 2 = some (.int IntTy.i32 words) →
      lc 3 = some (.int IntTy.i32 bits) →
      lc 4 = some (.int IntTy.i32 (words + k)) →
      lc 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits k)) →
      m b = some blk →
      o + bnStructSize ≤ blk.length →
      Fld32 blk (o + bnLenOff) (words + ws.length) →
      BnRange blk o 0 (List.replicate words 0) →
      BnRange blk o words ((coreShlBits ws bits 0).take k) →
      BnRange blk o (words + k) (ws.drop k) →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop2 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧
        lc' 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits ws.length)) ∧
        MemFrame orig m' b o ∧
        ∃ blk', m' b = some blk' ∧ o + bnStructSize ≤ blk'.length ∧
          Fld32 blk' (o + bnLenOff) (words + ws.length) ∧
          BnRange blk' o 0 (List.replicate words 0) ∧
          BnRange blk' o words ((coreShlBits ws bits 0).take ws.length) := by
  have hcap184 : ws.length + words + 1 ≤ 184 := by simpa only [bnCapLimbs] using hcapb
  intro fuel
  induction fuel with
  | zero =>
    intro k lc m blk hfuel hk h0 h2 h3 h4 h5 hm hsize hlenf hlow hproc hunproc hframe
    have hkEq : k = ws.length := by omega
    subst k
    have hi31 : words + ws.length < 2147483648 := by omega
    obtain ⟨lc', hloop, hlcEq⟩ :=
      bshl_loop2_exit ro lc m blk b o words ws bits h0 h2 h3 h4 h5 hm hsize hlenf hcapb hi31
    have hl0 : lc' 0 = some (.ptr b o) := by rw [hlcEq]; exact h0
    have hl5 : lc' 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits ws.length)) := by
      rw [hlcEq]; exact h5
    exact ⟨lc', m, hloop, hl0, hl5, hframe, blk, hm, hsize, hlenf, hlow, hproc⟩
  | succ f ih =>
    intro k lc m blk hfuel hk h0 h2 h3 h4 h5 hm hsize hlenf hlow hproc hunproc hframe
    by_cases hkEq : k = ws.length
    · subst k
      have hi31 : words + ws.length < 2147483648 := by omega
      obtain ⟨lc', hloop, hlcEq⟩ :=
        bshl_loop2_exit ro lc m blk b o words ws bits h0 h2 h3 h4 h5 hm hsize hlenf hcapb hi31
      have hl0 : lc' 0 = some (.ptr b o) := by rw [hlcEq]; exact h0
      have hl5 : lc' 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits ws.length)) := by
        rw [hlcEq]; exact h5
      exact ⟨lc', m, hloop, hl0, hl5, hframe, blk, hm, hsize, hlenf, hlow, hproc⟩
    · have hklt : k < ws.length := by omega
      obtain ⟨lcB, m1, hbody, hl0B, hl2B, hl3B, hl4B, hl5B, hframe1,
          blk1, hm1, hsize1, hlenf1, hlow1, hproc1, hunproc1⟩ :=
        bshl_loop2_iter ro orig b o ws words bits hro hwords hbits31 hbitspos hcapb
          k hklt lc m blk h0 h2 h3 h4 h5 hm hsize hlenf hlow hproc hunproc hframe
      have hi31 : words + k < 2147483648 := by omega
      have hinc : EvE Gen.prog ⟨lcB, m1, ro⟩ (bnIncExpr 4)
          (.int IntTy.i32 (words + k + 1)) :=
        evI32AddOne (j := 4) hl4B (by omega)
      have hiEq : words + k + 1 = words + (k + 1) := by omega
      let lc2 : Locals := lcB.upd 4 (.int IntTy.i32 (words + (k + 1)))
      have hinc' : EvE Gen.prog ⟨lcB, m1, ro⟩ (bnIncExpr 4)
          (.int IntTy.i32 (words + (k + 1))) := by
        simpa [hiEq] using hinc
      have hstep : ExS Gen.prog ⟨lcB, m1, ro⟩ (.set 4 (bnIncExpr 4)) .normal
          ⟨lc2, m1, ro⟩ := ExS.set hinc'
      have h0_2 : lc2 0 = some (.ptr b o) := by simp [lc2, Locals.upd, hl0B]
      have h2_2 : lc2 2 = some (.int IntTy.i32 words) := by simp [lc2, Locals.upd, hl2B]
      have h3_2 : lc2 3 = some (.int IntTy.i32 bits) := by simp [lc2, Locals.upd, hl3B]
      have h4_2 : lc2 4 = some (.int IntTy.i32 (words + (k + 1))) := by
        simp [lc2, Locals.upd]
      have h5_2 : lc2 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits (k + 1))) := by
        simp [lc2, Locals.upd, hl5B]
      have hfuel' : ws.length - (k + 1) ≤ f := by omega
      obtain ⟨lc', m', hloop, hl0', hl5', hframe', blk', hm', hsize', hlenf',
          hlow', hproc'⟩ :=
        ih (k + 1) lc2 m1 blk1 hfuel' (by omega) h0_2 h2_2 h3_2 h4_2 h5_2
          hm1 hsize1 hlenf1 hlow1 hproc1 hunproc1 hframe1
      have hloop2 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl_loop2 .normal
          ⟨lc', m', ro⟩ := by
        have hloop' := hloop
        rw [bshl_loop2_eq] at hloop'
        rw [bshl_loop2_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hloop'
      exact ⟨lc', m', hloop2, hl0', hl5', hframe', blk', hm', hsize', hlenf', hlow', hproc'⟩


theorem coreShlBits_bits0 (ws : List Nat)
    (hws : ∀ w ∈ ws, w < 4294967296) :
    coreShlBits ws 0 0 = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hdiv : w / 2 ^ (32 - 0) = 0 := by
      have h32 : 32 - 0 = 32 := rfl
      rw [h32]
      have hlt : w < 2 ^ 32 := by simpa using hw
      exact Nat.div_eq_of_lt hlt
    have hmod : (w * 2 ^ 0) % 4294967296 = w := by
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.mod_eq_of_lt hw
    simp only [coreShlBits, hdiv, hmod, Nat.add_zero]
    rw [ih hws']

theorem coreShlBits_length_eq (ws : List Nat) (bits : Nat) (carry : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (hcarry : carry < 2 ^ bits) :
    (coreShlBits ws bits carry).length =
      ws.length + (match ws with
        | [] => if carry = 0 then 0 else 1
        | _ :: _ => if coreShlTopCarry ws bits = 0 then 0 else 1) := by
  cases ws with
  | nil =>
    by_cases hc : carry = 0
    · simp [coreShlBits, hc]
    · simp [coreShlBits, hc]
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    exact coreShlBits_length_cons w rest bits carry hbits hw hws'

theorem BnRange.splice_end {blk : Block} {o start lenv : Nat} {vals : List Nat}
    (hr : BnRange blk o start vals)
    (hcap : start + vals.length ≤ bnCapLimbs)
    (hqlen : (o + bnLenOff) + (encodeLE 4 lenv).length ≤ blk.length) :
    BnRange (splice blk (o + bnLenOff) (encodeLE 4 lenv)) o start vals := by
  induction vals generalizing start with
  | nil => trivial
  | cons v vs ih =>
    have hle := encodeLE_length 4 lenv
    constructor
    · refine Fld32.splice_other (hf := hr.1) (hl := hqlen) ?_
      left
      simp only [bnLenOff, bnCapLimbs] at hcap ⊢
      simp only [List.length_cons] at hcap
      omega
    · apply ih hr.2
      · simp only [bnCapLimbs] at hcap ⊢
        simp only [List.length_cons] at hcap
        omega


/-! ## Word-shift phase -/

theorem bshl_words_stmt_correct
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words bits : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hcapw : ws.length + words ≤ bnCapLimbs) (hne : ws ≠ [])
    (lc : Locals) (m : Mem)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h3 : lc 3 = some (.int IntTy.i32 bits))
    (hAt : BnAt m b o ws)
    (hframe : MemFrame orig m b o) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ bshlWordsStmt .normal ⟨lc', m', ro⟩ ∧
      lc' 0 = some (.ptr b o) ∧
      lc' 2 = some (.int IntTy.i32 words) ∧
      lc' 3 = some (.int IntTy.i32 bits) ∧
      MemFrame orig m' b o ∧
      ∃ blk', m' b = some blk' ∧ o + bnStructSize ≤ blk'.length ∧
        Fld32 blk' (o + bnLenOff) (words + ws.length) ∧
        BnRange blk' o 0 (List.replicate words 0) ∧
        BnRange blk' o words ws := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hsize : o + bnStructSize ≤ blk.length := hf.1.1
  have hlenf : Fld32 blk (o + bnLenOff) ws.length := hf.2
  have hcap184 : ws.length + words ≤ 184 := by simpa only [bnCapLimbs] using hcapw
  have hw31 : words < 2147483648 := by omega
  have hn31 : ws.length < 2147483648 := by omega
  have hrange : BnRange blk o 0 ws := hf.toRangeSelf
  have hcondRaw : evalBin .gt (some IntTy.i32)
      (.int IntTy.i32 words) (.int IntTy.i32 (0 : Nat))
      = .ok (boolVal (decide (words > 0))) :=
    bnEvalBin_gt_i32_small words 0 hw31 (by decide)
  by_cases hwpos : 0 < words
  · have hcondT : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal true) := by
      have hraw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        hcondRaw
      simpa [hwpos] using hraw
    have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
      evBnBase h0 hm hsize
    have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
        (.int IntTy.i32 ws.length) :=
      bshl_evLen h0 hm hsize hlenf
    have hone : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.i32 1))
        (.int IntTy.i32 1) := EvE.const _
    have hnpos : 0 < ws.length := by
      cases ws with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hsubLen : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .sub (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (ws.length - 1)) :=
      EvE.bin hlenEv hone
        (bnEvalBin_sub_i32 ws.length 1 hn31 (by decide) (by omega))
    let lcA : Locals := lc.upd 4 (.int IntTy.i32 (ws.length - 1))
    have hsetA : ExS Gen.prog ⟨lc, m, ro⟩
        (.set 4 (.bin .sub (some IntTy.i32) bshlLenExpr
          (.const (.int IntTy.i32 1)))) .normal ⟨lcA, m, ro⟩ :=
      ExS.set hsubLen
    have h0A : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
    have h2A : lcA 2 = some (.int IntTy.i32 words) := by simp [lcA, Locals.upd, h2]
    have h4A : lcA 4 = some (.int IntTy.i32 (ws.length - 1)) := by
      simp [lcA, Locals.upd]
    have hpref0 : BnRange blk o 0 (ws.take ((ws.length - 1) + 1)) := by
      have heq : ws.take ((ws.length - 1) + 1) = ws := by
        rw [show (ws.length - 1) + 1 = ws.length by omega]
        exact List.take_of_length_le (Nat.le_refl _)
      rw [heq]; exact hrange
    have hcopy0 : BnRange blk o ((ws.length - 1) + 1 + words)
        (ws.drop ((ws.length - 1) + 1)) := by
      have hstart : (ws.length - 1) + 1 + words = ws.length + words := by omega
      have hdrop : ws.drop ((ws.length - 1) + 1) = [] := by
        rw [show (ws.length - 1) + 1 = ws.length by omega]
        exact List.drop_eq_nil_of_le (Nat.le_refl _)
      rw [hstart, hdrop]
      exact BnRange.nil blk o (ws.length + words)
    obtain ⟨lcL0, m1, hloop0, hl0L0, hl4L0, hl2L0, hl3L0, hframe1,
        blk1, hm1, hsize1, hlenf1, hcopy1⟩ :=
      bshl_loop0_correct ro orig b o ws words hro hwords hcapw hwpos
        (ws.length - 1) lcA m blk (by omega) h0A h2A h4A hm hsize hlenf
        hpref0 hcopy0 hframe
    let lcB : Locals := lcL0.upd 4 (.int IntTy.i32 0)
    have hsetB : ExS Gen.prog ⟨lcL0, m1, ro⟩
        (.set 4 (.const (.int IntTy.i32 0))) .normal ⟨lcB, m1, ro⟩ :=
      ExS.set (EvE.const _)
    have h0B : lcB 0 = some (.ptr b o) := by simp [lcB, Locals.upd, hl0L0]
    have h2B : lcB 2 = some (.int IntTy.i32 words) := by
      have h2L0 : lcL0 2 = some (.int IntTy.i32 words) := by
        rw [hl2L0]; simp [lcA, Locals.upd, h2]
      simpa [lcB, Locals.upd] using h2L0
    have h3B : lcB 3 = some (.int IntTy.i32 bits) := by
      have h3L0 : lcL0 3 = some (.int IntTy.i32 bits) := by
        rw [hl3L0]; simp [lcA, Locals.upd, h3]
      simpa [lcB, Locals.upd] using h3L0
    have h4B : lcB 4 = some (.int IntTy.i32 0) := by simp [lcB, Locals.upd]
    have hzero0 : BnRange blk1 o 0 (List.replicate 0 0) := by
      simpa using (BnRange.nil blk1 o 0)
    obtain ⟨lcL1, m2, hloop1, hl0L1, hl2L1, hl3L1, hframe2,
        blk2, hm2, hsize2, hlenf2, hzero2, hcopy2, hcomb2⟩ :=
      bshl_loop1_correct ro orig b o ws words hro hwords hcapw hwpos
        words 0 lcB m1 blk1 (by omega) (by omega) h0B h2B h4B hm1 hsize1 hlenf1
        hzero0 hcopy1 hframe1
    -- store new length words + ws.length
    have hlenEv2 : EvE Gen.prog ⟨lcL1, m2, ro⟩ bshlLenExpr
        (.int IntTy.i32 ws.length) :=
      bshl_evLen hl0L1 hm2 hsize2 hlenf2
    have hcastLen : EvE Gen.prog ⟨lcL1, m2, ro⟩ (.cast IntTy.i32 bshlLenExpr)
        (.int IntTy.i32 ws.length) :=
      EvE.cast hlenEv2 (evalCast_i32_i32_lt ws.length hn31)
    have hvar2Ev : EvE Gen.prog ⟨lcL1, m2, ro⟩ (.var 2)
        (.int IntTy.i32 words) :=
      EvE.var (p := Gen.prog) (s := ⟨lcL1, m2, ro⟩) hl2L1
    have hcastW : EvE Gen.prog ⟨lcL1, m2, ro⟩ (.cast IntTy.i32 (.var 2))
        (.int IntTy.i32 words) :=
      EvE.cast hvar2Ev (evalCast_i32_i32_lt words hw31)
    have haddLen : EvE Gen.prog ⟨lcL1, m2, ro⟩
        (.bin .add (some IntTy.i32) (.cast IntTy.i32 bshlLenExpr)
          (.cast IntTy.i32 (.var 2)))
        (.int IntTy.i32 (ws.length + words)) :=
      EvE.bin hcastLen hcastW
        (bnEvalBin_add_i32 ws.length words hn31 hw31 (by omega))
    have hresLen : EvE Gen.prog ⟨lcL1, m2, ro⟩
        (.cast IntTy.i32
          (.bin .add (some IntTy.i32) (.cast IntTy.i32 bshlLenExpr)
            (.cast IntTy.i32 (.var 2))))
        (.int IntTy.i32 (ws.length + words)) :=
      EvE.cast haddLen (evalCast_i32_i32_lt (ws.length + words) (by omega))
    have hstoreLen : ExS Gen.prog ⟨lcL1, m2, ro⟩ bshlStoreLenPlusWords .normal
        ⟨lcL1, m2.upd b (splice blk2 (o + bnLenOff)
          (encodeLE 4 (ws.length + words))), ro⟩ :=
      bshl_exsStoreLen hl0L1 hm2 hsize2 hresLen hro
    let m3 : Mem := m2.upd b (splice blk2 (o + bnLenOff)
      (encodeLE 4 (ws.length + words)))
    have hseq0 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq bshlL0Init Gen.tg3json__bn_shl_loop0) .normal ⟨lcL0, m1, ro⟩ :=
      ExS.seq hsetA hloop0
    have hseq1 : ExS Gen.prog ⟨lcL0, m1, ro⟩
        (.seq bshlL1Init Gen.tg3json__bn_shl_loop1) .normal ⟨lcL1, m2, ro⟩ :=
      ExS.seq hsetB hloop1
    have hseq2 : ExS Gen.prog ⟨lcL0, m1, ro⟩
        (.seq (.seq bshlL1Init Gen.tg3json__bn_shl_loop1) bshlStoreLenPlusWords)
        .normal ⟨lcL1, m3, ro⟩ :=
      ExS.seq hseq1 hstoreLen
    have hbranch : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq (.seq bshlL0Init Gen.tg3json__bn_shl_loop0)
          (.seq (.seq bshlL1Init Gen.tg3json__bn_shl_loop1) bshlStoreLenPlusWords))
        .normal ⟨lcL1, m3, ro⟩ :=
      ExS.seq hseq0 hseq2
    have hwordsExs : ExS Gen.prog ⟨lc, m, ro⟩ bshlWordsStmt .normal
        ⟨lcL1, m3, ro⟩ :=
      ExS.ite (bc := true) hcondT (truthy_boolVal true) hbranch
    -- memory facts after the length store
    have hq4 : (o + bnLenOff) + 4 ≤ blk2.length := by
      have hs := hsize2; simp only [bnStructSize, bnLenOff] at hs ⊢; omega
    have hqlen6 : (o + bnLenOff) + (encodeLE 4 (ws.length + words)).length ≤
        blk2.length := by
      have hle := encodeLE_length 4 (ws.length + words)
      omega
    have hm3 : m3 b = some (splice blk2 (o + bnLenOff)
        (encodeLE 4 (ws.length + words))) := Mem.upd_same m2 b _
    have hsize3 : o + bnStructSize ≤
        (splice blk2 (o + bnLenOff) (encodeLE 4 (ws.length + words))).length := by
      rw [splice_length _ _ _ hqlen6]; exact hsize2
    have hlenf3 : Fld32 (splice blk2 (o + bnLenOff)
        (encodeLE 4 (ws.length + words))) (o + bnLenOff) (words + ws.length) := by
      have h := Fld32.splice_same (blk := blk2) (o := o + bnLenOff)
        (v := ws.length + words) hq4 (by omega)
      simpa [Nat.add_comm] using h
    have hframe3 : MemFrame orig m3 b o := by
      have hlo : o ≤ o + bnLenOff := by simp only [bnLenOff]; omega
      have hhi : (o + bnLenOff) + (encodeLE 4 (ws.length + words)).length ≤
          o + bnStructSize := by
        have hle := encodeLE_length 4 (ws.length + words)
        simp only [bnLenOff, bnStructSize]; omega
      have h := hframe2.upd_splice (b := b) (o := o) (q := o + bnLenOff)
        (blk' := blk2) (bs := encodeLE 4 (ws.length + words)) hlo hhi hm2 hqlen6
      simpa [m3] using h
    have hzero3 : BnRange (splice blk2 (o + bnLenOff)
        (encodeLE 4 (ws.length + words))) o 0 (List.replicate words 0) := by
      have hcap0 : 0 + (List.replicate words 0).length ≤ bnCapLimbs := by
        rw [List.length_replicate]; simp only [bnCapLimbs]; omega
      exact hzero2.splice_end hcap0 hqlen6
    have hcopy3 : BnRange (splice blk2 (o + bnLenOff)
        (encodeLE 4 (ws.length + words))) o words ws := by
      have hcap1 : words + ws.length ≤ bnCapLimbs := by omega
      exact hcopy2.splice_end hcap1 hqlen6
    have hl3out : lcL1 3 = some (.int IntTy.i32 bits) := by
      rw [hl3L1]; exact h3B
    exact ⟨lcL1, m3, hwordsExs, hl0L1, hl2L1, hl3out, hframe3,
      splice blk2 (o + bnLenOff) (encodeLE 4 (ws.length + words)),
      hm3, hsize3, hlenf3, hzero3, hcopy3⟩
  · have hwEq : words = 0 := by omega
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      have hraw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        hcondRaw
      have hnot : ¬ (words > 0) := by omega
      simpa [hnot] using hraw
    have hwordsExs : ExS Gen.prog ⟨lc, m, ro⟩ bshlWordsStmt .normal
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    have hlenf' : Fld32 blk (o + bnLenOff) (words + ws.length) := by
      rw [hwEq]; simpa using hlenf
    have hzero' : BnRange blk o 0 (List.replicate words 0) := by
      rw [hwEq]; simpa using (BnRange.nil blk o 0)
    have hcopy' : BnRange blk o words ws := by
      rw [hwEq]; exact hrange
    exact ⟨lc, m, hwordsExs, h0, h2, h3, hframe, blk, hm, hsize, hlenf', hzero', hcopy'⟩


theorem coreShlBits_length_top (ws : List Nat) (bits : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296) :
    (coreShlBits ws bits 0).length =
      ws.length + (if coreShlTopCarry ws bits = 0 then 0 else 1) := by
  cases ws with
  | nil => simp [coreShlBits, coreShlTopCarry]
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    exact coreShlBits_length_cons w rest bits 0 hbits hw hws'

theorem coreShlBits_take_eq_of_top_zero (ws : List Nat) (bits : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (htop : coreShlTopCarry ws bits = 0) :
    (coreShlBits ws bits 0).take ws.length = coreShlBits ws bits 0 := by
  cases ws with
  | nil => simp [coreShlBits]
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hta := coreShlBits_take_append (w :: rest) bits 0 hbits hws
      (Nat.pow_pos (by decide) : 0 < (2 : Nat) ^ bits)
    have htop' : coreShlTopCarry (w :: rest) bits = 0 := htop
    simp only [htop', if_true, List.append_nil] at hta
    exact hta.symm

theorem coreShlBits_take_append_top (ws : List Nat) (bits : Nat)
    (hbits : bits < 32) (hws : ∀ w ∈ ws, w < 4294967296)
    (htop : coreShlTopCarry ws bits ≠ 0) :
    (coreShlBits ws bits 0).take ws.length ++ [coreShlTopCarry ws bits] =
      coreShlBits ws bits 0 := by
  cases ws with
  | nil => simp [coreShlTopCarry] at htop
  | cons w rest =>
    have hw : w < 4294967296 := hws w (by simp)
    have hws' : ∀ v ∈ rest, v < 4294967296 := fun v hv => hws v (by simp [hv])
    have hta := coreShlBits_take_append (w :: rest) bits 0 hbits hws
      (Nat.pow_pos (by decide) : 0 < (2 : Nat) ^ bits)
    have htop' : coreShlTopCarry (w :: rest) bits ≠ 0 := htop
    simp only [if_neg htop'] at hta
    exact hta.symm


/-! ## Bit-shift phase -/

theorem bshl_bits_stmt_correct
    (ro : Bool) (orig : Mem) (b o : Nat) (ws : List Nat) (words bits : Nat)
    (hro : ro = false) (hwords : ∀ v ∈ ws, v < 4294967296)
    (hbits31 : bits < 32)
    (hcapfull : ws.length + words + (if bits = 0 then 0 else 1) ≤ bnCapLimbs)
    (lc : Locals) (m : Mem) (blk : Block)
    (h0 : lc 0 = some (.ptr b o))
    (h2 : lc 2 = some (.int IntTy.i32 words))
    (h3 : lc 3 = some (.int IntTy.i32 bits))
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) (words + ws.length))
    (hlow : BnRange blk o 0 (List.replicate words 0))
    (hcopy : BnRange blk o words ws)
    (hframe : MemFrame orig m b o) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ bshlBitsStmt .normal ⟨lc', m', ro⟩ ∧
      lc' 0 = some (.ptr b o) ∧
      MemFrame orig m' b o ∧
      ∃ blk', m' b = some blk' ∧ o + bnStructSize ≤ blk'.length ∧
        BnFields blk' o (List.replicate words 0 ++ coreShlBits ws bits 0) := by
  have hcapfull184 : ws.length + words + (if bits = 0 then 0 else 1) ≤ 184 := by
    simpa only [bnCapLimbs] using hcapfull
  have htopB : coreShlTopCarry ws bits < 4294967296 := by
    unfold coreShlTopCarry
    cases hlast : ws.getLast? with
    | none => simp only; decide
    | some w =>
      have hw : w < 4294967296 := hwords w (List.mem_of_getLast? hlast)
      simp only
      have hle := Nat.div_le_self w (2 ^ (32 - bits))
      omega
  by_cases hbits0 : bits = 0
  · -- bits = 0: skip
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      have hraw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h3)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_gt_i32_small bits 0 (by omega) (by decide))
      have hnot : ¬ (bits > 0) := by omega
      simpa [hnot] using hraw
    have hbitsExs : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitsStmt .normal
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    have hrawEq : coreShlBits ws bits 0 = ws := by
      rw [hbits0]; exact coreShlBits_bits0 ws hwords
    have hcopy' : BnRange blk o (0 + (List.replicate words 0).length) ws := by
      rw [List.length_replicate, Nat.zero_add]; exact hcopy
    have hrangeW : BnRange blk o 0 (List.replicate words 0 ++ ws) :=
      hlow.append hcopy'
    have hrange : BnRange blk o 0 (List.replicate words 0 ++ coreShlBits ws bits 0) := by
      rw [hrawEq]; exact hrangeW
    have hlenEq : (List.replicate words 0 ++ coreShlBits ws bits 0).length =
        words + ws.length := by
      rw [List.length_append, List.length_replicate, hrawEq]
    have hlenfOut : Fld32 blk (o + bnLenOff)
        (List.replicate words 0 ++ coreShlBits ws bits 0).length := by
      have h := hlenf
      rw [← hlenEq] at h
      exact h
    have hwordsShl : ∀ v ∈ coreShlBits ws bits 0, v < 4294967296 := by
      rw [hrawEq]; exact hwords
    have hwordsOut : ∀ v ∈ List.replicate words 0 ++ coreShlBits ws bits 0,
        v < 4294967296 := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rw [List.mem_replicate] at hv
        rcases hv with ⟨_, rfl⟩
        decide
      · exact hwordsShl v hv
    have hcapList : (List.replicate words 0 ++ coreShlBits ws bits 0).length ≤
        bnCapLimbs := by
      have hcapw : ws.length + words ≤ bnCapLimbs := by
        have h := hcapfull
        rw [hbits0] at h
        simpa using h
      rw [hlenEq]
      have h := hcapw
      simp only [bnCapLimbs] at h ⊢
      omega
    have hbody := hrange.toBnBody hsize hcapList hwordsOut
    exact ⟨lc, m, hbitsExs, h0, hframe, blk, hm, hsize, ⟨hbody, hlenfOut⟩⟩
  · -- bits > 0
    have hbitspos : 0 < bits := by omega
    have hcapb : ws.length + words + 1 ≤ bnCapLimbs := by
      have h := hcapfull
      simp only [hbits0, if_false] at h
      exact h
    have hcap184b : ws.length + words + 1 ≤ 184 := by
      simpa only [bnCapLimbs] using hcapb
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (boolVal true) := by
      have hraw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h3)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_gt_i32_small bits 0 (by omega) (by decide))
      simpa [hbitspos] using hraw
    -- carry = 0
    let lcA : Locals := lc.upd 5 (.int IntTy.u32 0)
    have hset5 : ExS Gen.prog ⟨lc, m, ro⟩
        (.set 5 (.const (.int IntTy.u32 0))) .normal ⟨lcA, m, ro⟩ :=
      ExS.set (EvE.const _)
    have h0A : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
    have h2A : lcA 2 = some (.int IntTy.i32 words) := by simp [lcA, Locals.upd, h2]
    have h3A : lcA 3 = some (.int IntTy.i32 bits) := by simp [lcA, Locals.upd, h3]
    -- i = words
    let lcB : Locals := lcA.upd 4 (.int IntTy.i32 words)
    have hvar2 : EvE Gen.prog ⟨lcA, m, ro⟩ (.var 2)
        (.int IntTy.i32 words) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) h2A
    have hset4 : ExS Gen.prog ⟨lcA, m, ro⟩ (.set 4 (.var 2)) .normal
        ⟨lcB, m, ro⟩ := ExS.set hvar2
    have h0B : lcB 0 = some (.ptr b o) := by simp [lcB, Locals.upd, h0A]
    have h2B : lcB 2 = some (.int IntTy.i32 words) := by simp [lcB, Locals.upd, h2A]
    have h3B : lcB 3 = some (.int IntTy.i32 bits) := by simp [lcB, Locals.upd, h3A]
    have h4B : lcB 4 = some (.int IntTy.i32 (words + 0)) := by
      have h : lcB 4 = some (.int IntTy.i32 words) := by simp [lcB, Locals.upd]
      simpa using h
    have h5B : lcB 5 = some (.int IntTy.u32 (coreShlCarryAt ws bits 0)) := by
      have h : lcB 5 = some (.int IntTy.u32 0) := by simp [lcB, lcA, Locals.upd]
      simpa [coreShlCarryAt] using h
    have hproc0 : BnRange blk o words ((coreShlBits ws bits 0).take 0) := by
      simpa using (BnRange.nil blk o words)
    have hunproc0 : BnRange blk o (words + 0) (ws.drop 0) := by
      simpa using hcopy
    obtain ⟨lcL, m1, hloop2, hl0L, hl5L, hframe1,
        blk1, hm1, hsize1, hlenf1, hlow1, hproc1⟩ :=
      bshl_loop2_correct ro orig b o ws words bits hro hwords hbits31 hbitspos hcapb
        ws.length 0 lcB m blk (by omega) (by omega) h0B h2B h3B h4B h5B
        hm hsize hlenf hlow hproc0 hunproc0 hframe
    have htopEq : coreShlCarryAt ws bits ws.length = coreShlTopCarry ws bits :=
      (coreShlTopCarry_eq_carryAt ws bits).symm
    have hl5top : lcL 5 = some (.int IntTy.u32 (coreShlTopCarry ws bits)) := by
      have h := hl5L
      rw [htopEq] at h
      exact h
    have hneEvRaw : EvE Gen.prog ⟨lcL, m1, ro⟩
        (.bin .ne (some IntTy.u32) (.var 5) (.const (.int IntTy.u32 0)))
        (boolVal (decide (coreShlTopCarry ws bits ≠ 0))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lcL, m1, ro⟩) hl5top)
        (EvE.const (p := Gen.prog) (s := ⟨lcL, m1, ro⟩) (.int IntTy.u32 0))
        (bnEvalBin_ne_u32 (coreShlTopCarry ws bits) 0 htopB (by decide))
    by_cases htopzero : coreShlTopCarry ws bits = 0
    · -- no top carry
      have hcondCarryF : EvE Gen.prog ⟨lcL, m1, ro⟩ bshlCarryCond (boolVal false) := by
        simpa [bshlCarryCond, htopzero] using hneEvRaw
      have hcarrySkip : ExS Gen.prog ⟨lcL, m1, ro⟩
          (.ite bshlCarryCond (.seq bshlStoreTop bshlIncLen) .skip) .normal
          ⟨lcL, m1, ro⟩ :=
        ExS.ite (bc := false) hcondCarryF (truthy_boolVal false) ExS.skip
      have hbitBody : ExS Gen.prog ⟨lcA, m, ro⟩
          (.seq (.seq (.set 4 (.var 2)) Gen.tg3json__bn_shl_loop2)
            (.ite bshlCarryCond (.seq bshlStoreTop bshlIncLen) .skip))
          .normal ⟨lcL, m1, ro⟩ :=
        ExS.seq (ExS.seq hset4 hloop2) hcarrySkip
      have hbitsExs : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitsStmt .normal
          ⟨lcL, m1, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hset5 hbitBody)
      have htake := coreShlBits_take_eq_of_top_zero ws bits hbits31 hwords htopzero
      have hproc1' : BnRange blk1 o words (coreShlBits ws bits 0) := by
        have h := hproc1
        rw [htake] at h
        exact h
      have hproc1'' : BnRange blk1 o (0 + (List.replicate words 0).length)
          (coreShlBits ws bits 0) := by
        rw [List.length_replicate, Nat.zero_add]; exact hproc1'
      have hrange : BnRange blk1 o 0
          (List.replicate words 0 ++ coreShlBits ws bits 0) :=
        hlow1.append hproc1''
      have hrawLen : (coreShlBits ws bits 0).length = ws.length := by
        have h := coreShlBits_length_top ws bits hbits31 hwords
        simpa [htopzero] using h
      have hlenEq : (List.replicate words 0 ++ coreShlBits ws bits 0).length =
          words + ws.length := by
        rw [List.length_append, List.length_replicate, hrawLen]
      have hlenfOut : Fld32 blk1 (o + bnLenOff)
          (List.replicate words 0 ++ coreShlBits ws bits 0).length := by
        have h := hlenf1
        rw [← hlenEq] at h
        exact h
      have hwordsRaw : ∀ v ∈ coreShlBits ws bits 0, v < 4294967296 :=
        coreShlBits_lt ws bits 0 hbits31 hwords (Nat.pow_pos (by decide))
      have hwordsOut : ∀ v ∈ List.replicate words 0 ++ coreShlBits ws bits 0,
          v < 4294967296 := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · rw [List.mem_replicate] at hv
          rcases hv with ⟨_, rfl⟩
          decide
        · exact hwordsRaw v hv
      have hcapList : (List.replicate words 0 ++ coreShlBits ws bits 0).length ≤
          bnCapLimbs := by
        rw [hlenEq]
        simp only [bnCapLimbs] at hcap184b ⊢
        omega
      have hbody := hrange.toBnBody hsize1 hcapList hwordsOut
      exact ⟨lcL, m1, hbitsExs, hl0L, hframe1, blk1, hm1, hsize1,
        ⟨hbody, hlenfOut⟩⟩
    · -- store top carry and extend length
      have htopneq : coreShlTopCarry ws bits ≠ 0 := htopzero
      have hcondCarryT : EvE Gen.prog ⟨lcL, m1, ro⟩ bshlCarryCond (boolVal true) := by
        simpa [bshlCarryCond, htopneq] using hneEvRaw
      have hbase1 : EvE Gen.prog ⟨lcL, m1, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBase hl0L hm1 hsize1
      have hlenEvTop : EvE Gen.prog ⟨lcL, m1, ro⟩ bshlLenExpr
          (.int IntTy.i32 (words + ws.length)) :=
        bshl_evLen hl0L hm1 hsize1 hlenf1
      have hnw31 : words + ws.length < 2147483648 := by omega
      have hnw184 : words + ws.length < 184 := by omega
      have hboundTop : o + 4 * (words + ws.length) + 4 ≤ blk1.length := by
        have hs := hsize1; simp only [bnStructSize] at hs; omega
      have hvalTop : EvE Gen.prog ⟨lcL, m1, ro⟩ (.var 5)
          (.int IntTy.u32 (coreShlTopCarry ws bits)) :=
        EvE.var (p := Gen.prog) (s := ⟨lcL, m1, ro⟩) hl5top
      let blk2 : Block := splice blk1 (o + 4 * (words + ws.length))
        (encodeLE 4 (coreShlTopCarry ws bits))
      let m2 : Mem := m1.upd b blk2
      have htopStore : ExS Gen.prog ⟨lcL, m1, ro⟩ bshlStoreTop .normal
          ⟨lcL, m2, ro⟩ := by
        have h := bshl_exsStoreLimb hbase1 hlenEvTop hnw31 hvalTop hro hm1 hboundTop
        simpa [m2, blk2, bshlStoreTop] using h
      have hqlenTop : (o + 4 * (words + ws.length)) +
          (encodeLE 4 (coreShlTopCarry ws bits)).length ≤ blk1.length := by
        have hle := encodeLE_length 4 (coreShlTopCarry ws bits); omega
      have hm2 : m2 b = some blk2 := Mem.upd_same m1 b _
      have hsize2 : o + bnStructSize ≤ blk2.length := by
        have h : o + bnStructSize ≤
            (splice blk1 (o + 4 * (words + ws.length))
              (encodeLE 4 (coreShlTopCarry ws bits))).length := by
          rw [splice_length _ _ _ hqlenTop]; exact hsize1
        simpa [blk2] using h
      have hpk184 : words + ws.length < bnCapLimbs := by
        simp only [bnCapLimbs]; omega
      have hlenf2 : Fld32 blk2 (o + bnLenOff) (words + ws.length) := by
        have h := hlenf1.spliceLimb_len hpk184 hqlenTop
        simpa [blk2] using h
      have hlow2 : BnRange blk2 o 0 (List.replicate words 0) := by
        have hout : (words + ws.length) < 0 ∨
            0 + (List.replicate words 0).length ≤ words + ws.length := by
          right; rw [List.length_replicate]; omega
        have h := hlow1.splice_outside hout hqlenTop
        simpa [blk2] using h
      have hlen_take : ((coreShlBits ws bits 0).take ws.length).length = ws.length := by
        rw [List.length_take]
        exact Nat.min_eq_left (by
          have h := coreShlBits_length_ge ws bits 0; omega)
      have hbound' : o + 4 * (words + ((coreShlBits ws bits 0).take ws.length).length) + 4 ≤
          blk1.length := by
        rw [hlen_take]; exact hboundTop
      have hsp := hproc1.splice_append_one (v := coreShlTopCarry ws bits) htopB hbound'
      have hoff_eq : o + 4 * (words + ((coreShlBits ws bits 0).take ws.length).length) =
          o + 4 * (words + ws.length) := by rw [hlen_take]
      rw [hoff_eq] at hsp
      have htakeApp := coreShlBits_take_append_top ws bits hbits31 hwords htopneq
      have hproc2 : BnRange blk2 o words (coreShlBits ws bits 0) := by
        rw [← htakeApp]
        simpa [blk2] using hsp
      have hframe2 : MemFrame orig m2 b o := by
        have hlo : o ≤ o + 4 * (words + ws.length) := by omega
        have hhi : (o + 4 * (words + ws.length)) +
            (encodeLE 4 (coreShlTopCarry ws bits)).length ≤ o + bnStructSize := by
          have hle := encodeLE_length 4 (coreShlTopCarry ws bits)
          simp only [bnStructSize]; omega
        have h := hframe1.upd_splice (b := b) (o := o)
          (q := o + 4 * (words + ws.length))
          (blk' := blk1) (bs := encodeLE 4 (coreShlTopCarry ws bits))
          hlo hhi hm1 hqlenTop
        simpa [m2, blk2, bshlStoreTop] using h
      -- extend length to words + ws.length + 1
      have hlenEvInc : EvE Gen.prog ⟨lcL, m2, ro⟩ bshlLenExpr
          (.int IntTy.i32 (words + ws.length)) :=
        bshl_evLen hl0L hm2 hsize2 hlenf2
      have hcastLenInc : EvE Gen.prog ⟨lcL, m2, ro⟩
          (.cast IntTy.i32 bshlLenExpr)
          (.int IntTy.i32 (words + ws.length)) :=
        EvE.cast hlenEvInc (evalCast_i32_i32_lt (words + ws.length) (by omega))
      have hconstInc : EvE Gen.prog ⟨lcL, m2, ro⟩
          (.const (.int IntTy.i32 1)) (.int IntTy.i32 1) :=
        EvE.const _
      have haddInc : EvE Gen.prog ⟨lcL, m2, ro⟩
          (.bin .add (some IntTy.i32) (.cast IntTy.i32 bshlLenExpr)
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (words + ws.length + 1)) :=
        EvE.bin hcastLenInc hconstInc
          (bnEvalBin_add_i32 (words + ws.length) 1 (by omega) (by decide) (by omega))
      have hresInc : EvE Gen.prog ⟨lcL, m2, ro⟩
          (.cast IntTy.i32
            (.bin .add (some IntTy.i32) (.cast IntTy.i32 bshlLenExpr)
              (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (words + ws.length + 1)) :=
        EvE.cast haddInc (evalCast_i32_i32_lt (words + ws.length + 1) (by omega))
      have hq4len : (o + bnLenOff) + 4 ≤ blk2.length := by
        have hs := hsize2; simp only [bnStructSize, bnLenOff] at hs ⊢; omega
      have hqlenLen : (o + bnLenOff) +
          (encodeLE 4 (words + ws.length + 1)).length ≤ blk2.length := by
        have hle := encodeLE_length 4 (words + ws.length + 1); omega
      let blk3 : Block := splice blk2 (o + bnLenOff)
        (encodeLE 4 (words + ws.length + 1))
      let m3 : Mem := m2.upd b blk3
      have hincStore : ExS Gen.prog ⟨lcL, m2, ro⟩ bshlIncLen .normal
          ⟨lcL, m3, ro⟩ := by
        have h := bshl_exsStoreLen hl0L hm2 hsize2 hresInc hro
        simpa [m3, blk3, bshlIncLen] using h
      have hm3 : m3 b = some blk3 := Mem.upd_same m2 b _
      have hsize3 : o + bnStructSize ≤ blk3.length := by
        have h : o + bnStructSize ≤
            (splice blk2 (o + bnLenOff) (encodeLE 4 (words + ws.length + 1))).length := by
          rw [splice_length _ _ _ hqlenLen]; exact hsize2
        simpa [blk3] using h
      have hlenf3 : Fld32 blk3 (o + bnLenOff) (words + ws.length + 1) := by
        have h := Fld32.splice_same (blk := blk2) (o := o + bnLenOff)
          (v := words + ws.length + 1) hq4len (by omega)
        simpa [blk3] using h
      have hframe3 : MemFrame orig m3 b o := by
        have hlo : o ≤ o + bnLenOff := by simp only [bnLenOff]; omega
        have hhi : (o + bnLenOff) +
            (encodeLE 4 (words + ws.length + 1)).length ≤ o + bnStructSize := by
          have hle := encodeLE_length 4 (words + ws.length + 1)
          simp only [bnLenOff, bnStructSize]; omega
        have h := hframe2.upd_splice (b := b) (o := o) (q := o + bnLenOff)
          (blk' := blk2) (bs := encodeLE 4 (words + ws.length + 1))
          hlo hhi hm2 hqlenLen
        simpa [m3, blk3, bshlIncLen] using h
      have hlow3 : BnRange blk3 o 0 (List.replicate words 0) := by
        have hcap0 : 0 + (List.replicate words 0).length ≤ bnCapLimbs := by
          rw [List.length_replicate]; simp only [bnCapLimbs]; omega
        have h := hlow2.splice_end hcap0 hqlenLen
        simpa [blk3] using h
      have hrawLen : (coreShlBits ws bits 0).length = ws.length + 1 := by
        have h := coreShlBits_length_top ws bits hbits31 hwords
        simpa [htopneq] using h
      have hproc3 : BnRange blk3 o words (coreShlBits ws bits 0) := by
        have hcapRaw : words + (coreShlBits ws bits 0).length ≤ bnCapLimbs := by
          rw [hrawLen]
          simp only [bnCapLimbs] at hcap184b ⊢
          omega
        have h := hproc2.splice_end hcapRaw hqlenLen
        simpa [blk3] using h
      have hproc3' : BnRange blk3 o (0 + (List.replicate words 0).length)
          (coreShlBits ws bits 0) := by
        rw [List.length_replicate, Nat.zero_add]; exact hproc3
      have hrange : BnRange blk3 o 0
          (List.replicate words 0 ++ coreShlBits ws bits 0) :=
        hlow3.append hproc3'
      have hwordsRaw : ∀ v ∈ coreShlBits ws bits 0, v < 4294967296 :=
        coreShlBits_lt ws bits 0 hbits31 hwords (Nat.pow_pos (by decide))
      have hwordsOut : ∀ v ∈ List.replicate words 0 ++ coreShlBits ws bits 0,
          v < 4294967296 := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · rw [List.mem_replicate] at hv
          rcases hv with ⟨_, rfl⟩
          decide
        · exact hwordsRaw v hv
      have hcapList : (List.replicate words 0 ++ coreShlBits ws bits 0).length ≤
          bnCapLimbs := by
        rw [List.length_append, List.length_replicate, hrawLen]
        simp only [bnCapLimbs] at hcap184b ⊢
        omega
      have hlenEq : (List.replicate words 0 ++ coreShlBits ws bits 0).length =
          words + ws.length + 1 := by
        rw [List.length_append, List.length_replicate, hrawLen]
        omega
      have hlenfOut : Fld32 blk3 (o + bnLenOff)
          (List.replicate words 0 ++ coreShlBits ws bits 0).length := by
        have h := hlenf3
        rw [← hlenEq] at h
        exact h
      have hbody := hrange.toBnBody hsize3 hcapList hwordsOut
      have hcarryT : ExS Gen.prog ⟨lcL, m1, ro⟩
          (.ite bshlCarryCond (.seq bshlStoreTop bshlIncLen) .skip) .normal
          ⟨lcL, m3, ro⟩ :=
        ExS.ite (bc := true) hcondCarryT (truthy_boolVal true)
          (ExS.seq htopStore hincStore)
      have hbitBody : ExS Gen.prog ⟨lcA, m, ro⟩
          (.seq (.seq (.set 4 (.var 2)) Gen.tg3json__bn_shl_loop2)
            (.ite bshlCarryCond (.seq bshlStoreTop bshlIncLen) .skip))
          .normal ⟨lcL, m3, ro⟩ :=
        ExS.seq (ExS.seq hset4 hloop2) hcarryT
      have hbitsExs : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitsStmt .normal
          ⟨lcL, m3, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hset5 hbitBody)
      exact ⟨lcL, m3, hbitsExs, hl0L, hframe3, blk3, hm3, hsize3,
        ⟨hbody, hlenfOut⟩⟩


/-! ## Early return -/

theorem bshl_early_body
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (blk : Block)
    (ws : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i32 k))
    (hk32 : k < 4294967296)
    (hm : m b = some blk)
    (hsize : o + bnStructSize ≤ blk.length)
    (hlenf : Fld32 blk (o + bnLenOff) ws.length)
    (hro : ro = false)
    (hcond : IntTy.toInt IntTy.i32 k ≤ 0 ∨ ws.length = 0) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
  have hleRaw : evalBin .le (some IntTy.i32)
      (.int IntTy.i32 k) (.int IntTy.i32 (0 : Nat))
      = .ok (boolVal (decide (IntTy.toInt IntTy.i32 k ≤ 0))) :=
    bnEvalBin_le_i32 k 0 hk32 (by decide)
  have hlenEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
      (.int IntTy.i32 ws.length) :=
    bshl_evLen h0 hm hsize hlenf
  have hcondEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlEarlyCond (boolVal true) := by
    by_cases hle : IntTy.toInt IntTy.i32 k ≤ 0
    · have hleEv : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (boolVal true) := by
        have hraw := EvE.bin
          (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
          hleRaw
        have hd : decide (IntTy.toInt IntTy.i32 k ≤ 0) = true := decide_eq_true hle
        simpa [hd] using hraw
      exact EvE.lor_true hleEv (truthy_boolVal true)
    · have hzero : ws.length = 0 := hcond.resolve_left hle
      have hleEv : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (boolVal false) := by
        have hraw := EvE.bin
          (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
          hleRaw
        have hd : decide (IntTy.toInt IntTy.i32 k ≤ 0) = false := decide_eq_false hle
        simpa [hd] using hraw
      have hlenEv0 : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr (.int IntTy.i32 0) := by
        have h := hlenEv
        rw [hzero] at h
        exact h
      have heqEv : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .eq (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 0)))
          (boolVal true) := by
        have hraw := EvE.bin hlenEv0
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
          (bnEvalBin_eq_i32 0 0 (by decide) (by decide))
        simpa using hraw
      exact EvE.lor_false hleEv (truthy_boolVal false) heqEv (truthy_boolVal true)
  have hearlyStmt : ExS Gen.prog ⟨lc, m, ro⟩ bshlEarlyStmt
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ :=
    ExS.ite (bc := true) hcondEv (truthy_boolVal true)
      (ExS.ret (EvE.const (.int IntTy.i32 1)))
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
    rw [bshl_body_eq]
    exact ExS.seq_ret hearlyStmt
  exact hbody

theorem tg3json__bn_shl_early_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i32 k))
    (hk32 : k < 4294967296)
    (hAt : BnAt m b o ws)
    (hro : ro = false)
    (hcond : IntTy.toInt IntTy.i32 k ≤ 0 ∨ ws.length = 0) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc, m', ro⟩ ∧
      m' = m ∧ BnAt m' b o ws ∧ MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hbody := bshl_early_body lc m ro b o blk ws k h0 h1 hk32 hm hf.1.1 hf.2 hro hcond
  exact ⟨m, hbody, rfl, ⟨blk, hm, hf, hcanon⟩, MemFrame.refl m b o⟩


/-! ## Main theorem -/

theorem tg3json__bn_shl_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i32 k))
    (hAt : BnAt m b o ws)
    (hklt : k < bnCapBits)
    (hkpos : 0 < k)
    (hfit : bnShlFits ws k)
    (hro : ro = false) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ ∧
      BnAt m' b o (bnShlLimbs ws k) ∧
      bnVal (bnShlLimbs ws k) = bnVal ws * 2 ^ k ∧
      MemFrame m m' b o := by
  have hklt' : k < 5888 := by simpa only [bnCapBits] using hklt
  have hk31 : k < 2147483648 := by omega
  have hk32 : k < 4294967296 := by omega
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hsize : o + bnStructSize ≤ blk.length := hf.1.1
  have hlenf : Fld32 blk (o + bnLenOff) ws.length := hf.2
  have hwords : ∀ w ∈ ws, w < 4294967296 := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact hf.1.2.2.1 i hi
  by_cases hwsnil : ws = []
  · -- empty input: early return 1
    have hcond : IntTy.toInt IntTy.i32 k ≤ 0 ∨ ws.length = 0 :=
      Or.inr (by simp [hwsnil])
    obtain ⟨m', hbody, hm'eq, hAt', hfrm'⟩ :=
      tg3json__bn_shl_early_correct lc m ro b o ws k h0 h1 hk32
        ⟨blk, hm, hf, hcanon⟩ hro hcond
    have hlimbs : bnShlLimbs ws k = [] := by
      rw [hwsnil]; exact bnShlLimbs_nil k
    refine ⟨lc, m', hbody, ?_, ?_, ?_⟩
    · rw [hm'eq, hlimbs]
      have hAt0 : BnAt m b o [] := by
        have hfl := hf
        rw [hwsnil] at hfl
        have hc := hcanon
        rw [hwsnil] at hc
        exact ⟨blk, hm, hfl, hc⟩
      exact hAt0
    · rw [hlimbs, hwsnil]; simp [bnVal]
    · exact hfrm'
  · have hne : ws ≠ [] := hwsnil
    have hnpos : 0 < ws.length := by
      cases ws with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hn31 : ws.length < 2147483648 := by
      have h := hfit.2; omega
    have hn32 : ws.length < 4294967296 := by omega
    have hbits31 : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hw184 : k / 32 < 2147483648 := by
      have h := hfit.2; omega
    have hwEq : (k / 32) + ws.length = ws.length + k / 32 := Nat.add_comm _ _
    -- early condition false
    have hleFalse : ¬ (IntTy.toInt IntTy.i32 k ≤ 0) := by
      have hto := bnToInt_i32_lt_half hk31
      rw [hto]; omega
    have hleEv : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      have hraw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_le_i32 k 0 hk32 (by decide))
      have hd : decide (IntTy.toInt IntTy.i32 k ≤
          IntTy.toInt IntTy.i32 0) = false := by
        apply decide_eq_false
        rw [toInt_i32_zero]
        exact hleFalse
      simpa [hd] using hraw
    have hlenEv0 : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
        (.int IntTy.i32 ws.length) :=
      bshl_evLen h0 hm hsize hlenf
    have hlenNe0 : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .eq (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      have hraw := EvE.bin hlenEv0
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_eq_i32 ws.length 0 hn32 (by decide))
      have hto := bnToInt_i32_lt_half hn31
      have hd : decide (IntTy.toInt IntTy.i32 ws.length =
          IntTy.toInt IntTy.i32 (0 : Nat)) = false := by
        apply decide_eq_false
        rw [hto, toInt_i32_zero]
        omega
      simpa [hd] using hraw
    have hearlyCondF : EvE Gen.prog ⟨lc, m, ro⟩ bshlEarlyCond (boolVal false) :=
      EvE.lor_false hleEv (truthy_boolVal false) hlenNe0 (truthy_boolVal false)
    have hearlySkip : ExS Gen.prog ⟨lc, m, ro⟩ bshlEarlyStmt .normal
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hearlyCondF (truthy_boolVal false) ExS.skip
    -- bit-length capacity check false
    have hbitlenLe : bnBitLen ws ≤ 5888 := by
      have h := bshl_bnBitLen_le hf.1.2.1 hwords
      simpa only [bnCapBits] using h
    have hbitlen31 : bnBitLen ws < 2147483648 := by omega
    have hsum31 : bnBitLen ws + k < 2147483648 := by omega
    have hcallBitlen : EvE Gen.prog ⟨lc, m, ro⟩ (.call 87 [(.var 0)])
        (.int IntTy.i32 (bnBitLen ws)) := by
      have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [(.var 0)] [.ptr b o] :=
        EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h0) EvArgs.nil
      obtain ⟨lcB, hbodyB⟩ :=
        tg3json__bn_bitlen_correct_any (frameLocals [0] [.ptr b o]) m true
          b o ws (by simp [frameLocals]) ⟨blk, hm, hf, hcanon⟩
      exact EvE.call (f := 87) (fn := Gen.tg3json__bn_bitlen)
        hargs rfl rfl hbodyB
    have haddBitsEv : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .add (some IntTy.i32) (.call 87 [(.var 0)]) (.var 1))
        (.int IntTy.i32 (bnBitLen ws + k)) :=
      EvE.bin hcallBitlen
        (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
        (bnEvalBin_add_i32 (bnBitLen ws) k hbitlen31 hk31 hsum31)
    have hmulConst : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .mul (some IntTy.i32) (.const (.int IntTy.i32 184))
          (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 5888) :=
      EvE.bin (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 184))
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 32))
        (bnEvalBin_mul_i32 184 32 (by decide) (by decide) (by decide))
    have hbitcapFalse : ¬ (bnBitLen ws + k > 5888) := by
      have h := hfit.1; omega
    have hbitcapEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlBitCapCond (boolVal false) := by
      have hraw := EvE.bin haddBitsEv hmulConst
        (bnEvalBin_gt_i32_small (bnBitLen ws + k) 5888 hsum31 (by decide))
      have hd : decide (bnBitLen ws + k > 5888) = false :=
        decide_eq_false hbitcapFalse
      simpa [bshlBitCapCond, hd] using hraw
    have hbitcapSkip : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitCapStmt .normal
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hbitcapEv (truthy_boolVal false) ExS.skip
    -- set words and bits
    have hdivEv : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 (k / 32)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 32))
        (bnEvalBin_div_i32 k 32 hk31 (by decide) (by decide))
    let lc2 : Locals := lc.upd 2 (.int IntTy.i32 (k / 32))
    have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
        (.set 2 (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
        .normal ⟨lc2, m, ro⟩ := ExS.set hdivEv
    have h1_2 : lc2 1 = some (.int IntTy.i32 k) := by simp [lc2, Locals.upd, h1]
    have hmodEv : EvE Gen.prog ⟨lc2, m, ro⟩
        (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 (k % 32)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc2, m, ro⟩) h1_2)
        (EvE.const (p := Gen.prog) (s := ⟨lc2, m, ro⟩) (.int IntTy.i32 32))
        (bnEvalBin_mod_i32 k 32 hk31 (by decide) (by decide))
    let lc3 : Locals := lc2.upd 3 (.int IntTy.i32 (k % 32))
    have hset3 : ExS Gen.prog ⟨lc2, m, ro⟩
        (.set 3 (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
        .normal ⟨lc3, m, ro⟩ := ExS.set hmodEv
    have h0_3 : lc3 0 = some (.ptr b o) := by
      simp [lc3, lc2, Locals.upd, h0]
    have h2_3 : lc3 2 = some (.int IntTy.i32 (k / 32)) := by
      simp [lc3, lc2, Locals.upd]
    have h3_3 : lc3 3 = some (.int IntTy.i32 (k % 32)) := by
      simp [lc3, Locals.upd]
    -- limb capacity check false
    have hlenEv3 : EvE Gen.prog ⟨lc3, m, ro⟩ bshlLenExpr
        (.int IntTy.i32 ws.length) :=
      bshl_evLen h0_3 hm hsize hlenf
    have hlenAddEv : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .add (some IntTy.i32) bshlLenExpr (.var 2))
        (.int IntTy.i32 (ws.length + k / 32)) :=
      EvE.bin hlenEv3 (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) h2_3)
        (bnEvalBin_add_i32 ws.length (k / 32) hn31 hw184 (by
          have h := hfit.2; omega))
    have hcondValEv : EvE Gen.prog ⟨lc3, m, ro⟩ bshlCondBitSet
        (.int IntTy.i32 (if k % 32 = 0 then 0 else 1)) := by
      have hneRaw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (i := 3) h3_3)
        (EvE.const (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_ne_i32_small (k % 32) 0 (by omega) (by decide))
      unfold bshlCondBitSet
      by_cases hb0 : k % 32 = 0
      · have hneF : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          have hd : decide (k % 32 ≠ 0) = false := by
            simp [hb0]
          simpa [hd] using hneRaw
        have h := EvE.cond_false (a := (.const (.int IntTy.i32 1))) hneF
          (truthy_boolVal false) rfl (EvE.const (.int IntTy.i32 0))
        simpa [hb0] using h
      · have hneT : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (boolVal true) := by
          have hd : decide (k % 32 ≠ 0) = true := by
            simp [hb0]
          simpa [hd] using hneRaw
        have h := EvE.cond_true (b := (.const (.int IntTy.i32 0))) hneT
          (truthy_boolVal true) rfl (EvE.const (.int IntTy.i32 1))
        simpa [hb0] using h
    have haddExtraEv : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .add (some IntTy.i32)
          (.bin .add (some IntTy.i32) bshlLenExpr (.var 2)) bshlCondBitSet)
        (.int IntTy.i32 (ws.length + k / 32 + (if k % 32 = 0 then 0 else 1))) :=
      EvE.bin hlenAddEv hcondValEv
        (bnEvalBin_add_i32 (ws.length + k / 32)
          (if k % 32 = 0 then 0 else 1) (by
            have h := hfit.2; omega)
          (by by_cases hb0 : k % 32 = 0 <;> simp [hb0])
          (by have h := hfit.2; omega))
    have hlimbcapFalse : ¬ (ws.length + k / 32 +
        (if k % 32 = 0 then 0 else 1) > 184) := by
      have h := hfit.2; omega
    have hlimbcapEv : EvE Gen.prog ⟨lc3, m, ro⟩ bshlLimbCapCond (boolVal false) := by
      have hraw := EvE.bin haddExtraEv
        (EvE.const (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (.int IntTy.i32 184))
        (bnEvalBin_gt_i32_small
          (ws.length + k / 32 + (if k % 32 = 0 then 0 else 1)) 184
          (by have h := hfit.2; omega) (by decide))
      have hd : decide (ws.length + k / 32 +
          (if k % 32 = 0 then 0 else 1) > 184) = false :=
        decide_eq_false hlimbcapFalse
      simpa [bshlLimbCapCond, hd] using hraw
    have hlimbcapSkip : ExS Gen.prog ⟨lc3, m, ro⟩ bshlLimbCapStmt .normal
        ⟨lc3, m, ro⟩ :=
      ExS.ite (bc := false) hlimbcapEv (truthy_boolVal false) ExS.skip
    -- word phase
    have hcapw : ws.length + k / 32 ≤ bnCapLimbs := by
      have h := hfit.2; simp only [bnCapLimbs]; omega
    have hcapfull : ws.length + k / 32 + (if k % 32 = 0 then 0 else 1) ≤
        bnCapLimbs := by
      have h := hfit.2; simp only [bnCapLimbs]; omega
    obtain ⟨lcW, mW, hwordsExs, hl0W, hl2W, hl3W, hframeW,
        blkW, hmW, hsizeW, hlenfW, hlowW, hcopyW⟩ :=
      bshl_words_stmt_correct ro m b o ws (k / 32) (k % 32) hro hwords hcapw hne
        lc3 m h0_3 h2_3 h3_3 ⟨blk, hm, hf, hcanon⟩ (MemFrame.refl m b o)
    -- bit phase
    obtain ⟨lcB, mB, hbitsExs, hl0B, hframeB, blkB, hmB, hsizeB, hfB⟩ :=
      bshl_bits_stmt_correct ro m b o ws (k / 32) (k % 32) hro hwords hbits31
        hcapfull lcW mW blkW hl0W hl2W hl3W hmW hsizeW hlenfW hlowW hcopyW hframeW
    -- normalise
    obtain ⟨lcN, mN, hnormBody, hlcNeq, blkN, hmN, hfN, hvalN, hframeNorm⟩ :=
      tg3json__bn_norm_core (frameLocals [0] [.ptr b o]) mB ro b o blkB
        (List.replicate (k / 32) 0 ++ coreShlBits ws (k % 32) 0)
        (by simp [frameLocals]) hmB hfB hro
    have hcallNorm : ExS Gen.prog ⟨lcB, mB, ro⟩ (.call none 83 [(.var 0)]) .normal
        ⟨lcB, mN, ro⟩ := by
      have hargs : EvArgs Gen.prog ⟨lcB, mB, ro⟩ [(.var 0)] [.ptr b o] :=
        EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lcB, mB, ro⟩) hl0B) EvArgs.nil
      have h := ExS.call (f := 83) (fn := Gen.tg3json__bn_norm)
        hargs rfl rfl hnormBody (Or.inl rfl)
      simpa using h
    have hret : ExS Gen.prog ⟨lcB, mN, ro⟩ bshlRetOne
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.ret (EvE.const (.int IntTy.i32 1))
    have htail : ExS Gen.prog ⟨lcB, mB, ro⟩ bshlTailStmt
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hcallNorm hret
    -- assemble the body
    have hS1 : ExS Gen.prog ⟨lcW, mW, ro⟩
        (.seq bshlBitsStmt bshlTailStmt)
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hbitsExs htail
    have hS2 : ExS Gen.prog ⟨lc3, m, ro⟩
        (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hwordsExs hS1
    have hS3 : ExS Gen.prog ⟨lc3, m, ro⟩
        (.seq bshlLimbCapStmt
          (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt)))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hlimbcapSkip hS2
    have hS4 : ExS Gen.prog ⟨lc2, m, ro⟩
        (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
            (.const (.int IntTy.i32 32))))
          (.seq bshlLimbCapStmt
            (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hset3 hS3
    have hS5 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
            (.const (.int IntTy.i32 32))))
          (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
              (.const (.int IntTy.i32 32))))
            (.seq bshlLimbCapStmt
              (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt)))))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hset2 hS4
    have hS6 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq bshlBitCapStmt
          (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
              (.const (.int IntTy.i32 32))))
            (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
                (.const (.int IntTy.i32 32))))
              (.seq bshlLimbCapStmt
                (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))))))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hbitcapSkip hS5
    have hS7 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq bshlEarlyStmt
          (.seq bshlBitCapStmt
            (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
                (.const (.int IntTy.i32 32))))
              (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
                  (.const (.int IntTy.i32 32))))
                (.seq bshlLimbCapStmt
                  (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt)))))))
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ :=
      ExS.seq hearlySkip hS6
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
        (.ret (some (.int IntTy.i32 1))) ⟨lcB, mN, ro⟩ := by
      rw [bshl_body_eq]
      exact hS7
    refine ⟨lcB, mN, hbody, ?_, ?_, ?_⟩
    · have hfN' : BnFields blkN o (bnShlLimbs ws k) := by
        have h := hfN
        simpa [bnShlLimbs] using h
      exact ⟨blkN, hmN, hfN', bnShlLimbs_canon ws k⟩
    · exact bnShlLimbs_val ws k hwords
    · exact MemFrame.trans hframeB hframeNorm


/-! ## Failure return -/

theorem tg3json__bn_shl_fail_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (k : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.i32 k))
    (hk32 : k < 4294967296)
    (hksigned : 0 < IntTy.toInt IntTy.i32 k)
    (hne : ws ≠ [])
    (hAt : BnAt m b o ws)
    (hsumSafe : bnBitLen ws + k < 2147483648)
    (hfail : ¬ bnShlFits ws k)
    (hro : ro = false) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
      (.ret (some (.int IntTy.i32 0))) ⟨lc', m, ro⟩ := by
  have hk31 : k < 2147483648 := by
    by_cases h : k < 2147483648
    · exact h
    · exfalso
      have hto := toInt_i32_eq k hk32
      rw [if_neg h] at hto
      rw [hto] at hksigned
      omega
  have hkpos : 0 < k := by
    have hto := bnToInt_i32_lt_half hk31
    rw [hto] at hksigned
    omega
  have hleFalse : ¬ (IntTy.toInt IntTy.i32 k ≤ 0) := by omega
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  have hsize : o + bnStructSize ≤ blk.length := hf.1.1
  have hlenf : Fld32 blk (o + bnLenOff) ws.length := hf.2
  have hwords : ∀ w ∈ ws, w < 4294967296 := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact hf.1.2.2.1 i hi
  have hn31 : ws.length < 2147483648 := by
    have h := hf.1.2.1; simp only [bnCapLimbs] at h; omega
  have hn32 : ws.length < 4294967296 := by omega
  have hnpos : 0 < ws.length := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hbits31 : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hw184 : k / 32 < 2147483648 := by omega
  -- early condition false
  have hleEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
      (boolVal false) := by
    have hraw := EvE.bin
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
      (bnEvalBin_le_i32 k 0 hk32 (by decide))
    have hd : decide (IntTy.toInt IntTy.i32 k ≤
        IntTy.toInt IntTy.i32 0) = false := by
      apply decide_eq_false
      rw [toInt_i32_zero]
      exact hleFalse
    simpa [hd] using hraw
  have hlenEv0 : EvE Gen.prog ⟨lc, m, ro⟩ bshlLenExpr
      (.int IntTy.i32 ws.length) :=
    bshl_evLen h0 hm hsize hlenf
  have hlenNe0 : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.i32) bshlLenExpr (.const (.int IntTy.i32 0)))
      (boolVal false) := by
    have hraw := EvE.bin hlenEv0
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 0))
      (bnEvalBin_eq_i32 ws.length 0 hn32 (by decide))
    have hto := bnToInt_i32_lt_half hn31
    have hd : decide (IntTy.toInt IntTy.i32 ws.length =
        IntTy.toInt IntTy.i32 (0 : Nat)) = false := by
      apply decide_eq_false
      rw [hto, toInt_i32_zero]
      omega
    simpa [hd] using hraw
  have hearlyCondF : EvE Gen.prog ⟨lc, m, ro⟩ bshlEarlyCond (boolVal false) :=
    EvE.lor_false hleEv (truthy_boolVal false) hlenNe0 (truthy_boolVal false)
  have hearlySkip : ExS Gen.prog ⟨lc, m, ro⟩ bshlEarlyStmt .normal
      ⟨lc, m, ro⟩ :=
    ExS.ite (bc := false) hearlyCondF (truthy_boolVal false) ExS.skip
  -- bit-length expression
  have hbitlenLe : bnBitLen ws ≤ 5888 := by
    have h := bshl_bnBitLen_le hf.1.2.1 hwords
    simpa only [bnCapBits] using h
  have hbitlen31 : bnBitLen ws < 2147483648 := by omega
  have hcallBitlen : EvE Gen.prog ⟨lc, m, ro⟩ (.call 87 [(.var 0)])
      (.int IntTy.i32 (bnBitLen ws)) := by
    have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [(.var 0)] [.ptr b o] :=
      EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h0) EvArgs.nil
    obtain ⟨lcB, hbodyB⟩ :=
      tg3json__bn_bitlen_correct_any (frameLocals [0] [.ptr b o]) m true
        b o ws (by simp [frameLocals]) ⟨blk, hm, hf, hcanon⟩
    exact EvE.call (f := 87) (fn := Gen.tg3json__bn_bitlen)
      hargs rfl rfl hbodyB
  have haddBitsEv : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .add (some IntTy.i32) (.call 87 [(.var 0)]) (.var 1))
      (.int IntTy.i32 (bnBitLen ws + k)) :=
    EvE.bin hcallBitlen
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
      (bnEvalBin_add_i32 (bnBitLen ws) k hbitlen31 hk31 hsumSafe)
  have hmulConst : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .mul (some IntTy.i32) (.const (.int IntTy.i32 184))
        (.const (.int IntTy.i32 32)))
      (.int IntTy.i32 5888) :=
    EvE.bin (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 184))
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 32))
      (bnEvalBin_mul_i32 184 32 (by decide) (by decide) (by decide))
  by_cases hbitfail : bnBitLen ws + k > 5888
  · -- bit-length capacity failure returns 0
    have hbitcapEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlBitCapCond (boolVal true) := by
      have hraw := EvE.bin haddBitsEv hmulConst
        (bnEvalBin_gt_i32_small (bnBitLen ws + k) 5888 hsumSafe (by decide))
      have hd : decide (bnBitLen ws + k > 5888) = true := decide_eq_true hbitfail
      simpa [bshlBitCapCond, hd] using hraw
    have hbitcapRet : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitCapStmt
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, ro⟩ :=
      ExS.ite (bc := true) hbitcapEv (truthy_boolVal true)
        (ExS.ret (EvE.const (.int IntTy.i32 0)))
    have hrest : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq bshlBitCapStmt
          (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
              (.const (.int IntTy.i32 32))))
            (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
                (.const (.int IntTy.i32 32))))
              (.seq bshlLimbCapStmt
                (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, ro⟩ :=
      ExS.seq_ret hbitcapRet
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, ro⟩ := by
      rw [bshl_body_eq]
      exact ExS.seq hearlySkip hrest
    exact ⟨lc, hbody⟩
  · -- limb capacity failure
    have hbitcapFalse : ¬ (bnBitLen ws + k > 5888) := hbitfail
    have hbitcapEv : EvE Gen.prog ⟨lc, m, ro⟩ bshlBitCapCond (boolVal false) := by
      have hraw := EvE.bin haddBitsEv hmulConst
        (bnEvalBin_gt_i32_small (bnBitLen ws + k) 5888 hsumSafe (by decide))
      have hd : decide (bnBitLen ws + k > 5888) = false :=
        decide_eq_false hbitcapFalse
      simpa [bshlBitCapCond, hd] using hraw
    have hbitcapSkip : ExS Gen.prog ⟨lc, m, ro⟩ bshlBitCapStmt .normal
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hbitcapEv (truthy_boolVal false) ExS.skip
    have hlimbfail : ws.length + k / 32 +
        (if k % 32 = 0 then 0 else 1) > 184 := by
      by_cases hle : ws.length + k / 32 +
          (if k % 32 = 0 then 0 else 1) > 184
      · exact hle
      · exfalso
        apply hfail
        constructor
        · have : ¬ (bnBitLen ws + k > 5888) := hbitcapFalse
          omega
        · omega
    -- set words and bits
    have hdivEv : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 (k / 32)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, ro⟩) (.int IntTy.i32 32))
        (bnEvalBin_div_i32 k 32 hk31 (by decide) (by decide))
    let lc2 : Locals := lc.upd 2 (.int IntTy.i32 (k / 32))
    have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
        (.set 2 (.bin .div (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
        .normal ⟨lc2, m, ro⟩ := ExS.set hdivEv
    have h1_2 : lc2 1 = some (.int IntTy.i32 k) := by simp [lc2, Locals.upd, h1]
    have hmodEv : EvE Gen.prog ⟨lc2, m, ro⟩
        (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 (k % 32)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc2, m, ro⟩) h1_2)
        (EvE.const (p := Gen.prog) (s := ⟨lc2, m, ro⟩) (.int IntTy.i32 32))
        (bnEvalBin_mod_i32 k 32 hk31 (by decide) (by decide))
    let lc3 : Locals := lc2.upd 3 (.int IntTy.i32 (k % 32))
    have hset3 : ExS Gen.prog ⟨lc2, m, ro⟩
        (.set 3 (.bin .mod (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 32))))
        .normal ⟨lc3, m, ro⟩ := ExS.set hmodEv
    have h0_3 : lc3 0 = some (.ptr b o) := by
      simp [lc3, lc2, Locals.upd, h0]
    have h2_3 : lc3 2 = some (.int IntTy.i32 (k / 32)) := by
      simp [lc3, lc2, Locals.upd]
    have h3_3 : lc3 3 = some (.int IntTy.i32 (k % 32)) := by
      simp [lc3, Locals.upd]
    -- limb capacity check true
    have hlenEv3 : EvE Gen.prog ⟨lc3, m, ro⟩ bshlLenExpr
        (.int IntTy.i32 ws.length) :=
      bshl_evLen h0_3 hm hsize hlenf
    have hn184 : ws.length ≤ 184 := by
      have h := hf.1.2.1; simpa [bnCapLimbs] using h
    have hdiv32 : k / 32 ≤ 67108863 := by
      have hle : k / 32 ≤ 2147483647 / 32 :=
        Nat.div_le_div_right (by omega : k ≤ 2147483647)
      have hval : 2147483647 / 32 = 67108863 := by decide
      omega
    have hlenWordSafe : ws.length + k / 32 < 2147483648 := by omega
    have hextraSafe : (if k % 32 = 0 then 0 else 1) < 2147483648 := by
      by_cases hb0 : k % 32 = 0 <;> simp [hb0]
    have hsumExtraSafe : ws.length + k / 32 +
        (if k % 32 = 0 then 0 else 1) < 2147483648 := by
      by_cases hb0 : k % 32 = 0 <;> simp [hb0] <;> omega
    have hlenAddEv : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .add (some IntTy.i32) bshlLenExpr (.var 2))
        (.int IntTy.i32 (ws.length + k / 32)) :=
      EvE.bin hlenEv3 (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (i := 2) h2_3)
        (bnEvalBin_add_i32 ws.length (k / 32) hn31 hw184 hlenWordSafe)
    have hcondValEv : EvE Gen.prog ⟨lc3, m, ro⟩ bshlCondBitSet
        (.int IntTy.i32 (if k % 32 = 0 then 0 else 1)) := by
      have hneRaw := EvE.bin
        (EvE.var (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (i := 3) h3_3)
        (EvE.const (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (.int IntTy.i32 0))
        (bnEvalBin_ne_i32_small (k % 32) 0 (by omega) (by decide))
      unfold bshlCondBitSet
      by_cases hb0 : k % 32 = 0
      · have hneF : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (boolVal false) := by
          have hd : decide (k % 32 ≠ 0) = false := by simp [hb0]
          simpa [hd] using hneRaw
        have h := EvE.cond_false (a := (.const (.int IntTy.i32 1))) hneF
          (truthy_boolVal false) rfl (EvE.const (.int IntTy.i32 0))
        simpa [hb0] using h
      · have hneT : EvE Gen.prog ⟨lc3, m, ro⟩
            (.bin .ne (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
            (boolVal true) := by
          have hd : decide (k % 32 ≠ 0) = true := by simp [hb0]
          simpa [hd] using hneRaw
        have h := EvE.cond_true (b := (.const (.int IntTy.i32 0))) hneT
          (truthy_boolVal true) rfl (EvE.const (.int IntTy.i32 1))
        simpa [hb0] using h
    have haddExtraEv : EvE Gen.prog ⟨lc3, m, ro⟩
        (.bin .add (some IntTy.i32)
          (.bin .add (some IntTy.i32) bshlLenExpr (.var 2)) bshlCondBitSet)
        (.int IntTy.i32 (ws.length + k / 32 + (if k % 32 = 0 then 0 else 1))) :=
      EvE.bin hlenAddEv hcondValEv
        (bnEvalBin_add_i32 (ws.length + k / 32)
          (if k % 32 = 0 then 0 else 1) hlenWordSafe
          hextraSafe hsumExtraSafe)
    have hlimbcapEv : EvE Gen.prog ⟨lc3, m, ro⟩ bshlLimbCapCond (boolVal true) := by
      have hraw := EvE.bin haddExtraEv
        (EvE.const (p := Gen.prog) (s := ⟨lc3, m, ro⟩) (.int IntTy.i32 184))
        (bnEvalBin_gt_i32_small
          (ws.length + k / 32 + (if k % 32 = 0 then 0 else 1)) 184
          hsumExtraSafe (by decide))
      have hd : decide (ws.length + k / 32 +
          (if k % 32 = 0 then 0 else 1) > 184) = true :=
        decide_eq_true hlimbfail
      simpa [bshlLimbCapCond, hd] using hraw
    have hlimbcapRet : ExS Gen.prog ⟨lc3, m, ro⟩ bshlLimbCapStmt
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ :=
      ExS.ite (bc := true) hlimbcapEv (truthy_boolVal true)
        (ExS.ret (EvE.const (.int IntTy.i32 0)))
    have hS1 : ExS Gen.prog ⟨lc3, m, ro⟩
        (.seq bshlLimbCapStmt
          (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt)))
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ :=
      ExS.seq_ret hlimbcapRet
    have hS2 : ExS Gen.prog ⟨lc2, m, ro⟩
        (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
            (.const (.int IntTy.i32 32))))
          (.seq bshlLimbCapStmt
            (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ :=
      ExS.seq hset3 hS1
    have hS3 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
            (.const (.int IntTy.i32 32))))
          (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
              (.const (.int IntTy.i32 32))))
            (.seq bshlLimbCapStmt
              (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt)))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ :=
      ExS.seq hset2 hS2
    have hS4 : ExS Gen.prog ⟨lc, m, ro⟩
        (.seq bshlBitCapStmt
          (.seq (.set 2 (.bin .div (some IntTy.i32) (.var 1)
              (.const (.int IntTy.i32 32))))
            (.seq (.set 3 (.bin .mod (some IntTy.i32) (.var 1)
                (.const (.int IntTy.i32 32))))
              (.seq bshlLimbCapStmt
                (.seq bshlWordsStmt (.seq bshlBitsStmt bshlTailStmt))))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ :=
      ExS.seq hbitcapSkip hS3
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_shl.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc3, m, ro⟩ := by
      rw [bshl_body_eq]
      exact ExS.seq hearlySkip hS4
    exact ⟨lc3, hbody⟩

end GlTF.C.Proofs
