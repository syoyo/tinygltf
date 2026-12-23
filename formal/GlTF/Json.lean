/-
  JSON specification: value tree, byte-level grammar for strings and
  numbers, and the exact decimal-to-binary64 rounding relation.

  This file is the T4 specification layer.  It mirrors the observable
  semantics of `tinygltf_json_c.h`: a JSON string decodes to a byte sequence
  (escapes and UTF-8 encoding of `\u` code points, surrogate pairs combined),
  a number literal is decomposed into sign / integer digits / fraction /
  exponent, and a real literal denotes the exact rational
  `(-1)^neg * mantissa * 10^exp10`, which must be rounded to the nearest
  binary64 with ties to even.

  Trust boundary: this is a specification, not yet a refinement proof of the
  C parser; `IsRNE` is the exact-rounding relation the C bignum path must be
  proven to implement.
-/
import GlTF.Basic

set_option linter.unusedVariables false
set_option linter.deprecated false

namespace GlTF.Json

abbrev Bytes := List UInt8

def isWs (b : UInt8) : Bool := b = 0x20 || b = 0x09 || b = 0x0A || b = 0x0D

def skipWs : Bytes → Bytes
  | [] => []
  | b :: bs => if isWs b then skipWs bs else b :: bs

theorem isWs_eq_true {b : UInt8} (h : isWs b = true) : b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D := by
  unfold isWs at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem isWs_eq_false {b : UInt8} (h : isWs b = false) :
    b ≠ 0x20 ∧ b ≠ 0x09 ∧ b ≠ 0x0A ∧ b ≠ 0x0D := by
  unfold isWs at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem skipWs_cons_ws {b : UInt8} {bs : Bytes} (h : isWs b = true) :
    skipWs (b :: bs) = skipWs bs := by
  simp [skipWs, h]

theorem skipWs_cons_nows {b : UInt8} {bs : Bytes} (h : isWs b = false) :
    skipWs (b :: bs) = b :: bs := by
  simp [skipWs, h]

theorem skipWs_append_ws (ws : Bytes) (rest : Bytes)
    (hws : ∀ b ∈ ws, isWs b = true) :
    skipWs (ws ++ rest) = skipWs rest := by
  induction ws with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, skipWs_cons_ws (hws b (by simp))]
    exact ih (fun x hx => hws x (by simp [hx]))

theorem skipWs_idem (l : Bytes) : skipWs (skipWs l) = skipWs l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases hv : isWs b with
    | true => rw [skipWs_cons_ws hv, ih]
    | false => rw [skipWs_cons_nows hv, skipWs_cons_nows hv]

def isDigit (b : UInt8) : Bool := decide (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39)

def digitVal (b : UInt8) : Nat := b.toNat - 0x30

theorem isDigit_spec {b : UInt8} (h : isDigit b = true) :
    0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  simpa [isDigit] using of_decide_eq_true h

theorem digitVal_lt {b : UInt8} (h : isDigit b = true) : digitVal b < 10 := by
  have := isDigit_spec h
  unfold digitVal
  omega

theorem isDigit_of_bounds {b : UInt8} (h1 : 0x30 ≤ b.toNat) (h2 : b.toNat ≤ 0x39) :
    isDigit b = true := by
  simp [isDigit, h1, h2]

/-- Numeric value of a digit run (most significant digit first). -/
def digitsToNat : Bytes → Nat
  | [] => 0
  | b :: bs => digitVal b * 10 ^ bs.length + digitsToNat bs

/-- Consume the maximal run of decimal digits. -/
def takeDigits : Bytes → Bytes × Bytes
  | [] => ([], [])
  | b :: bs =>
    if isDigit b then
      (b :: (takeDigits bs).1, (takeDigits bs).2)
    else ([], b :: bs)

theorem takeDigits_append : ∀ (input : Bytes),
    input = (takeDigits input).1 ++ (takeDigits input).2
  | [] => rfl
  | b :: bs => by
    unfold takeDigits
    split
    · change b :: bs = (b :: (takeDigits bs).1) ++ (takeDigits bs).2
      rw [List.cons_append, ← takeDigits_append bs]
    · rfl

theorem takeDigits_digits : ∀ (input : Bytes),
    ∀ b ∈ (takeDigits input).1, isDigit b = true
  | [] => by simp [takeDigits]
  | b :: bs => by
    unfold takeDigits
    split
    · rename_i hb
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact takeDigits_digits bs x hx
    · simp

def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66 then some (10 + b.toNat - 0x61)
  else if 0x41 ≤ b.toNat ∧ b.toNat ≤ 0x46 then some (10 + b.toNat - 0x41)
  else none

theorem hexVal_lt {b : UInt8} {n : Nat} (h : hexVal b = some n) : n < 16 := by
  unfold hexVal at h
  split at h
  · rename_i h1
    injection h with hn
    omega
  · split at h
    · rename_i h2
      injection h with hn
      omega
    · split at h
      · rename_i h3
        injection h with hn
        omega
      · cases h

def hex4 : Bytes → Option Nat
  | a :: b :: c :: d :: _ =>
    match hexVal a with
    | none => none
    | some va =>
      match hexVal b with
      | none => none
      | some vb =>
        match hexVal c with
        | none => none
        | some vc =>
          match hexVal d with
          | none => none
          | some vd => some (((va * 16 + vb) * 16 + vc) * 16 + vd)
  | _ => none

theorem hex4_lt {bs : Bytes} {n : Nat} (h : hex4 bs = some n) : n < 65536 := by
  match bs with
  | [] => cases h
  | [_] => cases h
  | [_, _] => cases h
  | [_, _, _] => cases h
  | a :: b :: c :: d :: rest =>
    simp only [hex4] at h
    cases hva : hexVal a with
    | none => rw [hva] at h; cases h
    | some va =>
      cases hvb : hexVal b with
      | none => rw [hva, hvb] at h; cases h
      | some vb =>
        cases hvc : hexVal c with
        | none => rw [hva, hvb, hvc] at h; cases h
        | some vc =>
          cases hvd : hexVal d with
          | none => rw [hva, hvb, hvc, hvd] at h; cases h
          | some vd =>
            rw [hva, hvb, hvc, hvd] at h
            injection h with hn
            have la := hexVal_lt hva
            have lb := hexVal_lt hvb
            have lc := hexVal_lt hvc
            have ld := hexVal_lt hvd
            omega

/-- UTF-8 encoding of a code point (empty for out-of-range). -/
def utf8Encode (cp : Nat) : Bytes :=
  if cp ≤ 0x7F then [UInt8.ofNat cp]
  else if cp ≤ 0x7FF then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 + cp / 4096), UInt8.ofNat (0x80 + cp / 64 % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else if cp ≤ 0x10FFFF then
    [UInt8.ofNat (0xF0 + cp / 262144), UInt8.ofNat (0x80 + cp / 4096 % 64),
     UInt8.ofNat (0x80 + cp / 64 % 64), UInt8.ofNat (0x80 + cp % 64)]
  else []

theorem utf8Encode_nonempty {cp : Nat} (h : cp ≤ 0x10FFFF) : utf8Encode cp ≠ [] := by
  by_cases h1 : cp ≤ 0x7F
  · simp [utf8Encode, h1]
  · by_cases h2 : cp ≤ 0x7FF
    · simp [utf8Encode, h1, h2]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp [utf8Encode, h1, h2, h3]
      · simp [utf8Encode, h1, h2, h3, h]

theorem utf8Encode_length_le (cp : Nat) : (utf8Encode cp).length ≤ 4 := by
  by_cases h1 : cp ≤ 0x7F
  · simp [utf8Encode, h1]
  · by_cases h2 : cp ≤ 0x7FF
    · simp [utf8Encode, h1, h2]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp [utf8Encode, h1, h2, h3]
      · by_cases h4 : cp ≤ 0x10FFFF
        · simp [utf8Encode, h1, h2, h3, h4]
        · simp [utf8Encode, h1, h2, h3, h4]



/-- Accumulate decimal digits with C's overflow guard:
    `acc > (limit - d) / 10` rejects. -/
def spanLoop (limit : Nat) : Nat → Bytes → Option Nat
  | acc, [] => some acc
  | acc, b :: bs =>
    if isDigit b then
      if acc ≤ (limit - digitVal b) / 10 then
        spanLoop limit (acc * 10 + digitVal b) bs
      else none
    else none

theorem spanLoop_le (limit : Nat) (hl : 9 ≤ limit) :
    ∀ (acc : Nat) (bs : Bytes), acc ≤ limit →
      ∀ v, spanLoop limit acc bs = some v → v ≤ limit := by
  intro acc bs
  induction bs generalizing acc with
  | nil =>
    intro h v hv
    simp [spanLoop] at hv
    omega
  | cons b bs ih =>
    intro h v hv
    unfold spanLoop at hv
    split at hv
    · rename_i hb
      have hd : digitVal b ≤ 9 := by
        have := digitVal_lt hb
        omega
      split at hv
      · rename_i hle
        have hmul : acc * 10 ≤ limit - digitVal b :=
          (Nat.le_div_iff_mul_le (by omega)).mp hle
        exact ih (acc * 10 + digitVal b) (by omega) v hv
      · cases hv
    · cases hv

def int64Span (neg : Bool) (ds : Bytes) : Option Int :=
  match neg with
  | true =>
    match spanLoop 9223372036854775808 0 ds with
    | none => none
    | some v =>
      if v = 9223372036854775808 then some (-9223372036854775808)
      else some (-(v : Int))
  | false =>
    match spanLoop 9223372036854775807 0 ds with
    | none => none
    | some v => some (v : Int)

/-- `tg3json__parse_int64_span`: an optional `-`, then one or more digits whose
    value fits in `int64_t`. -/
def parseInt64Span : Bytes → Option Int
  | [] => none
  | b :: bs =>
    if b = 0x2D then (if bs = [] then none else int64Span true bs)
    else int64Span false (b :: bs)

theorem int64Span_bounds {neg : Bool} {ds : Bytes} {n : Int}
    (h : int64Span neg ds = some n) :
    -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := by
  unfold int64Span at h
  cases neg with
  | true =>
    simp only at h
    cases hv : spanLoop 9223372036854775808 0 ds with
    | none => rw [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      by_cases hveq : v = 9223372036854775808
      · rw [if_pos hveq] at h
        injection h with hn
        subst hn
        constructor <;> decide
      · rw [if_neg hveq] at h
        injection h with hn
        subst hn
        have hvle := spanLoop_le 9223372036854775808 (by decide) 0 ds (by decide) v hv
        have hvlt : v < 9223372036854775808 := by omega
        constructor
        · show -9223372036854775808 ≤ -(v : Int)
          omega
        · show -(v : Int) ≤ 9223372036854775807
          omega
  | false =>
    simp only at h
    cases hv : spanLoop 9223372036854775807 0 ds with
    | none => rw [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      injection h with hn
      subst hn
      have hvle := spanLoop_le 9223372036854775807 (by decide) 0 ds (by decide) v hv
      constructor
      · show -9223372036854775808 ≤ (v : Int)
        omega
      · show (v : Int) ≤ 9223372036854775807
        omega




theorem spanLoop_digits (limit : Nat) :
    ∀ (acc : Nat) (bs : Bytes) (v : Nat), spanLoop limit acc bs = some v →
      ∀ b ∈ bs, isDigit b = true := by
  intro acc bs
  induction bs generalizing acc with
  | nil => intro v _ b hb; cases hb
  | cons b bs ih =>
    intro v hv x hx
    unfold spanLoop at hv
    split at hv
    · rename_i hb
      split at hv
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact ih _ _ hv x hx
      · cases hv
    · cases hv

theorem spanLoop_value (limit : Nat) :
    ∀ (acc : Nat) (bs : Bytes) (v : Nat), spanLoop limit acc bs = some v →
      v = acc * 10 ^ bs.length + digitsToNat bs := by
  intro acc bs
  induction bs generalizing acc with
  | nil =>
    intro v hv
    simp [spanLoop] at hv
    subst hv
    simp [digitsToNat]
  | cons b bs ih =>
    intro v hv
    have hb : isDigit b = true := spanLoop_digits limit acc (b :: bs) v hv b (by simp)
    unfold spanLoop at hv
    rw [if_pos hb] at hv
    split at hv
    · rename_i hle
      have hrec := ih (acc * 10 + digitVal b) v hv
      rw [hrec]
      simp only [digitsToNat, List.length_cons, Nat.pow_succ]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ bs.length), ← Nat.mul_assoc]
      rw [Nat.add_assoc]
    · cases hv

theorem int64Span_value {neg : Bool} {ds : Bytes} {n : Int}
    (h : int64Span neg ds = some n) :
    (∀ b ∈ ds, isDigit b = true) ∧
      n = (if neg then -((digitsToNat ds : Nat) : Int) else ((digitsToNat ds : Nat) : Int)) := by
  unfold int64Span at h
  constructor
  · cases neg with
    | true =>
      simp only at h
      cases hv : spanLoop 9223372036854775808 0 ds with
      | none => rw [hv] at h; cases h
      | some v => exact spanLoop_digits _ _ _ _ hv
    | false =>
      simp only at h
      cases hv : spanLoop 9223372036854775807 0 ds with
      | none => rw [hv] at h; cases h
      | some v => exact spanLoop_digits _ _ _ _ hv
  · cases neg with
    | true =>
      simp only at h
      cases hv : spanLoop 9223372036854775808 0 ds with
      | none => rw [hv] at h; cases h
      | some v =>
        simp only [hv] at h
        have hvval := spanLoop_value 9223372036854775808 0 ds v hv
        simp only [Nat.zero_mul, Nat.zero_add] at hvval
        by_cases hveq : v = 9223372036854775808
        · rw [if_pos hveq] at h
          injection h with hn
          rw [if_pos rfl, ← hvval, hveq]
          exact hn.symm
        · rw [if_neg hveq] at h
          injection h with hn
          rw [← hn, hvval]
          simp
    | false =>
      simp only at h
      cases hv : spanLoop 9223372036854775807 0 ds with
      | none => rw [hv] at h; cases h
      | some v =>
        simp only [hv] at h
        injection h with hn
        have hvval := spanLoop_value 9223372036854775807 0 ds v hv
        simp only [Nat.zero_mul, Nat.zero_add] at hvval
        rw [← hn, hvval]
        simp

/-! ## Exact value of a binary64 and correctly rounded conversion -/

/-- `2^n` as a rational, defined by a left fold so that the successor
    equation is definitional. -/
def twoPow : Nat → Rat
  | 0 => 1
  | n + 1 => twoPow n * 2

theorem twoPow_succ (n : Nat) : twoPow (n + 1) = twoPow n * 2 := rfl

theorem twoPow_pos (n : Nat) : 0 < twoPow n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) < 1)
  | succ n ih =>
    rw [twoPow_succ]
    exact Rat.mul_pos ih (by decide)

theorem twoPow_ne_zero (n : Nat) : twoPow n ≠ 0 := by
  have := twoPow_pos n
  intro h
  rw [h] at this
  exact Rat.lt_irrefl this

theorem twoPow_add (a b : Nat) : twoPow (a + b) = twoPow a * twoPow b := by
  induction b with
  | zero => simp [twoPow]
  | succ b ih =>
    rw [Nat.add_succ, twoPow_succ, ih, twoPow_succ, Rat.mul_assoc]


theorem rat_inv_mul (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h' | h'
    · exact ha h'
    · exact hb h'
  have h1 : (a⁻¹ * b⁻¹) * (a * b) = 1 := by
    calc (a⁻¹ * b⁻¹) * (a * b)
        = a⁻¹ * (b⁻¹ * (a * b)) := Rat.mul_assoc _ _ _
      _ = a⁻¹ * ((b⁻¹ * a) * b) := by rw [Rat.mul_assoc]
      _ = a⁻¹ * ((a * b⁻¹) * b) := by rw [Rat.mul_comm b⁻¹ a]
      _ = a⁻¹ * (a * (b⁻¹ * b)) := by rw [Rat.mul_assoc]
      _ = a⁻¹ * (a * 1) := by rw [Rat.inv_mul_cancel b hb]
      _ = a⁻¹ * a := by rw [Rat.mul_one]
      _ = 1 := Rat.inv_mul_cancel a ha
  have := congrArg (fun z => z * (a * b)⁻¹) h1
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel (a * b) hab, Rat.mul_one,
    Rat.one_mul] using this


/-- `2^e` for an integer exponent: a natural power or its inverse. -/
def pow2 : Int → Rat
  | .ofNat n => twoPow n
  | .negSucc n => (twoPow (n + 1))⁻¹

theorem twoPow_inv_mul_inv (a b : Nat) :
    (twoPow a)⁻¹ * (twoPow b)⁻¹ = (twoPow (a + b))⁻¹ := by
  rw [twoPow_add]
  exact rat_inv_mul _ _ (twoPow_ne_zero _) (twoPow_ne_zero _)

theorem pow2_ofNat (n : Nat) : pow2 (Int.ofNat n) = twoPow n := rfl
theorem pow2_natCast (n : Nat) : pow2 (↑n : Int) = twoPow n := rfl
theorem pow2_negSucc (n : Nat) : pow2 (Int.negSucc n) = (twoPow (n + 1))⁻¹ := rfl
theorem pow2_zero : pow2 0 = 1 := rfl

theorem pow2_add_ofNat_neg (x y : Nat) :
    pow2 (Int.ofNat x + Int.negSucc y) =
      pow2 (Int.ofNat x) * pow2 (Int.negSucc y) := by
  rw [pow2_ofNat, pow2_negSucc]
  by_cases hxy : y + 1 ≤ x
  · rw [show (Int.ofNat x + Int.negSucc y) = Int.ofNat (x - (y + 1)) by
      simp [Int.negSucc_eq]
      omega]
    rw [pow2_ofNat]
    have hR : twoPow x * (twoPow (y + 1))⁻¹ = twoPow (x - (y + 1)) := by
      have hx' : twoPow (x - (y + 1)) * twoPow (y + 1) = twoPow x := by
        rw [← twoPow_add]
        congr 1
        omega
      calc twoPow x * (twoPow (y + 1))⁻¹
          = (twoPow (x - (y + 1)) * twoPow (y + 1)) * (twoPow (y + 1))⁻¹ := by rw [hx']
        _ = twoPow (x - (y + 1)) * (twoPow (y + 1) * (twoPow (y + 1))⁻¹) := Rat.mul_assoc _ _ _
        _ = twoPow (x - (y + 1)) * 1 := by rw [Rat.mul_inv_cancel _ (twoPow_ne_zero _)]
        _ = twoPow (x - (y + 1)) := Rat.mul_one _
    rw [hR]
  · rw [show (Int.ofNat x + Int.negSucc y) = Int.negSucc (y - x) by
      simp [Int.negSucc_eq]
      omega]
    rw [pow2_negSucc]
    have hR : twoPow x * (twoPow (y + 1))⁻¹ = (twoPow (y - x + 1))⁻¹ := by
      have hy : twoPow (y - x + 1) * twoPow x = twoPow (y + 1) := by
        rw [← twoPow_add]
        congr 1
        omega
      rw [← hy, ← rat_inv_mul _ _ (twoPow_ne_zero _) (twoPow_ne_zero _)]
      rw [Rat.mul_comm (twoPow x) ((twoPow (y - x + 1))⁻¹ * (twoPow x)⁻¹),
        Rat.mul_assoc, Rat.inv_mul_cancel (twoPow x) (twoPow_ne_zero x), Rat.mul_one]
    rw [hR]

theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      rw [show (Int.ofNat x + Int.ofNat y) = Int.ofNat (x + y) from rfl,
        pow2_ofNat, pow2_ofNat, pow2_ofNat, twoPow_add]
    | negSucc y => exact pow2_add_ofNat_neg x y
  | negSucc x =>
    cases b with
    | ofNat y =>
      rw [Int.add_comm, pow2_add_ofNat_neg y x, Rat.mul_comm]
    | negSucc y =>
      rw [show (Int.negSucc x + Int.negSucc y) = Int.negSucc (x + y + 1) by
        simp [Int.negSucc_eq]
        omega]
      rw [pow2_negSucc, pow2_negSucc, pow2_negSucc, twoPow_inv_mul_inv]
      rw [show x + y + 1 + 1 = (x + 1) + (y + 1) by omega]

def pow10 (e : Int) : Rat :=
  if 0 ≤ e then ((10 : Nat) ^ e.toNat : Rat) else 1 / ((10 : Nat) ^ (-e).toNat : Rat)

/-- IEEE 754 binary64 as its fields (the raw `double` bit pattern). -/
structure Binary64 where
  sign : Bool
  exp : Nat
  mant : Nat
  deriving Repr

/-- Exact mathematical value of a binary64 value. -/
def Binary64.toRat (x : Binary64) : Rat :=
  let m : Rat := if x.exp = 0 then x.mant else 2 ^ 52 + x.mant
  let e : Int := if x.exp = 0 then -1074 else (x.exp : Int) - 1075
  (if x.sign then -1 else 1) * m * pow2 e

/-- A finite binary64 (not an infinity or NaN). -/
def Binary64.Finite (x : Binary64) : Prop := x.exp < 2047 ∧ x.mant < 2 ^ 52

theorem subnormal_toRat (k : Nat) :
    (Binary64.toRat ⟨false, 0, k⟩) = k * pow2 (-1074) := by
  simp [Binary64.toRat]

theorem zero_toRat : (Binary64.toRat ⟨false, 0, 0⟩) = 0 := by
  simp [Binary64.toRat]

def absRat (a : Rat) : Rat := if a < 0 then -a else a

theorem neg_pos_of_neg {a : Rat} (h : a < 0) : 0 < -a := by
  have h' : a + -a < 0 + -a :=
    (Rat.add_lt_add_right (a := a) (b := 0) (c := -a)).mpr h
  rwa [Rat.add_neg_cancel, Rat.zero_add] at h'

theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  unfold absRat
  split
  · rename_i h
    exact Rat.le_of_lt (neg_pos_of_neg h)
  · rename_i h
    exact Rat.not_lt.mp h

theorem absRat_zero : absRat 0 = 0 := by simp [absRat]

theorem absRat_eq_zero {a : Rat} : absRat a = 0 ↔ a = 0 := by
  unfold absRat
  split
  · rename_i h
    constructor
    · intro hz
      have h2 : -(-a) = -0 := congrArg Neg.neg hz
      simpa [Rat.neg_zero] using h2
    · intro hz
      simp [hz]
  · exact Iff.rfl

/-- `x` is the round-to-nearest, ties-to-even binary64 of `q`. -/
def IsRNE (q : Rat) (x : Binary64) : Prop :=
  x.Finite ∧
  (∀ y : Binary64, y.Finite → absRat (q - y.toRat) ≥ absRat (q - x.toRat)) ∧
  (∀ y : Binary64, y.Finite → absRat (q - y.toRat) = absRat (q - x.toRat) →
    y.toRat = x.toRat ∨ x.mant % 2 = 0)

/-- Exact representable values are correctly rounded. -/
theorem isRNE_exact (q : Rat) (x : Binary64) (hx : x.Finite) (hq : q = x.toRat) :
    IsRNE q x := by
  refine ⟨hx, ?_, ?_⟩
  · intro y hy
    rw [hq, show x.toRat - x.toRat = 0 from Rat.sub_self, absRat_zero]
    exact absRat_nonneg _
  · intro y hy hxy
    left
    rw [hq] at hxy
    have h0 : absRat (x.toRat - y.toRat) = 0 := by
      have hxy' : absRat (x.toRat - y.toRat) = absRat (x.toRat - x.toRat) := hxy
      simpa [absRat_zero, Rat.sub_self] using hxy'
    have h1 : x.toRat - y.toRat = 0 := absRat_eq_zero.mp h0
    have h2 : x.toRat = y.toRat := by
      have := congrArg (· + y.toRat) h1
      simpa [Rat.sub_add_cancel, Rat.zero_add] using this
    exact h2.symm

/-- Exact value denoted by a decimal literal: `(-1)^neg * mant * 10^exp10`. -/
def decimalValue (neg : Bool) (mant : Nat) (exp10 : Int) : Rat :=
  (if neg then -1 else 1) * mant * pow10 exp10



/-! ## JSON tree -/

inductive Value where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | real (x : Binary64)
  | string (s : Bytes)
  | array (vs : List Value)
  | object (es : List (Bytes × Value))
  deriving Repr

/-! ## Strings -/

/-- Parse one string body (after the opening quote), appending decoded bytes. -/
def stringLoop : Bytes → Bytes → Option (Bytes × Bytes)
  | acc, [] => none
  | acc, b :: bs =>
    if b = 0x22 then some (acc, bs)
    else if b = 0x5C then
      match bs with
      | [] => none
      | e :: bs' =>
        if e = 0x22 then stringLoop (acc ++ [0x22]) bs'
        else if e = 0x5C then stringLoop (acc ++ [0x5C]) bs'
        else if e = 0x2F then stringLoop (acc ++ [0x2F]) bs'
        else if e = 0x62 then stringLoop (acc ++ [0x08]) bs'
        else if e = 0x66 then stringLoop (acc ++ [0x0C]) bs'
        else if e = 0x6E then stringLoop (acc ++ [0x0A]) bs'
        else if e = 0x72 then stringLoop (acc ++ [0x0D]) bs'
        else if e = 0x74 then stringLoop (acc ++ [0x09]) bs'
        else if e = 0x75 then
          match hex4 bs' with
          | none => none
          | some cp =>
            if 0xD800 ≤ cp ∧ cp ≤ 0xDBFF then
              -- the low half follows the high half's four hex digits
              match bs' with
              | _ :: _ :: _ :: _ :: h1 :: h2 :: l1 :: l2 :: l3 :: l4 :: bs'' =>
                if h1 = 0x5C ∧ h2 = 0x75 then
                  match hex4 [l1, l2, l3, l4] with
                  | some low =>
                    if 0xDC00 ≤ low ∧ low ≤ 0xDFFF then
                      stringLoop (acc ++ utf8Encode
                        (0x10000 + ((cp - 0xD800) * 1024 + (low - 0xDC00)))) bs''
                    else none
                  | none => none
                else none
              | _ => none
            else if 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF then none
            else if cp ≤ 0x10FFFF then stringLoop (acc ++ utf8Encode cp) (bs'.drop 4)
            else none
        else none
    else if b.toNat < 0x20 then none
    else stringLoop (acc ++ [b]) bs
termination_by _ input => input.length
decreasing_by
  all_goals
    simp_wf
    try omega

/-- One escape sequence, starting at the letter after the backslash: the
    decoded bytes and the input after the escape. Mirrors `stringLoop`. -/
def escDecode : Bytes → Option (Bytes × Bytes)
  | [] => none
  | e :: bs' =>
    if e = 0x22 then some ([0x22], bs')
    else if e = 0x5C then some ([0x5C], bs')
    else if e = 0x2F then some ([0x2F], bs')
    else if e = 0x62 then some ([0x08], bs')
    else if e = 0x66 then some ([0x0C], bs')
    else if e = 0x6E then some ([0x0A], bs')
    else if e = 0x72 then some ([0x0D], bs')
    else if e = 0x74 then some ([0x09], bs')
    else if e = 0x75 then
      match hex4 bs' with
      | none => none
      | some cp =>
        if 0xD800 ≤ cp ∧ cp ≤ 0xDBFF then
          match bs' with
          | _ :: _ :: _ :: _ :: h1 :: h2 :: l1 :: l2 :: l3 :: l4 :: bs'' =>
            if h1 = 0x5C ∧ h2 = 0x75 then
              match hex4 [l1, l2, l3, l4] with
              | some low =>
                if 0xDC00 ≤ low ∧ low ≤ 0xDFFF then
                  some (utf8Encode (0x10000 + ((cp - 0xD800) * 1024 + (low - 0xDC00))), bs'')
                else none
              | none => none
            else none
          | _ => none
        else if 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF then none
        else if cp ≤ 0x10FFFF then some (utf8Encode cp, bs'.drop 4)
        else none
    else none

/-- A string literal: returns the decoded bytes and the remaining input. -/
def parseStringRaw : Bytes → Option (Bytes × Bytes)
  | 0x22 :: rest => stringLoop [] rest
  | _ => none

/-! ## Numbers -/

/-- The pieces of a JSON number literal. -/
structure NumberLexeme where
  neg : Bool
  intDigits : Bytes
  fracDigits : Option Bytes
  expSign : Option Bool
  expDigits : Option Bytes
  deriving Repr

/-- Exponent tail after an optional sign. -/
def expAfterSign (sgn : Option Bool) (rest : Bytes) :
    Option (Option Bool × Option Bytes × Bytes) :=
  if (takeDigits rest).1 = [] then none
  else some (sgn, some (takeDigits rest).1, (takeDigits rest).2)

/-- Exponent part: `[eE][+-]?[0-9]+`. -/
def parseExp (input : Bytes) : Option (Option Bool × Option Bytes × Bytes) :=
  match input with
  | e :: rest =>
    if e = 0x65 ∨ e = 0x45 then
      match rest with
      | 0x2B :: r => expAfterSign (some true) r
      | 0x2D :: r => expAfterSign (some false) r
      | _ => expAfterSign none rest
    else some (none, none, input)
  | [] => some (none, none, [])

/-- Fraction tail after `.`. -/
def fracAfter (rest : Bytes) :
    Option (Option Bytes × Option Bool × Option Bytes × Bytes) :=
  if (takeDigits rest).1 = [] then none
  else
    match parseExp (takeDigits rest).2 with
    | none => none
    | some (sgn, ed, r) => some (some (takeDigits rest).1, sgn, ed, r)

/-- Fraction and exponent parts after the integer part. -/
def parseFracExp (input : Bytes) :
    Option (Option Bytes × Option Bool × Option Bytes × Bytes) :=
  match input with
  | 0x2E :: rest => fracAfter rest
  | _ =>
    match parseExp input with
    | none => none
    | some (sgn, ed, r) => some (none, sgn, ed, r)

/-- Number body after the optional sign. -/
def numAfter (neg : Bool) (r : Bytes) : Option (NumberLexeme × Bytes) :=
  match r with
  | [] => none
  | b :: bs =>
    if b = 0x30 then
      match parseFracExp bs with
      | none => none
      | some (frac, sgn, ed, rest) =>
        some (⟨neg, [0x30], frac, sgn, ed⟩, rest)
    else if isDigit b then
      match parseFracExp (takeDigits bs).2 with
      | none => none
      | some (frac, sgn, ed, rest) =>
        some (⟨neg, b :: (takeDigits bs).1, frac, sgn, ed⟩, rest)
    else none

/-- JSON number grammar: `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?`. -/
def parseNumber (input : Bytes) : Option (NumberLexeme × Bytes) :=
  match input with
  | 0x2D :: r => numAfter true r
  | _ => numAfter false input

def NumberLexeme.allDigits (n : NumberLexeme) : Bytes :=
  n.intDigits ++ n.fracDigits.getD []

def NumberLexeme.mantissa (n : NumberLexeme) : Nat := digitsToNat n.allDigits

def NumberLexeme.exp10 (n : NumberLexeme) : Int :=
  (match n.expDigits with
   | none => 0
   | some ds =>
     if n.expSign = some false then -((digitsToNat ds : Nat) : Int)
     else (digitsToNat ds : Int)) - ((n.fracDigits.getD []).length : Int)

/-- Exact value of a real number literal. -/
def NumberLexeme.exactValue (n : NumberLexeme) : Rat :=
  decimalValue n.neg n.mantissa n.exp10

def NumberLexeme.isIntLexeme (n : NumberLexeme) : Bool :=
  n.fracDigits.isNone && n.expDigits.isNone

/-- Integer value of a literal without fraction or exponent (C's int64 path). -/
def NumberLexeme.intValue (n : NumberLexeme) : Option Int :=
  if n.isIntLexeme then int64Span n.neg n.intDigits else none

/-- A non-empty digit run (for optional fraction/exponent digits). -/
def digitsRun : Option Bytes → Prop
  | none => True
  | some e => e ≠ [] ∧ e.all isDigit = true

/-- The lexeme respects the JSON number grammar (digit runs, no leading
    zero except the literal `0`, non-empty exponent digits). -/
def NumberLexeme.WellFormed (n : NumberLexeme) : Prop :=
  n.intDigits ≠ [] ∧ n.intDigits.all isDigit = true ∧
  (n.intDigits = [0x30] ∨ n.intDigits.head? ≠ some 0x30) ∧
  (∀ f ∈ n.fracDigits.toList, f ≠ [] ∧ f.all isDigit = true) ∧
  digitsRun n.expDigits

theorem takeDigits_all (input : Bytes) : (takeDigits input).1.all isDigit = true := by
  induction input with
  | nil => rfl
  | cons b bs ih =>
    unfold takeDigits
    split
    · rename_i hb
      simp [hb, ih]
    · rfl

theorem digitsRun_some {e : Bytes} (hne : e ≠ []) (hall : e.all isDigit = true) :
    digitsRun (some e) := ⟨hne, hall⟩

theorem digitsRun_none : digitsRun none := trivial

theorem expAfterSign_spec {si so : Option Bool} {ed : Option Bytes} {rest r : Bytes}
    (h : expAfterSign si rest = some (so, ed, r)) : digitsRun ed := by
  unfold expAfterSign at h
  split at h
  · cases h
  · rename_i hne
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hed, -⟩ := h
    rw [← hed]
    exact digitsRun_some hne (takeDigits_all rest)

theorem parseExp_spec {input : Bytes} {sgn : Option Bool} {ed : Option Bytes} {r : Bytes}
    (h : parseExp input = some (sgn, ed, r)) : digitsRun ed := by
  unfold parseExp at h
  split at h
  · rename_i e rest
    split at h
    · rename_i hcond
      split at h
      · exact expAfterSign_spec h
      · exact expAfterSign_spec h
      · exact expAfterSign_spec h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hed, -⟩ := h
      rw [← hed]
      exact digitsRun_none
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hed, -⟩ := h
    rw [← hed]
    exact digitsRun_none

theorem fracAfter_spec {rest : Bytes} {frac : Option Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes}
    (h : fracAfter rest = some (frac, sgn, ed, r)) :
    (∀ f ∈ frac.toList, f ≠ [] ∧ f.all isDigit = true) ∧ digitsRun ed := by
  unfold fracAfter at h
  split at h
  · cases h
  · rename_i hne
    cases he : parseExp (takeDigits rest).2 with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨s2, e2, r2⟩
      rw [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hf, hs, he2, hr⟩ := h
      constructor
      · intro f hf'
        rw [← hf] at hf'
        simp only [Option.toList_some, List.mem_singleton] at hf'
        subst hf'
        exact ⟨hne, takeDigits_all _⟩
      · rw [← he2]
        exact parseExp_spec he

theorem parseFracExp_spec {input : Bytes} {frac : Option Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes}
    (h : parseFracExp input = some (frac, sgn, ed, r)) :
    (∀ f ∈ frac.toList, f ≠ [] ∧ f.all isDigit = true) ∧ digitsRun ed := by
  unfold parseFracExp at h
  split at h
  · exact fracAfter_spec h
  · cases he : parseExp input with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨s2, e2, r2⟩
      rw [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hf, hs, he2, hr⟩ := h
      constructor
      · intro f hf'
        rw [← hf] at hf'
        simp at hf'
      · rw [← he2]
        exact parseExp_spec he

theorem numAfter_wellFormed {neg : Bool} {r : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : numAfter neg r = some (n, rest)) : n.WellFormed := by
  unfold numAfter at h
  split at h
  · cases h
  · rename_i b bs
    split at h
    · rename_i hb0
      cases hf : parseFracExp bs with
      | none => rw [hf] at h; cases h
      | some p =>
        rcases p with ⟨frac, sgn, ed, r2⟩
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hr⟩ := h
        subst hn
        obtain ⟨hfrac, hed⟩ := parseFracExp_spec hf
        refine ⟨?_, ?_, ?_, hfrac, hed⟩
        · simp
        · show isDigit 48 = true
          decide
        · left; rfl
    · rename_i hb30
      split at h
      · rename_i hbdig
        cases hf : parseFracExp (takeDigits bs).2 with
        | none => rw [hf] at h; cases h
        | some p =>
          rcases p with ⟨frac, sgn, ed, r2⟩
          rw [hf] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hn, hr⟩ := h
          subst hn
          obtain ⟨hfrac, hed⟩ := parseFracExp_spec hf
          refine ⟨by simp, ?_, ?_, hfrac, hed⟩
          · simp [hbdig, takeDigits_all]
          · right
            show (b :: (takeDigits bs).1).head? ≠ some 0x30
            intro he
            exact hb30 (Option.some.inj he)
      · cases h

theorem parseNumber_wellFormed {input : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : parseNumber input = some (n, rest)) : n.WellFormed := by
  unfold parseNumber at h
  split at h
  · exact numAfter_wellFormed h
  · exact numAfter_wellFormed h

theorem digitsToNat_append (a b : Bytes) :
    digitsToNat (a ++ b) = digitsToNat a * 10 ^ b.length + digitsToNat b := by
  induction a with
  | nil => simp [digitsToNat]
  | cons d ds ih =>
    show digitVal d * 10 ^ (ds ++ b).length + digitsToNat (ds ++ b) =
      (digitVal d * 10 ^ ds.length + digitsToNat ds) * 10 ^ b.length + digitsToNat b
    rw [List.length_append, ih, Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul]
    rw [Nat.add_assoc]

theorem frac_getD_digits {n : NumberLexeme}
    (hf : ∀ f ∈ n.fracDigits.toList, f ≠ [] ∧ f.all isDigit = true) :
    ∀ b ∈ n.fracDigits.getD [], isDigit b = true := by
  intro b hb
  cases hv : n.fracDigits with
  | none =>
    rw [hv] at hb
    simp at hb
  | some f =>
    rw [hv] at hb
    simp only [Option.getD_some] at hb
    have := (hf f (by rw [hv]; simp)).2
    exact List.all_eq_true.mp this b hb

theorem mantissa_eq (n : NumberLexeme) :
    n.mantissa = digitsToNat n.intDigits * 10 ^ (n.fracDigits.getD []).length +
      digitsToNat (n.fracDigits.getD []) := by
  unfold NumberLexeme.mantissa NumberLexeme.allDigits
  exact digitsToNat_append _ _

theorem intValue_spec {n : NumberLexeme} {i : Int} (h : n.intValue = some i) :
    n.isIntLexeme = true ∧
      i = (if n.neg then -((digitsToNat n.intDigits : Nat) : Int)
        else ((digitsToNat n.intDigits : Nat) : Int)) := by
  unfold NumberLexeme.intValue at h
  split at h
  · rename_i his
    obtain ⟨-, hv⟩ := int64Span_value h
    exact ⟨his, hv⟩
  · cases h

theorem pow10_zero : pow10 0 = 1 := by simp [pow10]

theorem decimalValue_zero_exp (neg : Bool) (d : Nat) :
    decimalValue neg d 0 = (if neg then -((d : Nat) : Rat) else ((d : Nat) : Rat)) := by
  unfold decimalValue
  rw [pow10_zero]
  cases neg <;> simp [Rat.neg_mul]

theorem exactValue_int {n : NumberLexeme} {i : Int} (h : n.intValue = some i) :
    n.exactValue = (i : Rat) := by
  obtain ⟨his, hval⟩ := intValue_spec h
  unfold NumberLexeme.isIntLexeme at his
  simp only [Bool.and_eq_true] at his
  obtain ⟨hfrac, hexp⟩ := his
  have hfrac' : n.fracDigits = none := Option.isNone_iff_eq_none.mp hfrac
  have hexp' : n.expDigits = none := Option.isNone_iff_eq_none.mp hexp
  have hexp10 : n.exp10 = 0 := by
    simp [NumberLexeme.exp10, hexp', hfrac']
  have hmant : n.mantissa = digitsToNat n.intDigits := by
    simp [NumberLexeme.mantissa, NumberLexeme.allDigits, hfrac']
  rw [NumberLexeme.exactValue, hexp10, hmant, decimalValue_zero_exp]
  rw [hval]
  cases n.neg
  · rfl
  · exact congrArg Neg.neg rfl

theorem isRNE_zero : IsRNE 0 ⟨false, 0, 0⟩ :=
  isRNE_exact 0 _ ⟨by decide, by decide⟩ zero_toRat.symm

def hexFold : Nat → Bytes → Option Nat
  | acc, [] => some acc
  | acc, b :: bs =>
    match hexVal b with
    | some v => hexFold (acc * 16 + v) bs
    | none => none

theorem hexFold_append (acc : Nat) (a b : Bytes) :
    hexFold acc (a ++ b) =
      (match hexFold acc a with
       | some v => hexFold v b
       | none => none) := by
  induction a generalizing acc with
  | nil => simp [hexFold]
  | cons x xs ih =>
    simp only [List.cons_append, hexFold]
    split
    · exact ih _
    · rfl

theorem hex4_eq_hexFold (bs : Bytes) (hlen : 4 ≤ bs.length) :
    hex4 bs = hexFold 0 (List.take 4 bs) := by
  match bs, hlen with
  | a :: b :: c :: d :: rest, _ =>
    simp only [List.take_succ_cons, List.take_zero]
    cases hva : hexVal a <;> cases hvb : hexVal b <;>
      cases hvc : hexVal c <;> cases hvd : hexVal d <;>
      simp [hex4, hexFold, hva, hvb, hvc, hvd, Nat.zero_mul, Nat.zero_add]

theorem hexFold_lt_pow (acc : Nat) (bs : Bytes) (v : Nat)
    (h : hexFold acc bs = some v) :
    v < (acc + 1) * 16 ^ bs.length := by
  induction bs generalizing acc v with
  | nil =>
    simp [hexFold] at h
    subst h
    simp
  | cons b bs ih =>
    simp only [hexFold] at h
    split at h
    · rename_i d hd
      have hdlt := hexVal_lt hd
      have hlt := ih (acc * 16 + d) v h
      rw [List.length_cons, Nat.pow_succ]
      have h1 : acc * 16 + d + 1 ≤ (acc + 1) * 16 := by omega
      have h2 : ((acc * 16 + d + 1) * 16 ^ bs.length) ≤
          (((acc + 1) * 16) * 16 ^ bs.length) :=
        Nat.mul_le_mul_right _ h1
      have h3 : v < ((acc + 1) * 16) * 16 ^ bs.length := Nat.lt_of_lt_of_le hlt h2
      calc v < ((acc + 1) * 16) * 16 ^ bs.length := h3
        _ = (acc + 1) * (16 ^ bs.length * 16) := by
          rw [Nat.mul_assoc, Nat.mul_comm 16 (16 ^ bs.length)]
    · cases h

theorem hexFold_digits (acc : Nat) (bs : Bytes) (v : Nat)
    (h : hexFold acc bs = some v) : ∀ b ∈ bs, hexVal b ≠ none := by
  induction bs generalizing acc v with
  | nil => simp
  | cons b bs ih =>
    simp only [hexFold] at h
    split at h
    · rename_i d hd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hd]; simp
      · exact ih _ _ h x hx
    · cases h

theorem not_lt_of_lt_rat {a b : Rat} (h : a < b) : ¬ b < a := by
  intro h2
  have h1 := Rat.le_of_lt h
  have h2' := Rat.le_of_lt h2
  have he : a = b := Rat.le_antisymm h1 h2'
  rw [he] at h
  exact Rat.lt_irrefl h

theorem absRat_neg (a : Rat) : absRat (-a) = absRat a := by
  unfold absRat
  by_cases h : a < 0
  · have h' : ¬ -a < 0 := by
      intro h2
      have hpos : 0 < -a := neg_pos_of_neg h
      exact (not_lt_of_lt_rat h2) hpos
    rw [if_neg h', if_pos h]
  · rw [if_neg h]
    by_cases hlt : 0 < a
    · have h' : -a < 0 := by
        have hh := (Rat.add_lt_add_right (a := 0) (b := a) (c := -a)).mpr hlt
        rwa [show (0 : Rat) + -a = -a from Rat.zero_add (-a), Rat.add_neg_cancel] at hh
      rw [if_pos h', Rat.neg_neg]
    · have hle : a ≤ 0 := Rat.not_lt.mp hlt
      have h0 : 0 ≤ a := Rat.not_lt.mp h
      have hz : a = 0 := (Rat.le_antisymm h0 hle).symm
      rw [hz, Rat.neg_zero, if_neg (Rat.lt_irrefl (a := (0 : Rat)))]

theorem Binary64.toRat_neg (x : Binary64) :
    (⟨!x.sign, x.exp, x.mant⟩ : Binary64).toRat = -x.toRat := by
  unfold Binary64.toRat
  cases x with
  | mk sign exp mant =>
    cases sign <;> simp [Rat.neg_mul]

theorem add_neg_neg (a b : Rat) : a - -b = a + b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg]

theorem neg_sub' (a b : Rat) : -a - b = -(a - -b) := by
  rw [add_neg_neg, Rat.neg_add, Rat.sub_eq_add_neg]

theorem neg_sub'' (a b : Rat) : -a - -b = -(a - b) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_add, Rat.neg_neg]

theorem IsRNE_neg {q : Rat} {x : Binary64} (h : IsRNE q x) :
    IsRNE (-q) ⟨!x.sign, x.exp, x.mant⟩ := by
  obtain ⟨hfin, hnear, htie⟩ := h
  refine ⟨hfin, ?_, ?_⟩
  · intro y hy
    have h := hnear ⟨!y.sign, y.exp, y.mant⟩ hy
    have hL : absRat (-q - y.toRat) = absRat (q - (⟨!y.sign, y.exp, y.mant⟩ : Binary64).toRat) := by
      rw [Binary64.toRat_neg, neg_sub', absRat_neg]
    have hR : absRat (-q - (⟨!x.sign, x.exp, x.mant⟩ : Binary64).toRat) = absRat (q - x.toRat) := by
      rw [Binary64.toRat_neg, neg_sub'', absRat_neg]
    rw [hL, hR]
    exact h
  · intro y hy hty
    have hL : absRat (-q - y.toRat) = absRat (q - (⟨!y.sign, y.exp, y.mant⟩ : Binary64).toRat) := by
      rw [Binary64.toRat_neg, neg_sub', absRat_neg]
    have hR : absRat (-q - (⟨!x.sign, x.exp, x.mant⟩ : Binary64).toRat) = absRat (q - x.toRat) := by
      rw [Binary64.toRat_neg, neg_sub'', absRat_neg]
    have ht2 : absRat (q - (⟨!y.sign, y.exp, y.mant⟩ : Binary64).toRat) = absRat (q - x.toRat) := by
      rw [← hL, ← hR]
      exact hty
    have h := htie ⟨!y.sign, y.exp, y.mant⟩ hy ht2
    rcases h with h | h
    · left
      rw [Binary64.toRat_neg] at h
      rw [Binary64.toRat_neg]
      have hyx : y.toRat = -x.toRat := by
        have h' : -y.toRat = x.toRat := h
        have := congrArg Neg.neg h'
        simpa [Rat.neg_neg] using this
      exact hyx
    · right
      exact h

theorem exactValue_eq_decimalValue (n : NumberLexeme) :
    n.exactValue = decimalValue n.neg n.mantissa n.exp10 := rfl

theorem isRNE_of_toRat (x : Binary64) (hx : x.Finite) : IsRNE x.toRat x :=
  isRNE_exact _ _ hx rfl

theorem isRNE_of_exactValue_eq {n : NumberLexeme} {x : Binary64}
    (hx : x.Finite) (h : n.exactValue = x.toRat) : IsRNE n.exactValue x :=
  isRNE_exact _ _ hx h

theorem decimalValue_neg (neg : Bool) (m : Nat) (e : Int) :
    decimalValue (!neg) m e = -decimalValue neg m e := by
  unfold decimalValue
  cases neg
  · simp [Rat.neg_mul]
  · simp [Rat.neg_mul]

theorem exactValue_neg (n : NumberLexeme) :
    ({ n with neg := !n.neg } : NumberLexeme).exactValue = -n.exactValue := by
  cases n with
  | mk neg intDigits fracDigits expSign expDigits =>
    simp [NumberLexeme.exactValue, NumberLexeme.mantissa, NumberLexeme.exp10,
      NumberLexeme.allDigits, decimalValue_neg]

/-- A real lexeme denotes `x` when `x` is the correctly rounded binary64
    value of its exact decimal value. -/
def NumberLexeme.RealDenotes (n : NumberLexeme) (x : Binary64) : Prop :=
  n.isIntLexeme = false ∧ IsRNE n.exactValue x

theorem realDenotes_neg {n : NumberLexeme} {x : Binary64}
    (h : n.RealDenotes x) :
    ({ n with neg := !n.neg } : NumberLexeme).RealDenotes ⟨!x.sign, x.exp, x.mant⟩ := by
  obtain ⟨hint, hrne⟩ := h
  refine ⟨?_, ?_⟩
  · cases n with
    | mk neg i f es ed => simpa [NumberLexeme.isIntLexeme] using hint
  · rw [exactValue_neg]
    exact IsRNE_neg hrne

def roundQuotRem (q r den : Nat) : Nat :=
  if 2 * r < den then q
  else if den < 2 * r then q + 1
  else if q % 2 = 0 then q else q + 1

theorem roundQuotRem_ge (q r den : Nat) : q ≤ roundQuotRem q r den := by
  unfold roundQuotRem
  split
  · exact Nat.le_refl q
  · split
    · exact Nat.le_succ q
    · split
      · exact Nat.le_refl q
      · exact Nat.le_succ q

theorem roundQuotRem_le (q r den : Nat) : roundQuotRem q r den ≤ q + 1 := by
  unfold roundQuotRem
  split
  · exact Nat.le_succ q
  · split
    · exact Nat.le_refl (q + 1)
    · split
      · exact Nat.le_succ q
      · exact Nat.le_refl (q + 1)

/-- On a tie the chosen mantissa is even. -/
theorem roundQuotRem_even_of_tie (q r den : Nat) (h : 2 * r = den) :
    (roundQuotRem q r den) % 2 = 0 := by
  unfold roundQuotRem
  rw [if_neg (by omega), if_neg (by omega)]
  split
  · assumption
  · rename_i hodd
    show (q + 1) % 2 = 0
    omega

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem absDiff_eq_natAbs (a b : Nat) :
    absDiff a b = Int.natAbs ((a : Int) - (b : Int)) := by
  unfold absDiff
  split
  · rename_i h
    have h' : ((a : Int) - (b : Int)) = -(((b - a : Nat)) : Int) := by
      have hb : (b : Int) = (a : Int) + (((b - a : Nat)) : Int) := by
        rw [← Int.natCast_add]
        congr 1
        omega
      omega
    rw [h', Int.natAbs_neg, Int.natAbs_natCast]
  · rename_i h
    have h' : ((a : Int) - (b : Int)) = (((a - b : Nat)) : Int) := by
      have ha : (a : Int) = (b : Int) + (((a - b : Nat)) : Int) := by
        rw [← Int.natCast_add]
        congr 1
        omega
      omega
    rw [h', Int.natAbs_natCast]

theorem absDiff_self (a : Nat) : absDiff a a = 0 := by simp [absDiff]

theorem absDiff_q (q r den : Nat) : absDiff (q * den) (q * den + r) = r := by
  unfold absDiff
  rw [if_pos (by omega)]
  omega

theorem absDiff_q1 (q r den : Nat) (hr : r ≤ den) :
    absDiff ((q + 1) * den) (q * den + r) = den - r := by
  unfold absDiff
  rw [show (q + 1) * den = q * den + den from by rw [Nat.add_mul, Nat.one_mul]]
  by_cases h : q * den + den ≤ q * den + r
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem roundQuotRem_dist (q r den : Nat) (hr : r ≤ den) :
    absDiff (roundQuotRem q r den * den) (q * den + r) = min r (den - r) := by
  unfold roundQuotRem
  split
  · rw [absDiff_q]
    exact (Nat.min_eq_left (by omega)).symm
  · split
    · rw [absDiff_q1 _ _ _ hr]
      exact (Nat.min_eq_right (by omega)).symm
    · rename_i htie
      have h2r : 2 * r = den := by omega
      split
      · rw [absDiff_q]
        exact (Nat.min_eq_left (by omega)).symm
      · rw [absDiff_q1 _ _ _ hr]
        have hdr : den - r = r := by omega
        rw [hdr, Nat.min_self]

theorem roundQuotRem_min (q r den : Nat) (hr : r ≤ den) :
    ∀ m, (m = q ∨ m = q + 1) →
      absDiff (roundQuotRem q r den * den) (q * den + r) ≤ absDiff (m * den) (q * den + r) := by
  intro m hm
  rw [roundQuotRem_dist q r den hr]
  rcases hm with rfl | rfl
  · rw [absDiff_q]
    exact Nat.min_le_left _ _
  · rw [absDiff_q1 _ _ _ hr]
    exact Nat.min_le_right _ _

theorem roundQuotRem_unique (q r den m : Nat) (hr : r ≤ den)
    (hm : m = q ∨ m = q + 1)
    (hmin : absDiff (m * den) (q * den + r) = min r (den - r))
    (heven : 2 * r = den → m % 2 = 0) :
    m = roundQuotRem q r den := by
  unfold roundQuotRem
  split
  · rename_i hlt
    rcases hm with rfl | rfl
    · rfl
    · exfalso
      rw [absDiff_q1 _ _ _ hr] at hmin
      have hmin' : min r (den - r) = den - r := Nat.min_eq_right (by omega)
      rw [hmin'] at hmin
      omega
  · split
    · rename_i hgt
      rcases hm with rfl | rfl
      · exfalso
        rw [absDiff_q] at hmin
        have hmin' : min r (den - r) = den - r := Nat.min_eq_right (by omega)
        rw [hmin'] at hmin
        omega
      · rfl
    · rename_i htie
      have h2r : 2 * r = den := by omega
      have hmeven : m % 2 = 0 := heven h2r
      rcases hm with rfl | rfl
      · split
        · rfl
        · rename_i hodd
          omega
      · split
        · rename_i hevenq
          omega
        · rfl

theorem toRat_exp1075 (mant : Nat) :
    (⟨false, 1075, mant⟩ : Binary64).toRat = ((2 ^ 52 + mant : Nat) : Rat) := by
  unfold Binary64.toRat
  have hne : ¬ (1075 : Nat) = 0 := by omega
  simp [hne, pow2]
  rw [show (2 : Rat) ^ 52 = 4503599627370496 from by decide]
  simp [twoPow]
theorem finite_exp1075 (mant : Nat) (hm : mant < 2 ^ 52) :
    (⟨false, 1075, mant⟩ : Binary64).Finite := by
  unfold Binary64.Finite
  simp only
  exact ⟨by decide, hm⟩
theorem isRNE_exp1075 (mant : Nat) (hm : mant < 2 ^ 52) :
    IsRNE (((2 ^ 52 + mant : Nat) : Rat)) ⟨false, 1075, mant⟩ :=
  isRNE_exact _ _ (finite_exp1075 mant hm) (toRat_exp1075 mant).symm



theorem rat_inv_two_mul : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel 2 (by decide)

theorem rat_two_mul_inv : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)

theorem normal_isRNE (E mant : Nat) (hE1 : 1 ≤ E) (hE : E < 2047) (hm : mant < 2 ^ 52) :
    IsRNE (((2 ^ 52 + mant : Nat) : Rat) * pow2 ((E : Int) - 1075))
      ⟨false, E, mant⟩ := by
  refine isRNE_exact _ _ ?_ ?_
  · unfold Binary64.Finite
    simp only
    exact ⟨hE, hm⟩
  · unfold Binary64.toRat
    have hne : ¬ E = 0 := by omega
    simp [hne]
    rw [show (2 : Rat) ^ 52 = 4503599627370496 from by decide]
theorem subnormal_isRNE (mant : Nat) (hm : mant < 2 ^ 52) :
    IsRNE ((mant : Rat) * pow2 (-1074)) ⟨false, 0, mant⟩ := by
  refine isRNE_exact _ _ ?_ (subnormal_toRat mant).symm
  unfold Binary64.Finite
  simp only
  exact ⟨by decide, hm⟩

/-- `roundQuotRem` is nearest among all integer grid points `m`, not just
    the two neighbours: the distance `|m*den - (q*den+r)|` is minimal. -/
theorem roundQuotRem_global_min (q r den : Nat) (hr : r ≤ den) :
    ∀ m, absDiff (roundQuotRem q r den * den) (q * den + r) ≤
      absDiff (m * den) (q * den + r) := by
  intro m
  have hbase : absDiff (roundQuotRem q r den * den) (q * den + r) = min r (den - r) :=
    roundQuotRem_dist q r den hr
  by_cases hm : m ≤ q
  · have hle : m * den ≤ q * den := Nat.mul_le_mul_right den hm
    rw [hbase]
    refine Nat.le_trans (Nat.min_le_left _ _) ?_
    unfold absDiff
    rw [if_pos (by omega)]
    omega
  · have hm1 : q + 1 ≤ m := by omega
    have hle : (q + 1) * den ≤ m * den := Nat.mul_le_mul_right den hm1
    have hqd : (q + 1) * den = q * den + den := by rw [Nat.add_mul, Nat.one_mul]
    have hle' : q * den + den ≤ m * den := by rwa [← hqd]
    have h2 : q * den + r ≤ m * den := Nat.le_trans (Nat.add_le_add_left hr _) hle'
    rw [hbase]
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    unfold absDiff
    split <;> omega

theorem absRat_of_nonneg {a : Rat} (h : 0 ≤ a) : absRat a = a := by
  unfold absRat
  split
  · rename_i hlt
    have heq : a = 0 := Rat.le_antisymm (Rat.le_of_lt hlt) h
    rw [heq, Rat.neg_zero]
  · rfl

theorem absRat_mul_pos (a p : Rat) (hp : 0 < p) : absRat (a * p) = absRat a * p := by
  unfold absRat
  by_cases ha : a < 0
  · have hm : a * p < 0 := by
      have h1 : a * p < 0 * p := (Rat.mul_lt_mul_right hp).mpr ha
      rwa [Rat.zero_mul] at h1
    rw [if_pos ha, if_pos hm, Rat.neg_mul]
  · have hm : ¬ a * p < 0 := by
      apply Rat.not_lt.mpr
      exact Rat.mul_nonneg (Rat.not_lt.mp ha) (Rat.le_of_lt hp)
    rw [if_neg ha, if_neg hm]

theorem rat_sub_mul (a b p : Rat) : (a - b) * p = a * p - b * p := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.sub_eq_add_neg]

theorem absRat_inv_pos (a : Rat) (ha : 0 < a) : absRat a⁻¹ = (absRat a)⁻¹ := by
  rw [absRat_of_nonneg (Rat.le_of_lt ha), absRat_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ha))]
theorem absRat_div_pos (a d : Rat) (hd : 0 < d) : absRat (a / d) = absRat a / d := by
  have hinv : 0 < d⁻¹ := Rat.inv_pos.mpr hd
  show absRat (a * d⁻¹) = absRat a * d⁻¹
  exact absRat_mul_pos a d⁻¹ hinv

theorem rat_ofInt_normalize (n : Int) : (n : Rat) = Rat.normalize n 1 := by
  rw [Rat.normalize_eq]
  simp [Rat.ofInt, Nat.gcd_one_right, Nat.div_one]

theorem rat_natCast_add (a b : Nat) :
    ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  have h1 : ((a + b : Nat) : Rat) = ((↑a + ↑b : Int) : Rat) := by
    show (((a + b : Nat) : Int) : Rat) = ((↑a + ↑b : Int) : Rat)
    rw [Int.natCast_add]
  have h2 : (a : Rat) + (b : Rat) = Rat.normalize (↑a + ↑b) 1 := by
    rw [Rat.add_def]
    simp [Rat.ofInt]
  rw [h2, h1, rat_ofInt_normalize]

theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 := rfl

theorem rat_natCast_mul (a b : Nat) :
    ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  induction b with
  | zero => rw [Nat.mul_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, rat_natCast_add, ih]
    rw [show ((b + 1 : Nat) : Rat) = (b : Rat) + 1 by
      rw [rat_natCast_add, rat_natCast_one]]
    rw [Rat.mul_add, Rat.mul_one]

theorem rat_natCast_inj {a b : Nat} (h : (a : Rat) = (b : Rat)) : a = b := by
  have hnum := congrArg Rat.num h
  exact Int.natCast_inj.mp hnum

theorem rat_natCast_ne_zero {a : Nat} (h : a ≠ 0) : (a : Rat) ≠ 0 := by
  intro hz
  have hnum : ((a : Int)) = 0 := congrArg Rat.num hz
  exact h (Int.natCast_eq_zero.mp hnum)

theorem rat_natCast_sub {b a : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hsum : ((a - b : Nat) : Rat) + (b : Rat) = (a : Rat) := by
    rw [← rat_natCast_add]
    congr 1
    omega
  rw [← hsum, Rat.add_sub_cancel]

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

theorem rat_natCast_nonneg (n : Nat) : 0 ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [show ((n + 1 : Nat) : Rat) = (n : Rat) + 1 by
      rw [rat_natCast_add, rat_natCast_one]]
    exact Rat.add_nonneg ih (by decide)

theorem rat_natCast_pos {n : Nat} (h : n ≠ 0) : 0 < (n : Rat) :=
  Rat.lt_of_le_of_ne (rat_natCast_nonneg n) (Ne.symm (rat_natCast_ne_zero h))

theorem rat_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a ≤ b) : a * c ≤ b * c := by
  rcases Rat.le_iff_lt_or_eq.mp h with hlt | heq
  · exact Rat.le_of_lt ((Rat.mul_lt_mul_right hc).mpr hlt)
  · rw [heq]
    exact Rat.le_refl

theorem rat_neg_sub (x y : Rat) : -(x - y) = y - x := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]

theorem rat_natDiv_mul (r den : Nat) (hd : den ≠ 0) :
    (r : Rat) / (den : Rat) * (den : Rat) = (r : Rat) := by
  have hdz : (den : Rat) ≠ 0 := rat_natCast_ne_zero hd
  show (r : Rat) * (den : Rat)⁻¹ * (den : Rat) = (r : Rat)
  rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hdz, Rat.mul_one]

theorem rat_scaled_sub (Q m r den : Nat) (hd : den ≠ 0) :
    ((Q : Rat) + (r : Rat) / (den : Rat) - (m : Rat)) * (den : Rat) =
      (((Q * den + r : Nat)) : Rat) - ((m * den : Nat) : Rat) := by
  rw [rat_sub_mul, Rat.add_mul, rat_natDiv_mul r den hd]
  rw [rat_natCast_add, rat_natCast_mul, rat_natCast_mul]

theorem absRat_natCast_sub (a b : Nat) :
    absRat ((a : Rat) - (b : Rat)) = ((absDiff a b : Nat) : Rat) := by
  have hdiff : absDiff a b = if a ≤ b then b - a else a - b := rfl
  by_cases h : b ≤ a
  · have hda : absDiff a b = a - b := by
      rw [hdiff]
      by_cases hab : a ≤ b
      · rw [if_pos hab]
        omega
      · rw [if_neg hab]
    rw [hda, ← rat_natCast_sub h, absRat_of_nonneg (rat_natCast_nonneg _)]
  · have h' : a ≤ b := by omega
    have hda : absDiff a b = b - a := by
      rw [hdiff, if_pos h']
    have hsub : ((b - a : Nat) : Rat) = (b : Rat) - (a : Rat) := rat_natCast_sub h'
    have hneg : (a : Rat) - (b : Rat) = -((b - a : Nat) : Rat) := by
      rw [hsub, rat_neg_sub]
    rw [hda, hneg, absRat_neg, absRat_of_nonneg (rat_natCast_nonneg _)]

theorem dist_transport (Q m r den : Nat) (P : Rat) (hP : 0 < P) (hd : den ≠ 0) :
    absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * P - (m : Rat) * P) =
      ((absDiff (m * den) (Q * den + r) : Nat) : Rat) * (P / (den : Rat)) := by
  have hdz : (den : Rat) ≠ 0 := rat_natCast_ne_zero hd
  have hdpos : (0 : Rat) < (den : Rat) := rat_natCast_pos hd
  have hfactor : ((Q : Rat) + (r : Rat) / (den : Rat)) * P - (m : Rat) * P =
      (((Q : Rat) + (r : Rat) / (den : Rat) - (m : Rat))) * P := by
    rw [rat_sub_mul]
  rw [hfactor, absRat_mul_pos _ _ hP]
  have hx : ((Q : Rat) + (r : Rat) / (den : Rat) - (m : Rat)) =
      ((((Q * den + r : Nat)) : Rat) - ((m * den : Nat) : Rat)) / (den : Rat) := by
    have h1 := rat_scaled_sub Q m r den hd
    calc (Q : Rat) + r / den - m
        = ((Q : Rat) + r / den - m) * (den : Rat) * (den : Rat)⁻¹ := by
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hdz, Rat.mul_one]
      _ = (↑(Q * den + r) - ↑(m * den)) * (den : Rat)⁻¹ := by rw [h1]
      _ = (↑(Q * den + r) - ↑(m * den)) / (den : Rat) := rfl
  rw [hx, absRat_div_pos _ _ hdpos, absRat_natCast_sub]
  rw [absDiff_comm (Q * den + r) (m * den)]
  calc (↑(absDiff (m * den) (Q * den + r)) / (den : Rat)) * P
      = ↑(absDiff (m * den) (Q * den + r)) * (den : Rat)⁻¹ * P := rfl
    _ = ↑(absDiff (m * den) (Q * den + r)) * ((den : Rat)⁻¹ * P) := Rat.mul_assoc _ _ _
    _ = ↑(absDiff (m * den) (Q * den + r)) * (P * (den : Rat)⁻¹) := by
        rw [Rat.mul_comm ((den : Rat)⁻¹) P]

theorem pow2_pos (e : Int) : 0 < pow2 e := by
  cases e with
  | ofNat n => exact twoPow_pos n
  | negSucc n => exact Rat.inv_pos.mpr (twoPow_pos (n + 1))

theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hb : b = a + (b - a) := by omega
  rw [hb, rat_natCast_add]
  have h0 : (0 : Rat) ≤ ↑(b - a) := rat_natCast_nonneg _
  have hm := (Rat.add_le_add_left (c := (a : Rat))).mpr h0
  rwa [Rat.add_zero] at hm

theorem absDiff_add_left (K a b : Nat) :
    absDiff (K + a) (K + b) = absDiff a b := by
  unfold absDiff
  split <;> split <;> omega

theorem normal_toRat (E mant : Nat) (hE : 1 ≤ E) :
    (⟨false, E, mant⟩ : Binary64).toRat =
      ((2 ^ 52 + mant : Nat) : Rat) * pow2 ((E : Int) - 1075) := by
  unfold Binary64.toRat
  have hne : ¬ E = 0 := by omega
  simp only [hne, if_false, Bool.false_eq_true, if_true]
  rw [rat_natCast_add]
  rw [show (2 : Rat) ^ 52 = 4503599627370496 from by decide]
  rw [show ((2 : Nat) ^ 52) = 4503599627370496 from by decide]
  rw [Rat.one_mul]
  rw [show ((4503599627370496 : Nat) : Rat) = 4503599627370496 from by decide]

/-- In the subnormal fixed-exponent grid (`m * 2^-1074`) the mantissa chosen
    by `roundQuotRem` is nearest to the exact value `(Q + r/den) * 2^-1074`. -/
theorem subnormal_grid_nearest
    (Q r den : Nat) (hden : den ≠ 0) (hr : r < den) :
    ∀ m : Nat,
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * pow2 (-1074) -
        (m : Rat) * pow2 (-1074)) ≥
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * pow2 (-1074) -
        (roundQuotRem Q r den : Rat) * pow2 (-1074)) := by
  intro m
  let P := pow2 (-1074)
  have hP : 0 < P := pow2_pos _
  have hdenpos : (0 : Rat) < (den : Rat) := rat_natCast_pos hden
  have hPden : 0 < P / (den : Rat) := by
    show 0 < P * (den : Rat)⁻¹
    exact Rat.mul_pos hP (Rat.inv_pos.mpr hdenpos)
  have htr : ∀ x : Nat,
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * P - (x : Rat) * P) =
      ((absDiff (x * den) (Q * den + r) : Nat) : Rat) * (P / (den : Rat)) :=
    fun x => dist_transport Q x r den P hP hden
  have hmin := roundQuotRem_global_min Q r den (Nat.le_of_lt hr) m
  have hcast := rat_natCast_le hmin
  have hmul := rat_mul_le_mul_right hPden hcast
  change absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * P - (m : Rat) * P) ≥
    absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * P -
      (roundQuotRem Q r den : Rat) * P)
  rw [htr m, htr (roundQuotRem Q r den)]
  exact hmul

/-- Same statement for actual subnormal `Binary64` values. -/
theorem subnormal_toRat_nearest
    (Q r den : Nat) (hden : den ≠ 0) (hr : r < den) (hQ : Q + 1 < 2 ^ 52) :
    ∀ m, m < 2 ^ 52 →
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * pow2 (-1074) -
        (⟨false, 0, m⟩ : Binary64).toRat) ≥
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * pow2 (-1074) -
        (⟨false, 0, roundQuotRem Q r den⟩ : Binary64).toRat) := by
  intro m hm
  have hround : roundQuotRem Q r den < 2 ^ 52 := by
    have := roundQuotRem_le Q r den
    omega
  rw [show (⟨false, 0, m⟩ : Binary64).toRat = (m : Rat) * pow2 (-1074) from subnormal_toRat m,
    show (⟨false, 0, roundQuotRem Q r den⟩ : Binary64).toRat =
      (roundQuotRem Q r den : Rat) * pow2 (-1074) from subnormal_toRat _]
  exact subnormal_grid_nearest Q r den hden hr m

/-- The largest finite binary64 (`DBL_MAX`). -/
def Binary64.maxFinite : Binary64 := ⟨false, 2046, 2 ^ 52 - 1⟩

theorem maxFinite_finite : Binary64.maxFinite.Finite := by
  unfold Binary64.maxFinite Binary64.Finite
  simp only
  exact ⟨by decide, by decide⟩

theorem maxFinite_toRat :
    Binary64.maxFinite.toRat = ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 := by
  unfold Binary64.maxFinite
  rw [normal_toRat 2046 (2 ^ 52 - 1) (by decide)]
  rw [show (2 ^ 52 + (2 ^ 52 - 1)) = 2 ^ 53 - 1 by
    have h : (2 : Nat) ^ 53 = 2 ^ 52 * 2 := by
      rw [show 53 = 52 + 1 from rfl, Nat.pow_succ]
    have h1 : 0 < 2 ^ 52 := by decide
    omega]
  rw [show (↑(2046 : Nat) - 1075 : Int) = 971 by decide]

/-- Rounding threshold: halfway between the largest finite value and the
    next (non-finite) value; at or above it the result overflows. -/
def roundThreshold : Rat := ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 + pow2 970

theorem maxFinite_lt_threshold : Binary64.maxFinite.toRat < roundThreshold := by
  rw [maxFinite_toRat]
  unfold roundThreshold
  have h : 0 < pow2 970 := pow2_pos _
  rw [Rat.lt_iff_sub_pos]
  rw [Rat.add_comm, Rat.add_sub_cancel]
  exact h

/-- Overflow-aware rounding specification: `some x` is nearest-even and below
    the overflow threshold, `none` is the non-finite (overflow) result. -/
def RoundsTo (q : Rat) (o : Option Binary64) : Prop :=
  match o with
  | some x => IsRNE q x ∧ absRat q < roundThreshold
  | none => roundThreshold ≤ absRat q

theorem roundsTo_some_below {q : Rat} {x : Binary64} (h : RoundsTo q (some x)) :
    absRat q < roundThreshold := h.2

theorem roundsTo_none_iff {q : Rat} : RoundsTo q none ↔ roundThreshold ≤ absRat q := Iff.rfl

/-- A correctly rounded finite value can never overflow. -/
theorem not_roundsTo_some_of_none {q : Rat} {x : Binary64}
    (hn : RoundsTo q none) : ¬ RoundsTo q (some x) := by
  intro h
  have h1 := h.2
  have h2 := hn
  rw [roundsTo_none_iff] at h2
  exact absurd h1 (Rat.not_lt.mpr h2)

theorem twoPow_ge_one (n : Nat) : 1 ≤ twoPow n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [twoPow_succ]
    have h2 : (1 : Rat) ≤ 2 := by decide
    have h := rat_mul_le_mul_right (a := 1) (b := twoPow n) (c := 2) (by decide) ih
    rw [Rat.one_mul] at h
    exact Rat.le_trans h2 h

theorem twoPow_mono {a b : Nat} (h : a ≤ b) : twoPow a ≤ twoPow b := by
  have hb : b = a + (b - a) := by omega
  rw [hb, twoPow_add]
  have h1 : 1 ≤ twoPow (b - a) := twoPow_ge_one _
  have hpos : 0 < twoPow a := twoPow_pos a
  have hm : twoPow a * 1 ≤ twoPow a * twoPow (b - a) := by
    rw [Rat.mul_comm (twoPow a) 1, Rat.mul_comm (twoPow a) (twoPow (b - a))]
    exact rat_mul_le_mul_right hpos h1
  rwa [Rat.mul_one] at hm

theorem min_le_half_den (r den : Nat) (hr : r ≤ den) :
    2 * min r (den - r) ≤ den := by
  by_cases h : r ≤ den - r
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

theorem rat_div_le_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  have := rat_mul_le_mul_right hinv h
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc), Rat.mul_one,
    Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc), Rat.mul_one] at this

theorem roundQuotRem_error_le_half
    (Q r den : Nat) (hden : den ≠ 0) (hr : r ≤ den) :
    absRat (((Q : Rat) + (r : Rat) / (den : Rat)) - (roundQuotRem Q r den : Rat)) ≤ (1 : Rat) / 2 := by
  have hdz : (den : Rat) ≠ 0 := rat_natCast_ne_zero hden
  have hdpos : (0 : Rat) < (den : Rat) := rat_natCast_pos hden
  have hP : (0 : Rat) < 1 := by decide
  have htr := dist_transport Q (roundQuotRem Q r den) r den 1 hP hden
  have hlhs : absRat (((Q : Rat) + (r : Rat) / (den : Rat)) * 1 -
      (roundQuotRem Q r den : Rat) * 1) =
      absRat (((Q : Rat) + (r : Rat) / (den : Rat)) - (roundQuotRem Q r den : Rat)) := by
    rw [Rat.mul_one, Rat.mul_one]
  rw [hlhs] at htr
  rw [htr]
  let d := absDiff (roundQuotRem Q r den * den) (Q * den + r)
  have hd_eq : d = min r (den - r) := by
    show absDiff (roundQuotRem Q r den * den) (Q * den + r) = min r (den - r)
    exact roundQuotRem_dist Q r den hr
  have hd2 : 2 * d ≤ den := by
    rw [hd_eq]; exact min_le_half_den r den hr
  have hcast : ((2 * d : Nat) : Rat) ≤ (den : Rat) := rat_natCast_le hd2
  have hleft : ((2 * d : Nat) : Rat) = (2 : Rat) * (d : Rat) := by
    rw [rat_natCast_mul]
    rw [show ((2 : Nat) : Rat) = 2 from by decide]
  rw [hleft] at hcast
  have hinv2 : 0 < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
  have hstep := rat_mul_le_mul_right hinv2 hcast
  have hL0 : 2 * ((d : Rat) * (2 : Rat)⁻¹) = (d : Rat) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) (d : Rat), Rat.mul_assoc,
      Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]
  have hL : (2 : Rat) * (d : Rat) * (2 : Rat)⁻¹ = (d : Rat) := by
    rw [Rat.mul_assoc]
    exact hL0
  have hR : (den : Rat) * (2 : Rat)⁻¹ = (den : Rat) / 2 := rfl
  rw [hL, hR] at hstep
  -- goal: ↑d * (1 / ↑den) ≤ 1 / 2
  have h1 : (1 : Rat) / (den : Rat) = (den : Rat)⁻¹ := by
    rw [Rat.div_def, Rat.one_mul]
  rw [h1]
  have hdeninvpos : 0 < (den : Rat)⁻¹ := Rat.inv_pos.mpr hdpos
  have hstep2 := rat_mul_le_mul_right hdeninvpos hstep
  have hR2 : ((den : Rat) / 2) * (den : Rat)⁻¹ = (1 : Rat) / 2 := by
    rw [Rat.div_def ((den : Rat)) 2, Rat.div_def (1 : Rat) 2]
    rw [Rat.mul_assoc, Rat.mul_comm ((2 : Rat)⁻¹) ((den : Rat)⁻¹),
      ← Rat.mul_assoc ((den : Rat)) ((den : Rat)⁻¹) ((2 : Rat)⁻¹),
      Rat.mul_inv_cancel _ hdz, Rat.one_mul]
  rw [hR2] at hstep2
  exact hstep2

def skipWsCount : Bytes → Nat
  | [] => 0
  | b :: bs => if isWs b then 1 + skipWsCount bs else 0

theorem skipWs_eq_drop : ∀ (l : Bytes), skipWs l = l.drop (skipWsCount l)
  | [] => rfl
  | b :: bs => by
    cases h : isWs b with
    | true =>
      simp only [skipWs, skipWsCount, h, if_true]
      rw [skipWs_eq_drop bs]
      rw [show 1 + skipWsCount bs = skipWsCount bs + 1 by omega, List.drop_succ_cons]
    | false =>
      simp [skipWs, skipWsCount, h]

theorem skipWs_length (l : Bytes) : (skipWs l).length = l.length - skipWsCount l := by
  rw [skipWs_eq_drop, List.length_drop]

end GlTF.Json

namespace GlTF.Json

theorem normal_grid_nearest
    (E Q r den : Nat) (hE : 1 ≤ E) (hden : den ≠ 0) (hr : r < den)
    (hQ : Q + 1 < 2 ^ 52) :
    ∀ m, m < 2 ^ 52 →
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * pow2 ((E : Int) - 1075) -
        (((2 ^ 52 + m : Nat) : Rat) * pow2 ((E : Int) - 1075))) ≥
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * pow2 ((E : Int) - 1075) -
        (((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) * pow2 ((E : Int) - 1075))) := by
  intro m hm
  let P := pow2 ((E : Int) - 1075)
  have hP : 0 < P := pow2_pos _
  have hdenpos : (0 : Rat) < (den : Rat) := rat_natCast_pos hden
  have hPden : 0 < P / (den : Rat) := by
    show 0 < P * (den : Rat)⁻¹
    exact Rat.mul_pos hP (Rat.inv_pos.mpr hdenpos)
  have hround : roundQuotRem Q r den < 2 ^ 52 := by
    have := roundQuotRem_le Q r den
    omega
  have htr : ∀ x, x < 2 ^ 52 →
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
        (((2 ^ 52 + x : Nat) : Rat) * P)) =
      ((absDiff ((2 ^ 52 + x) * den) ((2 ^ 52 + Q) * den + r) : Nat) : Rat) * (P / (den : Rat)) :=
    fun x _ => dist_transport (2 ^ 52 + Q) (2 ^ 52 + x) r den P hP hden
  have hdm : absDiff ((2 ^ 52 + m) * den) ((2 ^ 52 + Q) * den + r) =
      absDiff (m * den) (Q * den + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  have hdR : absDiff ((2 ^ 52 + roundQuotRem Q r den) * den) ((2 ^ 52 + Q) * den + r) =
      absDiff (roundQuotRem Q r den * den) (Q * den + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  have hmin := roundQuotRem_global_min Q r den (Nat.le_of_lt hr) m
  have hcast := rat_natCast_le hmin
  have hmul := rat_mul_le_mul_right hPden hcast
  change absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
      (((2 ^ 52 + m : Nat) : Rat) * P)) ≥
    absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
      (((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) * P))
  rw [htr (roundQuotRem Q r den) hround, htr m hm, hdR, hdm]
  exact hmul

end GlTF.Json

namespace GlTF.Json

/-! ## Executable exact binary64 rounding -/

/-- Binary search for the largest `k ∈ [lo, hi]` with
    `2^(k-1075) ≤ q`, assuming `2^(lo-1075) ≤ q`.  The `[0, 2098]` range has
    2099 points, so 12 halvings always reduce it to a single point. -/
def binadeMid (lo hi : Nat) : Nat := (lo + hi + 1) / 2

def binadeSearchAux (q : Rat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      if decide (pow2 ((binadeMid lo hi : Int) - 1075) ≤ q) then
        binadeSearchAux q fuel (binadeMid lo hi) hi
      else binadeSearchAux q fuel lo (binadeMid lo hi - 1)
    else lo

def binadeSearch (q : Rat) : Nat :=
  binadeSearchAux q 12 0 2098

/-- Largest binade exponent `e ∈ [-1075, 1023]` with `2^e ≤ q`, or `-1075`
    when no such exponent exists (`q < 2^-1075`). -/
def binadeIndex (q : Rat) : Int :=
  if decide (pow2 (-1075 : Int) ≤ q) then
    (binadeSearch q : Int) - 1075
  else -1075

/-- Quotient, remainder and denominator of a nonnegative rational's normalised
    representation. -/
def ratFloorParts (q : Rat) : Nat × Nat × Nat :=
  let n := q.num.toNat
  (n / q.den, n % q.den, q.den)

/-- Round a nonnegative rational to a finite binary64 (overflow gives none). -/
def roundAbsBinary64 (q : Rat) : Option Binary64 :=
  if q = 0 then some ⟨false, 0, 0⟩
  else if roundThreshold ≤ q then none
  else
    let e := binadeIndex q
    if -1022 ≤ e then
      let s := q * pow2 (52 - e)
      let p := ratFloorParts s
      let m := roundQuotRem p.1 p.2.1 p.2.2
      if m = 2 ^ 53 then
        if 1023 < e + 1 then none
        else some ⟨false, (e + 1 + 1023).toNat, 0⟩
      else
        some ⟨false, (e + 1023).toNat, m % 2 ^ 52⟩
    else
      let s := q * pow2 1074
      let p := ratFloorParts s
      let m := roundQuotRem p.1 p.2.1 p.2.2
      if m = 0 then some ⟨false, 0, 0⟩
      else if m = 2 ^ 52 then some ⟨false, 1, 0⟩
      else some ⟨false, 0, m⟩

/-- Nearest-even finite binary64 of a rational; `none` on overflow. -/
def roundToBinary64 (q : Rat) : Option Binary64 :=
  let a := absRat q
  match roundAbsBinary64 a with
  | none => none
  | some x => if q < 0 then some ⟨true, x.exp, x.mant⟩ else some x

/-- Specification of JSON number conversion: the complete JSON number grammar
    over the whole input, exact decimal value, nearest-even binary64, overflow
    rejected. Zero mantissas preserve the sign of the literal. -/
def parseF64Spec (input : Bytes) : Option Binary64 :=
  match parseNumber input with
  | none => none
  | some (n, rest) =>
    if rest = [] then
      if n.mantissa = 0 then some ⟨n.neg, 0, 0⟩
      else roundToBinary64 n.exactValue
    else none

end GlTF.Json

namespace GlTF.Json

/-! ### Binade search correctness -/

theorem pow2_ge_one_of_nonneg {e : Int} (h : 0 ≤ e) : 1 ≤ pow2 e := by
  have hd : e = 0 + (e - 0) := by omega
  rw [hd, pow2_add, pow2_zero, Rat.one_mul]
  cases e with
  | ofNat n => exact twoPow_ge_one n
  | negSucc n => omega

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have hb : b = a + (b - a) := by omega
  rw [hb, pow2_add]
  have h1 : 1 ≤ pow2 (b - a) := pow2_ge_one_of_nonneg (by omega)
  have hpos : 0 < pow2 a := pow2_pos a
  have hm := rat_mul_le_mul_right hpos h1
  rw [Rat.one_mul, Rat.mul_comm (pow2 (b - a)) (pow2 a)] at hm
  exact hm

theorem binadeSearchAux_spec (q : Rat) (lo hi fuel : Nat)
    (hle : lo ≤ hi) (hf : hi - lo < 2 ^ fuel)
    (hlo : pow2 ((lo : Int) - 1075) ≤ q) :
    (let k := binadeSearchAux q fuel lo hi;
    lo ≤ k ∧ k ≤ hi ∧ pow2 ((k : Int) - 1075) ≤ q ∧
      ∀ j, k < j → j ≤ hi → ¬ pow2 ((j : Int) - 1075) ≤ q) := by
  induction fuel generalizing lo hi with
  | zero =>
    have hle' : lo = hi := by omega
    simp only [binadeSearchAux]
    subst hle'
    exact ⟨Nat.le_refl _, Nat.le_refl _, hlo, fun j hj1 hj2 => by omega⟩
  | succ fuel ih =>
    by_cases hlt : lo < hi
    · simp only [binadeSearchAux, hlt, ite_true]
      have hmidlo : lo < binadeMid lo hi := by unfold binadeMid; omega
      have hmidhi : binadeMid lo hi ≤ hi := by unfold binadeMid; omega
      have hd1 : hi - binadeMid lo hi ≤ (hi - lo) / 2 := by unfold binadeMid; omega
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hmid : decide (pow2 ((binadeMid lo hi : Int) - 1075) ≤ q) = true
      · simp only [hmid, ite_true]
        have hpm : pow2 ((binadeMid lo hi : Int) - 1075) ≤ q := of_decide_eq_true hmid
        have hf' : hi - binadeMid lo hi < 2 ^ fuel := by omega
        have hres := ih (binadeMid lo hi) hi hmidhi hf' hpm
        dsimp only at hres
        obtain ⟨h1, h2, h3, h4⟩ := hres
        exact ⟨Nat.le_trans (Nat.le_of_lt hmidlo) h1, h2, h3, h4⟩
      · simp only [hmid, Bool.false_eq_true, ite_false]
        have hnot : ¬ pow2 ((binadeMid lo hi : Int) - 1075) ≤ q := by
          intro h; apply hmid; exact decide_eq_true h
        have hf' : (binadeMid lo hi - 1) - lo < 2 ^ fuel := by
          have h1 : (binadeMid lo hi - 1) - lo ≤ (hi - lo) / 2 := by unfold binadeMid; omega
          omega
        have hres := ih lo (binadeMid lo hi - 1) (by omega) hf' hlo
        dsimp only at hres
        obtain ⟨h1, h2, h3, h4⟩ := hres
        have hml : binadeMid lo hi - 1 ≤ hi := by omega
        refine ⟨h1, Nat.le_trans h2 hml, h3, ?_⟩
        intro j hj1 hj2
        by_cases hjm : j ≤ binadeMid lo hi - 1
        · exact h4 j hj1 hjm
        · have hjmid : binadeMid lo hi ≤ j := by omega
          intro hp
          have hcl := pow2_mono (a := (binadeMid lo hi : Int) - 1075) (b := (j : Int) - 1075) (by omega)
          exact hnot (Rat.le_trans hcl hp)
    · have hle' : lo = hi := by omega
      simp only [binadeSearchAux, hlt, ite_false]
      subst hle'
      exact ⟨Nat.le_refl _, Nat.le_refl _, hlo, fun j hj1 hj2 => by omega⟩

theorem binadeSearch_spec (q : Rat)
    (hA : pow2 (-1075 : Int) ≤ q) :
    (let k := binadeSearch q;
      0 ≤ k ∧ k ≤ 2098 ∧ pow2 ((k : Int) - 1075) ≤ q ∧
        ∀ j, k < j → j ≤ 2098 → ¬ pow2 ((j : Int) - 1075) ≤ q) := by
  have hf : 2098 - 0 < 2 ^ 12 := by decide
  have hlo0 : pow2 (((0 : Nat) : Int) - 1075) ≤ q := by simpa using hA
  have := binadeSearchAux_spec q 0 2098 12 (by omega) hf hlo0
  simpa [binadeSearch] using this

theorem twoPow_eq_nat (n : Nat) : twoPow n = ((2 ^ n : Nat) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [twoPow_succ, ih]
    have h2 : (2 : Rat) = ((2 : Nat) : Rat) := rfl
    rw [h2, ← rat_natCast_mul]
    congr 1

theorem pow2_eq_nat (n : Nat) : pow2 (Int.ofNat n) = ((2 ^ n : Nat) : Rat) := by
  change twoPow n = ((2 ^ n : Nat) : Rat)
  exact twoPow_eq_nat n

theorem pow2_one : pow2 (Int.ofNat 1) = 2 := by
  show twoPow 1 = (2 : Rat)
  rw [twoPow_succ, show twoPow 0 = (1 : Rat) from rfl, Rat.one_mul]

theorem rat_natCast_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  have hb : b = a + (b - a) := by omega
  rw [hb, rat_natCast_add]
  have hpos : (0 : Rat) < ((b - a : Nat) : Rat) := rat_natCast_pos (by omega)
  have hthis := (Rat.add_lt_add_left (c := (a : Rat))).mpr hpos
  rw [Rat.add_zero] at hthis
  exact hthis

theorem pow2_lt_succ (e : Int) : pow2 e < pow2 (e + 1) := by
  rw [pow2_add]
  have hp : 0 < pow2 e := pow2_pos e
  have h1 : (1 : Rat) < pow2 1 := by
    have : pow2 (1 : Int) = 2 := pow2_one
    rw [this]; decide
  have hthis := (Rat.mul_lt_mul_right hp).mpr h1
  rw [Rat.one_mul, Rat.mul_comm (pow2 1) (pow2 e)] at hthis
  exact hthis

theorem coeff_cast : (9007199254740991 : Rat) * 2 + 1 = 18014398509481983 := by
  rw [show (9007199254740991 : Rat) = ((9007199254740991:Nat):Rat) from rfl,
      show (2 : Rat) = ((2:Nat):Rat) from rfl,
      ← rat_natCast_mul,
      show (1 : Rat) = ((1:Nat):Rat) from rfl,
      ← rat_natCast_add]
  congr 1

theorem roundThreshold_lt_pow1024 : roundThreshold < pow2 1024 := by
  unfold roundThreshold
  change ((2 ^ 53 - 1 : Nat) : Rat) * twoPow 971 + twoPow 970 < pow2 ((1024 : Nat) : Int)
  have h971 : twoPow 971 = twoPow 970 * 2 := by
    change twoPow (970 + 1) = twoPow 970 * 2
    exact twoPow_succ 970
  have h1024 : pow2 ((1024 : Nat) : Int) = ((2 ^ 54 : Nat) : Rat) * twoPow 970 := by
    have h : ((1024 : Nat) : Int) = (970 : Int) + 54 := by decide
    rw [h, pow2_add]
    change twoPow 970 * pow2 (Int.ofNat 54) = ((2 ^ 54 : Nat) : Rat) * twoPow 970
    rw [pow2_eq_nat 54, Rat.mul_comm]
  rw [h971, h1024]
  rw [show ((2 ^ 53 - 1 : Nat) : Rat) = 9007199254740991 by decide]
  have hfactor : (9007199254740991 : Rat) * 2 * twoPow 970 + twoPow 970 =
      ((9007199254740991 : Rat) * 2 + 1) * twoPow 970 := by
    rw [Rat.add_mul, Rat.one_mul]
  have hc : ((2 ^ 54 - 1 : Nat) : Rat) = 18014398509481983 := by decide
  have hL : (9007199254740991 : Rat) * (twoPow 970 * 2) + twoPow 970 =
      ((2 ^ 54 - 1 : Nat) : Rat) * twoPow 970 := by
    calc (9007199254740991 : Rat) * (twoPow 970 * 2) + twoPow 970
        = (9007199254740991 : Rat) * 2 * twoPow 970 + twoPow 970 := by
          rw [Rat.mul_comm (twoPow 970) 2, ← Rat.mul_assoc]
      _ = ((9007199254740991 : Rat) * 2 + 1) * twoPow 970 := hfactor
      _ = 18014398509481983 * twoPow 970 := by rw [coeff_cast]
      _ = ((2 ^ 54 - 1 : Nat) : Rat) * twoPow 970 := by rw [hc]
  rw [hL]
  have h970 : 0 < twoPow 970 := twoPow_pos 970
  exact (Rat.mul_lt_mul_right h970).mpr
    (rat_natCast_lt (a := 2 ^ 54 - 1) (b := 2 ^ 54) (by decide))

end GlTF.Json

namespace GlTF.Json


theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)) ?_
  intro heq
  have hcb : c < b := by rw [← heq]; exact h1
  exact not_lt_of_lt_rat h2 hcb

theorem rat_le_lt_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans h1 (Rat.le_of_lt h2)) ?_
  intro heq
  have hcb : c ≤ b := by rw [← heq]; exact h1
  exact (Rat.not_lt.mpr hcb) h2

theorem rat_lt_le_trans {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt h1) h2) ?_
  intro heq
  have hba : b ≤ a := by rw [heq]; exact h2
  exact (Rat.not_lt.mpr hba) h1

theorem binadeIndex_range (q : Rat) :
    -1075 ≤ binadeIndex q ∧ binadeIndex q ≤ 1023 := by
  by_cases hA : pow2 (-1075 : Int) ≤ q
  · have hs := binadeSearch_spec q hA
    obtain ⟨h1, h2, h3, h4⟩ := hs
    constructor <;> simp [binadeIndex, hA] <;> omega
  · simp [binadeIndex, hA]

theorem binadeIndex_lower {q : Rat} (hA : pow2 (-1075 : Int) ≤ q) :
    pow2 (binadeIndex q) ≤ q := by
  have hs := binadeSearch_spec q hA
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [binadeIndex, hA, decide_true, ite_true]
  exact h3

theorem binadeIndex_upper {q : Rat} (hlt : q < roundThreshold) :
    q < pow2 (binadeIndex q + 1) := by
  have hqt := rat_lt_trans hlt roundThreshold_lt_pow1024
  by_cases hA : pow2 (-1075 : Int) ≤ q
  · have hs := binadeSearch_spec q hA
    obtain ⟨h1, h2, h3, h4⟩ := hs
    simp only [binadeIndex, hA, decide_true, ite_true]
    by_cases hk : binadeSearch q < 2098
    · have hnot := h4 (binadeSearch q + 1) (by omega) (by omega)
      have heq : (((binadeSearch q : Nat) : Int) - 1075 + 1) =
          (((binadeSearch q + 1 : Nat) : Int) - 1075) := by omega
      rw [heq]
      exact Rat.not_le.mp hnot
    · have hkeq : binadeSearch q = 2098 := by omega
      have heq : (((binadeSearch q : Nat) : Int) - 1075 + 1) = ((1024 : Nat) : Int) := by omega
      rw [heq]
      exact hqt
  · have hlt' : q < pow2 (-1075 : Int) := Rat.not_le.mp hA
    have hsucc := pow2_lt_succ (-1075 : Int)
    have heq : (-1075 : Int) + 1 = -1074 := by decide
    rw [heq] at hsucc
    simp only [binadeIndex, hA, decide_false, Bool.false_eq_true, ite_false]
    rw [show (-1075 : Int) + 1 = -1074 by decide]
    exact rat_lt_trans hlt' hsucc

theorem binadeIndex_ge_neg1022 {q : Rat} (hq : 0 < q) (hlt : q < roundThreshold) :
    -1022 ≤ binadeIndex q ↔ pow2 (-1022 : Int) ≤ q := by
  constructor
  · intro hge
    have hA : pow2 (-1075 : Int) ≤ q := by
      by_cases hA : pow2 (-1075 : Int) ≤ q
      · exact hA
      · simp only [binadeIndex, hA, decide_false, Bool.false_eq_true, ite_false] at hge
        omega
    have hlow := binadeIndex_lower hA
    exact Rat.le_trans (pow2_mono hge) hlow
  · intro hq1022
    have hA : pow2 (-1075 : Int) ≤ q := by
      refine Rat.le_trans ?_ hq1022
      exact pow2_mono (by decide : (-1075 : Int) ≤ -1022)
    by_cases hge : -1022 ≤ binadeIndex q
    · exact hge
    · exfalso
      have hs := binadeSearch_spec q hA
      obtain ⟨h1, h2, h3, h4⟩ := hs
      simp only [binadeIndex, hA, decide_true, ite_true] at hge
      have hklt : binadeSearch q < 53 := by omega
      have hnot := h4 (binadeSearch q + 1) (by omega) (by omega)
      have hle : ((binadeSearch q + 1 : Nat) : Int) - 1075 ≤ -1022 := by omega
      have hmono := pow2_mono hle
      have hle2 := Rat.le_trans hmono hq1022
      exact hnot hle2


end GlTF.Json

namespace GlTF.Json



theorem nat_div_mod_rat (N D : Nat) (hD : D ≠ 0) :
    ((N : Rat) / (D : Rat)) = ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) / (D : Rat) := by
  have hDz : (D : Rat) ≠ 0 := rat_natCast_ne_zero hD
  have hr : (N % D : Nat) ≤ N := Nat.mod_le N D
  have hDM : (N / D) * D = N - N % D := by
    have := Nat.div_add_mod N D
    have hc : D * (N / D) = (N / D) * D := Nat.mul_comm _ _
    omega
  have hmul : (((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) / (D : Rat)) * (D : Rat) = (N : Rat) := by
    rw [Rat.add_mul, Rat.div_mul_cancel hDz]
    rw [← rat_natCast_mul, hDM]
    rw [← rat_natCast_add]
    congr 1
    omega
  have hN : ((N : Rat) / (D : Rat)) * (D : Rat) = (N : Rat) := Rat.div_mul_cancel hDz
  have hEq : ((N : Rat) / (D : Rat)) * (D : Rat) =
      (((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) / (D : Rat)) * (D : Rat) := by
    rw [hN, hmul]
  have hcancel : ∀ a b : Rat, a * (D : Rat) = b * (D : Rat) → a = b := by
    intro a b h
    have h' := congrArg (fun z => z * (D : Rat)⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hDz, Rat.mul_one, Rat.mul_one] at h'
    exact h'
  exact hcancel _ _ hEq

theorem rat_floor_decomp {q : Rat} (hq : 0 ≤ q) :
    q = (((Nat.div q.num.toNat q.den : Nat) : Rat) +
          ((Nat.mod q.num.toNat q.den : Nat) : Rat) / (q.den : Rat)) ∧
    Nat.mod q.num.toNat q.den < q.den := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hN : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg hnum
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div]
    exact (Rat.mkRat_self q).symm
  have hc : (q.num : Rat) = ((q.num.toNat : Nat) : Rat) :=
    congrArg (fun z : Int => (z : Rat)) hN.symm
  have hqeq : q = ((q.num.toNat : Nat) : Rat) / (q.den : Rat) := by
    calc q = (q.num : Rat) / (q.den : Rat) := h1
      _ = (((q.num.toNat : Nat) : Rat)) / (q.den : Rat) := by rw [hc]
  constructor
  · calc q = ((q.num.toNat : Nat) : Rat) / (q.den : Rat) := hqeq
      _ = ((Nat.div q.num.toNat q.den : Nat) : Rat) +
            ((Nat.mod q.num.toNat q.den : Nat) : Rat) / (q.den : Rat) :=
        nat_div_mod_rat q.num.toNat q.den q.den_nz
  · exact Nat.mod_lt _ (Nat.pos_of_ne_zero q.den_nz)


end GlTF.Json

namespace GlTF.Json


theorem rat_natCast_lt_iff {a b : Nat} : a < b ↔ (a : Rat) < (b : Rat) := by
  constructor
  · exact rat_natCast_lt
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hba : b ≤ a := by omega
      exact (Rat.not_lt.mpr (rat_natCast_le hba)) h

theorem rat_mul_cancel_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h' := congrArg (fun z => z * c⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hc, Rat.mul_one, Rat.mul_one] at h'
  exact h'

theorem rat_div_ne_zero {a d : Rat} (ha : a ≠ 0) (hd : d ≠ 0) : a / d ≠ 0 := by
  show a * d⁻¹ ≠ 0
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hd (by
      have hh := congrArg (fun z => d * z) h2
      rw [Rat.mul_inv_cancel d hd, Rat.mul_zero] at hh
      exact absurd hh (by decide))


end GlTF.Json

namespace GlTF.Json


theorem pow2_mul_neg (e : Int) : pow2 e * pow2 (-e) = 1 := by
  rw [← pow2_add, show e + -e = 0 by omega, pow2_zero]

theorem absDiff_min_mem {Q N r D : Nat} (hr : r < D)
    (h : absDiff (N * D) (Q * D + r) = min r (D - r)) :
    N = Q ∨ N = Q + 1 := by
  have hmin : min r (D - r) ≤ D - r := Nat.min_le_right _ _
  have hminr : min r (D - r) ≤ r := Nat.min_le_left _ _
  by_cases hNQ : N ≤ Q
  · left
    by_cases hEq : N = Q
    · exact hEq
    · exfalso
      have hlt : N < Q := by omega
      have hD : N * D + D ≤ Q * D := by
        have h1 : N + 1 ≤ Q := by omega
        calc N * D + D = (N + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ Q * D := Nat.mul_le_mul_right D h1
      have hle : N * D ≤ Q * D + r := by omega
      have habs : absDiff (N * D) (Q * D + r) = (Q * D + r) - N * D := by
        unfold absDiff; rw [if_pos hle]
      rw [habs] at h
      omega
  · right
    have hge : Q + 1 ≤ N := by omega
    by_cases hEq : N = Q + 1
    · exact hEq
    · exfalso
      have h2 : Q + 2 ≤ N := by omega
      have hgt : Q * D + r < N * D := by
        have h1 : (Q + 1) * D ≤ N * D := Nat.mul_le_mul_right D hge
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have habs : absDiff (N * D) (Q * D + r) = N * D - (Q * D + r) := by
        unfold absDiff
        split
        · rename_i hle; omega
        · rfl
      rw [habs] at h
      have hD : (Q + 2) * D ≤ N * D := Nat.mul_le_mul_right D h2
      have hD' : (Q + 2) * D = Q * D + 2 * D := by rw [Nat.add_mul]
      omega


end GlTF.Json

namespace GlTF.Json


theorem pow2_natCast_eq (n : Nat) : pow2 ((n : Nat) : Int) = ((2 ^ n : Nat) : Rat) := by
  change twoPow n = ((2 ^ n : Nat) : Rat)
  exact twoPow_eq_nat n

theorem finite_nonneg_scaled_1074 (y : Binary64) (hfin : y.Finite) (hsign : y.sign = false) :
    ∃ N : Nat, y.toRat = (N : Rat) * pow2 (-1074) := by
  cases y with
  | mk sign E m =>
    cases sign with
    | false =>
      obtain ⟨hE, hm⟩ := hfin
      by_cases hE0 : E = 0
      · subst hE0
        exact ⟨m, subnormal_toRat m⟩
      · have hE1 : 1 ≤ E := by omega
        refine ⟨(2 ^ 52 + m) * 2 ^ (E - 1), ?_⟩
        rw [normal_toRat E m hE1]
        have hadd : (((E - 1 : Nat) : Int) + (-1074 : Int)) = (E : Int) - 1075 := by omega
        have hp : pow2 ((E : Int) - 1075) =
            pow2 (((E - 1 : Nat) : Int)) * pow2 (-1074) := by
          rw [← pow2_add, hadd]
        rw [hp, pow2_natCast_eq (E - 1), ← Rat.mul_assoc, ← rat_natCast_mul]
    | true =>
      simp at hsign


end GlTF.Json

namespace GlTF.Json


def subnormalResult (m : Nat) : Binary64 :=
  if m = 0 then ⟨false, 0, 0⟩
  else if m = 2 ^ 52 then ⟨false, 1, 0⟩
  else ⟨false, 0, m⟩

theorem subnormalResult_finite {m : Nat} (hm : m ≤ 2 ^ 52) :
    (subnormalResult m).Finite := by
  unfold subnormalResult
  by_cases h0 : m = 0
  · rw [if_pos h0]; exact ⟨by decide, by decide⟩
  · rw [if_neg h0]
    by_cases h52 : m = 2 ^ 52
    · rw [if_pos h52]; exact ⟨by decide, by decide⟩
    · rw [if_neg h52]
      have hm' : m < 2 ^ 52 := by omega
      change 0 < 2047 ∧ m < 2 ^ 52
      exact ⟨by decide, hm'⟩

theorem subnormalResult_toRat {m : Nat} (hm : m ≤ 2 ^ 52) :
    (subnormalResult m).toRat = (m : Rat) * pow2 (-1074) := by
  unfold subnormalResult
  by_cases h0 : m = 0
  · rw [if_pos h0, h0]
    rw [zero_toRat]
    change (0 : Rat) = (0 : Rat) * pow2 (-1074)
    rw [Rat.zero_mul]
  · rw [if_neg h0]
    by_cases h52 : m = 2 ^ 52
    · rw [if_pos h52]
      rw [normal_toRat 1 0 (by decide)]
      simp only [Nat.add_zero]
      have hadd : (((1 : Nat) : Int) - 1075) = -1074 := by decide
      rw [hadd, h52]
    · rw [if_neg h52]
      exact subnormal_toRat m

theorem subnormalResult_mant_even {m : Nat} (he : m % 2 = 0) :
    (subnormalResult m).mant % 2 = 0 := by
  unfold subnormalResult
  by_cases h0 : m = 0
  · rw [if_pos h0]; rfl
  · rw [if_neg h0]
    by_cases h52 : m = 2 ^ 52
    · rw [if_pos h52]; rfl
    · rw [if_neg h52]; exact he


end GlTF.Json

namespace GlTF.Json


theorem subnormal_tie_aux {Q r D m N : Nat} (hr : r < D)
    (hm : m = roundQuotRem Q r D)
    (hEq : absDiff (N * D) (Q * D + r) = absDiff (m * D) (Q * D + r)) :
    N = m ∨ m % 2 = 0 := by
  have hmin : absDiff (m * D) (Q * D + r) = min r (D - r) := by
    rw [hm]
    exact roundQuotRem_dist Q r D (Nat.le_of_lt hr)
  have hminN : absDiff (N * D) (Q * D + r) = min r (D - r) := by
    rw [hEq]; exact hmin
  have hmemN := absDiff_min_mem hr hminN
  have hmemM : m = Q ∨ m = Q + 1 := by
    have h1 := roundQuotRem_ge Q r D
    have h2 := roundQuotRem_le Q r D
    rw [← hm] at h1 h2
    omega
  by_cases hNm : N = m
  · left; exact hNm
  · right
    have h2r : 2 * r = D := by
      rcases hmemN with hNQ | hNQ1 <;> rcases hmemM with hMQ | hMQ1
      · rw [hNQ, hMQ] at hEq; omega
      · rw [hNQ, hMQ1] at hEq
        rw [absDiff_q] at hEq
        rw [absDiff_q1 _ _ _ (Nat.le_of_lt hr)] at hEq
        omega
      · rw [hNQ1, hMQ] at hEq
        rw [absDiff_q1 _ _ _ (Nat.le_of_lt hr)] at hEq
        rw [absDiff_q] at hEq
        omega
      · rw [hNQ1, hMQ1] at hEq; omega
    rw [hm]
    exact roundQuotRem_even_of_tie Q r D h2r


end GlTF.Json

namespace GlTF.Json


theorem normal_grid_nearest_gen
    (E Q r den : Nat) (hE : 1 ≤ E) (hden : den ≠ 0) (hr : r < den) :
    ∀ m, m < 2 ^ 52 →
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * pow2 ((E : Int) - 1075) -
        (((2 ^ 52 + m : Nat) : Rat) * pow2 ((E : Int) - 1075))) ≥
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * pow2 ((E : Int) - 1075) -
        (((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) * pow2 ((E : Int) - 1075))) := by
  intro m hm
  let P := pow2 ((E : Int) - 1075)
  have hP : 0 < P := pow2_pos _
  have hdenpos : (0 : Rat) < (den : Rat) := rat_natCast_pos hden
  have hPden : 0 < P / (den : Rat) := by
    show 0 < P * (den : Rat)⁻¹
    exact Rat.mul_pos hP (Rat.inv_pos.mpr hdenpos)
  have htr : ∀ x : Nat,
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
        (((2 ^ 52 + x : Nat) : Rat) * P)) =
      ((absDiff ((2 ^ 52 + x) * den) ((2 ^ 52 + Q) * den + r) : Nat) : Rat) * (P / (den : Rat)) :=
    fun x => dist_transport (2 ^ 52 + Q) (2 ^ 52 + x) r den P hP hden
  have hdm : absDiff ((2 ^ 52 + m) * den) ((2 ^ 52 + Q) * den + r) =
      absDiff (m * den) (Q * den + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  have hdR : absDiff ((2 ^ 52 + roundQuotRem Q r den) * den) ((2 ^ 52 + Q) * den + r) =
      absDiff (roundQuotRem Q r den * den) (Q * den + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  have hmin := roundQuotRem_global_min Q r den (Nat.le_of_lt hr) m
  have hcast := rat_natCast_le hmin
  have hmul := rat_mul_le_mul_right hPden hcast
  change absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
      (((2 ^ 52 + m : Nat) : Rat) * P)) ≥
    absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) * P -
      (((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) * P))
  rw [htr m, htr (roundQuotRem Q r den), hdR, hdm]
  exact hmul


end GlTF.Json

namespace GlTF.Json


def halfP : Rat := pow2 (-1 : Int)

theorem halfP_pos : 0 < halfP := pow2_pos _
theorem halfP_mul_two : halfP * 2 = 1 := by
  unfold halfP
  have h1 : (2 : Rat) = pow2 (Int.ofNat 1) := pow2_one.symm
  rw [h1]
  have hadd : (-1 : Int) + Int.ofNat 1 = 0 := by decide
  rw [← pow2_add, hadd, pow2_zero]
theorem two_mul_halfP : (2 : Rat) * halfP = 1 := by rw [Rat.mul_comm]; exact halfP_mul_two
theorem halfP_eq : halfP = 1 / 2 := by
  have h := congrArg (fun z => z * (2 : Rat)⁻¹) halfP_mul_two
  rw [show halfP * 2 * (2 : Rat)⁻¹ = halfP by
          rw [Rat.mul_assoc, Rat.mul_inv_cancel (2:Rat) (by decide), Rat.mul_one]] at h
  rw [Rat.one_mul] at h
  rw [Rat.div_def, Rat.one_mul]
  exact h
theorem two52_half : ((2 ^ 52 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) * halfP := by
  have h53 : (2 ^ 53 : Nat) = 2 ^ 52 * 2 := by decide
  rw [h53, rat_natCast_mul]
  change ((2 ^ 52 : Nat) : Rat) =
    (((2 ^ 52 : Nat) : Rat) * ((2 : Nat) : Rat)) * halfP
  rw [show ((2 : Nat) : Rat) = (2 : Rat) from rfl, Rat.mul_assoc, two_mul_halfP, Rat.mul_one]

theorem finite_nonneg_below_max (y : Binary64) (hfin : y.Finite) (hsign : y.sign = false)
    {E : Nat} (hE : 1 ≤ E) (hlt : y.exp < E) :
    y.toRat * pow2 ((1075 : Int) - (E : Int)) ≤
      ((2 ^ 53 - 1 : Nat) : Rat) * halfP := by
  unfold Binary64.Finite at hfin
  cases y with | mk sign Ey my =>
    change Ey < 2047 ∧ my < 2 ^ 52 at hfin
    change Ey < E at hlt
    cases sign with
    | false =>
      obtain ⟨hEy, hm⟩ := hfin
      by_cases hEy0 : Ey = 0
      · subst hEy0
        have hto : (⟨false, 0, my⟩ : Binary64).toRat = (my : Rat) * pow2 (-1074) := subnormal_toRat my
        rw [hto]
        have hprod : pow2 (-1074 : Int) * pow2 ((1075 : Int) - (E : Int)) =
            pow2 ((1 : Int) - (E : Int)) := by
          rw [← pow2_add]; congr 1; omega
        rw [Rat.mul_assoc, hprod]
        have hexp : (1 : Int) - (E : Int) ≤ 0 := by omega
        have hpowle : pow2 ((1 : Int) - (E : Int)) ≤ 1 := by
          have := pow2_mono hexp
          simpa [pow2_zero] using this
        have hmypos : 0 ≤ (my : Rat) := rat_natCast_nonneg my
        have hmul := Rat.mul_le_mul_of_nonneg_left hpowle hmypos
        rw [Rat.mul_one] at hmul
        have hmy : (my : Rat) ≤ ((2 ^ 52 - 1 : Nat) : Rat) :=
          rat_natCast_le (by omega)
        have hbound : ((2 ^ 52 - 1 : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) * halfP := by
          -- prove via multiply by 2
          apply rat_div_le_of_mul_le (by decide : (0:Rat) < 2)
          -- goal (2^52-1)*2 ≤ ((2^53-1)*half)*2
          rw [Rat.mul_assoc]
          rw [show halfP * 2 = 1 from halfP_mul_two, Rat.mul_one]
          -- now (2^52-1)*2 ≤ 2^53-1
          rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← rat_natCast_mul]
          exact rat_natCast_le (by decide)
        exact Rat.le_trans (Rat.le_trans hmul hmy) hbound
      · have hEy1 : 1 ≤ Ey := by omega
        have hto : (⟨false, Ey, my⟩ : Binary64).toRat =
            ((2 ^ 52 + my : Nat) : Rat) * pow2 ((Ey : Int) - 1075) := normal_toRat Ey my hEy1
        rw [hto]
        have hPprod : pow2 ((Ey : Int) - 1075) * pow2 ((1075 : Int) - (E : Int)) =
            pow2 ((Ey : Int) - (E : Int)) := by
          rw [← pow2_add]; congr 1; omega
        rw [Rat.mul_assoc, hPprod]
        have hexp_le : (Ey : Int) - (E : Int) ≤ -1 := by omega
        have hpowle : pow2 ((Ey : Int) - (E : Int)) ≤ halfP := pow2_mono hexp_le
        have hbasepos : 0 ≤ ((2 ^ 52 + my : Nat) : Rat) := rat_natCast_nonneg _
        have hmul := Rat.mul_le_mul_of_nonneg_left hpowle hbasepos
        have hmul2 : ((2 ^ 52 + my : Nat) : Rat) * halfP ≤
            ((2 ^ 53 - 1 : Nat) : Rat) * halfP :=
          rat_mul_le_mul_right halfP_pos (rat_natCast_le (by omega))
        exact Rat.le_trans hmul hmul2
    | true => simp at hsign

theorem finite_nonneg_above_min (y : Binary64) (hfin : y.Finite) (hsign : y.sign = false)
    {E : Nat} (hE : 1 ≤ E) (hgt : E < y.exp) :
    ((2 ^ 53 : Nat) : Rat) ≤ y.toRat * pow2 ((1075 : Int) - (E : Int)) := by
  unfold Binary64.Finite at hfin
  cases y with | mk sign Ey my =>
    change Ey < 2047 ∧ my < 2 ^ 52 at hfin
    change E < Ey at hgt
    cases sign with
    | false =>
      obtain ⟨hEy, hm⟩ := hfin
      have hEy1 : 1 ≤ Ey := by omega
      have hto : (⟨false, Ey, my⟩ : Binary64).toRat =
          ((2 ^ 52 + my : Nat) : Rat) * pow2 ((Ey : Int) - 1075) := normal_toRat Ey my hEy1
      rw [hto]
      have hPprod : pow2 ((Ey : Int) - 1075) * pow2 ((1075 : Int) - (E : Int)) =
          pow2 ((Ey : Int) - (E : Int)) := by
        rw [← pow2_add]; congr 1; omega
      rw [Rat.mul_assoc, hPprod]
      have hexp_ge : (1 : Int) ≤ (Ey : Int) - (E : Int) := by omega
      have hpowge : (2 : Rat) ≤ pow2 ((Ey : Int) - (E : Int)) := by
        have hmono := pow2_mono hexp_ge
        have h2 : pow2 (1 : Int) = 2 := pow2_one
        rwa [h2] at hmono
      have hbase : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + my : Nat) : Rat) :=
        rat_natCast_le (by omega)
      have hbasepos : 0 ≤ ((2 ^ 52 + my : Nat) : Rat) := rat_natCast_nonneg _
      have hmul := Rat.mul_le_mul_of_nonneg_left hpowge hbasepos
      have h1 : ((2 ^ 53 : Nat) : Rat) ≤ ((2 ^ 52 + my : Nat) : Rat) * 2 := by
        rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← rat_natCast_mul]
        exact rat_natCast_le (by omega)
      exact Rat.le_trans h1 hmul
    | true => simp at hsign


end GlTF.Json

namespace GlTF.Json


theorem half_two52_decomp :
    ((2 ^ 52 : Nat) : Rat) = ((2 ^ 53 - 1 : Nat) : Rat) * halfP + halfP := by
  have h : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 53 - 1 : Nat) : Rat) + 1 := by
    rw [show (2 ^ 53 : Nat) = (2 ^ 53 - 1) + 1 by decide, rat_natCast_add]
    rfl
  have hmul := congrArg (fun z => z * halfP) h
  rw [two52_half]
  rw [Rat.add_mul] at hmul
  rw [hmul]
  have h1 : (1 : Rat) * halfP = halfP := Rat.one_mul _
  rw [h1]

theorem rat_div_nonneg {a b : Nat} (hb : b ≠ 0) : 0 ≤ (a : Rat) / (b : Rat) := by
  have hden : 0 < (b : Rat) := rat_natCast_pos hb
  have hinv : 0 ≤ ((b : Rat)⁻¹) := Rat.le_of_lt (Rat.inv_pos.mpr hden)
  exact Rat.mul_nonneg (rat_natCast_nonneg a) hinv

theorem rat_div_lt_one {a b : Nat} (hb : b ≠ 0) (h : a < b) :
    (a : Rat) / (b : Rat) < 1 := by
  have hden : 0 < (b : Rat) := rat_natCast_pos hb
  rw [Rat.div_lt_iff hden]
  rw [Rat.one_mul]
  exact rat_natCast_lt_iff.mp h

theorem rat_add_nonneg_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · refine Rat.le_antisymm ?_ ha
    have h := (Rat.add_le_add_left (c := a)).mpr hb
    rw [Rat.add_zero] at h
    rwa [hsum] at h
  · refine Rat.le_antisymm ?_ hb
    have h := (Rat.add_le_add_left (c := b)).mpr ha
    rw [Rat.add_zero, Rat.add_comm] at h
    rwa [hsum] at h

theorem roundQuotRem_zero_zero {den : Nat} (hden : den ≠ 0) :
    roundQuotRem 0 0 den = 0 := by
  unfold roundQuotRem
  have hpos : 0 < den := Nat.pos_of_ne_zero hden
  rw [if_pos (by omega : 2 * 0 < den)]

theorem normal_below_far {Q r den : Nat} (hden : den ≠ 0) (hr : r < den)
    {t : Rat} (ht : t ≤ ((2 ^ 53 - 1 : Nat) : Rat) * halfP) :
    absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) - t) >
    absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) -
      ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat)) := by
  let U : Rat := (Q : Rat) + (r : Rat) / (den : Rat)
  let S : Rat := ((2 ^ 52 : Nat) : Rat) + U
  let m : Nat := roundQuotRem Q r den
  have hS_eq : (((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) = S := by
    show ((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat) =
      ((2 ^ 52 : Nat) : Rat) + ((Q : Rat) + (r : Rat) / (den : Rat))
    rw [rat_natCast_add, Rat.add_assoc]
  have hX_eq : ((2 ^ 52 + m : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) + (m : Rat) := by
    rw [rat_natCast_add]
  have hfrac_lt1 : (r : Rat) / (den : Rat) < 1 := rat_div_lt_one hden hr
  have hfrac_nonneg : 0 ≤ (r : Rat) / (den : Rat) := rat_div_nonneg hden
  have hQ_nonneg : 0 ≤ (Q : Rat) := rat_natCast_nonneg Q
  have hU_nonneg : 0 ≤ U := by
    show 0 ≤ (Q : Rat) + (r : Rat) / (den : Rat)
    exact Rat.add_nonneg hQ_nonneg hfrac_nonneg
  have hHalf_pos : 0 < halfP := halfP_pos
  -- generic additive cancellation helpers
  have rat_sub_add_cancel : ∀ a b c : Rat, (a + b) - (a + c) = b - c := by
    intro a b c
    refine Rat.add_right_cancel (a + c) ?_
    rw [Rat.sub_add_cancel]
    calc a + b = b + a := Rat.add_comm a b
      _ = ((b - c) + c) + a := by rw [Rat.sub_add_cancel]
      _ = (b - c) + (c + a) := Rat.add_assoc _ _ _
      _ = (b - c) + (a + c) := by rw [Rat.add_comm c a]
  -- S - t ≥ U + halfP
  have hSB : S - ((2 ^ 53 - 1 : Nat) : Rat) * halfP = U + halfP := by
    have hA : S = ((2 ^ 53 - 1 : Nat) : Rat) * halfP + halfP + U := by
      show (((2 ^ 52 : Nat) : Rat) + U) = ((2 ^ 53 - 1 : Nat) : Rat) * halfP + halfP + U
      rw [half_two52_decomp]
    refine Rat.add_right_cancel (((2 ^ 53 - 1 : Nat) : Rat) * halfP) ?_
    rw [Rat.sub_add_cancel, hA]
    simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  have hS_sub_t_ge : S - t ≥ U + halfP := by
    have hneg := Rat.neg_le_neg ht
    have h := (Rat.add_le_add_left (c := S)).mpr hneg
    rw [Rat.sub_eq_add_neg] at hSB
    rw [hSB] at h
    show U + halfP ≤ S - t
    rw [Rat.sub_eq_add_neg]
    exact h
  have hpos : 0 < S - t := by
    have hge : halfP ≤ S - t := by
      have h1 := (Rat.add_le_add_left (c := halfP)).mpr hU_nonneg
      rw [Rat.add_zero, Rat.add_comm] at h1
      exact Rat.le_trans h1 hS_sub_t_ge
    exact rat_lt_le_trans hHalf_pos hge
  have habs_st : absRat (S - t) = S - t := absRat_of_nonneg (Rat.le_of_lt hpos)
  have hSX : S - (((2 ^ 52 + m : Nat) : Rat)) = U - (m : Rat) := by
    rw [hX_eq]
    show (((2 ^ 52 : Nat) : Rat) + U) - (((2 ^ 52 : Nat) : Rat) + (m : Rat)) = U - (m : Rat)
    exact rat_sub_add_cancel _ _ _
  have hdistX_le : absRat (S - ((2 ^ 52 + m : Nat) : Rat)) ≤ halfP := by
    rw [hSX]
    have herr := roundQuotRem_error_le_half Q r den hden (Nat.le_of_lt hr)
    change absRat (U - (m : Rat)) ≤ (1 : Rat) / 2 at herr
    rw [halfP_eq]
    exact herr
  have hdistX_strict : absRat (S - ((2 ^ 52 + m : Nat) : Rat)) < U + halfP := by
    by_cases hU0 : U = 0
    · have hUdecomp : (Q : Rat) = 0 ∧ (r : Rat) / (den : Rat) = 0 := by
        have hsum : (Q : Rat) + (r : Rat) / (den : Rat) = 0 := hU0
        exact rat_add_nonneg_eq_zero hQ_nonneg hfrac_nonneg hsum
      have hQ0 : Q = 0 := by
        have hc : (Q : Rat) = ((0 : Nat) : Rat) := by
          rw [hUdecomp.1]; rfl
        exact rat_natCast_inj hc
      have hr0 : r = 0 := by
        have hfrac0 : (r : Rat) / (den : Rat) = 0 := hUdecomp.2
        have hmul := congrArg (fun z => z * (den : Rat)) hfrac0
        rw [Rat.div_mul_cancel (rat_natCast_ne_zero hden), Rat.zero_mul] at hmul
        have hc : (r : Rat) = ((0 : Nat) : Rat) := hmul
        exact rat_natCast_inj hc
      have hm0 : m = 0 := by
        show roundQuotRem Q r den = 0
        rw [hQ0, hr0]
        exact roundQuotRem_zero_zero hden
      have hSX0 : S - ((2 ^ 52 + m : Nat) : Rat) = 0 := by
        rw [hSX, hU0, hm0]
        show (0 : Rat) - ((0 : Nat) : Rat) = 0
        rw [show ((0 : Nat) : Rat) = (0 : Rat) from rfl, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
      rw [hSX0, absRat_zero, hU0, Rat.zero_add]
      exact hHalf_pos
    · have hUpos : 0 < U := Rat.lt_of_le_of_ne hU_nonneg (fun (h : (0 : Rat) = U) => hU0 h.symm)
      have h := (Rat.add_lt_add_right (a := (0 : Rat)) (b := U) (c := halfP)).mpr hUpos
      rw [Rat.zero_add] at h
      exact rat_le_lt_trans hdistX_le h
  have hSx_eq : (((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) -
      ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) = S - ((2 ^ 52 + m : Nat) : Rat) := by
    rw [hS_eq]
  have hSt_eq : (((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) - t = S - t := by
    rw [hS_eq]
  rw [hSt_eq, hSx_eq, habs_st]
  exact rat_lt_le_trans hdistX_strict hS_sub_t_ge


end GlTF.Json

namespace GlTF.Json


theorem rat_sub_add_cancel (a b c : Rat) : (a + b) - (a + c) = b - c := by
  refine Rat.add_right_cancel (a + c) ?_
  rw [Rat.sub_add_cancel]
  calc a + b = b + a := Rat.add_comm a b
    _ = ((b - c) + c) + a := by rw [Rat.sub_add_cancel]
    _ = (b - c) + (c + a) := Rat.add_assoc _ _ _
    _ = (b - c) + (a + c) := by rw [Rat.add_comm c a]

theorem rat_sub_lt_sub_right {a b c : Rat} (h : a < b) : a - c < b - c := by
  have h' := (Rat.add_lt_add_right (a := a) (b := b) (c := -c)).mpr h
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact h'

theorem rat_two_mul_div (r den : Nat) :
    ((2 * r : Nat) : Rat) / (den : Rat) = 2 * ((r : Rat) / (den : Rat)) := by
  have hmul : ((2 * r : Nat) : Rat) = (2 : Rat) * (r : Rat) := by
    rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, rat_natCast_mul]
  rw [hmul]
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

theorem rat_lt_sub_of_two_mul_lt {a b : Rat} (h : a + a < b) : a < b - a := by
  have h' : a + a < (b - a) + a := by
    rw [Rat.sub_add_cancel]
    exact h
  exact (Rat.add_lt_add_right (a := a) (b := b - a) (c := a)).mp h'

theorem normal_slack_eq {Q : Nat} (hQ : Q ≤ 2 ^ 52) (frac : Rat) :
    ((2 ^ 53 : Nat) : Rat) - (((2 ^ 52 : Nat) : Rat) + (Q : Rat) + frac) =
    ((2 ^ 52 - Q : Nat) : Rat) - frac := by
  let A : Rat := ((2 ^ 52 : Nat) : Rat)
  let Qc : Rat := (Q : Rat)
  let R : Rat := ((2 ^ 52 - Q : Nat) : Rat)
  have hAnat : (2 ^ 52 : Nat) = (2 ^ 52 - Q) + Q := by omega
  have hA : A = R + Qc := by
    show ((2 ^ 52 : Nat) : Rat) = ((2 ^ 52 - Q : Nat) : Rat) + (Q : Rat)
    calc ((2 ^ 52 : Nat) : Rat) = (((2 ^ 52 - Q) + Q : Nat) : Rat) :=
          congrArg (fun n : Nat => (n : Rat)) hAnat
      _ = ((2 ^ 52 - Q : Nat) : Rat) + (Q : Rat) := rat_natCast_add _ _
  have h53nat : (2 ^ 53 : Nat) = 2 ^ 52 + 2 ^ 52 := by decide
  have h53 : ((2 ^ 53 : Nat) : Rat) = A + A := by
    have hc := congrArg (fun n : Nat => (n : Rat)) h53nat
    rw [rat_natCast_add] at hc
    exact hc
  have hD : ((2 ^ 53 : Nat) : Rat) = (A + Qc) + R := by
    calc ((2 ^ 53 : Nat) : Rat) = A + A := h53
      _ = A + (R + Qc) := by rw [hA]
      _ = (A + Qc) + R := by
        rw [Rat.add_comm R Qc, Rat.add_assoc A Qc R]
  show ((2 ^ 53 : Nat) : Rat) - (A + Qc + frac) = R - frac
  rw [hD]
  exact rat_sub_add_cancel (A + Qc) R frac


end GlTF.Json

namespace GlTF.Json


theorem roundQuotRem_down_odd {Q r den : Nat}
    (h : roundQuotRem Q r den = Q) (hodd : Q % 2 = 1) : 2 * r < den := by
  unfold roundQuotRem at h
  split at h
  · rename_i hlt; exact hlt
  · rename_i hnot; split at h
    · rename_i hgt; omega
    · rename_i htie
      split at h
      · rename_i heven; omega
      · omega

theorem rat_add_sub_left (a b : Rat) : (a + b) - a = b := by
  refine Rat.add_right_cancel a ?_
  rw [Rat.sub_add_cancel, Rat.add_comm]

theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  have h' := (Rat.add_le_add_right (a := a) (b := b) (c := -c)).mpr h
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact h'

theorem rat_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  have hL : (a - b) + (b - c) + c = a := by
    calc (a - b) + (b - c) + c = (a - b) + ((b - c) + c) := Rat.add_assoc _ _ _
      _ = (a - b) + b := by rw [Rat.sub_add_cancel]
      _ = a := Rat.sub_add_cancel
  refine Rat.add_right_cancel c ?_
  rw [hL, Rat.sub_add_cancel]

theorem rat_add_div (a b d : Rat) : a / d + b / d = (a + b) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]

theorem normal_above_ge {Q r den : Nat} (hden : den ≠ 0) (hr : r < den) (hQ : Q < 2 ^ 52)
    {t : Rat} (ht : ((2 ^ 53 : Nat) : Rat) ≤ t) :
    absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) - t) ≥
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) -
        ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat)) ∧
    (absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) - t) =
      absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) -
        ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat)) →
      ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) ∧
      t = ((2 ^ 53 : Nat) : Rat)) := by
  let U : Rat := (Q : Rat) + (r : Rat) / (den : Rat)
  let S : Rat := ((2 ^ 52 : Nat) : Rat) + U
  let m : Nat := roundQuotRem Q r den
  let X : Rat := ((2 ^ 52 : Nat) : Rat) + (m : Rat)
  have hS_eq : (((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat)) = S := by
    show ((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat) =
      ((2 ^ 52 : Nat) : Rat) + ((Q : Rat) + (r : Rat) / (den : Rat))
    rw [rat_natCast_add, Rat.add_assoc]
  have hX_eq : ((2 ^ 52 + m : Nat) : Rat) = X := by
    show ((2 ^ 52 + m : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) + (m : Rat)
    rw [rat_natCast_add]
  have hfrac_lt1 : (r : Rat) / (den : Rat) < 1 := rat_div_lt_one hden hr
  have hfrac_nonneg : 0 ≤ (r : Rat) / (den : Rat) := rat_div_nonneg hden
  have hQ_le : Q + 1 ≤ 2 ^ 52 := by omega
  have hQ_le52 : Q ≤ 2 ^ 52 := by omega
  have hm_le : m ≤ 2 ^ 52 := by
    have h1 := roundQuotRem_le Q r den
    change roundQuotRem Q r den ≤ 2 ^ 52
    omega
  have hS_lt : S < ((2 ^ 53 : Nat) : Rat) := by
    have hbase : ((2 ^ 52 + Q : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
      rat_natCast_lt_iff.mp (by omega : 2 ^ 52 + Q < 2 ^ 53)
    have h1 : S < ((2 ^ 52 + Q : Nat) : Rat) + 1 := by
      show ((2 ^ 52 : Nat) : Rat) + ((Q : Rat) + (r : Rat) / (den : Rat)) <
        ((2 ^ 52 + Q : Nat) : Rat) + 1
      have h := (Rat.add_lt_add_left
        (c := ((2 ^ 52 + Q : Nat) : Rat))).mpr hfrac_lt1
      rw [rat_natCast_add] at h
      rw [rat_natCast_add, ← Rat.add_assoc]
      exact h
    have h2 : ((2 ^ 52 + Q : Nat) : Rat) + 1 ≤ ((2 ^ 53 : Nat) : Rat) := by
      have hc : ((2 ^ 52 + Q + 1 : Nat) : Rat) = ((2 ^ 52 + Q : Nat) : Rat) + 1 := by
        rw [rat_natCast_add]; rfl
      rw [← hc]
      exact rat_natCast_le (by omega)
    exact rat_lt_le_trans h1 h2
  have hX_le : X ≤ ((2 ^ 53 : Nat) : Rat) := by
    show ((2 ^ 52 : Nat) : Rat) + (m : Rat) ≤ ((2 ^ 53 : Nat) : Rat)
    have hc : ((2 ^ 52 : Nat) : Rat) + (m : Rat) = ((2 ^ 52 + m : Nat) : Rat) := by
      rw [rat_natCast_add]
    rw [hc]
    exact rat_natCast_le (by omega)
  have hSX : S - X = U - (m : Rat) := by
    show (((2 ^ 52 : Nat) : Rat) + U) - (((2 ^ 52 : Nat) : Rat) + (m : Rat)) = U - (m : Rat)
    exact rat_sub_add_cancel _ _ _
  have hdist_t : absRat (S - t) = t - S := by
    have hneg : S - t = -(t - S) := (rat_neg_sub t S).symm
    rw [hneg, absRat_neg]
    have hSt : S < t := rat_lt_le_trans hS_lt ht
    have htS : 0 < t - S := (Rat.lt_iff_sub_pos S t).mp hSt
    exact absRat_of_nonneg (Rat.le_of_lt htS)
  have hm_mem : m = Q ∨ m = Q + 1 := by
    have h1 := roundQuotRem_ge Q r den
    have h2 := roundQuotRem_le Q r den
    change roundQuotRem Q r den ≤ Q + 1 at h2
    change Q ≤ roundQuotRem Q r den at h1
    change m = Q ∨ m = Q + 1
    omega
  have hX_eq' : ((2 ^ 52 + roundQuotRem Q r den : Nat) : Rat) = X := hX_eq
  rw [hS_eq, hX_eq']
  change absRat (S - t) ≥ absRat (S - X) ∧
    (absRat (S - t) = absRat (S - X) →
      X = ((2 ^ 53 : Nat) : Rat) ∧
      t = ((2 ^ 53 : Nat) : Rat))
  have hDabs : ∀ {Z : Rat}, Z = ((2 ^ 53 : Nat) : Rat) → S < Z →
      absRat (S - Z) = Z - S := by
    intro Z hZ hSZ
    have hpos := Rat.le_of_lt ((Rat.lt_iff_sub_pos S Z).mp hSZ)
    have hneg : S - Z = -(Z - S) := (rat_neg_sub Z S).symm
    rw [hneg, absRat_neg, absRat_of_nonneg hpos]
  have hstrict_of_lt : X < ((2 ^ 53 : Nat) : Rat) →
      absRat (S - X) < ((2 ^ 53 : Nat) : Rat) - S := by
    intro hXlt
    rcases hm_mem with hmQ | hmQ1
    · -- m = Q
      have hU_m : U - (m : Rat) = (r : Rat) / (den : Rat) := by
        show ((Q : Rat) + (r : Rat) / (den : Rat)) - (m : Rat) = (r : Rat) / (den : Rat)
        rw [hmQ]
        exact rat_add_sub_left _ _
      have hS_X_eq : S - X = (r : Rat) / (den : Rat) := by
        rw [hSX, hU_m]
      have hXabs : absRat (S - X) = (r : Rat) / (den : Rat) := by
        rw [hS_X_eq]
        exact absRat_of_nonneg hfrac_nonneg
      have h2r_nat : r + r < (2 ^ 52 - Q) * den := by
        by_cases hQmax : Q = 2 ^ 52 - 1
        · subst hQmax
          have hodd : (2 ^ 52 - 1) % 2 = 1 := by decide
          have hdown : roundQuotRem (2 ^ 52 - 1) r den = 2 ^ 52 - 1 := by
            change m = 2 ^ 52 - 1
            exact hmQ
          have hlt := roundQuotRem_down_odd hdown hodd
          have : r + r < den := by omega
          simpa using this
        · have hQle2 : Q ≤ 2 ^ 52 - 2 := by omega
          have hR2 : 2 ≤ 2 ^ 52 - Q := by omega
          have hprod : 2 * den ≤ (2 ^ 52 - Q) * den := Nat.mul_le_mul_right den hR2
          have hr2 : r + r < 2 * den := by omega
          exact Nat.lt_of_lt_of_le hr2 hprod
      have hfrac2 : (r : Rat) / (den : Rat) + (r : Rat) / (den : Rat) <
          ((2 ^ 52 - Q : Nat) : Rat) := by
        have hcast := rat_natCast_lt_iff.mp h2r_nat
        rw [rat_natCast_mul] at hcast
        have hsumcast : ((r + r : Nat) : Rat) = (r : Rat) + (r : Rat) :=
          rat_natCast_add r r
        rw [hsumcast] at hcast
        have hdenpos : 0 < (den : Rat) := rat_natCast_pos hden
        rw [rat_add_div]
        rw [Rat.div_lt_iff hdenpos]
        exact hcast
      have hfrac_lt : (r : Rat) / (den : Rat) <
          ((2 ^ 52 - Q : Nat) : Rat) - (r : Rat) / (den : Rat) :=
        rat_lt_sub_of_two_mul_lt hfrac2
      have hSform : S = ((2 ^ 52 : Nat) : Rat) + (Q : Rat) + (r : Rat) / (den : Rat) := by
        show ((2 ^ 52 : Nat) : Rat) + ((Q : Rat) + (r : Rat) / (den : Rat)) = _
        rw [Rat.add_assoc]
      have hslack := normal_slack_eq hQ_le52 ((r : Rat) / (den : Rat))
      have hstrict : (r : Rat) / (den : Rat) < ((2 ^ 53 : Nat) : Rat) - S := by
        rw [hSform, hslack]
        exact hfrac_lt
      rw [hXabs]
      exact hstrict
    · -- m = Q + 1
      have hXform : X = ((2 ^ 52 + Q : Nat) : Rat) + 1 := by
        rw [← hX_eq, hmQ1]
        rw [show 2 ^ 52 + (Q + 1) = (2 ^ 52 + Q) + 1 by omega, rat_natCast_add]
        rfl
      have hSform : S = ((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (den : Rat) := by
        show ((2 ^ 52 : Nat) : Rat) + ((Q : Rat) + (r : Rat) / (den : Rat)) = _
        rw [rat_natCast_add, Rat.add_assoc]
      have hS_lt_X : S < X := by
        rw [hSform, hXform]
        have h := (Rat.add_lt_add_left
          (c := ((2 ^ 52 + Q : Nat) : Rat))).mpr hfrac_lt1
        exact h
      have hSX_nonneg : 0 ≤ X - S := Rat.le_of_lt ((Rat.lt_iff_sub_pos S X).mp hS_lt_X)
      have hXabs : absRat (S - X) = X - S := by
        have hneg : S - X = -(X - S) := (rat_neg_sub X S).symm
        rw [hneg, absRat_neg, absRat_of_nonneg hSX_nonneg]
      have hDX_pos : 0 < ((2 ^ 53 : Nat) : Rat) - X :=
        (Rat.lt_iff_sub_pos X ((2 ^ 53 : Nat) : Rat)).mp hXlt
      have hsum_eq : ((2 ^ 53 : Nat) : Rat) - S =
          (((2 ^ 53 : Nat) : Rat) - X) + (X - S) :=
        (rat_sub_add_sub _ _ _).symm
      have hlt : X - S < ((2 ^ 53 : Nat) : Rat) - S := by
        rw [hsum_eq]
        have h := (Rat.add_lt_add_left (c := X - S)).mpr hDX_pos
        rw [Rat.add_zero, Rat.add_comm] at h
        exact h
      rw [hXabs]
      exact hlt
  constructor
  · by_cases hXeqD : X = ((2 ^ 53 : Nat) : Rat)
    · have hXabs : absRat (S - X) = ((2 ^ 53 : Nat) : Rat) - S := by
        have h := hDabs (Z := X) hXeqD (by rw [hXeqD]; exact hS_lt)
        rw [← hXeqD]
        exact h
      have hle : X ≤ t := by rw [hXeqD]; exact ht
      have hSt_ge : ((2 ^ 53 : Nat) : Rat) - S ≤ t - S := by
        rw [← hXeqD]
        exact rat_sub_le_sub_right hle
      rw [hdist_t, hXabs]
      exact hSt_ge
    · have hXlt : X < ((2 ^ 53 : Nat) : Rat) := by
        by_cases hlt : X < ((2 ^ 53 : Nat) : Rat)
        · exact hlt
        · exfalso
          apply hXeqD
          exact Rat.le_antisymm hX_le (Rat.not_lt.mp hlt)
      have hstrict := hstrict_of_lt hXlt
      have hSt_ge : ((2 ^ 53 : Nat) : Rat) - S ≤ t - S := rat_sub_le_sub_right ht
      rw [hdist_t]
      exact Rat.le_of_lt (rat_lt_le_trans hstrict hSt_ge)
  · intro heq
    by_cases hXeqD : X = ((2 ^ 53 : Nat) : Rat)
    · refine ⟨?_, ?_⟩
      · exact hXeqD
      · have hXabs : absRat (S - X) = ((2 ^ 53 : Nat) : Rat) - S := by
          have h := hDabs (Z := X) hXeqD (by rw [hXeqD]; exact hS_lt)
          rw [← hXeqD]
          exact h
        have heq2 : t - S = ((2 ^ 53 : Nat) : Rat) - S := by
          rw [← hdist_t, heq, hXabs]
        have h2 := congrArg (fun z => z + S) heq2
        rw [Rat.sub_add_cancel, Rat.sub_add_cancel] at h2
        exact h2
    · exfalso
      have hXlt : X < ((2 ^ 53 : Nat) : Rat) := by
        by_cases hlt : X < ((2 ^ 53 : Nat) : Rat)
        · exact hlt
        · exfalso
          apply hXeqD
          exact Rat.le_antisymm hX_le (Rat.not_lt.mp hlt)
      have hstrict := hstrict_of_lt hXlt
      have hbad : absRat (S - X) < absRat (S - t) := by
        rw [hdist_t]
        have hSt_ge : ((2 ^ 53 : Nat) : Rat) - S ≤ t - S := rat_sub_le_sub_right ht
        exact rat_lt_le_trans hstrict hSt_ge
      rw [heq] at hbad
      exact Rat.lt_irrefl hbad


end GlTF.Json

namespace GlTF.Json


theorem parity_add_two52 (Q : Nat) : (2 ^ 52 + Q) % 2 = Q % 2 := by
  rw [Nat.add_mod, show (2 ^ 52) % 2 = 0 by decide, Nat.zero_add]
  rw [Nat.mod_mod]

theorem roundQuotRem_add_two52 (Q r den : Nat) :
    roundQuotRem (2 ^ 52 + Q) r den = 2 ^ 52 + roundQuotRem Q r den := by
  unfold roundQuotRem
  by_cases h1 : 2 * r < den
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : den < 2 * r
    · rw [if_pos h2, if_pos h2]; omega
    · rw [if_neg h2, if_neg h2]
      have heq : (2 ^ 52 + Q) % 2 = Q % 2 := parity_add_two52 Q
      rw [heq]
      by_cases h3 : Q % 2 = 0
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]; omega


end GlTF.Json

namespace GlTF.Json


theorem binadeIndex_spec_hi {q : Rat} (hq : 0 < q) (hlt : q < roundThreshold) :
    (let e := binadeIndex q;
      -1075 ≤ e ∧ e ≤ 1023 ∧ q < pow2 (e + 1) ∧ (pow2 e ≤ q ∨ e = -1075)) := by
  -- reuse lemmas directly, without let in statement helper
  have hrange := binadeIndex_range q
  have hupper := binadeIndex_upper hlt
  by_cases hA : pow2 (-1075 : Int) ≤ q
  · have hlow := binadeIndex_lower hA
    exact ⟨hrange.1, hrange.2, hupper, Or.inl hlow⟩
  · have heq : binadeIndex q = -1075 := by simp [binadeIndex, hA]
    exact ⟨hrange.1, hrange.2, hupper, Or.inr heq⟩


end GlTF.Json

namespace GlTF.Json


theorem roundQuotRem_succ_half {Q r den : Nat}
    (h : roundQuotRem Q r den = Q + 1) : den ≤ 2 * r := by
  unfold roundQuotRem at h
  split at h
  · omega
  · rename_i h1; split at h
    · rename_i h2; omega
    · rename_i h3; split at h
      · omega
      · omega

theorem normal_tie_aux {Q r D mf my : Nat} (hden : D ≠ 0) (hr : r < D)
    (hmf : mf = roundQuotRem Q r D)
    (hEq : absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (D : Rat)) -
             (((2 ^ 52 + my : Nat) : Rat))) =
            absRat ((((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (D : Rat)) -
             (((2 ^ 52 + mf : Nat) : Rat)))) :
    my = mf ∨ mf % 2 = 0 := by
  let S : Rat := ((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (D : Rat)
  have hS : (((2 ^ 52 + Q : Nat) : Rat) + (r : Rat) / (D : Rat)) = S := rfl
  have htrY := dist_transport (2 ^ 52 + Q) (2 ^ 52 + my) r D 1 (by decide) hden
  have htrF := dist_transport (2 ^ 52 + Q) (2 ^ 52 + mf) r D 1 (by decide) hden
  rw [Rat.mul_one, Rat.mul_one] at htrY htrF
  rw [hS] at hEq
  rw [htrY, htrF] at hEq
  -- hEq: absDiff(myfull*D, ...)*(1/D) = absDiff(mffull*D,...)*(1/D)
  have hfacne : (1 : Rat) / (D : Rat) ≠ 0 := by
    have hDne : (D : Rat) ≠ 0 := rat_natCast_ne_zero hden
    rw [Rat.div_def, Rat.one_mul]
    intro h
    have hh := congrArg (fun z => z * (D : Rat)) h
    rw [Rat.inv_mul_cancel _ hDne, Rat.zero_mul] at hh
    exact absurd hh (by decide)
  have hcast := rat_mul_cancel_right hfacne hEq
  have habs : absDiff ((2 ^ 52 + my) * D) ((2 ^ 52 + Q) * D + r) =
      absDiff ((2 ^ 52 + mf) * D) ((2 ^ 52 + Q) * D + r) := rat_natCast_inj hcast
  have hY : absDiff ((2 ^ 52 + my) * D) ((2 ^ 52 + Q) * D + r) =
      absDiff (my * D) (Q * D + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  have hF : absDiff ((2 ^ 52 + mf) * D) ((2 ^ 52 + Q) * D + r) =
      absDiff (mf * D) (Q * D + r) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact absDiff_add_left _ _ _
  rw [hY, hF] at habs
  exact subnormal_tie_aux hr hmf habs


end GlTF.Json

namespace GlTF.Json

theorem pow2_one' : pow2 (1 : Int) = 2 := by
  change pow2 (Int.ofNat 1) = 2
  exact pow2_one
theorem pow2_52_r : pow2 (52 : Int) = ((2 ^ 52 : Nat) : Rat) := by
  change pow2 (Int.ofNat 52) = ((2 ^ 52 : Nat) : Rat)
  exact pow2_eq_nat 52
theorem pow2_53_r : pow2 (53 : Int) = ((2 ^ 53 : Nat) : Rat) := by
  change pow2 (Int.ofNat 53) = ((2 ^ 53 : Nat) : Rat)
  exact pow2_eq_nat 53

end GlTF.Json

namespace GlTF.Json

theorem two_mul_eq_add (a : Rat) : 2 * a = a + a := by
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl,
      show (2 : Nat) = 1 + 1 from rfl,
      rat_natCast_add, Rat.add_mul]
  rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, Rat.one_mul]
theorem mul_two_eq_add (a : Rat) : a * 2 = a + a := by
  rw [Rat.mul_comm, two_mul_eq_add]

end GlTF.Json

namespace GlTF.Json




theorem roundAbs_normal_spec {q : Rat} (hq : 0 < q) (hlt : q < roundThreshold)
    (hge : pow2 (-1022 : Int) ≤ q) :
    (let e := binadeIndex q
     let s := q * pow2 ((52 : Int) - (e : Int))
     let p := ratFloorParts s
     let m := roundQuotRem p.1 p.2.1 p.2.2
     RoundsTo q (some (if m = 2 ^ 53 then ⟨false, (e + 1 + 1023).toNat, 0⟩
       else ⟨false, (e + 1023).toNat, m % 2 ^ 52⟩))) := by
  intro e s p m
  have hge_iff := binadeIndex_ge_neg1022 hq hlt
  have he_ge : -1022 ≤ e := hge_iff.mpr hge
  have hspec := binadeIndex_spec_hi hq hlt
  obtain ⟨he_lo, he_hi, hq_lt_next, hp_le_or⟩ := hspec
  have he_le : e ≤ 1023 := he_hi
  have hpow_le : pow2 e ≤ q := by
    rcases hp_le_or with h | h
    · exact h
    · exfalso
      have he_eq : e = -1075 := h
      omega
  let K : Rat := pow2 ((52 : Int) - (e : Int))
  let P : Rat := pow2 ((e : Int) - 52)
  have hKpos : 0 < K := pow2_pos _
  have hPpos : 0 < P := pow2_pos _
  have hKP : K * P = 1 := by
    show pow2 ((52 : Int) - (e : Int)) * pow2 ((e : Int) - 52) = 1
    rw [← pow2_add]
    have hadd : ((52 : Int) - (e : Int)) + ((e : Int) - 52) = 0 := by omega
    rw [hadd, pow2_zero]
  have hPK : P * K = 1 := by rw [Rat.mul_comm]; exact hKP
  have hqK_pos : 0 < s := Rat.mul_pos hq hKpos
  have hpowK : pow2 e * K = ((2 ^ 52 : Nat) : Rat) := by
    show pow2 e * pow2 ((52 : Int) - (e : Int)) = ((2 ^ 52 : Nat) : Rat)
    rw [← pow2_add]
    have hadd : e + ((52 : Int) - (e : Int)) = 52 := by omega
    rw [hadd, pow2_52_r]
  have hpowK2 : pow2 (e + 1) * K = ((2 ^ 53 : Nat) : Rat) := by
    show pow2 (e + 1) * pow2 ((52 : Int) - (e : Int)) = ((2 ^ 53 : Nat) : Rat)
    rw [← pow2_add]
    have hadd : e + 1 + ((52 : Int) - (e : Int)) = 53 := by omega
    rw [hadd, pow2_53_r]
  have hs_ge : ((2 ^ 52 : Nat) : Rat) ≤ s := by
    have h := rat_mul_le_mul_right hKpos hpow_le
    rwa [hpowK] at h
  have hs_lt : s < ((2 ^ 53 : Nat) : Rat) := by
    have hq_lt_next_e : q < pow2 (e + 1) := hq_lt_next
    have h := (Rat.mul_lt_mul_right hKpos).mpr hq_lt_next_e
    rwa [hpowK2] at h
  -- p decomposition
  have hs_nonneg : 0 ≤ s := Rat.le_of_lt hqK_pos
  have hdec := rat_floor_decomp (q := s) hs_nonneg
  have hQ_eq : p.1 = Nat.div s.num.toNat s.den := rfl
  have hr_eq : p.2.1 = Nat.mod s.num.toNat s.den := rfl
  have hD_eq : p.2.2 = s.den := rfl
  have hdecomp : s = (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) := by
    have := hdec.1
    rw [← hQ_eq, ← hr_eq, ← hD_eq] at this
    exact this
  have hr_lt_D : p.2.1 < p.2.2 := by
    have := hdec.2
    rw [← hr_eq, ← hD_eq] at this
    exact this
  have hDpos : 0 < p.2.2 := by
    rw [hD_eq]; exact s.den_pos
  have hDne : p.2.2 ≠ 0 := Nat.pos_iff_ne_zero.mp hDpos
  have hfrac_lt1 : (p.2.1 : Rat) / (p.2.2 : Rat) < 1 :=
    rat_div_lt_one hDne hr_lt_D
  have hfrac_nonneg : 0 ≤ (p.2.1 : Rat) / (p.2.2 : Rat) := rat_div_nonneg hDne
  -- Qfull = p.1 in [2^52, 2^53)
  have hQ_ge : (2 ^ 52 : Nat) ≤ p.1 := by
    by_cases h : (2 ^ 52 : Nat) ≤ p.1
    · exact h
    · exfalso
      have hlt : p.1 < 2 ^ 52 := by omega
      have hQle : (p.1 : Rat) ≤ ((2 ^ 52 : Nat) : Rat) := rat_natCast_le (by omega)
      have hstep1 : s < (p.1 : Rat) + 1 := by
        rw [hdecomp]
        have h := (Rat.add_lt_add_left (c := (p.1 : Rat))).mpr hfrac_lt1
        exact h
      have hstep2 : (p.1 : Rat) + 1 ≤ ((2 ^ 52 : Nat) : Rat) := by
        have hc : ((p.1 + 1 : Nat) : Rat) = (p.1 : Rat) + 1 := by
          rw [rat_natCast_add]; rfl
        rw [← hc]
        exact rat_natCast_le (by omega)
      have : s < ((2 ^ 52 : Nat) : Rat) := rat_lt_le_trans hstep1 hstep2
      exact Rat.not_lt.mpr hs_ge this
  have hQ_lt : p.1 < 2 ^ 53 := by
    by_cases h : p.1 < 2 ^ 53
    · exact h
    · exfalso
      have hge2 : 2 ^ 53 ≤ p.1 := by omega
      have hp_le : ((2 ^ 53 : Nat) : Rat) ≤ (p.1 : Rat) := rat_natCast_le hge2
      have hle : (p.1 : Rat) ≤ s := by
        have h := (Rat.add_le_add_left (c := (p.1 : Rat))).mpr hfrac_nonneg
        rw [Rat.add_zero] at h
        rw [hdecomp]
        exact h
      have hlt2 : (p.1 : Rat) < ((2 ^ 53 : Nat) : Rat) := rat_le_lt_trans hle hs_lt
      exact (Rat.not_lt.mpr hp_le) hlt2
  let Qoff : Nat := p.1 - 2 ^ 52
  let m_off : Nat := roundQuotRem Qoff p.2.1 p.2.2
  have hp1_decomp : p.1 = 2 ^ 52 + Qoff := by omega
  have hm_par : m = 2 ^ 52 + m_off := by
    show roundQuotRem p.1 p.2.1 p.2.2 = 2 ^ 52 + roundQuotRem Qoff p.2.1 p.2.2
    rw [hp1_decomp]
    exact roundQuotRem_add_two52 Qoff p.2.1 p.2.2
  have hQoff_lt : Qoff < 2 ^ 52 := by omega
  have hm_off_le : m_off ≤ 2 ^ 52 := by
    have h1 := roundQuotRem_ge Qoff p.2.1 p.2.2
    have h2 := roundQuotRem_le Qoff p.2.1 p.2.2
    show roundQuotRem Qoff p.2.1 p.2.2 ≤ 2 ^ 52
    omega
  have hm_le53 : m ≤ 2 ^ 53 := by omega
  -- the carry branch at e = 1023 would overflow; impossible under q < threshold
  have hcarry_bound : m = 2 ^ 53 → e ≤ 1022 := by
    intro hm53
    by_cases he1023 : e = 1023
    · exfalso
      have hK_eq : K = pow2 (-971 : Int) := by
        show pow2 ((52 : Int) - (e : Int)) = pow2 (-971 : Int)
        rw [he1023]; congr 1
      have hBK : pow2 (971 : Int) * K = 1 := by
        rw [hK_eq, ← pow2_add]
        have : (971 : Int) + -971 = 0 := by decide
        rw [this, pow2_zero]
      have hCK : pow2 (970 : Int) * K = halfP := by
        show pow2 (970 : Int) * K = pow2 (-1 : Int)
        rw [hK_eq, ← pow2_add]
        have : (970 : Int) + -971 = -1 := by decide
        rw [this]
      have hthrK : roundThreshold * K = ((2 ^ 53 - 1 : Nat) : Rat) + halfP := by
        unfold roundThreshold
        rw [Rat.add_mul, Rat.mul_assoc, hBK, Rat.mul_one, hCK]
      have hs_lt_B : s < ((2 ^ 53 - 1 : Nat) : Rat) + halfP := by
        have h := (Rat.mul_lt_mul_right hKpos).mpr hlt
        rwa [hthrK] at h
      -- p.1 must be 2^53 - 1
      have hm_le_pf : m ≤ p.1 + 1 := by
        have h := roundQuotRem_le p.1 p.2.1 p.2.2
        exact h
      have hp1_eq : p.1 = 2 ^ 53 - 1 := by omega
      have hm_eq_pf1 : roundQuotRem p.1 p.2.1 p.2.2 = p.1 + 1 := by
        show m = p.1 + 1
        omega
      have hD2r : p.2.2 ≤ 2 * p.2.1 := roundQuotRem_succ_half hm_eq_pf1
      have htmp : (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) <
          (p.1 : Rat) + halfP := by
        have h := hs_lt_B
        have hc : ((2 ^ 53 - 1 : Nat) : Rat) = (p.1 : Rat) := by rw [hp1_eq]
        rw [hc] at h
        rw [hdecomp] at h
        exact h
      have hfrac_lt_half : (p.2.1 : Rat) / (p.2.2 : Rat) < halfP :=
        (Rat.add_lt_add_left (c := (p.1 : Rat))).mp htmp
      have hD2r_rat : (p.2.2 : Rat) ≤ ((2 * p.2.1 : Nat) : Rat) :=
        rat_natCast_le hD2r
      have hD2r' : (p.2.2 : Rat) ≤ 2 * (p.2.1 : Rat) := by
        have hmul : ((2 * p.2.1 : Nat) : Rat) = (2 : Rat) * (p.2.1 : Rat) := by
          rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, rat_natCast_mul]
        rwa [hmul] at hD2r_rat
      have hgoal : (1 : Rat) ≤ 2 * ((p.2.1 : Rat) / (p.2.2 : Rat)) := by
        apply rat_div_le_of_mul_le (rat_natCast_pos hDne)
        rw [Rat.one_mul]
        have hcalc : (2 * ((p.2.1 : Rat) / (p.2.2 : Rat))) * (p.2.2 : Rat) =
            2 * (p.2.1 : Rat) := by
          rw [Rat.mul_assoc, Rat.div_mul_cancel (rat_natCast_ne_zero hDne)]
        rw [hcalc]
        exact hD2r'
      have hltone : 2 * ((p.2.1 : Rat) / (p.2.2 : Rat)) < 1 := by
        have hm := (Rat.mul_lt_mul_right (by decide : (0 : Rat) < 2)).mpr hfrac_lt_half
        rw [Rat.mul_comm ((p.2.1 : Rat) / (p.2.2 : Rat)) 2,
          Rat.mul_comm halfP 2, two_mul_halfP] at hm
        exact hm
      exact (Rat.not_lt.mpr hgoal) hltone
    · have he_le' := he_le
      omega
  let Efield : Nat := (e + 1023).toNat
  have hE_to : (Efield : Int) = e + 1023 := by
    show (((e + 1023).toNat : Nat) : Int) = e + 1023
    exact Int.toNat_of_nonneg (by omega)
  have hEpow : ((Efield : Nat) : Int) - 1075 = e - 52 := by omega
  have hE1 : 1 ≤ Efield := by omega
  have hElt : Efield < 2047 := by omega
  have hK_E : K = pow2 ((1075 : Int) - (Efield : Int)) := by
    show pow2 ((52 : Int) - (e : Int)) = pow2 ((1075 : Int) - (Efield : Int))
    rw [hE_to]
    congr 1
    omega
  -- define x and prove finite and value
  let x : Binary64 := if m = 2 ^ 53 then ⟨false, (e + 1 + 1023).toNat, 0⟩
    else ⟨false, (e + 1023).toNat, m % 2 ^ 52⟩
  change RoundsTo q (some x)
  let X : Rat := ((2 ^ 52 + m_off : Nat) : Rat)
  have hx_eq_val : x.toRat = X * P := by
    by_cases hmCarry : m = 2 ^ 53
    · have hm_off_eq : m_off = 2 ^ 52 := by omega
      have he_top : e ≤ 1022 := hcarry_bound hmCarry
      have hxdef : x = ⟨false, (e + 1 + 1023).toNat, 0⟩ := by
        unfold x; rw [if_pos hmCarry]
      have hpos : (0 : Int) ≤ e + 1 + 1023 := by omega
      have htoInt : (((e + 1 + 1023).toNat : Nat) : Int) = e + 1 + 1023 :=
        Int.toNat_of_nonneg hpos
      have hE1 : 1 ≤ (e + 1 + 1023).toNat := by omega
      have hElt : (e + 1 + 1023).toNat < 2047 := by omega
      rw [hxdef, normal_toRat _ 0 hE1]
      rw [Nat.add_zero]
      have hexp : ((((e + 1 + 1023).toNat : Nat) : Int) - 1075) = e - 51 := by omega
      rw [hexp]
      have hpowrel : pow2 ((e : Int) - 51) = P * 2 := by
        change pow2 ((e : Int) - 51) = pow2 ((e : Int) - 52) * 2
        rw [show (e : Int) - 51 = ((e : Int) - 52) + 1 by omega, pow2_add, pow2_one']
      rw [hpowrel]
      show ((2 ^ 52 : Nat) : Rat) * (P * 2) = X * P
      have hXeq2 : X = ((2 ^ 52 : Nat) : Rat) * 2 := by
        show ((2 ^ 52 + m_off : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2
        rw [hm_off_eq, rat_natCast_add, mul_two_eq_add]
      rw [hXeq2]
      calc ((2 ^ 52 : Nat) : Rat) * (P * 2)
          = ((2 ^ 52 : Nat) : Rat) * (2 * P) := by rw [Rat.mul_comm P 2]
        _ = (((2 ^ 52 : Nat) : Rat) * 2) * P := (Rat.mul_assoc _ _ _).symm
    · have hm_off_lt : m_off < 2 ^ 52 := by omega
      have hmod : m % 2 ^ 52 = m_off := by
        rw [hm_par, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hm_off_lt]
      have hxdef : x = ⟨false, (e + 1023).toNat, m_off⟩ := by
        unfold x; rw [if_neg hmCarry, hmod]
      rw [hxdef, normal_toRat Efield m_off hE1]
      rw [hEpow]
  have hx_fin : x.Finite := by
    by_cases hmCarry : m = 2 ^ 53
    · have he_top : e ≤ 1022 := hcarry_bound hmCarry
      have hxdef : x = ⟨false, (e + 1 + 1023).toNat, 0⟩ := by
        unfold x; rw [if_pos hmCarry]
      rw [hxdef]
      unfold Binary64.Finite
      change (e + 1 + 1023).toNat < 2047 ∧ 0 < 2 ^ 52
      constructor
      · have hpos : (0 : Int) ≤ e + 1 + 1023 := by omega
        have hto : (((e + 1 + 1023).toNat : Nat) : Int) = e + 1 + 1023 :=
          Int.toNat_of_nonneg hpos
        omega
      · decide
    · have hm_off_lt : m_off < 2 ^ 52 := by omega
      have hmod : m % 2 ^ 52 = m_off := by
        rw [hm_par, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hm_off_lt]
      have hxdef : x = ⟨false, Efield, m_off⟩ := by
        unfold x; rw [if_neg hmCarry, hmod]
      rw [hxdef]
      unfold Binary64.Finite
      exact ⟨hElt, hm_off_lt⟩
  let S : Rat := ((2 ^ 52 + Qoff : Nat) : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat)
  have hS : s = S := by
    show s = ((2 ^ 52 + Qoff : Nat) : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat)
    rw [hdecomp, hp1_decomp]
  have hqP : q = s * P := by
    show q = (q * K) * P
    rw [Rat.mul_assoc, hKP, Rat.mul_one]
  have hq_SP : q = S * P := by rw [← hS]; exact hqP
  have hX_def : X = ((2 ^ 52 + m_off : Nat) : Rat) := rfl
  have hPne : P ≠ 0 := by
    intro h; rw [h] at hPpos; exact Rat.lt_irrefl hPpos
  have scale_dist : ∀ a b : Rat,
      absRat (a * P - b * P) = absRat (a - b) * P := by
    intro a b
    rw [← rat_sub_mul a b P, absRat_mul_pos _ _ hPpos]
  have hx_mant_even : m_off % 2 = 0 → x.mant % 2 = 0 := by
    intro hev
    by_cases hmCarry : m = 2 ^ 53
    · have hxdef : x = ⟨false, (e + 1 + 1023).toNat, 0⟩ := by
        unfold x; rw [if_pos hmCarry]
      rw [hxdef]; rfl
    · have hm_off_lt : m_off < 2 ^ 52 := by omega
      have hmod : m % 2 ^ 52 = m_off := by
        rw [hm_par, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hm_off_lt]
      have hxdef : x = ⟨false, Efield, m_off⟩ := by
        unfold x; rw [if_neg hmCarry, hmod]
      rw [hxdef]; exact hev
  have ht0 : (0 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) * halfP :=
    Rat.mul_nonneg (rat_natCast_nonneg _) (Rat.le_of_lt (pow2_pos _))
  have hfar0 := normal_below_far (Q := Qoff) hDne hr_lt_D ht0
  have hzero_gt : absRat (S * P - X * P) < absRat (S * P - 0) := by
    rw [show (0 : Rat) = (0 : Rat) * P from (Rat.zero_mul P).symm]
    rw [scale_dist S X, scale_dist S 0]
    exact (Rat.mul_lt_mul_right hPpos).mpr hfar0
  have hzero_gt' : absRat (q - 0) > absRat (q - x.toRat) := by
    rw [hq_SP, hx_eq_val]
    exact hzero_gt
  have hq_abs : absRat (q - 0) = q := by
    rw [show q - 0 = q by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]]
    exact absRat_of_nonneg (Rat.le_of_lt hq)
  have hx_lt_q : absRat (q - x.toRat) < q := by
    rwa [hq_abs] at hzero_gt'
  have neg_dist_ge : ∀ (Ey my : Nat), Ey < 2047 → my < 2 ^ 52 →
      q ≤ absRat (q - (⟨true, Ey, my⟩ : Binary64).toRat) := by
    intro Ey my hEy hmy
    have hypos_fin : (⟨false, Ey, my⟩ : Binary64).Finite := ⟨hEy, hmy⟩
    obtain ⟨N, hN⟩ := finite_nonneg_scaled_1074 ⟨false, Ey, my⟩ hypos_fin rfl
    have hypos_nonneg : 0 ≤ (⟨false, Ey, my⟩ : Binary64).toRat := by
      rw [hN]
      exact Rat.mul_nonneg (rat_natCast_nonneg N) (Rat.le_of_lt (pow2_pos _))
    have hflip : (⟨true, Ey, my⟩ : Binary64).toRat =
        -(⟨false, Ey, my⟩ : Binary64).toRat :=
      Binary64.toRat_neg (⟨false, Ey, my⟩ : Binary64)
    rw [hflip]
    have hposq : 0 ≤ q + (⟨false, Ey, my⟩ : Binary64).toRat :=
      Rat.add_nonneg (Rat.le_of_lt hq) hypos_nonneg
    have hqsub : q - -(⟨false, Ey, my⟩ : Binary64).toRat =
        q + (⟨false, Ey, my⟩ : Binary64).toRat := by
      rw [Rat.sub_eq_add_neg, Rat.neg_neg]
    rw [hqsub, absRat_of_nonneg hposq]
    have h := (Rat.add_le_add_left (c := q)).mpr hypos_nonneg
    rwa [Rat.add_zero] at h
  have hRne : IsRNE q x := by
    refine ⟨hx_fin, ?_, ?_⟩
    · -- nearest
      intro y hy
      unfold Binary64.Finite at hy
      cases y with | mk ys Ey my =>
      dsimp only at hy
      obtain ⟨hEyfin, hmy⟩ := hy
      cases ys with
      | false =>
        have hyfin : (⟨false, Ey, my⟩ : Binary64).Finite := ⟨hEyfin, hmy⟩
        by_cases hEyE : Ey = Efield
        · have hEy1 : 1 ≤ Ey := by omega
          have hyto : (⟨false, Ey, my⟩ : Binary64).toRat =
              ((2 ^ 52 + my : Nat) : Rat) * P := by
            rw [normal_toRat Ey my hEy1]
            have hexp : ((Ey : Nat) : Int) - 1075 = e - 52 := by rw [hEyE]; exact hEpow
            rw [hexp]
          have hng := normal_grid_nearest_gen Efield Qoff p.2.1 p.2.2 hE1 hDne hr_lt_D my hmy
          rw [hEpow] at hng
          have hng' : absRat (S - ((2 ^ 52 + my : Nat) : Rat)) * P ≥
              absRat (S - X) * P := by
            rw [scale_dist S ((2 ^ 52 + my : Nat) : Rat), scale_dist S X] at hng
            exact hng
          have hqy : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
              absRat (S - ((2 ^ 52 + my : Nat) : Rat)) * P := by
            rw [hq_SP, hyto]
            exact scale_dist S ((2 ^ 52 + my : Nat) : Rat)
          have hqx : absRat (q - x.toRat) = absRat (S - X) * P := by
            rw [hq_SP, hx_eq_val]
            exact scale_dist S X
          rw [hqy, hqx]
          exact hng'
        · by_cases hlt : Ey < Efield
          · have htoP := finite_nonneg_below_max (⟨false, Ey, my⟩ : Binary64) hyfin rfl hE1 hlt
            rw [← hK_E] at htoP
            let t : Rat := (⟨false, Ey, my⟩ : Binary64).toRat * K
            have htbound : t ≤ ((2 ^ 53 - 1 : Nat) : Rat) * halfP := htoP
            have hfar := normal_below_far (Q := Qoff) hDne hr_lt_D htbound
            have hyP : (⟨false, Ey, my⟩ : Binary64).toRat = t * P := by
              show (⟨false, Ey, my⟩ : Binary64).toRat =
                ((⟨false, Ey, my⟩ : Binary64).toRat * K) * P
              rw [Rat.mul_assoc, hKP, Rat.mul_one]
            have hqy : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
                absRat (S - t) * P := by
              rw [hq_SP, hyP]
              exact scale_dist S t
            have hqx : absRat (q - x.toRat) = absRat (S - X) * P := by
              rw [hq_SP, hx_eq_val]
              exact scale_dist S X
            have hfarX : absRat (S - X) = absRat (S - ((2 ^ 52 + m_off : Nat) : Rat)) := rfl
            rw [hqy, hqx]
            have hltP : absRat (S - X) * P < absRat (S - t) * P :=
              (Rat.mul_lt_mul_right hPpos).mpr hfar
            exact Rat.le_of_lt hltP
          · have hgt : Efield < Ey := by omega
            have htoP := finite_nonneg_above_min (⟨false, Ey, my⟩ : Binary64) hyfin rfl hE1 hgt
            rw [← hK_E] at htoP
            let t : Rat := (⟨false, Ey, my⟩ : Binary64).toRat * K
            have htge : ((2 ^ 53 : Nat) : Rat) ≤ t := htoP
            have hab := normal_above_ge (Q := Qoff) hDne hr_lt_D hQoff_lt htge
            have hyP : (⟨false, Ey, my⟩ : Binary64).toRat = t * P := by
              show (⟨false, Ey, my⟩ : Binary64).toRat =
                ((⟨false, Ey, my⟩ : Binary64).toRat * K) * P
              rw [Rat.mul_assoc, hKP, Rat.mul_one]
            have hqy : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
                absRat (S - t) * P := by
              rw [hq_SP, hyP]
              exact scale_dist S t
            have hqx : absRat (q - x.toRat) = absRat (S - X) * P := by
              rw [hq_SP, hx_eq_val]
              exact scale_dist S X
            rw [hqy, hqx]
            exact rat_mul_le_mul_right hPpos hab.1
      | true =>
        exact Rat.le_trans (Rat.le_of_lt hx_lt_q) (neg_dist_ge Ey my hEyfin hmy)
    · -- tie
      intro y hy hty
      unfold Binary64.Finite at hy
      cases y with | mk ys Ey my =>
      dsimp only at hy
      obtain ⟨hEyfin, hmy⟩ := hy
      cases ys with
      | false =>
        have hyfin : (⟨false, Ey, my⟩ : Binary64).Finite := ⟨hEyfin, hmy⟩
        by_cases hEyE : Ey = Efield
        · have hEy1 : 1 ≤ Ey := by omega
          have hyto : (⟨false, Ey, my⟩ : Binary64).toRat =
              ((2 ^ 52 + my : Nat) : Rat) * P := by
            rw [normal_toRat Ey my hEy1]
            have hexp : ((Ey : Nat) : Int) - 1075 = e - 52 := by rw [hEyE]; exact hEpow
            rw [hexp]
          have hYdist : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
              absRat (S - ((2 ^ 52 + my : Nat) : Rat)) * P := by
            rw [hq_SP, hyto]
            exact scale_dist S ((2 ^ 52 + my : Nat) : Rat)
          have hXdist : absRat (q - x.toRat) = absRat (S - X) * P := by
            rw [hq_SP, hx_eq_val]
            exact scale_dist S X
          have hEqP : absRat (S - ((2 ^ 52 + my : Nat) : Rat)) * P =
              absRat (S - X) * P := by
            rw [← hYdist, ← hXdist]
            exact hty
          have hEq : absRat (S - ((2 ^ 52 + my : Nat) : Rat)) =
              absRat (S - X) := rat_mul_cancel_right hPne hEqP
          have hEq' : absRat (S - ((2 ^ 52 + my : Nat) : Rat)) =
              absRat (S - ((2 ^ 52 + m_off : Nat) : Rat)) := hEq
          rcases normal_tie_aux (Q := Qoff) hDne hr_lt_D rfl hEq' with hmyeq | heven
          · left
            rw [hyto, hx_eq_val, hmyeq]
          · right
            exact hx_mant_even heven
        · by_cases hlt : Ey < Efield
          · exfalso
            have htoP := finite_nonneg_below_max (⟨false, Ey, my⟩ : Binary64) hyfin rfl hE1 hlt
            rw [← hK_E] at htoP
            let t : Rat := (⟨false, Ey, my⟩ : Binary64).toRat * K
            have htbound : t ≤ ((2 ^ 53 - 1 : Nat) : Rat) * halfP := htoP
            have hfar := normal_below_far (Q := Qoff) hDne hr_lt_D htbound
            have hyP : (⟨false, Ey, my⟩ : Binary64).toRat = t * P := by
              show (⟨false, Ey, my⟩ : Binary64).toRat =
                ((⟨false, Ey, my⟩ : Binary64).toRat * K) * P
              rw [Rat.mul_assoc, hKP, Rat.mul_one]
            have hqy : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
                absRat (S - t) * P := by
              rw [hq_SP, hyP]
              exact scale_dist S t
            have hqx : absRat (q - x.toRat) = absRat (S - X) * P := by
              rw [hq_SP, hx_eq_val]
              exact scale_dist S X
            have hEqP : absRat (S - t) * P = absRat (S - X) * P := by
              rw [← hqy, ← hqx]
              exact hty
            have hEqS : absRat (S - t) = absRat (S - X) :=
              rat_mul_cancel_right hPne hEqP
            have hbad := hfar
            rw [hEqS] at hbad
            exact Rat.lt_irrefl hbad
          · have hgt : Efield < Ey := by omega
            have htoP := finite_nonneg_above_min (⟨false, Ey, my⟩ : Binary64) hyfin rfl hE1 hgt
            rw [← hK_E] at htoP
            let t : Rat := (⟨false, Ey, my⟩ : Binary64).toRat * K
            have htge : ((2 ^ 53 : Nat) : Rat) ≤ t := htoP
            have hab := normal_above_ge (Q := Qoff) hDne hr_lt_D hQoff_lt htge
            have hyP : (⟨false, Ey, my⟩ : Binary64).toRat = t * P := by
              show (⟨false, Ey, my⟩ : Binary64).toRat =
                ((⟨false, Ey, my⟩ : Binary64).toRat * K) * P
              rw [Rat.mul_assoc, hKP, Rat.mul_one]
            have hqy : absRat (q - (⟨false, Ey, my⟩ : Binary64).toRat) =
                absRat (S - t) * P := by
              rw [hq_SP, hyP]
              exact scale_dist S t
            have hqx : absRat (q - x.toRat) = absRat (S - X) * P := by
              rw [hq_SP, hx_eq_val]
              exact scale_dist S X
            have hEqP : absRat (S - t) * P = absRat (S - X) * P := by
              rw [← hqy, ← hqx]
              exact hty
            have hEqS : absRat (S - t) = absRat (S - X) :=
              rat_mul_cancel_right hPne hEqP
            obtain ⟨hXeq, hteq⟩ := hab.2 hEqS
            have hXeq' : X = ((2 ^ 53 : Nat) : Rat) := hXeq
            left
            rw [hyP, hx_eq_val, hteq, hXeq']
      | true =>
        exfalso
        have hdist := neg_dist_ge Ey my hEyfin hmy
        have hstrict := rat_lt_le_trans hx_lt_q hdist
        have hbad := hty
        rw [hbad] at hstrict
        exact Rat.lt_irrefl hstrict
  refine ⟨hRne, ?_⟩
  rw [absRat_of_nonneg (Rat.le_of_lt hq)]
  exact hlt



end GlTF.Json

namespace GlTF.Json


theorem roundAbs_subnormal_spec {q : Rat} (hq : 0 < q) (hlt : q < roundThreshold)
    (he : ¬ (-1022 ≤ binadeIndex q)) :
    (let s := q * pow2 (1074 : Int)
     let p := ratFloorParts s
     let m := roundQuotRem p.1 p.2.1 p.2.2
     RoundsTo q (some (subnormalResult m))) := by
  intro s p m
  have hq1022 : q < pow2 (-1022 : Int) := by
    have hiff := binadeIndex_ge_neg1022 hq hlt
    have hnot : ¬ pow2 (-1022 : Int) ≤ q := by
      intro h; exact he (hiff.mpr h)
    exact Rat.not_le.mp hnot
  let P := pow2 (-1074 : Int)
  have hPpos : 0 < P := pow2_pos _
  have hPne : P ≠ 0 := by intro h; rw [h] at hPpos; exact Rat.lt_irrefl hPpos
  have hs_pos : 0 < s := Rat.mul_pos hq (pow2_pos (1074 : Int))
  have hs_lt : s < pow2 (52 : Int) := by
    have hmul := (Rat.mul_lt_mul_right (pow2_pos (1074 : Int))).mpr hq1022
    have hpow : pow2 (-1022 : Int) * pow2 (1074 : Int) = pow2 (52 : Int) := by
      rw [← pow2_add]; congr
    rw [hpow] at hmul
    exact hmul
  have hs_nonneg : 0 ≤ s := Rat.le_of_lt hs_pos
  have hdec := rat_floor_decomp (q := s) hs_nonneg
  have hQ_eq : p.1 = Nat.div s.num.toNat s.den := rfl
  have hr_eq : p.2.1 = Nat.mod s.num.toNat s.den := rfl
  have hD_eq : p.2.2 = s.den := rfl
  have hdecomp : s = (p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat) := by
    have := hdec.1
    rw [← hQ_eq, ← hr_eq, ← hD_eq] at this
    exact this
  have hr_lt_D : p.2.1 < p.2.2 := by
    have := hdec.2
    rw [← hr_eq, ← hD_eq] at this
    exact this
  have hDpos : 0 < p.2.2 := by
    rw [hD_eq]; exact s.den_pos
  have hDne : p.2.2 ≠ 0 := Nat.pos_iff_ne_zero.mp hDpos
  have hfrac_nonneg : 0 ≤ (p.2.1 : Rat) / (p.2.2 : Rat) := by
    have hden : 0 < (p.2.2 : Rat) := rat_natCast_pos hDne
    have hinv : 0 ≤ ((p.2.2 : Rat)⁻¹) := Rat.le_of_lt (Rat.inv_pos.mpr hden)
    exact Rat.mul_nonneg (rat_natCast_nonneg p.2.1) hinv
  have hQ_le_s : (p.1 : Rat) ≤ s := by
    have h := (Rat.add_le_add_left (c := (p.1 : Rat))).mpr hfrac_nonneg
    rw [Rat.add_zero] at h
    rw [hdecomp]
    exact h
  have pow2_52 : pow2 (52 : Int) = ((2 ^ 52 : Nat) : Rat) := by
    change pow2 (Int.ofNat 52) = ((2 ^ 52 : Nat) : Rat)
    exact pow2_eq_nat 52
  have hQ_lt : p.1 < 2 ^ 52 := by
    have hs_lt' : s < ((2 ^ 52 : Nat) : Rat) := by rwa [pow2_52] at hs_lt
    have hrat : (p.1 : Rat) < ((2 ^ 52 : Nat) : Rat) := rat_le_lt_trans hQ_le_s hs_lt'
    exact rat_natCast_lt_iff.mpr hrat
  have hm_le : m ≤ 2 ^ 52 := by
    have h1 := roundQuotRem_ge p.1 p.2.1 p.2.2
    have h2 := roundQuotRem_le p.1 p.2.1 p.2.2
    change roundQuotRem p.1 p.2.1 p.2.2 ≤ 2 ^ 52
    omega
  have hPinv : pow2 (1074 : Int) * P = 1 := by
    change pow2 (1074 : Int) * pow2 (-1074 : Int) = 1
    exact pow2_mul_neg 1074
  have hq_scaled : q = ((p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat)) * P := by
    have hqP : q = s * P := by
      show q = (q * pow2 (1074 : Int)) * P
      rw [Rat.mul_assoc, hPinv, Rat.mul_one]
    rw [hqP, hdecomp]
  have hxR : (subnormalResult m).toRat = (m : Rat) * P := by
    change (subnormalResult m).toRat = (m : Rat) * pow2 (-1074 : Int)
    exact subnormalResult_toRat hm_le
  have hnear_N : ∀ N : Nat,
      absRat (q - (N : Rat) * P) ≥ absRat (q - (m : Rat) * P) := by
    intro N
    rw [hq_scaled]
    exact subnormal_grid_nearest p.1 p.2.1 p.2.2 hDne hr_lt_D N
  have hnear_zero : absRat (q - 0) ≥ absRat (q - (m : Rat) * P) := by
    have h := hnear_N 0
    have hz : ((0 : Nat) : Rat) * P = 0 := by
      change (0 : Rat) * P = 0
      rw [Rat.zero_mul]
    rwa [hz] at h
  have tie_dist : ∀ N : Nat,
      absRat (q - (N : Rat) * P) = absRat (q - (m : Rat) * P) ->
      N = m ∨ m % 2 = 0 := by
    intro N htyN
    have hdist_eq : absRat (((p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat)) * P - (N : Rat) * P) =
        absRat (((p.1 : Rat) + (p.2.1 : Rat) / (p.2.2 : Rat)) * P - (m : Rat) * P) := by
      rw [← hq_scaled]
      exact htyN
    have htrN := dist_transport p.1 N p.2.1 p.2.2 P hPpos hDne
    have htrM := dist_transport p.1 m p.2.1 p.2.2 P hPpos hDne
    have hfac_ne : P / (p.2.2 : Rat) ≠ 0 :=
      rat_div_ne_zero hPne (rat_natCast_ne_zero hDne)
    rw [htrN, htrM] at hdist_eq
    have hcast : ((absDiff (N * p.2.2) (p.1 * p.2.2 + p.2.1) : Nat) : Rat) =
        ((absDiff (m * p.2.2) (p.1 * p.2.2 + p.2.1) : Nat) : Rat) :=
      rat_mul_cancel_right hfac_ne hdist_eq
    have habsEq : absDiff (N * p.2.2) (p.1 * p.2.2 + p.2.1) =
        absDiff (m * p.2.2) (p.1 * p.2.2 + p.2.1) := rat_natCast_inj hcast
    exact subnormal_tie_aux hr_lt_D rfl habsEq
  have hx_fin : (subnormalResult m).Finite := subnormalResult_finite hm_le
  have hq_nonneg : 0 ≤ q := Rat.le_of_lt hq
  have habsq : absRat q = q := absRat_of_nonneg hq_nonneg
  refine ⟨⟨hx_fin, ?_, ?_⟩, ?_⟩
  · intro y hy
    cases y with | mk ysign E my =>
      cases ysign with
      | false =>
        obtain ⟨N, hN⟩ := finite_nonneg_scaled_1074 ⟨false, E, my⟩ hy rfl
        rw [hN, hxR]
        exact hnear_N N
      | true =>
        have hypos_fin : (⟨false, E, my⟩ : Binary64).Finite := hy
        obtain ⟨N, hN⟩ := finite_nonneg_scaled_1074 ⟨false, E, my⟩ hypos_fin rfl
        have hneg : (⟨true, E, my⟩ : Binary64).toRat = -((N : Rat) * P) := by
          have hflip := Binary64.toRat_neg (⟨false, E, my⟩ : Binary64)
          rw [hN] at hflip
          exact hflip
        rw [hneg, hxR]
        have hNP_nonneg : 0 ≤ (N : Rat) * P :=
          Rat.mul_nonneg (rat_natCast_nonneg N) (Rat.le_of_lt hPpos)
        have hnegpos : q - -((N : Rat) * P) = q + (N : Rat) * P := by
          rw [Rat.sub_eq_add_neg, Rat.neg_neg]
        have hsum_nonneg : 0 ≤ q + (N : Rat) * P := Rat.add_nonneg hq_nonneg hNP_nonneg
        rw [hnegpos, absRat_of_nonneg hsum_nonneg]
        rw [show q - 0 = q by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]] at hnear_zero
        rw [absRat_of_nonneg hq_nonneg] at hnear_zero
        have hmono : q ≤ q + (N : Rat) * P := by
          have h := (Rat.add_le_add_left (c := q)).mpr hNP_nonneg
          rwa [Rat.add_zero] at h
        exact Rat.le_trans hnear_zero hmono
  · intro y hy hty
    cases y with | mk ysign E my =>
      cases ysign with
      | false =>
        obtain ⟨N, hN⟩ := finite_nonneg_scaled_1074 ⟨false, E, my⟩ hy rfl
        have hty' : absRat (q - (N : Rat) * P) = absRat (q - (m : Rat) * P) := by
          rw [hN] at hty
          rwa [hxR] at hty
        have hres := tie_dist N hty'
        rcases hres with hNm | heven
        · left
          rw [hN, hxR, hNm]
        · right
          exact subnormalResult_mant_even heven
      | true =>
        have hypos_fin : (⟨false, E, my⟩ : Binary64).Finite := hy
        obtain ⟨N, hN⟩ := finite_nonneg_scaled_1074 ⟨false, E, my⟩ hypos_fin rfl
        have hneg : (⟨true, E, my⟩ : Binary64).toRat = -((N : Rat) * P) := by
          have hflip := Binary64.toRat_neg (⟨false, E, my⟩ : Binary64)
          rw [hN] at hflip
          exact hflip
        have hNP_nonneg : 0 ≤ (N : Rat) * P :=
          Rat.mul_nonneg (rat_natCast_nonneg N) (Rat.le_of_lt hPpos)
        have hdist_y : absRat (q - -((N : Rat) * P)) = q + (N : Rat) * P := by
          have hnegpos : q - -((N : Rat) * P) = q + (N : Rat) * P := by
            rw [Rat.sub_eq_add_neg, Rat.neg_neg]
          rw [hnegpos]
          exact absRat_of_nonneg (Rat.add_nonneg hq_nonneg hNP_nonneg)
        have hty' : q + (N : Rat) * P = absRat (q - (m : Rat) * P) := by
          rw [hneg, hxR] at hty
          rw [hdist_y] at hty
          exact hty
        have hle_q : absRat (q - (m : Rat) * P) ≤ q := by
          rw [show q - 0 = q by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]] at hnear_zero
          rwa [absRat_of_nonneg hq_nonneg] at hnear_zero
        have hle : q + (N : Rat) * P ≤ q := by rw [hty']; exact hle_q
        have hNP_zero : (N : Rat) * P = 0 := by
          by_cases hz : (N : Rat) * P = 0
          · exact hz
          · exfalso
            have hpos : 0 < (N : Rat) * P :=
              Rat.lt_of_le_of_ne hNP_nonneg (Ne.symm hz)
            have hlt := (Rat.add_lt_add_left (c := q)).mpr hpos
            rw [Rat.add_zero] at hlt
            exact Rat.lt_irrefl (rat_lt_le_trans hlt hle)
        have hN0 : N = 0 := by
          by_cases hN0 : N = 0
          · exact hN0
          · exfalso
            have hNc : (N : Rat) ≠ 0 := rat_natCast_ne_zero hN0
            rcases Rat.mul_eq_zero.mp hNP_zero with h1 | h2
            · exact hNc h1
            · exact hPne h2
        have hyzero : (⟨true, E, my⟩ : Binary64).toRat = 0 := by
          rw [hneg, hN0]
          change -(((0 : Nat) : Rat) * P) = 0
          rw [show ((0 : Nat) : Rat) = (0 : Rat) from rfl, Rat.zero_mul, Rat.neg_zero]
        have hty0 : absRat (q - ((0 : Nat) : Rat) * P) = absRat (q - (m : Rat) * P) := by
          have hy0 : ((0 : Nat) : Rat) * P = 0 := by
            change (0 : Rat) * P = 0
            rw [Rat.zero_mul]
          rw [hy0]
          rw [hyzero] at hty
          rwa [hxR] at hty
        have hres := tie_dist 0 hty0
        rcases hres with h0m | heven
        · left
          have hm0 : m = 0 := h0m.symm
          rw [hyzero, hxR, hm0]
          change (0 : Rat) = ((0 : Nat) : Rat) * P
          rw [show ((0 : Nat) : Rat) = (0 : Rat) from rfl, Rat.zero_mul]
        · right
          exact subnormalResult_mant_even heven
  · rw [habsq]
    exact hlt


end GlTF.Json

namespace GlTF.Json


theorem roundThreshold_pos : 0 < roundThreshold := by
  unfold roundThreshold
  have hA : 0 < ((2 ^ 53 - 1 : Nat) : Rat) := by
    apply rat_natCast_pos
    decide
  have h1 : 0 < pow2 (971 : Int) := pow2_pos _
  have h2 : 0 < pow2 (970 : Int) := pow2_pos _
  have hm : 0 < ((2 ^ 53 - 1 : Nat) : Rat) * pow2 (971 : Int) := Rat.mul_pos hA h1
  have hle : ((2 ^ 53 - 1 : Nat) : Rat) * pow2 (971 : Int) ≤
      ((2 ^ 53 - 1 : Nat) : Rat) * pow2 (971 : Int) + pow2 (970 : Int) := by
    have h := (Rat.add_le_add_left (c := ((2 ^ 53 - 1 : Nat) : Rat) * pow2 (971 : Int))).mpr
      (Rat.le_of_lt h2)
    rwa [Rat.add_zero] at h
  exact rat_lt_le_trans hm hle

theorem roundAbsBinary64_spec {q : Rat} (hq : 0 ≤ q) :
    RoundsTo q (roundAbsBinary64 q) := by
  by_cases hqz : q = 0
  · subst q
    unfold roundAbsBinary64
    rw [if_pos rfl]
    refine ⟨isRNE_exact 0 ⟨false, 0, 0⟩ ⟨by decide, by decide⟩ zero_toRat.symm, ?_⟩
    rw [absRat_zero]
    exact roundThreshold_pos
  · have hqpos : 0 < q := Rat.lt_of_le_of_ne hq (Ne.symm hqz)
    by_cases hthr : roundThreshold ≤ q
    · unfold roundAbsBinary64
      rw [if_neg hqz, if_pos hthr]
      rw [roundsTo_none_iff, absRat_of_nonneg hq]
      exact hthr
    · have hlt : q < roundThreshold := Rat.not_le.mp hthr
      unfold roundAbsBinary64
      rw [if_neg hqz, if_neg hthr]
      dsimp only
      by_cases hge : -1022 ≤ binadeIndex q
      · rw [if_pos hge]
        have hpow : pow2 (-1022 : Int) ≤ q := (binadeIndex_ge_neg1022 hqpos hlt).mp hge
        have hnorm := roundAbs_normal_spec hqpos hlt hpow
        dsimp only at hnorm
        split
        · rename_i hm
          have hnorm_carry : RoundsTo q
              (some ⟨false, (binadeIndex q + 1 + 1023).toNat, 0⟩) := by
            have hh := hnorm
            rw [hm] at hh
            rw [if_pos rfl] at hh
            exact hh
          split
          · rename_i hguard
            exfalso
            have hfin : (⟨false, (binadeIndex q + 1 + 1023).toNat, 0⟩ : Binary64).Finite :=
              hnorm_carry.1.1
            unfold Binary64.Finite at hfin
            have hlt2047 : (binadeIndex q + 1 + 1023).toNat < 2047 := hfin.1
            have he_le : binadeIndex q ≤ 1023 := (binadeIndex_range q).2
            have he : binadeIndex q = 1023 := by omega
            have hpos : (0 : Int) ≤ binadeIndex q + 1 + 1023 := by omega
            have hto : (((binadeIndex q + 1 + 1023).toNat : Nat) : Int) =
                binadeIndex q + 1 + 1023 := Int.toNat_of_nonneg hpos
            omega
          · exact hnorm_carry
        · rename_i hm
          have hnorm_noncarry : RoundsTo q
              (some ⟨false, (binadeIndex q + 1023).toNat,
                (roundQuotRem (ratFloorParts (q * pow2 ((52 : Int) - (binadeIndex q : Int)))).1
                  (ratFloorParts (q * pow2 ((52 : Int) - (binadeIndex q : Int)))).2.1
                  (ratFloorParts (q * pow2 ((52 : Int) - (binadeIndex q : Int)))).2.2) % 2 ^ 52⟩) := by
            have hh := hnorm
            rw [if_neg hm] at hh
            exact hh
          exact hnorm_noncarry
      · rw [if_neg hge]
        have hsub := roundAbs_subnormal_spec hqpos hlt hge
        dsimp only at hsub
        unfold subnormalResult at hsub
        split
        · rename_i hm0
          have hh := hsub
          rw [if_pos hm0] at hh
          exact hh
        · rename_i hm0
          split
          · rename_i hm52
            have hh := hsub
            rw [if_neg hm0, if_pos hm52] at hh
            exact hh
          · rename_i hm52
            have hh := hsub
            rw [if_neg hm0, if_neg hm52] at hh
            exact hh


end GlTF.Json

namespace GlTF.Json


theorem roundToBinary64_sign_false {q : Rat} {x : Binary64}
    (h : roundAbsBinary64 q = some x) : x.sign = false := by
  unfold roundAbsBinary64 at h
  split at h
  · injection h with hx; subst x; rfl
  · split at h
    · cases h
    · try dsimp only at h
      split at h
      · try dsimp only at h
        split at h
        · try dsimp only at h
          split at h
          · cases h
          · injection h with hx; subst x; rfl
        · injection h with hx; subst x; rfl
      · try dsimp only at h
        split at h
        · injection h with hx; subst x; rfl
        · split at h
          · injection h with hx; subst x; rfl
          · injection h with hx; subst x; rfl

theorem absRat_abs (a : Rat) : absRat (absRat a) = absRat a :=
  absRat_of_nonneg (absRat_nonneg a)

theorem neg_absRat_of_neg {q : Rat} (h : q < 0) : q = -absRat q := by
  unfold absRat
  rw [if_pos h, Rat.neg_neg]

theorem roundToBinary64_spec (q : Rat) : RoundsTo q (roundToBinary64 q) := by
  unfold roundToBinary64
  dsimp only
  generalize h : roundAbsBinary64 (absRat q) = o
  cases o with
  | none =>
    have hs := roundAbsBinary64_spec (absRat_nonneg q)
    rw [h, roundsTo_none_iff] at hs
    rw [roundsTo_none_iff, ← absRat_abs q]
    exact hs
  | some x =>
    dsimp only
    have hs := roundAbsBinary64_spec (absRat_nonneg q)
    rw [h] at hs
    by_cases hneg : q < 0
    · rw [if_pos hneg]
      have hqR : q = -absRat q := neg_absRat_of_neg hneg
      rw [hqR]
      refine ⟨?_, ?_⟩
      · have hnegR := IsRNE_neg hs.1
        simpa [roundToBinary64_sign_false h] using hnegR
      · have h2 := hs.2
        rw [absRat_neg, absRat_abs]
        rw [absRat_abs] at h2
        exact h2
    · rw [if_neg hneg]
      have hq0 : 0 ≤ q := Rat.not_lt.mp hneg
      have hqabs : absRat q = q := absRat_of_nonneg hq0
      rwa [hqabs] at hs

theorem roundToBinary64_some {q : Rat} {x : Binary64}
    (h : roundToBinary64 q = some x) : RoundsTo q (some x) := by
  have hs := roundToBinary64_spec q
  rw [h] at hs
  exact hs

theorem roundToBinary64_none {q : Rat}
    (h : roundToBinary64 q = none) : RoundsTo q none := by
  have hs := roundToBinary64_spec q
  rw [h] at hs
  exact hs

theorem floor_part_le {q : Rat} (hq : 0 ≤ q) :
    Nat.mod q.num.toNat q.den ≤ q.den :=
  Nat.le_of_lt (rat_floor_decomp hq).2

theorem rat_decomp {q : Rat} (hq : 0 ≤ q) :
    q = (((Nat.div q.num.toNat q.den : Nat) : Rat) +
          ((Nat.mod q.num.toNat q.den : Nat) : Rat) / (q.den : Rat)) ∧
    Nat.mod q.num.toNat q.den < q.den :=
  rat_floor_decomp hq


end GlTF.Json
