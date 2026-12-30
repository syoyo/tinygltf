import GlTF.C.Proofs.T7DtoaParse
import GlTF.C.Proofs.T7DtoaTrim

/-! Decimal exponent bookkeeping from the normalized ratio through
    the last carry. The trailing nines and the all-nines carry share
    the same power-of-ten correction. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.Json
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

def unit (x : Binary64) := pow2 ((max x.exp 1 : Nat) - (1023 : Int) - 52)

def Scaled (x : Binary64) (den s : Nat) (e : Int) :=
  (den : Rat) * unit x = ((4*s : Nat) : Rat) * pow10 e

variable {x : Binary64} {den s k : Nat} {e : Int} {z : Result}

theorem Scaled.lower (h : Scaled x den s e) : Scaled x den (10*s) (e-1) := by
  have eq := pow10_add_nat (e-1) 1
  rw [show e-1+(↑(1 : Nat) : Int) = e by omega,Nat.pow_one] at eq
  unfold Scaled at *
  rw [h,← eq,show 4*(10*s) = 4*s*10 by omega,Rat.natCast_mul (4*s) 10,Rat.mul_assoc]

theorem Scaled.raise (h : Scaled x den s e) : Scaled x (10*den) s (e+1) := by
  have eq := pow10_add_nat e 1
  rw [Nat.pow_one,show ((1 : Nat) : Int) = 1 by rfl] at eq
  unfold Scaled at *
  rw [Rat.natCast_mul,Rat.mul_assoc,h,← eq]
  ac_rfl

theorem Scaled.emit (h : Scaled x den s e) (steps : z.scaled * 10 = s * 10^k) (hk : 0 < k) :
    Scaled x den z.scaled (e+1-k) := by
  have scale : z.scaled = s * 10^(k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 10)
    rw [steps,Nat.mul_assoc,← Nat.pow_succ,show (k-1).succ = k by omega]
  have eq := pow10_add_nat (e+1-k) (k-1)
  rw [show e+1-(k : Int)+↑(k-1) = e by omega] at eq
  unfold Scaled at *
  rw [h,scale,← Nat.mul_assoc,Rat.natCast_mul (4*s) (10^(k-1)),Rat.mul_assoc,eq]

theorem Scaled.decimal (h : Scaled x den z.scaled e) (pos : 0 < z.scaled) :
    decimalValue x.sign (coeff z.digits) (e+z.zeros) =
      (if x.sign then -magnitude x den z else magnitude x den z) := by
  have nz := rat_ne_zero_of_pos (Rat.natCast_pos.mpr (show 0 < 4*z.scaled by omega))
  have eq : magnitude x den z = (coeff z.digits : Rat) * pow10 (e+z.zeros) := by
    unfold magnitude gridValue
    rw [← pow10_add_nat,Rat.natCast_mul,Rat.natCast_mul]
    apply rat_mul_cancel_right nz
    rw [Rat.mul_assoc _ (pow2 _) _,Rat.mul_comm (pow2 _),← Rat.mul_assoc,Rat.div_mul_cancel nz]
    change _ * unit x = _
    rw [Rat.mul_assoc _ (den : Rat),h]
    ac_rfl
  rw [eq,decimalValue]
  split
  · simp [Rat.neg_mul]
  · simp

/-- For a normalized nonzero binary64, the exact digit loop produces
    a coefficient of at most 17 digits and a signed decimal exponent.
    Every JSON spelling with that exact value meets the parser contract. -/
theorem finite_decimal (finite : x.Finite) (pos : 0 < den)
    (norm : den ≤ 4 * significand x * s) (small : 4 * significand x * s < 10*den)
    (scaled : Scaled x den s e) :
    ∃ z k, emit x den 17 (4 * significand x * s) s [] = some z ∧
      z.digits.length ≤ k ∧ 1 ≤ k ∧ k ≤ 17 ∧
      ∀ t n, parseNumber t = some (n,[]) →
        n.exactValue = decimalValue x.sign (coeff z.digits) (e+1-k+z.zeros) → Write.FmtOk t x := by
  obtain ⟨k,steps,hk,limit⟩ := finite_count x finite pos norm
  have hs : 0 < s := by
    cases s
    · simp at norm; omega
    · omega
  have p : 0 < significand x := by
    by_cases zero : significand x = 0
    · simp [zero] at norm; omega
    omega
  obtain ⟨z,run,out,mul,len⟩ := emit_correct pos small hs (ds := []) (by simp)
    (x := x) (by simp [coeff]) steps
  refine ⟨z,k,run,by simpa using len,hk,limit,?_⟩
  intro t n parse exactValue
  exact out.fmtOk finite p parse (exactValue.trans ((scaled.emit mul hk).decimal out.positive))

/-- Before the decimal estimate the two powers of two represent the
    scale and the denominator. The numerator is four times the binary
    significand so even the smaller lower margin is integral. -/
theorem initial {u v : Nat}
    (balance : (u : Int) - v = (max x.exp 1 : Nat) - (1077 : Int)) :
    Scaled x (2^v) (2^u) 0 := by
  unfold Scaled unit
  rw [pow10_zero,Rat.mul_one,show 4*2^u = 2^(2+u) by rw [Nat.pow_add],
    ← pow2_natCast_eq,← pow2_natCast_eq,← pow2_add]
  congr 1
  omega

theorem applyPos {k : Nat} (h : Scaled x den s 0) :
    Scaled x (den * 10^k) s (Int.ofNat k) := by
  unfold Scaled at *
  rw [pow10_zero,Rat.mul_one] at h
  rw [pow10_ofNat,Rat.natCast_mul,← h]
  ac_rfl

theorem applyNeg {k : Nat} (h : Scaled x den s 0) :
    Scaled x den (s * 10^k) (-(k : Int)) := by
  unfold Scaled at *
  have pow := pow10_add_nat (-(k : Int)) k
  rw [show -(k : Int) + k = 0 by omega,pow10_zero] at pow
  rw [h,pow10_zero,← Nat.mul_assoc,Rat.natCast_mul (4*s) _,Rat.mul_assoc,pow]

structure Normal (x : Binary64) where
  den : Nat
  scale : Nat
  exponent : Int
  pos : 0 < den
  low : den ≤ 4 * significand x * scale
  high : 4 * significand x * scale < 10*den
  scaled : Scaled x den scale exponent
  bound : den ≤ 10 * 2^1076

def correctEstimate (h : Scaled x den s e) (pos : 0 < den) (cap : den ≤ 2^1076)
    (lo : den ≤ 10*(4*significand x*s)) (hi : 4*significand x*s < 20*den) : Normal x :=
  if low : 4*significand x*s < den then
    ⟨den,10*s,e-1,pos,by rw [Nat.mul_left_comm]; exact lo,by rw [Nat.mul_left_comm]; omega,h.lower,by omega⟩
  else if high : 4*significand x*s ≥ 10*den then
    ⟨10*den,s,e+1,by omega,high,by omega,h.raise,by omega⟩
  else ⟨den,s,e,pos,by omega,by omega,h,by omega⟩

def prepare (finite : x.Finite) (p : 0 < significand x) : Normal x := by
  let m := significand x
  let u := max x.exp 1 - 1077
  let v := 1077 - max x.exp 1
  let j := m.log2 + 2 + u
  have start : Scaled x (2^v) (2^u) 0 := initial (by unfold u v; omega)
  have size : m < 2^53 := by
    have := finite.2
    unfold m significand; split <;> omega
  have nz : m ≠ 0 := Nat.ne_of_gt p
  have l := Nat.log2_self_le nz
  have high := Nat.lt_log2_self (n := m)
  have bits := (Nat.log2_lt nz).mpr size
  have lo : 2^j ≤ 4*m*2^u := by
    unfold j
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm 4 m]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 l)
  have hi : 4*m*2^u < 2^(j+1) := by
    rw [show j+1 = m.log2+1+2+u by unfold j; omega,Nat.pow_add,Nat.pow_add _ (m.log2+1),
      Nat.mul_comm 4 m]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right high (by decide)) (Nat.pow_pos (by decide))
  have he := finite.1
  have pos : 0 < 2^v := Nat.pow_pos (by decide)
  by_cases plus : v ≤ j
  · let k := j-v
    have sum : j = v+k := by unfold k; omega
    have lim : k ≤ 1023 := by unfold k j u v; omega
    rw [sum,Nat.pow_add] at lo
    rw [sum,Nat.add_assoc,Nat.pow_add] at hi
    have pair := scale_pos lim lo hi
    have cap : 2^v * 10^estimate k ≤ 2^1076 := by
      apply Nat.le_trans pair.1
      apply Nat.le_trans (Nat.le_of_lt hi)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold k j u; omega)
    exact correctEstimate (applyPos (k := estimate k) start)
      (Nat.mul_pos pos (Nat.pow_pos (by decide))) cap (by have := pair.1; change _ ≤ 10*(4*m*2^u); omega) pair.2
  · let k := v-j
    have sum : v = j+k := by unfold k; omega
    have lim : k ≤ 1074 := by unfold k j u v; omega
    have lower : 2^v ≤ 4*m*2^u * 2^k := by
      rw [sum,Nat.pow_add]
      exact Nat.mul_le_mul_right _ lo
    have upper : 4*m*2^u * 2^k < 2*2^v := by
      rw [sum,Nat.pow_add,Nat.mul_comm 2 (2^j * 2^k),Nat.mul_assoc (2^j) (2^k) 2,Nat.mul_comm (2^k) 2,← Nat.mul_assoc (2^j) 2 (2^k)]
      rw [Nat.pow_succ] at hi
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide))
    have pair := scale_neg lim lower upper
    apply correctEstimate (applyNeg (k := estimate k) start) pos
    · exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)
    · rw [← Nat.mul_assoc (4*significand x) (2^u)]; exact pair.1
    · rw [← Nat.mul_assoc]
      exact Nat.lt_trans pair.2 (by omega)


/-- Deterministic witnesses of the digit count and emitted result for a
    finite binary64. These make the formatter token independent of the
    caller memory and destination block. -/
noncomputable def normalK (x : Binary64) (finite : x.Finite)
    (p : 0 < significand x) : Nat :=
  Classical.choose (finite_count x finite
    (prepare finite p).pos (prepare finite p).low)

theorem normalK_spec (x : Binary64) (finite : x.Finite) (p : 0 < significand x) :
    count (prepare finite p).den (even x) (asymmetric x) 17
        (4 * significand x * (prepare finite p).scale)
        (margin x (prepare finite p).scale) = some (normalK x finite p) ∧
      1 ≤ normalK x finite p ∧ normalK x finite p ≤ 17 :=
  Classical.choose_spec (finite_count x finite
    (prepare finite p).pos (prepare finite p).low)

noncomputable def normalZ (x : Binary64) (finite : x.Finite)
    (p : 0 < significand x) : Result :=
  Classical.choose (finite_emit (x := x) finite
    (prepare finite p).pos (prepare finite p).low (prepare finite p).high)

theorem normalZ_spec (x : Binary64) (finite : x.Finite) (p : 0 < significand x) :
    emit x (prepare finite p).den 17
        (4 * significand x * (prepare finite p).scale) (prepare finite p).scale [] =
      some (normalZ x finite p) ∧
    Output x (prepare finite p).den (normalZ x finite p) ∧
    (normalZ x finite p).digits.length ≤ 17 :=
  Classical.choose_spec (finite_emit (x := x) finite
    (prepare finite p).pos (prepare finite p).low (prepare finite p).high)

theorem coeff_lt_pow10 : ∀ (ds : List Nat), (∀ d ∈ ds, d < 10) →
    coeff ds < 10 ^ ds.length
  | [], _ => by decide
  | d :: ds, good => by
    have hd := good d (by simp)
    have prev := coeff_lt_pow10 ds (fun i h => good i (by simp [h]))
    rw [coeff, List.length_cons, Nat.pow_succ]
    omega

theorem normalZ_nz (x : Binary64) (finite : x.Finite) (p : 0 < significand x) :
    coeff (normalZ x finite p).digits % 10 ≠ 0 :=
  emit_nonzero (x := x) (prepare finite p).pos (prepare finite p).high (by simp)
    (Or.inl (prepare finite p).low) (normalZ_spec x finite p).1

theorem normalZ_cap (x : Binary64) (finite : x.Finite) (p : 0 < significand x) :
    coeff (normalZ x finite p).digits < 10^17 := by
  have lt := coeff_lt_pow10 _ (normalZ_spec x finite p).2.1.valid
  have len := (normalZ_spec x finite p).2.2
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) len)

/-- The complete exact-integer calculation needs only finiteness and a
    nonzero significand. The spelling premise isolates the byte layout. -/
theorem binary64_decimal (finite : x.Finite) (p : 0 < significand x) :
    let init := prepare finite p
    ∃ z k, emit x init.den 17 (4 * significand x * init.scale) init.scale [] = some z ∧
      z.digits.length ≤ k ∧ 1 ≤ k ∧ k ≤ 17 ∧
      ∀ t n, parseNumber t = some (n,[]) →
        n.exactValue = decimalValue x.sign (coeff z.digits) (init.exponent+1-k+z.zeros) →
        Write.FmtOk t x := by
  intro init
  exact finite_decimal finite init.pos init.low init.high init.scaled

/-- A uniform envelope for the initial dividend, ten times the denominator,
    and the shifted margins through all 17 digit positions. -/
theorem Normal.capacity (init : Normal x) (i : Nat) (steps : i ≤ 17) :
    10 * init.den < 2^1200 ∧
    4 * significand x * init.scale < 2^1200 ∧
    2 * margin x init.scale * 10^i < 2^1200 := by
  have size := init.high
  have pos := init.pos
  have limit := init.bound
  have cap : 10 * init.den < 2^1200 := by omega
  have nz : 0 < significand x := by
    by_cases zero : significand x = 0
    · have := init.low; simp [zero] at this; omega
    omega
  have m : 2 * margin x init.scale ≤ 100 * 2^1076 := by
    have mul := Nat.mul_le_mul_right init.scale (show 4 ≤ 4 * significand x by omega)
    unfold margin
    split <;> omega
  exact ⟨cap,by omega,Nat.lt_of_le_of_lt (Nat.mul_le_mul m
    (Nat.pow_le_pow_right (by decide : 0 < 10) steps)) (by decide)⟩

end GlTF.C.Proofs.DtoaDigits
