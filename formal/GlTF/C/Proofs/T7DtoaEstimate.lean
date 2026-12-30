import GlTF.C.Proofs.T7DtoaAdjust
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def binaryExp (x : Binary64) : Int := ↑(max x.exp 1) - 1077
def decimalExp (x : Binary64) : Int :=
  ((binaryExp x + 2 + (significand x).log2) * 30103).tdiv 100000

def rawScale (x : Binary64) := 2^(binaryExp x).toNat * 10^(-(decimalExp x)).toNat
def rawDen (x : Binary64) := 2^(-(binaryExp x)).toNat * 10^(decimalExp x).toNat
def lower (r d : Nat) := if r < d then 10*r else r
def adjusted (r d : Nat) (e : Int) :=
  let first := if r < d then e-1 else e
  if lower r d ≥ 10*d then first+1 else first

def MatchesInit {x : Binary64} (z : Normal x) (s d : Nat) (e : Int) :=
  let r := 4*significand x*s
  z.scale = (if r < d then 10*s else s) ∧
  z.den = (if lower r d ≥ 10*d then 10*d else d) ∧
  z.exponent = adjusted r d e

theorem matches_correct {x : Binary64} {s d : Nat} {e : Int} (h : Scaled x d s e)
    (pos cap lo hi) : MatchesInit (correctEstimate h pos cap lo hi) s d e := by
  unfold MatchesInit correctEstimate adjusted lower
  dsimp only
  split
  · rename_i t
    simp [show ¬10*(4*significand x*s) ≥ 10*d by omega]
  · rename_i t
    split <;> simp_all

theorem exp_range {x : Binary64} (finite : x.Finite) (p : 0 < significand x) :
    -1076 ≤ binaryExp x ∧ binaryExp x ≤ 969 ∧
    (significand x).log2 < 53 ∧ -324 ≤ decimalExp x ∧ decimalExp x ≤ 308 := by
  have size : significand x < 2^53 := by
    have := finite.2
    unfold significand; split <;> omega
  have bits := (Nat.log2_lt (Nat.ne_of_gt p)).mpr size
  have he := finite.1
  unfold decimalExp binaryExp
  generalize eq : (↑(max x.exp 1) - (1077 : Int) + 2 + (significand x).log2) = z
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast] at eq; change _ ∧ _ ∧ _ ∧ -324 ≤ (↑(n*30103/100000 : Nat) : Int) ∧ (↑(n*30103/100000 : Nat) : Int) ≤ 308; omega
  | negSucc n => rw [Int.negSucc_eq,Int.neg_mul,Int.neg_tdiv]; change _ ∧ _ ∧ _ ∧ -324 ≤ -(↑((n+1)*30103/100000 : Nat) : Int) ∧ -(↑((n+1)*30103/100000 : Nat) : Int) ≤ 308; omega

theorem prepare_matches {x : Binary64} (finite : x.Finite) (p : 0 < significand x) :
    MatchesInit (prepare finite p) (rawScale x) (rawDen x) (decimalExp x) := by
  let u := max x.exp 1 - 1077
  let v := 1077 - max x.exp 1
  let j := (significand x).log2 + 2 + u
  have up : (binaryExp x).toNat = u := by unfold binaryExp u; omega
  have down : (-(binaryExp x)).toNat = v := by unfold binaryExp v; omega
  have delta : binaryExp x + 2 + (significand x).log2 = (j : Int) - v := by
    unfold binaryExp j u v; omega
  unfold rawScale rawDen
  rw [up,down]
  unfold prepare
  dsimp only
  split
  · rename_i plus
    change v ≤ j at plus
    have eq : decimalExp x = (estimate (j-v) : Int) := by
      unfold decimalExp estimate
      rw [delta,← Int.ofNat_sub plus]
      rfl
    rw [eq,show (-(estimate (j-v) : Int)).toNat = 0 by omega,
      Int.toNat_natCast,Nat.pow_zero,Nat.mul_one]
    exact matches_correct _ _ _ _ _
  · rename_i minus
    change ¬ v ≤ j at minus
    have eq : decimalExp x = -(estimate (v-j) : Int) := by
      unfold decimalExp estimate
      rw [delta,show (j : Int) - v = -((v-j : Nat) : Int) by omega]
      rw [Int.neg_mul,Int.neg_tdiv]; rfl
    rw [eq,Int.neg_neg,Int.toNat_natCast,show (-(estimate (v-j) : Int)).toNat = 0 by omega,
      Nat.pow_zero,Nat.mul_one]
    exact matches_correct _ _ _ _ _

end GlTF.C.Proofs.DtoaDigits
