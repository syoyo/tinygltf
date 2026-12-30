import GlTF.C.Proofs.T7DtoaDecimal

/-! A total reference formatter for the writer contract. Always include
    an exponent so that signed zero uses the real-number parser. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.Json GlTF.Write GlTF.FromJson
set_option maxHeartbeats 3000000

def exponent (e : Int) : GlTF.Bytes :=
  101 :: (if e < 0 then 45 else 43) :: natDigits e.natAbs

def spell (negative : Bool) (m : Nat) (e : Int) : GlTF.Bytes :=
  (if negative then [45] else []) ++ natDigits m ++ exponent e

def lexeme (negative : Bool) (m : Nat) (e : Int) : NumberLexeme :=
  ⟨negative,natDigits m,none,some (decide (0 ≤ e)),some (natDigits e.natAbs)⟩

theorem scanExponent (e : Int) :
    parseFracExp (exponent e) =
      some (none,some (decide (0 ≤ e)),some (natDigits e.natAbs),[]) := by
  obtain ⟨all,_,ne,_⟩ := natDigits_spec e.natAbs
  have scan := takeDigits_run all (rest := []) (.inl rfl)
  rw [List.append_nil] at scan
  by_cases neg : e < 0
  · simp [exponent,neg,show ¬ 0 ≤ e by omega,parseFracExp,parseExp,expAfterSign,scan,ne]
  · simp [exponent,neg,show 0 ≤ e by omega,parseFracExp,parseExp,expAfterSign,scan,ne]

theorem stopExponent (ds : GlTF.Bytes) (all : ds.all isDigit = true) (e : Int) :
    takeDigits (ds ++ exponent e) = (ds,exponent e) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp [takeDigits,all.1,ih all.2]

theorem spell_parse (neg : Bool) (m : Nat) (e : Int) :
    parseNumber (spell neg m e) = some (lexeme neg m e,[]) := by
  obtain ⟨all,_,ne,form⟩ := natDigits_spec m
  have h : numAfter neg (natDigits m ++ exponent e) = some (lexeme neg m e,[]) := by
    unfold lexeme
    rcases form with ⟨_,eq⟩|⟨_,nz⟩
    · rw [eq]; simp [numAfter,scanExponent]
    cases h : natDigits m with
    | nil => contradiction
    | cons d ds =>
      rw [h] at nz all
      have hd : d ≠ 48 := by simpa using nz
      simp only [List.all_cons,Bool.and_eq_true] at all
      simp [numAfter,hd,all.1,stopExponent ds all.2,scanExponent]
  cases neg with
  | true => exact h
  | false =>
    cases eq : natDigits m with
    | nil => contradiction
    | cons d ds =>
      rw [eq] at h all
      have hd : d ≠ 45 := by rintro rfl; simp [isDigit] at all
      simpa [spell,parseNumber,hd,eq] using h

theorem spell_exact (neg : Bool) (m : Nat) (e : Int) :
    (lexeme neg m e).exactValue = decimalValue neg m e := by
  have he : (lexeme neg m e).exp10 = e := by
    simp [NumberLexeme.exp10,lexeme,(natDigits_spec e.natAbs).2.1]
    split <;> omega
  rw [NumberLexeme.exactValue,he]
  simp [NumberLexeme.mantissa,NumberLexeme.allDigits,lexeme,(natDigits_spec m).2.1]

def reference (x : Binary64) : GlTF.Bytes :=
  if finite : x.exp < 2047 ∧ x.mant < 2^52 then
    if p : 0 < significand x then
      let init := prepare (x := x) finite p
      let a := 4 * significand x * init.scale
      match count init.den (even x) (asymmetric x) 17 a (margin x init.scale),
            emit x init.den 17 a init.scale [] with
      | some k, some z => spell x.sign (coeff z.digits) (init.exponent+1-k+z.zeros)
      | _,_ => []
    else spell x.sign 0 0
  else []

theorem reference_ok (x : Binary64) (finite : x.Finite) : FmtOk (reference x) x := by
  unfold reference
  rw [dite_eq_left (show x.exp < 2047 ∧ x.mant < 2^52 from finite)]
  split
  · rename_i p
    let init := prepare finite p
    obtain ⟨k,steps,hk,_⟩ := finite_count x finite init.pos init.low
    have hs : 0 < init.scale := by
      have lo := init.low
      have pos := init.pos
      by_cases z : init.scale = 0
      · simp [z] at lo; omega
      omega
    obtain ⟨z,run,out,mul,_⟩ := emit_correct init.pos init.high hs (ds := []) (by simp)
      (x := x) (by simp [coeff]) steps
    change count init.den (even x) (asymmetric x) 17 (4 * significand x * init.scale)
      (margin x init.scale) = some k at steps
    dsimp only
    rw [steps,run]
    exact out.fmtOk finite p (spell_parse _ _ _) ((spell_exact _ _ _).trans
      ((init.scaled.emit mul hk).decimal out.positive))
  · rename_i zero
    have eq : x = ⟨x.sign,0,0⟩ := by
      cases x
      unfold significand at zero
      split at zero <;> simp_all <;> omega
    rw [fmtOk_iff]
    refine ⟨_,.real x,spell_parse _ _ _,?_,rfl⟩
    have m : (lexeme x.sign 0 0).mantissa = 0 := by
      simp [NumberLexeme.mantissa,NumberLexeme.allDigits,lexeme,(natDigits_spec 0).2.1]
    rw [numberValue,show (lexeme x.sign 0 0).intValue = none from rfl]
    simp only [m,↓reduceIte]
    exact congrArg (fun y => some (Value.real y)) eq.symm

end GlTF.C.Proofs.DtoaDigits
