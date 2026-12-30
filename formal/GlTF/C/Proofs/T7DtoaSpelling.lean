import GlTF.C.Proofs.T7DtoaSuffix
import GlTF.C.Proofs.T7DtoaReference

namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.C GlTF.Json GlTF.Write GlTF.FromJson
set_option maxHeartbeats 3000000

theorem digit_eq (v : Nat) : decDigits v = natDigits v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [decDigits,natDigits]
    split
    · simp_all
    · rw [ih (v/10) (by omega)]

def signBytes (neg : Bool) : Block := if neg then [45] else []
def expBytes (e : Int) : Block := 101 :: (signBytes (decide (e < 0)) ++ natDigits e.natAbs)

private theorem scanEnd (ds rest : Block) (all : ds.all isDigit = true)
    (end' : takeDigits rest = ([],rest)) : takeDigits (ds ++ rest) = (ds,rest) := by
  induction ds with
  | nil => exact end'
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp [takeDigits,all.1,ih all.2]

theorem exp_scan (e : Int) :
    parseExp (expBytes e) = some (if e < 0 then some false else none,
      some (natDigits e.natAbs),[]) := by
  obtain ⟨all,_,ne,_⟩ := natDigits_spec e.natAbs
  have stop := scanEnd _ [] all rfl
  rw [List.append_nil] at stop
  by_cases h : e < 0
  · simp [expBytes,h,signBytes,parseExp,expAfterSign,stop,ne]
  cases hd : natDigits e.natAbs with
  | nil => contradiction
  | cons d ds =>
    rw [hd] at all stop
    have a : d ≠ 43 := by rintro rfl; simp [isDigit] at all
    have b : d ≠ 45 := by rintro rfl; simp [isDigit] at all
    simp [expBytes,h,hd,signBytes,parseExp,a,b,expAfterSign,stop]

def fraction (f : Block) : Block := if f = [] then [] else 46::f

theorem parse_parts (neg : Bool) (i f tail : Block) (sg : Option Bool) (ed : Option Block)
    (valid : i.all isDigit = true) (ne : i ≠ [])
    (lead : i = [48] ∨ i.head? ≠ some 48) (frac : f.all isDigit = true)
    (stop : takeDigits tail = ([],tail)) (scan : parseExp tail = some (sg,ed,[]))
    (noDot : parseFracExp tail = some (none,sg,ed,[])) :
    parseNumber (signBytes neg ++ (i ++ (fraction f ++ tail))) =
      some (⟨neg,i,if f = [] then none else some f,sg,ed⟩,[]) := by
  have suffix : parseFracExp (fraction f ++ tail) =
      some (if f = [] then none else some f,sg,ed,[]) := by
    by_cases z : f = []
    · simpa [fraction,z] using noDot
    simp [fraction,z,parseFracExp,fracAfter,scanEnd f tail frac stop,scan]
  have end' : takeDigits (fraction f ++ tail) = ([],fraction f ++ tail) := by
    by_cases z : f = []
    · simpa [fraction,z] using stop
    simp [fraction,z,takeDigits,isDigit]
  cases i with
  | nil => contradiction
  | cons d ds =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    have minus : d ≠ 45 := by rintro rfl; simp [isDigit] at valid
    have main : numAfter neg ((d::ds) ++ (fraction f ++ tail)) =
        some (⟨neg,d::ds,if f = [] then none else some f,sg,ed⟩,[]) := by
      rcases lead with zero|nz
      · rw [zero]; simp [numAfter,suffix]
      · have hd : d ≠ 48 := by simpa using nz
        simp [numAfter,hd,valid.1,scanEnd ds _ valid.2 end',suffix]
    cases neg
    · simpa [parseNumber,signBytes,minus] using main
    · exact main

def Represent (neg : Bool) (t : Block) (c : Nat) (e : Int) :=
  ∃ n, parseNumber (signBytes neg ++ t) = some (n,[]) ∧
    n.exactValue = decimalValue neg c e

theorem fixed_parts (neg : Bool) (i f : Block) (valid : i.all isDigit = true) (ne : i ≠ [])
    (lead : i = [48] ∨ i.head? ≠ some 48) (frac : f.all isDigit = true) :
    Represent neg (i ++ fraction f) (digitsToNat (i ++ f)) (-(f.length : Int)) := by
  have run := parse_parts neg i f [] none none valid ne lead frac rfl rfl rfl
  rw [List.append_nil] at run
  refine ⟨_,run,?_⟩
  by_cases z : f = [] <;>
    simp [NumberLexeme.exactValue,NumberLexeme.mantissa,NumberLexeme.allDigits,NumberLexeme.exp10,z]

theorem sci_parts (neg : Bool) (d : UInt8) (f : Block) (e : Int)
    (valid : isDigit d = true) (frac : f.all isDigit = true) :
    Represent neg ([d] ++ (fraction f ++ expBytes e)) (digitsToNat (d::f)) (e-f.length) := by
  have noDot : parseFracExp (expBytes e) =
      some (none,if e < 0 then some false else none,some (natDigits e.natAbs),[]) := by
    have h := exp_scan e
    unfold expBytes at h ⊢
    simp only [parseFracExp,h]; rfl
  have run := parse_parts neg [d] f (expBytes e) _ _ (by simp [valid]) (by simp)
    (by by_cases z : d = 48 <;> simp [z]) frac rfl (exp_scan e) noDot
  refine ⟨_,run,?_⟩
  by_cases z : f = [] <;> by_cases a : e < 0 <;>
    simp [NumberLexeme.exactValue,NumberLexeme.mantissa,NumberLexeme.allDigits,NumberLexeme.exp10,
      z,a,(natDigits_spec e.natAbs).2.1,show (e.natAbs : Int) = if e < 0 then -e else e by split <;> omega]

private theorem zeros (k : Nat) :
    (List.replicate k (48 : UInt8)).all isDigit = true ∧
    digitsToNat (List.replicate k 48) = 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ,List.all_cons,digitsToNat,ih.1,ih.2]
    simp [isDigit,digitVal]

private theorem headAppend {a : Block} (ne : a ≠ []) (b : Block) : (a ++ b).head? = a.head? := by
  cases a <;> simp_all

theorem fixed_right (neg : Bool) (c k : Nat) (pos : 0 < c) :
    Represent neg (natDigits c ++ List.replicate k 48) c k := by
  obtain ⟨valid,val,ne,form⟩ := natDigits_spec c
  have lead := (form.resolve_left (by omega)).2
  have h := fixed_parts neg (natDigits c ++ List.replicate k 48) []
    (by simp [valid,(zeros k).1]) (by simp [ne])
    (.inr (by rw [headAppend ne]; exact lead)) rfl
  simp only [fraction,↓reduceIte,List.append_nil,List.length_nil,Int.natCast_zero,Int.neg_zero,
    digitsToNat_append,val,List.length_replicate,(zeros k).2,Nat.add_zero] at h
  simpa [Represent,decimalValue,pow10,Rat.natCast_mul,Rat.mul_assoc] using h

theorem fixed_left (neg : Bool) (c k : Nat) :
    Represent neg ([48,46] ++ List.replicate k 48 ++ natDigits c) c
      (-((k+(natDigits c).length : Nat) : Int)) := by
  obtain ⟨valid,val,ne,_⟩ := natDigits_spec c
  have h := fixed_parts neg [48] (List.replicate k 48 ++ natDigits c) rfl (by simp)
    (.inl rfl) (by simp [(zeros k).1,valid])
  have z : digitsToNat ([48] : Block) = 0 := rfl
  rw [digitsToNat_append,z,digitsToNat_append,(zeros k).2,val] at h
  simpa [fraction,ne,List.append_assoc] using h

theorem fixed_middle (neg : Bool) (c k : Nat) (pos : 0 < c)
    (lo : 0 < k) (hi : k < (natDigits c).length) :
    Represent neg ((natDigits c).take k ++ [46] ++ (natDigits c).drop k)
      c (-(((natDigits c).length-k : Nat) : Int)) := by
  obtain ⟨valid,val,ne,form⟩ := natDigits_spec c
  have lead := (form.resolve_left (by omega)).2
  rw [← List.take_append_drop k (natDigits c),List.all_append,Bool.and_eq_true] at valid
  have tk : (natDigits c).take k ≠ [] := by
    intro emp
    have := congrArg List.length emp
    rw [List.length_take,List.length_nil] at this; omega
  have dr : (natDigits c).drop k ≠ [] := by
    intro emp
    have := congrArg List.length emp
    simp at this; omega
  have h := fixed_parts neg _ _ valid.1 tk
    (.inr (by rw [← List.take_append_drop k (natDigits c),headAppend tk] at lead; exact lead))
    valid.2
  rw [List.take_append_drop,val,List.length_drop] at h
  simpa [fraction,dr,List.append_assoc] using h

end GlTF.C.Proofs.DtoaDigits
