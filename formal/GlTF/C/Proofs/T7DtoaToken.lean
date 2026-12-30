import GlTF.WriteText

/-! Reduce the formatter contract to a single parse of the complete token. -/
namespace GlTF.Write
open GlTF.Json GlTF.FromJson
variable {t r : GlTF.Bytes} {sg : Option Bool} {ed fd : Option GlTF.Bytes}

private theorem scan_suffix (hr : Delim r) (s : GlTF.Bytes) :
    takeDigits (s ++ r) = ((takeDigits s).1,(takeDigits s).2 ++ r) := by
  induction s with
  | nil => exact (delim_head hr).1
  | cons d ds ih => by_cases h : isDigit d <;> simp [takeDigits,h,ih]

private theorem sign_suffix (hr : Delim r) {a : Option Bool}
    (h : expAfterSign a t = some (sg,ed,[])) :
    expAfterSign a (t ++ r) = some (sg,ed,r) := by
  simp only [expAfterSign,scan_suffix hr] at h ⊢
  split at h <;> simp_all

private theorem exp_suffix (hr : Delim r) (h : parseExp t = some (sg,ed,[])) :
    parseExp (t ++ r) = some (sg,ed,r) := by
  cases t with
  | nil =>
    simp [parseExp] at h
    obtain ⟨rfl,rfl⟩ := h
    rcases hr with rfl|⟨b,s,rfl,h⟩
    · rfl
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  | cons d ds =>
    simp only [List.cons_append,parseExp] at h ⊢
    split at h
    · rename_i yes
      rw [ite_eq_left yes]
      cases ds with
      | nil => simp [expAfterSign,takeDigits] at h
      | cons x xs =>
        by_cases p : x = 43
        · subst x; exact sign_suffix hr (a := some true) (t := xs) h
        by_cases m : x = 45
        · subst x; exact sign_suffix hr (a := some false) (t := xs) h
        simp [p,m] at h ⊢
        exact sign_suffix hr h
    · simp at h

private theorem frac_suffix (hr : Delim r) (h : parseFracExp t = some (fd,sg,ed,[])) :
    parseFracExp (t ++ r) = some (fd,sg,ed,r) := by
  cases t with
  | nil =>
    simp [parseFracExp,parseExp] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact (delim_head hr).2
  | cons d ds =>
    by_cases dot : d = 46
    · subst d
      simp only [List.cons_append,parseFracExp,fracAfter,scan_suffix hr] at h ⊢
      split at h
      · contradiction
      rename_i nz
      rw [ite_eq_right nz]
      split at h
      · contradiction
      rename_i s e u he
      simp at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      rw [exp_suffix hr he]
    · simp [parseFracExp,dot] at h ⊢
      split at h
      · contradiction
      rename_i s e u he
      simp at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      rw [show parseExp (d :: (ds ++ r)) = _ from exp_suffix hr he]

private theorem num_suffix {neg : Bool} {n : NumberLexeme} (hr : Delim r)
    (h : numAfter neg t = some (n,[])) :
    numAfter neg (t ++ r) = some (n,r) := by
  cases t with
  | nil => contradiction
  | cons d ds =>
    simp only [List.cons_append,numAfter,scan_suffix hr] at h ⊢
    split at h
    · rename_i z
      rw [ite_eq_left z]
      split at h
      · contradiction
      rename_i f s e u he
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      rw [frac_suffix hr he]
    · rename_i z
      rw [ite_eq_right z]
      split at h
      · rename_i dd
        rw [ite_eq_left dd]
        split at h
        · contradiction
        rename_i f s e u he
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        rw [frac_suffix hr he]
      · contradiction

theorem number_suffix {n : NumberLexeme} (h : parseNumber t = some (n,[])) (hr : Delim r) :
    parseNumber (t ++ r) = some (n,r) := by
  cases t with
  | nil => contradiction
  | cons d ds =>
    by_cases neg : d = 45
    · subst d
      exact num_suffix (neg := true) (t := ds) hr h
    simp [parseNumber,neg] at h ⊢
    exact num_suffix hr h

/-- The same parser computation suffices for compact and indented output. -/
theorem fmtOk_iff {x : Binary64} :
    FmtOk t x ↔ ∃ n v, parseNumber t = some (n,[]) ∧
      numberValue false n = some v ∧ toDouble? v = some x := by
  constructor
  · rintro ⟨n,v,p,a,b⟩
    exact ⟨n,v,by simpa using p [] (.inl rfl),a,b⟩
  · rintro ⟨n,v,p,a,b⟩
    exact ⟨n,v,fun _ hr => number_suffix p hr,a,b⟩

/-- Execute the specification parser independently of the formatter. -/
def checkToken (bytes : GlTF.Bytes) (x : Binary64) : Bool :=
  match parseNumber bytes with
  | some (n,[]) =>
    match numberValue false n with
    | some v =>
      match toDouble? v with
      | some y => decide (y.sign = x.sign ∧ y.exp = x.exp ∧ y.mant = x.mant)
      | none => false
    | none => false
  | _ => false

theorem checkToken_iff {x : Binary64} : checkToken t x = true ↔ FmtOk t x := by
  rw [fmtOk_iff]
  constructor
  · unfold checkToken
    intro h
    split at h
    · rename_i n hn
      split at h
      · rename_i v hv
        split at h
        · rename_i y hy
          have eq : y = x := by
            cases x; cases y
            simp only [decide_eq_true_eq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            rfl
          exact ⟨n,v,hn,hv,eq ▸ hy⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨n,v,hn,hv,hx⟩
    simp [checkToken,hn,hv,hx]

end GlTF.Write
