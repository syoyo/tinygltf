import GlTF.C.Proofs.T7DtoaCorrect
import GlTF.C.Proofs.T7DtoaRun

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 3000000

private def Safe (t : Block) : Prop :=
  ∀ d ∈ t, 0 < d.toNat ∧ d.toNat ≠ 110 ∧ d.toNat ≠ 78 ∧ d.toNat ≠ 105 ∧ d.toNat ≠ 73

private theorem digit_safe {d : UInt8} (h : isDigit d = true) :
    0 < d.toNat ∧ d.toNat ≠ 110 ∧ d.toNat ≠ 78 ∧ d.toNat ≠ 105 ∧ d.toNat ≠ 73 := by
  have := isDigit_spec h; omega

private theorem scan_safe {t : Block} (h : Safe (takeDigits t).2) : Safe t := by
  intro d hd
  rw [takeDigits_append t] at hd
  rcases List.mem_append.mp hd with a|b
  · exact digit_safe (List.all_eq_true.mp (takeDigits_all t) _ a)
  · exact h _ b

variable {t : Block} {s : Option Bool} {f e : Option Block}

private theorem sign_safe {a : Option Bool} (h : expAfterSign a t = some (s,e,[])) : Safe t := by
  apply scan_safe
  unfold expAfterSign at h
  split at h
  · contradiction
  simp at h
  rw [h.2.2]; simp [Safe]

private theorem exp_safe (h : parseExp t = some (s,e,[])) : Safe t := by
  cases t with
  | nil => simp [Safe]
  | cons d ds =>
    simp only [parseExp] at h
    split at h
    · rename_i letter
      have good : Safe ds := by
        split at h
        · have := sign_safe h; simp [Safe] at this ⊢; exact this
        · have := sign_safe h; simp [Safe] at this ⊢; exact this
        · exact sign_safe h
      rcases letter with rfl|rfl <;> simpa [Safe] using good
    · simp at h

private theorem frac_safe (h : parseFracExp t = some (f,s,e,[])) : Safe t := by
  unfold parseFracExp at h
  split at h
  · unfold fracAfter at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i a b u eq
    simp at h; obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simpa [Safe] using scan_safe (exp_safe eq)
  · split at h
    · contradiction
    rename_i a b u eq
    simp at h; obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact exp_safe eq

private theorem num_safe {neg : Bool} {n : NumberLexeme} (h : numAfter neg t = some (n,[])) :
    Safe t := by
  cases t with
  | nil => contradiction
  | cons d ds =>
    simp only [numAfter] at h
    split at h
    · rename_i zero
      split at h
      · contradiction
      rename_i a b c u eq
      simp at h; obtain ⟨rfl,rfl⟩ := h
      subst d; simpa [Safe] using frac_safe eq
    · split at h
      · rename_i digit
        split at h
        · contradiction
        rename_i a b c u eq
        simp at h; obtain ⟨rfl,rfl⟩ := h
        intro j hj
        rcases List.mem_cons.mp hj with rfl|mem
        · exact digit_safe digit
        · exact scan_safe (frac_safe eq) _ mem
      · contradiction

theorem fmt_bytes {x : Binary64} (fmt : FmtOk t x) :
    0 < t.length ∧ 0 ∉ t ∧ Dtoa.renderToken t = t := by
  obtain ⟨n,v,parse,_,_⟩ := fmtOk_iff.mp fmt
  have good : Safe t := by
    unfold parseNumber at parse
    split at parse
    · simpa [Safe] using num_safe parse
    · exact num_safe parse
  have nonempty : 0 < t.length := by cases t <;> first | contradiction | simp
  have byte (i : Nat) :
      let k := match t[i]? with | some b => b.toNat | none => 0
      k ≠ 110 ∧ k ≠ 78 ∧ k ≠ 105 ∧ k ≠ 73 := by
    split
    · rename_i b eq; exact (good b (List.mem_of_getElem? eq)).2
    · decide
  refine ⟨nonempty,fun h => absurd (good 0 h).1 (by decide),?_⟩
  unfold Dtoa.renderToken
  dsimp only
  have a := byte 0
  have b := byte 1
  split <;> simp only [Bool.or_eq_true,decide_eq_true_eq] <;> grind

end GlTF.C.Proofs.DtoaDigits
