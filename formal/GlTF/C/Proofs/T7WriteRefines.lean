import GlTF.C.Proofs.T7WriteGlb

/-! The public memory writer (`tg3_write_to_memory`, 368) against
    `Write.write`, including the JSON and GLB branches. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- The three possible outcomes of a call with valid arguments. -/
inductive Matches (p q : Nat) : Option Block → Nat → Mem → Prop
  | invalid {expected : Option Block} {out : Mem} {code : Nat}
      (h : code = 80 ∧ expected = none)
      (slots : Outputs out p q) : Matches p q expected code out
  | failure {expected : Option Block} {out : Mem} {code : Nat}
      (h : code = 50 ∨ code = 81)
      (slots : Outputs out p q) (noDoc : code = 81 → expected = none) :
      Matches p q expected code out
  | success {out : Mem} {expected : Option Block} {code : Nat}
      (h : code = 0) (file : Block)
      (wrote : expected = some file) (delivered : Delivered out p q file) :
      Matches p q expected code out

mutual
/-- All reals in a tree have a valid binary64 exponent and mantissa. -/
def valFits : Value → Bool
  | .real x => decide (x.exp < 2048 ∧ x.mant < 2 ^ 52)
  | .array vs => listFits vs
  | .object es => objFits es
  | _ => true
def listFits : List Value → Bool
  | [] => true
  | v :: vs => valFits v && listFits vs
def objFits : List (Bytes × Value) → Bool
  | [] => true
  | (_, v) :: es => valFits v && objFits es
end

mutual
theorem finite_eq_valNonfinite : ∀ (v : Value), valFits v = true →
    Write.finite v = !valNonfinite v
  | .real x, h => by
    simp only [valFits, decide_eq_true_eq] at h
    have hx : FitsF64 x := h
    have hbits := b64NonfiniteBits_of_fits hx
    have hex : x.exp < 2048 := hx.1
    simp only [Write.finite, valNonfinite, hbits]
    by_cases he : x.exp = 2047 <;> simp [he] <;> omega
  | .null, _ => by simp [Write.finite, valNonfinite]
  | .bool _, _ => by simp [Write.finite, valNonfinite]
  | .int _, _ => by simp [Write.finite, valNonfinite]
  | .string _, _ => by simp [Write.finite, valNonfinite]
  | .array vs, h => by
    simp only [valFits] at h
    simpa [Write.finite, valNonfinite] using finiteList_eq_valNonfinite vs h
  | .object es, h => by
    simp only [valFits] at h
    simpa [Write.finite, valNonfinite] using finiteEntries_eq_valNonfinite es h

theorem finiteList_eq_valNonfinite : ∀ (vs : List Value), listFits vs = true →
    Write.finiteList vs = !listNonfinite vs
  | [], _ => by simp [Write.finiteList, listNonfinite]
  | v :: vs, h => by
    simp only [listFits, Bool.and_eq_true] at h
    have hv := finite_eq_valNonfinite v h.1
    have ht := finiteList_eq_valNonfinite vs h.2
    simp only [Write.finiteList, listNonfinite, hv, ht]
    cases valNonfinite v <;> cases listNonfinite vs <;> rfl

theorem finiteEntries_eq_valNonfinite : ∀ (es : List (Bytes × Value)), objFits es = true →
    Write.finiteEntries es = !objNonfinite es
  | [], _ => by simp [Write.finiteEntries, objNonfinite]
  | (_, v) :: es, h => by
    simp only [objFits, Bool.and_eq_true] at h
    have hv := finite_eq_valNonfinite v h.1
    have ht := finiteEntries_eq_valNonfinite es h.2
    simp only [Write.finiteEntries, objNonfinite, hv, ht]
    cases valNonfinite v <;> cases objNonfinite es <;> rfl
end

theorem finite_of_valNonfinite_false {v : Value} (h : valFits v = true)
    (nf : valNonfinite v = false) : Write.finite v = true := by
  have e := finite_eq_valNonfinite v h
  rw [e, nf]
  rfl

theorem not_finite_of_valNonfinite_true {v : Value} (h : valFits v = true)
    (nf : valNonfinite v = true) : Write.finite v = false := by
  have e := finite_eq_valNonfinite v h
  rw [e, nf]
  rfl

variable {m : Mem} {p q : Nat} {model err opt : Val} {doc : Write.WModel}
  {depth fuel wd images buffers : Nat} {fmt : Binary64 → Block} {o : Write.Options}

theorem refines
    (input : Input m depth fuel wd images buffers model err (.ptr p 0) (.ptr q 0) opt doc)
    (pretty binary : Nat) (wide : Bool)
    (low : p < stackBlockBase) (low' : q < stackBlockBase) (ne : p ≠ q)
    (ps : ∃ blk, m p = some blk ∧ blk.length = 8)
    (qs : ∃ blk, m q = some blk ∧ blk.length = 8)
    (settings : Settings (initial m depth p q opt) depth opt pretty binary)
    (hpretty : pretty = b2n o.pretty)
    (hbinary : binary = b2n o.binary)
    (hwd : (wd != 0) = o.defaults)
    (hemb : (buffers != 0) = o.embed)
    (print : Printable (initial m depth p q opt)
      (Write.toJson (wd != 0) (buffers != 0) doc) fmt pretty)
    (fits : valFits (Write.toJson (wd != 0) (buffers != 0) doc) = true)
    (glb : binary ≠ 0 → BinarySettings (initial m depth p q opt) depth opt wide ∧
      wide = o.glb64 ∧ BinInput (initial m depth p q opt) model (Write.firstData doc) ∧
      (Write.firstData doc).length < 18446744073709551616) :
    ∃ code out K, (∀ n, K ≤ n →
      callFunc Gen.prog n 368 [model,err,.ptr p 0,.ptr q 0,opt] m =
        .ok (some (.int IntTy.u32 code),out)) ∧
      Matches p q (Write.write fmt o doc) code out := by
  let j := Write.toJson (wd != 0) (buffers != 0) doc
  have hjson : Write.toJson o.defaults o.embed doc = j := by
    simp only [j, ← hwd, ← hemb]
  have htext : ∀ v : Value, text fmt pretty v =
      Write.dump fmt (if o.pretty then 2 else 0) 0 v := by
    intro v
    unfold text
    rw [hpretty]
    cases o.pretty <;> simp [b2n]
  have hprettyj : text fmt pretty j =
      Write.dump fmt (if o.pretty then 2 else 0) 0 j := htext j
  have hwriteEq : Write.write fmt o doc =
      (if Write.finite j = false then none else
        let txt := Write.dump fmt (if o.pretty then 2 else 0) 0 j
        if o.binary then Write.glbBytes txt (Write.firstData doc) o.glb64 else some txt) := by
    simp only [Write.write, hjson]
  cases ob : o.binary
  · have hb0 : binary = 0 := by simp [hbinary, ob, b2n]
    have settings0 : Settings (initial m depth p q opt) depth opt pretty 0 := by
      simpa [hb0] using settings
    obtain ⟨code,out,K,run,res⟩ := write_json input low low' ne ps qs settings0 print
    obtain ⟨w, imp81, nf0⟩ := res
    refine ⟨code,out,K,run,?_⟩
    rcases w with ⟨hfail, outputs⟩ | ⟨hcode, delivered⟩
    · refine Matches.failure hfail outputs ?_
      intro h81
      have hnf := imp81 h81
      have hfin := not_finite_of_valNonfinite_true fits hnf
      rw [hwriteEq, hfin]
      simp
    · refine Matches.success hcode (text fmt pretty j) ?_ delivered
      have hnf := nf0 hcode
      have hfin := finite_of_valNonfinite_false fits hnf
      rw [hwriteEq, hfin]
      simp [ob, ← hprettyj]
  · have hb1 : binary = 1 := by simp [hbinary, ob, b2n]
    have hbne : binary ≠ 0 := by rw [hb1]; decide
    obtain ⟨width, hwide, src, hk⟩ := glb hbne
    obtain ⟨code,out,K,run,res⟩ := write_glb input low low' ne ps qs settings hbne width src hk print
    obtain ⟨w, imp81, nf0⟩ := res
    refine ⟨code,out,K,run,?_⟩
    rcases w with post | ⟨h81, outputs⟩
    · rcases post with ⟨hleft, outputs⟩ | ⟨hcode, rest⟩
      · rcases hleft with h50 | h80
        · refine Matches.failure (Or.inl h50) outputs ?_
          intro h81
          have : False := by omega
          exact this.elim
        · obtain ⟨h80, hexpNone⟩ := h80
          have hexpNone' : Write.glbBytes (text fmt pretty j) (Write.firstData doc) o.glb64 = none := by
            rw [← hwide]
            exact hexpNone
          have hexpNone'' : Write.glbBytes (Write.dump fmt (if o.pretty then 2 else 0) 0 j)
              (Write.firstData doc) o.glb64 = none := by
            rwa [hprettyj] at hexpNone'
          refine Matches.invalid ⟨h80, ?_⟩ outputs
          rw [hwriteEq]
          by_cases hf : Write.finite j = false
          · simp [hf]
          · have hft : Write.finite j = true := by
              cases hv : (Write.finite j)
              · exact (hf hv).elim
              · rfl
            simp [hft, ob, hexpNone'']
      · obtain ⟨bs, hexp, delivered⟩ := rest
        have hnf := nf0 hcode
        have hfin := finite_of_valNonfinite_false fits hnf
        refine Matches.success hcode bs ?_ delivered
        have hexp' : Write.glbBytes (text fmt pretty j) (Write.firstData doc) o.glb64 = some bs := by
          rw [← hwide]
          exact hexp
        have hexp'' : Write.glbBytes (Write.dump fmt (if o.pretty then 2 else 0) 0 j)
            (Write.firstData doc) o.glb64 = some bs := by
          rwa [hprettyj] at hexp'
        rw [hwriteEq, hfin]
        simp [ob, hexp'']
    · refine Matches.failure (Or.inr h81) outputs ?_
      intro _
      have hnf := imp81 h81
      have hfin := not_finite_of_valNonfinite_true fits hnf
      rw [hwriteEq, hfin]
      simp

end GlTF.C.Proofs.PublicWrite
