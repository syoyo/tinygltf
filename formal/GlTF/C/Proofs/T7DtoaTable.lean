import GlTF.C.Proofs.T7DtoaReference
import GlTF.C.Proofs.T7DtoaRun
import GlTF.C.Proofs.T7SerValue

/-! Construct the serializer's real-token contract from a finite, checked
    table. The check executes the translated C code in isolated memory. -/
namespace GlTF.C.Proofs.Dtoa
open GlTF.C GlTF.Json

theorem renderToken_eq : renderToken = realOutBytes := rfl

def format (blk : Block) (fallback : Binary64 → Block) (x : Binary64) : Block :=
  match dtoaFind blk (b64Bits x) with
  | some t => realOutBytes t
  | none => fallback x

variable {fuel : Nat} {blk : Block}

theorem oracle (ok : tableOK realOutBytes fuel blk = true) (fallback : Binary64 → Block) :
    RealOracleCovered blk (format blk fallback) := by
  intro x covered
  simp only [realCovered,Bool.and_eq_true,decide_eq_true_eq] at covered
  obtain ⟨⟨e,m⟩,found⟩ := covered
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp found
  have valid := validate_sound _ (lookup _ blk ok ht)
  obtain ⟨_,_,_,_,_,pos,small,nz⟩ := run_sound valid.1
  refine ⟨t,ht,?_,pos,by omega,fun k hk h => nz (h ▸ List.getElem_mem hk),?_⟩
  · unfold b64Bits
    split <;> omega
  · simp [format,ht]

theorem covered_roundtrip (ok : tableOK realOutBytes fuel blk = true)
    (fallback : Binary64 → Block) {x : Binary64} (finite : x.Finite)
    {t : Block} (found : dtoaFind blk (b64Bits x) = some t) :
    run fuel (b64Bits x) = some t ∧ Write.FmtOk (format blk fallback x) x := by
  have valid := validate_sound _ (lookup _ blk ok found)
  have decode : Binary64.ofBits (b64Bits x) = x := by
    obtain ⟨s,e,m⟩ := x
    obtain ⟨he,hm⟩ := finite
    simp only at he hm
    unfold Binary64.ofBits b64Bits
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      refine congr (congr (congrArg _ ?_) ?_) ?_ <;> simp <;> omega
  rw [decode] at valid
  exact ⟨valid.1,by simpa [format,found] using valid.2 finite⟩

theorem contract (ok : tableOK realOutBytes fuel blk = true)
    (fallback : Binary64 → Block)
    (rest : ∀ x : Binary64, x.Finite → dtoaFind blk (b64Bits x) = none → Write.FmtOk (fallback x) x) :
    ∀ x : Binary64, x.Finite → Write.FmtOk (format blk fallback x) x := by
  intro x finite
  cases h : dtoaFind blk (b64Bits x) with
  | none => simpa [format,h] using rest x finite h
  | some _ => exact (covered_roundtrip ok fallback finite h).2

/-- The external writer step publishes the same prefix and length as
    the translated formatter run used to check the table entry. -/
theorem ext_matches (ok : tableOK realOutBytes fuel blk = true)
    {bits : Nat} (limit : bits < 18446744073709551616)
    {t : Block} (found : dtoaFind blk bits = some t)
    {m : Mem} {b : Nat} {buf : Block} (dest : m b = some buf)
    (room : 64 ≤ buf.length) (table : m dtoaBlockId = some blk) :
    ∃ out scratch, callFunc Gen.prog fuel 372 [.f64 bits,.ptr 1 0] memory =
      .ok (some (.ptr 1 t.length),out) ∧ out 1 = some scratch ∧ scratch.take t.length = t ∧
      extStep .dtoa m [.f64 bits,.ptr b 0] =
        .ok (.ptr b t.length,m.upd b (splice buf 0 t)) := by
  obtain ⟨out,scratch,ex,stored,bytesEq,_,len,_⟩ :=
    run_sound (validate_sound _ (lookup _ blk ok found)).1
  refine ⟨out,scratch,ex,stored,bytesEq,?_⟩
  simp [extStep,limit,table,found,writeBytes,dest,splice,show t.length ≤ buf.length by omega]

/-- The reference function fills in values that never occur in the
    document, making the formatter hypothesis total. -/
def checkedFormat (blk : Block) := format blk DtoaDigits.reference

theorem checked_ok (ok : tableOK realOutBytes fuel blk = true) :
    ∀ x : Binary64, x.Finite → Write.FmtOk (checkedFormat blk x) x :=
  contract ok DtoaDigits.reference (fun x finite _ => DtoaDigits.reference_ok x finite)

end GlTF.C.Proofs.Dtoa
