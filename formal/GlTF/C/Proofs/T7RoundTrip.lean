import GlTF.C.Proofs.T7WriteRefines
import GlTF.C.Proofs.T7DtoaTotal
import GlTF.WriteCore

/-! Read the actual block published by the memory writer. The parser
    result below is conditional on a successful T6 parse. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Json GlTF.FromJson

variable {out : Mem} {p q : Nat} {fmt : Binary64 → Block} {o : Write.Options} {doc : Write.WModel}

theorem Matches.read (result : Matches p q (Write.write fmt o doc) 0 out)
    (hfmt : ∀ x : Binary64, x.Finite → Write.FmtOk (fmt x) x)
    (req : Bool) (files : Files) (ok : Write.Ok fmt o.binary o.embed files doc)
    (fit : Write.fits (Write.toJson o.defaults o.embed doc) = true) :
    ∃ file, Delivered out p q file ∧ Write.readFileBytes o.binary req files file =
      some (Write.norm fmt o.defaults o.embed doc) := by
  rcases result with ⟨h,_⟩ | ⟨h,_,_⟩ | ⟨_,file,wrote,delivered⟩
  · rcases h with ⟨h80,_⟩; omega
  · omega
  exact ⟨file,delivered,Write.write_read fmt hfmt o req files doc file ok fit wrote⟩

theorem Matches.parsed (result : Matches p q (Write.write fmt o doc) 0 out)
    (hfmt : ∀ x : Binary64, x.Finite → Write.FmtOk (fmt x) x)
    (ok : Write.SelfContained fmt o.binary o.embed doc)
    (fit : Write.fits (Write.toJson o.defaults o.embed doc) = true) :
    ∃ file, Delivered out p q file ∧
      ∀ {m : Mem} {b off ib : Nat} {P : POpts} {dir sc : GlTF.Bytes}, P.f32 = false → P.borrow = 0 →
        (if o.binary then ParsedGlb m b off ib file P dir sc else Parsed m b off file P dir sc none) →
        World.ModelC b off (Write.core (Write.norm fmt o.defaults o.embed doc)) m ∧
          Validate.validate P.vo (Write.core (Write.norm fmt o.defaults o.embed doc)) = .ok := by
  rcases result with ⟨h,_⟩ | ⟨h,_,_⟩ | ⟨_,file,wrote,delivered⟩
  · rcases h with ⟨h80,_⟩; omega
  · omega
  exact ⟨file,delivered,fun hf hb hp => Write.parsed_written fmt hfmt o doc file ok fit wrote hf hb hp⟩

/-- With the verified deterministic dtoa formatter, no additional
    hypothesis about the real formatter or a token table is necessary. -/
theorem Matches.readCanonical (result : Matches p q (Write.write Dtoa.canonicalFmt o doc) 0 out)
    (req : Bool) (files : Files) (ok : Write.Ok Dtoa.canonicalFmt o.binary o.embed files doc)
    (fit : Write.fits (Write.toJson o.defaults o.embed doc) = true) :
    ∃ file, Delivered out p q file ∧ Write.readFileBytes o.binary req files file =
      some (Write.norm Dtoa.canonicalFmt o.defaults o.embed doc) :=
  result.read (fun x hx => Dtoa.canonicalFmt_ok x hx) req files ok fit

theorem Matches.parsedCanonical (result : Matches p q (Write.write Dtoa.canonicalFmt o doc) 0 out)
    (ok : Write.SelfContained Dtoa.canonicalFmt o.binary o.embed doc)
    (fit : Write.fits (Write.toJson o.defaults o.embed doc) = true) :
    ∃ file, Delivered out p q file ∧
      ∀ {m : Mem} {b off ib : Nat} {P : POpts} {dir sc : GlTF.Bytes}, P.f32 = false → P.borrow = 0 →
        (if o.binary then ParsedGlb m b off ib file P dir sc else Parsed m b off file P dir sc none) →
        World.ModelC b off (Write.core (Write.norm Dtoa.canonicalFmt o.defaults o.embed doc)) m ∧
          Validate.validate P.vo (Write.core (Write.norm Dtoa.canonicalFmt o.defaults o.embed doc)) = .ok :=
  result.parsed (fun x hx => Dtoa.canonicalFmt_ok x hx) ok fit

end GlTF.C.Proofs.PublicWrite
