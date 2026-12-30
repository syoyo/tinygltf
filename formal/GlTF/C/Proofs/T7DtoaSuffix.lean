import GlTF.C.Proofs.T7DtoaLayout

namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- Bytes written, including the exponent writer's terminating NUL where
    applicable, and the returned pointer offset excluding that NUL. -/
def layoutResult (scratch : Block) (bits c : Nat) (e : Int) (space : scratch.length = 20)
    (nz : c % 10 ≠ 0) (cap : c < 10^17) : Block × Nat :=
  let neg := bits / 2^63
  let n := (decDigits c).length
  let result := fddSpec (digitBlock scratch c) 0 n (fddOutputExpBits e n)
    (by rw [digitBlock_len space nz cap]; decide) e (if neg = 0 then 0 else 1)
  ((if neg = 0 then ([] : Block) else [45]) ++ result.1, result.2)

theorem suffix_exec {x : Binary64} (finite : x.Finite) (p : 0 < significand x)
    {br bd bh bg : Nat} (sep : Scratch br bd bh bg)
    {l : Locals} {m : Mem} {r den h g : List Nat}
    (pr : l 14 = some (.ptr br 0)) (pd : l 15 = some (.ptr bd 0))
    (ph : l 16 = some (.ptr bh 0)) (pg : l 17 = some (.ptr bg 0))
    (parity : l 5 = some (boolVal (even x))) (flag : l 6 = some (boolVal (asymmetric x)))
    (hc : l 7 = some (.int IntTy.u64 0)) (hn : l 10 = some (.int IntTy.i32 0))
    (rem : BnAt m br 0 r) (div : BnAt m bd 0 den) (mar : BnAt m bh 0 h) (gap : BnAt m bg 0 g)
    {ob oo db bits : Nat} {blk scratch : Block}
    (po : l 1 = some (.ptr ob oo)) (pb : l 2 = some (.int IntTy.u64 bits))
    (ptr : l 12 = some (.ptr db 0)) (hb : bits < 2^64)
    (apart : ob ≠ db) (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (tmp : m db = some scratch) (space : scratch.length = 20)
    (outer : ob ≠ br ∧ ob ≠ bg ∧ ob ≠ bh) (inner : db ≠ br ∧ db ≠ bg ∧ db ≠ bh) :
    let init := prepare finite p
    l 9 = some (.int IntTy.i32 (IntTy.i32.wrap init.exponent)) →
    bnVal den = init.den → bnVal r = 4 * significand x * init.scale →
    bnVal h = margin x init.scale →
    let c := coeff (normalZ x finite p).digits
    let e := init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros
    ∃ out mem, ∃ (nz : c % 10 ≠ 0) (cap : c < 10^17),
      let result := layoutResult scratch bits c e space nz cap
      ExS Gen.prog ⟨l,m,false⟩ (skipStatements 29 Gen.tg3json__dtoa_c.body)
        (.ret (some (.ptr ob (oo+result.2)))) ⟨out,mem,false⟩ ∧
      mem ob = some (splice blk oo result.1) ∧
      (∀ b, b ≠ ob → b ≠ db → b ≠ br → b ≠ bg → b ≠ bh → mem b = m b) ∧
      -341 ≤ e ∧ e ≤ 327 ∧
      ∀ token num, parseNumber token = some (num,[]) →
        num.exactValue = decimalValue x.sign c e → Write.FmtOk token x := by
  intro init he ed er eh
  obtain ⟨mid,m1,loops,cc,ee,nz,cap,lo,hi,keep,fr,fmt⟩ :=
    normalized_exec finite p sep pr pd ph pg parity flag hc hn rem div mar gap he ed er eh
  obtain ⟨_,loopRun,trim⟩ := split_seq loops
  obtain ⟨out,mem,write,eq⟩ := layout_exec
    ((keep 1 (by decide)).trans po) ((keep 2 (by decide)).trans pb) cc ee
    ((keep 12 (by decide)).trans ptr) hb nz cap lo hi apart
    ((fr ob outer.1 outer.2.1 outer.2.2).trans dest) room
    ((fr db inner.1 inner.2.1 inner.2.2).trans tmp) space
  refine ⟨out,mem,nz,cap,?_,?_,?_,lo,hi,fmt⟩
  · rw [suffix_eq]; exact ExS.seq loopRun (ExS.seq trim write)
  · rw [eq]; exact Mem.upd_same _ _ _
  · intro b a t u v w
    rw [eq,Mem.upd_ne _ _ a,Mem.upd_ne _ _ t,fr b u v w]

end GlTF.C.Proofs.DtoaDigits
