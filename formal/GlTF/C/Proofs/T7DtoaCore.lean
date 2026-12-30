import GlTF.C.Proofs.T7DtoaBytes

namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem layout_size {c bits : Nat} {e : Int} {scratch : Block}
    (space : scratch.length = 20) (nz : c % 10 ≠ 0) (cap : c < 10^17)
    (lo : -341 ≤ e) (hi : e ≤ 327) :
    (layoutResult scratch bits c e space nz cap).1.length ≤ 49 := by
  let n := (decDigits c).length
  have range : 1 ≤ n ∧ n ≤ 17 := digit_length nz cap
  have size := digitBlock_len space nz cap
  let u := fddOutputExpBits e n
  have val : IntTy.i32.toInt u = e + n - 1 := sx_i32_toInt_wrap _ (by omega) (by omega)
  have ne : u ≠ 2147483648 := by
    intro eq
    rw [eq,show IntTy.i32.toInt 2147483648 = -2147483648 from rfl] at val
    omega
  have bound := fddSpec_bytes_len_le (digitBlock scratch c) 0 n u (by omega)
    (by omega) range.1 e (if bits / 2^63 = 0 then 0 else 1) (sx_i32_wrap_lt _) ne val
  have sign : (if bits / 2^63 = 0 then ([] : Block) else [45]).length ≤ 1 := by split <;> decide
  unfold layoutResult
  dsimp only
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add sign bound) (by omega)

private theorem read_written (blk token extra : Block) (o : Nat) (fit : o ≤ blk.length) :
    ((splice blk o (token ++ extra)).drop o).take token.length = token := by
  unfold splice
  rw [List.append_assoc,List.append_assoc, List.drop_append_of_le_length (by
    rw [List.length_take]; omega)]
  simp

/-- The finite token is a pure function of the binary64 value and its bit
    payload; the scratch block is always the zero block. -/
noncomputable def finiteToken (x : Binary64) (finite : x.Finite)
    (p : 0 < significand x) (bits : Nat) : Block :=
  let init := prepare finite p
  let c := coeff (normalZ x finite p).digits
  let e := init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros
  let result := layoutResult (List.replicate 20 0) bits c e (by decide)
    (normalZ_nz x finite p) (normalZ_cap x finite p)
  result.1.take result.2

theorem core_exec {x : Binary64} (finite : x.Finite) (p : 0 < significand x)
    {br bd bh bg : Nat} (sep : Scratch br bd bh bg)
    {l : Locals} {m : Mem} {r den h g : List Nat}
    (pr : l 14 = some (.ptr br 0)) (pd : l 15 = some (.ptr bd 0))
    (ph : l 16 = some (.ptr bh 0)) (pg : l 17 = some (.ptr bg 0))
    (parity : l 5 = some (boolVal (even x))) (flag : l 6 = some (boolVal (asymmetric x)))
    (hc : l 7 = some (.int IntTy.u64 0)) (hn : l 10 = some (.int IntTy.i32 0))
    (rem : BnAt m br 0 r) (div : BnAt m bd 0 den) (mar : BnAt m bh 0 h) (gap : BnAt m bg 0 g)
    {ob oo db bits : Nat} {blk : Block}
    (po : l 1 = some (.ptr ob oo)) (pb : l 2 = some (.int IntTy.u64 bits))
    (ptr : l 12 = some (.ptr db 0)) (hb : bits < 2^64)
    (sign : decide (bits / 2^63 ≠ 0) = x.sign)
    (apart : ob ≠ db) (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (tmp : m db = some (List.replicate 20 0))
    (outer : ob ≠ br ∧ ob ≠ bg ∧ ob ≠ bh) (inner : db ≠ br ∧ db ≠ bg ∧ db ≠ bh) :
    let init := prepare finite p
    let token := finiteToken x finite p bits
    l 9 = some (.int IntTy.i32 (IntTy.i32.wrap init.exponent)) →
    bnVal den = init.den → bnVal r = 4 * significand x * init.scale →
    bnVal h = margin x init.scale →
    ∃ out mem extra,
      ExS Gen.prog ⟨l,m,false⟩ (skipStatements 29 Gen.tg3json__dtoa_c.body)
        (.ret (some (.ptr ob (oo+token.length)))) ⟨out,mem,false⟩ ∧
      mem ob = some (splice blk oo (token ++ extra)) ∧
      token.length + extra.length ≤ 49 ∧
      (∀ b, b ≠ ob → b ≠ db → b ≠ br → b ≠ bg → b ≠ bh → mem b = m b) ∧
      FmtOk token x := by
  intro init token he ed er eh
  obtain ⟨out,mem,nz,cap,run,written,fr,lo,hi,fmt⟩ :=
    suffix_exec (x := x) finite p sep pr pd ph pg parity flag hc hn rem div mar gap
      po pb ptr hb apart dest room tmp (by decide) outer inner he ed er eh
  have spell := layout_spells (bits := bits) (scratch := List.replicate 20 0) (space := (by decide : (List.replicate 20 0).length = 20)) nz cap lo hi
  rw [sign] at spell
  obtain ⟨body,extra0,⟨num,parse,val⟩,bytes,len⟩ := spell
  have htok : token = (signBytes x.sign ++ body) := by
    unfold token finiteToken
    dsimp only
    rw [bytes, len]
    simpa using (List.take_left (l₁ := signBytes x.sign ++ body) (l₂ := extra0))
  have hlenTok : token.length = (signBytes x.sign ++ body).length := by
    rw [htok]
  have hwritten : mem ob = some (splice blk oo (token ++ extra0)) := by
    rw [written]
    congr 1
    rw [htok, bytes]
  have hlenEq : token.length =
      (layoutResult (List.replicate 20 0) bits (coeff (normalZ x finite p).digits)
        (init.exponent + 1 - normalK x finite p + (normalZ x finite p).zeros)
        (by decide) (normalZ_nz x finite p) (normalZ_cap x finite p)).2 := by
    rw [hlenTok, len]
  refine ⟨out,mem,extra0,?_,hwritten,?_,fr,?_⟩
  · simpa [hlenEq] using run
  · have hs := layout_size (bits := bits) (scratch := List.replicate 20 0)
        (space := (by decide : (List.replicate 20 0).length = 20)) nz cap lo hi
    rw [bytes] at hs
    simp only [hlenTok, List.length_append] at hs ⊢
    omega
  · rw [htok]
    exact fmt _ _ parse val

end GlTF.C.Proofs.DtoaDigits
