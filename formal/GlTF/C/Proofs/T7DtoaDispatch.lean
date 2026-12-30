import GlTF.C.Proofs.T7DtoaDecode

namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

variable {l : Locals} {m : Mem} {bits ob oo : Nat} {blk : Block}

theorem finite_dispatch (hb : bits < 2^64) (finite : (Binary64.ofBits bits).Finite) :
    (specialToken bits = [] ∧ 0 < significand (Binary64.ofBits bits)) ∨
    (specialToken bits ≠ [] ∧ FmtOk (specialToken bits) (Binary64.ofBits bits)) := by
  have ex : (bits / 2^52) % 2048 < 2047 := finite.1
  have mask : bits &&& 0x7ff0000000000000 ≠ 0x7ff0000000000000 := by
    intro h
    have hi := congrArg (fun n : Nat => n >>> 52) h
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
      show (0x7ff0000000000000 : Nat) >>> 52 = 2^11-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hi
    omega
  have mag : bits &&& 0x7fffffffffffffff = bits % 2^63 := Nat.and_two_pow_sub_one_eq_mod _ 63
  have inf : bits % 2^63 ≠ 0x7ff0000000000000 := by omega
  by_cases z : bits % 2^63 = 0
  · have cases : bits = 0 ∨ bits = 2^63 := by omega
    rcases cases with rfl|rfl <;> exact .inr ⟨by decide,checkToken_iff.mp (by decide)⟩
  by_cases a : bits = 0x3ff0000000000000
  · subst bits; exact .inr ⟨by decide,checkToken_iff.mp (by decide +kernel)⟩
  by_cases b : bits = 0xbff0000000000000
  · subst bits; exact .inr ⟨by decide,checkToken_iff.mp (by decide +kernel)⟩
  left
  constructor
  · simp [specialToken,isNanBits,isInfBits,mag,mask,inf,z,a,b]
  · simp only [significand,Binary64.ofBits]; by_cases t : bits / 2^52 % 2048 = 0 <;> simp [t] <;> omega

theorem special_size (bits : Nat) : (specialToken bits).length ≤ 4 := by
  unfold specialToken
  repeat first | split | decide

theorem dispatch_exec (dec : Decoded l bits ob oo) (hb : bits < 2^64)
    (dest : m ob = some blk) (room : oo+64 ≤ blk.length) :
    let t := specialToken bits
    let lc := l.upd 11 (.int IntTy.u64 t.length)
    let out := m.upd ob (splice blk oo t)
    ExS Gen.prog ⟨l,m,false⟩ (step 9) .normal ⟨lc,out,false⟩ ∧
    (t = [] → out = m ∧ ExS Gen.prog ⟨lc,m,false⟩ (step 10) .normal ⟨lc,m,false⟩) ∧
    (t ≠ [] → ExS Gen.prog ⟨lc,out,false⟩ (step 10) (.ret (some (.ptr ob (oo+t.length))))
      ⟨lc,out,false⟩) := by
  intro t lc out
  obtain ⟨_,call,rfl⟩ := dtoa_special_bits_call_dst (lc := l) (d := 11)
    (.var dec.pb) (.var dec.po) hb dest (by omega)
  refine ⟨call,?_,?_⟩
  · intro empty
    constructor
    · have eq : splice blk oo t = blk := by simp [empty,splice]
      unfold out; rw [eq]; funext i; by_cases h : i = ob <;> simp [h,dest]
    · have v : lc 11 = some (.int IntTy.u64 0) := by simp [lc,empty]
      exact ExS.ite (bc := false) (.var v) rfl ExS.skip
  · intro ne
    have nz : t.length ≠ 0 := by simp [ne]
    have ptr : lc 1 = some (.ptr ob oo) := by simp [lc,dec.po]
    have len : lc 11 = some (.int IntTy.u64 t.length) := by simp [lc]
    have size : t.length ≤ 4 := special_size bits
    have dst : out ob = some (splice blk oo t) := Mem.upd_same _ _ _
    have idx : EvE Gen.prog ⟨lc,out,false⟩ (.index (.var 1) (.var 11) 1) (.ptr ob (oo+t.length)) :=
      EvE.index (.var ptr) (.var len) (by
        have sz := splice_length blk oo t (by omega)
        simp [IntTy.u64,ptrAddN,dst,sz,show oo+t.length ≤ blk.length by omega])
    exact ExS.ite (bc := true) (.var len) (by simp [truthy,nz]) (ExS.ret idx)

end GlTF.C.Proofs.DtoaDigits
