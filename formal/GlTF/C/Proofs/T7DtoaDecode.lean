import GlTF.C.Proofs.T7DtoaArithmetic
import GlTF.C.Proofs.T7DtoaSpecial
import GlTF.C.Proofs.T7Stack
import GlTF.JsonTree
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

structure Decoded (l : Locals) (bits ob oo : Nat) : Prop where
  po : l 1 = some (.ptr ob oo)
  pb : l 2 = some (.int IntTy.u64 bits)
  exp : l 3 = some (.int IntTy.i32 (Binary64.ofBits bits).exp)
  man : l 4 = some (.int IntTy.u64 (Binary64.ofBits bits).mant)
  parity : l 5 = some (boolVal (even (Binary64.ofBits bits)))
  flag : l 6 = some (boolVal (asymmetric (Binary64.ofBits bits)))
  coeff : l 7 = some (.int IntTy.u64 0)
  count : l 10 = some (.int IntTy.i32 0)

variable {l : Locals} {m : Mem} {bits ob oo : Nat}

theorem decode_exec (arg : l 0 = some (.f64 bits)) (po : l 1 = some (.ptr ob oo))
    (hb : bits < 2^64) : ∃ lc, Segment 0 7 l m lc m ∧ Decoded lc bits ob oo := by
  let x := Binary64.ofBits bits
  have ex : x.exp < 2048 := Nat.mod_lt _ (by decide)
  have ma : x.mant < 2^52 := Nat.mod_lt _ (by decide)
  let l1 := l.upd 2 (.int IntTy.u64 bits)
  let l2 := l1.upd 3 (.int IntTy.i32 x.exp)
  let l3 := l2.upd 4 (.int IntTy.u64 x.mant)
  let l4 := l3.upd 5 (boolVal (even x))
  let l5 := l4.upd 6 (boolVal (asymmetric x))
  let l6 := l5.upd 7 (.int IntTy.u64 0)
  let lc := l6.upd 10 (.int IntTy.i32 0)
  have get : ExS Gen.prog ⟨l,m,false⟩ (step 0) .normal ⟨l1,m,false⟩ :=
    ExS.set (EvE.f64ToBits (.var arg) rfl)
  have mask := td_evalBin_band_u64 (bits/2^52) (2^11-1) (by omega) (by decide)
  rw [Nat.and_two_pow_sub_one_eq_mod] at mask
  have cast : evalCast IntTy.i32 (.int IntTy.u64 x.exp) = .ok (.int IntTy.i32 x.exp) := by
    simp [evalCast,IntTy.u64,IntTy.i32,IntTy.modulus,Nat.mod_eq_of_lt (show x.exp < 4294967296 by omega)]
  have exp : ExS Gen.prog ⟨l1,m,false⟩ (step 1) .normal ⟨l2,m,false⟩ :=
    ExS.set (EvE.cast (EvE.bin (EvE.bin (.var rfl) (.const _) (td_evalBin_shr_u64 bits 52 hb (by decide)))
      (.cast (.const _) rfl) mask) cast)
  have mask2 := td_evalBin_band_u64 bits (2^52-1) hb (by decide)
  rw [Nat.and_two_pow_sub_one_eq_mod] at mask2
  have man : ExS Gen.prog ⟨l2,m,false⟩ (step 2) .normal ⟨l3,m,false⟩ :=
    ExS.set (EvE.cast (EvE.bin (EvE.cast (.var rfl) (bnCast_u64_u64 bits hb))
      (.const _) mask2) (bnCast_u64_u64 x.mant (by omega)))
  have bit := td_evalBin_band_u64 x.mant (2^1-1) (by omega) (by decide)
  rw [Nat.and_two_pow_sub_one_eq_mod] at bit
  have parity : ExS Gen.prog ⟨l3,m,false⟩ (step 3) .normal ⟨l4,m,false⟩ :=
    ExS.set (EvE.bin (EvE.bin (.var rfl) (.cast (.const _) rfl) bit) (.cast (.const _) rfl)
      (evalBin_eq_u64_lit (x.mant%2) 0 (by omega) (by decide)))
  have flag : ExS Gen.prog ⟨l4,m,false⟩ (step 4) .normal ⟨l5,m,false⟩ := by
    have eq : asymmetric x = (decide (x.exp > 1) && decide (x.mant = 0)) := by simp [asymmetric]
    unfold l5; rw [eq]
    exact ExS.set (dtoa_and (EvE.bin (.var rfl) (.const _) (bnEvalBin_gt_i32_small x.exp 1 (by omega) (by decide)))
      (EvE.bin (.var rfl) (.cast (.const _) rfl) (evalBin_eq_u64_lit x.mant 0 (by omega) (by decide))))
  refine ⟨lc,?_,⟨by simp [lc,l6,l5,l4,l3,l2,l1,po],rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  intro o st tail
  exact ExS.seq get (ExS.seq exp (ExS.seq man (ExS.seq parity (ExS.seq flag
    (ExS.seq (ExS.set (EvE.cast (.const _) rfl)) (ExS.seq (ExS.set (.const _)) tail))))))

def Caller (m : Mem) (i : Nat) := i < stackBlockBase ∨ (m i).isSome

def Apart (b : Slots) (db i : Nat) :=
  i ≠ db ∧ i ≠ b.r ∧ i ≠ b.d ∧ i ≠ b.h ∧ i ≠ b.g

theorem Decoded.keep {lc : Locals} (h : Decoded l bits ob oo)
    (f : ∀ j, j ≤ 10 → lc j = l j) : Decoded lc bits ob oo := by
  rcases h with ⟨a,b,c,d,e,g,v,t⟩
  constructor <;> rw [f _ (by decide)] <;> assumption

theorem alloc_exec {depth : Nat} (stack : StackPrefix m depth) (room : depth + 5 ≤ 65536)
    (dec : Decoded l bits ob oo) :
    ∃ lc out b db, Segment 7 9 l m lc out ∧ Decoded lc bits ob oo ∧
      Ptrs b lc ∧ Fresh b out ∧ lc 12 = some (.ptr db 0) ∧
      out db = some (List.replicate 20 0) ∧ db ≠ b.r ∧ db ≠ b.d ∧ db ≠ b.h ∧ db ≠ b.g ∧
      ∀ i, Caller m i → Apart b db i ∧ out i = m i := by
  let db := stackSlot depth
  let b : Slots := ⟨stackSlot (depth+1),stackSlot (depth+2),stackSlot (depth+3),stackSlot (depth+4),
    by constructor <;> unfold stackSlot <;> omega⟩
  let l1 := l.upd 12 (.ptr db 0)
  let l2 := l1.upd 14 (.ptr b.r 0)
  let l3 := l2.upd 15 (.ptr b.d 0)
  let l4 := l3.upd 16 (.ptr b.h 0)
  let lc := l4.upd 17 (.ptr b.g 0)
  let m1 := m.upd db (List.replicate 20 0)
  let m2 := m1.upd b.r blank
  let m3 := m2.upd b.d blank
  let m4 := m3.upd b.h blank
  let out := m4.upd b.g blank
  have s1 : StackPrefix m1 (depth+1) := stack.push (by omega) _
  have s2 : StackPrefix m2 (depth+2) := s1.push (by omega) _
  have s3 : StackPrefix m3 (depth+3) := s2.push (by omega) _
  have s4 : StackPrefix m4 (depth+4) := s3.push (by omega) _
  have ne : db ≠ b.r ∧ db ≠ b.d ∧ db ≠ b.h ∧ db ≠ b.g := by
    unfold db b stackSlot; simp
  refine ⟨lc,out,b,db,?_,dec.keep ?_,⟨rfl,rfl,rfl,rfl⟩,?_,rfl,?_,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2,?_⟩
  · intro o st tail
    exact ExS.seq (stack.exec (by omega) (by decide))
      (ExS.seq (ExS.seq (s1.exec (by omega) (by decide))
        (ExS.seq (s2.exec (by omega) (by decide))
          (ExS.seq (s3.exec (by omega) (by decide)) (s4.exec (by omega) (by decide))))) tail)
  · intro j hj; simp [lc,l4,l3,l2,l1,show j ≠ 12 by omega,show j ≠ 14 by omega,
      show j ≠ 15 by omega,show j ≠ 16 by omega,show j ≠ 17 by omega]
  · constructor <;> simp [out,m4,m3,m2,b.sep.rd,b.sep.rh,b.sep.rg,b.sep.dh,b.sep.dg,b.sep.hg]
  · simp [out,m4,m3,m2,m1,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  · intro i live
    have free : ∀ k, depth ≤ k → k < depth+5 → i ≠ stackSlot k := by
      intro k low hi eq
      subst i
      rcases live with h|h
      · unfold stackSlot at h; omega
      · rw [stack.free k low (by omega)] at h; contradiction
    have a : Apart b db i := by
      unfold Apart b db; exact ⟨free _ (by omega) (by omega),free _ (by omega) (by omega),
        free _ (by omega) (by omega),free _ (by omega) (by omega),free _ (by omega) (by omega)⟩
    refine ⟨a,?_⟩
    obtain ⟨d,r,t,h,g⟩ := a
    simp [out,m4,m3,m2,m1,d,r,t,h,g]

end GlTF.C.Proofs.DtoaDigits
