import GlTF.C.Proofs.T7DtoaWork
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

structure Slots where
  r : Nat
  d : Nat
  h : Nat
  g : Nat
  sep : Scratch r d h g

structure Ptrs (b : Slots) (l : Locals) : Prop where
  r : l 14 = some (.ptr b.r 0)
  d : l 15 = some (.ptr b.d 0)
  h : l 16 = some (.ptr b.h 0)
  g : l 17 = some (.ptr b.g 0)

structure Work (b : Slots) (m : Mem) (r d h g : Nat) : Prop where
  rem : Num m b.r r
  den : Num m b.d d
  mar : Num m b.h h
  gap : Num m b.g g

def Outside (b : Slots) (m out : Mem) :=
  ∀ i, i ≠ b.r → i ≠ b.d → i ≠ b.h → i ≠ b.g → out i = m i

theorem Outside.trans {b : Slots} {m n o : Mem} (a : Outside b m n) (c : Outside b n o) :
    Outside b m o := fun i r d h g => (c i r d h g).trans (a i r d h g)

def powStmt (binary num : Bool) (arg : Expr) :=
  let call := fun i => Stmt.call none (if binary then 89 else 371) [.var i,arg]
  if num then Stmt.seq (call 14) (call 16) else call 15

variable {b : Slots} {m : Mem} {l : Locals} {r d h g k : Nat}

theorem pow_exec (binary num : Bool) {arg : Expr} (ptr : Ptrs b l) (src : Work b m r d h g)
    (e : EvE Gen.prog ⟨l,m,false⟩ arg (.int IntTy.i32 k))
    (stable : ∀ mem, EvE Gen.prog ⟨l,mem,false⟩ arg (.int IntTy.i32 k))
    (small : k ≤ 1076) (positive : 0 < r ∧ 0 < d ∧ 0 < h)
    (fit : r * factor binary k < 2^5376 ∧ d * factor binary k < 2^5376 ∧
      h * factor binary k < 2^5376) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ (powStmt binary num arg) .normal ⟨l,out,false⟩ ∧
      Work b out (r * factor binary (if num then k else 0))
        (d * factor binary (if num then 0 else k)) (h * factor binary (if num then k else 0)) g ∧
      Outside b m out := by
  have z : factor binary 0 = 1 := by cases binary <;> rfl
  cases num
  · obtain ⟨out,run,y,f⟩ := src.den.scale binary ptr.d e small positive.2.1 fit.2.1
    simp only [Bool.false_eq_true,↓reduceIte,z,Nat.mul_one]
    exact ⟨_,run,⟨src.rem.keep f b.sep.rd.symm,y,src.mar.keep f b.sep.dh,
      src.gap.keep f b.sep.dg⟩,fun i _ t _ _ => f.1 i t⟩
  · obtain ⟨mid,run,y,f⟩ := src.rem.scale binary ptr.r e small positive.1 fit.1
    obtain ⟨out,run2,w,f2⟩ := (src.mar.keep f b.sep.rh).scale binary ptr.h (stable mid)
      small positive.2.2 fit.2.2
    simp only [↓reduceIte,z,Nat.mul_one]
    exact ⟨_,ExS.seq run run2,⟨y.keep f2 b.sep.rh.symm,
      (src.den.keep f b.sep.rd).keep f2 b.sep.dh.symm,w,(src.gap.keep f b.sep.rg).keep f2 b.sep.hg⟩,
      fun i a _ t _ => (f2.1 i t).trans (f.1 i a)⟩

def amount (binary : Bool) (e : Int) := if binary then e.toNat else (-e).toNat

theorem power_step (binary : Bool) (ptr : Ptrs b l) (src : Work b m r d h g) {e : Int}
    (exp : l (if binary then 8 else 9) = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (small : e.natAbs ≤ 1076) (positive : 0 < r ∧ 0 < d ∧ 0 < h)
    (fit : r * factor binary e.natAbs < 2^5376 ∧ d * factor binary e.natAbs < 2^5376 ∧
      h * factor binary e.natAbs < 2^5376) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ (step (if binary then 23 else 24)) .normal ⟨l,out,false⟩ ∧
      Work b out (r * factor binary (amount binary e))
        (d * factor binary (amount binary (-e))) (h * factor binary (amount binary e)) g ∧
      Outside b m out := by
  let i := if binary then 8 else 9
  by_cases pos : 0 ≤ e
  · rw [sx_i32_wrap_small e pos (by omega),show e.toNat = e.natAbs by omega] at exp
    have test := sx_evalBin_ge_i32_zero_pos (a := e.natAbs) (by omega)
    rw [decide_eq_true (Nat.zero_le _)] at test
    have guard : EvE Gen.prog ⟨l,m,false⟩ (.bin .ge (some IntTy.i32) (.var i)
        (.const (.int IntTy.i32 0))) (boolVal true) := EvE.bin (.var exp) (.const _) test
    obtain ⟨out,run,y,f⟩ := pow_exec binary binary ptr src (EvE.var exp) (fun _ => EvE.var exp)
      small positive fit
    have a : amount binary e = if binary then e.natAbs else 0 := by unfold amount; split <;> omega
    have z : amount binary (-e) = if binary then 0 else e.natAbs := by unfold amount; split <;> omega
    rw [a,z]
    refine ⟨out,?_,y,f⟩
    cases binary <;> exact ExS.ite (bc := true) guard rfl run
  · have test := sx_evalBin_ge_i32_zero_neg (sx_i32_wrap_lt e)
      (by rw [sx_i32_toInt_wrap e (by omega) (by omega)]; omega)
    have guard : EvE Gen.prog ⟨l,m,false⟩ (.bin .ge (some IntTy.i32) (.var i)
        (.const (.int IntTy.i32 0))) (boolVal false) := EvE.bin (.var exp) (.const _) test
    have neg : ∀ mem, EvE Gen.prog ⟨l,mem,false⟩ (.un .neg IntTy.i32 (.var i))
        (.int IntTy.i32 e.natAbs) := by
      intro mem
      apply EvE.un (EvE.var exp)
      rw [show IntTy.i32.wrap e = 4294967296-e.natAbs by
        conv => lhs; arg 2; rw [show e = -(e.natAbs : Int) by omega]
        exact i32_wrap_neg_small (by omega) (by omega)]
      exact evalUn_neg_i32_negRep (by omega) (by omega)
    obtain ⟨out,run,y,f⟩ := pow_exec binary (!binary) ptr src (neg _) neg small positive fit
    have a : amount binary e = if !binary then e.natAbs else 0 := by
      cases binary <;> simp [amount] <;> omega
    have z : amount binary (-e) = if !binary then 0 else e.natAbs := by
      cases binary <;> simp [amount] <;> omega
    rw [a,z]
    refine ⟨out,?_,y,f⟩
    cases binary <;> exact ExS.ite (bc := false) guard rfl run

end GlTF.C.Proofs.DtoaDigits
