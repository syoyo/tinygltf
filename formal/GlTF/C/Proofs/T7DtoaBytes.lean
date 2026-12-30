import GlTF.C.Proofs.T7DtoaSpelling

namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem sci_exp {e : Int} (lo : -341 ≤ e) (hi : e ≤ 343) :
    fddWeBlock (IntTy.i32.wrap e) = expBytes e ++ [0] ∧
    fddSciRetDelta (IntTy.i32.wrap e) = (expBytes e).length := by
  unfold fddWeBlock fddSciRetDelta
  rw [sx_i32_toInt_wrap e (by omega) (by omega)]
  by_cases h : e < 0
  · have eq : 4294967296 - IntTy.i32.wrap e = e.natAbs := by
      conv => lhs; rhs; arg 2; rw [show e = -(e.natAbs : Int) by omega]
      rw [i32_wrap_neg_small (by omega) (by omega)]; omega
    simp [h,eq,digit_eq,expBytes,signBytes]; omega
  · rw [sx_i32_wrap_small e (by omega) (by omega),show e.toNat = e.natAbs by omega]
    simp [h,digit_eq,expBytes,signBytes]; omega

private theorem sci_pre (ds rest : Block) (ne : ds ≠ []) :
    ∃ d f, ds = d::f ∧ fddSciPre (ds ++ rest) 0 ds.length
      (by simp; cases ds <;> simp_all <;> omega) = [d] ++ fraction f := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    refine ⟨d,ds,rfl,?_⟩
    cases ds <;> simp [fddSciPre,fraction]

private theorem front (ds rest : Block) (k : Nat) (h : k ≤ ds.length) :
    (ds ++ rest).take k = ds.take k := by
  rw [List.take_append_of_le_length h]

private theorem back (ds rest : Block) (k : Nat) (h : k ≤ ds.length) :
    ((ds ++ rest).drop k).take (ds.length-k) = ds.drop k := by
  rw [List.drop_append_of_le_length h,← show (ds.drop k).length = ds.length-k from List.length_drop,List.take_left]

def Spells (neg : Bool) (c : Nat) (e : Int) (result : Block × Nat) :=
  ∃ body extra : Block, Represent neg body c e ∧
    result.1 = signBytes neg ++ body ++ extra ∧
    result.2 = (signBytes neg ++ body).length

theorem layout_spells {c bits : Nat} {e : Int} {scratch : Block}
    (space : scratch.length = 20) (nz : c % 10 ≠ 0) (cap : c < 10^17)
    (lo : -341 ≤ e) (hi : e ≤ 327) :
    Spells (decide (bits / 2^63 ≠ 0)) c e (layoutResult scratch bits c e space nz cap) := by
  let neg := decide (bits / 2^63 ≠ 0)
  let ds := natDigits c
  let rest := [0] ++ scratch.drop ((decDigits c).length+1)
  let oe := e + (ds.length : Int) - 1
  have buf : digitBlock scratch c = ds ++ rest := by
    simp [digitBlock,splice,ds,rest,digit_eq,List.append_assoc]
  have dl : decDigits c = ds := digit_eq _
  have range := digit_length nz cap
  rw [dl] at range
  have oeLo : -341 ≤ oe := by unfold oe; omega
  have oeHi : oe ≤ 343 := by unfold oe; omega
  have dec : IntTy.i32.toInt (fddOutputExpBits e ds.length) = oe :=
    sx_i32_toInt_wrap oe (by omega) (by omega)
  have sign : (if bits / 2^63 = 0 then ([] : Block) else [45]) = signBytes neg := by
    unfold signBytes neg; split <;> simp_all
  have len : (if bits / 2^63 = 0 then 0 else 1) = (signBytes neg).length := by
    rw [← sign]; split <;> rfl
  have full : (ds ++ rest).take ds.length = ds := List.take_left
  unfold layoutResult
  dsimp only
  simp only [sign,len,dl,buf,fddSpec,dec,List.drop_zero,full]
  split
  · have ne : ds ≠ [] := by intro h; rw [h] at range; simp at range
    obtain ⟨d,f,eq,pre⟩ := sci_pre ds rest ne
    have all : ds.all isDigit = true := (natDigits_spec c).1
    have val : digitsToNat ds = c := (natDigits_spec c).2.1
    rw [eq,List.all_cons,Bool.and_eq_true] at all
    have parsed := sci_parts neg d f oe all.1 all.2
    have adj : oe - f.length = e := by unfold oe; rw [eq,List.length_cons]; omega
    rw [← eq,val,adj] at parsed
    obtain ⟨we,delta⟩ := sci_exp oeLo oeHi
    unfold oe at we delta
    refine ⟨_,[0],parsed,?_,?_⟩
    · simp only [pre,fddOutputExpBits,we,List.append_assoc,neg,oe]
    · simp only [pre,fddOutputExpBits,delta,List.length_append,neg,oe]; omega
  · split
    · rename_i nonneg
      have parsed := fixed_right neg c e.toNat (by omega)
      rw [Int.toNat_of_nonneg nonneg] at parsed
      refine ⟨_,[],parsed,by rw [List.append_nil],?_⟩
      simp only [List.length_append,List.length_replicate,neg,ds]; omega
    · split
      · rename_i mid
        let k := (e + (ds.length : Int)).toNat
        have low : 0 < k := by unfold k; omega
        have high : k < ds.length := by unfold k; omega
        have parsed := fixed_middle neg c k (by omega) low high
        rw [show -(((natDigits c).length-k : Nat) : Int) = e by change -((ds.length-k : Nat) : Int) = e; unfold k; omega] at parsed
        refine ⟨_,[],parsed,?_,?_⟩
        · rw [List.append_nil,Nat.zero_add,front ds rest k (by omega),back ds rest k (by omega)]
        · simp only [List.length_append,List.length_take,List.length_drop,List.length_cons,List.length_nil]
          change _ = (signBytes neg).length + (min k ds.length + 1 + (ds.length-k))
          omega
      · let k := (-(e + (ds.length : Int))).toNat
        have parsed := fixed_left neg c k
        rw [show -((k+(natDigits c).length : Nat) : Int) = e by change -((k+ds.length : Nat) : Int) = e; unfold k; omega] at parsed
        refine ⟨_,[],parsed,by rw [List.append_nil],?_⟩
        simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,neg,k,ds]; omega

end GlTF.C.Proofs.DtoaDigits
