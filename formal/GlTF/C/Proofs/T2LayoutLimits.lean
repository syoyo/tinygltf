/-
  Known limitation of `ModelLayout` (to be removed by generalising it).

  `ModelLayout` fixes every array pointer to `.ptr base 0`: never null, and at
  the start of its own block. A parsed model has null pointers for absent
  arrays, and arena pointers start at offset 32 or later. The two theorems
  below show that such models have no `ModelLayout`, so `validate_model_call`
  and the other T2 theorems do not yet apply to the parser's output. The nodes
  pointer (offset 104 of `tg3_model`) is the example used.
-/
import GlTF.C.Proofs.T2ModelLayout
namespace GlTF.C.Proofs
open GlTF GlTF.C

theorem encodeLE8_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (h : encodeLE 8 a = encodeLE 8 b) : a = b := by
  have h1 := congrArg decodeLE h
  rw [decodeLE_encodeLE, decodeLE_encodeLE, show (256:Nat)^8 = 18446744073709551616 from rfl,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- An absent `nodes` array (null pointer) has no `ModelLayout`. -/
theorem modelLayout_not_null {m mp mq mblk mo} (L : ModelLayout m mp mq mblk mo)
    (h : List.take 8 (List.drop (mq + 104) mblk) = encodeLE 8 (ptrPack .null)) : False := by
  have b := L.bNode
  have e : ptrPack (.ptr L.nbase 0) = 1 + L.nbase * 4294967296 + 0 := rfl
  have e0 : ptrPack .null = 0 := rfl
  have := encodeLE8_inj (by rw [e0]; omega) (by rw [e]; omega) (h.symm.trans L.hpNode)
  rw [e, e0] at this; omega

/-- An arena-allocated `nodes` array (offset ≥ 32) has no `ModelLayout`. -/
theorem modelLayout_not_arena {m mp mq mblk mo} (L : ModelLayout m mp mq mblk mo) (b o : Nat)
    (hb : b < 4294967295) (ho : 32 ≤ o) (ho' : o < 4294967296)
    (h : List.take 8 (List.drop (mq + 104) mblk) = encodeLE 8 (ptrPack (.ptr b o))) : False := by
  have b' := L.bNode
  have e : ptrPack (.ptr L.nbase 0) = 1 + L.nbase * 4294967296 + 0 := rfl
  have e0 : ptrPack (.ptr b o) = 1 + b * 4294967296 + o := rfl
  have := encodeLE8_inj (by rw [e0]; omega) (by rw [e]; omega) (h.symm.trans L.hpNode)
  rw [e, e0] at this; omega

end GlTF.C.Proofs
