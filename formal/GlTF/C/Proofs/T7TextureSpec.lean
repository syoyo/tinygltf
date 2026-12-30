import GlTF.C.Proofs.T7Texture
import GlTF.C.Proofs.T2Spec
import GlTF.WriteRead

/-! Relate the in-place member updates of 325–328 to the model writer. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def emitted (ms : List (String × Option Value)) : Entries :=
  ms.filterMap fun m => m.2.map fun v => (str m.1, v)

theorem Extras.result_append (es : Entries) (e : Write.Ext)
    (ha : str "extras" ∉ es.map Prod.fst) (hi : str "id" ∉ es.map Prod.fst) :
    Extras.result es e = es ++ emitted (Write.extMembers e) := by
  have a : Extras.afterExtra es e = es ++ emitted [("extras",e.extras.map Write.dedup)] := by
    cases h : e.extras <;> simp [Extras.afterExtra,h,emitted,Write.setKey_new _ _ _ ha]
  have i : str "id" ∉ (Extras.afterMap (Extras.afterExtra es e) e).map Prod.fst := by
    rw [a]
    by_cases ex : e.exts = [] <;> cases e.extras <;>
      simp only [Extras.afterMap,ex,ite_true,ite_false,withExt,emitted,Option.map,List.filterMap,
        List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,
        hi,show str "id" ≠ str "extras" by decide,show str "id" ≠ extKey by decide] <;> simp
  unfold Extras.result Extras.afterId
  rw [Write.setKey_new _ _ _ i,a]
  by_cases ex : e.exts = [] <;> by_cases id : e.id = [] <;>
    cases hx : e.extras <;> simp [hx,List.filterMap,Extras.afterMap,withExt,extKey,Write.extMembers,Write.oStr,emitted,ex,id,
      Write.rawExts,Write.dedupEntries,List.append_assoc]

namespace Texture

def ofModel (t : Write.WScaledTex) : Info :=
  ⟨wrap32 t.index,wrap32 t.texCoord,t.factor.bits.toNat,t.ext⟩

def spec (k : Kind) (t : Write.WScaledTex) (wd : Bool) : Option Value :=
  match k with
  | .plain => Write.wTex ⟨t.index,t.texCoord,t.ext⟩ wd
  | .normal => Write.wScaledTex t "scale" wd
  | .occlusion => Write.wScaledTex t "strength" wd

private theorem factorGuard (t : Write.WScaledTex) (wd : Nat) :
    omitFactor (ofModel t) wd = decide (t.factor.eq F64.one = true ∧ (wd != 0) = false) := by
  simp only [omitFactor,ofModel,show one = F64.one.bits.toNat by rfl,
    f64IsNaN_bits,f64Key_bits,F64.eq,Bool.not_or]
  cases wd <;> simp

private theorem coordGuard (t : Write.WScaledTex) (wd : Nat) :
    omitCoord (ofModel t) wd = decide (t.texCoord = 0 ∧ (wd != 0) = false) := by
  have h : t.texCoord.toInt = 0 ↔ t.texCoord = 0 := by
    rw [← Int32.toInt_inj]; simp
  cases wd <;> simp [omitCoord,ofModel,toInt_i32_wrap32',toInt_i32_zero,h]

private theorem fresh (k : Kind) (s : Info) (wd : Nat) (key : GlTF.Bytes)
    (h : key = str "extras" ∨ key = str "id") :
    key ∉ (scaled k s wd).map Prod.fst := by
  unfold scaled coords optional
  cases omitCoord s wd <;> cases omitFactor s wd <;> cases k <;>
    rcases h with rfl | rfl <;> simp [indexed,Kind.factor,Write.setKey,str]

/-- The optional texture member computed by the translated helper agrees
    with the field in the model writer, including its insertion order. -/
theorem result_spec (k : Kind) (t : Write.WScaledTex) (wd : Nat)
    (key : GlTF.Bytes) (es : Entries) :
    result k (ofModel t) wd key es =
      match spec k t (wd != 0) with
      | none => es
      | some v => Write.setKey key v es := by
  unfold result members
  rw [Extras.result_append _ _ (fresh _ _ _ _ (.inl rfl)) (fresh _ _ _ _ (.inr rfl))]
  simp only [scaled,coords,optional,coordGuard,factorGuard,indexed,decide_eq_true_eq]
  simp only [ofModel,toInt_i32_wrap32']
  by_cases neg : t.index.toInt < 0 <;>
    by_cases c : t.texCoord = 0 <;> by_cases d : (wd != 0) = false <;>
    by_cases f : t.factor.eq F64.one = true <;>
    cases k <;> simp only [neg,c,d,f,ite_true,ite_false,true_and,false_and,and_true,
      spec,Write.wTex,Write.wScaledTex,Write.mk,Write.i32,Write.dInt,Write.dNum,
    Write.num,Kind.factor,emitted] <;> rfl

end Texture
end GlTF.C.Proofs.Convert
