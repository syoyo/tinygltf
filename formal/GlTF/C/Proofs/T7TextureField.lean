import GlTF.C.Proofs.T7Resources

/-! Compose the three texture-info writers with a surrounding material. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem texKeys {m : Mem} (lit : m 4096 = some Gen.literals) (k : Texture.Kind) :
    Texture.Keys m k := by
  refine ⟨?_,?_,?_,(Keys.ofLiterals lit).ext⟩
  · apply keyOf lit (k := "index") <;> first | rfl | decide
  · apply keyOf lit (k := "texCoord") <;> first | rfl | decide
  · intro h
    cases k with
    | plain => contradiction
    | normal =>
      change key m 93 "scale"
      apply keyOf lit <;> first | rfl | decide
    | occlusion =>
      change key m 4412 "strength"
      apply keyOf lit <;> first | rfl | decide

def TextureAt (m : Mem) (p : Val) (fuel : Nat) (e : Expr) (kind : Texture.Kind)
    (v : Write.WScaledTex) :=
  ∃ q, Load m p e q ∧ Texture.Field m q Texture.indexE (.int IntTy.i32 (wrap32 v.index)) ∧
    (0 ≤ v.index.toInt → ∀ {n}, Reads m n → Texture.Source n kind fuel q (Texture.ofModel v))

def plainTex (v : Write.WTex) : Write.WScaledTex :=
  { index := v.index, texCoord := v.texCoord, ext := v.ext }

theorem textureStep {c : Ctx} {fs : Fields} {ko fuel : Nat} {k : String} {e : Expr}
    {kind : Texture.Kind} {v : Write.WScaledTex}
    (room : c.depth+fuel+4 ≤ 65536) (lit : c.orig 4096 = some Gen.literals)
    (ky : key c.orig ko k) (src : TextureAt c.orig c.p fuel e kind v)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) kind.fid [.var c.dst,keyE ko,e,.var 1])
      (emitted (add fs k (Texture.spec kind v (c.wd != 0)))) := by
  obtain ⟨q,addr,idx,rep⟩ := src
  apply basic ne len
  intro ref m l rd vars h size
  have read := rd.trans h.reads
  have now := (read 4096 (by decide) (by simp [lit])).trans lit
  have eq : put (emitted fs) k (Texture.spec kind v (c.wd != 0)) =
      Texture.result kind (Texture.ofModel v) c.wd (str k) (emitted fs) := by
    rw [Texture.result_spec]
    cases Texture.spec kind v (c.wd != 0) <;> rfl
  rw [eq]
  refine Texture.call kind h (by omega) (fun {_ _} r hp => idx (read.trans r) hp)
    (w32 v.index) ?_ (.cons (.var vars.dest) (.cons (.const _)
      (.cons (addr read vars.input) (.cons (.var vars.wd) .nil))))
  intro pos
  change 0 ≤ IntTy.i32.toInt (wrap32 v.index) at pos
  rw [toInt_i32_wrap32'] at pos
  exact ⟨fuel,room,by omega,keyNow ky rd,texKeys now kind,rep pos read⟩

end GlTF.C.Proofs.Convert.Record
