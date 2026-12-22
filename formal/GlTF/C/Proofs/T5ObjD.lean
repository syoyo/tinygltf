/-
  T5: materials.
-/
import GlTF.C.Proofs.T5Objects
import GlTF.C.Proofs.T5Fixed

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
  {op : Val} {ov : Value}

/-- The elements of a fixed-size array are known members. -/
macro "fix_mem" : tactic => `(tactic| (
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  first
    | match i, h with
      | 0, _ => fd_mem
      | 1, _ => fd_mem
      | 2, _ => fd_mem
      | 3, _ => fd_mem
    | match i, h with
      | 0, _ => fd_mem
      | 1, _ => fd_mem
      | 2, _ => fd_mem))

def pbrF (q qo : Nat) : List Fd := [⟨0, 32, FixC 4 q (qo + 0) [F64.one, F64.one, F64.one, F64.one]⟩,
  D q qo 112 F64.one, D q qo 120 F64.one, ⟨32, 80, TexC q (qo + 32) {}⟩, ⟨128, 80, TexC q (qo + 128) {}⟩]

def PbrC (q qo : Nat) (x : PbrMetallicRoughness) (m : Mem) : Prop :=
  FixC 4 q (qo + 0) x.baseColorFactor m ∧ D64 q (qo + 112) x.metallicFactor m ∧ D64 q (qo + 120) x.roughnessFactor m ∧
    TexC q (qo + 32) x.baseColorTexture m ∧ TexC q (qo + 128) x.metallicRoughnessTexture m

/-- The texture members as one. -/
theorem Run.tex {m0 : Mem} {A0 : Arena} {c0 : Block} {N : Nat} {F : List Fd} {Q : Prop} {d : Nat}
    (r : w.Run m0 A0 c0 q qo N F Q m A c) (hN : d + 80 ≤ N) (h1 : ⟨d, 4, I32 q (qo + d) (-1)⟩ ∈ F)
    (h2 : ⟨d + 4, 4, I32 q (qo + (d + 4)) 0⟩ ∈ F) :
    w.Run m0 A0 c0 q qo N (⟨d, 80, TexC q (qo + d) {}⟩ :: F) Q m A c :=
  r.group [⟨d, 4, I32 q (qo + d) (-1)⟩, ⟨d + 4, 4, I32 q (qo + (d + 4)) 0⟩] hN
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1, h2⟩)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    fun m h => ⟨h _ (List.Mem.head _), by have := h _ (List.Mem.tail _ (List.Mem.head _)); rwa [← Nat.add_assoc] at this⟩

theorem init_pbr : w.InitOk 151 280 pbrF := by
  refine InitOk.of (fn := Gen.tg3__init_pbr) rfl rfl fun {m A c q qo lc} S O h0 => ?_
  refine Goal.zero [D q qo 0 ⟨0⟩, D q qo 8 ⟨0⟩, D q qo 16 ⟨0⟩, D q qo 24 ⟨0⟩, D q qo 112 ⟨0⟩, D q qo 120 ⟨0⟩] S O h0
    (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.initAt init_tex r h0 rfl (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.initAt init_tex r h0 rfl (by omega) fun m A c r => ?_
  norm_run r
  have r := (r.tex (d := 128) (by omega) (by fd_mem) (by fd_mem)).tex (d := 32) (by omega) (by fd_mem) (by fd_mem)
  have r := r.fix (d := 0) (n := 4) (ds := [F64.one, F64.one, F64.one, F64.one]) rfl (by omega) (by fix_mem)
  exact Goal.skip ⟨Or.inl rfl, _, _, r.weak (by unfold pbrF; fds_sub) id⟩

def MaterialC (q qo : Nat) (x : Material) (m : Mem) : Prop :=
  FixC 3 q (qo + 16) x.emissiveFactor m ∧ StrC q (qo + 40) x.alphaMode m ∧ D64 q (qo + 56) x.alphaCutoff m ∧
    ArrC 4 I32 q (qo + 72) x.lods m ∧ PbrC q (qo + 88) x.pbr m ∧ NTexC q (qo + 368) x.normalTexture m ∧
    OTexC q (qo + 456) x.occlusionTexture m ∧ TexC q (qo + 544) x.emissiveTexture m

theorem material_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_material 696 MaterialC FromJson.material := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_material) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, D q qo 16 ⟨0⟩, D q qo 24 ⟨0⟩, D q qo 32 ⟨0⟩, Sz q qo 40, D q qo 56 ⟨0⟩, I q qo 64 0, Az q qo 72] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.initAt init_pbr r a.hp rfl (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.initAt init_ntex r a.hp rfl (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.initAt init_otex r a.hp rfl (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.initAt init_tex r a.hp rfl (by omega) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.half r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  have r := r.fix (d := 16) (n := 3) (ds := [F64.zero, F64.zero, F64.zero]) rfl (by omega) (by fix_mem)
  refine Goal.fixed (n := 3) (d := 16) "emissiveFactor" r a (by key_lit r.T.st) rfl (by omega) (by omega) (by fd_mem)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.inner ?_
  refine Goal.string false "alphaMode" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.strDefault (dflt := str "OPAQUE") r a.h0 a.hp rfl (by omega) (by fd_mem) (by decide) (by decide) (by decide)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.skip ⟨rfl, rfl, ?_⟩
  refine Goal.double false "alphaCutoff" (F64.half) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  refine Goal.bool "doubleSided" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x5 r => ?_
  norm_run r
  refine Goal.get' "pbrMetallicRoughness" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := PbrMetallicRoughness) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [⟨16, 24, FixC 3 q (qo + 16) x1⟩, ⟨40, 16, StrC q (qo + 40) x3⟩, D q qo 56 x4, Az q qo 72, ⟨88, 32, FixC 4 q (qo + 88) x.baseColorFactor⟩, D q qo 200 x.metallicFactor, D q qo 208 x.roughnessFactor, ⟨120, 80, TexC q (qo + 120) x.baseColorTexture⟩, ⟨216, 80, TexC q (qo + 216) x.metallicRoughnessTexture⟩, I q qo 368 (-1), I q qo 372 0, D q qo 376 F64.one, I q qo 456 (-1), I q qo 460 0, D q qo 464 F64.one, I q qo 544 (-1), I q qo 548 0])
    (fun x => (((((FromJson.string ov "name" = some x0 ∧
      FromJson.fixed ov "emissiveFactor" [F64.zero, F64.zero, F64.zero] = x1) ∧ FromJson.string ov "alphaMode" = some x2) ∧
      orDefault x2 (str "OPAQUE") = x3) ∧ FromJson.double ov "alphaCutoff" F64.half = some x4) ∧
      FromJson.bool ov "doubleSided" = some x5) ∧
      FromJson.pbr ov = some x) ?_
    fun lc m A c x6 a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun t ht hp => ?_) fun ht => ?_
    · refine Goal.fixed (n := 4) (d := 88) "baseColorFactor" r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by omega) (by fd_mem)
        fun m A c y0 r => ?_
      norm_run r
      refine Goal.double false "metallicFactor" (F64.one) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y1 r => ?_
      norm_run r
      refine Goal.double false "roughnessFactor" (F64.one) r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y2 r => ?_
      norm_run r
      refine Goal.keyObj (textureInfo_ok hopt) "baseColorTexture" r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) fun m A c y3 r => ?_
      norm_run r
      refine Goal.keyObj (textureInfo_ok hopt) "metallicRoughnessTexture" r (by args_ok : w.Args _ 3 2 p t q qo) (by key_lit r.T.st) rfl (by omega) fun m A c y4 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 3 2 p t q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      refine Goal.partEnd ⟨y0, y3, y1, y2, y4⟩ r (by args_ok) (by fds_sub) fun h => ?_
      obtain ⟨⟨⟨⟨⟨h, g0⟩, g1⟩, g2⟩, g3⟩, g4⟩ := h
      exact ⟨by simp [h], by simp [FromJson.pbr, ht, ifObj, g0, g1, g2, g3, g4]⟩
    · exact Goal.partEnd {} r (by args_ok) (by fds_sub) fun h => ⟨by simp [h], by simp [FromJson.pbr, ht, ifObj]⟩
  refine Goal.keyObj (normalTextureInfo_ok hopt) "normalTexture" r a (by key_lit r.T.st) rfl (by omega) fun m A c x7 r => ?_
  norm_run r
  refine Goal.keyObj (occlusionTextureInfo_ok hopt) "occlusionTexture" r a (by key_lit r.T.st) rfl (by omega) fun m A c x8 r => ?_
  norm_run r
  refine Goal.keyObj (textureInfo_ok hopt) "emissiveTexture" r a (by key_lit r.T.st) rfl (by omega) fun m A c x9 r => ?_
  norm_run r
  refine Goal.get' "extensions" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := List Int32) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [⟨16, 24, FixC 3 q (qo + 16) x1⟩, ⟨40, 16, StrC q (qo + 40) x3⟩, D q qo 56 x4, ⟨88, 32, FixC 4 q (qo + 88) x6.baseColorFactor⟩, D q qo 200 x6.metallicFactor, D q qo 208 x6.roughnessFactor, ⟨120, 80, TexC q (qo + 120) x6.baseColorTexture⟩, ⟨216, 80, TexC q (qo + 216) x6.metallicRoughnessTexture⟩, ⟨368, 88, NTexC q (qo + 368) x7⟩, ⟨456, 88, OTexC q (qo + 456) x8⟩, ⟨544, 80, TexC q (qo + 544) x9⟩, ⟨72, 12, ArrC 4 I32 q (qo + 72) x⟩])
    (fun x => (((((((((FromJson.string ov "name" = some x0 ∧
      FromJson.fixed ov "emissiveFactor" [F64.zero, F64.zero, F64.zero] = x1) ∧ FromJson.string ov "alphaMode" = some x2) ∧
      orDefault x2 (str "OPAQUE") = x3) ∧ FromJson.double ov "alphaCutoff" F64.half = some x4) ∧
      FromJson.bool ov "doubleSided" = some x5) ∧
      FromJson.pbr ov = some x6) ∧ FromJson.normalTextureInfo ov "normalTexture" = some x7) ∧
      FromJson.occlusionTextureInfo ov "occlusionTexture" = some x8) ∧ FromJson.textureInfo ov "emissiveTexture" = some x9) ∧
      FromJson.lods ov = some x) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun e he hp => ?_) fun he => ?_
    · refine Goal.oget "MSFT_lod" r.T.st (by rfl) hp ?_ fun p1 hp1 => ?_
      · key_lit r.T.st
      refine Goal.isObj r.T.st rfl hp1 (fun t ht hp1 => ?_) fun ht => ?_
      · refine Goal.last ?_
        refine Goal.ints false "ids" r (by args_ok : w.Args _ 5 2 p1 t q qo) (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y r => ?_
        norm_run r
        exact Goal.partEnd y r (by args_ok) (by fds_sub) fun h => ⟨h.1, by simp [FromJson.lods, ext?, ifObj, he, ht, h.2]⟩
      · have r := r.arrZ (sz := 4) (C := I32) (d := 72) (by fd_mem)
        exact Goal.partEnd [] r (by args_ok) (by fds_sub) fun h => ⟨h, by simp [FromJson.lods, ext?, ifObj, he, ht]⟩
    · have r := r.arrZ (sz := 4) (C := I32) (d := 72) (by fd_mem)
      exact Goal.partEnd [] r (by args_ok) (by fds_sub) fun h => ⟨h, by simp [FromJson.lods, ext?, ifObj, he]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x3, x4, x, x6, x7, x8, x9⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨16, 24, FixC 3 q (qo + 16) x1⟩ (by fd_mem), h ⟨40, 16, StrC q (qo + 40) x3⟩ (by fd_mem), h (D q qo 56 x4) (by fd_mem), h ⟨72, 12, ArrC 4 I32 q (qo + 72) x⟩ (by fd_mem),
      ⟨h ⟨88, 32, FixC 4 q (qo + 88) x6.baseColorFactor⟩ (by fd_mem), h (D q qo 200 x6.metallicFactor) (by fd_mem), h (D q qo 208 x6.roughnessFactor) (by fd_mem), h ⟨120, 80, TexC q (qo + 120) x6.baseColorTexture⟩ (by fd_mem), h ⟨216, 80, TexC q (qo + 216) x6.metallicRoughnessTexture⟩ (by fd_mem)⟩,
      h ⟨368, 88, NTexC q (qo + 368) x7⟩ (by fd_mem), h ⟨456, 88, OTexC q (qo + 456) x8⟩ (by fd_mem), h ⟨544, 80, TexC q (qo + 544) x9⟩ (by fd_mem)⟩
  · simp [FromJson.material, h]

end World
end GlTF.C.Proofs
