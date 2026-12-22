/-
  Array-element layout relations and mask-call facts.

  The per-struct mask refinements in `T2.lean` / `T2Spec.lean` are stated for
  an arbitrary element offset `q` and arbitrary `ro` flag.  This file supplies
  the per-array heap layouts, turns them into the expression-level call facts
  `MaskCallsAt` used by `spec_ok_correct`, and packages the model-block
  pointer/count fields.
-/
import GlTF.C.Proofs.T2Verdict

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Generic call from element-body refinements -/

/-- Build an expression-level call fact from a body refinement at an element
    pointer `(ab, i * sz)`. -/
theorem maskCallsAt_of {α : Type} {f : Nat} {fn : Func}
    (hf : Gen.prog f = some fn) (hparams : fn.params = [0])
    {m : Mem} {mp mq po sz : Nat} {ab : Loc} {mblk ablk : Block}
    {vals : List α} {mk : α → UInt32}
    (hM : m mp = some mblk) (hMb : mq + po + 8 ≤ mblk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (mq + po) mblk) =
      encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (hmab : m ab.b = some ablk)
    (hbnd : ∀ i (hi : i < vals.length), ab.o + i * sz ≤ ablk.length)
    (hbody : ∀ i (hi : i < vals.length),
      ∃ s', ExS Gen.prog ⟨frameLocals fn.params [.ptr ab.b (ab.o + i * sz)], m, true⟩ fn.body
        (.ret (some (.int IntTy.u32 (mk vals[i]).toNat))) s') :
    MaskCallsAt m mp mq po sz f vals mk := by
  intro i hi lc rr h0 h1
  have hload := evLoadPtrAt lc m rr 0 mp mq po mblk ab h0 hM (by omega) hab (hptr (by omega))
  have hidx := evIndexPtrVar lc m rr 1 ab.b ab.o i ablk
    (.load .ptr (.field (.var 0) po)) sz hload h1
    (by have := hbnd i hi; omega) hmab
  have harg : EvE Gen.prog ⟨lc, m, rr⟩ (maskIdx po sz) (.ptr ab.b (ab.o + i * sz)) := by
    simpa [maskIdx] using hidx
  obtain ⟨s', hb⟩ := hbody i hi
  refine EvE.call (f := f) (args := [maskIdx po sz]) (vs := [.ptr ab.b (ab.o + i * sz)])
    (fn := fn) (s' := s') (EvArgs.cons harg EvArgs.nil) hf ?_ ?_
  · rw [hparams]; rfl
  · simpa [hparams] using hb

theorem frameLocals_one0 (v : Val) : frameLocals [0] [v] 0 = some v := by
  simp [frameLocals]

/-! ## Buffer arrays -/

structure BufMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (bs : List Buffer) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < bs.length), base.o + i * 128 + 24 ≤ blk.length
  hbyte : ∀ i (hi : i < bs.length),
    List.take 8 (List.drop (base.o + i * 128 + 16) blk) = encodeLE 8 (bs[i].byteLength.toNat)

theorem buffer_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (bs : List Buffer) (hM : m mp = some mblk) (hMb : mq + 48 ≤ mblk.length)
    (hptr : 0 < bs.length → List.take 8 (List.drop (mq + 40) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : BufMaskArrayAt m ab ablk bs) :
    MaskCallsAt m mp mq 40 128 28 bs Validate.bufferMask := by
  refine maskCallsAt_of (f := 28) (fn := Gen.tg3__spec_buffer_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, buffer_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 128)]) m ab.b (ab.o + i * 128) true
    ablk (bs[i]'hi) (frameLocals_one0 _) harr.hm ?_ (harr.hbyte i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## BufferView arrays -/

structure BVSpecArrayAt (m : Mem) (base : Loc) (blk : Block) (bvs : List BufferView) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < bvs.length), base.o + i * 128 + 48 ≤ blk.length
  hlen : ∀ i (hi : i < bvs.length),
    List.take 8 (List.drop (base.o + i * 128 + 32) blk) = encodeLE 8 (bvs[i].byteLength.toNat)
  hstride : ∀ i (hi : i < bvs.length),
    List.take 4 (List.drop (base.o + i * 128 + 40) blk) = encodeLE 4 (bvs[i].byteStride.toNat)
  htarget : ∀ i (hi : i < bvs.length),
    List.take 4 (List.drop (base.o + i * 128 + 44) blk) = encodeLE 4 (GlTF.wrap32 (bvs[i].target))

theorem buffer_view_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (bvs : List BufferView) (hM : m mp = some mblk) (hMb : mq + 64 ≤ mblk.length)
    (hptr : 0 < bvs.length → List.take 8 (List.drop (mq + 56) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : BVSpecArrayAt m ab ablk bvs) :
    MaskCallsAt m mp mq 56 128 29 bvs Validate.bufferViewMask := by
  refine maskCallsAt_of (f := 29) (fn := Gen.tg3__spec_buffer_view_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, buffer_view_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 128)]) m ab.b (ab.o + i * 128) true
    ablk (bvs[i]'hi) (frameLocals_one0 _) harr.hm ?_ (harr.hlen i hi) (harr.hstride i hi)
    (harr.htarget i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Accessor arrays -/

structure AccMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (accs : List Accessor) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < accs.length), base.o + i * 416 + 96 ≤ blk.length
  hbo : ∀ i (hi : i < accs.length),
    List.take 8 (List.drop (base.o + i * 416 + 24) blk) = encodeLE 8 (accs[i].byteOffset.toNat)
  hnorm : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 32) blk) = encodeLE 4 (GlTF.wrap32 (accs[i].normalized))
  hct : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 36) blk) = encodeLE 4 (GlTF.wrap32 (accs[i].componentType))
  hcount : ∀ i (hi : i < accs.length),
    List.take 8 (List.drop (base.o + i * 416 + 40) blk) = encodeLE 8 (accs[i].count.toNat)
  htype : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 48) blk) = encodeLE 4 (GlTF.wrap32 (accs[i].type))
  hmcnt : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 64) blk) = encodeLE 4 (accs[i].minValues.length)
  hxcnt : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 80) blk) = encodeLE 4 (accs[i].maxValues.length)
  hspc : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 88) blk) = encodeLE 4 (GlTF.wrap32 (accs[i].sparse.count))
  hspi : ∀ i (hi : i < accs.length),
    List.take 4 (List.drop (base.o + i * 416 + 92) blk) = encodeLE 4 (GlTF.wrap32 (accs[i].sparse.isSparse))
  hminlen : ∀ i (hi : i < accs.length), (accs[i]).minValues.length < 4294967296
  hmaxlen : ∀ i (hi : i < accs.length), (accs[i]).maxValues.length < 4294967296

theorem accessor_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (accs : List Accessor) (hM : m mp = some mblk) (hMb : mq + 16 ≤ mblk.length)
    (hptr : 0 < accs.length → List.take 8 (List.drop (mq + 8) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : AccMaskArrayAt m ab ablk accs) :
    MaskCallsAt m mp mq 8 416 30 accs Validate.accessorMask := by
  refine maskCallsAt_of (f := 30) (fn := Gen.tg3__spec_accessor_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, accessor_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 416)]) m ab.b (ab.o + i * 416) true
    ablk (accs[i]'hi) (harr.hminlen i hi) (harr.hmaxlen i hi) (frameLocals_one0 _) harr.hm ?_
    (harr.hbo i hi) (harr.hnorm i hi) (harr.hct i hi) (harr.hcount i hi) (harr.htype i hi)
    (harr.hmcnt i hi) (harr.hxcnt i hi) (harr.hspc i hi) (harr.hspi i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Sampler arrays -/

structure SamplerMaskArrayAt (m : Mem) (base : Loc) (blk : Block)
    (samps : List Sampler) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < samps.length), base.o + i * 104 + 32 ≤ blk.length
  hmag : ∀ i (hi : i < samps.length),
    List.take 4 (List.drop (base.o + i * 104 + 20) blk) = encodeLE 4 (GlTF.wrap32 (samps[i].magFilter))
  hmin : ∀ i (hi : i < samps.length),
    List.take 4 (List.drop (base.o + i * 104 + 16) blk) = encodeLE 4 (GlTF.wrap32 (samps[i].minFilter))
  hws : ∀ i (hi : i < samps.length),
    List.take 4 (List.drop (base.o + i * 104 + 24) blk) = encodeLE 4 (GlTF.wrap32 (samps[i].wrapS))
  hwt : ∀ i (hi : i < samps.length),
    List.take 4 (List.drop (base.o + i * 104 + 28) blk) = encodeLE 4 (GlTF.wrap32 (samps[i].wrapT))

theorem sampler_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (samps : List Sampler) (hM : m mp = some mblk) (hMb : mq + 176 ≤ mblk.length)
    (hptr : 0 < samps.length → List.take 8 (List.drop (mq + 168) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : SamplerMaskArrayAt m ab ablk samps) :
    MaskCallsAt m mp mq 168 104 34 samps Validate.samplerMask := by
  refine maskCallsAt_of (f := 34) (fn := Gen.tg3__spec_sampler_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, sampler_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 104)]) m ab.b (ab.o + i * 104) true
    ablk (samps[i]'hi) (frameLocals_one0 _) harr.hm ?_ (harr.hmag i hi) (harr.hmin i hi)
    (harr.hws i hi) (harr.hwt i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Skin arrays -/

structure SkinMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (skins : List Skin) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < skins.length), base.o + i * 112 + 36 ≤ blk.length
  hlen : ∀ i (hi : i < skins.length),
    List.take 4 (List.drop (base.o + i * 112 + 32) blk) = encodeLE 4 (skins[i].joints.length)
  hjlen : ∀ i (hi : i < skins.length), (skins[i]).joints.length < 4294967296

theorem skin_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (skins : List Skin) (hM : m mp = some mblk) (hMb : mq + 160 ≤ mblk.length)
    (hptr : 0 < skins.length → List.take 8 (List.drop (mq + 152) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : SkinMaskArrayAt m ab ablk skins) :
    MaskCallsAt m mp mq 152 112 35 skins Validate.skinMask := by
  refine maskCallsAt_of (f := 35) (fn := Gen.tg3__spec_skin_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, skin_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 112)]) m ab.b (ab.o + i * 112) true
    ablk (skins[i]'hi) (frameLocals_one0 _) harr.hm ?_ (harr.hjlen i hi) (harr.hlen i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Light arrays -/

structure LightMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (lights : List Light) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < lights.length), base.o + i * 232 + 72 ≤ blk.length
  htype : ∀ i (hi : i < lights.length), StrAt m blk (base.o + i * 232 + 48) (lights[i]).type
  hrange : ∀ i (hi : i < lights.length),
    List.take 8 (List.drop (base.o + i * 232 + 64) blk) = encodeLE 8 (lights[i]).range.bits.toNat

theorem light_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (lights : List Light) (hM : m mp = some mblk) (hMb : mq + 224 ≤ mblk.length)
    (hptr : 0 < lights.length → List.take 8 (List.drop (mq + 216) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : LightMaskArrayAt m ab ablk lights)
    (hmlit : m 4096 = some Gen.literals) :
    MaskCallsAt m mp mq 216 232 36 lights Validate.lightMask := by
  refine maskCallsAt_of (f := 36) (fn := Gen.tg3__spec_light_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, light_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 232)]) m ab.b (ab.o + i * 232) true
    ablk (lights[i]'hi) Gen.literals (frameLocals_one0 _) harr.hm ?_ hmlit rfl
    (harr.htype i hi) (harr.hrange i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Camera arrays -/

structure CamMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (cams : List Camera) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < cams.length), base.o + i * 312 + 168 ≤ blk.length
  htype : ∀ i (hi : i < cams.length), StrAt m blk (base.o + i * 312 + 16) (cams[i]).type
  hasp : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 32) blk) =
      encodeLE 8 (cams[i]).perspective.aspectRatio.bits.toNat
  hyfov : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 40) blk) =
      encodeLE 8 (cams[i]).perspective.yfov.bits.toNat
  hzfar : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 48) blk) =
      encodeLE 8 (cams[i]).perspective.zfar.bits.toNat
  hznear : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 56) blk) =
      encodeLE 8 (cams[i]).perspective.znear.bits.toNat
  hxmag : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 136) blk) =
      encodeLE 8 (cams[i]).orthographic.xmag.bits.toNat
  hymag : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 144) blk) =
      encodeLE 8 (cams[i]).orthographic.ymag.bits.toNat
  hozfar : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 152) blk) =
      encodeLE 8 (cams[i]).orthographic.zfar.bits.toNat
  hoznear : ∀ i (hi : i < cams.length),
    List.take 8 (List.drop (base.o + i * 312 + 160) blk) =
      encodeLE 8 (cams[i]).orthographic.znear.bits.toNat

theorem camera_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (cams : List Camera) (hM : m mp = some mblk) (hMb : mq + 192 ≤ mblk.length)
    (hptr : 0 < cams.length → List.take 8 (List.drop (mq + 184) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : CamMaskArrayAt m ab ablk cams)
    (hmlit : m 4096 = some Gen.literals) :
    MaskCallsAt m mp mq 184 312 33 cams Validate.cameraMask := by
  refine maskCallsAt_of (f := 33) (fn := Gen.tg3__spec_camera_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  have hbnd := harr.hbnd i hi
  obtain ⟨s', hb, _, _⟩ := camera_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 312)]) m
    ab.b (ab.o + i * 312) true ablk (cams[i]'hi) (frameLocals_one0 _) harr.hm (by omega) hmlit
    (harr.htype i hi) (harr.hasp i hi) (harr.hyfov i hi) (harr.hzfar i hi)
    (harr.hznear i hi) (harr.hxmag i hi) (harr.hymag i hi) (harr.hozfar i hi)
    (harr.hoznear i hi)
  exact ⟨s', hb⟩

/-! ## Material arrays -/

structure MatMaskArrayAt (m : Mem) (base : Loc) (blk : Block)
    (mats : List Material) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < mats.length), base.o + i * 696 + 552 ≤ blk.length
  halpha : ∀ i (hi : i < mats.length), StrAt m blk (base.o + i * 696 + 40) (mats[i]).alphaMode
  hcut : ∀ i (hi : i < mats.length),
    List.take 8 (List.drop (base.o + i * 696 + 56) blk) = encodeLE 8 (mats[i]).alphaCutoff.bits.toNat
  hbcf_len : ∀ i (hi : i < mats.length), (mats[i]).pbr.baseColorFactor.length = 4
  hemi_len : ∀ i (hi : i < mats.length), (mats[i]).emissiveFactor.length = 3
  hbcf : ∀ i (hi : i < mats.length) j (hj : j < (mats[i]).pbr.baseColorFactor.length),
    List.take 8 (List.drop (base.o + i * 696 + (88 + 8 * j)) blk) =
      encodeLE 8 ((mats[i]).pbr.baseColorFactor[j]'hj).bits.toNat
  hemi : ∀ i (hi : i < mats.length) j (hj : j < (mats[i]).emissiveFactor.length),
    List.take 8 (List.drop (base.o + i * 696 + (16 + 8 * j)) blk) =
      encodeLE 8 ((mats[i]).emissiveFactor[j]'hj).bits.toNat
  hmet : ∀ i (hi : i < mats.length),
    List.take 8 (List.drop (base.o + i * 696 + 200) blk) =
      encodeLE 8 (mats[i]).pbr.metallicFactor.bits.toNat
  hrgh : ∀ i (hi : i < mats.length),
    List.take 8 (List.drop (base.o + i * 696 + 208) blk) =
      encodeLE 8 (mats[i]).pbr.roughnessFactor.bits.toNat
  hocc : ∀ i (hi : i < mats.length),
    List.take 8 (List.drop (base.o + i * 696 + 464) blk) =
      encodeLE 8 (mats[i]).occlusionTexture.strength.bits.toNat
  htbc : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 124) blk) =
      encodeLE 4 (GlTF.wrap32 (mats[i]).pbr.baseColorTexture.texCoord)
  htmr : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 220) blk) =
      encodeLE 4 (GlTF.wrap32 (mats[i]).pbr.metallicRoughnessTexture.texCoord)
  htn : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 372) blk) =
      encodeLE 4 (GlTF.wrap32 (mats[i]).normalTexture.texCoord)
  hto : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 460) blk) =
      encodeLE 4 (GlTF.wrap32 (mats[i]).occlusionTexture.texCoord)
  hte : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 548) blk) =
      encodeLE 4 (GlTF.wrap32 (mats[i]).emissiveTexture.texCoord)

theorem material_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (mats : List Material) (hM : m mp = some mblk) (hMb : mq + 80 ≤ mblk.length)
    (hptr : 0 < mats.length → List.take 8 (List.drop (mq + 72) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : MatMaskArrayAt m ab ablk mats)
    (hmlit : m 4096 = some Gen.literals) :
    MaskCallsAt m mp mq 72 696 32 mats Validate.materialMask := by
  refine maskCallsAt_of (f := 32) (fn := Gen.tg3__spec_material_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  refine ⟨_, material_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 696)]) m ab.b (ab.o + i * 696) true
    ablk (mats[i]'hi) Gen.literals (frameLocals_one0 _) harr.hm ?_ hmlit rfl
    (harr.halpha i hi) (harr.hcut i hi) (harr.hbcf_len i hi) (harr.hemi_len i hi)
    (harr.hbcf i hi) (harr.hemi i hi) (harr.hmet i hi) (harr.hrgh i hi) (harr.hocc i hi)
    (harr.htbc i hi) (harr.htmr i hi) (harr.htn i hi) (harr.hto i hi) (harr.hte i hi)⟩
  have := harr.hbnd i hi; omega

/-! ## Mesh arrays -/

structure MeshMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (meshes : List Mesh)
    (pbase : Nat → Loc) (pblk : Nat → Block) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < meshes.length), base.o + i * 120 + 32 ≤ blk.length
  hprim : ∀ i (hi : i < meshes.length),
    0 < meshes[i].primitives.length → List.take 8 (List.drop (base.o + i * 120 + 16) blk) = encodeLE 8 (ptrPack (.ptr (pbase i).b (pbase i).o))
  hpbase : ∀ i (hi : i < meshes.length), (pbase i).Ok
  hmpb : ∀ i (hi : i < meshes.length), m (pbase i).b = some (pblk i)
  hcount : ∀ i (hi : i < meshes.length),
    List.take 4 (List.drop (base.o + i * 120 + 24) blk) = encodeLE 4 (meshes[i].primitives.length)
  hlen_lt : ∀ i (hi : i < meshes.length), (meshes[i]).primitives.length < 4294967296
  hprims : ∀ i (hi : i < meshes.length) j (hj : j < (meshes[i]).primitives.length),
    (pbase i).o + j * 120 + 20 + 4 ≤ (pblk i).length ∧
    List.take 4 (List.drop ((pbase i).o + j * 120 + 20) (pblk i)) =
      encodeLE 4 (GlTF.wrap32 ((meshes[i]).primitives[j]'hj).mode)

theorem mesh_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (meshes : List Mesh) (pbase : Nat → Loc) (pblk : Nat → Block)
    (hM : m mp = some mblk) (hMb : mq + 96 ≤ mblk.length)
    (hptr : 0 < meshes.length → List.take 8 (List.drop (mq + 88) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : MeshMaskArrayAt m ab ablk meshes pbase pblk) :
    MaskCallsAt m mp mq 88 120 31 meshes Validate.meshMask := by
  refine maskCallsAt_of (f := 31) (fn := Gen.tg3__spec_mesh_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  have hbnd := harr.hbnd i hi
  obtain ⟨s', hb, _, _, _⟩ := mesh_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 120)]) m
    ab.b (ab.o + i * 120) true ablk (pblk i) (meshes[i]'hi) (pbase i) (frameLocals_one0 _) harr.hm
    (by omega) (harr.hprim i hi) (harr.hpbase i hi) (harr.hmpb i hi) (harr.hcount i hi)
    (harr.hlen_lt i hi) (harr.hprims i hi)
  exact ⟨s', hb⟩

/-! ## Animation arrays -/

structure AnimMaskArrayAt (m : Mem) (base : Loc) (blk : Block) (anms : List Animation)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (sbase : Nat → Loc) (sblk : Nat → Block) where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < anms.length), base.o + i * 120 + 48 ≤ blk.length
  hchptr : ∀ i (hi : i < anms.length),
    0 < anms[i].channels.length → List.take 8 (List.drop (base.o + i * 120 + 16) blk) = encodeLE 8 (ptrPack (.ptr (cbase i).b (cbase i).o))
  hcb : ∀ i (hi : i < anms.length), (cbase i).Ok
  hmcb : ∀ i (hi : i < anms.length), m (cbase i).b = some (cblk i)
  hsmptr : ∀ i (hi : i < anms.length),
    0 < anms[i].samplers.length → List.take 8 (List.drop (base.o + i * 120 + 32) blk) = encodeLE 8 (ptrPack (.ptr (sbase i).b (sbase i).o))
  hsb : ∀ i (hi : i < anms.length), (sbase i).Ok
  hmsb : ∀ i (hi : i < anms.length), m (sbase i).b = some (sblk i)
  hchcount : ∀ i (hi : i < anms.length),
    List.take 4 (List.drop (base.o + i * 120 + 24) blk) = encodeLE 4 (anms[i].channels.length)
  hsmcount : ∀ i (hi : i < anms.length),
    List.take 4 (List.drop (base.o + i * 120 + 40) blk) = encodeLE 4 (anms[i].samplers.length)
  hchlen : ∀ i (hi : i < anms.length), (anms[i]).channels.length < 4294967296
  hsmlen : ∀ i (hi : i < anms.length), (anms[i]).samplers.length < 4294967296
  hchq : ∀ i (hi : i < anms.length) j (hj : j < (anms[i]).channels.length),
    (cbase i).o + j * 176 + 16 + 16 ≤ (cblk i).length
  hchstr : ∀ i (hi : i < anms.length) j (hj : j < (anms[i]).channels.length),
    StrAt m (cblk i) ((cbase i).o + j * 176 + 16) ((anms[i]).channels[j]'hj).path
  hsmq : ∀ i (hi : i < anms.length) j (hj : j < (anms[i]).samplers.length),
    (sbase i).o + j * 96 + 8 + 16 ≤ (sblk i).length
  hsmstr : ∀ i (hi : i < anms.length) j (hj : j < (anms[i]).samplers.length),
    StrAt m (sblk i) ((sbase i).o + j * 96 + 8) ((anms[i]).samplers[j]'hj).interpolation

theorem animation_mask_calls (m : Mem) (mp mq : Nat) (ab : Loc) (mblk ablk : Block)
    (anms : List Animation) (cbase : Nat → Loc) (cblk : Nat → Block)
    (sbase : Nat → Loc) (sblk : Nat → Block)
    (hM : m mp = some mblk) (hMb : mq + 32 ≤ mblk.length)
    (hptr : 0 < anms.length → List.take 8 (List.drop (mq + 24) mblk) = encodeLE 8 (ptrPack (.ptr ab.b ab.o)))
    (hab : ab.Ok) (harr : AnimMaskArrayAt m ab ablk anms cbase cblk sbase sblk)
    (hmlit : m 4096 = some Gen.literals) :
    MaskCallsAt m mp mq 24 120 37 anms Validate.animationMask := by
  refine maskCallsAt_of (f := 37) (fn := Gen.tg3__spec_animation_mask) rfl rfl
    hM (by omega) hptr hab harr.hm (fun i hi => by have := harr.hbnd i hi; omega) ?_
  intro i hi
  have hbnd := harr.hbnd i hi
  obtain ⟨s', hb, _, _, _⟩ := animation_mask_correct (frameLocals [0] [.ptr ab.b (ab.o + i * 120)]) m
    ab.b (ab.o + i * 120) true ablk (cblk i) (sblk i) (anms[i]'hi) (cbase i) (sbase i)
    (frameLocals_one0 _) harr.hm (by omega) (harr.hchptr i hi) (harr.hcb i hi) (harr.hmcb i hi)
    (harr.hsmptr i hi) (harr.hsb i hi) (harr.hmsb i hi) (harr.hchcount i hi)
    (harr.hsmcount i hi) (harr.hchlen i hi) (harr.hsmlen i hi) (harr.hchq i hi)
    (harr.hchstr i hi) (harr.hsmq i hi) (harr.hsmstr i hi) hmlit
  exact ⟨s', hb⟩

/-! ## Model extension arrays (for the model mask) -/

structure ModelMaskAt (m : Mem) (mp mq : Nat) (blk reqblk usedblk : Block)
    (mo : Model) (reqb usedb : Loc) where
  hm : m mp = some blk
  hblk : mq + 324 ≤ blk.length
  hreqptr : 0 < mo.extensionsRequired.length → List.take 8 (List.drop (mq + 312) blk) = encodeLE 8 (ptrPack (.ptr reqb.b reqb.o))
  hreqb : reqb.Ok
  hmreqb : m reqb.b = some reqblk
  husedptr : 0 < mo.extensionsUsed.length → List.take 8 (List.drop (mq + 296) blk) = encodeLE 8 (ptrPack (.ptr usedb.b usedb.o))
  husedb : usedb.Ok
  hmusedb : m usedb.b = some usedblk
  hreqcount : List.take 4 (List.drop (mq + 320) blk) = encodeLE 4 mo.extensionsRequired.length
  husedcount : List.take 4 (List.drop (mq + 304) blk) = encodeLE 4 mo.extensionsUsed.length
  hreqlen : mo.extensionsRequired.length < 4294967296
  husedlen : mo.extensionsUsed.length < 4294967296
  hreqq : ∀ i (hi : i < mo.extensionsRequired.length),
    reqb.o + i * 16 + 16 ≤ reqblk.length
  hreqstr : ∀ i (hi : i < mo.extensionsRequired.length),
    StrAt m reqblk (reqb.o + i * 16) (mo.extensionsRequired[i]'hi)
  husedq : ∀ j (hj : j < mo.extensionsUsed.length),
    usedb.o + j * 16 + 16 ≤ usedblk.length
  husedstr : ∀ j (hj : j < mo.extensionsUsed.length),
    StrAt m usedblk (usedb.o + j * 16) (mo.extensionsUsed[j]'hj)

theorem model_mask_call (loc : Locals) (m : Mem) (rr : Bool)
    (mp mq : Nat) (blk reqblk usedblk : Block) (mo : Model) (reqb usedb : Loc)
    (h0 : loc 0 = some (.ptr mp mq)) (hL : ModelMaskAt m mp mq blk reqblk usedblk mo reqb usedb) :
    EvE Gen.prog ⟨loc, m, rr⟩ (.call 38 [.var 0])
      (.int IntTy.u32 (Validate.modelMask mo).toNat) := by
  have hbody : ∃ s', ExS Gen.prog
      ⟨frameLocals [0] [.ptr mp mq], m, true⟩ Gen.tg3__spec_model_mask.body
      (.ret (some (.int IntTy.u32 (Validate.modelMask mo).toNat))) s' := by
    obtain ⟨s', hb, _, _, _⟩ := model_mask_correct (frameLocals [0] [.ptr mp mq]) m mp mq true
      blk reqblk usedblk mo reqb usedb (frameLocals_one0 _) hL.hm hL.hblk hL.hreqptr hL.hreqb
      hL.hmreqb hL.husedptr hL.husedb hL.hmusedb hL.hreqcount hL.husedcount hL.hreqlen
      hL.husedlen hL.hreqq hL.hreqstr hL.husedq hL.husedstr
    exact ⟨s', hb⟩
  exact evCall1 (f := 38) (fn := Gen.tg3__spec_model_mask) rfl rfl loc m rr
    (.ptr mp mq) _ h0 hbody


/-! ## Bundled spec layout and discharge of `MaskCallsAt` -/

structure SpecModelLayout (m : Mem) (mp mq : Nat) (mblk : Block) (mo : Model) where
  hm : m mp = some mblk
  hmb : mq + 324 ≤ mblk.length
  hlit : m 4096 = some Gen.literals
  -- buffers
  bufbase : Loc
  bufblk : Block
  hbufbase : bufbase.Ok
  hbufptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) = encodeLE 8 (ptrPack (.ptr bufbase.b bufbase.o))
  hbufcount : List.take 4 (List.drop (mq + 48) mblk) = encodeLE 4 mo.buffers.length
  hbuflen : mo.buffers.length < 4294967296
  hbufarr : BufMaskArrayAt m bufbase bufblk mo.buffers
  -- bufferViews
  bvbase : Loc
  bvblk : Block
  hbvbase : bvbase.Ok
  hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) = encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o))
  hbvcount : List.take 4 (List.drop (mq + 64) mblk) = encodeLE 4 mo.bufferViews.length
  hbvlen : mo.bufferViews.length < 4294967296
  hbvarr : BVSpecArrayAt m bvbase bvblk mo.bufferViews
  -- accessors
  accbase : Loc
  accblk : Block
  haccbase : accbase.Ok
  haccptr : 0 < mo.accessors.length → List.take 8 (List.drop (mq + 8) mblk) = encodeLE 8 (ptrPack (.ptr accbase.b accbase.o))
  hacccount : List.take 4 (List.drop (mq + 16) mblk) = encodeLE 4 mo.accessors.length
  hacclen : mo.accessors.length < 4294967296
  haccarr : AccMaskArrayAt m accbase accblk mo.accessors
  -- meshes
  meshbase : Loc
  meshblk : Block
  hmeshbase : meshbase.Ok
  hmeshptr : 0 < mo.meshes.length → List.take 8 (List.drop (mq + 88) mblk) = encodeLE 8 (ptrPack (.ptr meshbase.b meshbase.o))
  hmeshcount : List.take 4 (List.drop (mq + 96) mblk) = encodeLE 4 mo.meshes.length
  hmeshlen : mo.meshes.length < 4294967296
  pbase : Nat → Loc
  pblk : Nat → Block
  hmeshes : MeshMaskArrayAt m meshbase meshblk mo.meshes pbase pblk
  -- materials
  matbase : Loc
  matblk : Block
  hmatbase : matbase.Ok
  hmatptr : 0 < mo.materials.length → List.take 8 (List.drop (mq + 72) mblk) = encodeLE 8 (ptrPack (.ptr matbase.b matbase.o))
  hmatcount : List.take 4 (List.drop (mq + 80) mblk) = encodeLE 4 mo.materials.length
  hmatlen : mo.materials.length < 4294967296
  hmats : MatMaskArrayAt m matbase matblk mo.materials
  -- cameras
  cambase : Loc
  camblk : Block
  hcambase : cambase.Ok
  hcamptr : 0 < mo.cameras.length → List.take 8 (List.drop (mq + 184) mblk) = encodeLE 8 (ptrPack (.ptr cambase.b cambase.o))
  hcamcount : List.take 4 (List.drop (mq + 192) mblk) = encodeLE 4 mo.cameras.length
  hcamlen : mo.cameras.length < 4294967296
  hcams : CamMaskArrayAt m cambase camblk mo.cameras
  -- samplers
  smpbase : Loc
  smpblk : Block
  hsmpbase : smpbase.Ok
  hsmpptr : 0 < mo.samplers.length → List.take 8 (List.drop (mq + 168) mblk) = encodeLE 8 (ptrPack (.ptr smpbase.b smpbase.o))
  hsmpcount : List.take 4 (List.drop (mq + 176) mblk) = encodeLE 4 mo.samplers.length
  hsmplen : mo.samplers.length < 4294967296
  hsamps : SamplerMaskArrayAt m smpbase smpblk mo.samplers
  -- skins
  skbase : Loc
  skblk : Block
  hskbase : skbase.Ok
  hskptr : 0 < mo.skins.length → List.take 8 (List.drop (mq + 152) mblk) = encodeLE 8 (ptrPack (.ptr skbase.b skbase.o))
  hskcount : List.take 4 (List.drop (mq + 160) mblk) = encodeLE 4 mo.skins.length
  hsklen : mo.skins.length < 4294967296
  hskins : SkinMaskArrayAt m skbase skblk mo.skins
  -- lights
  lgtbase : Loc
  lgtblk : Block
  hlgtbase : lgtbase.Ok
  hlgtptr : 0 < mo.lights.length → List.take 8 (List.drop (mq + 216) mblk) = encodeLE 8 (ptrPack (.ptr lgtbase.b lgtbase.o))
  hlgtcount : List.take 4 (List.drop (mq + 224) mblk) = encodeLE 4 mo.lights.length
  hlgtlen : mo.lights.length < 4294967296
  hlgts : LightMaskArrayAt m lgtbase lgtblk mo.lights
  -- animations
  anbase : Loc
  anblk : Block
  hanbase : anbase.Ok
  hanptr : 0 < mo.animations.length → List.take 8 (List.drop (mq + 24) mblk) = encodeLE 8 (ptrPack (.ptr anbase.b anbase.o))
  hancount : List.take 4 (List.drop (mq + 32) mblk) = encodeLE 4 mo.animations.length
  hanlen : mo.animations.length < 4294967296
  cbase : Nat → Loc
  cblk : Nat → Block
  sbase : Nat → Loc
  sblk : Nat → Block
  hanims : AnimMaskArrayAt m anbase anblk mo.animations cbase cblk sbase sblk
  -- model extension arrays
  reqblk : Block
  usedblk : Block
  reqb : Loc
  usedb : Loc
  hmodel : ModelMaskAt m mp mq mblk reqblk usedblk mo reqb usedb

theorem spec_ok_correct_layout (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hL : SpecModelLayout m mp mq mblk mo) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_ok.body
      (retB (Validate.specOk mo)) st' ∧ st'.mem = m ∧ st'.locals 0 = loc 0 := by
  have hmell := hL.hm
  have hM : ∀ (lc : Locals) (rr : Bool), lc 0 = some (.ptr mp mq) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 38 [.var 0])
        (.int IntTy.u32 (Validate.modelMask mo).toNat) := fun lc rr h =>
    model_mask_call lc m rr mp mq mblk hL.reqblk hL.usedblk mo hL.reqb hL.usedb h hL.hmodel
  have hBuf : MaskArr m mp mq mblk 48 40 128 28 mo.buffers Validate.bufferMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hbufcount, len := hL.hbuflen,
      calls := buffer_mask_calls m mp mq hL.bufbase mblk hL.bufblk mo.buffers hL.hm
        (by have := hL.hmb; omega) hL.hbufptr hL.hbufbase hL.hbufarr }
  have hBV : MaskArr m mp mq mblk 64 56 128 29 mo.bufferViews Validate.bufferViewMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hbvcount, len := hL.hbvlen,
      calls := buffer_view_mask_calls m mp mq hL.bvbase mblk hL.bvblk mo.bufferViews hL.hm
        (by have := hL.hmb; omega) hL.hbvptr hL.hbvbase hL.hbvarr }
  have hAcc : MaskArr m mp mq mblk 16 8 416 30 mo.accessors Validate.accessorMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hacccount, len := hL.hacclen,
      calls := accessor_mask_calls m mp mq hL.accbase mblk hL.accblk mo.accessors hL.hm
        (by have := hL.hmb; omega) hL.haccptr hL.haccbase hL.haccarr }
  have hMesh : MaskArr m mp mq mblk 96 88 120 31 mo.meshes Validate.meshMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hmeshcount, len := hL.hmeshlen,
      calls := mesh_mask_calls m mp mq hL.meshbase mblk hL.meshblk mo.meshes hL.pbase hL.pblk
        hL.hm (by have := hL.hmb; omega) hL.hmeshptr hL.hmeshbase hL.hmeshes }
  have hMat : MaskArr m mp mq mblk 80 72 696 32 mo.materials Validate.materialMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hmatcount, len := hL.hmatlen,
      calls := material_mask_calls m mp mq hL.matbase mblk hL.matblk mo.materials hL.hm
        (by have := hL.hmb; omega) hL.hmatptr hL.hmatbase hL.hmats hL.hlit }
  have hCam : MaskArr m mp mq mblk 192 184 312 33 mo.cameras Validate.cameraMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hcamcount, len := hL.hcamlen,
      calls := camera_mask_calls m mp mq hL.cambase mblk hL.camblk mo.cameras hL.hm
        (by have := hL.hmb; omega) hL.hcamptr hL.hcambase hL.hcams hL.hlit }
  have hSmp : MaskArr m mp mq mblk 176 168 104 34 mo.samplers Validate.samplerMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hsmpcount, len := hL.hsmplen,
      calls := sampler_mask_calls m mp mq hL.smpbase mblk hL.smpblk mo.samplers hL.hm
        (by have := hL.hmb; omega) hL.hsmpptr hL.hsmpbase hL.hsamps }
  have hSkin : MaskArr m mp mq mblk 160 152 112 35 mo.skins Validate.skinMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hskcount, len := hL.hsklen,
      calls := skin_mask_calls m mp mq hL.skbase mblk hL.skblk mo.skins hL.hm
        (by have := hL.hmb; omega) hL.hskptr hL.hskbase hL.hskins }
  have hLight : MaskArr m mp mq mblk 224 216 232 36 mo.lights Validate.lightMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hlgtcount, len := hL.hlgtlen,
      calls := light_mask_calls m mp mq hL.lgtbase mblk hL.lgtblk mo.lights hL.hm
        (by have := hL.hmb; omega) hL.hlgtptr hL.hlgtbase hL.hlgts hL.hlit }
  have hAnim : MaskArr m mp mq mblk 32 24 120 37 mo.animations Validate.animationMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hancount, len := hL.hanlen,
      calls := animation_mask_calls m mp mq hL.anbase mblk hL.anblk mo.animations
        hL.cbase hL.cblk hL.sbase hL.sblk hL.hm (by have := hL.hmb; omega)
        hL.hanptr hL.hanbase hL.hanims hL.hlit }
  exact spec_ok_correct loc m ro mp mq mblk mo h0 hmell hM hBuf hBV hAcc hMesh hMat hCam hSmp
    hSkin hLight hAnim


theorem spec_ok_call (loc : Locals) (m : Mem) (rr : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hL : SpecModelLayout m mp mq mblk mo) :
    EvE Gen.prog ⟨loc, m, rr⟩ (.call 50 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.specOk mo))) := by
  have hbody : ∃ s', ExS Gen.prog
      ⟨frameLocals [0] [.ptr mp mq], m, true⟩ Gen.tg3__spec_ok.body
      (.ret (some (.int IntTy.i32 (flagNat (Validate.specOk mo))))) s' := by
    obtain ⟨st', hx, _, _⟩ := spec_ok_correct_layout (frameLocals [0] [.ptr mp mq]) m true
      mp mq mblk mo (frameLocals_one0 _) hL
    exact ⟨st', by simpa [retB, flagNat] using hx⟩
  exact evCall1 (f := 50) (fn := Gen.tg3__spec_ok) rfl rfl loc m rr
    (.ptr mp mq) _ h0 hbody

theorem validate_code_correct_spec_layout (loc : Locals) (m : Mem) (ro : Bool)
    (o : Validate.Options) (mo : Model) (mp mq : Nat) (mblk : Block)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.i32 (flagNat o.validateIndices)))
    (h2 : loc 2 = some (.int IntTy.i32 (flagNat o.validateRanges)))
    (h3 : loc 3 = some (.int IntTy.i32 (flagNat (o.strictness == .strict))))
    (hI : EvE Gen.prog ⟨loc, m, ro⟩ (.call 23 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.indicesOk mo))))
    (hR : EvE Gen.prog ⟨loc, m, ro⟩ (.call 24 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.rangesOk mo))))
    (hL : SpecModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__validate_code.body
      (.ret (some (.int IntTy.i32 (Code.toC (Validate.validate o mo))))) ⟨loc, m, ro⟩ :=
  validate_code_correct loc m ro o mo h1 h2 h3 hI hR (spec_ok_call loc m ro mp mq mblk mo h0 hL)

end GlTF.C.Proofs
