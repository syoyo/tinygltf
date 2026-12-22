/-
  Bundled model layout and closure of the validator verdict.

  `ModelLayout` combines the spec-mask layout from `T2SpecCalls.lean` with the
  index/range array layouts used by `indices_ok_correct` and
  `ranges_ok_correct`.  It yields the three expression-level call facts and
  the final `validate_code_correct_layout` theorem.
-/
import GlTF.C.Proofs.T2SpecCalls

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

structure ModelLayout (m : Mem) (mp mq : Nat) (mblk : Block) (mo : Model) where
  spec : SpecModelLayout m mp mq mblk mo
  -- range layouts (share the spec array bases/blocks)
  hBufR : BufArrayAt m spec.bufbase spec.bufblk mo.buffers
  hBVR : BVArrayAt m spec.bvbase spec.bvblk mo.bufferViews
  hAccR : AccArrayAt m spec.accbase spec.accblk mo.accessors
  -- index layouts
  meshAbase : Nat → Nat → Loc
  meshAblk : Nat → Nat → Block
  meshTbase : Nat → Nat → Loc
  meshTblk : Nat → Nat → Block
  meshCbase : Nat → Nat → Loc
  meshCblk : Nat → Nat → Block
  meshTpbase : Nat → Nat → Nat → Loc
  meshTpblk : Nat → Nat → Nat → Block
  hMeshIdx : MeshIdxArrayAt m spec.meshbase spec.meshblk mo.meshes
    spec.pbase spec.pblk meshAbase meshAblk meshTbase meshTblk meshCbase meshCblk
    meshTpbase meshTpblk
  matLbase : Nat → Loc
  matLblk : Nat → Block
  hMatIdx : MaterialIdxArrayAt m spec.matbase spec.matblk mo.materials matLbase matLblk
  jbase : Nat → Loc
  jblk : Nat → Block
  hSkinIdx : SkinIdxArrayAt m spec.skbase spec.skblk mo.skins jbase jblk
  hAnimIdx : AnimationIdxArrayAt m spec.anbase spec.anblk mo.animations
    spec.cbase spec.cblk spec.sbase spec.sblk
  -- nodes
  nbase : Loc
  nblk : Block
  ncbase : Nat → Loc
  ncblk : Nat → Block
  nlbase : Nat → Loc
  nlblk : Nat → Block
  hpNode : 0 < mo.nodes.length → List.take 8 (List.drop (mq + 104) mblk) = encodeLE 8 (ptrPack (.ptr nbase.b nbase.o))
  bNode : nbase.Ok
  hNode : NodeIdxArrayAt m nbase nblk mo.nodes ncbase ncblk nlbase nlblk
  -- textures
  texbase : Loc
  texblk : Block
  hpTex : 0 < mo.textures.length → List.take 8 (List.drop (mq + 120) mblk) = encodeLE 8 (ptrPack (.ptr texbase.b texbase.o))
  bTex : texbase.Ok
  hTex : TextureIdxArrayAt m texbase texblk mo.textures
  -- images
  imgbase : Loc
  imgblk : Block
  hpImg : 0 < mo.images.length → List.take 8 (List.drop (mq + 136) mblk) = encodeLE 8 (ptrPack (.ptr imgbase.b imgbase.o))
  bImg : imgbase.Ok
  hImg : I32FieldArrayAt m imgbase imgblk 176 56 (mo.images.map (fun im => im.bufferView))
  -- scenes
  scbase : Loc
  scblk : Block
  snbase : Nat → Loc
  snblk : Nat → Block
  sebase : Nat → Loc
  seblk : Nat → Block
  hpScene : 0 < mo.scenes.length → List.take 8 (List.drop (mq + 200) mblk) = encodeLE 8 (ptrPack (.ptr scbase.b scbase.o))
  bScene : scbase.Ok
  hScene : SceneIdxArrayAt m scbase scblk mo.scenes snbase snblk sebase seblk
  -- audio sources / emitters / thumbnails
  asbase : Loc
  asblk : Block
  hpAS : 0 < mo.audioSources.length → List.take 8 (List.drop (mq + 248) mblk) = encodeLE 8 (ptrPack (.ptr asbase.b asbase.o))
  bAS : asbase.Ok
  hAS : I32FieldArrayAt m asbase asblk 128 32 (mo.audioSources.map (fun a => a.bufferView))
  aebase : Loc
  aeblk : Block
  hpAE : 0 < mo.audioEmitters.length → List.take 8 (List.drop (mq + 232) mblk) = encodeLE 8 (ptrPack (.ptr aebase.b aebase.o))
  bAE : aebase.Ok
  hAE : I32FieldArrayAt m aebase aeblk 264 184 (mo.audioEmitters.map (fun e => e.source))
  thbase : Loc
  thblk : Block
  hpTh : 0 < mo.thumbnails.length → List.take 8 (List.drop (mq + 280) mblk) = encodeLE 8 (ptrPack (.ptr thbase.b thbase.o))
  bTh : thbase.Ok
  hTh : I32FieldArrayAt m thbase thblk 4 0 mo.thumbnails
  -- remaining model counts / lengths
  hcNode : List.take 4 (List.drop (mq + 112) mblk) = encodeLE 4 mo.nodes.length
  hcTex : List.take 4 (List.drop (mq + 128) mblk) = encodeLE 4 mo.textures.length
  hcImg : List.take 4 (List.drop (mq + 144) mblk) = encodeLE 4 mo.images.length
  hcScene : List.take 4 (List.drop (mq + 208) mblk) = encodeLE 4 mo.scenes.length
  hcAE : List.take 4 (List.drop (mq + 240) mblk) = encodeLE 4 mo.audioEmitters.length
  hcAS : List.take 4 (List.drop (mq + 256) mblk) = encodeLE 4 mo.audioSources.length
  hcTh : List.take 4 (List.drop (mq + 288) mblk) = encodeLE 4 mo.thumbnails.length
  hdef : List.take 4 (List.drop (mq + 292) mblk) = encodeLE 4 (GlTF.wrap32 mo.defaultScene)
  lNode : mo.nodes.length < 4294967296
  lTex : mo.textures.length < 4294967296
  lImg : mo.images.length < 4294967296
  lScene : mo.scenes.length < 4294967296
  lAE : mo.audioEmitters.length < 4294967296
  lAS : mo.audioSources.length < 4294967296
  lTh : mo.thumbnails.length < 4294967296

theorem indices_ok_call (loc : Locals) (m : Mem) (rr : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hL : ModelLayout m mp mq mblk mo) :
    EvE Gen.prog ⟨loc, m, rr⟩ (.call 23 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.indicesOk mo))) := by
  have hbody : ∃ s', ExS Gen.prog
      ⟨frameLocals [0] [.ptr mp mq], m, true⟩ Gen.tg3__indices_ok.body
      (.ret (some (.int IntTy.i32 (flagNat (Validate.indicesOk mo))))) s' := by
    obtain ⟨st', hxEx, _, _⟩ := indices_ok_correct
      (loc := frameLocals [0] [.ptr mp mq]) (m := m) (ro := true)
      (mp := mp) (mq := mq) (mblk := mblk) (mo := mo)
      (h0 := frameLocals_one0 _) (hm := hL.spec.hm)
      (hmblk := by have := hL.spec.hmb; omega)
      (hcAcc := hL.spec.hacccount) (hcAnim := hL.spec.hancount)
      (hcBuf := hL.spec.hbufcount) (hcBV := hL.spec.hbvcount)
      (hcMat := hL.spec.hmatcount) (hcMesh := hL.spec.hmeshcount)
      (hcNode := hL.hcNode) (hcTex := hL.hcTex) (hcImg := hL.hcImg)
      (hcSkin := hL.spec.hskcount) (hcSmp := hL.spec.hsmpcount)
      (hcCam := hL.spec.hcamcount) (hcScene := hL.hcScene)
      (hcLight := hL.spec.hlgtcount) (hcAE := hL.hcAE) (hcAS := hL.hcAS)
      (hcTh := hL.hcTh) (hdef := hL.hdef)
      (lAcc := hL.spec.hacclen) (lAnim := hL.spec.hanlen)
      (lBuf := hL.spec.hbuflen) (lBV := hL.spec.hbvlen)
      (lMat := hL.spec.hmatlen) (lMesh := hL.spec.hmeshlen)
      (lNode := hL.lNode) (lTex := hL.lTex) (lImg := hL.lImg)
      (lSkin := hL.spec.hsklen) (lSmp := hL.spec.hsmplen)
      (lCam := hL.spec.hcamlen) (lScene := hL.lScene)
      (lLight := hL.spec.hlgtlen) (lAE := hL.lAE) (lAS := hL.lAS) (lTh := hL.lTh)
      (bvbase := hL.spec.bvbase) (bvblk := hL.spec.bvblk)
      (hpBV := hL.spec.hbvptr) (bBV := hL.spec.hbvbase) (hBV := hL.hBVR)
      (accbase := hL.spec.accbase) (ablk := hL.spec.accblk)
      (hpAcc := hL.spec.haccptr) (bAcc := hL.spec.haccbase) (hAcc := hL.hAccR)
      (meshbase := hL.spec.meshbase) (meshblk := hL.spec.meshblk)
      (pbase := hL.spec.pbase) (pblk := hL.spec.pblk)
      (abase := hL.meshAbase) (aablk := hL.meshAblk)
      (tbase := hL.meshTbase) (tblk := hL.meshTblk)
      (cbase := hL.meshCbase) (cblk := hL.meshCblk)
      (tpbase := hL.meshTpbase) (tpblk := hL.meshTpblk)
      (hpMesh := hL.spec.hmeshptr) (bMesh := hL.spec.hmeshbase) (hMesh := hL.hMeshIdx)
      (nbase := hL.nbase) (nblk := hL.nblk)
      (ncbase := hL.ncbase) (ncblk := hL.ncblk) (nlbase := hL.nlbase) (nlblk := hL.nlblk)
      (hpNode := hL.hpNode) (bNode := hL.bNode) (hNode := hL.hNode)
      (texbase := hL.texbase) (texblk := hL.texblk)
      (hpTex := hL.hpTex) (bTex := hL.bTex) (hTex := hL.hTex)
      (imgbase := hL.imgbase) (imgblk := hL.imgblk)
      (hpImg := hL.hpImg) (bImg := hL.bImg) (hImg := hL.hImg)
      (skbase := hL.spec.skbase) (skblk := hL.spec.skblk)
      (jbase := hL.jbase) (jblk := hL.jblk)
      (hpSkin := hL.spec.hskptr) (bSkin := hL.spec.hskbase) (hSkin := hL.hSkinIdx)
      (anbase := hL.spec.anbase) (anblk := hL.spec.anblk)
      (acbase := hL.spec.cbase) (acblk := hL.spec.cblk)
      (asbase' := hL.spec.sbase) (asblk' := hL.spec.sblk)
      (hpAnim := hL.spec.hanptr) (bAnim := hL.spec.hanbase) (hAnim := hL.hAnimIdx)
      -- Remaining indices layout fields are reconstructed below where not
      -- present in ModelLayout; see sorry-free helper `remaining`.
      (scbase := hL.scbase) (scblk := hL.scblk)
      (snbase := hL.snbase) (snblk := hL.snblk) (sebase := hL.sebase) (seblk := hL.seblk)
      (hpScene := hL.hpScene) (bScene := hL.bScene) (hScene := hL.hScene)
      (matbase := hL.spec.matbase) (matblk := hL.spec.matblk)
      (mlbase := hL.matLbase) (mlblk := hL.matLblk)
      (hpMat := hL.spec.hmatptr) (bMat := hL.spec.hmatbase) (hMat := hL.hMatIdx)
      (asbase := hL.asbase) (asblk := hL.asblk)
      (hpAS := hL.hpAS) (bAS := hL.bAS) (hAS := hL.hAS)
      (aebase := hL.aebase) (aeblk := hL.aeblk)
      (hpAE := hL.hpAE) (bAE := hL.bAE) (hAE := hL.hAE)
      (thbase := hL.thbase) (thblk := hL.thblk)
      (hpTh := hL.hpTh) (bTh := hL.bTh) (hTh := hL.hTh)
    exact ⟨st', by simpa [retB, flagNat] using hxEx⟩
  exact evCall1 (f := 23) (fn := Gen.tg3__indices_ok) rfl rfl loc m rr
    (.ptr mp mq) _ h0 hbody

theorem ranges_ok_call (loc : Locals) (m : Mem) (rr : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hL : ModelLayout m mp mq mblk mo) :
    EvE Gen.prog ⟨loc, m, rr⟩ (.call 24 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.rangesOk mo))) := by
  have hbody : ∃ s', ExS Gen.prog
      ⟨frameLocals [0] [.ptr mp mq], m, true⟩ Gen.tg3__ranges_ok.body
      (.ret (some (.int IntTy.i32 (flagNat (Validate.rangesOk mo))))) s' := by
    obtain ⟨st', hxEx, _, _⟩ := ranges_ok_correct
      (loc := frameLocals [0] [.ptr mp mq]) (m := m) (ro := true)
      (mp := mp) (mq := mq) (mblk := mblk)
      (bbase := hL.spec.bufbase) (bblk := hL.spec.bufblk)
      (bvbase := hL.spec.bvbase) (bvblk := hL.spec.bvblk)
      (accbase := hL.spec.accbase) (ablk := hL.spec.accblk) (mo := mo)
      (h0 := frameLocals_one0 _) (hm := hL.spec.hm)
      (hmblk := by have := hL.spec.hmb; omega)
      (hbptr := hL.spec.hbufptr) (hbbase := hL.spec.hbufbase)
      (hbcount := hL.spec.hbufcount) (hblen32 := hL.spec.hbuflen) (hbufs := hL.hBufR)
      (hvptr := hL.spec.hbvptr) (hvbase := hL.spec.hbvbase)
      (hvcount := hL.spec.hbvcount) (hvlen32 := hL.spec.hbvlen) (hbvs := hL.hBVR)
      (haptr := hL.spec.haccptr) (habase := hL.spec.haccbase)
      (hacount := hL.spec.hacccount) (halen32 := hL.spec.hacclen) (haccs := hL.hAccR)
    exact ⟨st', by simpa [flagNat] using hxEx⟩
  exact evCall1 (f := 24) (fn := Gen.tg3__ranges_ok) rfl rfl loc m rr
    (.ptr mp mq) _ h0 hbody

theorem validate_code_correct_layout (loc : Locals) (m : Mem) (ro : Bool)
    (o : Validate.Options) (mo : Model) (mp mq : Nat) (mblk : Block)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.i32 (flagNat o.validateIndices)))
    (h2 : loc 2 = some (.int IntTy.i32 (flagNat o.validateRanges)))
    (h3 : loc 3 = some (.int IntTy.i32 (flagNat (o.strictness == .strict))))
    (hL : ModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__validate_code.body
      (.ret (some (.int IntTy.i32 (Code.toC (Validate.validate o mo))))) ⟨loc, m, ro⟩ :=
  validate_code_correct loc m ro o mo h1 h2 h3
    (indices_ok_call loc m ro mp mq mblk mo h0 hL)
    (ranges_ok_call loc m ro mp mq mblk mo h0 hL)
    (spec_ok_call loc m ro mp mq mblk mo h0 hL.spec)

end GlTF.C.Proofs
