/-
  T2 indices, final composition: `tg3__indices_ok` returns 1 iff
  `Validate.indicesOk` holds (and 0 otherwise), without touching memory.

  The 13 per-array loop refinements and the default-scene precheck live in
  `T2Indices.lean`; this file chains them.  The outer locals 3–6 (accessor,
  bufferView, node and texture counts) survive each loop by the syntactic
  frame rule `ExS.frame` (`GlTF/C/Frame.lean`).
-/
import GlTF.C.Proofs.T2Indices
import GlTF.C.Frame
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Return value `1`/`0` of a boolean verdict. -/
abbrev retB (b : Bool) : Outcome :=
  .ret (some (.int IntTy.i32 (if b then 1 else 0)))

/-- Check outcome: continue on success, `return 0` on failure. -/
abbrev chkO (b : Bool) : Outcome :=
  if b then .normal else .ret (some (.int IntTy.i32 0))

/-- Chain a check `A` before `rest`. -/
theorem chk_seq {p : Prog} {s0 : State} {A rest : Stmt} {c r : Bool}
    (P Q : State → Prop)
    (hA : ∃ s1, ExS p s0 A (chkO c) s1 ∧ P s1)
    (hR : c = true → ∀ s1, P s1 → ∃ s2, ExS p s1 rest (retB r) s2 ∧ Q s2)
    (hPQ : ∀ s, P s → Q s) :
    ∃ s2, ExS p s0 (.seq A rest) (retB (c && r)) s2 ∧ Q s2 := by
  obtain ⟨s1, hA, hP⟩ := hA
  cases c
  · exact ⟨s1, ExS.seq_ret (by simpa [chkO] using hA), by simpa using hPQ s1 hP⟩
  · obtain ⟨s2, hR, hQ⟩ := hR rfl s1 hP
    exact ⟨s2, ExS.seq (by simpa [chkO] using hA) hR, by simpa using hQ⟩

/-- Frame invariant kept across the loops of `tg3__indices_ok`. -/
def IdxInv (m : Mem) (mp mq n3 n4 n5 n6 : Nat) (st : State) : Prop :=
  st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
  st.locals 3 = some (.int IntTy.u32 n3) ∧
  st.locals 4 = some (.int IntTy.u32 n4) ∧
  st.locals 5 = some (.int IntTy.u32 n5) ∧
  st.locals 6 = some (.int IntTy.u32 n6)

/-- `i = 0` followed by one checking loop, under the frame invariant. -/
theorem idx_block_exs (m : Mem) (mp mq n3 n4 n5 n6 : Nat)
    (L : Stmt) (c : Bool)
    (hw3 : L.writes 3 = false) (hw4 : L.writes 4 = false)
    (hw5 : L.writes 5 = false) (hw6 : L.writes 6 = false)
    (hL : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 0) →
      lc 3 = some (.int IntTy.u32 n3) → lc 4 = some (.int IntTy.u32 n4) →
      lc 5 = some (.int IntTy.u32 n5) → lc 6 = some (.int IntTy.u32 n6) →
      ∃ st', ExS Gen.prog ⟨lc, m, rr⟩ L (chkO c) st' ∧
        st'.mem = m ∧ st'.locals 0 = lc 0)
    (st : State) (hI : IdxInv m mp mq n3 n4 n5 n6 st) :
    ∃ s1, ExS Gen.prog st
      (.seq (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) L)
      (chkO c) s1 ∧ IdxInv m mp mq n3 n4 n5 n6 s1 := by
  obtain ⟨lc, mm, rr⟩ := st
  obtain ⟨hm, h0, h3, h4, h5, h6⟩ := hI
  dsimp only at hm h0 h3 h4 h5 h6
  subst hm
  let lZ : Locals := lc.upd 1 (.int IntTy.u32 0)
  have hZ : ExS Gen.prog ⟨lc, mm, rr⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal ⟨lZ, mm, rr⟩ :=
    ExS.set (i := 1)
      (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
  have e : ∀ j, j ≠ 1 → lZ j = lc j := by
    intro j hj; simp [lZ, Locals.upd, hj]
  obtain ⟨s1, hS, hm1, h01⟩ := hL lZ rr
    (by rw [e 0 (by decide)]; exact h0) (by simp [lZ, Locals.upd])
    (by rw [e 3 (by decide)]; exact h3) (by rw [e 4 (by decide)]; exact h4)
    (by rw [e 5 (by decide)]; exact h5) (by rw [e 6 (by decide)]; exact h6)
  refine ⟨s1, ExS.seq hZ hS, hm1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h01, e 0 (by decide)]; exact h0
  · rw [ExS.frame 3 hw3 hS]; show lZ 3 = _; rw [e 3 (by decide)]; exact h3
  · rw [ExS.frame 4 hw4 hS]; show lZ 4 = _; rw [e 4 (by decide)]; exact h4
  · rw [ExS.frame 5 hw5 hS]; show lZ 5 = _; rw [e 5 (by decide)]; exact h5
  · rw [ExS.frame 6 hw6 hS]; show lZ 6 = _; rw [e 6 (by decide)]; exact h6

/-- Block form usable by `chk_seq` (with the continuation in `hR`). -/
theorem idx_chain (m : Mem) (mp mq n3 n4 n5 n6 : Nat)
    (L rest : Stmt) (c r : Bool)
    (hw3 : L.writes 3 = false) (hw4 : L.writes 4 = false)
    (hw5 : L.writes 5 = false) (hw6 : L.writes 6 = false)
    (hL : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 0) →
      lc 3 = some (.int IntTy.u32 n3) → lc 4 = some (.int IntTy.u32 n4) →
      lc 5 = some (.int IntTy.u32 n5) → lc 6 = some (.int IntTy.u32 n6) →
      ∃ st', ExS Gen.prog ⟨lc, m, rr⟩ L (chkO c) st' ∧
        st'.mem = m ∧ st'.locals 0 = lc 0)
    (hR : ∀ st, IdxInv m mp mq n3 n4 n5 n6 st →
      ∃ s2, ExS Gen.prog st rest (retB r) s2 ∧ IdxInv m mp mq n3 n4 n5 n6 s2)
    (st : State) (hI : IdxInv m mp mq n3 n4 n5 n6 st) :
    ∃ s2, ExS Gen.prog st
      (.seq (.seq (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) L) rest)
      (retB (c && r)) s2 ∧ IdxInv m mp mq n3 n4 n5 n6 s2 :=
  chk_seq _ _ (idx_block_exs m mp mq n3 n4 n5 n6 L c hw3 hw4 hw5 hw6 hL st hI)
    (fun _ s1 h => hR s1 h) (fun _ h => h)

/-- The final `return 1`. -/
theorem idx_ret1 (m : Mem) (mp mq n3 n4 n5 n6 : Nat)
    (st : State) (hI : IdxInv m mp mq n3 n4 n5 n6 st) :
    ∃ s2, ExS Gen.prog st (.ret (some (.const (.int IntTy.i32 1))))
      (retB true) s2 ∧ IdxInv m mp mq n3 n4 n5 n6 s2 :=
  ⟨st, ExS.ret (EvE.const _), hI⟩

theorem primAttr_all (p : Primitive) (f : Int32 → Bool) :
    (PrimAttrValues p).all f = p.attributes.all (fun kv => f kv.2) := by
  simp [PrimAttrValues, List.all_map, Function.comp_def]

theorem primTarget_all (p : Primitive) (f : Int32 → Bool) :
    (PrimTargetValues p).all (fun vs => vs.all f) =
      p.targets.all (fun t => t.all (fun kv => f kv.2)) := by
  simp [PrimTargetValues, List.all_map, Function.comp_def]

/-- **`tg3__indices_ok` refines `Validate.indicesOk`.**  From a model pointer
    and the per-array layout relations, the C predicate returns `1` iff
    `Validate.indicesOk` holds and `0` otherwise, leaves memory unchanged, and
    preserves the model pointer. -/
theorem indices_ok_correct
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 296 ≤ mblk.length)
    -- counts (all `uint32_t`)
    (hcAcc : List.take 4 (List.drop (mq + 16) mblk) = encodeLE 4 mo.accessors.length)
    (hcAnim : List.take 4 (List.drop (mq + 32) mblk) = encodeLE 4 mo.animations.length)
    (hcBuf : List.take 4 (List.drop (mq + 48) mblk) = encodeLE 4 mo.buffers.length)
    (hcBV : List.take 4 (List.drop (mq + 64) mblk) = encodeLE 4 mo.bufferViews.length)
    (hcMat : List.take 4 (List.drop (mq + 80) mblk) = encodeLE 4 mo.materials.length)
    (hcMesh : List.take 4 (List.drop (mq + 96) mblk) = encodeLE 4 mo.meshes.length)
    (hcNode : List.take 4 (List.drop (mq + 112) mblk) = encodeLE 4 mo.nodes.length)
    (hcTex : List.take 4 (List.drop (mq + 128) mblk) = encodeLE 4 mo.textures.length)
    (hcImg : List.take 4 (List.drop (mq + 144) mblk) = encodeLE 4 mo.images.length)
    (hcSkin : List.take 4 (List.drop (mq + 160) mblk) = encodeLE 4 mo.skins.length)
    (hcSmp : List.take 4 (List.drop (mq + 176) mblk) = encodeLE 4 mo.samplers.length)
    (hcCam : List.take 4 (List.drop (mq + 192) mblk) = encodeLE 4 mo.cameras.length)
    (hcScene : List.take 4 (List.drop (mq + 208) mblk) = encodeLE 4 mo.scenes.length)
    (hcLight : List.take 4 (List.drop (mq + 224) mblk) = encodeLE 4 mo.lights.length)
    (hcAE : List.take 4 (List.drop (mq + 240) mblk) = encodeLE 4 mo.audioEmitters.length)
    (hcAS : List.take 4 (List.drop (mq + 256) mblk) = encodeLE 4 mo.audioSources.length)
    (hcTh : List.take 4 (List.drop (mq + 288) mblk) = encodeLE 4 mo.thumbnails.length)
    (hdef : List.take 4 (List.drop (mq + 292) mblk) =
      encodeLE 4 (GlTF.wrap32 mo.defaultScene))
    (lAcc : mo.accessors.length < 4294967296) (lAnim : mo.animations.length < 4294967296)
    (lBuf : mo.buffers.length < 4294967296) (lBV : mo.bufferViews.length < 4294967296)
    (lMat : mo.materials.length < 4294967296) (lMesh : mo.meshes.length < 4294967296)
    (lNode : mo.nodes.length < 4294967296) (lTex : mo.textures.length < 4294967296)
    (lImg : mo.images.length < 4294967296) (lSkin : mo.skins.length < 4294967296)
    (lSmp : mo.samplers.length < 4294967296) (lCam : mo.cameras.length < 4294967296)
    (lScene : mo.scenes.length < 4294967296) (lLight : mo.lights.length < 4294967296)
    (lAE : mo.audioEmitters.length < 4294967296) (lAS : mo.audioSources.length < 4294967296)
    (lTh : mo.thumbnails.length < 4294967296)
    -- array pointers and element layouts
    (bvbase : Loc) (bvblk : Block)
    (hpBV : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) = encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (bBV : bvbase.Ok) (hBV : BVArrayAt m bvbase bvblk mo.bufferViews)
    (accbase : Loc) (ablk : Block)
    (hpAcc : 0 < mo.accessors.length → List.take 8 (List.drop (mq + 8) mblk) = encodeLE 8 (ptrPack (.ptr accbase.b accbase.o)))
    (bAcc : accbase.Ok) (hAcc : AccArrayAt m accbase ablk mo.accessors)
    (meshbase : Loc) (meshblk : Block)
    (pbase : Nat → Loc) (pblk : Nat → Block)
    (abase : Nat → Nat → Loc) (aablk : Nat → Nat → Block)
    (tbase : Nat → Nat → Loc) (tblk : Nat → Nat → Block)
    (cbase : Nat → Nat → Loc) (cblk : Nat → Nat → Block)
    (tpbase : Nat → Nat → Nat → Loc) (tpblk : Nat → Nat → Nat → Block)
    (hpMesh : 0 < mo.meshes.length → List.take 8 (List.drop (mq + 88) mblk) = encodeLE 8 (ptrPack (.ptr meshbase.b meshbase.o)))
    (bMesh : meshbase.Ok)
    (hMesh : MeshIdxArrayAt m meshbase meshblk mo.meshes
      pbase pblk abase aablk tbase tblk cbase cblk tpbase tpblk)
    (nbase : Loc) (nblk : Block)
    (ncbase : Nat → Loc) (ncblk : Nat → Block) (nlbase : Nat → Loc) (nlblk : Nat → Block)
    (hpNode : 0 < mo.nodes.length → List.take 8 (List.drop (mq + 104) mblk) = encodeLE 8 (ptrPack (.ptr nbase.b nbase.o)))
    (bNode : nbase.Ok)
    (hNode : NodeIdxArrayAt m nbase nblk mo.nodes ncbase ncblk nlbase nlblk)
    (texbase : Loc) (texblk : Block)
    (hpTex : 0 < mo.textures.length → List.take 8 (List.drop (mq + 120) mblk) = encodeLE 8 (ptrPack (.ptr texbase.b texbase.o)))
    (bTex : texbase.Ok) (hTex : TextureIdxArrayAt m texbase texblk mo.textures)
    (imgbase : Loc) (imgblk : Block)
    (hpImg : 0 < mo.images.length → List.take 8 (List.drop (mq + 136) mblk) = encodeLE 8 (ptrPack (.ptr imgbase.b imgbase.o)))
    (bImg : imgbase.Ok)
    (hImg : I32FieldArrayAt m imgbase imgblk 176 56 (mo.images.map (fun im => im.bufferView)))
    (skbase : Loc) (skblk : Block) (jbase : Nat → Loc) (jblk : Nat → Block)
    (hpSkin : 0 < mo.skins.length → List.take 8 (List.drop (mq + 152) mblk) = encodeLE 8 (ptrPack (.ptr skbase.b skbase.o)))
    (bSkin : skbase.Ok) (hSkin : SkinIdxArrayAt m skbase skblk mo.skins jbase jblk)
    (anbase : Loc) (anblk : Block)
    (acbase : Nat → Loc) (acblk : Nat → Block) (asbase' : Nat → Loc) (asblk' : Nat → Block)
    (hpAnim : 0 < mo.animations.length → List.take 8 (List.drop (mq + 24) mblk) = encodeLE 8 (ptrPack (.ptr anbase.b anbase.o)))
    (bAnim : anbase.Ok)
    (hAnim : AnimationIdxArrayAt m anbase anblk mo.animations acbase acblk asbase' asblk')
    (scbase : Loc) (scblk : Block)
    (snbase : Nat → Loc) (snblk : Nat → Block) (sebase : Nat → Loc) (seblk : Nat → Block)
    (hpScene : 0 < mo.scenes.length → List.take 8 (List.drop (mq + 200) mblk) = encodeLE 8 (ptrPack (.ptr scbase.b scbase.o)))
    (bScene : scbase.Ok)
    (hScene : SceneIdxArrayAt m scbase scblk mo.scenes snbase snblk sebase seblk)
    (matbase : Loc) (matblk : Block) (mlbase : Nat → Loc) (mlblk : Nat → Block)
    (hpMat : 0 < mo.materials.length → List.take 8 (List.drop (mq + 72) mblk) = encodeLE 8 (ptrPack (.ptr matbase.b matbase.o)))
    (bMat : matbase.Ok)
    (hMat : MaterialIdxArrayAt m matbase matblk mo.materials mlbase mlblk)
    (asbase : Loc) (asblk : Block)
    (hpAS : 0 < mo.audioSources.length → List.take 8 (List.drop (mq + 248) mblk) = encodeLE 8 (ptrPack (.ptr asbase.b asbase.o)))
    (bAS : asbase.Ok)
    (hAS : I32FieldArrayAt m asbase asblk 128 32 (mo.audioSources.map (fun a => a.bufferView)))
    (aebase : Loc) (aeblk : Block)
    (hpAE : 0 < mo.audioEmitters.length → List.take 8 (List.drop (mq + 232) mblk) = encodeLE 8 (ptrPack (.ptr aebase.b aebase.o)))
    (bAE : aebase.Ok)
    (hAE : I32FieldArrayAt m aebase aeblk 264 184 (mo.audioEmitters.map (fun e => e.source)))
    (thbase : Loc) (thblk : Block)
    (hpTh : 0 < mo.thumbnails.length → List.take 8 (List.drop (mq + 280) mblk) = encodeLE 8 (ptrPack (.ptr thbase.b thbase.o)))
    (bTh : thbase.Ok)
    (hTh : I32FieldArrayAt m thbase thblk 4 0 mo.thumbnails) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok.body
      (retB (Validate.indicesOk mo)) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  -- the four count locals
  let nA := mo.accessors.length
  let nB := mo.bufferViews.length
  let nN := mo.nodes.length
  let nT := mo.textures.length
  let ld (o : Nat) : Expr := .load (.int IntTy.u32) (.field (.var 0) o)
  let l3 := loc.upd 3 (.int IntTy.u32 nA)
  let l4 := l3.upd 4 (.int IntTy.u32 nB)
  let l5 := l4.upd 5 (.int IntTy.u32 nN)
  let l6 := l5.upd 6 (.int IntTy.u32 nT)
  have hl6_0 : l6 0 = some (.ptr mp mq) := by simp [l6, l5, l4, l3, Locals.upd, h0]
  have hS3 : ExS Gen.prog ⟨loc, m, ro⟩ (.set 3 (ld 16)) .normal ⟨l3, m, ro⟩ :=
    ExS.set (evFieldU32 loc m ro 0 mp mq mblk h0 hm 16 nA (by omega) lAcc hcAcc)
  have h3_0 : l3 0 = some (.ptr mp mq) := by simp [l3, Locals.upd, h0]
  have hS4 : ExS Gen.prog ⟨l3, m, ro⟩ (.set 4 (ld 64)) .normal ⟨l4, m, ro⟩ :=
    ExS.set (evFieldU32 l3 m ro 0 mp mq mblk h3_0 hm 64 nB (by omega) lBV hcBV)
  have h4_0 : l4 0 = some (.ptr mp mq) := by simp [l4, l3, Locals.upd, h0]
  have hS5 : ExS Gen.prog ⟨l4, m, ro⟩ (.set 5 (ld 112)) .normal ⟨l5, m, ro⟩ :=
    ExS.set (evFieldU32 l4 m ro 0 mp mq mblk h4_0 hm 112 nN (by omega) lNode hcNode)
  have h5_0 : l5 0 = some (.ptr mp mq) := by simp [l5, l4, l3, Locals.upd, h0]
  have hS6 : ExS Gen.prog ⟨l5, m, ro⟩ (.set 6 (ld 128)) .normal ⟨l6, m, ro⟩ :=
    ExS.set (evFieldU32 l5 m ro 0 mp mq mblk h5_0 hm 128 nT (by omega) lTex hcTex)
  have hI6 : IdxInv m mp mq nA nB nN nT ⟨l6, m, ro⟩ := by
    refine ⟨rfl, hl6_0, ?_, ?_, ?_, ?_⟩ <;> simp [l6, l5, l4, l3, Locals.upd]
  -- the checks
  let zero : Stmt := .set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let I := IdxInv m mp mq nA nB nN nT
  have chain := fun (L rest : Stmt) (c r : Bool) hw3 hw4 hw5 hw6 hL hR =>
    idx_chain m mp mq nA nB nN nT L rest c r hw3 hw4 hw5 hw6 hL hR
  -- common facts handed to every loop lemma
  have bnd : ∀ k, k ≤ 296 → mq + k ≤ mblk.length := fun k hk => by omega
  have R24 := fun st (hI : I st) => idx_ret1 m mp mq nA nB nN nT st hI
  have R23 := chain Gen.tg3__indices_ok_loop24 _ _ true (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ h4' _ _ => indices_loop24_exs lc m rr mp mq mblk thbase thblk mo
      h0' h1' h4' hm (bnd 292 (by omega)) hpTh bTh hcTh lTh hcImg lImg hTh) R24
  have R22 := chain Gen.tg3__indices_ok_loop23 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ h4' _ _ => indices_loop23_exs lc m rr mp mq mblk aebase aeblk mo
      h0' h1' h4' hm (bnd 260 (by omega)) hpAE bAE hcAE lAE hcAS lAS hAE) R23
  have R21 := chain Gen.tg3__indices_ok_loop22 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ h4' _ _ => indices_loop22_exs lc m rr mp mq mblk asbase asblk mo
      h0' h1' h4' hm (bnd 260 (by omega)) hpAS bAS hcAS lAS lBV hAS) R22
  have R19 := chain Gen.tg3__indices_ok_loop21 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ _ _ h6' => indices_loop21_exs lc m rr mp mq mblk matbase matblk
      mlbase mlblk mo nT h0' h1' h6' hm (bnd 84 (by omega)) hpMat bMat hcMat lMat lTex
      hMat) R21
  have R16 := chain Gen.tg3__indices_ok_loop19 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ _ h5' _ => indices_loop19_exs lc m rr mp mq mblk scbase scblk
      snbase snblk sebase seblk mo nN h0' h1' h5' hm (bnd 244 (by omega)) hpScene bScene
      hcScene lScene lNode hcAE lAE hScene) R19
  have R13 := chain Gen.tg3__indices_ok_loop16 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' h3' _ h5' _ => indices_loop16_exs lc m rr mp mq mblk anbase anblk
      acbase acblk asbase' asblk' mo nA nN h0' h1' h3' h5' hm (bnd 36 (by omega)) hpAnim
      bAnim hcAnim lAnim lAcc lNode hAnim) R16
  have R11 := chain Gen.tg3__indices_ok_loop13 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' h3' _ h5' _ => indices_loop13_exs lc m rr mp mq mblk skbase skblk
      jbase jblk mo nA nN h0' h1' h3' h5' hm (bnd 164 (by omega)) hpSkin bSkin hcSkin
      lSkin lAcc lNode hSkin) R13
  have R10 := chain Gen.tg3__indices_ok_loop11 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ h4' _ _ => indices_loop11_exs lc m rr mp mq mblk imgbase imgblk mo
      h0' h1' h4' hm (bnd 148 (by omega)) hpImg bImg hcImg lImg lBV hImg) R11
  have R9 := chain Gen.tg3__indices_ok_loop10 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ _ _ _ => indices_loop10_exs lc m rr mp mq mblk texbase texblk mo
      h0' h1' hm (bnd 180 (by omega)) hpTex bTex hcTex lTex hcImg lImg hcSmp lSmp hTex)
    R10
  have R6 := chain Gen.tg3__indices_ok_loop9 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ _ h5' _ => indices_loop9_exs lc m rr mp mq mblk nbase nblk
      ncbase ncblk nlbase nlblk mo nN mo.meshes.length mo.skins.length
      mo.cameras.length mo.lights.length mo.audioEmitters.length
      h0' h1' h5' hm (bnd 244 (by omega)) hpNode bNode hcNode lNode hcMesh hcSkin hcCam
      hcLight hcAE lNode lMesh lSkin lCam lLight lAE hNode) R9
  have R1 := chain Gen.tg3__indices_ok_loop6 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' h3' _ _ _ => by
      obtain ⟨st', h, hm', h0'', -⟩ := indices_loop6_exs lc m rr mp mq mblk meshbase
        meshblk mo.meshes pbase pblk abase aablk tbase tblk cbase cblk tpbase tpblk mo
        nA mo.materials.length h0' h1' h3' hm (bnd 100 (by omega)) lAcc lMat hcMat
        hpMesh bMesh hcMesh lMesh hMesh
      exact ⟨st', h, hm', h0''⟩) R6
  have R0 := chain Gen.tg3__indices_ok_loop1 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ h4' _ _ => indices_loop1_exs lc m rr mp mq mblk accbase ablk mo
      h0' h1' h4' hm (bnd 68 (by omega)) hpAcc bAcc hcAcc lAcc lBV hAcc) R1
  have Rall := chain Gen.tg3__indices_ok_loop0 _ _ _ (by decide) (by decide)
    (by decide) (by decide)
    (fun lc rr h0' h1' _ _ _ _ => indices_loop0_exs lc m rr mp mq mblk bvbase bvblk mo
      h0' h1' hm (bnd 68 (by omega)) hpBV bBV hcBV lBV hcBuf lBuf hBV) R0
  -- default scene precheck
  obtain ⟨sD, hD, hDm, hD0, -⟩ := indices_default_check_exs l6 m ro mp mq mblk mo
    hl6_0 hm (bnd 296 (by omega)) hdef hcScene lScene
  have hIdef : I sD := by
    refine ⟨hDm, by rw [hD0]; exact hl6_0, ?_, ?_, ?_, ?_⟩
    all_goals (rw [ExS.frame _ (by decide) hD]; simp [l6, l5, l4, l3, Locals.upd])
  have Rtop := chk_seq (c := GlTF.validOptIdx mo.defaultScene mo.scenes.length)
    I I ⟨sD, hD, hIdef⟩ (fun _ s1 h => Rall s1 h) (fun _ h => h)
  obtain ⟨sF, hF, hIF⟩ := Rtop
  have hFull := ExS.seq hS3 (ExS.seq hS4 (ExS.seq hS5 (ExS.seq hS6 hF)))
  have key : ∀ b : Bool, b = Validate.indicesOk mo →
      ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok.body (retB b) sF →
      ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok.body
        (retB (Validate.indicesOk mo)) sF := by
    intro b hb h; subst hb; exact h
  refine ⟨sF, key _ ?_ hFull, hIF.1, by rw [hIF.2.1, h0]⟩
  -- the verdict computed by the chain is `indicesOk`
  simp only [Validate.indicesOk, primAttr_all, primTarget_all, Bool.and_true,
    Bool.and_assoc, nA, nB, nN, nT]
  -- node checks: C tests `emitter` before `children`
  have hnode : ∀ nd : Node,
      (GlTF.validOptIdx nd.mesh mo.meshes.length && (GlTF.validOptIdx nd.skin mo.skins.length &&
        (GlTF.validOptIdx nd.camera mo.cameras.length &&
          (GlTF.validOptIdx nd.light mo.lights.length &&
            (GlTF.validOptIdx nd.emitter mo.audioEmitters.length &&
              (nd.children.all (fun c => GlTF.validIdx c mo.nodes.length) &&
                nd.lods.all (fun c => GlTF.validIdx c mo.nodes.length))))))) =
      (GlTF.validOptIdx nd.mesh mo.meshes.length && (GlTF.validOptIdx nd.skin mo.skins.length &&
        (GlTF.validOptIdx nd.camera mo.cameras.length &&
          (GlTF.validOptIdx nd.light mo.lights.length &&
            (nd.children.all (fun c => GlTF.validIdx c mo.nodes.length) &&
              (GlTF.validOptIdx nd.emitter mo.audioEmitters.length &&
                nd.lods.all (fun c => GlTF.validIdx c mo.nodes.length))))))) := by
    intro nd
    cases GlTF.validOptIdx nd.emitter mo.audioEmitters.length <;>
      cases nd.children.all (fun c => GlTF.validIdx c mo.nodes.length) <;> simp
  simp only [hnode]
  rfl

end GlTF.C.Proofs
