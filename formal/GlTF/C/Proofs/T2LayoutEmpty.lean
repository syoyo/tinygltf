/-
  The model layout is satisfiable by models with absent arrays.

  `tg3_parse` leaves the pointer of an absent array null, and places present
  arrays at non-zero offsets inside arena blocks.  `ModelLayout` therefore
  locates every array by block and offset (`Loc`) and constrains an array
  pointer only when the array is non-empty.  This file proves that an empty
  model satisfies the layout whatever its array pointers hold, null included.
-/
import GlTF.C.Proofs.T2ModelLayout

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Offsets of the count fields of `tg3_model` read by the validator. -/
def modelCountOffsets : List Nat :=
  [16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 288, 304, 320]

/-- An empty model needs zero counts and a default scene index, and no
    condition on the array pointers. -/
def modelLayout_empty (m : Mem) (mp mq : Nat) (mblk : Block) (ds : Int32)
    (hm : m mp = some mblk) (hmp : mp < 4294967296) (hmq : mq < 4294967295)
    (hmb : mq + 324 ≤ mblk.length) (hlit : m 4096 = some Gen.literals)
    (hc : ∀ o ∈ modelCountOffsets, List.take 4 (List.drop (mq + o) mblk) = encodeLE 4 0)
    (hds : List.take 4 (List.drop (mq + 292) mblk) = encodeLE 4 (GlTF.wrap32 ds)) :
    ModelLayout m mp mq mblk ({ defaultScene := ds } : Model) := by
  have ok : Loc.Ok ⟨mp, mq⟩ := ⟨hmp, hmq⟩
  refine
    { spec :=
        { hm := hm, hmb := hmb, hlit := hlit
          bufbase := ⟨mp, mq⟩, bufblk := mblk, hbufbase := ok, bvbase := ⟨mp, mq⟩, bvblk := mblk
          hbvbase := ok, accbase := ⟨mp, mq⟩, accblk := mblk, haccbase := ok
          meshbase := ⟨mp, mq⟩, meshblk := mblk, hmeshbase := ok
          pbase := fun _ => ⟨mp, mq⟩, pblk := fun _ => mblk
          matbase := ⟨mp, mq⟩, matblk := mblk, hmatbase := ok
          cambase := ⟨mp, mq⟩, camblk := mblk, hcambase := ok
          smpbase := ⟨mp, mq⟩, smpblk := mblk, hsmpbase := ok
          skbase := ⟨mp, mq⟩, skblk := mblk, hskbase := ok
          lgtbase := ⟨mp, mq⟩, lgtblk := mblk, hlgtbase := ok
          anbase := ⟨mp, mq⟩, anblk := mblk, hanbase := ok
          cbase := fun _ => ⟨mp, mq⟩, cblk := fun _ => mblk
          sbase := fun _ => ⟨mp, mq⟩, sblk := fun _ => mblk
          reqblk := mblk, usedblk := mblk, reqb := ⟨mp, mq⟩, usedb := ⟨mp, mq⟩
          hmodel := ?_, hanims := ?_, hanlen := ?_, hancount := ?_, hanptr := ?_, hlgts := ?_,
          hlgtlen := ?_, hlgtcount := ?_, hlgtptr := ?_, hskins := ?_, hsklen := ?_,
          hskcount := ?_, hskptr := ?_, hsamps := ?_, hsmplen := ?_, hsmpcount := ?_,
          hsmpptr := ?_, hcams := ?_, hcamlen := ?_, hcamcount := ?_, hcamptr := ?_, hmats := ?_,
          hmatlen := ?_, hmatcount := ?_, hmatptr := ?_, hmeshes := ?_, hmeshlen := ?_,
          hmeshcount := ?_, hmeshptr := ?_, haccarr := ?_, hacclen := ?_, hacccount := ?_,
          haccptr := ?_, hbvarr := ?_, hbvlen := ?_, hbvcount := ?_, hbvptr := ?_, hbufarr := ?_,
          hbuflen := ?_, hbufcount := ?_, hbufptr := ?_ }
      meshAbase := fun _ _ => ⟨mp, mq⟩, meshAblk := fun _ _ => mblk
      meshTbase := fun _ _ => ⟨mp, mq⟩, meshTblk := fun _ _ => mblk
      meshCbase := fun _ _ => ⟨mp, mq⟩, meshCblk := fun _ _ => mblk
      meshTpbase := fun _ _ _ => ⟨mp, mq⟩, meshTpblk := fun _ _ _ => mblk
      matLbase := fun _ => ⟨mp, mq⟩, matLblk := fun _ => mblk
      jbase := fun _ => ⟨mp, mq⟩, jblk := fun _ => mblk
      nbase := ⟨mp, mq⟩, nblk := mblk, ncbase := fun _ => ⟨mp, mq⟩, ncblk := fun _ => mblk
      nlbase := fun _ => ⟨mp, mq⟩, nlblk := fun _ => mblk, bNode := ok
      texbase := ⟨mp, mq⟩, texblk := mblk, bTex := ok
      imgbase := ⟨mp, mq⟩, imgblk := mblk, bImg := ok
      scbase := ⟨mp, mq⟩, scblk := mblk, bScene := ok
      snbase := fun _ => ⟨mp, mq⟩, snblk := fun _ => mblk
      sebase := fun _ => ⟨mp, mq⟩, seblk := fun _ => mblk
      asbase := ⟨mp, mq⟩, asblk := mblk, bAS := ok
      aebase := ⟨mp, mq⟩, aeblk := mblk, bAE := ok
      thbase := ⟨mp, mq⟩, thblk := mblk, bTh := ok, hdef := hds
      lTh := ?_, lAS := ?_, lAE := ?_, lScene := ?_, lImg := ?_, lTex := ?_, lNode := ?_,
      hcTh := ?_, hcAS := ?_, hcAE := ?_, hcScene := ?_, hcImg := ?_, hcTex := ?_,
      hcNode := ?_, hTh := ?_, hpTh := ?_, hAE := ?_, hpAE := ?_, hAS := ?_, hpAS := ?_,
      hScene := ?_, hpScene := ?_, hImg := ?_, hpImg := ?_, hTex := ?_, hpTex := ?_,
      hNode := ?_, hpNode := ?_, hAnimIdx := ?_, hSkinIdx := ?_, hMatIdx := ?_,
      hMeshIdx := ?_, hAccR := ?_, hBVR := ?_, hBufR := ?_ }
  all_goals first
    | exact hc _ (by decide)
    | (intro h; exact absurd h (Nat.lt_irrefl 0))
    | exact (by decide : 0 < 4294967296)
    | (constructor <;> first
        | exact hm
        | exact ok
        | exact hmb
        | exact hc _ (by decide)
        | (intro h; exact absurd h (Nat.lt_irrefl 0))
        | (intro i h; exact absurd h (Nat.not_lt_zero i))
        | exact (by decide : 0 < 4294967296))

end GlTF.C.Proofs
