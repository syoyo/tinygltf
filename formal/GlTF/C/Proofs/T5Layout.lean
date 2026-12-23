/-
  T5: the contents of a parsed model, and the layout the validator needs.
-/
import GlTF.C.Proofs.T5Asset
import GlTF.C.Proofs.T5ObjP
import GlTF.C.Proofs.T5ObjA
import GlTF.C.Proofs.T5ObjB
import GlTF.C.Proofs.T5ObjC
import GlTF.C.Proofs.T5ObjD
import GlTF.C.Proofs.T5ObjL
import GlTF.C.Proofs.T5ObjM
import GlTF.C.Proofs.T5ObjN
import GlTF.C.Proofs.T5ObjV
import GlTF.C.Proofs.T2ValidateModel

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World

/-- The struct at `(q, qo)` holds the model `x`. -/
structure ModelC (q qo : Nat) (x : Model) (m : Mem) : Prop where
  accessors : ArrC 416 AccessorC q (qo + 8) x.accessors m
  animations : ArrC 120 AnimC q (qo + 24) x.animations m
  buffers : ArrC 128 BufferC q (qo + 40) x.buffers m
  bufferViews : ArrC 128 BufferViewC q (qo + 56) x.bufferViews m
  materials : ArrC 696 MaterialC q (qo + 72) x.materials m
  meshes : ArrC 120 MeshC q (qo + 88) x.meshes m
  nodes : ArrC 376 NodeC q (qo + 104) x.nodes m
  textures : ArrC 96 TextureC q (qo + 120) x.textures m
  images : ArrC 176 ImageC q (qo + 136) x.images m
  skins : ArrC 112 SkinC q (qo + 152) x.skins m
  samplers : ArrC 104 SamplerC q (qo + 168) x.samplers m
  cameras : ArrC 312 CameraC q (qo + 184) x.cameras m
  scenes : ArrC 120 SceneC q (qo + 200) x.scenes m
  lights : ArrC 232 LightC q (qo + 216) x.lights m
  audioEmitters : ArrC 264 EmitterC q (qo + 232) x.audioEmitters m
  audioSources : ArrC 128 AudioSourceC q (qo + 248) x.audioSources m
  thumbnails : ArrC 4 I32 q (qo + 280) x.thumbnails m
  defaultScene : I32 q (qo + 292) x.defaultScene m
  extensionsUsed : ArrC 16 StrC q (qo + 296) x.extensionsUsed m
  extensionsRequired : ArrC 16 StrC q (qo + 312) x.extensionsRequired m
  version : AssetC q (qo + 328) x.version m

/-! ### From claims about the memory to the block layouts of the validator -/

theorem blkOf {m : Mem} {q o : Nat} {bs : Bytes} (h : At m q o bs) : ∃ blk, m q = some blk := let ⟨b, h, _⟩ := h; ⟨b, h⟩
theorem td4 {m : Mem} {q o v : Nat} {blk : Block} (h : At m q o (encodeLE 4 v)) (hm : m q = some blk) :
    List.take 4 (List.drop o blk) = encodeLE 4 v := by have := (h.get hm).2; rwa [encodeLE_length] at this
theorem td8 {m : Mem} {q o v : Nat} {blk : Block} (h : At m q o (encodeLE 8 v)) (hm : m q = some blk) :
    List.take 8 (List.drop o blk) = encodeLE 8 v := by have := (h.get hm).2; rwa [encodeLE_length] at this
theorem bd4 {m : Mem} {q o v : Nat} {blk : Block} (h : At m q o (encodeLE 4 v)) (hm : m q = some blk) : o + 4 ≤ blk.length := by
  have := (h.get hm).1; rwa [encodeLE_length] at this
theorem bd8 {m : Mem} {q o v : Nat} {blk : Block} (h : At m q o (encodeLE 8 v)) (hm : m q = some blk) : o + 8 ≤ blk.length := by
  have := (h.get hm).1; rwa [encodeLE_length] at this

theorem okLit : (⟨4096, 0⟩ : Loc).Ok := ⟨by decide, by decide⟩

/-- An array with a location of its elements, also if it is empty. -/
structure ArrP {α : Type} (m : Mem) (sz : Nat) (C : Nat → Nat → α → Mem → Prop) (q qo : Nat) (xs : List α) (base : Loc) (blk : Block) : Prop where
  ok : base.Ok
  hm : m base.b = some blk
  ptr : 0 < xs.length → At m q qo (encodeLE 8 (ptrPack (.ptr base.b base.o)))
  count : At m q (qo + 8) (encodeLE 4 xs.length)
  len : xs.length < 4294967296
  el : ∀ i (h : i < xs.length), C base.b (base.o + i * sz) xs[i] m

variable {m : Mem} {q qo : Nat}

theorem arr_ex {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {xs : List α} (hlit : m 4096 = some Gen.literals) (hsz : 0 < sz)
    (hC : ∀ b o x, C b o x m → ∃ blk, m b = some blk) (h : ArrC sz C q qo xs m) : ∃ base blk, ArrP m sz C q qo xs base blk := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hx : xs = []
  · subst hx
    exact ⟨⟨4096, 0⟩, _, ⟨by decide, by decide⟩, hlit, fun h => by simp at h, h1, h2, fun i h => by simp at h⟩
  · have hl := List.length_pos_iff.2 hx
    rcases h3 with ⟨h, _⟩ | ⟨b, o, hb, ho, hp, hel⟩
    · exact absurd h hx
    · obtain ⟨blk, hm⟩ := hC _ _ _ (hel 0 hl)
      have : 1 * 1 ≤ xs.length * sz := Nat.mul_le_mul hl hsz
      exact ⟨⟨b, o⟩, blk, ⟨by show b < _; omega, by show o < _; omega⟩, hm, fun _ => hp, h1, h2, hel⟩

/-- Choosing the locations of nested arrays. -/
theorem fam {β : Type} [Inhabited β] {n : Nat} {P : ∀ i, i < n → β → Prop} (h : ∀ i (hi : i < n), ∃ b, P i hi b) :
    ∃ f : Nat → β, ∀ i (hi : i < n), P i hi (f i) := by
  classical
  refine ⟨fun i => if hi : i < n then Classical.choose (h i hi) else default, fun i hi => ?_⟩
  simp only [dif_pos hi]
  exact Classical.choose_spec (h i hi)

instance : Inhabited Loc := ⟨⟨0, 0⟩⟩

theorem ArrP.i32s {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {xs : List α} {base : Loc} {blk : Block}
    (P : ArrP m sz C q qo xs base blk) (off : Nat) (f : α → Int32) (h : ∀ b o x, C b o x m → I32 b (o + off) (f x) m) :
    I32FieldArrayAt m base blk sz off (xs.map f) := by
  refine ⟨P.hm, fun i hi => ?_, fun i hi => ?_⟩
  · exact bd4 (h _ _ _ (P.el i (by simpa using hi))) P.hm
  · rw [List.getElem_map]; exact td4 (h _ _ _ (P.el i (by simpa using hi))) P.hm

theorem ints_ex {xs : List Int32} (hlit : m 4096 = some Gen.literals) (h : ArrC 4 I32 q qo xs m) :
    ∃ bb : Loc × Block, ArrP m 4 I32 q qo xs bb.1 bb.2 ∧ I32FieldArrayAt m bb.1 bb.2 4 0 xs := by
  obtain ⟨base, blk, P⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h) h
  exact ⟨(base, blk), P, by simpa using P.i32s 0 (fun x => x) fun _ _ _ h => h⟩

noncomputable def strAt {s : Bytes} {blk : Block} (hlit : m 4096 = some Gen.literals) (hm : m q = some blk) (h : StrC q qo s m) : StrAt m blk qo s :=
  Classical.choice (by
    obtain ⟨h1, h2, h3⟩ := h
    rcases h3 with ⟨rfl, _⟩ | ⟨b, o, hb, ho, hp, hd⟩
    · exact ⟨⟨⟨4096, 0⟩, _, h2, td4 h1 hm, fun h => by simp at h, ⟨by decide, by decide⟩, hlit, by simp, by simp⟩⟩
    · obtain ⟨dblk, g1, g2, g3⟩ := hd.left
      exact ⟨⟨⟨b, o⟩, dblk, h2, td4 h1 hm, fun _ => td8 hp hm, ⟨by show b < _; omega, by show o < _; omega⟩, g1, g2, g3⟩⟩)

/-! ### Meshes -/

structure PD where
  ab : Loc
  ak : Block
  tb : Loc
  tk : Block
  cb : Loc
  ck : Block
  pb : Nat → Loc
  pk : Nat → Block

instance : Inhabited PD := ⟨⟨default, [], default, [], default, [], fun _ => default, fun _ => []⟩⟩

structure PrimP (m : Mem) (b o : Nat) (x : Primitive) (d : PD) : Prop where
  attr : ArrP m 24 PairC b (o + 0) x.attributes d.ab d.ak
  tptr : 0 < x.targets.length → At m b (o + 24) (encodeLE 8 (ptrPack (.ptr d.tb.b d.tb.o)))
  cptr : 0 < x.targets.length → At m b (o + 32) (encodeLE 8 (ptrPack (.ptr d.cb.b d.cb.o)))
  tcount : At m b (o + 40) (encodeLE 4 x.targets.length)
  tlen : x.targets.length < 4294967296
  tok : d.tb.Ok
  tm : m d.tb.b = some d.tk
  cok : d.cb.Ok
  cm : m d.cb.b = some d.ck
  slot : ∀ j (h : j < x.targets.length), SlotC d.tb.b d.tb.o d.cb.b d.cb.o j x.targets[j] m ∧
    (x.targets[j] ≠ [] → (d.pb j).Ok ∧ At m d.tb.b (d.tb.o + j * 8) (encodeLE 8 (ptrPack (.ptr (d.pb j).b (d.pb j).o))) ∧
      m (d.pb j).b = some (d.pk j) ∧ Elems 24 PairC (d.pb j).b (d.pb j).o x.targets[j] m)

theorem prim_ex {b o : Nat} {x : Primitive} (hlit : m 4096 = some Gen.literals) (h : PrimC b o x m) : ∃ d, PrimP m b o x d := by
  obtain ⟨h1, _, _, _, t1, t2, t3⟩ := h
  obtain ⟨ab, ak, A⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1.1) h1
  by_cases hx : x.targets = []
  · refine ⟨⟨ab, ak, ⟨4096, 0⟩, _, ⟨4096, 0⟩, _, fun _ => default, fun _ => []⟩, A, ?_, ?_, t1, t2, okLit, hlit, okLit, hlit, ?_⟩
    · rw [hx]; intro h; simp at h
    · rw [hx]; intro h; simp at h
    · intro j h; simp [hx] at h
  have hl := List.length_pos_iff.2 hx
  rcases t3 with ⟨h, _⟩ | ⟨tb, t, cb, d, ht, ht', hc, hc', p1, p2, sl⟩
  · exact absurd h hx
  have hs : ∀ j (hj : j < x.targets.length), ∃ bb : Loc × Block, x.targets[j] ≠ [] → bb.1.Ok ∧
      At m tb (t + j * 8) (encodeLE 8 (ptrPack (.ptr bb.1.b bb.1.o))) ∧ m bb.1.b = some bb.2 ∧ Elems 24 PairC bb.1.b bb.1.o x.targets[j] m := by
    intro j hj
    obtain ⟨s1, s2, s3⟩ := sl j hj
    rcases s3 with ⟨h, _⟩ | ⟨b', o', _, g1, g2, g3, g4⟩
    · exact ⟨default, fun h' => absurd h h'⟩
    · by_cases he : x.targets[j] = []
      · exact ⟨default, fun h' => absurd he h'⟩
      · have hlj := List.length_pos_iff.2 he
        obtain ⟨blk, hm⟩ := blkOf (g4 0 hlj).1.1
        exact ⟨(⟨b', o'⟩, blk), fun _ => ⟨⟨by show b' < _; omega, by show o' < _; omega⟩, g3, hm, g4⟩⟩
  obtain ⟨f, hf⟩ := fam hs
  obtain ⟨tk, htk⟩ : ∃ k, m tb = some k := by
    rcases (sl 0 hl).2.2 with ⟨_, h⟩ | ⟨_, _, _, _, _, h, _⟩ <;> exact blkOf h
  obtain ⟨ck, hck⟩ := blkOf (sl 0 hl).1
  exact ⟨⟨ab, ak, ⟨tb, t⟩, tk, ⟨cb, d⟩, ck, fun j => (f j).1, fun j => (f j).2⟩, A, fun _ => p1, fun _ => p2, t1, t2,
    ⟨by show tb < _; omega, by show t < _; omega⟩, htk, ⟨by show cb < _; omega, by show d < _; omega⟩, hck, fun j hj => ⟨sl j hj, hf j hj⟩⟩

theorem prims_at {b o : Nat} {xs : List Primitive} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals)
    (P : ArrP m 120 PrimC b o xs base blk) : ∃ f : Nat → PD, PrimitiveArrayAt m base blk xs (fun i => (f i).ab) (fun i => (f i).ak)
      (fun i => (f i).tb) (fun i => (f i).tk) (fun i => (f i).cb) (fun i => (f i).ck) (fun i => (f i).pb) (fun i => (f i).pk) := by
  obtain ⟨f, hf⟩ := fam fun i hi => prim_ex hlit (P.el i hi)
  have hm := P.hm
  have hat : ∀ p : Primitive, (PrimAttrValues p).length = p.attributes.length := fun p => by simp [PrimAttrValues]
  have hta : ∀ p : Primitive, (PrimTargetValues p).length = p.targets.length := fun p => by simp [PrimTargetValues]
  have hsl : ∀ i (hi : i < xs.length) j (hj : j < xs[i].targets.length), (f i).tb.o + j * 8 + 8 ≤ (f i).tk.length := by
    intro i hi j hj
    rcases ((hf i hi).slot j hj).1.2.2 with ⟨_, h⟩ | ⟨_, _, _, _, _, h, _⟩ <;> exact bd8 h (hf i hi).tm
  refine ⟨f, {
    hm := hm
    hbnd := fun i hi => bd4 (hf i hi).tcount hm
    hmat := fun i hi => td4 (P.el i hi).2.1 hm
    hind := fun i hi => td4 (P.el i hi).2.2.1 hm
    hattrptr := fun i hi h => td8 ((hf i hi).attr.ptr (by rwa [hat] at h)) hm
    habase := fun i hi => (hf i hi).attr.ok
    hattrCount := fun i hi => by rw [hat]; exact td4 (hf i hi).attr.count hm
    hattrLen32 := fun i hi => by rw [hat]; exact (hf i hi).attr.len
    hattrs := fun i hi => (hf i hi).attr.i32s 16 (fun kv => kv.2) fun _ _ _ h => h.2
    htptr := fun i hi h => td8 ((hf i hi).tptr (by rwa [hta] at h)) hm
    hcptr := fun i hi h => td8 ((hf i hi).cptr (by rwa [hta] at h)) hm
    htcount := fun i hi => by rw [hta]; exact td4 (hf i hi).tcount hm
    htcnt32 := fun i hi => by rw [hta]; exact (hf i hi).tlen
    htbase := fun i hi => (hf i hi).tok
    htblk := fun i hi => (hf i hi).tm
    htbnd := fun i hi j hj => hsl i hi j (by rwa [hta] at hj)
    hslot := fun i hi j hj => ?_
    hcbase := fun i hi => (hf i hi).cok
    hcblk := fun i hi => (hf i hi).cm
    hcounts := fun i hi => ⟨(hf i hi).cm, fun j hj => ?_, fun j hj => ?_⟩
    hlen32 := fun i hi j hj => ?_ }⟩
  · have hj' : j < xs[i].targets.length := by rwa [hta] at hj
    obtain ⟨s, g⟩ := (hf i hi).slot j hj'
    have e : (PrimTargetValues xs[i])[j]'hj = xs[i].targets[j].map fun kv => kv.2 := by simp [PrimTargetValues]
    rw [e]
    by_cases he : xs[i].targets[j] = []
    · rcases s.2.2 with ⟨_, h⟩ | ⟨b', o', hn, _⟩
      · exact Or.inl ⟨td8 h (hf i hi).tm, by rw [he]; rfl⟩
      · exact absurd he hn
    · obtain ⟨g1, g2, g3, g4⟩ := g he
      refine Or.inr ⟨td8 g2 (hf i hi).tm, g1, g3, fun k hk => ?_, fun k hk => ?_⟩
      · exact bd4 (g4 k (by simpa using hk)).2 g3
      · rw [List.getElem_map]; exact td4 (g4 k (by simpa using hk)).2 g3
  · have hj' : j < xs[i].targets.length := by simpa [hta] using hj
    exact bd4 ((hf i hi).slot j hj').1.1 (hf i hi).cm
  · have hj' : j < xs[i].targets.length := by simpa [hta] using hj
    have := td4 ((hf i hi).slot j hj').1.1 (hf i hi).cm
    simpa [PrimTargetValues] using this
  · have hj' : j < xs[i].targets.length := by rwa [hta] at hj
    have := ((hf i hi).slot j hj').1.2.1
    simpa [PrimTargetValues] using this

theorem t4 {b o o' v : Nat} {blk : Block} (h : At m b o (encodeLE 4 v)) (hm : m b = some blk) (e : o' = o) :
    List.take 4 (List.drop o' blk) = encodeLE 4 v := by subst e; exact td4 h hm
theorem t8 {b o o' v : Nat} {blk : Block} (h : At m b o (encodeLE 8 v)) (hm : m b = some blk) (e : o' = o) :
    List.take 8 (List.drop o' blk) = encodeLE 8 v := by subst e; exact td8 h hm
theorem b4 {b o v l : Nat} {blk : Block} (h : At m b o (encodeLE 4 v)) (hm : m b = some blk) (e : l ≤ o + 4) : l ≤ blk.length :=
  Nat.le_trans e (bd4 h hm)
theorem b8 {b o v l : Nat} {blk : Block} (h : At m b o (encodeLE 8 v)) (hm : m b = some blk) (e : l ≤ o + 8) : l ≤ blk.length :=
  Nat.le_trans e (bd8 h hm)
theorem bS {b o l : Nat} {s : Bytes} {blk : Block} (h : StrC b o s m) (hm : m b = some blk) (e : l ≤ o + 12) : l ≤ blk.length := by
  have h1 := bd4 h.1 hm
  omega

theorem mesh_ex {xs : List Mesh} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 120 MeshC q qo xs base blk) :
    ∃ (g : Nat → Loc × Block) (f : Nat → Nat → PD), Nonempty (MeshMaskArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2)) ∧
      MeshIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) (fun i j => (f i j).ab) (fun i j => (f i j).ak)
      (fun i j => (f i j).tb) (fun i j => (f i j).tk) (fun i j => (f i j).cb) (fun i j => (f i j).ck) (fun i j => (f i j).pb) (fun i j => (f i j).pk) := by
  obtain ⟨g, hg⟩ := fam (β := Loc × Block) (P := fun i (hi : i < xs.length) bb => ArrP m 120 PrimC base.b (base.o + i * 120 + 16) xs[i].primitives bb.1 bb.2)
    fun i hi => by
      obtain ⟨b, k, h⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.2.1) (P.el i hi)
      exact ⟨(b, k), h⟩
  obtain ⟨f, hf⟩ := fam fun i hi => prims_at hlit (hg i hi)
  have hm := P.hm
  refine ⟨g, f, ⟨⟨hm, fun i hi => b4 (hg i hi).count hm (by omega), fun i hi h => t8 ((hg i hi).ptr h) hm rfl, fun i hi => (hg i hi).ok,
    fun i hi => (hg i hi).hm, fun i hi => t4 (hg i hi).count hm rfl, fun i hi => (hg i hi).len, fun i hi j hj => ?_⟩⟩,
    ⟨hm, fun i hi => b4 (hg i hi).count hm (by omega), fun i hi h => t8 ((hg i hi).ptr h) hm rfl, fun i hi => (hg i hi).ok,
    fun i hi => t4 (hg i hi).count hm rfl, fun i hi => (hg i hi).len, hf⟩⟩
  have h := ((hg i hi).el j hj).2.2.2.1
  exact ⟨b4 h (hg i hi).hm (by omega), t4 h (hg i hi).hm rfl⟩

theorem anim_ex {xs : List Animation} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 120 AnimC q qo xs base blk) :
    ∃ (g h : Nat → Loc × Block), Nonempty (AnimMaskArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) (fun i => (h i).1) (fun i => (h i).2)) ∧
      AnimationIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) (fun i => (h i).1) (fun i => (h i).2) := by
  obtain ⟨g, hg⟩ := fam (β := Loc × Block) (P := fun i (hi : i < xs.length) bb => ArrP m 176 ChannelC base.b (base.o + i * 120 + 16) xs[i].channels bb.1 bb.2)
    fun i hi => by
      obtain ⟨b, k, h⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) (P.el i hi).1
      exact ⟨(b, k), h⟩
  obtain ⟨h, hh⟩ := fam (β := Loc × Block) (P := fun i (hi : i < xs.length) bb => ArrP m 96 ASamplerC base.b (base.o + i * 120 + 32) xs[i].samplers bb.1 bb.2)
    fun i hi => by
      obtain ⟨b, k, h⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) (P.el i hi).2
      exact ⟨(b, k), h⟩
  have hm := P.hm
  refine ⟨g, h, ⟨{
      hm := hm, hbnd := fun i hi => b4 (hh i hi).count hm (by omega)
      hchptr := fun i hi p => t8 ((hg i hi).ptr p) hm rfl, hcb := fun i hi => (hg i hi).ok, hmcb := fun i hi => (hg i hi).hm
      hsmptr := fun i hi p => t8 ((hh i hi).ptr p) hm rfl, hsb := fun i hi => (hh i hi).ok, hmsb := fun i hi => (hh i hi).hm
      hchcount := fun i hi => t4 (hg i hi).count hm rfl, hsmcount := fun i hi => t4 (hh i hi).count hm rfl
      hchlen := fun i hi => (hg i hi).len, hsmlen := fun i hi => (hh i hi).len
      hchq := fun i hi j hj => bS ((hg i hi).el j hj).2.2 (hg i hi).hm (by omega)
      hchstr := fun i hi j hj => strAt hlit (hg i hi).hm ((hg i hi).el j hj).2.2
      hsmq := fun i hi j hj => bS ((hh i hi).el j hj).2.2 (hh i hi).hm (by omega)
      hsmstr := fun i hi j hj => strAt hlit (hh i hi).hm ((hh i hi).el j hj).2.2 }⟩, {
      hm := hm, hbnd := fun i hi => b4 (hh i hi).count hm (by omega)
      hchptr := fun i hi p => t8 ((hg i hi).ptr p) hm rfl, hchbase := fun i hi => (hg i hi).ok
      hchcount := fun i hi => t4 (hg i hi).count hm rfl, hchlen32 := fun i hi => (hg i hi).len
      hchS := fun i hi => (hg i hi).i32s 0 _ fun _ _ _ h => h.1
      hchT := fun i hi => (hg i hi).i32s 8 _ fun _ _ _ h => h.2.1
      hsamptr := fun i hi p => t8 ((hh i hi).ptr p) hm rfl, hsambase := fun i hi => (hh i hi).ok
      hsamcount := fun i hi => t4 (hh i hi).count hm rfl, hsamlen32 := fun i hi => (hh i hi).len
      hsamIn := fun i hi => (hh i hi).i32s 0 _ fun _ _ _ h => h.1
      hsamOut := fun i hi => (hh i hi).i32s 4 _ fun _ _ _ h => h.2.1 }⟩

/-- The integer arrays of the elements. -/
theorem ints_fam {α : Type} {sz off : Nat} {xs : List α} {base : Loc} (hlit : m 4096 = some Gen.literals) (f : α → List Int32)
    (h : ∀ i (hi : i < xs.length), ArrC 4 I32 base.b (base.o + i * sz + off) (f xs[i]) m) :
    ∃ g : Nat → Loc × Block, ∀ i (hi : i < xs.length), ArrP m 4 I32 base.b (base.o + i * sz + off) (f xs[i]) (g i).1 (g i).2 ∧
      I32FieldArrayAt m (g i).1 (g i).2 4 0 (f xs[i]) := fam fun i hi => ints_ex hlit (h i hi)

theorem mat_ex {xs : List Material} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 696 MaterialC q qo xs base blk) :
    ∃ g : Nat → Loc × Block, Nonempty (MatMaskArrayAt m base blk xs) ∧ MaterialIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) := by
  obtain ⟨g, hg⟩ := ints_fam (sz := 696) (off := 72) hlit (fun x : Material => x.lods) fun i hi => (P.el i hi).2.2.2.1
  have hm := P.hm
  have hem := fun i (hi : i < xs.length) => (P.el i hi).2.2.2.2.2.2.2
  have hoc := fun i (hi : i < xs.length) => (P.el i hi).2.2.2.2.2.2.1
  have hno := fun i (hi : i < xs.length) => (P.el i hi).2.2.2.2.2.1
  have hpb := fun i (hi : i < xs.length) => (P.el i hi).2.2.2.2.1
  refine ⟨g, ⟨{
      hm := hm, hbnd := fun i hi => b4 (hem i hi).2 hm (by omega)
      halpha := fun i hi => strAt hlit hm (P.el i hi).2.1
      hcut := fun i hi => t8 (P.el i hi).2.2.1 hm rfl
      hbcf_len := fun i hi => (hpb i hi).1.1, hemi_len := fun i hi => (P.el i hi).1.1
      hbcf := fun i hi j hj => t8 ((hpb i hi).1.2 j hj) hm (by omega)
      hemi := fun i hi j hj => t8 ((P.el i hi).1.2 j hj) hm (by omega)
      hmet := fun i hi => t8 (hpb i hi).2.1 hm (by omega), hrgh := fun i hi => t8 (hpb i hi).2.2.1 hm (by omega)
      hocc := fun i hi => t8 (hoc i hi).2.2 hm (by omega)
      htbc := fun i hi => t4 (hpb i hi).2.2.2.1.2 hm (by omega), htmr := fun i hi => t4 (hpb i hi).2.2.2.2.2 hm (by omega)
      htn := fun i hi => t4 (hno i hi).2.1 hm (by omega), hto := fun i hi => t4 (hoc i hi).2.1 hm (by omega)
      hte := fun i hi => t4 (hem i hi).2 hm (by omega) }⟩, {
      hm := hm, hbnd := fun i hi => b4 (hem i hi).1 hm (by omega)
      hbaseColor := fun i hi => t4 (hpb i hi).2.2.2.1.1 hm (by omega), hmetal := fun i hi => t4 (hpb i hi).2.2.2.2.1 hm (by omega)
      hnormal := fun i hi => t4 (hno i hi).1 hm (by omega), hoccl := fun i hi => t4 (hoc i hi).1 hm (by omega)
      hemis := fun i hi => t4 (hem i hi).1 hm (by omega)
      hlptr := fun i hi p => t8 ((hg i hi).1.ptr p) hm rfl, hlbase := fun i hi => (hg i hi).1.ok
      hlcount := fun i hi => t4 (hg i hi).1.count hm rfl, hllen32 := fun i hi => (hg i hi).1.len
      hlarr := fun i hi => (hg i hi).2 }⟩

theorem node_ex {xs : List Node} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 376 NodeC q qo xs base blk) :
    ∃ g h : Nat → Loc × Block, NodeIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) (fun i => (h i).1) (fun i => (h i).2) := by
  obtain ⟨g, hg⟩ := ints_fam (sz := 376) (off := 56) hlit (fun x : Node => x.children) fun i hi => (P.el i hi).2.2.2.2.2.2
  obtain ⟨h, hh⟩ := ints_fam (sz := 376) (off := 40) hlit (fun x : Node => x.lods) fun i hi => (P.el i hi).2.2.2.2.2.1
  have hm := P.hm
  exact ⟨g, h, {
      hm := hm, hbnd := fun i hi => b4 (hg i hi).1.count hm (by omega)
      hmesh := fun i hi => t4 (P.el i hi).2.2.1 hm rfl, hskin := fun i hi => t4 (P.el i hi).2.1 hm rfl
      hcam := fun i hi => t4 (P.el i hi).1 hm rfl, hlight := fun i hi => t4 (P.el i hi).2.2.2.1 hm rfl
      hemit := fun i hi => t4 (P.el i hi).2.2.2.2.1 hm rfl
      hcptr := fun i hi p => t8 ((hg i hi).1.ptr p) hm rfl, hcbase := fun i hi => (hg i hi).1.ok
      hccount := fun i hi => t4 (hg i hi).1.count hm rfl, hclen32 := fun i hi => (hg i hi).1.len, hcarr := fun i hi => (hg i hi).2
      hlptr := fun i hi p => t8 ((hh i hi).1.ptr p) hm rfl, hlbase := fun i hi => (hh i hi).1.ok
      hlcount := fun i hi => t4 (hh i hi).1.count hm rfl, hllen32 := fun i hi => (hh i hi).1.len, hlarr := fun i hi => (hh i hi).2 }⟩

theorem scene_ex {xs : List Scene} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 120 SceneC q qo xs base blk) :
    ∃ g h : Nat → Loc × Block, SceneIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) (fun i => (h i).1) (fun i => (h i).2) := by
  obtain ⟨g, hg⟩ := ints_fam (sz := 120) (off := 16) hlit (fun x : Scene => x.nodes) fun i hi => (P.el i hi).1
  obtain ⟨h, hh⟩ := ints_fam (sz := 120) (off := 32) hlit (fun x : Scene => x.audioEmitters) fun i hi => (P.el i hi).2
  have hm := P.hm
  exact ⟨g, h, {
      hm := hm, hbnd := fun i hi => b4 (hh i hi).1.count hm (by omega)
      hnptr := fun i hi p => t8 ((hg i hi).1.ptr p) hm rfl, hnbase := fun i hi => (hg i hi).1.ok
      hncount := fun i hi => t4 (hg i hi).1.count hm rfl, hnlen32 := fun i hi => (hg i hi).1.len, hnarr := fun i hi => (hg i hi).2
      heptr := fun i hi p => t8 ((hh i hi).1.ptr p) hm rfl, hebase := fun i hi => (hh i hi).1.ok
      hecount := fun i hi => t4 (hh i hi).1.count hm rfl, helen32 := fun i hi => (hh i hi).1.len, hearr := fun i hi => (hh i hi).2 }⟩

theorem skin_ex {xs : List Skin} {base : Loc} {blk : Block} (hlit : m 4096 = some Gen.literals) (P : ArrP m 112 SkinC q qo xs base blk) :
    ∃ g : Nat → Loc × Block, Nonempty (SkinMaskArrayAt m base blk xs) ∧ SkinIdxArrayAt m base blk xs (fun i => (g i).1) (fun i => (g i).2) := by
  obtain ⟨g, hg⟩ := ints_fam (sz := 112) (off := 24) hlit (fun x : Skin => x.joints) fun i hi => (P.el i hi).2.2
  have hm := P.hm
  exact ⟨g, ⟨⟨hm, fun i hi => b4 (hg i hi).1.count hm (by omega), fun i hi => t4 (hg i hi).1.count hm rfl, fun i hi => (hg i hi).1.len⟩⟩, {
      hm := hm, hbnd := fun i hi => b4 (hg i hi).1.count hm (by omega)
      hibm := fun i hi => t4 (P.el i hi).1 hm rfl, hskel := fun i hi => t4 (P.el i hi).2.1 hm rfl
      hjptr := fun i hi p => t8 ((hg i hi).1.ptr p) hm rfl, hjbase := fun i hi => (hg i hi).1.ok
      hjcount := fun i hi => t4 (hg i hi).1.count hm rfl, hjlen32 := fun i hi => (hg i hi).1.len, hjarr := fun i hi => (hg i hi).2 }⟩

/-- The memory of a parsed model has the layout the validator's theorems need. -/
theorem modelLayout {mo : Model} (hlit : m 4096 = some Gen.literals) (h : ModelC q qo mo m) : ∃ mblk, Nonempty (ModelLayout m q qo mblk mo) := by
  obtain ⟨mblk, hm⟩ := blkOf h.defaultScene
  obtain ⟨bA, kA, A⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.accessors
  obtain ⟨bN, kN, N⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1.1) h.animations
  obtain ⟨bB, kB, B⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.buffers
  obtain ⟨bV, kV, V⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.bufferViews
  obtain ⟨bT, kT, T⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.2.1.1) h.materials
  obtain ⟨bM, kM, M⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.meshes
  obtain ⟨bO, kO, O⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.nodes
  obtain ⟨bX, kX, X⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.textures
  obtain ⟨bI, kI, I⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h) h.images
  obtain ⟨bK, kK, K⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.skins
  obtain ⟨bP, kP, S⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.samplers
  obtain ⟨bC, kC, C⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1.1) h.cameras
  obtain ⟨bE, kE, E⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1.1) h.scenes
  obtain ⟨bL, kL, L⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1.1) h.lights
  obtain ⟨bG, kG, G⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h) h.audioEmitters
  obtain ⟨bD, kD, D⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h) h.audioSources
  obtain ⟨⟨bH, kH⟩, H, H'⟩ := ints_ex hlit h.thumbnails
  obtain ⟨bU, kU, U⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.extensionsUsed
  obtain ⟨bR, kR, R⟩ := arr_ex hlit (by omega) (fun _ _ _ h => blkOf h.1) h.extensionsRequired
  obtain ⟨g1, f1, ⟨M1⟩, M2⟩ := mesh_ex hlit M
  obtain ⟨g2, g3, ⟨N1⟩, N2⟩ := anim_ex hlit N
  obtain ⟨g4, ⟨T1⟩, T2⟩ := mat_ex hlit T
  obtain ⟨g5, g6, O2⟩ := node_ex hlit O
  obtain ⟨g7, g8, E2⟩ := scene_ex hlit E
  obtain ⟨g9, ⟨K1⟩, K2⟩ := skin_ex hlit K
  have hBufR : BufArrayAt m bB kB mo.buffers := ⟨B.hm, fun i hi => b8 (B.el i hi).2.1 B.hm (by omega), fun i hi => t8 (B.el i hi).1 B.hm rfl, fun i hi => t8 (B.el i hi).2.1 B.hm rfl⟩
  have hBVR : BVArrayAt m bV kV mo.bufferViews := ⟨V.hm, fun i hi => b4 (V.el i hi).2.2.2.1 V.hm (by omega), fun i hi => t4 (V.el i hi).1 V.hm rfl, fun i hi => t8 (V.el i hi).2.1 V.hm rfl,
    fun i hi => t8 (V.el i hi).2.2.1 V.hm rfl, fun i hi => t4 (V.el i hi).2.2.2.1 V.hm rfl⟩
  have hAccR : AccArrayAt m bA kA mo.accessors := ⟨A.hm, fun i hi => b8 (A.el i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2 A.hm (by omega), fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, s1, s2, s3, s4, s5, s6, s7⟩ := A.el i hi
    exact ⟨t4 a1 A.hm rfl, t8 a2 A.hm rfl, t4 a4 A.hm rfl, t8 a5 A.hm rfl, t4 a6 A.hm rfl, t4 s2 A.hm (by omega), t4 s1 A.hm (by omega),
      t4 s5 A.hm (by omega), t4 s4 A.hm (by omega), t8 s3 A.hm (by omega), t4 s6 A.hm (by omega), t8 s7 A.hm (by omega)⟩⟩
  let sp : SpecModelLayout m q qo mblk mo := {
    hm := hm, hmb := b4 R.count hm (by omega), hlit := hlit
    bufbase := bB, bufblk := kB, hbufbase := B.ok, hbufptr := fun p => t8 (B.ptr p) hm rfl, hbufcount := t4 B.count hm rfl, hbuflen := B.len
    hbufarr := ⟨B.hm, fun i hi => b8 (B.el i hi).1 B.hm (by omega), fun i hi => t8 (B.el i hi).1 B.hm rfl⟩
    bvbase := bV, bvblk := kV, hbvbase := V.ok, hbvptr := fun p => t8 (V.ptr p) hm rfl, hbvcount := t4 V.count hm rfl, hbvlen := V.len
    hbvarr := ⟨V.hm, fun i hi => b4 (V.el i hi).2.2.2.2 V.hm (by omega), fun i hi => t8 (V.el i hi).2.2.1 V.hm rfl,
      fun i hi => t4 (V.el i hi).2.2.2.1 V.hm rfl, fun i hi => t4 (V.el i hi).2.2.2.2 V.hm rfl⟩
    accbase := bA, accblk := kA, haccbase := A.ok, haccptr := fun p => t8 (A.ptr p) hm rfl, hacccount := t4 A.count hm rfl, hacclen := A.len
    haccarr := ⟨A.hm, fun i hi => b4 (A.el i hi).2.2.2.2.2.2.2.2.2.1 A.hm (by omega), fun i hi => t8 (A.el i hi).2.1 A.hm rfl,
      fun i hi => t4 (A.el i hi).2.2.1 A.hm rfl, fun i hi => t4 (A.el i hi).2.2.2.1 A.hm rfl, fun i hi => t8 (A.el i hi).2.2.2.2.1 A.hm rfl,
      fun i hi => t4 (A.el i hi).2.2.2.2.2.1 A.hm rfl, fun i hi => t4 (A.el i hi).2.2.2.2.2.2.1.1 A.hm (by omega),
      fun i hi => t4 (A.el i hi).2.2.2.2.2.2.2.1.1 A.hm (by omega), fun i hi => t4 (A.el i hi).2.2.2.2.2.2.2.2.1 A.hm (by omega),
      fun i hi => t4 (A.el i hi).2.2.2.2.2.2.2.2.2.1 A.hm (by omega), fun i hi => (A.el i hi).2.2.2.2.2.2.1.2.1,
      fun i hi => (A.el i hi).2.2.2.2.2.2.2.1.2.1⟩
    meshbase := bM, meshblk := kM, hmeshbase := M.ok, hmeshptr := fun p => t8 (M.ptr p) hm rfl, hmeshcount := t4 M.count hm rfl, hmeshlen := M.len
    pbase := fun i => (g1 i).1, pblk := fun i => (g1 i).2, hmeshes := M1
    matbase := bT, matblk := kT, hmatbase := T.ok, hmatptr := fun p => t8 (T.ptr p) hm rfl, hmatcount := t4 T.count hm rfl, hmatlen := T.len
    hmats := T1
    cambase := bC, camblk := kC, hcambase := C.ok, hcamptr := fun p => t8 (C.ptr p) hm rfl, hcamcount := t4 C.count hm rfl, hcamlen := C.len
    hcams := ⟨C.hm, fun i hi => b8 (C.el i hi).2.2.2.2.2.2.2.2 C.hm (by omega), fun i hi => strAt hlit C.hm (C.el i hi).1,
      fun i hi => t8 (C.el i hi).2.1 C.hm rfl, fun i hi => t8 (C.el i hi).2.2.1 C.hm rfl, fun i hi => t8 (C.el i hi).2.2.2.1 C.hm rfl,
      fun i hi => t8 (C.el i hi).2.2.2.2.1 C.hm rfl, fun i hi => t8 (C.el i hi).2.2.2.2.2.1 C.hm rfl,
      fun i hi => t8 (C.el i hi).2.2.2.2.2.2.1 C.hm rfl, fun i hi => t8 (C.el i hi).2.2.2.2.2.2.2.1 C.hm rfl,
      fun i hi => t8 (C.el i hi).2.2.2.2.2.2.2.2 C.hm rfl⟩
    smpbase := bP, smpblk := kP, hsmpbase := S.ok, hsmpptr := fun p => t8 (S.ptr p) hm rfl, hsmpcount := t4 S.count hm rfl, hsmplen := S.len
    hsamps := ⟨S.hm, fun i hi => b4 (S.el i hi).2.2.2 S.hm (by omega), fun i hi => t4 (S.el i hi).2.1 S.hm rfl, fun i hi => t4 (S.el i hi).1 S.hm rfl,
      fun i hi => t4 (S.el i hi).2.2.1 S.hm rfl, fun i hi => t4 (S.el i hi).2.2.2 S.hm rfl⟩
    skbase := bK, skblk := kK, hskbase := K.ok, hskptr := fun p => t8 (K.ptr p) hm rfl, hskcount := t4 K.count hm rfl, hsklen := K.len
    hskins := K1
    lgtbase := bL, lgtblk := kL, hlgtbase := L.ok, hlgtptr := fun p => t8 (L.ptr p) hm rfl, hlgtcount := t4 L.count hm rfl, hlgtlen := L.len
    hlgts := ⟨L.hm, fun i hi => b8 (L.el i hi).2 L.hm (by omega), fun i hi => strAt hlit L.hm (L.el i hi).1, fun i hi => t8 (L.el i hi).2 L.hm rfl⟩
    anbase := bN, anblk := kN, hanbase := N.ok, hanptr := fun p => t8 (N.ptr p) hm rfl, hancount := t4 N.count hm rfl, hanlen := N.len
    cbase := fun i => (g2 i).1, cblk := fun i => (g2 i).2, sbase := fun i => (g3 i).1, sblk := fun i => (g3 i).2, hanims := N1
    reqblk := kR, usedblk := kU, reqb := bR, usedb := bU
    hmodel := ⟨hm, b4 R.count hm (by omega), fun p => t8 (R.ptr p) hm rfl, R.ok, R.hm, fun p => t8 (U.ptr p) hm rfl, U.ok, U.hm,
      t4 R.count hm rfl, t4 U.count hm rfl, R.len, U.len, fun i hi => GlTF.C.Proofs.World.bS (R.el i hi) R.hm (by omega), fun i hi => strAt hlit R.hm (R.el i hi),
      fun i hi => GlTF.C.Proofs.World.bS (U.el i hi) U.hm (by omega), fun i hi => strAt hlit U.hm (U.el i hi)⟩ }
  exact ⟨mblk, ⟨{
    spec := sp
    hBufR := hBufR, hBVR := hBVR, hAccR := hAccR
    meshAbase := fun i j => (f1 i j).ab, meshAblk := fun i j => (f1 i j).ak, meshTbase := fun i j => (f1 i j).tb, meshTblk := fun i j => (f1 i j).tk
    meshCbase := fun i j => (f1 i j).cb, meshCblk := fun i j => (f1 i j).ck, meshTpbase := fun i j => (f1 i j).pb, meshTpblk := fun i j => (f1 i j).pk
    hMeshIdx := M2
    matLbase := fun i => (g4 i).1, matLblk := fun i => (g4 i).2, hMatIdx := T2
    jbase := fun i => (g9 i).1, jblk := fun i => (g9 i).2, hSkinIdx := K2
    hAnimIdx := N2
    nbase := bO, nblk := kO, ncbase := fun i => (g5 i).1, ncblk := fun i => (g5 i).2, nlbase := fun i => (g6 i).1, nlblk := fun i => (g6 i).2
    hpNode := fun p => t8 (O.ptr p) hm rfl, bNode := O.ok, hNode := O2
    texbase := bX, texblk := kX, hpTex := fun p => t8 (X.ptr p) hm rfl, bTex := X.ok
    hTex := ⟨X.hm, fun i hi => b4 (X.el i hi).2 X.hm (by omega), fun i hi => t4 (X.el i hi).2 X.hm rfl, fun i hi => t4 (X.el i hi).1 X.hm rfl⟩
    imgbase := bI, imgblk := kI, hpImg := fun p => t8 (I.ptr p) hm rfl, bImg := I.ok, hImg := I.i32s 56 _ fun _ _ _ h => h
    scbase := bE, scblk := kE, snbase := fun i => (g7 i).1, snblk := fun i => (g7 i).2, sebase := fun i => (g8 i).1, seblk := fun i => (g8 i).2
    hpScene := fun p => t8 (E.ptr p) hm rfl, bScene := E.ok, hScene := E2
    asbase := bD, asblk := kD, hpAS := fun p => t8 (D.ptr p) hm rfl, bAS := D.ok, hAS := D.i32s 32 _ fun _ _ _ h => h
    aebase := bG, aeblk := kG, hpAE := fun p => t8 (G.ptr p) hm rfl, bAE := G.ok, hAE := G.i32s 184 _ fun _ _ _ h => h
    thbase := bH, thblk := kH, hpTh := fun p => t8 (H.ptr p) hm rfl, bTh := H.ok, hTh := H'
    hcNode := t4 O.count hm rfl, hcTex := t4 X.count hm rfl, hcImg := t4 I.count hm rfl, hcScene := t4 E.count hm rfl
    hcAE := t4 G.count hm rfl, hcAS := t4 D.count hm rfl, hcTh := t4 H.count hm rfl, hdef := t4 h.defaultScene hm rfl
    lNode := O.len, lTex := X.len, lImg := I.len, lScene := E.len, lAE := G.len, lAS := D.len, lTh := H.len }⟩⟩

end World
end GlTF.C.Proofs
