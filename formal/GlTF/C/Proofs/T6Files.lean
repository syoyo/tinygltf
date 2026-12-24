import GlTF.C.Proofs.T6File

/-! # External files and their buffers

`Parsed` says that the file of a buffer is what `read_file` answered to a call
for the path of that buffer. Here is what this means for a `read_file` that
reads from a file system `fs`: the model is the one that the specification
gives for `fs`, so each external buffer has the contents of its own file. -/

namespace GlTF.C.Proofs
open GlTF.C GlTF.FromJson GlTF.Json GlTF.Model

/-- Whenever `read_file` gives a file, it is the one that `fs` has at the path.
    It may still fail at any time. -/
def ReadsFrom (fs : Bytes → Option Bytes) (sc : Bytes) : Prop :=
  ∀ k path d, fileOf (scriptAt sc k) path = some d → fs path = some d

theorem buffer_mono {bin : Bin} {f g : Bytes → Option Bytes} {i : Nat} {v : Value} {b : Buffer} (hfg : ∀ u d, f u = some d → g u = some d)
    (h : FromJson.buffer bin f i v = some b) : FromJson.buffer bin g i v = some b := by
  unfold FromJson.buffer at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨nm, h1, uri, h2, bl, h3, h⟩ := h
  refine ⟨nm, h1, uri, h2, bl, h3, ?_⟩
  by_cases e1 : uri = []
  · rw [if_pos e1] at h ⊢; exact h
  rw [if_neg e1] at h ⊢
  by_cases e2 : B64.isDataUri uri = 1
  · rw [if_pos e2] at h ⊢; exact h
  rw [if_neg e2] at h ⊢
  by_cases e3 : uriSafe (percentDecode uri)
  · rw [if_pos e3] at h ⊢
    cases hf : f uri with
    | none => rw [hf] at h; cases h
    | some d => rw [hf] at h; rw [hfg _ _ hf]; exact h
  · rw [if_neg e3] at h; cases h

theorem mapM_mono {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) : ∀ {l : List α} {xs : List β}, l.mapM f = some xs → l.mapM g = some xs
  | [], xs, h => by simpa using h
  | a :: l, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    exact ⟨y, hfg _ _ h1, ys, mapM_mono hfg h2, rfl⟩

/-- A model does not depend on files that its document does not use. -/
theorem fromJson_mono {bin : Bin} {f g : Files} {req : Bool} {doc : Value} {mo : Model} (hfg : ∀ i u d, f i u = some d → g i u = some d)
    (h : fromJson bin f req doc = some mo) : fromJson bin g req doc = some mo := by
  have h1 := fromJson_buffers h
  have h2 : sectionIdx (fun i => FromJson.buffer bin (g i) i) doc "buffers" = some mo.buffers := by
    refine mapM_mono (fun ⟨v, i⟩ b e => ?_) h1
    dsimp only at e ⊢
    split at e
    · exact buffer_mono (hfg i) e
    · cases e
  unfold fromJson at h ⊢
  rw [h1] at h; rw [h2]; exact h

/-- **External files.** The model is that of the document with the files of
    `fs`: the buffer with the URI `u` has the contents of the file at the path
    of `u` in the base directory. -/
theorem ParsesP.files {P : POpts} {dir sc : Bytes} {bin : Bin} {doc : Value} {mo : Model} {fs : Bytes → Option Bytes} (h : ParsesP P dir sc bin doc mo)
    (hfs : ReadsFrom fs sc) : fromJson bin (fun _ u => fs (uriPath dir u)) P.reqAsset doc = some mo := by
  obtain ⟨files, _, h1, h2⟩ := h
  exact fromJson_mono (fun i u d e => by obtain ⟨k, e'⟩ := h1 i u d e; exact hfs k _ _ e') h2

/-- For `tg3_parse_file`: the document is the file at `path`, and the external
    buffers are the files at their paths in the directory of `path`. -/
theorem ParsedFile.files {path sc : Bytes} {P : POpts} {fs : Bytes → Option Bytes} (h : ParsedFile m q qo path sc P) (hfs : ReadsFrom fs sc) :
    ∃ inp src bin doc mo, fs path = some inp ∧ parseDocument P.f32 src = some doc ∧ World.ModelC q qo mo m ∧
      fromJson bin (fun _ u => fs (uriPath (dirOf path) u)) P.reqAsset doc = some mo ∧
      ((isGlb inp ∧ ∃ f, Glb.parseFrame inp = .ok f ∧ src = valueSlice inp f.jsonOff (f.jsonOff + f.jsonLen) ∧ bin = Glb.Frame.bin f 0 inp 0) ∨
        (¬ isGlb inp ∧ src = inp ∧ bin = none)) := by
  obtain ⟨_, inp, h0, h⟩ := h
  unfold ParsedAuto at h
  split at h
  · rename_i hg
    obtain ⟨f, hf, doc, mo, _, _, _, h1, h2, _, _, _, h3, _⟩ := h
    exact ⟨inp, _, _, doc, mo, hfs 0 _ _ h0, h1, h3, h2.files hfs, Or.inl ⟨hg, f, hf, rfl, rfl⟩⟩
  · rename_i hg
    obtain ⟨doc, mo, _, _, _, h1, h2, _, _, _, h3, _⟩ := h
    exact ⟨inp, _, _, doc, mo, hfs 0 _ _ h0, h1, h3, h2.files hfs, Or.inr ⟨hg, rfl, rfl⟩⟩

/-! ### Such callbacks exist -/

/-- The answer that gives `d` for `path` and fails for any other path. -/
def keyed (path d : Bytes) : Bytes := 2 :: (encodeLE 4 path.length ++ path ++ encodeLE 4 d.length ++ d)

theorem scriptNum_enc {n : Nat} {r : Bytes} (h : n < 4294967296) : scriptNum (encodeLE 4 n ++ r) 0 = n := by
  have e : 4 - (encodeLE 4 n ++ r).length = 0 := by rw [List.length_append, encodeLE_length]; omega
  simp only [scriptNum, scriptTake, List.drop_zero]
  rw [e, List.take_left' (encodeLE_length 4 n), List.replicate_zero, List.append_nil, decodeLE_encodeLE]
  omega

theorem keyed_spec {path d r : Bytes} (h1 : path.length < 4294967296) (h2 : d.length < 4294967296) :
    fileOf (keyed path d ++ r) path = some d ∧ (∀ p, p ≠ path → fileOf (keyed path d ++ r) p = none) ∧ scriptNext (keyed path d ++ r) = r := by
  have e0 : (scriptTake (keyed path d ++ r) 1).headD 0 = 2 := rfl
  have e1 : scriptNum (keyed path d ++ r) 1 = path.length := by
    have := scriptNum_enc (r := path ++ encodeLE 4 d.length ++ d ++ r) h1
    simpa [scriptNum, keyed, List.append_assoc] using this
  have e2 : (keyed path d ++ r).drop 5 = path ++ (encodeLE 4 d.length ++ (d ++ r)) := by
    show ((encodeLE 4 path.length ++ path ++ encodeLE 4 d.length ++ d) ++ r).drop 4 = _
    simp only [List.append_assoc]
    exact List.drop_left' (encodeLE_length 4 _)
  have e3 : scriptKey (keyed path d ++ r) = path := by rw [scriptKey, e1, e2]; exact List.take_left' rfl
  have e4 : scriptBody (keyed path d ++ r) = encodeLE 4 d.length ++ (d ++ r) := by rw [scriptBody, e3, e2]; exact List.drop_left' rfl
  have e5 : scriptData (keyed path d ++ r) = d := by
    rw [scriptData, e4, scriptNum_enc h2, List.drop_left' (encodeLE_length 4 _)]; exact List.take_left' rfl
  refine ⟨?_, fun p hp => ?_, ?_⟩
  · simp only [fileOf, e0, e3, e5, if_true]
  · simp only [fileOf, e0, e3, if_neg (Ne.symm hp)]
  · simp only [scriptNext, e0, e4, e5, List.drop_left' (encodeLE_length 4 _)]
    exact List.drop_left' rfl

/-- One answer for each of the files `l`, in this order. -/
def scriptFor (l : List (Bytes × Bytes)) : Bytes := l.flatMap fun x => keyed x.1 x.2

/-- For every list of files of `fs` there is a `read_file` that gives them. -/
theorem scriptFor_reads {fs : Bytes → Option Bytes} : ∀ {l : List (Bytes × Bytes)},
    (∀ x ∈ l, fs x.1 = some x.2 ∧ x.1.length < 4294967296 ∧ x.2.length < 4294967296) →
    ReadsFrom fs (scriptFor l) ∧ ∀ i x, l[i]? = some x → fileOf (scriptAt (scriptFor l) i) x.1 = some x.2
  | [], _ => by
    have : ∀ k, scriptAt [] k = [] := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [scriptAt, ih]; rfl
    refine ⟨fun k p d h => ?_, fun i x h => by simp at h⟩
    rw [show scriptFor [] = [] from rfl, this] at h; cases h
  | x :: l, h => by
    obtain ⟨g1, g2, g3⟩ := h x (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := scriptFor_reads (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨k1, k2, k3⟩ := keyed_spec (r := scriptFor l) g2 g3
    have e0 : scriptFor (x :: l) = keyed x.1 x.2 ++ scriptFor l := by simp [scriptFor]
    rw [e0]
    have e : ∀ k, scriptAt (keyed x.1 x.2 ++ scriptFor l) (k + 1) = scriptAt (scriptFor l) k := fun k => by
      rw [Nat.add_comm, ← scriptAt_add]
      show scriptAt (scriptNext (keyed x.1 x.2 ++ scriptFor l)) k = _
      rw [k3]
    refine ⟨fun k p d hd => ?_, fun i y hy => ?_⟩
    · cases k with
      | zero =>
        by_cases hp : p = x.1
        · subst hp; exact g1.trans (k1.symm.trans hd)
        · exact absurd ((k2 p hp).symm.trans hd) (by simp)
      | succ k => rw [e] at hd; exact i1 k p d hd
    · cases i with
      | zero => cases hy; exact k1
      | succ i => rw [e]; exact i2 i y hy

end GlTF.C.Proofs
