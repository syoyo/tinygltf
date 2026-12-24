/-
  Byte-level round trips of the writer: base64 data URIs and the GLB container.
-/
import GlTF.Write

namespace GlTF.Write
open GlTF GlTF.FromJson

/-! ### Base64 -/

theorem b64Char_ok (v : Nat) (h : v < 64) :
    ¬ B64.charValue (b64Char v) < 0 ∧ wrap32 (B64.charValue (b64Char v)) = v ∧ b64Char v ≠ 0x3d := by
  have : ∀ v : Fin 64, ¬ B64.charValue (b64Char v.1) < 0 ∧ wrap32 (B64.charValue (b64Char v.1)) = v.1 ∧
    b64Char v.1 ≠ 0x3d := by decide
  exact this ⟨v, h⟩

theorem step_char (a b : Nat) (o : GlTF.Bytes) (v : Nat) (h : v < 64) :
    B64.step ⟨a, b, o⟩ (b64Char v) = if 8 ≤ b + 6 then
      ⟨(a * 64 + v) % 4294967296, b + 6 - 8, o ++ [((a * 64 + v) % 4294967296 / 2 ^ (b + 6 - 8) % 256).toUInt8]⟩
    else ⟨(a * 64 + v) % 4294967296, b + 6, o⟩ := by
  obtain ⟨h1, h2, _⟩ := b64Char_ok v h
  simp only [B64.step, ite_eq_right h1, h2]

theorem fold0 (a : Nat) (o l : GlTF.Bytes) (v : Nat) (h : v < 64) :
    (b64Char v :: l).foldl B64.step ⟨a, 0, o⟩ = l.foldl B64.step ⟨(a * 64 + v) % 4294967296, 6, o⟩ := by
  rw [List.foldl_cons, step_char _ _ _ _ h]; rfl
theorem fold6 (a : Nat) (o l : GlTF.Bytes) (v : Nat) (h : v < 64) :
    (b64Char v :: l).foldl B64.step ⟨a, 6, o⟩ =
      l.foldl B64.step ⟨(a * 64 + v) % 4294967296, 4, o ++ [((a * 64 + v) % 4294967296 / 16 % 256).toUInt8]⟩ := by
  rw [List.foldl_cons, step_char _ _ _ _ h]; rfl
theorem fold4 (a : Nat) (o l : GlTF.Bytes) (v : Nat) (h : v < 64) :
    (b64Char v :: l).foldl B64.step ⟨a, 4, o⟩ =
      l.foldl B64.step ⟨(a * 64 + v) % 4294967296, 2, o ++ [((a * 64 + v) % 4294967296 / 4 % 256).toUInt8]⟩ := by
  rw [List.foldl_cons, step_char _ _ _ _ h]; rfl
theorem fold2 (a : Nat) (o l : GlTF.Bytes) (v : Nat) (h : v < 64) :
    (b64Char v :: l).foldl B64.step ⟨a, 2, o⟩ =
      l.foldl B64.step ⟨(a * 64 + v) % 4294967296, 0, o ++ [((a * 64 + v) % 4294967296 / 1 % 256).toUInt8]⟩ := by
  rw [List.foldl_cons, step_char _ _ _ _ h]; rfl

theorem byte_eq {n : Nat} {a : UInt8} (h : n = a.toNat) : n.toUInt8 = a := by subst h; simp

/-- The characters without padding. -/
def b64Core : GlTF.Bytes → GlTF.Bytes
  | [] => []
  | [a] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16)]
  | [a, b] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16 + b.toNat / 16), b64Char (b.toNat % 16 * 4)]
  | a :: b :: c :: r =>
    b64Char (a.toNat / 4) :: b64Char (a.toNat % 4 * 16 + b.toNat / 16) ::
      b64Char (b.toNat % 16 * 4 + c.toNat / 64) :: b64Char (c.toNat % 64) :: b64Core r

theorem encode_core : ∀ bs, ∃ k, b64Encode bs = b64Core bs ++ List.replicate k 0x3d
  | [] => ⟨0, rfl⟩
  | [_] => ⟨2, rfl⟩
  | [_, _] => ⟨1, rfl⟩
  | _ :: _ :: _ :: r => by
    obtain ⟨k, h⟩ := encode_core r
    exact ⟨k, by simp [b64Encode, b64Core, h]⟩

theorem core_ne : ∀ bs, ∀ c ∈ b64Core bs, c ≠ 0x3d
  | [], c, h => by simp [b64Core] at h
  | [a], c, h => by
    have := a.toNat_lt
    simp only [b64Core, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact (b64Char_ok _ (by omega)).2.2
  | [a, b], c, h => by
    have := a.toNat_lt; have := b.toNat_lt
    simp only [b64Core, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact (b64Char_ok _ (by omega)).2.2
  | a :: b :: d :: r, c, h => by
    have := a.toNat_lt; have := b.toNat_lt; have := d.toNat_lt
    simp only [b64Core, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · exact (b64Char_ok _ (by omega)).2.2
    · exact (b64Char_ok _ (by omega)).2.2
    · exact (b64Char_ok _ (by omega)).2.2
    · exact (b64Char_ok _ (by omega)).2.2
    · exact core_ne r c h

theorem decode_core : ∀ (bs : GlTF.Bytes) (a : Nat) (o : GlTF.Bytes),
    ((b64Core bs).foldl B64.step ⟨a, 0, o⟩).out = o ++ bs
  | [], a, o => by simp [b64Core]
  | [x], a, o => by
    have hx := x.toNat_lt
    rw [b64Core, fold0 _ _ _ _ (by omega), fold6 _ _ _ _ (by omega), List.foldl_nil]
    dsimp only
    rw [byte_eq (a := x) (by omega)]
  | [x, y], a, o => by
    have hx := x.toNat_lt; have hy := y.toNat_lt
    rw [b64Core, fold0 _ _ _ _ (by omega), fold6 _ _ _ _ (by omega), fold4 _ _ _ _ (by omega), List.foldl_nil]
    dsimp only
    rw [byte_eq (a := x) (by omega), byte_eq (a := y) (by omega)]
    simp
  | x :: y :: z :: r, a, o => by
    have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
    rw [b64Core, fold0 _ _ _ _ (by omega), fold6 _ _ _ _ (by omega), fold4 _ _ _ _ (by omega), fold2 _ _ _ _ (by omega),
      decode_core r, byte_eq (a := x) (by omega), byte_eq (a := y) (by omega), byte_eq (a := z) (by omega)]
    simp

theorem trimLen_pad (xs : GlTF.Bytes) (h : ∀ c ∈ xs, c ≠ 0x3d) (k : Nat) :
    ∀ j, j ≤ k → B64.trimLenFrom (xs ++ List.replicate k 0x3d) (xs.length + j) = xs.length
  | 0, _ => by
    cases hc : xs.length with
    | zero => rfl
    | succ n =>
      have hn : n < xs.length := by omega
      have : (xs ++ List.replicate k 0x3d)[n]? = some xs[n] := by
        rw [List.getElem?_append_left hn]; exact List.getElem?_eq_getElem hn
      rw [Nat.add_zero, B64.trimLenFrom, this, ite_eq_right]
      intro he; injection he with he
      exact h _ (List.getElem_mem hn) he
  | j + 1, hj => by
    have : (xs ++ List.replicate k (0x3d : UInt8))[xs.length + j]? = some 0x3d := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left (by omega)]
    rw [← Nat.add_assoc, B64.trimLenFrom, ite_eq_left this]
    exact trimLen_pad xs h k j (by omega)

theorem b64_roundtrip (bs : GlTF.Bytes) : B64.decode (B64.trimPad (b64Encode bs)) = bs := by
  obtain ⟨k, hk⟩ := encode_core bs
  have ht : B64.trimPad (b64Encode bs) = b64Core bs := by
    have := trimLen_pad (b64Core bs) (core_ne bs) k k (Nat.le_refl k)
    unfold B64.trimPad
    rw [hk, List.length_append, List.length_replicate, this, List.take_left' rfl]
  rw [ht, B64.decode]
  simpa using decode_core bs 0 []

theorem encode_ne {bs : GlTF.Bytes} (h : bs ≠ []) : b64Encode bs ≠ [] := by
  match bs, h with
  | [_], _ => simp [b64Encode]
  | [_, _], _ => simp [b64Encode]
  | _ :: _ :: _ :: _, _ => simp [b64Encode]

/-- The data of an embedded buffer is read back from its URI. -/
theorem embedded_ok (bs : GlTF.Bytes) (h : bs ≠ []) :
    B64.isDataUri (embedPrefix ++ b64Encode bs) = 1 ∧ dataUriBytes (embedPrefix ++ b64Encode bs) = some bs := by
  have hl : embedPrefix.length = 37 := by decide
  generalize he : b64Encode bs = e
  have hen : e ≠ [] := he ▸ encode_ne h
  have t5 : (embedPrefix ++ e).take 5 = B64.dataUriPrefix := rfl
  have d37 : (embedPrefix ++ e).drop 37 = e := rfl
  have len : (embedPrefix ++ e).length = 37 + e.length := by rw [List.length_append, hl]
  constructor
  · unfold B64.isDataUri; rw [ite_eq_left ⟨by omega, t5⟩]
  · have hp : B64.parseDataUri (embedPrefix ++ e) (embedPrefix ++ e).length =
        .ok (List.take 24 ((embedPrefix ++ e).drop 5)) 37 e.length := by
      have s1 : B64.firstSemiFrom 0 ((embedPrefix ++ e).drop 5) = some 24 := rfl
      have s2 : ((embedPrefix ++ e).drop 30).take 7 = B64.base64Marker := rfl
      unfold B64.parseDataUri
      simp only [List.take_length, s1]
      rw [ite_eq_left ⟨by omega, t5⟩, ite_eq_left ⟨by omega, s2⟩]
      congr 1
    unfold dataUriBytes
    rw [hp]
    simp only [d37, List.take_length, ite_eq_right hen]
    rw [← he, b64_roundtrip]

/-! ### GLB -/

theorem byteAt_append (a b : GlTF.Bytes) (i : Nat) : Glb.byteAt (a ++ b) (a.length + i) = Glb.byteAt b i := by
  simp only [Glb.byteAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem rd32_append (a b : GlTF.Bytes) (i : Nat) : Glb.rd32 (a ++ b) (a.length + i) = Glb.rd32 b i := by
  simp only [Glb.rd32, Nat.add_assoc, byteAt_append]

theorem rd64_append (a b : GlTF.Bytes) (i : Nat) : Glb.rd64 (a ++ b) (a.length + i) = Glb.rd64 b i := by
  simp only [Glb.rd64, Nat.add_assoc, rd32_append]

theorem rd32_enc (n : Nat) (h : n < 2 ^ 32) (r : GlTF.Bytes) : Glb.rd32 (Glb.encLE 4 n ++ r) 0 = n := by
  simp [Glb.rd32, Glb.byteAt, Glb.encLE]; omega

theorem rd64_enc (n : Nat) (h : n < 2 ^ 64) (r : GlTF.Bytes) : Glb.rd64 (Glb.encLE 8 n ++ r) 0 = n := by
  simp [Glb.rd64, Glb.rd32, Glb.byteAt, Glb.encLE]; omega

/-- Header of a chunk. -/
def chunkHead (is64 : Bool) (len type : Nat) : GlTF.Bytes :=
  if is64 then Glb.encLE 8 len ++ Glb.encLE 4 type else Glb.encLE 4 len ++ Glb.encLE 4 type
def hdrSize (is64 : Bool) : Nat := if is64 then 12 else 8

theorem chunkHead_length (is64 len type) : (chunkHead is64 len type).length = hdrSize is64 := by
  cases is64 <;> simp [chunkHead, hdrSize, Glb.encLE_length]

theorem chunkHead_read (is64 : Bool) (len type : Nat) (pre post : GlTF.Bytes)
    (hl : len < if is64 then 2 ^ 64 else 2 ^ 32) (ht : type < 2 ^ 32) :
    Glb.chunkLen (pre ++ (chunkHead is64 len type ++ post)) (hdrSize is64) pre.length = len ∧
    Glb.chunkType (pre ++ (chunkHead is64 len type ++ post)) (hdrSize is64) pre.length = type := by
  cases is64 with
  | true =>
    simp only [ite_true] at hl
    have e8 := Glb.encLE_length 8 len
    simp only [Glb.chunkLen, Glb.chunkType, hdrSize, chunkHead, ite_true]
    refine ⟨?_, ?_⟩
    · have := rd64_append pre (Glb.encLE 8 len ++ (Glb.encLE 4 type ++ post)) 0
      rw [List.append_assoc]; rw [Nat.add_zero] at this; rw [this, rd64_enc _ hl]
    · rw [List.append_assoc, rd32_append]
      have := rd32_append (Glb.encLE 8 len) (Glb.encLE 4 type ++ post) 0
      rw [e8] at this; rw [this, rd32_enc _ ht]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hl
    have e4 := Glb.encLE_length 4 len
    simp only [Glb.chunkLen, Glb.chunkType, hdrSize, chunkHead, Bool.false_eq_true, ite_false, show (8 : Nat) ≠ 12 by decide]
    refine ⟨?_, ?_⟩
    · have := rd32_append pre (Glb.encLE 4 len ++ (Glb.encLE 4 type ++ post)) 0
      rw [List.append_assoc]; rw [Nat.add_zero] at this; rw [this, rd32_enc _ hl]
    · rw [List.append_assoc, rd32_append]
      have := rd32_append (Glb.encLE 4 len) (Glb.encLE 4 type ++ post) 0
      rw [e4] at this; rw [this, rd32_enc _ ht]

/-- The chunk loop reads one aligned chunk and goes on after it. -/
theorem loop_chunk (is64 : Bool) (type : Nat) (pre data post d : GlTF.Bytes) (fuel : Nat) (f : Glb.Frame)
    (hd : d = pre ++ (chunkHead is64 data.length type ++ (data ++ post)))
    (hl : data.length < if is64 then 2 ^ 64 else 2 ^ 32) (ht : type < 2 ^ 32)
    (ha : (pre.length + hdrSize is64 + data.length) % 4 = 0) :
    Glb.loop d (hdrSize is64) (fuel + 1) pre.length f =
      Glb.loop d (hdrSize is64) fuel (pre.length + hdrSize is64 + data.length)
        (Glb.record f type (pre.length + hdrSize is64) data.length) := by
  obtain ⟨h1, h2⟩ := chunkHead_read is64 data.length type pre (data ++ post) hl ht
  have len : d.length = pre.length + (hdrSize is64 + (data.length + post.length)) := by
    rw [hd]; simp [chunkHead_length]
  rw [← hd] at h1 h2
  rw [Glb.loop, ite_eq_left (by omega), h1, h2, ite_eq_right (by omega)]
  congr 1
  simp only [Glb.next, Glb.pad, ha]; omega

theorem align4_spec (n : Nat) : n ≤ Glb.align4 n ∧ Glb.align4 n % 4 = 0 := by
  unfold Glb.align4; omega

theorem pad_length (l : GlTF.Bytes) (x : UInt8) :
    (l ++ List.replicate (Glb.align4 l.length - l.length) x).length = Glb.align4 l.length := by
  have := (align4_spec l.length).1; simp; omega

theorem slice (a b c : GlTF.Bytes) (n m : Nat) (h1 : a.length = n) (h2 : b.length = m) :
    ((a ++ (b ++ c)).drop n).take m = b := by
  subst h1; subst h2; simp

/-- Header of the file up to the first chunk. -/
def fileHead (is64 : Bool) (total : Nat) : GlTF.Bytes :=
  if is64 then Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 3 ++ Glb.encLE 8 total
  else Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 2 ++ Glb.encLE 4 total

theorem parseFrame_head (is64 : Bool) (total : Nat) (r d : GlTF.Bytes) (hd : d = fileHead is64 total ++ r)
    (hl : d.length = total) (hr : 8 ≤ r.length) (ht : total < if is64 then 2 ^ 64 else 2 ^ 32) :
    Glb.parseFrame d = Glb.loop d (hdrSize is64) (d.length + 1) (fileHead is64 total).length { is64 := is64 } := by
  have m0 : Glb.byteAt d 0 = 0x67 ∧ Glb.byteAt d 1 = 0x6C ∧ Glb.byteAt d 2 = 0x54 ∧ Glb.byteAt d 3 = 0x46 := by
    rw [hd]; cases is64 <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have l1 := congrArg List.length hd
  cases is64 with
  | true =>
    simp only [ite_true] at ht
    have v : Glb.rd32 d 4 = 3 := by
      have := rd32_append (Glb.encLE 4 0x46546C67) (Glb.encLE 4 3 ++ (Glb.encLE 8 total ++ r)) 0
      rw [rd32_enc _ (by decide)] at this
      rw [hd]; simpa [fileHead, Glb.encLE_length] using this
    have t : Glb.rd64 d 8 = total := by
      have := rd64_append (Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 3) (Glb.encLE 8 total ++ r) 0
      rw [rd64_enc _ ht] at this
      rw [hd]; simpa [fileHead, Glb.encLE_length] using this
    have hh : (fileHead true total).length = 16 := by simp [fileHead, Glb.encLE_length]
    rw [List.length_append, hh] at l1
    unfold Glb.parseFrame
    rw [ite_eq_right (by omega), ite_eq_left m0, v, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by omega), t, ite_eq_right (by omega), hh]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ht
    have v : Glb.rd32 d 4 = 2 := by
      have := rd32_append (Glb.encLE 4 0x46546C67) (Glb.encLE 4 2 ++ (Glb.encLE 4 total ++ r)) 0
      rw [rd32_enc _ (by decide)] at this
      rw [hd]; simpa [fileHead, Glb.encLE_length] using this
    have t : Glb.rd32 d 8 = total := by
      have := rd32_append (Glb.encLE 4 0x46546C67 ++ Glb.encLE 4 2) (Glb.encLE 4 total ++ r) 0
      rw [rd32_enc _ ht] at this
      rw [hd]; simpa [fileHead, Glb.encLE_length] using this
    have hh : (fileHead false total).length = 12 := by simp [fileHead, Glb.encLE_length]
    rw [List.length_append, hh] at l1
    unfold Glb.parseFrame
    rw [ite_eq_right (by omega), ite_eq_left m0, v, ite_eq_left rfl, t, ite_eq_right (by omega), hh]; rfl

/-- A written GLB file parses, its JSON chunk is the document followed by
    spaces, and its BIN chunk, if there is data, the data followed by zeros. -/
theorem glb_ok (json bin : GlTF.Bytes) (is64 : Bool) (out : GlTF.Bytes) (h : glbBytes json bin is64 = some out) :
    ∃ f p q, Glb.parseFrame out = .ok f ∧
      (out.drop f.jsonOff).take f.jsonLen = json ++ List.replicate p 0x20 ∧
      f.hasBin = decide (bin ≠ []) ∧
      (bin ≠ [] → (out.drop f.binOff).take f.binLen = bin ++ List.replicate q 0) := by
  suffices hs : ∃ f, Glb.parseFrame out = .ok f ∧
      (out.drop f.jsonOff).take f.jsonLen = json ++ List.replicate (Glb.align4 json.length - json.length) 0x20 ∧
      f.hasBin = decide (bin ≠ []) ∧ (bin ≠ [] → (out.drop f.binOff).take f.binLen =
        bin ++ List.replicate (Glb.align4 bin.length - bin.length) 0) from
    hs.imp fun f hf => ⟨_, _, hf⟩
  generalize hJ : json ++ List.replicate (Glb.align4 json.length - json.length) 0x20 = J
  generalize hB : bin ++ List.replicate (Glb.align4 bin.length - bin.length) 0 = B
  have lJ : J.length = Glb.align4 json.length := by rw [← hJ]; exact pad_length json 0x20
  have lB : B.length = Glb.align4 bin.length := by rw [← hB]; exact pad_length bin 0
  have aJ := (align4_spec json.length).2
  have aB := (align4_spec bin.length).2
  have tJ : Glb.chunkJSON < 2 ^ 32 := by decide
  have tB : Glb.chunkBIN < 2 ^ 32 := by decide
  have hstart : ∀ t, (fileHead is64 t).length = if is64 then 16 else 12 := by
    intro t; cases is64 <;> simp [fileHead, Glb.encLE_length]
  have hlim : (if is64 then 2 ^ 64 - 1 else 2 ^ 32 - 1) + 1 = if is64 then 2 ^ 64 else 2 ^ 32 := by cases is64 <;> rfl
  have hhdr : hdrSize is64 = if is64 then 12 else 8 := rfl
  have hal : ((if is64 then 16 else 12) + (if is64 then 12 else 8)) % 4 = 0 := by cases is64 <;> rfl
  have hge : 8 ≤ if is64 then 12 else 8 := by cases is64 <;> decide
  have hh4 : (if is64 then 12 else 8) % 4 = 0 := by cases is64 <;> rfl
  unfold glbBytes at h
  unfold Glb.layout at h
  simp only at h
  generalize hs : (if is64 = true then 16 else 12) = start at h hstart hal
  generalize hh : (if is64 = true then 12 else 8) = hdr at h hhdr hal hge hh4
  generalize hL : (if is64 = true then 2 ^ 64 - 1 else 2 ^ 32 - 1) = limit at h hlim
  generalize hM : (if is64 = true then 2 ^ 64 else 2 ^ 32) = M at hlim
  split at h
  · simp at h
  · rename_i h0
    split at h
    · rename_i hb
      have hb' : bin = [] := List.eq_nil_of_length_eq_zero hb
      simp only [Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false, List.append_nil, hJ] at h
      have e : out = fileHead is64 (start + hdr + Glb.align4 json.length) ++
          (chunkHead is64 J.length Glb.chunkJSON ++ (J ++ [])) := by
        rw [← h, lJ]; cases is64 <;> simp [glbHeader, fileHead, chunkHead]
      have len : out.length = start + hdr + Glb.align4 json.length := by
        rw [e]; simp only [List.length_append, hstart, chunkHead_length, hhdr, lJ, List.length_nil]; omega
      have p1 := parseFrame_head is64 _ _ out e len (by simp only [List.length_append, chunkHead_length, hhdr]; omega) (by rw [hM]; omega)
      rw [len] at p1
      obtain ⟨n, hn⟩ : ∃ n, start + hdr + Glb.align4 json.length + 1 = n + 1 + 1 := ⟨start + hdr + Glb.align4 json.length - 1, by omega⟩
      rw [hn, loop_chunk is64 Glb.chunkJSON _ J [] out (n + 1) _ e (by rw [hM, lJ]; omega) tJ (by rw [hstart, hhdr, lJ]; omega),
        hstart, hhdr, lJ, Glb.loop, ite_eq_right (by omega)] at p1
      refine ⟨_, p1.trans rfl, ?_, by simp [Glb.record, hb'], fun hc => absurd hb' hc⟩
      simp only [Glb.record, ite_true]
      rw [e, ← List.append_assoc]
      exact slice _ J [] _ _ (by rw [List.length_append, hstart, chunkHead_length, hhdr]) lJ
    · rename_i hb
      have hb' : bin ≠ [] := by rintro rfl; exact hb rfl
      split at h
      · simp at h
      · rename_i h1
        simp only [Option.map_some, Option.some.injEq, ite_true, hJ, hB] at h
        have e : out = fileHead is64 (start + hdr + Glb.align4 json.length + hdr + Glb.align4 bin.length) ++
            (chunkHead is64 J.length Glb.chunkJSON ++ (J ++ (chunkHead is64 B.length Glb.chunkBIN ++ (B ++ [])))) := by
          rw [← h, lJ, lB]; cases is64 <;> simp [glbHeader, binHeader, fileHead, chunkHead]
        generalize hT : start + hdr + Glb.align4 json.length + hdr + Glb.align4 bin.length = T at e h1
        have len : out.length = T := by
          rw [e]; simp only [List.length_append, hstart, chunkHead_length, hhdr, lJ, lB, List.length_nil]; omega
        have p1 := parseFrame_head is64 _ _ out e len (by simp only [List.length_append, chunkHead_length, hhdr]; omega) (by rw [hM]; omega)
        have e2 : out = (fileHead is64 T ++ (chunkHead is64 J.length Glb.chunkJSON ++ J)) ++
            (chunkHead is64 B.length Glb.chunkBIN ++ (B ++ [])) := by rw [e]; simp
        have l2 : (fileHead is64 T ++ (chunkHead is64 J.length Glb.chunkJSON ++ J)).length = start + hdr + Glb.align4 json.length := by
          simp only [List.length_append, hstart, chunkHead_length, hhdr, lJ]; omega
        have q := fun n f => loop_chunk is64 Glb.chunkBIN _ B [] out n f e2 (by rw [hM, lB]; omega) tB (by rw [l2, hhdr, lB]; omega)
        rw [len] at p1
        obtain ⟨n, hn⟩ : ∃ n, T + 1 = n + 1 + 1 + 1 := ⟨T - 2, by omega⟩
        rw [hn, loop_chunk is64 Glb.chunkJSON _ J _ out (n + 1 + 1) _ e (by rw [hM, lJ]; omega) tJ (by rw [hstart, hhdr, lJ]; omega),
          hstart, hhdr, lJ] at p1
        rw [l2, hhdr, lB] at q
        rw [q (n + 1), Glb.loop, ite_eq_right (by omega)] at p1
        refine ⟨_, p1.trans rfl, ?_, by simp [Glb.record, Glb.chunkBIN, Glb.chunkJSON, hb'], fun _ => ?_⟩
        · simp only [Glb.record, ite_true, show Glb.chunkBIN ≠ Glb.chunkJSON by decide, ite_false]
          rw [e, ← List.append_assoc]
          exact slice _ J _ _ _ (by rw [List.length_append, hstart, chunkHead_length, hhdr]) lJ
        · simp only [Glb.record, ite_true, show Glb.chunkBIN ≠ Glb.chunkJSON by decide, ite_false]
          rw [e2, ← List.append_assoc]
          exact slice _ B [] _ _ (by rw [List.length_append, l2, chunkHead_length, hhdr]) lB

end GlTF.Write
