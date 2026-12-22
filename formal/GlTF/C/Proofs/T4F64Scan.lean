/-
  T4: the JSON number scan (`tg3json__f64_scan`, fid 97) and the clamped
  leading-decimal-exponent computation (`tg3json__f64_dec_exp`, fid 98).

  The scan initialises and fills the `tg3json__f64_scratch` block and never
  touches any other block.  The representation relation below keeps the
  scalar fields and the captured decimal prefix; bytes outside the written
  ranges (and the unused tails of the limb arrays) are left arbitrary.
-/
import GlTF.C.Proofs.T4Int64
import GlTF.F64Sticky
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Scratch layout and representation relation -/

/-- Byte width of the `tg3json__f64_scratch` block on LP64. -/
def F64ScratchSize : Nat := 3064

/-- The scalar fields of the scratch structure that the scan writes. --/
inductive F64Field where
  | numLen | denLen | tmpLen
  | neg | ndig | sticky | seen | expSign
  | intCount | leadZeros | expMag
  deriving DecidableEq, Repr

def F64Field.off : F64Field → Nat
  | .numLen => 1536
  | .denLen => 2276
  | .tmpLen => 3016
  | .neg => 3020
  | .ndig => 3024
  | .sticky => 3028
  | .seen => 3032
  | .expSign => 3036
  | .intCount => 3040
  | .leadZeros => 3048
  | .expMag => 3056

def F64Field.width : F64Field → Nat
  | .numLen | .denLen | .tmpLen | .neg | .ndig | .sticky | .seen | .expSign => 4
  | .intCount | .leadZeros | .expMag => 8

@[simp] theorem F64Field.off_numLen : F64Field.numLen.off = 1536 := rfl
@[simp] theorem F64Field.off_denLen : F64Field.denLen.off = 2276 := rfl
@[simp] theorem F64Field.off_tmpLen : F64Field.tmpLen.off = 3016 := rfl
@[simp] theorem F64Field.off_neg : F64Field.neg.off = 3020 := rfl
@[simp] theorem F64Field.off_ndig : F64Field.ndig.off = 3024 := rfl
@[simp] theorem F64Field.off_sticky : F64Field.sticky.off = 3028 := rfl
@[simp] theorem F64Field.off_seen : F64Field.seen.off = 3032 := rfl
@[simp] theorem F64Field.off_expSign : F64Field.expSign.off = 3036 := rfl
@[simp] theorem F64Field.off_intCount : F64Field.intCount.off = 3040 := rfl
@[simp] theorem F64Field.off_leadZeros : F64Field.leadZeros.off = 3048 := rfl
@[simp] theorem F64Field.off_expMag : F64Field.expMag.off = 3056 := rfl

@[simp] theorem F64Field.width_numLen : F64Field.numLen.width = 4 := rfl
@[simp] theorem F64Field.width_denLen : F64Field.denLen.width = 4 := rfl
@[simp] theorem F64Field.width_tmpLen : F64Field.tmpLen.width = 4 := rfl
@[simp] theorem F64Field.width_neg : F64Field.neg.width = 4 := rfl
@[simp] theorem F64Field.width_ndig : F64Field.ndig.width = 4 := rfl
@[simp] theorem F64Field.width_sticky : F64Field.sticky.width = 4 := rfl
@[simp] theorem F64Field.width_seen : F64Field.seen.width = 4 := rfl
@[simp] theorem F64Field.width_expSign : F64Field.expSign.width = 4 := rfl
@[simp] theorem F64Field.width_intCount : F64Field.intCount.width = 8 := rfl
@[simp] theorem F64Field.width_leadZeros : F64Field.leadZeros.width = 8 := rfl
@[simp] theorem F64Field.width_expMag : F64Field.expMag.width = 8 := rfl

/-- Abstract scan state, stored as raw representation words. --/
structure F64Sc where
  digs : Bytes
  numLen : Nat
  denLen : Nat
  tmpLen : Nat
  neg : Nat
  ndig : Nat
  sticky : Nat
  seen : Nat
  expSign : Nat
  intCount : Nat
  leadZeros : Nat
  expMag : Nat
  deriving Repr

def F64Sc.get (S : F64Sc) : F64Field → Nat
  | .numLen => S.numLen
  | .denLen => S.denLen
  | .tmpLen => S.tmpLen
  | .neg => S.neg
  | .ndig => S.ndig
  | .sticky => S.sticky
  | .seen => S.seen
  | .expSign => S.expSign
  | .intCount => S.intCount
  | .leadZeros => S.leadZeros
  | .expMag => S.expMag

def F64Sc.setField (S : F64Sc) (f : F64Field) (v : Nat) : F64Sc :=
  match f with
  | .numLen => { S with numLen := v }
  | .denLen => { S with denLen := v }
  | .tmpLen => { S with tmpLen := v }
  | .neg => { S with neg := v }
  | .ndig => { S with ndig := v }
  | .sticky => { S with sticky := v }
  | .seen => { S with seen := v }
  | .expSign => { S with expSign := v }
  | .intCount => { S with intCount := v }
  | .leadZeros => { S with leadZeros := v }
  | .expMag => { S with expMag := v }

@[simp] theorem F64Sc.get_setField_same (S : F64Sc) (f : F64Field) (v : Nat) :
    (S.setField f v).get f = v := by cases f <;> rfl

@[simp] theorem F64Sc.get_setField_ne (S : F64Sc) {f g : F64Field} (v : Nat) (h : g ≠ f) :
    (S.setField f v).get g = S.get g := by
  cases f <;> cases g <;> simp_all [F64Sc.setField, F64Sc.get]

/-- A state is well formed when the captured prefix fits the 800-byte array
    and every scalar value fits its C width. --/
def F64Sc.WF (S : F64Sc) : Prop :=
  S.digs.length ≤ 800 ∧ ∀ f : F64Field, F64Sc.get S f < 256 ^ f.width

def F64Sc.pushDigit (S : F64Sc) (c : UInt8) : F64Sc :=
  { S with digs := S.digs ++ [c], ndig := S.ndig + 1 }

@[simp] theorem F64Sc.get_pushDigit (S : F64Sc) (c : UInt8) (f : F64Field) :
    F64Sc.get (F64Sc.pushDigit S c) f =
      (if f = .ndig then S.ndig + 1 else F64Sc.get S f) := by
  cases f <;> rfl

theorem F64Sc.WF.setField {S : F64Sc} {f : F64Field} {v : Nat}
    (h : S.WF) (hv : v < 256 ^ f.width) : (S.setField f v).WF := by
  refine ⟨by cases f <;> simpa [F64Sc.setField] using h.1, ?_⟩
  intro g
  by_cases hg : g = f
  · subst hg; simpa using hv
  · rw [F64Sc.get_setField_ne S v hg]; exact h.2 g

theorem F64Field.off_ge_800 (f : F64Field) : 800 ≤ f.off := by
  cases f <;> decide

theorem F64Field.disjoint {f g : F64Field} (h : f ≠ g) :
    f.off + f.width ≤ g.off ∨ g.off + g.width ≤ f.off := by
  cases f <;> cases g <;> simp_all [F64Field.off, F64Field.width]

/-- `w` little-endian bytes at offset `o` encode `v`. --/
def IntAt (w : Nat) (blk : Block) (o v : Nat) : Prop :=
  o + w ≤ blk.length ∧ List.take w (List.drop o blk) = encodeLE w v

/-- The scratch block holds the scan state `S`. --/
structure F64ScratchAt (blk : Block) (S : F64Sc) : Prop where
  hlen : blk.length = F64ScratchSize
  hwf : S.WF
  hdigs : List.take S.digs.length blk = S.digs
  hfields : ∀ f : F64Field, IntAt f.width blk f.off (F64Sc.get S f)

/-- A block in memory holds the scan state `S`. --/
def F64ScratchAtMem (m : Mem) (sp : Nat) (S : F64Sc) : Prop :=
  ∃ blk, m sp = some blk ∧ F64ScratchAt blk S

/-! ### Generic memory facts -/

theorem IntAt.splice_same {w : Nat} {blk : Block} {o v v' : Nat}
    (h : IntAt w blk o v) : IntAt w (splice blk o (encodeLE w v')) o v' := by
  have hlen : o + (encodeLE w v').length ≤ blk.length := by
    simpa [encodeLE_length] using h.1
  refine ⟨?_, ?_⟩
  · rw [splice_length blk o (encodeLE w v') hlen]; exact h.1
  · simpa [encodeLE_length] using splice_inside blk o (encodeLE w v') hlen

theorem IntAt.splice_other {w : Nat} {blk : Block} {o v : Nat}
    {w' o' v' : Nat} (h : IntAt w blk o v)
    (hs : o' + w' ≤ blk.length)
    (hd : o + w ≤ o' ∨ o' + w' ≤ o) :
    IntAt w (splice blk o' (encodeLE w' v')) o v := by
  have hlen : o' + (encodeLE w' v').length ≤ blk.length := by
    simpa [encodeLE_length] using hs
  refine ⟨?_, ?_⟩
  · rw [splice_length blk o' (encodeLE w' v') hlen]; exact h.1
  · rcases hd with hd | hd
    · rw [read_prefix blk o' (encodeLE w' v') hlen o w hd]; exact h.2
    · rw [read_suffix blk o' (encodeLE w' v') hlen o w (by simpa [encodeLE_length] using hd)]; exact h.2

theorem take_splice_le {n o w : Nat} {blk : Block} {v : Nat}
    (h : o + w ≤ blk.length) (hn : n ≤ o) :
    List.take n (splice blk o (encodeLE w v)) = List.take n blk := by
  have hlen : o + (encodeLE w v).length ≤ blk.length := by
    simpa [encodeLE_length] using h
  have hd := read_prefix blk o (encodeLE w v) hlen 0 n (by simpa using hn)
  simpa using hd

theorem take_splice_succ {blk : Block} {o : Nat} {c : UInt8} (ho : o < blk.length) :
    List.take (o + 1) (splice blk o [c]) = List.take o blk ++ [c] := by
  have htake : (blk.take o).length = o := by rw [List.length_take]; omega
  have h1 : List.take (o + 1) (splice blk o [c]) =
      List.take (o + 1) ((blk.take o ++ [c]) ++ blk.drop (o + 1)) := rfl
  have h2 : (blk.take o ++ [c]).length = o + 1 := by simp [htake]
  rw [h1, List.take_append, h2]
  simp [htake, List.take_of_length_le]

theorem encodeLE_one_byte (c : UInt8) : encodeLE 1 c.toNat = [c] := by
  have hc := UInt8.toNat_lt c
  simp only [encodeLE, Nat.zero_add, Nat.div_eq_of_lt (by omega : c.toNat < 256),
    Nat.mod_eq_of_lt hc]
  have : c.toNat.toUInt8 = c := by simp [Nat.toUInt8]
  simp [this]

theorem encodeLE_decodeLE : ∀ (bs : Block), encodeLE bs.length (decodeLE bs) = bs := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [List.length_cons, encodeLE, decodeLE]
    have hmod : (b.toNat + 256 * decodeLE bs) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [hmod]
    have hdiv : (b.toNat + 256 * decodeLE bs) / 256 = decodeLE bs := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256)]
      have : b.toNat / 256 = 0 := Nat.div_eq_of_lt hb
      rw [this, Nat.zero_add]
    rw [hdiv, ih]
    have hb' : b.toNat.toUInt8 = b := by simp [Nat.toUInt8]
    simp [hb']

theorem IntAt_decode (blk : Block) (o w : Nat) (h : o + w ≤ blk.length) :
    IntAt w blk o (decodeLE (List.take w (List.drop o blk))) := by
  refine ⟨h, ?_⟩
  let bs := List.take w (List.drop o blk)
  have hlen : bs.length = w := by
    simp only [bs, List.length_take, List.length_drop]; omega
  change bs = encodeLE w (decodeLE bs)
  rw [← hlen]
  exact (encodeLE_decodeLE bs).symm


/-- Decoded raw value of a scratch field in a block. --/
def F64Field.decode (blk : Block) (f : F64Field) : Nat :=
  decodeLE (List.take f.width (List.drop f.off blk))

/-- The arbitrary initial state read from a scratch block. --/
def F64Sc.fromBlk (blk : Block) : F64Sc :=
{ digs := []
  numLen := F64Field.numLen.decode blk
  denLen := F64Field.denLen.decode blk
  tmpLen := F64Field.tmpLen.decode blk
  neg := F64Field.neg.decode blk
  ndig := F64Field.ndig.decode blk
  sticky := F64Field.sticky.decode blk
  seen := F64Field.seen.decode blk
  expSign := F64Field.expSign.decode blk
  intCount := F64Field.intCount.decode blk
  leadZeros := F64Field.leadZeros.decode blk
  expMag := F64Field.expMag.decode blk }

@[simp] theorem F64Sc.get_fromBlk (blk : Block) (f : F64Field) :
    F64Sc.get (F64Sc.fromBlk blk) f = f.decode blk := by cases f <;> rfl

theorem F64ScratchAt.fromBlk {blk : Block} (hlen : blk.length = F64ScratchSize) :
    F64ScratchAt blk (F64Sc.fromBlk blk) := by
  refine ⟨hlen, ?_, by simp [F64Sc.fromBlk], ?_⟩
  · constructor
    · simp [F64Sc.fromBlk]
    · intro f
      have hbound : f.off + f.width ≤ blk.length := by
        cases f <;> simp [F64Field.off, F64Field.width, F64ScratchSize] at hlen ⊢ <;> omega
      have hlt := decodeLE_lt' (List.take f.width (List.drop f.off blk))
      have hlenf : (List.take f.width (List.drop f.off blk)).length = f.width := by
        rw [List.length_take, List.length_drop]; omega
      rw [hlenf] at hlt
      simpa [F64Field.decode, F64Field.width] using hlt
  · intro f
    have h := IntAt_decode blk f.off f.width (by
      cases f <;> simp [F64Field.off, F64Field.width, F64ScratchSize] at hlen ⊢ <;> omega)
    simpa [F64Sc.get_fromBlk, F64Field.decode] using h

/-- Overwriting one scalar field updates the abstract state by exactly that
    field. --/
theorem F64ScratchAt.setField {blk : Block} {S : F64Sc} {f : F64Field} {v : Nat}
    (h : F64ScratchAt blk S) (hv : v < 256 ^ f.width) :
    F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hlenf : f.off + f.width ≤ blk.length := (h.hfields f).1
  have hblen : (splice blk f.off (encodeLE f.width v)).length = F64ScratchSize := by
    rw [splice_length _ _ _ (by simpa [encodeLE_length] using hlenf)]
    exact h.hlen
  have hwf : (S.setField f v).WF := h.hwf.setField hv
  have hdigs : List.take (S.setField f v).digs.length
      (splice blk f.off (encodeLE f.width v)) = (S.setField f v).digs := by
    have hfd : (S.setField f v).digs = S.digs := by cases f <;> rfl
    rw [hfd]
    have hoff := F64Field.off_ge_800 f
    have hnd : S.digs.length ≤ 800 := h.hwf.1
    rw [take_splice_le (w := f.width) (v := v) hlenf (by omega)]
    exact h.hdigs
  refine ⟨hblen, hwf, hdigs, ?_⟩
  intro g
  by_cases hg : g = f
  · subst hg
    have hsame := IntAt.splice_same (w := g.width) (blk := blk) (o := g.off)
      (v := F64Sc.get S g) (v' := v) (h.hfields g)
    simpa using hsame
  · have hd : g.off + g.width ≤ f.off ∨ f.off + f.width ≤ g.off := by
      rcases F64Field.disjoint (Ne.symm hg) with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    have hother := IntAt.splice_other (w := g.width) (blk := blk) (o := g.off)
      (v := F64Sc.get S g) (w' := f.width) (o' := f.off) (v' := v)
      (h.hfields g) hlenf hd
    simpa [F64Sc.get_setField_ne S v hg] using hother

/-- Appending one captured digit to the `digs` prefix. --/
theorem F64ScratchAt.storeAtEnd {blk : Block} {S : F64Sc} {c : UInt8}
    (h : F64ScratchAt blk S) (heq : S.digs.length = S.ndig) (hnd : S.ndig < 800) :
    F64ScratchAt (splice blk S.ndig (encodeLE 1 c.toNat)) S := by
  have hlenBlk : blk.length = 3064 := h.hlen
  have hstore : S.ndig + (encodeLE 1 c.toNat).length ≤ blk.length := by
    rw [encodeLE_length]; omega
  refine ⟨?_, h.hwf, ?_, ?_⟩
  · rw [splice_length _ _ _ hstore]; exact h.hlen
  · have hle : S.digs.length ≤ S.ndig := by omega
    have htake := take_splice_le (w := 1) (v := c.toNat) hstore hle
    exact htake.trans h.hdigs
  · intro g
    have hoff := F64Field.off_ge_800 g
    have hd : g.off + g.width ≤ S.ndig ∨ S.ndig + 1 ≤ g.off := by right; omega
    have hstore' : S.ndig + 1 ≤ blk.length := by
      simpa [encodeLE_length] using hstore
    have hother := IntAt.splice_other (w := g.width) (blk := blk) (o := g.off)
      (v := F64Sc.get S g) (w' := 1) (o' := S.ndig) (v' := c.toNat)
      (h.hfields g) hstore' hd
    simpa [F64Sc.get] using hother

theorem F64ScratchAt.captureDigit {blk : Block} {S : F64Sc} {c : UInt8}
    (h : F64ScratchAt blk S) (heq : S.digs.length = S.ndig) (hnd : S.ndig < 800) :
    F64ScratchAt
      (splice (splice blk S.ndig (encodeLE 1 c.toNat)) 3024
        (encodeLE 4 (S.ndig + 1)))
      (F64Sc.pushDigit S c) := by
  let blkA := splice blk S.ndig (encodeLE 1 c.toNat)
  have hAtA : F64ScratchAt blkA S := F64ScratchAt.storeAtEnd h heq hnd
  have hlenA : blkA.length = 3064 := hAtA.hlen
  have hlenBlk : blk.length = 3064 := h.hlen
  have hstoreN : 3024 + 4 ≤ blkA.length := by omega
  have hfd : List.take (F64Sc.pushDigit S c).digs.length
      (splice blkA 3024 (encodeLE 4 (S.ndig + 1))) =
      (F64Sc.pushDigit S c).digs := by
    have hdigsA : List.take S.digs.length blkA = S.digs := hAtA.hdigs
    have hpref : List.take (S.digs.length + 1) blkA = S.digs ++ [c] := by
      have htake := take_splice_succ (blk := blk) (o := S.ndig) (c := c) (by omega)
      have hh := h.hdigs
      rw [heq] at hh
      dsimp [blkA]
      rw [heq, encodeLE_one_byte c]
      simpa [hh] using htake
    have hle : S.digs.length + 1 ≤ 3024 := by omega
    have htake2 := take_splice_le (w := 4) (v := S.ndig + 1) hstoreN hle
    have hpref' : List.take (S.digs.length + 1) blkA = S.digs ++ [c] := hpref
    simpa [F64Sc.pushDigit, List.length_append, List.length_singleton] using
      (htake2.trans hpref')
  have hwfPush : (F64Sc.pushDigit S c).WF := by
    refine ⟨?_, ?_⟩
    · simp [F64Sc.pushDigit]; omega
    · intro g
      cases g with
      | ndig =>
        have hndw := h.hwf.2 .ndig
        simp [F64Field.width, F64Sc.get] at hndw
        simp [F64Sc.pushDigit, F64Sc.get, F64Field.width]
        omega
      | numLen => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .numLen
      | denLen => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .denLen
      | tmpLen => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .tmpLen
      | neg => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .neg
      | sticky => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .sticky
      | seen => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .seen
      | expSign => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .expSign
      | intCount => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .intCount
      | leadZeros => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .leadZeros
      | expMag => simpa [F64Sc.pushDigit, F64Sc.get] using h.hwf.2 .expMag
  refine ⟨?_, hwfPush, hfd, ?_⟩
  · rw [splice_length blkA 3024 (encodeLE 4 (S.ndig + 1))
      (by simpa [encodeLE_length] using hstoreN)]
    exact hlenA
  · intro g
    have hgA : IntAt g.width blkA g.off (F64Sc.get S g) := hAtA.hfields g
    by_cases hg : g = .ndig
    · subst hg
      have hsame := IntAt.splice_same (w := 4) (blk := blkA) (o := 3024)
        (v := S.ndig) (v' := S.ndig + 1)
        (by simpa [F64Field.off, F64Field.width, F64Sc.get] using hgA)
      simpa [F64Sc.pushDigit, F64Sc.get, F64Field.off, F64Field.width] using hsame
    · have hd : g.off + g.width ≤ 3024 ∨ 3024 + 4 ≤ g.off := by
        have := F64Field.disjoint (f := g) (g := .ndig) hg
        simpa [F64Field.off, F64Field.width] using this
      have hother := IntAt.splice_other (w := g.width) (blk := blkA) (o := g.off)
        (v := F64Sc.get S g) (w' := 4) (o' := 3024) (v' := S.ndig + 1)
        hgA (by simpa [encodeLE_length] using hstoreN) hd
      simpa [blkA, F64Sc.get_pushDigit, hg] using hother

theorem F64ScratchAt.appendDigs {blk : Block} {S : F64Sc} {c : UInt8}
    (h : F64ScratchAt blk S) (hc : S.digs.length < 800) :
    F64ScratchAt (splice blk S.digs.length (encodeLE 1 c.toNat))
      { S with digs := S.digs ++ [c] } := by
  rw [encodeLE_one_byte c]
  have hblen_old : blk.length = 3064 := h.hlen
  have hstore : S.digs.length + [c].length ≤ blk.length := by simp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splice_length _ _ _ (by simpa using hstore)]; exact h.hlen
  · refine ⟨by simp; omega, ?_⟩
    intro f
    have hf := h.hwf.2 f
    cases f <;> simpa [F64Sc.get, F64Sc.setField] using hf
  · have htake := take_splice_succ (blk := blk) (o := S.digs.length) (c := c) (by omega)
    simpa [List.length_append, h.hdigs] using htake
  · intro g
    have hoff := F64Field.off_ge_800 g
    have hd : g.off + g.width ≤ S.digs.length ∨ S.digs.length + 1 ≤ g.off := by
      right; omega
    have hother := IntAt.splice_other (w := g.width) (blk := blk) (o := g.off)
      (v := F64Sc.get S g) (w' := 1) (o' := S.digs.length) (v' := c.toNat)
      (h.hfields g) (by omega) hd
    simpa [F64Sc.get, encodeLE_one_byte c] using hother


/-! ### Expression helpers shared by scan and dec_exp -/

/-- The `int32_t` value of a loaded signed `char` byte after C promotion. --/
def byteI32 (c : UInt8) : Nat :=
  IntTy.i32.wrap (IntTy.i8.toInt c.toNat)

theorem byteI32_lt (c : UInt8) : byteI32 c < 4294967296 := by
  have h := wrap_lt IntTy.i32 (IntTy.i8.toInt c.toNat)
  have hm : IntTy.i32.modulus = 4294967296 := by decide
  simpa [byteI32, hm] using h

theorem toInt_i32_lit (k : Nat) (hk : k < 2147483648) :
    IntTy.i32.toInt k = (k : Int) := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus]
  omega

theorem i8_toInt_eq (n : Nat) (hn : n < 256) :
    IntTy.i8.toInt n = if n < 128 then (n : Int) else (n : Int) - 256 := by
  simp [IntTy.toInt, IntTy.i8, IntTy.modulus]
  split <;> omega

theorem byteI32_toInt (c : UInt8) :
    IntTy.i32.toInt (byteI32 c) =
      if c.toNat < 128 then (c.toNat : Int) else (c.toNat : Int) - 256 := by
  have hcl := UInt8.toNat_lt c
  have hr := i8_toInt_range c.toNat hcl
  have h := i32_toInt_wrap (IntTy.i8.toInt c.toNat) (by omega) (by omega)
  simp only [byteI32] at h ⊢
  rw [h, i8_toInt_eq c.toNat hcl]

theorem byteI32_eq_iff (c : UInt8) (k : Nat) (hk : k < 128) :
    (IntTy.i32.toInt (byteI32 c) = (k : Int)) ↔ c.toNat = k := by
  rw [byteI32_toInt]
  have hcl := UInt8.toNat_lt c
  by_cases hc : c.toNat < 128 <;> simp [hc] <;> omega

theorem byteI32_range_iff (c : UInt8) (lo hi : Nat) (hlo : lo < 128) (hhi : hi < 128) :
    (lo ≤ IntTy.i32.toInt (byteI32 c) ∧ IntTy.i32.toInt (byteI32 c) ≤ hi) ↔
      (lo ≤ c.toNat ∧ c.toNat ≤ hi) := by
  rw [byteI32_toInt]
  have hcl := UInt8.toNat_lt c
  by_cases hc : c.toNat < 128 <;> simp [hc] <;> omega

/-- `(int32_t)*p` where `p` is local 3. --/
def f64ByteP : Expr :=
  .cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.var 3))

theorem evLoadByteP {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ f64ByteP (.int IntTy.i32 (byteI32 c)) := by
  have hcl := UInt8.toNat_lt c
  have hload : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨8, true⟩) (.var 3)) (.int IntTy.i8 c.toNat) :=
    EvE.load (EvE.var h3) (load_i8_byte m pb blk off c hm ho hc)
  exact EvE.cast hload (evalCast_i32_i8 c.toNat hcl)

def f64ByteCmp (op : BinOp) (k : Nat) : Expr :=
  .bin op (some IntTy.i32) f64ByteP (.const (.int IntTy.i32 k))

theorem evByteCmp {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) = (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_eq_i32_gen (byteI32 c) k (byteI32_lt c)
      (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evByteNe {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ne k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) ≠ (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_ne_i32_gen (byteI32 c) k (byteI32_lt c)
      (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evByteGe {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ge k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) ≥ (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_ge_i32_toInt (byteI32 c) k (byteI32_lt c)
      (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evByteLe {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .le k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) ≤ (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_le_i32_toInt (byteI32 c) k (byteI32_lt c)
      (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evPtrNe {lc : Locals} {m : Mem} {pb o e : Nat}
    (h3 : lc 3 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ne none (.var 3) (.var 1))
      (boolVal (decide (o ≠ e))) := by
  refine EvE.bin (EvE.var h3) (EvE.var h1) ?_
  simp [evalBin, isPtr, ptrEq, ptrRel]

theorem evPtrEq {lc : Locals} {m : Mem} {pb o e : Nat}
    (h3 : lc 3 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq none (.var 3) (.var 1))
      (boolVal (decide (o = e))) := by
  refine EvE.bin (EvE.var h3) (EvE.var h1) ?_
  simp [evalBin, isPtr, ptrEq, ptrRel]


/-! ### Loading and storing scratch fields -/

theorem evLoadScratchI32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 2) f.off))
      (.int IntTy.i32 (F64Sc.get S f)) := by
  have hbound : f.off + 4 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.i32 4 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem evLoadScratchI64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i64) (.field (.var 2) f.off))
      (.int IntTy.i64 (F64Sc.get S f)) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.i64 8 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem evLoadScratchU64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 2) f.off))
      (.int IntTy.u64 (F64Sc.get S f)) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.u64 8 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem exsStoreScratchI32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {off v : Nat} {e : Expr} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (ho : off + 4 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i32) (.field (.var 2) off) e) .normal
      ⟨lc, m.upd sp (splice blk off (encodeLE 4 v)), false⟩ := by
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) off) (.ptr sp off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm off (by omega)
    simpa using this
  have hmem := store_int m sp off blk hm IntTy.i32 v ho
  exact ExS.store haddr he rfl hmem

theorem exsStoreScratchI64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {off v : Nat} {e : Expr} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (ho : off + 8 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i64) (.field (.var 2) off) e) .normal
      ⟨lc, m.upd sp (splice blk off (encodeLE 8 v)), false⟩ := by
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) off) (.ptr sp off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm off (by omega)
    simpa using this
  have hmem := store_int m sp off blk hm IntTy.i64 v ho
  exact ExS.store haddr he rfl hmem

theorem exsStoreScratchU64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {off v : Nat} {e : Expr} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (ho : off + 8 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.u64) (.field (.var 2) off) e) .normal
      ⟨lc, m.upd sp (splice blk off (encodeLE 8 v)), false⟩ := by
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) off) (.ptr sp off) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm off (by omega)
    simpa using this
  have hmem := store_int m sp off blk hm IntTy.u64 v ho
  exact ExS.store haddr he rfl hmem

theorem exsStoreScratchNestedI32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {o1 o2 v : Nat} {e : Expr} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (ho : o1 + o2 + 4 ≤ blk.length)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i32) (.field (.field (.var 2) o1) o2) e) .normal
      ⟨lc, m.upd sp (splice blk (o1 + o2) (encodeLE 4 v)), false⟩ := by
  have hf1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) o1) (.ptr sp o1) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm o1 (by omega)
    simpa using this
  have haddr : EvE Gen.prog ⟨lc, m, false⟩
      (.field (.field (.var 2) o1) o2) (.ptr sp (o1 + o2)) := by
    refine EvE.field hf1 ?_
    simp [ptrAddN, hm, show o1 + o2 ≤ blk.length by omega]
  have hmem := store_int m sp (o1 + o2) blk hm IntTy.i32 v ho
  exact ExS.store haddr he rfl hmem

/-- The address expression `s->digs[s->ndig]`. --/
def f64DigAddr : Expr :=
  .index (.field (.var 2) 0)
    (.load (.int IntTy.i32) (.field (.var 2) 3024)) 1

theorem evDigAddr {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S)
    (hnd32 : S.ndig < 4294967296)
    (hndsign : IntTy.i32.toInt S.ndig = (S.ndig : Int))
    (hndlen : S.ndig + 1 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ f64DigAddr (.ptr sp S.ndig) := by
  have hbase : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 0) (.ptr sp 0) := by
    have := evFieldPtr lc m false 2 sp 0 blk h2 hm 0 (by omega)
    simpa using this
  have hidx : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i32) (.field (.var 2) 3024))
      (.int IntTy.i32 S.ndig) := by
    have hld := evLoadScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
      (f := .ndig) h2 hm h rfl
    simpa [F64Sc.get, F64Field.off] using hld
  have hq : 0 + S.ndig * 1 ≤ blk.length := by omega
  have hr := evIndexPtrSignedExpr lc m false sp 0 blk (.field (.var 2) 0)
    (.load (.int IntTy.i32) (.field (.var 2) 3024)) S.ndig S.ndig 1
    hbase hidx hnd32 hndsign hq hm
  simpa [f64DigAddr] using hr

/-- Store a digit byte at `s->digs[s->ndig]`. --/
theorem exsStoreDigit {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {pb : Nat} {pblk : Block}
    {S : F64Sc} {pboff ndig : Nat} {c : UInt8}
    (h2 : lc 2 = some (.ptr sp 0)) (h3 : lc 3 = some (.ptr pb pboff))
    (hm : m sp = some blk) (hpb : m pb = some pblk)
    (h : F64ScratchAt blk S)
    (hnd : ndig = S.ndig)
    (hnd32 : ndig < 4294967296)
    (hndsign : IntTy.i32.toInt ndig = (ndig : Int))
    (hndlen : ndig + 1 ≤ blk.length)
    (hboff : pboff < pblk.length) (hc : pblk[pboff]? = some c) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i8) f64DigAddr (.load (.int IntTy.i8) (.var 3))) .normal
      ⟨lc, m.upd sp (splice blk ndig (encodeLE 1 c.toNat)), false⟩ := by
  subst hnd
  have haddr := evDigAddr (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
    h2 hm h hnd32 hndsign hndlen
  have hload : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.i8) (.var 3)) (.int IntTy.i8 c.toNat) :=
    EvE.load (EvE.var h3) (load_i8_byte m pb pblk pboff c hpb hboff hc)
  have hmem := store_int m sp S.ndig blk hm IntTy.i8 c.toNat hndlen
  exact ExS.store haddr hload rfl hmem

/-! ## Generated scan code pieces -/

def f64C32 (k : Nat) : Expr := .const (.int ⟨32, true⟩ k)
def f64C32u (k : Nat) : Expr := .const (.int ⟨32, false⟩ k)
def f64C64i (k : Nat) : Expr := .const (.int ⟨64, true⟩ k)
def f64C64u (k : Nat) : Expr := .const (.int ⟨64, false⟩ k)

def f64Fld (off : Nat) : Expr := .field (.var 2) off
def f64LoadI32 (off : Nat) : Expr := .load (.int ⟨32, true⟩) (f64Fld off)
def f64LoadI64 (off : Nat) : Expr := .load (.int ⟨64, true⟩) (f64Fld off)
def f64LoadU64 (off : Nat) : Expr := .load (.int ⟨64, false⟩) (f64Fld off)

def f64StoreI32 (off v : Nat) : Stmt := .store (.int ⟨32, true⟩) (f64Fld off) (f64C32 v)
def f64StoreI32E (off : Nat) (e : Expr) : Stmt := .store (.int ⟨32, true⟩) (f64Fld off) e
def f64StoreI64E (off : Nat) (e : Expr) : Stmt := .store (.int ⟨64, true⟩) (f64Fld off) e
def f64StoreU64E (off : Nat) (e : Expr) : Stmt := .store (.int ⟨64, false⟩) (f64Fld off) e

def f64AdvP : Stmt := .set 3 (.field (.var 3) 1)
def f64Ret (v : Nat) : Stmt := .ret (some (f64C32 v))

def f64PtrLtP : Expr := .bin .lt none (.var 3) (.var 1)
def f64PtrGeP : Expr := .bin .ge none (.var 3) (.var 1)
def f64PtrNeP : Expr := .bin .ne none (.var 3) (.var 1)

def f64LoopCond : Expr :=
  .land (.land f64PtrLtP (f64ByteCmp .ge 48)) (f64ByteCmp .le 57)
def f64MinusCond : Expr :=
  .land f64PtrLtP (f64ByteCmp .eq 45)
def f64DotCond : Expr :=
  .land f64PtrLtP (f64ByteCmp .eq 46)
def f64ExpCond : Expr :=
  .land f64PtrLtP (.lor (f64ByteCmp .eq 101) (f64ByteCmp .eq 69))
def f64ExpSignCond : Expr :=
  .land f64PtrLtP (.lor (f64ByteCmp .eq 43) (f64ByteCmp .eq 45))
def f64BadDigitCond : Expr :=
  .lor (.lor f64PtrGeP (f64ByteCmp .lt 48)) (f64ByteCmp .gt 57)

def f64FirstDigitCond : Expr :=
  .land (f64ByteCmp .ge 49) (f64ByteCmp .le 57)

def f64IncI64Expr (off : Nat) : Expr :=
  .cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩)
    (.cast ⟨64, true⟩ (f64LoadI64 off))
    (.cast ⟨64, true⟩ (.cast ⟨64, true⟩ (f64C32 1))))

def f64IncI32Expr (off : Nat) : Expr :=
  .cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (f64LoadI32 off)) (f64C32 1))

def f64StoreDigit : Stmt :=
  .store (.int ⟨8, true⟩) f64DigAddr (.load (.int ⟨8, true⟩) (.var 3))

def f64CaptureDigit : Stmt :=
  .seq f64StoreDigit (.store (.int ⟨32, true⟩) (f64Fld 3024) (f64IncI32Expr 3024))

def f64SetSeen : Stmt :=
  .seq (f64StoreI32 3032 1) f64CaptureDigit

def f64NDigLt800 : Expr :=
  .bin .lt (some ⟨32, true⟩) (f64LoadI32 3024) (f64C32 800)

def f64SeenZeroCond : Expr :=
  .un .lnot ⟨32, true⟩ (f64LoadI32 3032)

def f64ByteNe48 : Expr :=
  .bin .ne (some ⟨32, true⟩) f64ByteP (f64C32 48)

def f64ByteEq48 : Expr :=
  .bin .eq (some ⟨32, true⟩) f64ByteP (f64C32 48)

def f64StickyIfNz : Stmt :=
  .ite f64ByteNe48 (f64StoreI32 3028 1) .skip

def f64IntDigitBody : Stmt :=
  .ite f64LoopCond
    (.seq (f64StoreI64E 3040 (f64IncI64Expr 3040))
      (.seq
        (.ite f64SeenZeroCond
          f64SetSeen
          (.ite f64NDigLt800
            f64CaptureDigit
            f64StickyIfNz))
        f64AdvP))
    .brk

def f64FracDigitBody : Stmt :=
  .ite f64LoopCond
    (.seq
      (.ite f64SeenZeroCond
        (.ite f64ByteEq48
          (f64StoreI64E 3048 (f64IncI64Expr 3048))
          f64SetSeen)
        (.ite f64NDigLt800
          f64CaptureDigit
          f64StickyIfNz))
      f64AdvP)
    .brk

def f64SAT : Nat := 9223372036854776808

def f64ExpDExpr : Expr :=
  .cast ⟨64, false⟩ (.cast ⟨32, false⟩
    (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.var 3))) (f64C32 48)))

def f64ExpLtSat : Expr :=
  .bin .lt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (f64LoadU64 3056)) (f64C64u f64SAT)

def f64ExpOver : Expr :=
  .bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (f64LoadU64 3056))
    (.bin .div (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩) (f64C64u f64SAT) (.cast ⟨64, false⟩ (.var 4)))
      (.cast ⟨64, false⟩ (f64C32u 10)))

def f64StoreSat : Stmt :=
  .store (.int ⟨64, false⟩) (f64Fld 3056) (.cast ⟨64, false⟩ (f64C64u f64SAT))

def f64StoreExpUpdate : Stmt :=
  .store (.int ⟨64, false⟩) (f64Fld 3056)
    (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (f64LoadU64 3056) (.cast ⟨64, false⟩ (f64C32u 10)))
      (.var 4))

def f64ExpDigitBody : Stmt :=
  .ite f64LoopCond
    (.seq (.set 4 f64ExpDExpr)
      (.seq
        (.ite f64ExpLtSat
          (.ite f64ExpOver f64StoreSat f64StoreExpUpdate)
          .skip)
        f64AdvP))
    .brk

theorem decide_and_eq (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem isDigit_eq_byte (c : UInt8) :
    (decide (48 ≤ IntTy.i32.toInt (byteI32 c)) &&
      decide (IntTy.i32.toInt (byteI32 c) ≤ 57)) = isDigit c := by
  have h := byteI32_range_iff c 48 57 (by decide) (by decide)
  rw [decide_and_eq]
  exact decide_eq_decide.mpr h

theorem evLoopCondAt {lc : Locals} {m : Mem} {pb blk : Nat} {blkBlock : Block}
    {off : Nat} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb blk))
    (hm : m pb = some blkBlock) (hoff : off < blkBlock.length) (hoffend : off < blk)
    (hc : blkBlock[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal (isDigit c)) := by
  have hlt : EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal true) := by
    have := evPtrLt (s := ⟨lc, m, false⟩) (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3)
      (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1)
    simpa [f64PtrLtP, hoffend] using this
  have hge := evByteGe (lc := lc) (m := m) (pb := pb) (off := off) (k := 48)
    (blk := blkBlock) (c := c) h3 hm hoff hc (by decide)
  have hle := evByteLe (lc := lc) (m := m) (pb := pb) (off := off) (k := 57)
    (blk := blkBlock) (c := c) h3 hm hoff hc (by decide)
  have hdig : isDigit c =
      (decide (IntTy.i32.toInt (byteI32 c) ≥ (48 : Int)) &&
       decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) := by
    rw [isDigit_eq_byte]
  rw [hdig]
  by_cases hg : IntTy.i32.toInt (byteI32 c) ≥ (48 : Int)
  · by_cases hl : IntTy.i32.toInt (byteI32 c) ≤ (57 : Int)
    · have hgT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ge 48) (boolVal true) := by
        simpa [hg] using hge
      have hleT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .le 57) (boolVal true) := by
        simpa [hl] using hle
      have hinner : EvE Gen.prog ⟨lc, m, false⟩
          (.land f64PtrLtP (f64ByteCmp .ge 48)) (boolVal true) :=
        EvE.land_true hlt (truthy_boolVal true) hgT (truthy_boolVal true)
      have houter := EvE.land_true hinner (truthy_boolVal true) hleT (truthy_boolVal true)
      simpa [f64LoopCond, hg, hl] using houter
    · have hgT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ge 48) (boolVal true) := by
        simpa [hg] using hge
      have hleF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .le 57) (boolVal false) := by
        simpa [hl] using hle
      have hinner : EvE Gen.prog ⟨lc, m, false⟩
          (.land f64PtrLtP (f64ByteCmp .ge 48)) (boolVal true) :=
        EvE.land_true hlt (truthy_boolVal true) hgT (truthy_boolVal true)
      have houter := EvE.land_true hinner (truthy_boolVal true) hleF (truthy_boolVal false)
      simpa [f64LoopCond, hg, hl] using houter
  · have hgF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ge 48) (boolVal false) := by
      simpa [hg] using hge
    have hinner : EvE Gen.prog ⟨lc, m, false⟩
        (.land f64PtrLtP (f64ByteCmp .ge 48)) (boolVal false) :=
      EvE.land_true hlt (truthy_boolVal true) hgF (truthy_boolVal false)
    have houter : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal false) :=
      EvE.land_false (b := f64ByteCmp .le 57) hinner (truthy_boolVal false)
    simpa [f64LoopCond, hg] using houter

theorem evLoopCondEnd {lc : Locals} {m : Mem} {pb e : Nat}
    (h3 : lc 3 = some (.ptr pb e)) (h1 : lc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal false) := by
  have hlt : EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal false) := by
    have := evPtrLt (s := ⟨lc, m, false⟩) (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3)
      (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1)
    simpa [f64PtrLtP] using this
  have hinner : EvE Gen.prog ⟨lc, m, false⟩
      (.land f64PtrLtP (f64ByteCmp .ge 48)) (boolVal false) :=
    EvE.land_false (b := f64ByteCmp .ge 48) hlt (truthy_boolVal false)
  exact EvE.land_false (b := f64ByteCmp .le 57) hinner (truthy_boolVal false)

theorem evalAddI32N (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hab : a + b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a + b)) := by
  have hai := toInt_i32_lit a ha
  have hbi := toInt_i32_lit b hb
  have hz : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  have hrange : IntTy.inRange ⟨32, true⟩ ((a : Int) + (b : Int)) = true := by
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus
    simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true]
  simp only [Res.bind_eq, Res.bind_ok]
  rw [hai, hbi]
  simp only [arith, IntTy.i32, IntTy.wrap, IntTy.modulus, Int.reducePow]
  simp only [hrange, if_true]
  rw [hz, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (by omega)]

theorem evalAddI64N (a b : Nat) (ha : a < 9223372036854775808)
    (hb : b < 9223372036854775808) (hab : a + b < 9223372036854775808) :
    evalBin .add (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 b)
      = .ok (.int IntTy.i64 (a + b)) := by
  have hai : IntTy.i64.toInt a = (a : Int) := by
    simp [IntTy.toInt, IntTy.i64, IntTy.modulus]; omega
  have hbi : IntTy.i64.toInt b = (b : Int) := by
    simp [IntTy.toInt, IntTy.i64, IntTy.modulus]; omega
  have hz : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  have hrange : IntTy.inRange ⟨64, true⟩ ((a : Int) + (b : Int)) = true := by
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus
    simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true]
  simp only [Res.bind_eq, Res.bind_ok]
  rw [hai, hbi]
  simp only [arith, IntTy.i64, IntTy.wrap, IntTy.modulus, Int.reducePow]
  simp only [hrange, if_true]
  rw [hz, ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_eq_of_lt (by omega)]

theorem evalCast_i64_i64_small (v : Nat) (hv : v < 9223372036854775808) :
    evalCast IntTy.i64 (.int IntTy.i64 v) = .ok (.int IntTy.i64 v) := by
  have hti : IntTy.toInt IntTy.i64 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i64, IntTy.modulus]
    rw [show (2 ^ (64 - 1) : Nat) = 9223372036854775808 by decide]
    have h : ¬ (True ∧ v ≥ 9223372036854775808) := by omega
    simp [h]
  have hev : evalCast IntTy.i64 (.int IntTy.i64 v) =
      .ok (.int IntTy.i64 (IntTy.wrap IntTy.i64 (IntTy.toInt IntTy.i64 v))) := by
    simp [evalCast, IntTy.i64]
  rw [hev, hti]
  simp only [IntTy.wrap, IntTy.i64, IntTy.modulus]
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 by decide]
  change Res.ok (Val.int IntTy.i64 ((v : Int) % (18446744073709551616 : Int)).toNat) =
    Res.ok (Val.int IntTy.i64 v)
  have hmod : ((v : Int) % (18446744073709551616 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  rw [hmod]

theorem evalCast_i64_i32_lit (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i64 (.int IntTy.i32 v) = .ok (.int IntTy.i64 v) := by
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ (32 - 1) : Nat) = 2147483648 by decide]
    have h : ¬ (True ∧ v ≥ 2147483648) := by omega
    simp [h]
  have hev : evalCast IntTy.i64 (.int IntTy.i32 v) =
      .ok (.int IntTy.i64 (IntTy.wrap IntTy.i64 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev, hti]
  simp only [IntTy.wrap, IntTy.i64, IntTy.modulus]
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 by decide]
  change Res.ok (Val.int IntTy.i64 ((v : Int) % (18446744073709551616 : Int)).toNat) =
    Res.ok (Val.int IntTy.i64 v)
  have hmod : ((v : Int) % (18446744073709551616 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  rw [hmod]

theorem evalCast_i32_i32_small (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 v) = .ok (.int IntTy.i32 v) :=
  evalCast_i32_i32_lt v hv

theorem evLnotI32ZeroOne (loc : Locals) (m : Mem) (e : Expr) (v : Nat)
    (hv : v = 0 ∨ v = 1)
    (h : EvE Gen.prog ⟨loc, m, false⟩ e (.int IntTy.i32 v)) :
    EvE Gen.prog ⟨loc, m, false⟩ (.un .lnot IntTy.i32 e)
      (boolVal (decide (v = 0))) := by
  rcases hv with rfl | rfl
  · have hres : EvE Gen.prog ⟨loc, m, false⟩ (.un .lnot IntTy.i32 e) (boolVal true) :=
      EvE.un (op := .lnot) (t := IntTy.i32) h (by
        simp [evalUn, truthy, boolVal])
    simpa using hres
  · have hres : EvE Gen.prog ⟨loc, m, false⟩ (.un .lnot IntTy.i32 e) (boolVal false) :=
      EvE.un (op := .lnot) (t := IntTy.i32) h (by
        simp [evalUn, truthy, boolVal])
    simpa using hres

theorem evSeenZeroCond {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hs : S.seen = 0 ∨ S.seen = 1) :
    EvE Gen.prog ⟨lc, m, false⟩ f64SeenZeroCond (boolVal (decide (S.seen = 0))) := by
  have hld := evLoadScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
    (f := .seen) h2 hm hAt rfl
  have hld' : EvE Gen.prog ⟨lc, m, false⟩ (f64LoadI32 3032)
      (.int IntTy.i32 S.seen) := by
    simpa [f64LoadI32, f64Fld, F64Field.off, F64Sc.get, IntTy.i32] using hld
  have h := evLnotI32ZeroOne lc m (f64LoadI32 3032) S.seen hs hld'
  simpa [f64SeenZeroCond, IntTy.i32] using h

theorem evNDigLt800 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hnd32 : S.ndig < 4294967296)
    (hndsign : IntTy.i32.toInt S.ndig = (S.ndig : Int)) :
    EvE Gen.prog ⟨lc, m, false⟩ f64NDigLt800
      (boolVal (decide (S.ndig < 800))) := by
  have hld := evLoadScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
    (f := .ndig) h2 hm hAt rfl
  have hld' : EvE Gen.prog ⟨lc, m, false⟩ (f64LoadI32 3024)
      (.int IntTy.i32 S.ndig) := by
    simpa [f64LoadI32, f64Fld, F64Field.off, F64Sc.get, IntTy.i32] using hld
  have hc : EvE Gen.prog ⟨lc, m, false⟩ (f64C32 800) (.int IntTy.i32 800) := EvE.const _
  have h := EvE.bin (op := .lt) (t := some IntTy.i32) hld' hc
    (evalBin_lt_i32_toInt S.ndig 800 hnd32 (by decide))
  have hlit : IntTy.i32.toInt 800 = (800 : Int) := toInt_i32_lit 800 (by decide)
  have hcast : decide (S.ndig < 800) = decide ((S.ndig : Int) < (800 : Int)) :=
    decide_eq_decide.mpr (by omega)
  have h' := h
  rw [hndsign, hlit] at h'
  simpa [f64NDigLt800, IntTy.i32, hcast] using h'

theorem evByteEqNat {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (k : Nat) (hk : k < 128) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq k)
      (boolVal (decide (c.toNat = k))) := by
  have h := evByteCmp (lc := lc) (m := m) (pb := pb) (off := off) (k := k)
    (blk := blk) (c := c) h3 hm ho hc (by omega)
  by_cases hck : c.toNat = k
  · have ht : IntTy.i32.toInt (byteI32 c) = (k : Int) :=
      (byteI32_eq_iff c k hk).mpr hck
    simpa [hck, ht] using h
  · have ht : IntTy.i32.toInt (byteI32 c) ≠ (k : Int) :=
      fun h0 => hck ((byteI32_eq_iff c k hk).mp h0)
    simpa [hck, ht] using h

theorem evByteNeNat {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (k : Nat) (hk : k < 128) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .ne k)
      (boolVal (decide (c.toNat ≠ k))) := by
  have h := evByteNe (lc := lc) (m := m) (pb := pb) (off := off) (k := k)
    (blk := blk) (c := c) h3 hm ho hc (by omega)
  by_cases hck : c.toNat = k
  · have ht : IntTy.i32.toInt (byteI32 c) = (k : Int) :=
      (byteI32_eq_iff c k hk).mpr hck
    simpa [hck, ht] using h
  · have ht : IntTy.i32.toInt (byteI32 c) ≠ (k : Int) :=
      fun h0 => hck ((byteI32_eq_iff c k hk).mp h0)
    simpa [hck, ht] using h

theorem evIncI64Field {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 8)
    (hv : F64Sc.get S f < 9223372036854775807) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64IncI64Expr f.off)
      (.int IntTy.i64 (F64Sc.get S f + 1)) := by
  have hld := evLoadScratchI64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := f) h2 hm hAt hf
  have hv' : F64Sc.get S f < 9223372036854775808 := by omega
  have hconst : EvE Gen.prog ⟨lc, m, false⟩ (f64C32 1) (.int IntTy.i32 1) := EvE.const _
  have hc1 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, true⟩ (f64C32 1)) (.int IntTy.i64 1) :=
    EvE.cast hconst (evalCast_i64_i32_lit 1 (by decide))
  have hc2 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, true⟩ (.cast ⟨64, true⟩ (f64C32 1))) (.int IntTy.i64 1) :=
    EvE.cast hc1 (evalCast_i64_i64_small 1 (by decide))
  have hcl : EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, true⟩ (f64LoadI64 f.off)) (.int IntTy.i64 (F64Sc.get S f)) :=
    EvE.cast hld (evalCast_i64_i64_small _ hv')
  have hsum : F64Sc.get S f + 1 < 9223372036854775808 := by omega
  have hadd := EvE.bin hcl hc2 (evalAddI64N (F64Sc.get S f) 1
    hv' (by decide) hsum)
  have hout := EvE.cast hadd (evalCast_i64_i64_small (F64Sc.get S f + 1) hsum)
  simpa [f64IncI64Expr, f64LoadI64, f64Fld, f64C32, IntTy.i64, IntTy.i32] using hout

theorem evIncI32Ndig {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hnd32 : S.ndig < 2147483647) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64IncI32Expr 3024)
      (.int IntTy.i32 (S.ndig + 1)) := by
  have hld := evLoadScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .ndig) h2 hm hAt rfl
  have hld' : EvE Gen.prog ⟨lc, m, false⟩ (f64LoadI32 3024)
      (.int IntTy.i32 S.ndig) := by
    simpa [f64LoadI32, f64Fld, F64Field.off, F64Sc.get, IntTy.i32] using hld
  have hcl : EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨32, true⟩ (f64LoadI32 3024)) (.int IntTy.i32 S.ndig) :=
    EvE.cast hld' (evalCast_i32_i32_small S.ndig (by omega))
  have hc : EvE Gen.prog ⟨lc, m, false⟩ (f64C32 1) (.int IntTy.i32 1) := EvE.const _
  have hsum : S.ndig + 1 < 2147483648 := by omega
  have hadd := EvE.bin hcl hc (evalAddI32N S.ndig 1 (by omega) (by decide) hsum)
  have hout := EvE.cast hadd (evalCast_i32_i32_small (S.ndig + 1) hsum)
  simpa [f64IncI32Expr, f64LoadI32, f64Fld, f64C32, IntTy.i32] using hout

theorem captureExs {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {pb : Nat} {pblk : Block} {S : F64Sc} {off : Nat} {c : UInt8}
    (h2 : lc 2 = some (.ptr sp 0)) (h3 : lc 3 = some (.ptr pb off))
    (hm : m sp = some blk) (hpb : m pb = some pblk)
    (hAt : F64ScratchAt blk S) (heq : S.digs.length = S.ndig)
    (hnd : S.ndig < 800) (hboff : off < pblk.length)
    (hc : pblk[off]? = some c) :
    ∃ blk', ExS Gen.prog ⟨lc, m, false⟩ f64CaptureDigit .normal
        ⟨lc, m.upd sp blk', false⟩ ∧
      F64ScratchAt blk' (F64Sc.pushDigit S c) := by
  let blkA : Block := splice blk S.ndig (encodeLE 1 c.toNat)
  have hAtA : F64ScratchAt blkA S := F64ScratchAt.storeAtEnd hAt heq hnd
  have hstoreDigit : ExS Gen.prog ⟨lc, m, false⟩ f64StoreDigit .normal
      ⟨lc, m.upd sp blkA, false⟩ := by
    have hnd32 : S.ndig < 4294967296 := by omega
    have hndsign : IntTy.i32.toInt S.ndig = (S.ndig : Int) :=
      toInt_i32_lit S.ndig (by omega)
    have hlenBlk : blk.length = 3064 := by simpa [F64ScratchSize] using hAt.hlen
    have hndlen : S.ndig + 1 ≤ blk.length := by omega
    have h := exsStoreDigit (lc := lc) (m := m) (sp := sp) (blk := blk)
      (pb := pb) (pblk := pblk) (S := S) (pboff := off) (ndig := S.ndig) (c := c)
      h2 h3 hm hpb hAt rfl hnd32 hndsign hndlen hboff hc
    simpa [f64StoreDigit, blkA, IntTy.i8] using h
  let blkB : Block := splice blkA 3024 (encodeLE 4 (S.ndig + 1))
  have hmA : (m.upd sp blkA) sp = some blkA := by simp
  have hlenA' : blkA.length = 3064 := by simpa [F64ScratchSize] using hAtA.hlen
  have hstoreN : ExS Gen.prog ⟨lc, m.upd sp blkA, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3024) (f64IncI32Expr 3024)) .normal
      ⟨lc, (m.upd sp blkA).upd sp blkB, false⟩ := by
    have hbound : 3024 + 4 ≤ blkA.length := by omega
    have hval : EvE Gen.prog ⟨lc, m.upd sp blkA, false⟩ (f64IncI32Expr 3024)
        (.int IntTy.i32 (S.ndig + 1)) :=
      evIncI32Ndig (lc := lc) (m := m.upd sp blkA) (sp := sp) (blk := blkA)
        (S := S) h2 hmA hAtA (by omega)
    have h := exsStoreScratchI32 (lc := lc) (m := m.upd sp blkA) (sp := sp)
      (blk := blkA) (off := 3024) (v := S.ndig + 1)
      (e := f64IncI32Expr 3024) h2 hmA hbound hval
    simpa [blkB, f64StoreI32E, f64Fld, IntTy.i32] using h
  have hseq : ExS Gen.prog ⟨lc, m, false⟩ f64CaptureDigit .normal
      ⟨lc, m.upd sp blkB, false⟩ := by
    simpa [f64CaptureDigit, f64StoreDigit] using ExS.seq hstoreDigit hstoreN
  have hcap := F64ScratchAt.captureDigit (c := c) hAt heq hnd
  refine ⟨blkB, ?_, ?_⟩
  · simpa [blkA, blkB] using hseq
  · simpa [blkA, blkB] using hcap

def F64Sc.stepInt (S : F64Sc) (c : UInt8) : F64Sc :=
  let S1 : F64Sc := S.setField .intCount (S.intCount + 1)
  if S1.seen = 0 then
    F64Sc.pushDigit (S1.setField .seen 1) c
  else if S1.ndig < 800 then
    F64Sc.pushDigit S1 c
  else if c.toNat ≠ 48 then
    S1.setField .sticky 1
  else S1

def F64Sc.stepFrac (S : F64Sc) (c : UInt8) : F64Sc :=
  if S.seen = 0 then
    if c.toNat = 48 then
      S.setField .leadZeros (S.leadZeros + 1)
    else
      F64Sc.pushDigit (S.setField .seen 1) c
  else if S.ndig < 800 then
    F64Sc.pushDigit S c
  else if c.toNat ≠ 48 then
    S.setField .sticky 1
  else S

theorem evAdvP {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (hle : off + 1 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 3) 1) (.ptr pb (off + 1)) := by
  refine EvE.field (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (base := .var 3) (pb := .ptr pb off) (r := .ptr pb (off + 1)) (off := 1)
    (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3) ?_
  simp [ptrAddN, hm, hle]

theorem exsAdvP {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (hle : off + 1 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ f64AdvP .normal
      ⟨lc.upd 3 (.ptr pb (off + 1)), m, false⟩ := by
  have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3)
    (evAdvP (m := m) h3 hm hle)
  simpa [f64AdvP] using h

theorem exsSetField32Const {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {f : F64Field} {v : Nat}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 4) (hv : v < 256 ^ f.width) :
    ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int ⟨32, true⟩) (f64Fld f.off) (f64C32 v)) .normal
        ⟨lc, m.upd sp (splice blk f.off (encodeLE f.width v)), false⟩ ∧
      F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hbound : f.off + 4 ≤ blk.length := by
    have := (hAt.hfields f).1; omega
  have hv' : v < 4294967296 := by simpa [hf] using hv
  have hst := exsStoreScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (off := f.off) (v := v) (e := f64C32 v) h2 hm hbound (EvE.const _)
  constructor
  · simpa [f64Fld, f64C32, IntTy.i32, hf] using hst
  · have hsf := F64ScratchAt.setField (blk := blk) (S := S) (f := f) (v := v) hAt hv
    simpa [hf] using hsf

theorem exsSetField64Const {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {f : F64Field} {v : Nat} {e : Expr}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 8) (hv : v < 256 ^ f.width)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int ⟨64, true⟩) (f64Fld f.off) e) .normal
        ⟨lc, m.upd sp (splice blk f.off (encodeLE f.width v)), false⟩ ∧
      F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (hAt.hfields f).1; omega
  have hv' : v < 18446744073709551616 := by simpa [hf] using hv
  have hst := exsStoreScratchI64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (off := f.off) (v := v) (e := e) h2 hm hbound he
  constructor
  · simpa [f64Fld, IntTy.i64, hf] using hst
  · have hsf := F64ScratchAt.setField (blk := blk) (S := S) (f := f) (v := v) hAt hv
    simpa [hf] using hsf

theorem exsSetField64Expr {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {f : F64Field} {v : Nat} {e : Expr}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 8) (hv : v < 256 ^ f.width)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int ⟨64, true⟩) (f64Fld f.off) e) .normal
        ⟨lc, m.upd sp (splice blk f.off (encodeLE f.width v)), false⟩ ∧
      F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (hAt.hfields f).1; omega
  have hv' : v < 18446744073709551616 := by simpa [hf] using hv
  have hst := exsStoreScratchI64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (off := f.off) (v := v) (e := e) h2 hm hbound he
  constructor
  · simpa [f64Fld, IntTy.i64, hf] using hst
  · have hsf := F64ScratchAt.setField (blk := blk) (S := S) (f := f) (v := v) hAt hv
    simpa [hf] using hsf

theorem exsSetField32Expr {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {f : F64Field} {v : Nat} {e : Expr}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 4) (hv : v < 256 ^ f.width)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int ⟨32, true⟩) (f64Fld f.off) e) .normal
        ⟨lc, m.upd sp (splice blk f.off (encodeLE f.width v)), false⟩ ∧
      F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hbound : f.off + 4 ≤ blk.length := by
    have := (hAt.hfields f).1; omega
  have hv' : v < 4294967296 := by simpa [hf] using hv
  have hst := exsStoreScratchI32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (off := f.off) (v := v) (e := e) h2 hm hbound he
  constructor
  · simpa [f64Fld, IntTy.i32, hf] using hst
  · have hsf := F64ScratchAt.setField (blk := blk) (S := S) (f := f) (v := v) hAt hv
    simpa [hf] using hsf

theorem exsSetFieldU64Expr {lc : Locals} {m : Mem} {sp : Nat} {blk : Block}
    {S : F64Sc} {f : F64Field} {v : Nat} {e : Expr}
    (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hf : f.width = 8) (hv : v < 256 ^ f.width)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int ⟨64, false⟩) (f64Fld f.off) e) .normal
        ⟨lc, m.upd sp (splice blk f.off (encodeLE f.width v)), false⟩ ∧
      F64ScratchAt (splice blk f.off (encodeLE f.width v)) (S.setField f v) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (hAt.hfields f).1; omega
  have hv' : v < 18446744073709551616 := by simpa [hf] using hv
  have hst := exsStoreScratchU64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (off := f.off) (v := v) (e := e) h2 hm hbound he
  constructor
  · simpa [f64Fld, IntTy.u64, hf] using hst
  · have hsf := F64ScratchAt.setField (blk := blk) (S := S) (f := f) (v := v) hAt hv
    simpa [hf] using hsf

def F64Sc.stepExp (S : F64Sc) (c : UInt8) : F64Sc :=
  let d : Nat := c.toNat - 48
  if S.expMag < f64SAT then
    if S.expMag > (f64SAT - d) / 10 then
      S.setField .expMag f64SAT
    else
      S.setField .expMag (S.expMag * 10 + d)
  else S

def foldStep (step : F64Sc → UInt8 → F64Sc) (S : F64Sc) : Bytes → F64Sc
  | [] => S
  | c :: cs => foldStep step (step S c) cs

def F64Sc.DigWf (S : F64Sc) : Prop :=
  S.digs.length = S.ndig ∧ S.ndig ≤ 800 ∧ S.seen < 2 ∧ S.sticky < 2 ∧
    (S.seen = 0 → S.ndig = 0)

def F64MemOnly (m0 m : Mem) (sp : Nat) : Prop :=
  ∀ x, x ≠ sp → m x = m0 x

theorem F64Sc.DigWf.setIntCount {S : F64Sc} (h : S.DigWf) (v : Nat) :
    (S.setField .intCount v).DigWf := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [F64Sc.setField, F64Sc.DigWf], ?_, ?_, ?_, ?_⟩
  · simpa [F64Sc.setField] using h2
  · simpa [F64Sc.setField] using h3
  · simpa [F64Sc.setField] using h4
  · simpa [F64Sc.setField] using h5

theorem F64Sc.DigWf.setLeadZeros {S : F64Sc} (h : S.DigWf) (v : Nat) :
    (S.setField .leadZeros v).DigWf := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [F64Sc.setField, F64Sc.DigWf], ?_, ?_, ?_, ?_⟩
  · simpa [F64Sc.setField] using h2
  · simpa [F64Sc.setField] using h3
  · simpa [F64Sc.setField] using h4
  · simpa [F64Sc.setField] using h5

theorem F64Sc.DigWf.setSeen1 {S : F64Sc} (h : S.DigWf) :
    (S.setField .seen 1).DigWf := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [F64Sc.setField, F64Sc.DigWf], ?_, ?_, ?_, ?_⟩
  · simpa [F64Sc.setField] using h2
  · simp [F64Sc.setField]
  · simpa [F64Sc.setField] using h4
  · simp [F64Sc.setField]

theorem F64Sc.DigWf.setSticky1 {S : F64Sc} (h : S.DigWf) :
    (S.setField .sticky 1).DigWf := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simpa [F64Sc.setField, F64Sc.DigWf], ?_, ?_, ?_, ?_⟩
  · simpa [F64Sc.setField] using h2
  · simpa [F64Sc.setField] using h3
  · simp [F64Sc.setField]
  · simpa [F64Sc.setField] using h5

theorem F64Sc.DigWf.pushDigit {S : F64Sc} (h : S.DigWf) (hseen : S.seen = 1)
    (hnd : S.ndig < 800) (c : UInt8) :
    (F64Sc.pushDigit S c).DigWf := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by simp [F64Sc.pushDigit, h1], by simp [F64Sc.pushDigit]; omega,
    by simp [F64Sc.pushDigit, h3], by simp [F64Sc.pushDigit, h4], ?_⟩
  simp [F64Sc.pushDigit, hseen]

theorem F64Sc.DigWf.stepInt {S : F64Sc} (h : S.DigWf) (c : UInt8) :
    (F64Sc.stepInt S c).DigWf := by
  unfold F64Sc.stepInt
  let S1 : F64Sc := S.setField .intCount (S.intCount + 1)
  have h1 : S1.DigWf := by simpa [S1] using h.setIntCount (S.intCount + 1)
  by_cases hs : S1.seen = 0
  · rw [if_pos hs]
    have hnd0 : S1.ndig < 800 := by
      have := h1.2.2.2.2 hs; omega
    exact (h1.setSeen1).pushDigit (by simp [F64Sc.setField]) hnd0 c
  · rw [if_neg hs]
    have hseen1 : S1.seen = 1 := by
      have : S1.seen < 2 := h1.2.2.1
      omega
    by_cases hn : S1.ndig < 800
    · rw [if_pos hn]
      exact h1.pushDigit hseen1 hn c
    · rw [if_neg hn]
      by_cases hc : c.toNat ≠ 48
      · rw [if_pos hc]
        exact h1.setSticky1
      · rw [if_neg hc]
        exact h1

theorem F64Sc.DigWf.stepFrac {S : F64Sc} (h : S.DigWf) (c : UInt8) :
    (F64Sc.stepFrac S c).DigWf := by
  unfold F64Sc.stepFrac
  by_cases hs : S.seen = 0
  · rw [if_pos hs]
    by_cases hc : c.toNat = 48
    · rw [if_pos hc]
      exact h.setLeadZeros _
    · rw [if_neg hc]
      have hnd0 : S.ndig < 800 := by
        have := h.2.2.2.2 hs; omega
      exact (h.setSeen1).pushDigit (by simp [F64Sc.setField]) hnd0 c
  · rw [if_neg hs]
    have hseen1 : S.seen = 1 := by
      have : S.seen < 2 := h.2.2.1
      omega
    by_cases hn : S.ndig < 800
    · rw [if_pos hn]
      exact h.pushDigit hseen1 hn c
    · rw [if_neg hn]
      by_cases hc : c.toNat ≠ 48
      · rw [if_pos hc]
        exact h.setSticky1
      · rw [if_neg hc]
        exact h

theorem Mem.upd_of_same {m : Mem} {b : Nat} {blk : Block} (hm : m b = some blk) :
    m.upd b blk = m := by
  funext x
  by_cases hx : x = b
  · subst hx; simp [Mem.upd, hm]
  · simp [Mem.upd, hx]

theorem F64MemOnly.refl (m : Mem) (sp : Nat) : F64MemOnly m m sp := fun _ _ => rfl

theorem F64MemOnly.upd {m0 m : Mem} {sp : Nat} (h : F64MemOnly m0 m sp) (blk : Block) :
    F64MemOnly m0 (m.upd sp blk) sp := by
  intro x hx
  simpa [Mem.upd, hx] using h x hx

theorem f64_loop0_eq : Gen.tg3json__f64_scan_loop0 = .loop f64IntDigitBody .skip := by
  simp [Gen.tg3json__f64_scan_loop0, f64IntDigitBody, f64LoopCond, f64SeenZeroCond,
    f64SetSeen, f64CaptureDigit, f64StoreDigit, f64AdvP, f64IncI64Expr, f64IncI32Expr,
    f64LoadI64, f64LoadI32, f64Fld, f64C32, f64DigAddr, f64StoreI64E, f64StoreI32,
    f64StoreI32E, f64NDigLt800, f64StickyIfNz, f64ByteNe48, f64ByteP,
    f64PtrLtP, f64ByteCmp, IntTy.i32]

theorem f64_loop1_eq : Gen.tg3json__f64_scan_loop1 = .loop f64FracDigitBody .skip := by
  simp [Gen.tg3json__f64_scan_loop1, f64FracDigitBody, f64LoopCond, f64SeenZeroCond,
    f64ByteEq48, f64SetSeen, f64CaptureDigit, f64StoreDigit, f64AdvP, f64IncI64Expr,
    f64IncI32Expr, f64LoadI64, f64LoadI32, f64Fld, f64C32, f64DigAddr, f64StoreI64E,
    f64StickyIfNz, f64ByteNe48, f64ByteP, f64PtrLtP, f64ByteCmp, f64NDigLt800,
    f64StoreI32, f64StoreI32E, IntTy.i32]

theorem f64_loop2_eq : Gen.tg3json__f64_scan_loop2 = .loop f64ExpDigitBody .skip := by
  simp [Gen.tg3json__f64_scan_loop2, f64ExpDigitBody, f64LoopCond, f64ExpDExpr,
    f64ExpLtSat, f64ExpOver, f64StoreSat, f64StoreExpUpdate, f64AdvP, f64SAT,
    f64LoadU64, f64Fld, f64C32, f64C32u, f64C64u, f64StoreU64E, f64PtrLtP,
    f64ByteCmp, f64ByteP, IntTy.i32]
/-! ## Abstract scan state contract -/

def leadingZerosBytes : Bytes → Nat
  | [] => 0
  | b :: bs => if b = 0x30 then 1 + leadingZerosBytes bs else 0

def _root_.GlTF.Json.NumberLexeme.leadZerosOf (n : NumberLexeme) : Nat :=
  if n.intDigits = [0x30] then 1 + leadingZerosBytes (n.fracDigits.getD []) else 0

def _root_.GlTF.Json.NumberLexeme.expSignWord (n : NumberLexeme) : Nat :=
  if n.expSign = some false then 4294967295 else 1

/-- The scan's fields represent the unique parsed lexeme. --/
def ScanOf (S : F64Sc) (n : NumberLexeme) : Prop :=
  S.neg = (if n.neg then 1 else 0) ∧
  S.intCount = n.intDigits.length ∧
  S.leadZeros = n.leadZerosOf ∧
  S.digs = n.keptDigits ∧
  S.ndig = n.keptDigits.length ∧
  S.sticky = (if n.hasSticky then 1 else 0) ∧
  S.seen = (if n.mantissa = 0 then 0 else 1) ∧
  S.expSign = n.expSignWord ∧
  S.expMag = min (digitsToNat (n.expDigits.getD [])) f64SAT ∧
  S.numLen = 0 ∧ S.denLen = 0 ∧ S.tmpLen = 0

def f64DecExpRaw (S : F64Sc) : Int :=
  (S.intCount : Int) - 1 - (S.leadZeros : Int) +
    (if S.expSign = 4294967295 then -(S.expMag : Int) else (S.expMag : Int))

def f64DecExp (S : F64Sc) : Int :=
  let x := f64DecExpRaw S
  if x > 1000 then 1000 else if x < -1000 then -1000 else x

theorem f64DecExp_eq_raw_of_gate (S : F64Sc)
    (hlo : -1000 ≤ f64DecExpRaw S) (hhi : f64DecExpRaw S ≤ 1000) :
    f64DecExp S = f64DecExpRaw S := by
  simp [f64DecExp, hlo, hhi]
  split <;> omega

theorem f64DecExp_bounds (S : F64Sc) :
    -1000 ≤ f64DecExp S ∧ f64DecExp S ≤ 1000 := by
  simp only [f64DecExp]
  split
  · omega
  · split <;> omega

theorem NumberLexeme.sigDigits_take_length_le (n : NumberLexeme) :
    (n.sigDigits.take 800).length ≤ 800 := by
  rw [List.length_take]; omega

theorem digitVal_eq_zero_iff {b : UInt8} (hb : isDigit b = true) :
    digitVal b = 0 ↔ b = 0x30 := by
  have hb' : 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := isDigit_spec hb
  simp only [digitVal]
  constructor
  · intro h
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat]
    omega
  · intro h
    subst h
    simp [digitVal]

theorem digitsToNat_eq_zero_iff {bs : Bytes}
    (hd : ∀ b ∈ bs, isDigit b = true) :
    digitsToNat bs = 0 ↔ ∀ b ∈ bs, b = 0x30 := by
  induction bs with
  | nil => simp [digitsToNat]
  | cons b rest ih =>
    have hb : isDigit b = true := hd b (by simp)
    have hrest := ih (fun x hx => hd x (by simp [hx]))
    simp only [digitsToNat]
    constructor
    · intro h
      have hmul : digitVal b * 10 ^ rest.length = 0 :=
        Nat.eq_zero_of_add_eq_zero_right h
      have hrem : digitsToNat rest = 0 :=
        Nat.eq_zero_of_add_eq_zero_left h
      have hpow : (10 ^ rest.length : Nat) ≠ 0 :=
        Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10))
      have hdv : digitVal b = 0 := by
        rcases Nat.mul_eq_zero.mp hmul with h0 | h0
        · exact h0
        · exact absurd h0 hpow
      have hb0 : b = 0x30 := (digitVal_eq_zero_iff hb).mp hdv
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb0
      · exact (hrest.mp hrem) x hx
    · intro hall
      have hb0 : b = 0x30 := hall b (by simp)
      have hdv : digitVal b = 0 := (digitVal_eq_zero_iff hb).mpr hb0
      have hrem : digitsToNat rest = 0 :=
        hrest.mpr (fun x hx => hall x (by simp [hx]))
      simp [hdv, hrem]

theorem stripLeadingZeros_nil_iff (bs : Bytes) :
    stripLeadingZeros bs = [] ↔ ∀ b ∈ bs, b = 0x30 := by
  induction bs with
  | nil => simp [stripLeadingZeros]
  | cons b rest ih =>
    unfold stripLeadingZeros
    by_cases hb : b = 0x30
    · simp only [if_pos hb]
      have hiff := ih
      constructor
      · intro hl x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hiff.mp hl x hx
      · intro hall
        apply hiff.mpr
        intro x hx
        exact hall x (by simp [hx])
    · simp only [if_neg hb]
      constructor
      · intro h; cases h
      · intro hall
        exact absurd (hall b (by simp)) hb

theorem NumberLexeme.allDigits_isDigit {n : NumberLexeme} (hwf : n.WellFormed) :
    ∀ b ∈ n.allDigits, isDigit b = true := by
  obtain ⟨-, hint, -, hfrac, -⟩ := hwf
  intro b hb
  simp only [NumberLexeme.allDigits, List.mem_append] at hb
  rcases hb with hb | hb
  · exact (List.all_eq_true.mp hint) b hb
  · cases hf : n.fracDigits with
    | none => simp [hf] at hb
    | some f =>
      have hfmem : b ∈ f := by simpa [hf] using hb
      have := hfrac f (by simp [hf])
      exact (List.all_eq_true.mp this.2) b hfmem

theorem NumberLexeme.sigDigits_nil_iff_mantissa_zero {n : NumberLexeme}
    (hwf : n.WellFormed) :
    n.sigDigits = [] ↔ n.mantissa = 0 := by
  have hd := NumberLexeme.allDigits_isDigit hwf
  unfold NumberLexeme.sigDigits NumberLexeme.mantissa
  rw [stripLeadingZeros_nil_iff, digitsToNat_eq_zero_iff hd]

theorem ScanOf.e10_bounds {S : F64Sc} {n : NumberLexeme} (h : ScanOf S n)
    (hwf : n.WellFormed) (hseen : S.seen = 1)
    (hgate : -350 ≤ f64DecExp S ∧ f64DecExp S ≤ 309) :
    -1149 ≤ f64DecExp S - ((S.ndig : Int) - 1) ∧
      f64DecExp S - ((S.ndig : Int) - 1) ≤ 309 := by
  obtain ⟨_, _, _, _, hndig, _, hseenS, _, _, _, _, _⟩ := h
  have hle : S.ndig ≤ 800 := by
    rw [hndig]
    unfold NumberLexeme.keptDigits
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have hge1 : 1 ≤ S.ndig := by
    rw [hseenS] at hseen
    by_cases hm : n.mantissa = 0
    · simp [hm] at hseen
    · have hs : n.sigDigits ≠ [] := by
        intro he
        exact hm ((NumberLexeme.sigDigits_nil_iff_mantissa_zero hwf).mp he)
      have hpos : 0 < n.keptDigits.length := by
        unfold NumberLexeme.keptDigits
        rw [List.length_take]
        have hlen : 0 < n.sigDigits.length := by
          cases hsg : n.sigDigits with
          | nil => exact (hs hsg).elim
          | cons _ _ => simp
        omega
      rw [hndig]
      omega
  constructor <;> omega

theorem f64IntDigitBody_exs
    {lc : Locals} {m : Mem} {sp pb : Nat} {pblk blk : Block}
    {e off : Nat} {S : F64Sc} {c : UInt8}
    (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb off))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (hend : e ≤ pblk.length) (hoffend : off < e)
    (hbyte : pblk[off]? = some c) (hdigc : isDigit c = true)
    (hAt : F64ScratchAt blk S) (hwf : S.DigWf)
    (hcnt : S.intCount < 9223372036854775807) :
    ∃ blk', ExS Gen.prog ⟨lc, m, false⟩ f64IntDigitBody .normal
        ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk', false⟩ ∧
      F64ScratchAt blk' (F64Sc.stepInt S c) := by
  have hspne' : pb ≠ sp := fun h => hspne h.symm
  have hloop := evLoopCondAt (lc := lc) (m := m) (pb := pb) (blk := e)
    (blkBlock := pblk) (off := off) (c := c) h3 h1 hmP
    (by omega) hoffend hbyte
  have hcondTrue : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal true) := by
    have h := hloop
    rw [hdigc] at h
    exact h
  -- store int_count + 1
  have hinc : EvE Gen.prog ⟨lc, m, false⟩ (f64IncI64Expr 3040)
      (.int IntTy.i64 (S.intCount + 1)) :=
    evIncI64Field (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
      (f := .intCount) h2 hmS hAt rfl hcnt
  let S1 : F64Sc := S.setField .intCount (S.intCount + 1)
  let blk1 : Block := splice blk 3040 (encodeLE 8 (S.intCount + 1))
  have hstore1raw := exsSetField64Expr (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .intCount) (v := S.intCount + 1) (e := f64IncI64Expr 3040)
    h2 hmS hAt rfl (by simp [F64Field.width]; omega) hinc
  have hEx1 : ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int ⟨64, true⟩) (.field (.var 2) 3040) (f64IncI64Expr 3040)) .normal
      ⟨lc, m.upd sp blk1, false⟩ := by
    simpa [blk1, F64Sc.setField, f64Fld] using hstore1raw.1
  have hAt1 : F64ScratchAt blk1 S1 := by
    simpa [blk1, S1, F64Sc.setField] using hstore1raw.2
  have hmS1 : (m.upd sp blk1) sp = some blk1 := by simp
  have hmP1 : (m.upd sp blk1) pb = some pblk := by
    simp [Mem.upd, hspne', hmP]
  have hleAdv : off + 1 ≤ pblk.length := by omega
  have hwf1 : S1.DigWf := hwf.setIntCount _
  have hseen01_1 : S1.seen = 0 ∨ S1.seen = 1 := by
    have := hwf1.2.2.1; omega
  have hdigs1 : S1.digs.length = S1.ndig := hwf1.1
  have hAfterStore :
      ∃ blkRes,
        ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
          (.seq (.ite f64SeenZeroCond f64SetSeen
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)
          .normal
          ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ ∧
        F64ScratchAt blkRes (F64Sc.stepInt S c) := by
    by_cases hs : S1.seen = 0
    · -- seen == 0: set seen, capture first significant digit
      have hseenEq : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
          f64SeenZeroCond (boolVal true) := by
        have h := evSeenZeroCond (lc := lc) (m := m.upd sp blk1) (sp := sp)
          (blk := blk1) (S := S1) h2 hmS1 hAt1 (Or.inl hs)
        simpa [hs] using h
      obtain ⟨hExSeenRaw, hAtSeenRaw⟩ :=
        exsSetField32Const (lc := lc) (m := m.upd sp blk1) (sp := sp) (blk := blk1)
          (S := S1) (f := .seen) (v := 1) h2 hmS1 hAt1 rfl
          (by decide : 1 < 256 ^ F64Field.seen.width)
      let S2 : F64Sc := S1.setField .seen 1
      let blk2 : Block := splice blk1 3032 (encodeLE 4 1)
      have hExSeen : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
          (.store (.int ⟨32, true⟩) (f64Fld 3032) (f64C32 1)) .normal
          ⟨lc, m.upd sp blk2, false⟩ := by
        simpa [blk2, S2, F64Sc.setField] using hExSeenRaw
      have hAtSeen : F64ScratchAt blk2 S2 := by
        simpa [blk2, S2, F64Sc.setField] using hAtSeenRaw
      have hmS2 : (m.upd sp blk2) sp = some blk2 := by simp
      have hmP2 : (m.upd sp blk2) pb = some pblk := by
        simp [Mem.upd, hspne', hmP]
      have heq2 : S2.digs.length = S2.ndig := by
        simpa [S2, F64Sc.setField] using hwf1.1
      have hnd2 : S2.ndig < 800 := by
        have hz : S1.ndig = 0 := hwf1.2.2.2.2 hs
        simp [S2, F64Sc.setField, hz]
      obtain ⟨blk3, hCap, hAt3⟩ :=
        captureExs (lc := lc) (m := m.upd sp blk2) (sp := sp) (blk := blk2)
          (pb := pb) (pblk := pblk) (S := S2) (off := off) (c := c)
          h2 h3 hmS2 hmP2 hAtSeen heq2 hnd2 (by omega) hbyte
      have hSetSeen : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
          f64SetSeen .normal ⟨lc, m.upd sp blk3, false⟩ := by
        have hseq := ExS.seq hExSeen hCap
        simpa [f64SetSeen, f64StoreI32, f64StoreI32E, f64Fld, f64C32] using hseq
      have hIte : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
          (.ite f64SeenZeroCond f64SetSeen
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
          .normal ⟨lc, m.upd sp blk3, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
          (c := f64SeenZeroCond) (a := f64SetSeen)
          (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
          (vc := boolVal true) (bc := true) hseenEq (truthy_boolVal true) hSetSeen
        simpa using h
      have hmP3 : (m.upd sp blk3) pb = some pblk := by
        simp [Mem.upd, hspne', hmP]
      have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk3) (pb := pb)
        (off := off) (blk := pblk) h3 hmP3 hleAdv
      have hAfterEx : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
          (.seq (.ite f64SeenZeroCond f64SetSeen
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)
          .normal
          ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk3, false⟩ := by
        have hseq := ExS.seq hIte hAdv
        simpa using hseq
      have hStepEq : F64Sc.stepInt S c = F64Sc.pushDigit S2 c := by
        unfold F64Sc.stepInt
        have hs1 : (S.setField .intCount (S.intCount + 1)).seen = 0 := by
          simpa [S1] using hs
        rw [if_pos hs1]
      have hAtFinal : F64ScratchAt blk3 (F64Sc.stepInt S c) := by
        rw [hStepEq]; exact hAt3
      exact ⟨blk3, hAfterEx, hAtFinal⟩
    · -- seen != 0: maybe capture, else sticky
      have hS1seen1 : S1.seen = 1 := by
        have := hwf1.2.2.1; omega
      have hseenEqF : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
          f64SeenZeroCond (boolVal false) := by
        have h := evSeenZeroCond (lc := lc) (m := m.upd sp blk1) (sp := sp)
          (blk := blk1) (S := S1) h2 hmS1 hAt1 (by omega : S1.seen = 0 ∨ S1.seen = 1)
        simpa [hS1seen1] using h
      have hnd_le : S1.ndig ≤ 800 := hwf1.2.1
      by_cases hnd : S1.ndig < 800
      · -- ndig < 800: capture
        have hndEv : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
            f64NDigLt800 (boolVal true) := by
          have h := evNDigLt800 (lc := lc) (m := m.upd sp blk1) (sp := sp)
            (blk := blk1) (S := S1) h2 hmS1 hAt1 (by omega)
            (toInt_i32_lit S1.ndig (by omega))
          simpa [hnd] using h
        obtain ⟨blk3, hCap, hAt3⟩ :=
          captureExs (lc := lc) (m := m.upd sp blk1) (sp := sp) (blk := blk1)
            (pb := pb) (pblk := pblk) (S := S1) (off := off) (c := c)
            h2 h3 hmS1 hmP1 hAt1 hdigs1 hnd (by omega) hbyte
        have hIteN : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
            (c := f64NDigLt800) (a := f64CaptureDigit)
            (b := f64StickyIfNz) (vc := boolVal true) (bc := true)
            hndEv (truthy_boolVal true) hCap
          simpa using h
        have hIte : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
            (.ite f64SeenZeroCond f64SetSeen
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
            (c := f64SeenZeroCond) (a := f64SetSeen)
            (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
          simpa using h
        have hmP3 : (m.upd sp blk3) pb = some pblk := by
          simp [Mem.upd, hspne', hmP]
        have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk3) (pb := pb)
          (off := off) (blk := pblk) h3 hmP3 hleAdv
        have hAfterEx : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
            (.seq (.ite f64SeenZeroCond f64SetSeen
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)
            .normal
            ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk3, false⟩ := by
          have hseq := ExS.seq hIte hAdv
          simpa using hseq
        have hStepEq : F64Sc.stepInt S c = F64Sc.pushDigit S1 c := by
          unfold F64Sc.stepInt
          have hs1 : ¬ (S.setField .intCount (S.intCount + 1)).seen = 0 := by
            simpa [S1] using hs
          have hnd1 : (S.setField .intCount (S.intCount + 1)).ndig < 800 := by
            simpa [S1] using hnd
          rw [if_neg hs1, if_pos hnd1]
        have hAtFinal : F64ScratchAt blk3 (F64Sc.stepInt S c) := by
          rw [hStepEq]; exact hAt3
        exact ⟨blk3, hAfterEx, hAtFinal⟩
      · -- ndig >= 800: sticky on nonzero digit
        have hndEvF : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
            f64NDigLt800 (boolVal false) := by
          have h := evNDigLt800 (lc := lc) (m := m.upd sp blk1) (sp := sp)
            (blk := blk1) (S := S1) h2 hmS1 hAt1 (by omega)
            (toInt_i32_lit S1.ndig (by omega))
          simpa [hnd] using h
        have hByteNe : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
            f64ByteNe48 (boolVal (decide (c.toNat ≠ 48))) := by
          have h := evByteNeNat (lc := lc) (m := m.upd sp blk1) (pb := pb)
            (off := off) (blk := pblk) (c := c) h3 hmP1 (by omega) hbyte 48 (by decide)
          simpa [f64ByteNe48, f64ByteCmp, f64C32, IntTy.i32] using h
        by_cases hc : c.toNat ≠ 48
        · -- sticky = 1
          have hByteNeT : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
              f64ByteNe48 (boolVal true) := by
            simpa [hc] using hByteNe
          obtain ⟨hExStickyRaw, hAtStickyRaw⟩ :=
            exsSetField32Const (lc := lc) (m := m.upd sp blk1) (sp := sp)
              (blk := blk1) (S := S1) (f := .sticky) (v := 1) h2 hmS1 hAt1 rfl
              (by decide : 1 < 256 ^ F64Field.sticky.width)
          let S3 : F64Sc := S1.setField .sticky 1
          let blk2 : Block := splice blk1 3028 (encodeLE 4 1)
          have hExSticky : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.store (.int ⟨32, true⟩) (f64Fld 3028) (f64C32 1)) .normal
              ⟨lc, m.upd sp blk2, false⟩ := by
            simpa [blk2, S3, F64Sc.setField] using hExStickyRaw
          have hAtSticky : F64ScratchAt blk2 S3 := by
            simpa [blk2, S3, F64Sc.setField] using hAtStickyRaw
          have hSticky : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              f64StickyIfNz .normal ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64ByteNe48) (a := f64StoreI32 3028 1) (b := .skip)
              (vc := boolVal true) (bc := true) hByteNeT (truthy_boolVal true) hExSticky
            simpa [f64StickyIfNz] using h
          have hIteN : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              .normal ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64NDigLt800) (a := f64CaptureDigit)
              (b := f64StickyIfNz) (vc := boolVal false) (bc := false)
              hndEvF (truthy_boolVal false) hSticky
            simpa using h
          have hIte : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.ite f64SeenZeroCond f64SetSeen
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              .normal ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64SeenZeroCond) (a := f64SetSeen)
              (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
            simpa using h
          have hmP2 : (m.upd sp blk2) pb = some pblk := by
            simp [Mem.upd, hspne', hmP]
          have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk2) (pb := pb)
            (off := off) (blk := pblk) h3 hmP2 hleAdv
          have hAfterEx : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.seq (.ite f64SeenZeroCond f64SetSeen
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)
              .normal
              ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk2, false⟩ := by
            have hseq := ExS.seq hIte hAdv
            simpa using hseq
          have hStepEq : F64Sc.stepInt S c = S3 := by
            unfold F64Sc.stepInt
            have hs1 : ¬ (S.setField .intCount (S.intCount + 1)).seen = 0 := by
              simpa [S1] using hs
            have hnd1 : ¬ (S.setField .intCount (S.intCount + 1)).ndig < 800 := by
              simpa [S1] using hnd
            have hc1 : c.toNat ≠ 48 := hc
            rw [if_neg hs1, if_neg hnd1, if_pos hc1]
          have hAtFinal : F64ScratchAt blk2 (F64Sc.stepInt S c) := by
            rw [hStepEq]; exact hAtSticky
          exact ⟨blk2, hAfterEx, hAtFinal⟩
        · -- byte == '0': no change
          have hByteNeF : EvE Gen.prog ⟨lc, m.upd sp blk1, false⟩
              f64ByteNe48 (boolVal false) := by
            have hc' : ¬ c.toNat ≠ 48 := hc
            simpa [hc'] using hByteNe
          have hSticky : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              f64StickyIfNz .normal ⟨lc, m.upd sp blk1, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64ByteNe48) (a := f64StoreI32 3028 1) (b := .skip)
              (vc := boolVal false) (bc := false) hByteNeF (truthy_boolVal false)
              (ExS.skip (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩))
            simpa [f64StickyIfNz] using h
          have hIteN : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              .normal ⟨lc, m.upd sp blk1, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64NDigLt800) (a := f64CaptureDigit)
              (b := f64StickyIfNz) (vc := boolVal false) (bc := false)
              hndEvF (truthy_boolVal false) hSticky
            simpa using h
          have hIte : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.ite f64SeenZeroCond f64SetSeen
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              .normal ⟨lc, m.upd sp blk1, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m.upd sp blk1, false⟩)
              (c := f64SeenZeroCond) (a := f64SetSeen)
              (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
            simpa using h
          have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk1) (pb := pb)
            (off := off) (blk := pblk) h3 hmP1 hleAdv
          have hAfterEx : ExS Gen.prog ⟨lc, m.upd sp blk1, false⟩
              (.seq (.ite f64SeenZeroCond f64SetSeen
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)
              .normal
              ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk1, false⟩ := by
            have hseq := ExS.seq hIte hAdv
            simpa using hseq
          have hStepEq : F64Sc.stepInt S c = S1 := by
            unfold F64Sc.stepInt
            have hs1 : ¬ (S.setField .intCount (S.intCount + 1)).seen = 0 := by
              simpa [S1] using hs
            have hnd1 : ¬ (S.setField .intCount (S.intCount + 1)).ndig < 800 := by
              simpa [S1] using hnd
            have hc1 : ¬ c.toNat ≠ 48 := by omega
            rw [if_neg hs1, if_neg hnd1, if_neg hc1]
          have hAtFinal : F64ScratchAt blk1 (F64Sc.stepInt S c) := by
            rw [hStepEq]; exact hAt1
          exact ⟨blk1, hAfterEx, hAtFinal⟩
  obtain ⟨blkRes, hAfterEx, hAtFinal⟩ := hAfterStore
  have hFull : ExS Gen.prog ⟨lc, m, false⟩ f64IntDigitBody .normal
      ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ := by
    have hseq := ExS.seq hEx1 hAfterEx
    have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64LoopCond)
      (a := .seq (.store (.int ⟨64, true⟩) (.field (.var 2) 3040) (f64IncI64Expr 3040))
        (.seq (.ite f64SeenZeroCond f64SetSeen
          (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP))
      (b := .brk) (vc := boolVal true) (bc := true) hcondTrue (truthy_boolVal true) hseq
    simpa [f64IntDigitBody, f64StoreI64E, f64Fld] using hite
  exact ⟨blkRes, hFull, hAtFinal⟩


theorem f64FracDigitBody_exs
    {lc : Locals} {m : Mem} {sp pb : Nat} {pblk blk : Block}
    {e off : Nat} {S : F64Sc} {c : UInt8}
    (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb off))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (hend : e ≤ pblk.length) (hoffend : off < e)
    (hbyte : pblk[off]? = some c) (hdigc : isDigit c = true)
    (hAt : F64ScratchAt blk S) (hwf : S.DigWf)
    (hlz : S.leadZeros < 9223372036854775807) :
    ∃ blk', ExS Gen.prog ⟨lc, m, false⟩ f64FracDigitBody .normal
        ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk', false⟩ ∧
      F64ScratchAt blk' (F64Sc.stepFrac S c) := by
  have hspne' : pb ≠ sp := fun h => hspne h.symm
  have hloop := evLoopCondAt (lc := lc) (m := m) (pb := pb) (blk := e)
    (blkBlock := pblk) (off := off) (c := c) h3 h1 hmP
    (by omega) hoffend hbyte
  have hcondTrue : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal true) := by
    have h := hloop
    rw [hdigc] at h
    exact h
  have hseen01 : S.seen = 0 ∨ S.seen = 1 := by
    have := hwf.2.2.1; omega
  have hdigs : S.digs.length = S.ndig := hwf.1
  have hleAdv : off + 1 ≤ pblk.length := by omega
  have hnd_le : S.ndig ≤ 800 := hwf.2.1
  have hbranch :
      ∃ blkRes, ExS Gen.prog ⟨lc, m, false⟩
        (.seq
          (.ite f64SeenZeroCond
            (.ite f64ByteEq48
              (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
          f64AdvP)
        .normal ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ ∧
      F64ScratchAt blkRes (F64Sc.stepFrac S c) := by
    by_cases hs : S.seen = 0
    · -- seen == 0
      have hseenEq : EvE Gen.prog ⟨lc, m, false⟩ f64SeenZeroCond (boolVal true) := by
        have h := evSeenZeroCond (lc := lc) (m := m) (sp := sp)
          (blk := blk) (S := S) h2 hmS hAt (Or.inl hs)
        simpa [hs] using h
      have hByteEq : EvE Gen.prog ⟨lc, m, false⟩ f64ByteEq48
          (boolVal (decide (c.toNat = 48))) := by
        have h := evByteEqNat (lc := lc) (m := m) (pb := pb) (off := off)
          (blk := pblk) (c := c) h3 hmP (by omega) hbyte 48 (by decide)
        simpa [f64ByteEq48, f64ByteCmp, f64C32, IntTy.i32] using h
      by_cases hc : c.toNat = 48
      · -- fractional leading zero: increment leadZeros
        have hByteEqT : EvE Gen.prog ⟨lc, m, false⟩ f64ByteEq48 (boolVal true) := by
          simpa [hc] using hByteEq
        have hinc : EvE Gen.prog ⟨lc, m, false⟩ (f64IncI64Expr 3048)
            (.int IntTy.i64 (S.leadZeros + 1)) :=
          evIncI64Field (lc := lc) (m := m) (sp := sp) (blk := blk) (S := S)
            (f := .leadZeros) h2 hmS hAt rfl hlz
        let S1 : F64Sc := S.setField .leadZeros (S.leadZeros + 1)
        let blk1 : Block := splice blk 3048 (encodeLE 8 (S.leadZeros + 1))
        have hstore := exsSetField64Expr (lc := lc) (m := m) (sp := sp) (blk := blk)
          (S := S) (f := .leadZeros) (v := S.leadZeros + 1)
          (e := f64IncI64Expr 3048) h2 hmS hAt rfl
          (by simp; omega) hinc
        have hExInc : ExS Gen.prog ⟨lc, m, false⟩
            (f64StoreI64E 3048 (f64IncI64Expr 3048)) .normal
            ⟨lc, m.upd sp blk1, false⟩ := by
          simpa [blk1, S1, F64Sc.setField, f64StoreI64E, f64Fld] using hstore.1
        have hAtInc : F64ScratchAt blk1 S1 := by
          simpa [blk1, S1, F64Sc.setField] using hstore.2
        have hInner : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            .normal ⟨lc, m.upd sp blk1, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64ByteEq48) (a := f64StoreI64E 3048 (f64IncI64Expr 3048))
            (b := f64SetSeen) (vc := boolVal true) (bc := true)
            hByteEqT (truthy_boolVal true) hExInc
          simpa using h
        have hIte : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64SeenZeroCond
              (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
            .normal ⟨lc, m.upd sp blk1, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64SeenZeroCond)
            (a := .ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            (vc := boolVal true) (bc := true) hseenEq (truthy_boolVal true) hInner
          simpa using h
        have hmPb : (m.upd sp blk1) pb = some pblk := by
          simp [Mem.upd, hspne', hmP]
        have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk1) (pb := pb)
          (off := off) (blk := pblk) h3 hmPb hleAdv
        have hAfter : ExS Gen.prog ⟨lc, m, false⟩
            (.seq
              (.ite f64SeenZeroCond
                (.ite f64ByteEq48
                  (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              f64AdvP)
            .normal
            ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk1, false⟩ := by
          have hseq := ExS.seq hIte hAdv
          simpa using hseq
        have hStep : F64Sc.stepFrac S c = S1 := by
          unfold F64Sc.stepFrac
          rw [if_pos hs, if_pos hc]
        have hAtFinal : F64ScratchAt blk1 (F64Sc.stepFrac S c) := by
          rw [hStep]; exact hAtInc
        exact ⟨blk1, hAfter, hAtFinal⟩
      · -- first nonzero fractional digit
        have hByteEqF : EvE Gen.prog ⟨lc, m, false⟩ f64ByteEq48 (boolVal false) := by
          simpa [hc] using hByteEq
        obtain ⟨hExSeenRaw, hAtSeenRaw⟩ :=
          exsSetField32Const (lc := lc) (m := m) (sp := sp) (blk := blk)
            (S := S) (f := .seen) (v := 1) h2 hmS hAt rfl
            (by decide : 1 < 256 ^ F64Field.seen.width)
        let S2 : F64Sc := S.setField .seen 1
        let blk2 : Block := splice blk 3032 (encodeLE 4 1)
        have hExSeen : ExS Gen.prog ⟨lc, m, false⟩
            (.store (.int ⟨32, true⟩) (f64Fld 3032) (f64C32 1)) .normal
            ⟨lc, m.upd sp blk2, false⟩ := by
          simpa [blk2, S2, F64Sc.setField] using hExSeenRaw
        have hAtSeen : F64ScratchAt blk2 S2 := by
          simpa [blk2, S2, F64Sc.setField] using hAtSeenRaw
        have hmS2 : (m.upd sp blk2) sp = some blk2 := by simp
        have hmP2 : (m.upd sp blk2) pb = some pblk := by
          simp [Mem.upd, hspne', hmP]
        have heq2 : S2.digs.length = S2.ndig := by
          simpa [S2, F64Sc.setField] using hdigs
        have hnd2 : S2.ndig < 800 := by
          have hz : S.ndig = 0 := hwf.2.2.2.2 hs
          simp [S2, F64Sc.setField, hz]
        obtain ⟨blk3, hCap, hAt3⟩ :=
          captureExs (lc := lc) (m := m.upd sp blk2) (sp := sp) (blk := blk2)
            (pb := pb) (pblk := pblk) (S := S2) (off := off) (c := c)
            h2 h3 hmS2 hmP2 hAtSeen heq2 hnd2 (by omega) hbyte
        have hSetSeen : ExS Gen.prog ⟨lc, m, false⟩ f64SetSeen .normal
            ⟨lc, m.upd sp blk3, false⟩ := by
          have hseq := ExS.seq hExSeen hCap
          simpa [f64SetSeen, f64StoreI32, f64StoreI32E, f64Fld, f64C32] using hseq
        have hInner : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64ByteEq48) (a := f64StoreI64E 3048 (f64IncI64Expr 3048))
            (b := f64SetSeen) (vc := boolVal false) (bc := false)
            hByteEqF (truthy_boolVal false) hSetSeen
          simpa using h
        have hIte : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64SeenZeroCond
              (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64SeenZeroCond)
            (a := .ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            (vc := boolVal true) (bc := true) hseenEq (truthy_boolVal true) hInner
          simpa using h
        have hmPb : (m.upd sp blk3) pb = some pblk := by
          simp [Mem.upd, hspne', hmP]
        have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk3) (pb := pb)
          (off := off) (blk := pblk) h3 hmPb hleAdv
        have hAfter : ExS Gen.prog ⟨lc, m, false⟩
            (.seq
              (.ite f64SeenZeroCond
                (.ite f64ByteEq48
                  (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              f64AdvP)
            .normal
            ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk3, false⟩ := by
          have hseq := ExS.seq hIte hAdv
          simpa using hseq
        have hStep : F64Sc.stepFrac S c = F64Sc.pushDigit S2 c := by
          unfold F64Sc.stepFrac
          rw [if_pos hs, if_neg hc]
        have hAtFinal : F64ScratchAt blk3 (F64Sc.stepFrac S c) := by
          rw [hStep]; exact hAt3
        exact ⟨blk3, hAfter, hAtFinal⟩
    · -- seen != 0
      have hseenEqF : EvE Gen.prog ⟨lc, m, false⟩ f64SeenZeroCond (boolVal false) := by
        have h := evSeenZeroCond (lc := lc) (m := m) (sp := sp)
          (blk := blk) (S := S) h2 hmS hAt hseen01
        have hseen1 : S.seen = 1 := by
          have := hwf.2.2.1; omega
        simpa [hseen1] using h
      have hseen1 : S.seen = 1 := by
        have := hwf.2.2.1; omega
      by_cases hnd : S.ndig < 800
      · -- capture
        have hndEv : EvE Gen.prog ⟨lc, m, false⟩ f64NDigLt800 (boolVal true) := by
          have h := evNDigLt800 (lc := lc) (m := m) (sp := sp)
            (blk := blk) (S := S) h2 hmS hAt (by omega)
            (toInt_i32_lit S.ndig (by omega))
          simpa [hnd] using h
        obtain ⟨blk3, hCap, hAt3⟩ :=
          captureExs (lc := lc) (m := m) (sp := sp) (blk := blk)
            (pb := pb) (pblk := pblk) (S := S) (off := off) (c := c)
            h2 h3 hmS hmP hAt hdigs hnd (by omega) hbyte
        have hIteN : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64NDigLt800) (a := f64CaptureDigit) (b := f64StickyIfNz)
            (vc := boolVal true) (bc := true) hndEv (truthy_boolVal true) hCap
          simpa using h
        have hIte : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64SeenZeroCond
              (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
            .normal ⟨lc, m.upd sp blk3, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64SeenZeroCond)
            (a := .ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
            (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
            (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
          simpa using h
        have hmPb : (m.upd sp blk3) pb = some pblk := by
          simp [Mem.upd, hspne', hmP]
        have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk3) (pb := pb)
          (off := off) (blk := pblk) h3 hmPb hleAdv
        have hAfter : ExS Gen.prog ⟨lc, m, false⟩
            (.seq
              (.ite f64SeenZeroCond
                (.ite f64ByteEq48
                  (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              f64AdvP)
            .normal
            ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk3, false⟩ := by
          have hseq := ExS.seq hIte hAdv
          simpa using hseq
        have hStep : F64Sc.stepFrac S c = F64Sc.pushDigit S c := by
          unfold F64Sc.stepFrac
          rw [if_neg hs, if_pos hnd]
        have hAtFinal : F64ScratchAt blk3 (F64Sc.stepFrac S c) := by
          rw [hStep]; exact hAt3
        exact ⟨blk3, hAfter, hAtFinal⟩
      · -- sticky
        have hndEvF : EvE Gen.prog ⟨lc, m, false⟩ f64NDigLt800 (boolVal false) := by
          have h := evNDigLt800 (lc := lc) (m := m) (sp := sp)
            (blk := blk) (S := S) h2 hmS hAt (by omega)
            (toInt_i32_lit S.ndig (by omega))
          simpa [hnd] using h
        have hByteNe : EvE Gen.prog ⟨lc, m, false⟩ f64ByteNe48
            (boolVal (decide (c.toNat ≠ 48))) := by
          have h := evByteNeNat (lc := lc) (m := m) (pb := pb)
            (off := off) (blk := pblk) (c := c) h3 hmP (by omega) hbyte 48 (by decide)
          simpa [f64ByteNe48, f64ByteCmp, f64C32, IntTy.i32] using h
        by_cases hc : c.toNat ≠ 48
        · -- sticky=1
          have hByteNeT : EvE Gen.prog ⟨lc, m, false⟩ f64ByteNe48 (boolVal true) := by
            simpa [hc] using hByteNe
          obtain ⟨hExStickyRaw, hAtStickyRaw⟩ :=
            exsSetField32Const (lc := lc) (m := m) (sp := sp) (blk := blk)
              (S := S) (f := .sticky) (v := 1) h2 hmS hAt rfl
              (by decide : 1 < 256 ^ F64Field.sticky.width)
          let S3 : F64Sc := S.setField .sticky 1
          let blk2 : Block := splice blk 3028 (encodeLE 4 1)
          have hExSticky : ExS Gen.prog ⟨lc, m, false⟩
              (.store (.int ⟨32, true⟩) (f64Fld 3028) (f64C32 1)) .normal
              ⟨lc, m.upd sp blk2, false⟩ := by
            simpa [blk2, S3, F64Sc.setField] using hExStickyRaw
          have hAtSticky : F64ScratchAt blk2 S3 := by
            simpa [blk2, S3, F64Sc.setField] using hAtStickyRaw
          have hSticky : ExS Gen.prog ⟨lc, m, false⟩ f64StickyIfNz .normal
              ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64ByteNe48) (a := f64StoreI32 3028 1) (b := .skip)
              (vc := boolVal true) (bc := true) hByteNeT (truthy_boolVal true) hExSticky
            simpa [f64StickyIfNz] using h
          have hIteN : ExS Gen.prog ⟨lc, m, false⟩
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              .normal ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64NDigLt800) (a := f64CaptureDigit) (b := f64StickyIfNz)
              (vc := boolVal false) (bc := false) hndEvF (truthy_boolVal false) hSticky
            simpa using h
          have hIte : ExS Gen.prog ⟨lc, m, false⟩
              (.ite f64SeenZeroCond
                (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              .normal ⟨lc, m.upd sp blk2, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64SeenZeroCond)
              (a := .ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
              (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
            simpa using h
          have hmPb : (m.upd sp blk2) pb = some pblk := by
            simp [Mem.upd, hspne', hmP]
          have hAdv := exsAdvP (lc := lc) (m := m.upd sp blk2) (pb := pb)
            (off := off) (blk := pblk) h3 hmPb hleAdv
          have hAfter : ExS Gen.prog ⟨lc, m, false⟩
              (.seq
                (.ite f64SeenZeroCond
                  (.ite f64ByteEq48
                    (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                  (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
                f64AdvP)
              .normal
              ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk2, false⟩ := by
            have hseq := ExS.seq hIte hAdv
            simpa using hseq
          have hStep : F64Sc.stepFrac S c = S3 := by
            unfold F64Sc.stepFrac
            rw [if_neg hs, if_neg hnd, if_pos hc]
          have hAtFinal : F64ScratchAt blk2 (F64Sc.stepFrac S c) := by
            rw [hStep]; exact hAtSticky
          exact ⟨blk2, hAfter, hAtFinal⟩
        · -- zero digit, unchanged
          have hc' : ¬ c.toNat ≠ 48 := hc
          have hByteNeF : EvE Gen.prog ⟨lc, m, false⟩ f64ByteNe48 (boolVal false) := by
            simpa [hc'] using hByteNe
          have hSticky : ExS Gen.prog ⟨lc, m, false⟩ f64StickyIfNz .normal
              ⟨lc, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64ByteNe48) (a := f64StoreI32 3028 1) (b := .skip)
              (vc := boolVal false) (bc := false) hByteNeF (truthy_boolVal false)
              (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
            simpa [f64StickyIfNz] using h
          have hIteN : ExS Gen.prog ⟨lc, m, false⟩
              (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              .normal ⟨lc, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64NDigLt800) (a := f64CaptureDigit) (b := f64StickyIfNz)
              (vc := boolVal false) (bc := false) hndEvF (truthy_boolVal false) hSticky
            simpa using h
          have hIte : ExS Gen.prog ⟨lc, m, false⟩
              (.ite f64SeenZeroCond
                (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
              .normal ⟨lc, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
              (c := f64SeenZeroCond)
              (a := .ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
              (b := .ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)
              (vc := boolVal false) (bc := false) hseenEqF (truthy_boolVal false) hIteN
            simpa using h
          have hAdv := exsAdvP (lc := lc) (m := m) (pb := pb)
            (off := off) (blk := pblk) h3 hmP hleAdv
          have hAfter : ExS Gen.prog ⟨lc, m, false⟩
              (.seq
                (.ite f64SeenZeroCond
                  (.ite f64ByteEq48
                    (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
                  (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
                f64AdvP)
              .normal
              ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blk, false⟩ := by
            have hseq := ExS.seq hIte hAdv
            have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
            simpa [hmu] using hseq
          have hStep : F64Sc.stepFrac S c = S := by
            unfold F64Sc.stepFrac
            rw [if_neg hs, if_neg hnd, if_neg hc']
          have hAtFinal : F64ScratchAt blk (F64Sc.stepFrac S c) := by
            rw [hStep]; exact hAt
          exact ⟨blk, hAfter, hAtFinal⟩
  obtain ⟨blkRes, hAfter, hAtFinal⟩ := hbranch
  have hFull : ExS Gen.prog ⟨lc, m, false⟩ f64FracDigitBody .normal
      ⟨lc.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ := by
    have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64LoopCond)
      (a := .seq
        (.ite f64SeenZeroCond
          (.ite f64ByteEq48
            (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
          (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
        f64AdvP)
      (b := .brk) (vc := boolVal true) (bc := true) hcondTrue (truthy_boolVal true) hAfter
    simpa [f64FracDigitBody] using hite
  exact ⟨blkRes, hFull, hAtFinal⟩


theorem evExpDigitExpr {lc : Locals} {m : Mem} {pb off : Nat} {pblk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c)
    (hdig : isDigit c = true) :
    EvE Gen.prog ⟨lc, m, false⟩ f64ExpDExpr (.int IntTy.u64 (digitVal c)) := by
  have hd := evDigit (lc := lc) (m := m) (pb := pb) (off := off) (blk := pblk) (c := c)
    h3 hm ho hc
  have hcast := EvE.cast hd (evalCast_u64_u32_lt (digitRaw c) (digitRaw_lt c))
  have hval := digitRaw_val hdig
  simpa [f64ExpDExpr, i64DigitE, hval, f64C32, IntTy.u32, IntTy.u64] using hcast


theorem f64SAT_eq : f64SAT = 9223372036854776808 := rfl

theorem exp_over_iff (m d : Nat) (hd : d ≤ 9) :
    (m > (f64SAT - d) / 10) ↔ (f64SAT < m * 10 + d) := by
  have hdm := Nat.div_add_mod (f64SAT - d) 10
  have hr := Nat.mod_lt (f64SAT - d) (by decide : 0 < 10)
  have hSAT := f64SAT_eq
  have hdSat : d ≤ f64SAT := by omega
  constructor <;> intro h <;> omega

theorem exp_no_over_bound {m d : Nat} (hd : d ≤ 9)
    (hno : ¬ m > (f64SAT - d) / 10) :
    m * 10 + d ≤ f64SAT := by
  by_cases h : m * 10 + d ≤ f64SAT
  · exact h
  · have hlt : f64SAT < m * 10 + d := by omega
    exact absurd ((exp_over_iff m d hd).mpr hlt) hno

theorem exp_no_over_lt64 {m d : Nat} (hd : d ≤ 9)
    (hno : ¬ m > (f64SAT - d) / 10) :
    m * 10 < 18446744073709551616 ∧ m * 10 + d < 18446744073709551616 := by
  have hb := exp_no_over_bound (m := m) (d := d) hd hno
  have hSAT := f64SAT_eq
  constructor <;> omega

theorem exp_update_expr_ev {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {d : Nat} (h2 : lc 2 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S) (hdlt : d < 10)
    (h4 : lc 4 = some (.int IntTy.u64 d))
    (hno : ¬ S.expMag > (f64SAT - d) / 10) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.u64)
        (.bin .mul (some IntTy.u64)
          (.load (.int ⟨64, false⟩) (.field (.var 2) 3056))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))
        (.var 4))
      (.int IntTy.u64 (S.expMag * 10 + d)) := by
  have hExpLt : S.expMag < 18446744073709551616 := by
    have := hAt.hwf.2 .expMag
    simpa [F64Sc.get] using this
  have hload := evLoadScratchU64 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expMag) h2 hm hAt rfl
  have hload' : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨64, false⟩) (.field (.var 2) 3056)) (.int IntTy.u64 S.expMag) := by
    simpa [f64LoadU64, f64Fld, F64Sc.get, IntTy.u64, IntTy.i32] using hload
  have hcast := EvE.cast hload' (evalCast_u64_u64_lt S.expMag hExpLt)
  have hc10 : EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))) (.int IntTy.u64 10) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.u32 10))
      (evalCast_u64_u32_lt 10 (by decide))
  have hb := exp_no_over_lt64 (m := S.expMag) (d := d) (by omega) hno
  have hmulE : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .mul (some IntTy.u64)
        (.load (.int ⟨64, false⟩) (.field (.var 2) 3056))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))
      (.int IntTy.u64 (S.expMag * 10)) := by
    have h := EvE.bin hload' hc10
      (evalBin_mul_u64 S.expMag 10 hExpLt (by decide : 10 < 18446744073709551616))
    simpa [Nat.mod_eq_of_lt hb.1, IntTy.u64] using h
  have hvar4 : EvE Gen.prog ⟨lc, m, false⟩ (.var 4) (.int IntTy.u64 d) :=
    EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h4
  have hadd := EvE.bin hmulE hvar4
    (evalBin_add_u64_t3 (S.expMag * 10) d hb.1 (by omega))
  simpa [Nat.mod_eq_of_lt hb.2, IntTy.u64] using hadd


theorem f64ExpDigitBody_exs
    {lc : Locals} {m : Mem} {sp pb : Nat} {pblk blk : Block}
    {e off : Nat} {S : F64Sc} {c : UInt8}
    (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb off))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (hend : e ≤ pblk.length) (hoffend : off < e)
    (hbyte : pblk[off]? = some c) (hdigc : isDigit c = true)
    (hAt : F64ScratchAt blk S) :
    ∃ blk', ExS Gen.prog ⟨lc, m, false⟩ f64ExpDigitBody .normal
        ⟨(lc.upd 4 (.int IntTy.u64 (digitVal c))).upd 3 (.ptr pb (off + 1)),
          m.upd sp blk', false⟩ ∧
      F64ScratchAt blk' (F64Sc.stepExp S c) := by
  have hspne' : pb ≠ sp := fun h => hspne h.symm
  have hloop := evLoopCondAt (lc := lc) (m := m) (pb := pb) (blk := e)
    (blkBlock := pblk) (off := off) (c := c) h3 h1 hmP
    (by omega) hoffend hbyte
  have hcondTrue : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal true) := by
    have h := hloop
    rw [hdigc] at h
    exact h
  have hd_le : digitVal c ≤ 9 := by
    have hs := isDigit_spec hdigc
    simp only [digitVal]
    omega
  have hd_lt10 : digitVal c < 10 := by omega
  let d := digitVal c
  let ld : Locals := lc.upd 4 (.int IntTy.u64 d)
  let sD : State := ⟨ld, m, false⟩
  have hD_ev : EvE Gen.prog ⟨lc, m, false⟩ f64ExpDExpr (.int IntTy.u64 d) := by
    simpa [d] using evExpDigitExpr (lc := lc) (m := m) (pb := pb) (off := off)
      (pblk := pblk) (c := c) h3 hmP (by omega) hbyte hdigc
  have hSet4 : ExS Gen.prog ⟨lc, m, false⟩ (.set 4 f64ExpDExpr) .normal sD := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 4) hD_ev
    simpa [sD, ld, d] using h
  have h2d : ld 2 = some (.ptr sp 0) := by simp [ld, Locals.upd, h2]
  have h3d : ld 3 = some (.ptr pb off) := by simp [ld, Locals.upd, h3]
  have h4d : ld 4 = some (.int IntTy.u64 d) := by simp [ld, Locals.upd]
  have hmSd : m sp = some blk := hmS
  have hExpLt : S.expMag < 18446744073709551616 := by
    have := hAt.hwf.2 .expMag
    simpa [F64Sc.get] using this
  have hloadExp : EvE Gen.prog sD (f64LoadU64 3056) (.int IntTy.u64 S.expMag) := by
    have h := evLoadScratchU64 (lc := ld) (m := m) (sp := sp) (blk := blk)
      (S := S) (f := .expMag) h2d hmS hAt rfl
    simpa [sD, f64LoadU64, f64Fld, F64Sc.get, IntTy.u64, IntTy.i32] using h
  have hcastExp : EvE Gen.prog sD (.cast ⟨64, false⟩ (f64LoadU64 3056))
      (.int IntTy.u64 S.expMag) :=
    EvE.cast hloadExp (evalCast_u64_u64_lt S.expMag hExpLt)
  have hLtRaw : EvE Gen.prog sD f64ExpLtSat
      (boolVal (S.expMag < f64SAT)) := by
    have h := EvE.bin hcastExp (EvE.const (.int IntTy.u64 f64SAT))
      (evalBin_lt_u64 S.expMag f64SAT hExpLt (by decide))
    simpa [sD, f64ExpLtSat, f64C64u, IntTy.u64] using h
  have hleAdv : off + 1 ≤ pblk.length := by omega
  -- Evaluate the inner update / store decision, then advance p
  have hBranch :
      ∃ blkRes, ExS Gen.prog sD
        (.seq (.ite f64ExpLtSat
          (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP)
        .normal
        ⟨ld.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ ∧
      F64ScratchAt blkRes (F64Sc.stepExp S c) := by
    by_cases hs : S.expMag < f64SAT
    · -- expMag < SAT: compare against threshold or multiply by 10
      have hCondT : EvE Gen.prog sD f64ExpLtSat (boolVal true) := by
        have h := hLtRaw
        simpa [hs] using h
      have hvar4 : EvE Gen.prog sD (.var 4) (.int IntTy.u64 d) :=
        EvE.var (p := Gen.prog) (s := sD) h4d
      have hcastVar4 : EvE Gen.prog sD (.cast ⟨64, false⟩ (.var 4))
          (.int IntTy.u64 d) :=
        EvE.cast hvar4 (evalCast_u64_u64_lt d (by omega))
      have hdSat : d ≤ f64SAT := by
        have hSAT := f64SAT_eq; omega
      have hSatSub : EvE Gen.prog sD
          (.bin .sub (some IntTy.u64) (f64C64u f64SAT) (.cast ⟨64, false⟩ (.var 4)))
          (.int IntTy.u64 (f64SAT - d)) := by
        have h := EvE.bin (EvE.const (.int IntTy.u64 f64SAT)) hcastVar4
          (evalBin_sub_u64 f64SAT d (by decide) (by omega))
        simpa [if_pos hdSat, f64C64u, IntTy.u64] using h
      have hc10 : EvE Gen.prog sD
          (.cast ⟨64, false⟩ (f64C32u 10)) (.int IntTy.u64 10) := by
        have h := EvE.cast (p := Gen.prog) (s := sD)
          (EvE.const (p := Gen.prog) (s := sD) (.int IntTy.u32 10))
          (evalCast_u64_u32_lt 10 (by decide))
        simpa [f64C32u, IntTy.u32, IntTy.u64] using h
      have hDivRaw : EvE Gen.prog sD
          (.bin .div (some IntTy.u64) (.bin .sub (some IntTy.u64) (f64C64u f64SAT)
            (.cast ⟨64, false⟩ (.var 4))) (.cast ⟨64, false⟩ (f64C32u 10)))
          (.int IntTy.u64 ((f64SAT - d) / 10)) := by
        have h := EvE.bin hSatSub hc10
          (evalBin_div_u64 (f64SAT - d) 10 (by unfold f64SAT; omega)
            (by decide) (by decide))
        simpa [IntTy.u64] using h
      have hOverRaw : EvE Gen.prog sD f64ExpOver
          (boolVal (S.expMag > (f64SAT - d) / 10)) := by
        have h := EvE.bin hcastExp hDivRaw
          (evalBin_gt_u64 S.expMag ((f64SAT - d) / 10) hExpLt (by unfold f64SAT; omega))
        simpa [sD, f64ExpOver, f64C64u, f64C32u, IntTy.u64, IntTy.u32] using h
      have hInner :
          ∃ blkRes, ExS Gen.prog sD
            (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .normal
            ⟨ld, m.upd sp blkRes, false⟩ ∧
          F64ScratchAt blkRes
            (if S.expMag > (f64SAT - d) / 10 then S.setField .expMag f64SAT
             else S.setField .expMag (S.expMag * 10 + d)) := by
        by_cases hov : S.expMag > (f64SAT - d) / 10
        · -- saturate to SAT
          have hOverT : EvE Gen.prog sD f64ExpOver (boolVal true) := by
            have h := hOverRaw
            simpa [hov] using h
          have hValSat : EvE Gen.prog sD
              (.cast ⟨64, false⟩ (f64C64u f64SAT)) (.int IntTy.u64 f64SAT) := by
            have h := EvE.cast (p := Gen.prog) (s := sD)
              (EvE.const (p := Gen.prog) (s := sD) (.int IntTy.u64 f64SAT))
              (evalCast_u64_u64_lt f64SAT (by decide))
            simpa [f64C64u, IntTy.u64] using h
          obtain ⟨hStoreRaw, hAtSatRaw⟩ :=
            exsSetFieldU64Expr (lc := ld) (m := m) (sp := sp) (blk := blk)
              (S := S) (f := .expMag) (v := f64SAT)
              (e := .cast ⟨64, false⟩ (f64C64u f64SAT))
              h2d hmS hAt rfl
              (by simp [F64Field.width]; decide) hValSat
          let blkSat : Block := splice blk 3056 (encodeLE 8 f64SAT)
          have hExSat : ExS Gen.prog sD f64StoreSat .normal
              ⟨ld, m.upd sp blkSat, false⟩ := by
            simpa [sD, blkSat, f64StoreSat, f64Fld] using hStoreRaw
          have hAtSat : F64ScratchAt blkSat (S.setField .expMag f64SAT) := by
            simpa [blkSat, F64Sc.setField] using hAtSatRaw
          have hIte := ExS.ite (p := Gen.prog) (s := sD)
            (c := f64ExpOver) (a := f64StoreSat) (b := f64StoreExpUpdate)
            (vc := boolVal true) (bc := true) hOverT (truthy_boolVal true) hExSat
          refine ⟨blkSat, ?_, ?_⟩
          · simpa [hov] using hIte
          · simpa [hov] using hAtSat
        · -- multiply/update
          have hOverF : EvE Gen.prog sD f64ExpOver (boolVal false) := by
            have h := hOverRaw
            have hov' : ¬ (S.expMag > (f64SAT - d) / 10) := hov
            simpa [hov'] using h
          have hno : ¬ S.expMag > (f64SAT - d) / 10 := hov
          have hExpr := exp_update_expr_ev (lc := ld) (m := m) (sp := sp) (blk := blk)
            (S := S) (d := d) h2d hmS hAt hd_lt10 h4d hno
          have hb := exp_no_over_lt64 (m := S.expMag) (d := d) (by omega) hno
          obtain ⟨hStoreUpdRaw, hAtUpdRaw⟩ :=
            exsSetFieldU64Expr (lc := ld) (m := m) (sp := sp) (blk := blk)
              (S := S) (f := .expMag) (v := S.expMag * 10 + d)
              (e := .bin .add (some IntTy.u64)
                (.bin .mul (some IntTy.u64)
                  (.load (.int ⟨64, false⟩) (.field (.var 2) 3056))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))
                (.var 4))
              h2d hmS hAt rfl
              (by simp [F64Field.width]; omega) hExpr
          let blkUpd : Block := splice blk 3056 (encodeLE 8 (S.expMag * 10 + d))
          have hExUpd : ExS Gen.prog sD f64StoreExpUpdate .normal
              ⟨ld, m.upd sp blkUpd, false⟩ := by
            simpa [sD, blkUpd, f64StoreExpUpdate, f64LoadU64, f64Fld, f64C32u,
              IntTy.u64, IntTy.u32] using hStoreUpdRaw
          have hAtUpd : F64ScratchAt blkUpd
              (S.setField .expMag (S.expMag * 10 + d)) := by
            simpa [blkUpd, F64Sc.setField] using hAtUpdRaw
          have hIte := ExS.ite (p := Gen.prog) (s := sD)
            (c := f64ExpOver) (a := f64StoreSat) (b := f64StoreExpUpdate)
            (vc := boolVal false) (bc := false) hOverF (truthy_boolVal false) hExUpd
          refine ⟨blkUpd, ?_, ?_⟩
          · simpa [hov] using hIte
          · simpa [hov] using hAtUpd
      obtain ⟨blkRes, hInnerEx, hAtRes⟩ := hInner
      have hmPb : (m.upd sp blkRes) pb = some pblk := by
        simp [Mem.upd, hspne', hmP]
      have hAdv := exsAdvP (lc := ld) (m := m.upd sp blkRes) (pb := pb)
        (off := off) (blk := pblk) h3d hmPb hleAdv
      have hOuter : ExS Gen.prog sD
          (.ite f64ExpLtSat (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip)
          .normal ⟨ld, m.upd sp blkRes, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := sD)
          (c := f64ExpLtSat)
          (a := .ite f64ExpOver f64StoreSat f64StoreExpUpdate)
          (b := .skip) (vc := boolVal true) (bc := true)
          hCondT (truthy_boolVal true) hInnerEx
        simpa using h
      have hAfter : ExS Gen.prog sD
          (.seq (.ite f64ExpLtSat
            (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP)
          .normal ⟨ld.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ := by
        have h := ExS.seq hOuter hAdv
        simpa using h
      refine ⟨blkRes, hAfter, ?_⟩
      by_cases hov : S.expMag > (f64SAT - d) / 10
      · have hov' : S.expMag > (f64SAT - (c.toNat - 48)) / 10 := by
          simpa [d, digitVal] using hov
        have hStep : F64Sc.stepExp S c = S.setField .expMag f64SAT := by
          simp [F64Sc.stepExp, hs, hov']
        rw [hStep]; simpa [hov] using hAtRes
      · have hov' : ¬ S.expMag > (f64SAT - (c.toNat - 48)) / 10 := by
          simpa [d, digitVal] using hov
        have hStep : F64Sc.stepExp S c = S.setField .expMag (S.expMag * 10 + d) := by
          simp [F64Sc.stepExp, hs, hov', d, digitVal]
        rw [hStep]; simpa [hov] using hAtRes
    · -- expMag >= SAT: no change
      have hCondF : EvE Gen.prog sD f64ExpLtSat (boolVal false) := by
        have h := hLtRaw
        have hs' : ¬ (S.expMag < f64SAT) := hs
        simpa [hs'] using h
      have hSkip : ExS Gen.prog sD
          (.ite f64ExpLtSat (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip)
          .normal sD := by
        have h := ExS.ite (p := Gen.prog) (s := sD) (c := f64ExpLtSat)
          (a := .ite f64ExpOver f64StoreSat f64StoreExpUpdate) (b := .skip)
          (vc := boolVal false) (bc := false) hCondF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := sD))
        simpa using h
      have hAdv := exsAdvP (lc := ld) (m := m) (pb := pb)
        (off := off) (blk := pblk) h3d hmP hleAdv
      have hAfter : ExS Gen.prog sD
          (.seq (.ite f64ExpLtSat
            (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP)
          .normal ⟨ld.upd 3 (.ptr pb (off + 1)), m, false⟩ := by
        have h := ExS.seq hSkip hAdv
        simpa using h
      have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
      refine ⟨blk, ?_, ?_⟩
      · have htarget : ExS Gen.prog sD
            (.seq (.ite f64ExpLtSat
              (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP)
            .normal ⟨ld.upd 3 (.ptr pb (off + 1)), m.upd sp blk, false⟩ := by
          simpa [hmu] using hAfter
        exact htarget
      · have hStep : F64Sc.stepExp S c = S := by
          simp [F64Sc.stepExp, hs]
        rw [hStep]; exact hAt
  obtain ⟨blkRes, hAfter, hAtFinal⟩ := hBranch
  have hFull : ExS Gen.prog ⟨lc, m, false⟩ f64ExpDigitBody .normal
      ⟨ld.upd 3 (.ptr pb (off + 1)), m.upd sp blkRes, false⟩ := by
    have hseq := ExS.seq hSet4 hAfter
    have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64LoopCond)
      (a := .seq (.set 4 f64ExpDExpr)
        (.seq (.ite f64ExpLtSat
          (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP))
      (b := .brk) (vc := boolVal true) (bc := true) hcondTrue (truthy_boolVal true) hseq
    simpa [f64ExpDigitBody, sD, ld] using hite
  exact ⟨blkRes, by simpa [ld, d] using hFull, hAtFinal⟩


@[simp] theorem F64Sc.expMag_setField (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).expMag = v := rfl

theorem F64Sc.setField_expMag_self (S : F64Sc) :
    S.setField .expMag S.expMag = S := by
  cases S; rfl

theorem F64Sc.setField_expMag_expMag (S : F64Sc) (v w : Nat) :
    (S.setField .expMag v).setField .expMag w = S.setField .expMag w := by
  cases S; rfl

theorem F64Sc.stepExp_expMag_eq {S : F64Sc} {c : UInt8} (hle : S.expMag ≤ f64SAT)
    (hdig : isDigit c = true) :
    (F64Sc.stepExp S c).expMag = min (S.expMag * 10 + digitVal c) f64SAT := by
  have hd_le : digitVal c ≤ 9 := by
    have hs := isDigit_spec hdig
    simp only [digitVal]; omega
  by_cases hlt : S.expMag < f64SAT
  · by_cases hov : S.expMag > (f64SAT - digitVal c) / 10
    · have hov' : S.expMag > (f64SAT - (c.toNat - 48)) / 10 := by
        simpa [digitVal] using hov
      have hstep : F64Sc.stepExp S c = S.setField .expMag f64SAT := by
        simp [F64Sc.stepExp, hlt, hov']
      have hgt := (exp_over_iff S.expMag (digitVal c) hd_le).mp hov
      rw [hstep]
      simp [F64Sc.setField, Nat.min_eq_right (by omega : f64SAT ≤ S.expMag * 10 + digitVal c)]
    · have hov' : ¬ S.expMag > (f64SAT - (c.toNat - 48)) / 10 := by
        simpa [digitVal] using hov
      have hstep : F64Sc.stepExp S c = S.setField .expMag (S.expMag * 10 + digitVal c) := by
        simp [F64Sc.stepExp, hlt, hov', digitVal]
      have hle' := exp_no_over_bound (m := S.expMag) (d := digitVal c) hd_le hov
      rw [hstep]
      simp [F64Sc.setField, Nat.min_eq_left hle']
  · have hge : f64SAT ≤ S.expMag := by omega
    have hsat : S.expMag = f64SAT := by omega
    have hstep : F64Sc.stepExp S c = S := by
      simp [F64Sc.stepExp, hlt]
    rw [hstep, hsat]
    have h10 : 10 ≤ 10 * 10 := by decide
    have hge2 : f64SAT ≤ f64SAT * 10 + digitVal c := by
      have h1 : f64SAT ≤ f64SAT * 10 := by
        have h0 : f64SAT * 1 ≤ f64SAT * 10 := Nat.mul_le_mul_left _ (by decide)
        simpa using h0
      omega
    exact (Nat.min_eq_right hge2).symm

theorem min_sat_mul_add (A P R : Nat) (hP : 1 ≤ P) :
    min (min A f64SAT * P + R) f64SAT = min (A * P + R) f64SAT := by
  by_cases hA : A ≤ f64SAT
  · simp [Nat.min_eq_left hA]
  · have hAGt : f64SAT < A := by omega
    have hL : f64SAT ≤ min A f64SAT * P + R := by
      have hm : min A f64SAT = f64SAT := Nat.min_eq_right (by omega)
      rw [hm]
      have h1 : f64SAT * 1 ≤ f64SAT * P := Nat.mul_le_mul_left _ hP
      omega
    have hR : f64SAT ≤ A * P + R := by
      have h1 : f64SAT * 1 ≤ A * P := Nat.mul_le_mul (by omega) hP
      omega
    rw [Nat.min_eq_right hL, Nat.min_eq_right hR]

theorem ten_mul_pow_assoc (m d len rest : Nat) :
    (m * 10 + d) * 10 ^ len + rest =
      m * 10 ^ (len + 1) + (d * 10 ^ len + rest) := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.pow_succ]
  rw [Nat.mul_comm 10 (10 ^ len)]
  rw [Nat.add_assoc]

theorem F64Sc.stepExp_eq_setField (S : F64Sc) (c : UInt8) :
    F64Sc.stepExp S c = S.setField .expMag (F64Sc.stepExp S c).expMag := by
  unfold F64Sc.stepExp
  dsimp only
  by_cases h : S.expMag < f64SAT
  · rw [if_pos h]
    by_cases h2 : S.expMag > (f64SAT - (c.toNat - 48)) / 10
    · rw [if_pos h2]
      simp [F64Sc.setField]
    · rw [if_neg h2]
      simp [F64Sc.setField]
  · rw [if_neg h]
    exact F64Sc.setField_expMag_self S

theorem foldStep_stepExp_expMag (S : F64Sc) (ds : Bytes)
    (hle : S.expMag ≤ f64SAT) (hd : ∀ b ∈ ds, isDigit b = true) :
    (foldStep F64Sc.stepExp S ds).expMag =
      min (S.expMag * 10 ^ ds.length + digitsToNat ds) f64SAT := by
  induction ds generalizing S with
  | nil =>
    simp [foldStep, digitsToNat, Nat.min_eq_left hle]
  | cons c cs ih =>
    have hc : isDigit c = true := hd c (by simp)
    have hrest : ∀ b ∈ cs, isDigit b = true := fun b hb => hd b (by simp [hb])
    dsimp only [foldStep]
    let S1 := F64Sc.stepExp S c
    have hS1le : S1.expMag ≤ f64SAT := by
      rw [show S1.expMag = min (S.expMag * 10 + digitVal c) f64SAT from
        F64Sc.stepExp_expMag_eq hle hc]
      exact Nat.min_le_right _ _
    have hih := ih S1 hS1le hrest
    rw [hih]
    have hS1eq : S1.expMag = min (S.expMag * 10 + digitVal c) f64SAT :=
      F64Sc.stepExp_expMag_eq hle hc
    rw [hS1eq]
    have hpow : 1 ≤ 10 ^ cs.length := Nat.pow_pos (by decide : 0 < 10)
    rw [min_sat_mul_add (S.expMag * 10 + digitVal c) (10 ^ cs.length)
      (digitsToNat cs) hpow]
    rw [ten_mul_pow_assoc]
    simp [digitsToNat, List.length_cons, ]

theorem foldStep_stepExp_form (S : F64Sc) (ds : Bytes)
    (hle : S.expMag ≤ f64SAT) (hd : ∀ b ∈ ds, isDigit b = true) :
    foldStep F64Sc.stepExp S ds =
      S.setField .expMag
        (min (S.expMag * 10 ^ ds.length + digitsToNat ds) f64SAT) := by
  induction ds generalizing S with
  | nil =>
    have hle' : min (S.expMag * 10 ^ ([] : Bytes).length +
        digitsToNat ([] : Bytes)) f64SAT = S.expMag := by
      simp [digitsToNat, Nat.min_eq_left hle]
    dsimp only [foldStep]
    rw [hle']
    exact (F64Sc.setField_expMag_self S).symm
  | cons c cs ih =>
    have hc : isDigit c = true := hd c (by simp)
    have hrest : ∀ b ∈ cs, isDigit b = true := fun b hb => hd b (by simp [hb])
    dsimp only [foldStep]
    let S1 := F64Sc.stepExp S c
    have hS1le : S1.expMag ≤ f64SAT := by
      rw [show S1.expMag = min (S.expMag * 10 + digitVal c) f64SAT from
        F64Sc.stepExp_expMag_eq hle hc]
      exact Nat.min_le_right _ _
    rw [ih S1 hS1le hrest]
    have hstepset : S1 = S.setField .expMag S1.expMag :=
      F64Sc.stepExp_eq_setField S c
    rw [hstepset, F64Sc.setField_expMag_expMag]
    rw [F64Sc.expMag_setField]
    have hS1eq : S1.expMag = min (S.expMag * 10 + digitVal c) f64SAT :=
      F64Sc.stepExp_expMag_eq hle hc
    rw [hS1eq]
    have hpow : 1 ≤ 10 ^ cs.length := Nat.pow_pos (by decide : 0 < 10)
    rw [min_sat_mul_add (S.expMag * 10 + digitVal c) (10 ^ cs.length)
      (digitsToNat cs) hpow]
    rw [ten_mul_pow_assoc]
    simp [digitsToNat, List.length_cons]


theorem take_drop_length_eq (blk : Block) (off e : Nat)
    (ho : off ≤ e) (he : e ≤ blk.length) :
    (List.take (e - off) (List.drop off blk)).length = e - off := by
  rw [List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega)]

theorem take_drop_cons_decomp (blk : Block) (off e : Nat) (c : UInt8) (rest : Bytes)
    (hlt : off < e) (he : e ≤ blk.length)
    (h : List.take (e - off) (List.drop off blk) = c :: rest) :
    blk[off]? = some c ∧ rest = List.take (e - (off + 1)) (List.drop (off + 1) blk) := by
  have ho : off < blk.length := by omega
  have hdrop : List.drop off blk = blk[off] :: List.drop (off + 1) blk := by
    rw [List.drop_eq_getElem_cons ho]
  have hn : e - off = (e - (off + 1)) + 1 := by omega
  rw [hdrop, hn, List.take_succ_cons] at h
  simp only [List.cons.injEq] at h
  obtain ⟨hget, hrest⟩ := h
  constructor
  · rw [List.getElem?_eq_getElem ho, hget]
  · exact hrest.symm

private theorem f64_digit_loop_exs_aux
    (body trueStmt : Stmt) (step : F64Sc → UInt8 → F64Sc)
    (P : Nat → Nat → F64Sc → Prop)
    (hbodyEq : body = .ite f64LoopCond trueStmt .brk)
    (hbodyDigit : ∀ {lc : Locals} {m : Mem} {pb sp : Nat} {pblk blk : Block}
        {e off : Nat} {S : F64Sc} {c : UInt8},
      lc 1 = some (.ptr pb e) → lc 2 = some (.ptr sp 0) →
      lc 3 = some (.ptr pb off) → m pb = some pblk → m sp = some blk →
      sp ≠ pb → e ≤ pblk.length → off < e → pblk[off]? = some c →
      isDigit c = true → F64ScratchAt blk S → P e off S →
      ∃ l' blk', ExS Gen.prog ⟨lc, m, false⟩ body .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧ l' 3 = some (.ptr pb (off + 1)) ∧
        F64ScratchAt blk' (step S c))
    (hPstep : ∀ (e : Nat) (off : Nat) (S : F64Sc) (c : UInt8),
      off < e → P e off S → isDigit c = true → P e (off + 1) (step S c)) :
    ∀ (cs : Bytes) (lc : Locals) (m : Mem) (pb sp e off : Nat)
      (S : F64Sc) (pblk blk : Block),
      lc 1 = some (.ptr pb e) → lc 2 = some (.ptr sp 0) →
      lc 3 = some (.ptr pb off) → m pb = some pblk → m sp = some blk →
      sp ≠ pb → e ≤ pblk.length → off ≤ e →
      cs = List.take (e - off) (List.drop off pblk) →
      F64ScratchAt blk S → P e off S →
      ∃ l' blk', ExS Gen.prog ⟨lc, m, false⟩ (.loop body .skip) .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb
          (off + (takeDigits (List.take (e - off) (List.drop off pblk))).1.length)) ∧
        F64ScratchAt blk'
          (foldStep step S (takeDigits (List.take (e - off) (List.drop off pblk))).1) := by
  intro cs
  induction cs with
  | nil =>
    intro lc m pb sp e off S pblk blk h1 h2 h3 hmP hmS hspne he ho hcs hAt hP
    have hlen := take_drop_length_eq pblk off e ho he
    have hzero : e - off = 0 := by
      have hlen' : (List.take (e - off) (List.drop off pblk)).length = e - off := hlen
      rw [← hcs] at hlen'
      simpa using hlen'.symm
    have hoe : off = e := by omega
    have h3e : lc 3 = some (.ptr pb e) := by simpa [hoe] using h3
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal false) :=
      evLoopCondEnd (lc := lc) (m := m) (pb := pb) (e := e) h3e h1
    have hbrk : ExS Gen.prog ⟨lc, m, false⟩ body .brk ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64LoopCond) (a := trueStmt) (b := .brk)
        (vc := boolVal false) (bc := false) hcondF (truthy_boolVal false)
        (ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      rw [hbodyEq]; exact h
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := body) (step := .skip) hbrk
    have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
    have htakeNil : List.take (e - off) (List.drop off pblk) = [] := hcs.symm
    refine ⟨lc, blk, ?_, rfl, rfl, ?_, ?_⟩
    · have htarget : ExS Gen.prog ⟨lc, m, false⟩ (.loop body .skip) .normal
          ⟨lc, m.upd sp blk, false⟩ := by simpa [hmu] using hloop
      simpa [htakeNil, takeDigits, foldStep] using htarget
    · simpa [htakeNil, takeDigits] using h3
    · simpa [htakeNil, takeDigits, foldStep] using hAt
  | cons c rest ih =>
    intro lc m pb sp e off S pblk blk h1 h2 h3 hmP hmS hspne he ho hcs hAt hP
    have hspne' : pb ≠ sp := fun h => hspne h.symm
    have hlen := take_drop_length_eq pblk off e ho he
    have hcslen : (c :: rest).length = e - off := by
      rw [hcs]; exact hlen
    simp only [List.length_cons] at hcslen
    have hlt : off < e := by omega
    have hdec := take_drop_cons_decomp pblk off e c rest hlt he hcs.symm
    obtain ⟨hbyte, hrest⟩ := hdec
    by_cases hdigc : isDigit c = true
    · -- digit: execute one body step and recurse
      obtain ⟨l', blk', hBody, hl1, hl2, hl3, hAt'⟩ :=
        hbodyDigit (lc := lc) (m := m) (pb := pb) (sp := sp) (pblk := pblk)
          (blk := blk) (e := e) (off := off) (S := S) (c := c)
          h1 h2 h3 hmP hmS hspne he hlt hbyte hdigc hAt hP
      have hP' : P e (off + 1) (step S c) := hPstep e off S c hlt hP hdigc
      have h1' : l' 1 = some (.ptr pb e) := by rw [hl1]; exact h1
      have h2' : l' 2 = some (.ptr sp 0) := by rw [hl2]; exact h2
      have hmP' : (m.upd sp blk') pb = some pblk := by
        simp [Mem.upd, hspne', hmP]
      have hmS' : (m.upd sp blk') sp = some blk' := by simp
      obtain ⟨l'', blk'', hLoop, hl1'', hl2'', hl3'', hAt''⟩ :=
        ih l' (m.upd sp blk') pb sp e (off + 1) (step S c) pblk blk'
          h1' h2' hl3 hmP' hmS' hspne he (by omega) hrest hAt' hP'
      have hStep := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := body) (step := .skip) (o := .normal)
        (s1 := ⟨l', m.upd sp blk', false⟩)
        (s2 := ⟨l', m.upd sp blk', false⟩)
        hBody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := ⟨l', m.upd sp blk', false⟩))
        hLoop
      have htake : List.take (e - off) (List.drop off pblk) = c :: rest := hcs.symm
      have h1 : (takeDigits (c :: rest)).1 = c :: (takeDigits rest).1 := by
        simp [takeDigits, hdigc]
      refine ⟨l'', blk'', ?_, ?_, ?_, ?_, ?_⟩
      · have htarget : ExS Gen.prog ⟨lc, m, false⟩ (.loop body .skip) .normal
            ⟨l'', m.upd sp blk'', false⟩ := by simpa using hStep
        exact htarget
      · rw [hl1'']; exact hl1
      · rw [hl2'']; exact hl2
      · have hp : l'' 3 = some (.ptr pb (off + 1 + (takeDigits rest).1.length)) := by
          have h := hl3''
          rw [← hrest] at h
          exact h
        rw [htake, h1, List.length_cons]
        rw [show off + ((takeDigits rest).1.length + 1) =
          off + 1 + (takeDigits rest).1.length by omega]
        exact hp
      · have hAtR := hAt''
        rw [← hrest] at hAtR
        rw [htake, h1]
        simpa [foldStep] using hAtR
    · -- non-digit: break with pointer unchanged
      have hdigFalse : isDigit c = false := by
        cases hb : isDigit c with
        | false => rfl
        | true => exact absurd hb hdigc
      have hcond0 := evLoopCondAt (lc := lc) (m := m) (pb := pb) (blk := e)
        (blkBlock := pblk) (off := off) (c := c) h3 h1 hmP
        (by omega) hlt hbyte
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ f64LoopCond (boolVal false) := by
        have h := hcond0
        rw [hdigFalse] at h
        exact h
      have hbrk : ExS Gen.prog ⟨lc, m, false⟩ body .brk ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64LoopCond) (a := trueStmt) (b := .brk)
          (vc := boolVal false) (bc := false) hcondF (truthy_boolVal false)
          (ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
        rw [hbodyEq]; exact h
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := body) (step := .skip) hbrk
      have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
      have htake : List.take (e - off) (List.drop off pblk) = c :: rest := hcs.symm
      have h1 : (takeDigits (c :: rest)).1 = [] := by
        simp [takeDigits, hdigFalse]
      have htake1 : (takeDigits (List.take (e - off) (List.drop off pblk))).1 = [] := by
        rw [htake, h1]
      refine ⟨lc, blk, ?_, rfl, rfl, ?_, ?_⟩
      · have htarget : ExS Gen.prog ⟨lc, m, false⟩ (.loop body .skip) .normal
            ⟨lc, m.upd sp blk, false⟩ := by simpa [hmu] using hloop
        simpa [htake1, takeDigits, foldStep] using htarget
      · simpa [htake1, Nat.add_zero] using h3
      · have hAtT : F64ScratchAt blk (foldStep step S (takeDigits (List.take (e - off) (List.drop off pblk))).1) := by
          rw [htake1]
          simp [foldStep]
          exact hAt
        exact hAtT

theorem f64_digit_loop_exs
    (body trueStmt : Stmt) (step : F64Sc → UInt8 → F64Sc)
    (P : Nat → Nat → F64Sc → Prop)
    (hbodyEq : body = .ite f64LoopCond trueStmt .brk)
    (hbodyDigit : ∀ {lc : Locals} {m : Mem} {pb sp : Nat} {pblk blk : Block}
        {e off : Nat} {S : F64Sc} {c : UInt8},
      lc 1 = some (.ptr pb e) → lc 2 = some (.ptr sp 0) →
      lc 3 = some (.ptr pb off) → m pb = some pblk → m sp = some blk →
      sp ≠ pb → e ≤ pblk.length → off < e → pblk[off]? = some c →
      isDigit c = true → F64ScratchAt blk S → P e off S →
      ∃ l' blk', ExS Gen.prog ⟨lc, m, false⟩ body .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧ l' 3 = some (.ptr pb (off + 1)) ∧
        F64ScratchAt blk' (step S c))
    (hPstep : ∀ (e : Nat) (off : Nat) (S : F64Sc) (c : UInt8),
      off < e → P e off S → isDigit c = true → P e (off + 1) (step S c))
    (lc : Locals) (m : Mem) (pb sp e off : Nat)
    (S : F64Sc) (pblk blk : Block)
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb off)) (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (ho : off ≤ e)
    (hAt : F64ScratchAt blk S) (hP : P e off S) :
    ∃ l' blk', ExS Gen.prog ⟨lc, m, false⟩ (.loop body .skip) .normal
        ⟨l', m.upd sp blk', false⟩ ∧
      l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
      l' 3 = some (.ptr pb
        (off + (takeDigits (List.take (e - off) (List.drop off pblk))).1.length)) ∧
      F64ScratchAt blk'
        (foldStep step S (takeDigits (List.take (e - off) (List.drop off pblk))).1) :=
  f64_digit_loop_exs_aux body trueStmt step P hbodyEq hbodyDigit hPstep
    (List.take (e - off) (List.drop off pblk)) lc m pb sp e off S pblk blk
    h1 h2 h3 hmP hmS hspne he ho rfl hAt hP


def f64IntTrue : Stmt :=
  .seq (f64StoreI64E 3040 (f64IncI64Expr 3040))
    (.seq (.ite f64SeenZeroCond f64SetSeen
      (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz)) f64AdvP)

theorem f64IntDigitBody_eq :
    f64IntDigitBody = .ite f64LoopCond f64IntTrue .brk := rfl

def f64FracTrue : Stmt :=
  .seq
    (.ite f64SeenZeroCond
      (.ite f64ByteEq48 (f64StoreI64E 3048 (f64IncI64Expr 3048)) f64SetSeen)
      (.ite f64NDigLt800 f64CaptureDigit f64StickyIfNz))
    f64AdvP

theorem f64FracDigitBody_eq :
    f64FracDigitBody = .ite f64LoopCond f64FracTrue .brk := rfl

def f64ExpTrue : Stmt :=
  .seq (.set 4 f64ExpDExpr)
    (.seq (.ite f64ExpLtSat (.ite f64ExpOver f64StoreSat f64StoreExpUpdate) .skip) f64AdvP)

theorem f64ExpDigitBody_eq :
    f64ExpDigitBody = .ite f64LoopCond f64ExpTrue .brk := rfl

theorem F64Sc.stepInt_intCount (S : F64Sc) (c : UInt8) :
    (F64Sc.stepInt S c).intCount = S.intCount + 1 := by
  unfold F64Sc.stepInt
  dsimp only
  by_cases h1 : (S.setField .intCount (S.intCount + 1)).seen = 0
  · rw [if_pos h1]; simp [F64Sc.pushDigit, F64Sc.setField]
  · rw [if_neg h1]
    by_cases h2 : (S.setField .intCount (S.intCount + 1)).ndig < 800
    · rw [if_pos h2]; simp [F64Sc.pushDigit, F64Sc.setField]
    · rw [if_neg h2]
      by_cases h3 : c.toNat ≠ 48
      · rw [if_pos h3]; simp [F64Sc.setField]
      · rw [if_neg h3]; simp [F64Sc.setField]

theorem F64Sc.stepFrac_leadZeros_le (S : F64Sc) (c : UInt8) :
    (F64Sc.stepFrac S c).leadZeros = S.leadZeros ∨
      (F64Sc.stepFrac S c).leadZeros = S.leadZeros + 1 := by
  unfold F64Sc.stepFrac
  by_cases h1 : S.seen = 0
  · rw [if_pos h1]
    by_cases h2 : c.toNat = 48
    · rw [if_pos h2]; right; simp [F64Sc.setField]
    · rw [if_neg h2]; left; simp [F64Sc.pushDigit, F64Sc.setField]
  · rw [if_neg h1]
    by_cases h2 : S.ndig < 800
    · rw [if_pos h2]; left; simp [F64Sc.pushDigit]
    · rw [if_neg h2]
      by_cases h3 : c.toNat ≠ 48
      · rw [if_pos h3]; left; simp [F64Sc.setField]
      · rw [if_neg h3]; left; rfl


theorem evByteLt {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .lt k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) < (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_lt_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evByteGt {lc : Locals} {m : Mem} {pb off k : Nat} {blk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c)
    (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .gt k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) > (k : Int)))) := by
  have h := EvE.bin (evLoadByteP h3 hm ho hc) (EvE.const _)
    (evalBin_gt_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  simpa [f64ByteCmp, toInt_i32_lit k hk] using h

theorem evPtrLtP {lc : Locals} {m : Mem} {pb o e : Nat}
    (h3 : lc 3 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal (decide (o < e))) := by
  have h := evPtrLt (s := ⟨lc, m, false⟩) (EvE.var h3) (EvE.var h1)
  simpa [f64PtrLtP] using h

theorem evPtrGeP {lc : Locals} {m : Mem} {pb o e : Nat}
    (h3 : lc 3 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨lc, m, false⟩ f64PtrGeP (boolVal (decide (o ≥ e))) := by
  have h := evPtrGe (s := ⟨lc, m, false⟩) (EvE.var h3) (EvE.var h1)
  simpa [f64PtrGeP] using h

theorem badByte_bool (c : UInt8) :
    ((decide (IntTy.i32.toInt (byteI32 c) < (48 : Int))) ||
     (decide (IntTy.i32.toInt (byteI32 c) > (57 : Int)))) =
      decide (c.toNat < 48 ∨ c.toNat > 57) := by
  rw [byteI32_toInt]
  have hcl := UInt8.toNat_lt c
  by_cases hc : c.toNat < 128
  · simp only [hc, if_true]
    by_cases h1 : c.toNat < 48
    · have h1i : ((c.toNat : Int) < 48) := by omega
      simp [h1, h1i]
    · have h1i : ¬ ((c.toNat : Int) < 48) := by omega
      by_cases h2 : c.toNat > 57
      · have h2i : ((c.toNat : Int) > 57) := by omega
        have h11 : c.toNat < 48 ∨ c.toNat > 57 := Or.inr h2
        simp [h1, h2, h1i, h2i, h11]
      · have h2i : ¬ ((c.toNat : Int) > 57) := by omega
        have h11 : ¬ (c.toNat < 48 ∨ c.toNat > 57) := by omega
        simp [h1, h2, h1i, h2i, h11]
  · simp only [hc, if_false]
    have hlow : ((c.toNat : Int) - 256 < 48) := by omega
    have hhigh : ¬ ((c.toNat : Int) - 256 > 57) := by omega
    have hright : c.toNat < 48 ∨ c.toNat > 57 := by omega
    simp [hlow, hhigh, hright]

theorem evBadDigitCondGe {lc : Locals} {m : Mem} {pb off e : Nat}
    (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb e))
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) := by
  have hptr : EvE Gen.prog ⟨lc, m, false⟩ f64PtrGeP (boolVal true) := by
    have h := evPtrGeP (m := m) h3 h1
    simpa [hge] using h
  have hleft : EvE Gen.prog ⟨lc, m, false⟩
      (.lor f64PtrGeP (f64ByteCmp .lt 48)) (boolVal true) :=
    EvE.lor_true (b := f64ByteCmp .lt 48) hptr (truthy_boolVal true)
  have houter : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) :=
    EvE.lor_true (b := f64ByteCmp .gt 57) hleft (truthy_boolVal true)
  simpa [f64BadDigitCond] using houter

theorem evBadDigitCondAt {lc : Locals} {m : Mem} {pb off e : Nat}
    {pblk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb e))
    (hm : m pb = some pblk) (he : e ≤ pblk.length) (hlt : off < e)
    (hc : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond
      (boolVal (decide (c.toNat < 48 ∨ c.toNat > 57))) := by
  have ho : off < pblk.length := by omega
  have hptrF : EvE Gen.prog ⟨lc, m, false⟩ f64PtrGeP (boolVal false) := by
    have h := evPtrGeP (m := m) h3 h1
    have hnot : ¬ (off ≥ e) := by omega
    simpa [hnot] using h
  have hltE := evByteLt (lc := lc) (m := m) (pb := pb) (off := off)
    (k := 48) (blk := pblk) (c := c) h3 hm ho hc (by decide)
  have hgtE := evByteGt (lc := lc) (m := m) (pb := pb) (off := off)
    (k := 57) (blk := pblk) (c := c) h3 hm ho hc (by decide)
  by_cases hb1 : IntTy.i32.toInt (byteI32 c) < (48 : Int)
  · have hltT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .lt 48) (boolVal true) := by
      simpa [hb1] using hltE
    have hinner : EvE Gen.prog ⟨lc, m, false⟩
        (.lor f64PtrGeP (f64ByteCmp .lt 48)) (boolVal true) :=
      EvE.lor_false hptrF (truthy_boolVal false) hltT (truthy_boolVal true)
    have houter : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) :=
      EvE.lor_true (b := f64ByteCmp .gt 57) hinner (truthy_boolVal true)
    have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = true := by
      rw [← badByte_bool]; simp [hb1]
    simpa [f64BadDigitCond, hR] using houter
  · have hltF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .lt 48) (boolVal false) := by
      have hb1' : ¬ (IntTy.i32.toInt (byteI32 c) < (48 : Int)) := hb1
      simpa [hb1'] using hltE
    have hinner : EvE Gen.prog ⟨lc, m, false⟩
        (.lor f64PtrGeP (f64ByteCmp .lt 48)) (boolVal false) :=
      EvE.lor_false hptrF (truthy_boolVal false) hltF (truthy_boolVal false)
    by_cases hb2 : IntTy.i32.toInt (byteI32 c) > (57 : Int)
    · have hgtT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .gt 57) (boolVal true) := by
        simpa [hb2] using hgtE
      have houter : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) :=
        EvE.lor_false hinner (truthy_boolVal false) hgtT (truthy_boolVal true)
      have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = true := by
        rw [← badByte_bool]; simp [hb1, hb2]
      simpa [f64BadDigitCond, hR] using houter
    · have hgtF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .gt 57) (boolVal false) := by
        have hb2' : ¬ (IntTy.i32.toInt (byteI32 c) > (57 : Int)) := hb2
        simpa [hb2'] using hgtE
      have houter : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal false) :=
        EvE.lor_false hinner (truthy_boolVal false) hgtF (truthy_boolVal false)
      have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = false := by
        rw [← badByte_bool]; simp [hb1, hb2]
      simpa [f64BadDigitCond, hR] using houter


@[simp] theorem F64Sc.setField_expSign_self (S : F64Sc) :
    S.setField .expSign S.expSign = S := by cases S; rfl

theorem take_drop_after_takeDigits (blk : Block) (p e : Nat)
    (hp : p ≤ e) (he : e ≤ blk.length) :
    let ds := List.take (e - p) (List.drop p blk)
    List.take (e - (p + (takeDigits ds).1.length))
        (List.drop (p + (takeDigits ds).1.length) blk) = (takeDigits ds).2 := by
  intro ds
  let digits : Bytes := (takeDigits ds).1
  let rem : Bytes := (takeDigits ds).2
  have htd : ds = digits ++ rem := takeDigits_append ds
  have hlen : ds.length = e - p := take_drop_length_eq blk p e hp he
  have hremLen : rem.length = e - p - digits.length := by
    have h := congrArg List.length htd
    simp only [List.length_append] at h
    omega
  have htake_drop : List.drop p blk = ds ++ List.drop e blk := by
    have h1 := List.take_append_drop (e - p) (List.drop p blk)
    have h2 : List.drop (e - p) (List.drop p blk) = List.drop e blk := by
      rw [List.drop_drop]
      have : p + (e - p) = e := by omega
      rw [this]
    rw [← h1, h2]
  have hdrop2 : List.drop (p + digits.length) blk =
      rem ++ List.drop e blk := by
    rw [← List.drop_drop, htake_drop]
    calc List.drop digits.length (ds ++ List.drop e blk)
        = List.drop digits.length ((digits ++ rem) ++ List.drop e blk) := by rw [htd]
      _ = List.drop digits.length (digits ++ (rem ++ List.drop e blk)) := by
          rw [List.append_assoc]
      _ = rem ++ List.drop e blk := by rw [List.drop_left]
  change List.take (e - (p + digits.length)) (List.drop (p + digits.length) blk) = rem
  have htake : e - (p + digits.length) = rem.length := by omega
  rw [htake, hdrop2]
  simp

def expSignWordOf : Option Bool → Nat
  | some false => 4294967295
  | _ => 1

def expMagOf : Option Bytes → Nat
  | none => 0
  | some ds => min (digitsToNat ds) f64SAT

def ExpPhase (S S' : F64Sc) (sgn : Option Bool) (ed : Option Bytes) : Prop :=
  S' = (S.setField .expSign (expSignWordOf sgn)).setField .expMag (expMagOf ed)

def TailState (S S' : F64Sc) (frac : Option Bytes) (sgn : Option Bool)
    (ed : Option Bytes) : Prop :=
  let Sf := match frac with
    | none => S
    | some ds => foldStep F64Sc.stepFrac S ds
  ExpPhase Sf S' sgn ed

def f64ScanBadStmt : Stmt := .ite f64BadDigitCond (f64Ret 0) .skip
def f64ScanExpDigits : Stmt := .seq f64ScanBadStmt Gen.tg3json__f64_scan_loop2
def f64ScanFracDigits : Stmt := .seq f64ScanBadStmt Gen.tg3json__f64_scan_loop1

def f64ExpSignExpr : Expr :=
  .cond (f64ByteCmp .eq 45)
    (.un .neg ⟨32, true⟩ (f64C32 1)) (f64C32 1)

def f64StoreExpSign : Stmt :=
  .store (.int ⟨32, true⟩) (f64Fld 3036) f64ExpSignExpr

def f64ScanExpSignStmt : Stmt :=
  .ite f64ExpSignCond (.seq f64StoreExpSign f64AdvP) .skip

def f64ScanExpBranch : Stmt :=
  .seq f64AdvP (.seq f64ScanExpSignStmt f64ScanExpDigits)

def f64ScanExpStmt : Stmt :=
  .ite f64ExpCond f64ScanExpBranch .skip

def f64ScanFinal : Stmt :=
  .seq (.ite f64PtrNeP (f64Ret 0) .skip) (f64Ret 1)

def f64ScanAfterDot : Stmt :=
  .seq f64ScanExpStmt f64ScanFinal

def f64ScanFracBranch : Stmt :=
  .seq f64AdvP f64ScanFracDigits

def f64ScanTail : Stmt :=
  .seq (.ite f64DotCond f64ScanFracBranch .skip) f64ScanAfterDot


theorem f64_final_check_exs
    {lc : Locals} {m : Mem} {pb sp e p : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hp : p ≤ e) (hAt : F64ScratchAt blk S) :
    if p = e then
      ∃ l', ExS Gen.prog ⟨lc, m, false⟩ f64ScanFinal
        (.ret (some (.int IntTy.i32 1))) ⟨l', m, false⟩ ∧ l' = lc
    else
      ∃ l', ExS Gen.prog ⟨lc, m, false⟩ f64ScanFinal
        (.ret (some (.int IntTy.i32 0))) ⟨l', m, false⟩ ∧ l' = lc := by
  by_cases hpe : p = e
  · rw [if_pos hpe]
    have hptr : EvE Gen.prog ⟨lc, m, false⟩ f64PtrNeP (boolVal false) := by
      have h := evPtrNe (lc := lc) (m := m) (pb := pb) (o := p) (e := e) h3 h1
      have hnot : ¬ (p ≠ e) := fun h => h hpe
      simpa [f64PtrNeP, hnot] using h
    have hskip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite f64PtrNeP (f64Ret 0) .skip) .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64PtrNeP) (a := f64Ret 0) (b := .skip)
        (vc := boolVal false) (bc := false) hptr (truthy_boolVal false)
        (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
      simpa using h
    have hret1 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 1)
        (.ret (some (.int IntTy.i32 1))) ⟨lc, m, false⟩ := by
      have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
      simpa [f64Ret, f64C32, IntTy.i32] using h
    have hwhole := ExS.seq hskip hret1
    exact ⟨lc, by simpa [f64ScanFinal] using hwhole, rfl⟩
  · rw [if_neg hpe]
    have hptr : EvE Gen.prog ⟨lc, m, false⟩ f64PtrNeP (boolVal (decide (p ≠ e))) := by
      simpa [f64PtrNeP] using
        evPtrNe (lc := lc) (m := m) (pb := pb) (o := p) (e := e) h3 h1
    have hne : decide (p ≠ e) = true := decide_eq_true hpe
    have hptrT : EvE Gen.prog ⟨lc, m, false⟩ f64PtrNeP (boolVal true) := by
      simpa [hne] using hptr
    have hret0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
      simpa [f64Ret, f64C32, IntTy.i32] using h
    have hiteRet : ExS Gen.prog ⟨lc, m, false⟩
        (.ite f64PtrNeP (f64Ret 0) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64PtrNeP) (a := f64Ret 0) (b := .skip)
        (vc := boolVal true) (bc := true) hptrT (truthy_boolVal true) hret0
      simpa using h
    have hwhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := .ite f64PtrNeP (f64Ret 0) .skip) (b := f64Ret 1) hiteRet
    exact ⟨lc, by simpa [f64ScanFinal] using hwhole, rfl⟩


theorem foldStep_stepFrac_DigWf {S : F64Sc} (h : S.DigWf) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).DigWf := by
  induction ds generalizing S with
  | nil => simpa [foldStep] using h
  | cons c cs ih =>
    dsimp only [foldStep]
    exact ih (h.stepFrac c)

theorem f64_exp_digits_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hExpMag : S.expMag = 0) :
    let ds := List.take (e - p) (List.drop p pblk)
    if (takeDigits ds).1 = [] then
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    else
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb (p + (takeDigits ds).1.length)) ∧
        F64ScratchAt blk' S' ∧
        S' = S.setField .expMag (min (digitsToNat (takeDigits ds).1) f64SAT) := by
  intro ds
  have hspne' : pb ≠ sp := fun h => hspne h.symm
  by_cases hpe : p = e
  · -- empty suffix
    subst hpe
    have hdsnil : ds = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hl := take_drop_length_eq pblk p p (by omega) he
      simpa [ds] using hl
    have htd : (takeDigits ds).1 = [] := by simp [hdsnil, takeDigits]
    rw [if_pos htd]
    have hbad := evBadDigitCondGe (lc := lc) (m := m) (pb := pb) (off := p) (e := p)
      h3 h1 (by omega)
    have hbadT : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) := hbad
    have hret0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
      simpa [f64Ret, f64C32, IntTy.i32] using h
    have hbadStmt : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
        (vc := boolVal true) (bc := true) hbadT (truthy_boolVal true) hret0
      simpa [f64ScanBadStmt] using h
    have hwhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := f64ScanBadStmt) (b := Gen.tg3json__f64_scan_loop2) hbadStmt
    have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
    exact ⟨lc, blk, S, by simpa [f64ScanExpDigits, hmu] using hwhole, hAt⟩
  · have hlt : p < e := by omega
    have hpblk : p < pblk.length := by omega
    let c : UInt8 := pblk[p]'hpblk
    have hc : pblk[p]? = some c := List.getElem?_eq_getElem hpblk
    have hslice := sw_slice_step pblk p e hlt he c hc
    have hds : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := by
      simpa [ds] using hslice
    by_cases hdig : isDigit c = true
    · -- digit run
      have htd : (takeDigits ds).1 = c :: (takeDigits (List.take (e - (p + 1)) (List.drop (p + 1) pblk))).1 := by
        rw [hds]; simp [takeDigits, hdig]
      have hne : (takeDigits ds).1 ≠ [] := by rw [htd]; simp
      rw [if_neg hne]
      -- bad digit condition is false
      have hbadE := evBadDigitCondAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
        (pblk := pblk) (c := c) h3 h1 hmP he hlt hc
      have hdigSpec := isDigit_spec hdig
      have hbadFalse : ¬ (c.toNat < 48 ∨ c.toNat > 57) := by omega
      have hbadF : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal false) := by
        have h := hbadE
        simp [hbadFalse] at h
        exact h
      have hskip : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt .normal
          ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
          (vc := boolVal false) (bc := false) hbadF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
        simpa [f64ScanBadStmt] using h
      -- loop2 via generic loop
      let P : Nat → Nat → F64Sc → Prop := fun _ _ _ => True
      have hbodyDigit : ∀ {lc0 : Locals} {m0 : Mem} {pb0 sp0 : Nat}
          {pblk0 blk0 : Block} {e0 off : Nat} {S0 : F64Sc} {c0 : UInt8},
          lc0 1 = some (.ptr pb0 e0) → lc0 2 = some (.ptr sp0 0) →
          lc0 3 = some (.ptr pb0 off) → m0 pb0 = some pblk0 → m0 sp0 = some blk0 →
          sp0 ≠ pb0 → e0 ≤ pblk0.length → off < e0 → pblk0[off]? = some c0 →
          isDigit c0 = true → F64ScratchAt blk0 S0 → P e0 off S0 →
          ∃ l' blk', ExS Gen.prog ⟨lc0, m0, false⟩ f64ExpDigitBody .normal
              ⟨l', m0.upd sp0 blk', false⟩ ∧
            l' 1 = lc0 1 ∧ l' 2 = lc0 2 ∧ l' 3 = some (.ptr pb0 (off + 1)) ∧
            F64ScratchAt blk' (F64Sc.stepExp S0 c0) := by
        intro lc0 m0 pb0 sp0 pblk0 blk0 e0 off S0 c0 h1 h2 h3 hmP hmS hspne he hoff
          hbyte hdigc hAt0 hP0
        obtain ⟨blk', hEx, hAt'⟩ := f64ExpDigitBody_exs (lc := lc0) (m := m0)
          (sp := sp0) (pb := pb0) (pblk := pblk0) (blk := blk0) (e := e0) (off := off)
          (S := S0) (c := c0) h1 h2 h3 hmP hmS hspne he hoff hbyte hdigc hAt0
        let l' : Locals := (lc0.upd 4 (.int IntTy.u64 (digitVal c0))).upd 3 (.ptr pb0 (off + 1))
        refine ⟨l', blk', ?_, ?_, ?_, ?_, ?_⟩
        · simpa [l'] using hEx
        · simp [l', Locals.upd]
        · simp [l', Locals.upd]
        · simp [l', Locals.upd]
        · exact hAt'
      have hPstep : ∀ (e0 : Nat) (off : Nat) (S0 : F64Sc) (c0 : UInt8),
          off < e0 → P e0 off S0 → isDigit c0 = true →
            P e0 (off + 1) (F64Sc.stepExp S0 c0) := by
        intro _ _ _ _ _ _ _; trivial
      have hloop := f64_digit_loop_exs (body := f64ExpDigitBody) (trueStmt := f64ExpTrue)
        (step := F64Sc.stepExp) (P := P) f64ExpDigitBody_eq hbodyDigit hPstep
        (lc := lc) (m := m) (pb := pb) (sp := sp) (e := e) (off := p) (S := S)
        (pblk := pblk) (blk := blk) h1 h2 h3 hmP hmS hspne he (by omega) hAt (by trivial)
      obtain ⟨l2, blk2, hLoopEx, hl21, hl22, hl23, hAt2⟩ := hloop
      have hLoopEx' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan_loop2 .normal
          ⟨l2, m.upd sp blk2, false⟩ := by simpa [f64_loop2_eq] using hLoopEx
      have hwholeRaw := ExS.seq hskip hLoopEx'
      have hwhole : ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits .normal
          ⟨l2, m.upd sp blk2, false⟩ := by
        simpa [f64ScanExpDigits] using hwholeRaw
      have hdigsOk : ∀ b ∈ (takeDigits ds).1, isDigit b = true := takeDigits_digits ds
      have hle0 : S.expMag ≤ f64SAT := by omega
      have hform := foldStep_stepExp_form S (takeDigits ds).1 hle0 hdigsOk
      have hStateEq : foldStep F64Sc.stepExp S (takeDigits ds).1 =
          S.setField .expMag (min (digitsToNat (takeDigits ds).1) f64SAT) := by
        rw [hform]
        congr 2
        rw [hExpMag]
        simp
      refine ⟨l2, blk2, foldStep F64Sc.stepExp S (takeDigits ds).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hwhole
      · exact hl21
      · exact hl22
      · have hp2 := hl23
        simpa [ds] using hp2
      · have hAt2' : F64ScratchAt blk2
            (foldStep F64Sc.stepExp S (takeDigits ds).1) := by simpa [ds] using hAt2
        simpa [hStateEq] using hAt2'
      · simpa [hStateEq]
    · -- non-digit: return 0
      have hdigFalse : isDigit c = false := by
        cases h : isDigit c with
        | false => rfl
        | true => exact absurd h hdig
      have htd : (takeDigits ds).1 = [] := by
        rw [hds]; simp [takeDigits, hdigFalse]
      rw [if_pos htd]
      have hbadE := evBadDigitCondAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
        (pblk := pblk) (c := c) h3 h1 hmP he hlt hc
      have hnotDigit : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
        have h1' : isDigit c ≠ true := by simp [hdigFalse]
        simpa [isDigit] using h1'
      have hbadTrue : c.toNat < 48 ∨ c.toNat > 57 := by omega
      have hbadT : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) := by
        have h := hbadE
        simp [hbadTrue] at h
        exact h
      have hret0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
        simpa [f64Ret, f64C32, IntTy.i32] using h
      have hbadStmt : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
          (vc := boolVal true) (bc := true) hbadT (truthy_boolVal true) hret0
        simpa [f64ScanBadStmt] using h
      have hwhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := f64ScanBadStmt) (b := Gen.tg3json__f64_scan_loop2) hbadStmt
      have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
      exact ⟨lc, blk, S, by simpa [f64ScanExpDigits, hmu] using hwhole, hAt⟩


theorem f64_frac_digits_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hdwf : S.DigWf)
    (hlead : S.leadZeros + (e - p) ≤ 9223372036854775807) :
    let ds := List.take (e - p) (List.drop p pblk)
    if (takeDigits ds).1 = [] then
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanFracDigits
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    else
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanFracDigits .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb (p + (takeDigits ds).1.length)) ∧
        F64ScratchAt blk' S' ∧
        S' = foldStep F64Sc.stepFrac S (takeDigits ds).1 ∧ S'.DigWf := by
  intro ds
  have hspne' : pb ≠ sp := fun h => hspne h.symm
  by_cases hpe : p = e
  · subst hpe
    have hdsnil : ds = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hl := take_drop_length_eq pblk p p (by omega) he
      simpa [ds] using hl
    have htd : (takeDigits ds).1 = [] := by simp [hdsnil, takeDigits]
    rw [if_pos htd]
    have hbad := evBadDigitCondGe (lc := lc) (m := m) (pb := pb) (off := p) (e := p)
      h3 h1 (by omega)
    have hret0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
      simpa [f64Ret, f64C32, IntTy.i32] using h
    have hbadStmt : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
        (vc := boolVal true) (bc := true) hbad (truthy_boolVal true) hret0
      simpa [f64ScanBadStmt] using h
    have hwhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := f64ScanBadStmt) (b := Gen.tg3json__f64_scan_loop1) hbadStmt
    have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
    exact ⟨lc, blk, S, by simpa [f64ScanFracDigits, hmu] using hwhole, hAt⟩
  · have hlt : p < e := by omega
    have hpblk : p < pblk.length := by omega
    let c : UInt8 := pblk[p]'hpblk
    have hc : pblk[p]? = some c := List.getElem?_eq_getElem hpblk
    have hslice := sw_slice_step pblk p e hlt he c hc
    have hds : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := by
      simpa [ds] using hslice
    by_cases hdig : isDigit c = true
    · -- digit run
      have htd : (takeDigits ds).1 = c :: (takeDigits (List.take (e - (p + 1)) (List.drop (p + 1) pblk))).1 := by
        rw [hds]; simp [takeDigits, hdig]
      have hne : (takeDigits ds).1 ≠ [] := by rw [htd]; simp
      rw [if_neg hne]
      have hbadE := evBadDigitCondAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
        (pblk := pblk) (c := c) h3 h1 hmP he hlt hc
      have hdigSpec := isDigit_spec hdig
      have hbadFalse : ¬ (c.toNat < 48 ∨ c.toNat > 57) := by omega
      have hbadF : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal false) := by
        have h := hbadE
        simp [hbadFalse] at h
        exact h
      have hskip : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt .normal
          ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
          (vc := boolVal false) (bc := false) hbadF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
        simpa [f64ScanBadStmt] using h
      let P : Nat → Nat → F64Sc → Prop := fun e0 off S0 =>
        S0.DigWf ∧ (off < e0 → S0.leadZeros + (e0 - off) ≤ 9223372036854775807)
      have hbodyDigit : ∀ {lc0 : Locals} {m0 : Mem} {pb0 sp0 : Nat}
          {pblk0 blk0 : Block} {e0 off : Nat} {S0 : F64Sc} {c0 : UInt8},
          lc0 1 = some (.ptr pb0 e0) → lc0 2 = some (.ptr sp0 0) →
          lc0 3 = some (.ptr pb0 off) → m0 pb0 = some pblk0 → m0 sp0 = some blk0 →
          sp0 ≠ pb0 → e0 ≤ pblk0.length → off < e0 → pblk0[off]? = some c0 →
          isDigit c0 = true → F64ScratchAt blk0 S0 → P e0 off S0 →
          ∃ l' blk', ExS Gen.prog ⟨lc0, m0, false⟩ f64FracDigitBody .normal
              ⟨l', m0.upd sp0 blk', false⟩ ∧
            l' 1 = lc0 1 ∧ l' 2 = lc0 2 ∧ l' 3 = some (.ptr pb0 (off + 1)) ∧
            F64ScratchAt blk' (F64Sc.stepFrac S0 c0) := by
        intro lc0 m0 pb0 sp0 pblk0 blk0 e0 off S0 c0 h1 h2 h3 hmP hmS hspne he0 hoff
          hbyte hdigc hAt0 hP0
        obtain ⟨hwf0, hleadP⟩ := hP0
        have hlead0 : S0.leadZeros < 9223372036854775807 := by
          have := hleadP hoff; omega
        obtain ⟨blk', hEx, hAt'⟩ := f64FracDigitBody_exs (lc := lc0) (m := m0)
          (sp := sp0) (pb := pb0) (pblk := pblk0) (blk := blk0) (e := e0) (off := off)
          (S := S0) (c := c0) h1 h2 h3 hmP hmS hspne he0 hoff hbyte hdigc hAt0 hwf0 hlead0
        let l' : Locals := lc0.upd 3 (.ptr pb0 (off + 1))
        refine ⟨l', blk', ?_, ?_, ?_, ?_, ?_⟩
        · simpa [l'] using hEx
        · simp [l']
        · simp [l']
        · simp [l']
        · exact hAt'
      have hPstep : ∀ (e0 : Nat) (off : Nat) (S0 : F64Sc) (c0 : UInt8),
          off < e0 → P e0 off S0 → isDigit c0 = true →
            P e0 (off + 1) (F64Sc.stepFrac S0 c0) := by
        intro e0 off S0 c0 hlt0 hP0 hdigc
        obtain ⟨hwf0, hleadP⟩ := hP0
        constructor
        · exact hwf0.stepFrac c0
        · intro hoff1
          have hbound := hleadP hlt0
          have hle := F64Sc.stepFrac_leadZeros_le S0 c0
          have hle' : (F64Sc.stepFrac S0 c0).leadZeros ≤ S0.leadZeros + 1 := by
            rcases hle with h | h <;> omega
          omega
      have hinitP : P e p S := by
        constructor
        · exact hdwf
        · intro hltp; exact hlead
      have hloop := f64_digit_loop_exs (body := f64FracDigitBody) (trueStmt := f64FracTrue)
        (step := F64Sc.stepFrac) (P := P) f64FracDigitBody_eq hbodyDigit hPstep
        (lc := lc) (m := m) (pb := pb) (sp := sp) (e := e) (off := p) (S := S)
        (pblk := pblk) (blk := blk) h1 h2 h3 hmP hmS hspne he (by omega) hAt hinitP
      obtain ⟨l2, blk2, hLoopEx, hl21, hl22, hl23, hAt2⟩ := hloop
      have hLoopEx' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan_loop1 .normal
          ⟨l2, m.upd sp blk2, false⟩ := by simpa [f64_loop1_eq] using hLoopEx
      have hwholeRaw := ExS.seq hskip hLoopEx'
      have hwhole : ExS Gen.prog ⟨lc, m, false⟩ f64ScanFracDigits .normal
          ⟨l2, m.upd sp blk2, false⟩ := by
        simpa [f64ScanFracDigits] using hwholeRaw
      have hStateEq : foldStep F64Sc.stepFrac S (takeDigits ds).1 =
          foldStep F64Sc.stepFrac S (takeDigits ds).1 := rfl
      have hdwf' : (foldStep F64Sc.stepFrac S (takeDigits ds).1).DigWf :=
        foldStep_stepFrac_DigWf hdwf _
      refine ⟨l2, blk2, foldStep F64Sc.stepFrac S (takeDigits ds).1, hwhole,
        hl21, hl22, ?_, ?_, rfl, hdwf'⟩
      · simpa [ds] using hl23
      · have hAt2' : F64ScratchAt blk2
            (foldStep F64Sc.stepFrac S (takeDigits ds).1) := by simpa [ds] using hAt2
        exact hAt2'
    · -- non-digit: return 0
      have hdigFalse : isDigit c = false := by
        cases h : isDigit c with
        | false => rfl
        | true => exact absurd h hdig
      have htd : (takeDigits ds).1 = [] := by
        rw [hds]; simp [takeDigits, hdigFalse]
      rw [if_pos htd]
      have hbadE := evBadDigitCondAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
        (pblk := pblk) (c := c) h3 h1 hmP he hlt hc
      have hnotDigit : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
        have h1' : isDigit c ≠ true := by simp [hdigFalse]
        simpa [isDigit] using h1'
      have hbadTrue : c.toNat < 48 ∨ c.toNat > 57 := by omega
      have hbadT : EvE Gen.prog ⟨lc, m, false⟩ f64BadDigitCond (boolVal true) := by
        have h := hbadE
        simp [hbadTrue] at h
        exact h
      have hret0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
        simpa [f64Ret, f64C32, IntTy.i32] using h
      have hbadStmt : ExS Gen.prog ⟨lc, m, false⟩ f64ScanBadStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64BadDigitCond) (a := f64Ret 0) (b := .skip)
          (vc := boolVal true) (bc := true) hbadT (truthy_boolVal true) hret0
        simpa [f64ScanBadStmt] using h
      have hwhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := f64ScanBadStmt) (b := Gen.tg3json__f64_scan_loop1) hbadStmt
      have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
      exact ⟨lc, blk, S, by simpa [f64ScanFracDigits, hmu] using hwhole, hAt⟩


theorem evExpSignExpr {lc : Locals} {m : Mem} {pb p : Nat} {pblk : Block} {c : UInt8}
    (h3 : lc 3 = some (.ptr pb p)) (hm : m pb = some pblk)
    (ho : p < pblk.length) (hc : pblk[p]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ f64ExpSignExpr
      (.int IntTy.i32 (if c = 0x2D then 4294967295 else 1)) := by
  have hEq := evByteEqNat (lc := lc) (m := m) (pb := pb) (off := p)
    (blk := pblk) (c := c) h3 hm ho hc 45 (by decide)
  by_cases hc45 : c = 0x2D
  · have hn : c.toNat = 45 := by simp [hc45]
    have hEqT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq 45) (boolVal true) := by
      simpa [hn] using hEq
    have hneg : EvE Gen.prog ⟨lc, m, false⟩
        (.un .neg ⟨32, true⟩ (f64C32 1)) (.int IntTy.i32 4294967295) := by
      have h := EvE.un (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
        evalUn_neg_i32_one
      simpa [f64C32, IntTy.i32] using h
    have hcond := EvE.cond (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := .un .neg ⟨32, true⟩ (f64C32 1)) (b := f64C32 1)
      (vc := boolVal true) (bc := true) hEqT (truthy_boolVal true) hneg
    simpa [f64ExpSignExpr, hc45] using hcond
  · have hn : c.toNat ≠ 45 := by
      intro h
      apply hc45
      apply UInt8.toNat_inj.mp
      simpa using h
    have hEqF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq 45) (boolVal false) := by
      have h : decide (c.toNat = 45) = false := by simp [hn]
      simpa [h] using hEq
    have hc1 : EvE Gen.prog ⟨lc, m, false⟩ (f64C32 1) (.int IntTy.i32 1) :=
      EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1)
    have hcond := EvE.cond (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := .un .neg ⟨32, true⟩ (f64C32 1)) (b := f64C32 1)
      (vc := boolVal false) (bc := false) hEqF (truthy_boolVal false) hc1
    simpa [f64ExpSignExpr, hc45] using hcond

theorem exsStoreExpSign {lc : Locals} {m : Mem} {sp pb p : Nat} {pblk blk : Block}
    {S : F64Sc} {c : UInt8}
    (h2 : lc 2 = some (.ptr sp 0)) (h3 : lc 3 = some (.ptr pb p))
    (hmS : m sp = some blk) (hmP : m pb = some pblk)
    (hAt : F64ScratchAt blk S) (ho : p < pblk.length)
    (hc : pblk[p]? = some c) :
    let sw := if c = 0x2D then 4294967295 else 1
    ExS Gen.prog ⟨lc, m, false⟩ f64StoreExpSign .normal
        ⟨lc, m.upd sp (splice blk 3036 (encodeLE 4 sw)), false⟩ ∧
      F64ScratchAt (splice blk 3036 (encodeLE 4 sw)) (S.setField .expSign sw) := by
  intro sw
  have hev := evExpSignExpr (lc := lc) (m := m) (pb := pb) (p := p) (pblk := pblk)
    (c := c) h3 hmP ho hc
  have hv : sw < 256 ^ F64Field.expSign.width := by
    dsimp only [sw]
    split <;> decide
  obtain ⟨hEx, hAt'⟩ := exsSetField32Expr (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expSign) (v := sw) (e := f64ExpSignExpr) h2 hmS hAt rfl hv hev
  constructor
  · simpa [sw, f64StoreExpSign, f64Fld] using hEx
  · simpa [sw] using hAt'



theorem evPtrLtLandFalse {lc : Locals} {m : Mem} {pb off e : Nat} (b : Expr)
    (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb e))
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ (.land f64PtrLtP b) (boolVal false) := by
  have hlt := evPtrLtP (lc := lc) (m := m) (pb := pb) (o := off) (e := e) h3 h1
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal false) := by
    simpa [hnot] using hlt
  exact EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩) (b := b) hltF
    (truthy_boolVal false)

theorem evPtrLtEqAt {lc : Locals} {m : Mem} {pb off e : Nat} {pblk : Block} {c : UInt8}
    (k : Nat) (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb e))
    (hm : m pb = some pblk) (he : e ≤ pblk.length) (hlt : off < e)
    (hc : pblk[off]? = some c) (hk : k < 128) :
    EvE Gen.prog ⟨lc, m, false⟩ (.land f64PtrLtP (f64ByteCmp .eq k))
      (boolVal (decide (c.toNat = k))) := by
  have hltEv := evPtrLtP (lc := lc) (m := m) (pb := pb) (o := off) (e := e) h3 h1
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal true) := by
    have hltb : decide (off < e) = true := decide_eq_true hlt
    simpa [hltb] using hltEv
  have hEq := evByteEqNat (lc := lc) (m := m) (pb := pb) (off := off) (blk := pblk)
    (c := c) h3 hm (by omega) hc k hk
  have hAnd := evLandBool lc m false f64PtrLtP (f64ByteCmp .eq k) true
    (decide (c.toNat = k)) hltT hEq
  simpa using hAnd

theorem evPtrLtOrEqAt {lc : Locals} {m : Mem} {pb off e : Nat} {pblk : Block} {c : UInt8}
    (k1 k2 : Nat) (h3 : lc 3 = some (.ptr pb off)) (h1 : lc 1 = some (.ptr pb e))
    (hm : m pb = some pblk) (he : e ≤ pblk.length) (hlt : off < e)
    (hc : pblk[off]? = some c) (hk1 : k1 < 128) (hk2 : k2 < 128) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.land f64PtrLtP (.lor (f64ByteCmp .eq k1) (f64ByteCmp .eq k2)))
      (boolVal (decide (c.toNat = k1) || decide (c.toNat = k2))) := by
  have hltEv := evPtrLtP (lc := lc) (m := m) (pb := pb) (o := off) (e := e) h3 h1
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ f64PtrLtP (boolVal true) := by
    have hltb : decide (off < e) = true := decide_eq_true hlt
    simpa [hltb] using hltEv
  have hEq1 := evByteEqNat (lc := lc) (m := m) (pb := pb) (off := off) (blk := pblk)
    (c := c) h3 hm (by omega) hc k1 hk1
  have hEq2 := evByteEqNat (lc := lc) (m := m) (pb := pb) (off := off) (blk := pblk)
    (c := c) h3 hm (by omega) hc k2 hk2
  have hOr := evLorBool lc m false (f64ByteCmp .eq k1) (f64ByteCmp .eq k2)
    (decide (c.toNat = k1)) (decide (c.toNat = k2)) hEq1 hEq2
  have hAnd := evLandBool lc m false f64PtrLtP
    (.lor (f64ByteCmp .eq k1) (f64ByteCmp .eq k2)) true
    (decide (c.toNat = k1) || decide (c.toNat = k2)) hltT hOr
  simpa using hAnd


theorem f64_exp_digits_afterSign_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (sgn : Option Bool)
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hExpMag : S.expMag = 0) :
    let ds := List.take (e - p) (List.drop p pblk)
    match expAfterSign sgn ds with
    | none =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    | some (so, ed, r) =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb (p + (takeDigits ds).1.length)) ∧
        p + (takeDigits ds).1.length ≤ e ∧
        p + (takeDigits ds).1.length + r.length = e ∧
        F64ScratchAt blk' S' ∧
        S' = S.setField .expMag (expMagOf ed) ∧ so = sgn := by
  intro ds
  by_cases htd : (takeDigits ds).1 = []
  · have hout : expAfterSign sgn ds = none := by simp [expAfterSign, htd]
    rw [hout]
    have hraw := f64_exp_digits_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
      (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
      h1 h2 h3 hmP hmS hspne he hp hAt hExpMag
    have hbr : ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits
        (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S' := by
      simpa [ds, if_pos htd] using hraw
    exact hbr
  · have hout : expAfterSign sgn ds = some (sgn, some (takeDigits ds).1, (takeDigits ds).2) := by
      simp [expAfterSign, htd]
    rw [hout]
    have hraw := f64_exp_digits_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
      (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
      h1 h2 h3 hmP hmS hspne he hp hAt hExpMag
    have hbr : ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpDigits .normal
        ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb (p + (takeDigits ds).1.length)) ∧
        F64ScratchAt blk' S' ∧
        S' = S.setField .expMag (min (digitsToNat (takeDigits ds).1) f64SAT) := by
      simpa [ds, if_neg htd] using hraw
    obtain ⟨l', blk', S', hEx, hl1, hl2, hl3, hAt', hSe⟩ := hbr
    have hlen : ds.length = e - p := by
      dsimp only [ds]
      exact take_drop_length_eq pblk p e hp he
    have htds : ds = (takeDigits ds).1 ++ (takeDigits ds).2 := takeDigits_append ds
    have hlen2 := congrArg List.length htds
    simp only [List.length_append] at hlen2
    have hple : p + (takeDigits ds).1.length ≤ e := by omega
    have hsum : p + (takeDigits ds).1.length + (takeDigits ds).2.length = e := by omega
    refine ⟨l', blk', S', hEx, hl1, hl2, hl3, hple, hsum, hAt', ?_, rfl⟩
    simpa [expMagOf] using hSe


theorem f64_decide_or (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem parseExp_nil : parseExp [] = some (none, none, []) := rfl

theorem parseExp_nonexp {c : UInt8} {rest : Bytes}
    (hc1 : c ≠ 0x65) (hc2 : c ≠ 0x45) :
    parseExp (c :: rest) = some (none, none, c :: rest) := by
  unfold parseExp
  have h : ¬ (c = 0x65 ∨ c = 0x45) := by
    intro h; rcases h with h | h <;> contradiction
  simp [h]

theorem parseExp_exp_nil {c : UInt8} (hc : c = 0x65 ∨ c = 0x45) :
    parseExp (c :: []) = none := by
  rcases hc with rfl | rfl <;> simp [parseExp, expAfterSign, takeDigits]

theorem parseExp_exp_plus {c : UInt8} {rest : Bytes} (hc : c = 0x65 ∨ c = 0x45) :
    parseExp (c :: 0x2B :: rest) = expAfterSign (some true) rest := by
  rcases hc with rfl | rfl <;> simp [parseExp]

theorem parseExp_exp_minus {c : UInt8} {rest : Bytes} (hc : c = 0x65 ∨ c = 0x45) :
    parseExp (c :: 0x2D :: rest) = expAfterSign (some false) rest := by
  rcases hc with rfl | rfl <;> simp [parseExp]

theorem parseExp_exp_other {c c1 : UInt8} {rest : Bytes}
    (hc : c = 0x65 ∨ c = 0x45) (h1 : c1 ≠ 0x2B) (h2 : c1 ≠ 0x2D) :
    parseExp (c :: c1 :: rest) = expAfterSign none (c1 :: rest) := by
  rcases hc with rfl | rfl <;> simp [parseExp, h1, h2]


theorem f64_exp_stmt_after_sign_exs
    {lc l1 l2 : Locals} {m m1 m2 : Mem}
    {pb sp e p1 pS : Nat} {pblk blkS : Block}
    {S SS : F64Sc} (sgn : Option Bool)
    (hCondT : EvE Gen.prog ⟨lc, m, false⟩ f64ExpCond (boolVal true))
    (hAdv : ExS Gen.prog ⟨lc, m, false⟩ f64AdvP .normal ⟨l1, m, false⟩)
    (hSign : ExS Gen.prog ⟨l1, m, false⟩ f64ScanExpSignStmt .normal ⟨l2, m2, false⟩)
    (h1 : l2 1 = some (.ptr pb e)) (h2 : l2 2 = some (.ptr sp 0))
    (h3 : l2 3 = some (.ptr pb pS))
    (h1o : l2 1 = lc 1) (h2o : l2 2 = lc 2)
    (hmP : m2 pb = some pblk) (hmS : m2 sp = some blkS) (hspne : sp ≠ pb)
    (he : e ≤ pblk.length) (hpS : pS ≤ e)
    (hAtS : F64ScratchAt blkS SS) (hMagS : SS.expMag = 0)
    (hSSEq : SS = S.setField .expSign (expSignWordOf sgn))
    (hM2 : ∃ blkM, m2 = m.upd sp blkM)
    (dsOrig : Bytes) (hParseEq : parseExp dsOrig =
      expAfterSign sgn (List.take (e - pS) (List.drop pS pblk))) :
    match parseExp dsOrig with
    | none =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    | some (so, ed, r) =>
      ∃ l' blk' S' p2, ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb p2) ∧
        p2 ≤ e ∧ p2 + r.length = e ∧
        F64ScratchAt blk' S' ∧ ExpPhase S S' so ed := by
  let dsS := List.take (e - pS) (List.drop pS pblk)
  have hRaw := f64_exp_digits_afterSign_exs (lc := l2) (m := m2) (pb := pb)
    (sp := sp) (p := pS) (e := e) (S := SS) (pblk := pblk) (blk := blkS)
    sgn h1 h2 h3 hmP hmS hspne he hpS hAtS hMagS
  have mkStmt : ∀ {lOut : Locals} {mOut : Mem} {o : Outcome},
      (∀ blkOut : Block, mOut = m2.upd sp blkOut → True) →
      ExS Gen.prog ⟨l2, m2, false⟩ f64ScanExpDigits o ⟨lOut, mOut, false⟩ →
      ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt o ⟨lOut, mOut, false⟩ := by
    intro lOut mOut o _ hDig
    have hBranch : ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpBranch o
        ⟨lOut, mOut, false⟩ := by
      have h := ExS.seq hAdv (ExS.seq hSign hDig)
      simpa [f64ScanExpBranch] using h
    have hIte := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64ExpCond) (a := f64ScanExpBranch) (b := .skip)
      (vc := boolVal true) (bc := true) hCondT (truthy_boolVal true) hBranch
    simpa [f64ScanExpStmt] using hIte
  obtain ⟨blkM, hblkM⟩ := hM2
  rw [hParseEq]
  dsimp only [dsS] at hRaw ⊢
  cases hEA : expAfterSign sgn (List.take (e - pS) (List.drop pS pblk)) with
  | none =>
    simp only [hEA] at hRaw ⊢
    obtain ⟨l', blk', S', hDig, hAt'⟩ := hRaw
    have hStmt := mkStmt (lOut := l') (mOut := m2.upd sp blk') (o :=
      .ret (some (.int IntTy.i32 0))) (by intro _ _; trivial) hDig
    have hMem : m2.upd sp blk' = m.upd sp blk' := by
      rw [hblkM]; simp
    exact ⟨l', blk', S', by simpa [hMem] using hStmt, hAt'⟩
  | some x =>
    rcases x with ⟨so, ed, r⟩
    simp only [hEA] at hRaw ⊢
    obtain ⟨l', blk', S', hDig, hl1, hl2, hl3, hple, hsum, hAt', hSeq, hso⟩ := hRaw
    have hStmt := mkStmt (lOut := l') (mOut := m2.upd sp blk') (o := .normal)
      (by intro _ _; trivial) hDig
    have hMem : m2.upd sp blk' = m.upd sp blk' := by
      rw [hblkM]; simp
    have hExp : ExpPhase S S' so ed := by
      unfold ExpPhase
      have hss : SS = S.setField .expSign (expSignWordOf so) := by
        rw [hso]; exact hSSEq
      rw [hSeq, hss]
    refine ⟨l', blk', S', pS + (takeDigits dsS).1.length, ?_,
      by rw [hl1, h1o], by rw [hl2, h2o], ?_, hple, hsum, hAt', hExp⟩
    · simpa [hMem] using hStmt
    · have hp : l' 3 = some (.ptr pb (pS + (takeDigits dsS).1.length)) := by
        simpa [dsS] using hl3
      exact hp


theorem f64_exp_stmt_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S)
    (hExpSign : S.expSign = 1) (hExpMag : S.expMag = 0) :
    let ds := List.take (e - p) (List.drop p pblk)
    match parseExp ds with
    | none =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    | some (sgn, ed, r) =>
      ∃ l' blk' S' p2, ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb p2) ∧
        p2 ≤ e ∧ p2 + r.length = e ∧
        F64ScratchAt blk' S' ∧ ExpPhase S S' sgn ed := by
  intro ds
  have hAtExpPhaseNone : ExpPhase S S none none := by
    unfold ExpPhase
    have hs : S.setField .expSign (expSignWordOf none) = S := by
      simpa [expSignWordOf, hExpSign] using F64Sc.setField_expSign_self S
    have hm : S.setField .expMag (expMagOf none) = S := by
      simpa [expMagOf, hExpMag] using F64Sc.setField_expMag_self S
    rw [hs, hm]
  by_cases hpe : p = e
  · -- empty exponent suffix
    have hds : ds = [] := by
      dsimp only [ds]
      have hl := take_drop_length_eq pblk p e hp he
      have hlen0 : List.length (List.take (e - p) (List.drop p pblk)) = 0 := by
        rw [hl]; omega
      exact List.eq_nil_of_length_eq_zero hlen0
    have hCondF : EvE Gen.prog ⟨lc, m, false⟩ f64ExpCond (boolVal false) := by
      have h := evPtrLtLandFalse (lc := lc) (m := m)
        (.lor (f64ByteCmp .eq 101) (f64ByteCmp .eq 69)) h3 h1 (by omega)
      simpa [f64ExpCond] using h
    have hStmtEx : ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt .normal
        ⟨lc, m, false⟩ := by
      have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64ExpCond) (a := f64ScanExpBranch) (b := .skip)
        (vc := boolVal false) (bc := false) hCondF (truthy_boolVal false)
        (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
      simpa [f64ScanExpStmt] using hite
    rw [hds]
    have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
    refine ⟨lc, blk, S, p, ?_, by simpa using h1, by simpa using h2,
      by simpa using h3, by omega , ?_, by simpa using hAt, hAtExpPhaseNone⟩
    · simpa [hmu] using hStmtEx
    · omega
  · -- p < e: fetch current byte
    have hlt : p < pblk.length := by omega
    have hpLtE : p < e := by omega
    have hcget : pblk[p]? = some (pblk.get ⟨p, hlt⟩) := List.getElem?_eq_getElem hlt
    let c := pblk.get ⟨p, hlt⟩
    have hc : pblk[p]? = some c := by dsimp only [c]; exact hcget
    -- simplify the current suffix
    have hds : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := by
      dsimp only [ds, c]
      exact sw_slice_step pblk p e hpLtE he (pblk.get ⟨p, hlt⟩) hcget
    have hCondDec := evPtrLtOrEqAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
      (pblk := pblk) (c := c) 101 69 h3 h1 hmP he hpLtE hc (by decide) (by decide)
    have hCondEv : EvE Gen.prog ⟨lc, m, false⟩ f64ExpCond
        (boolVal (decide (c.toNat = 101 ∨ c.toNat = 69))) := by
      simpa [f64ExpCond, f64_decide_or] using hCondDec
    by_cases hcExp : c.toNat = 101 ∨ c.toNat = 69
    · -- exponent marker
      have hdecT : decide (c.toNat = 101 ∨ c.toNat = 69) = true :=
        decide_eq_true hcExp
      have hCondT : EvE Gen.prog ⟨lc, m, false⟩ f64ExpCond (boolVal true) := by
        simpa [hdecT] using hCondEv
      have hcmark : c = 0x65 ∨ c = 0x45 := by
        rcases hcExp with hc101 | hc69
        · left; apply UInt8.toNat_inj.mp; rw [hc101]; rfl
        · right; apply UInt8.toNat_inj.mp; rw [hc69]; rfl
      let p1 := p + 1
      let lc1 := lc.upd 3 (.ptr pb p1)
      have h3_1 : lc1 3 = some (.ptr pb p1) := by simp [lc1]
      have h1_1 : lc1 1 = some (.ptr pb e) := by simpa [lc1] using h1
      have h2_1 : lc1 2 = some (.ptr sp 0) := by simpa [lc1] using h2
      have hAdv : ExS Gen.prog ⟨lc, m, false⟩ f64AdvP .normal
          ⟨lc1, m, false⟩ := by
        have h := exsAdvP (lc := lc) (m := m) (pb := pb) (off := p)
          (blk := pblk) h3 hmP (by omega)
        simpa [p1, lc1] using h
      by_cases hp1e : p1 = e
      · -- no sign digits after e
        have hrest0 : List.take (e - p1) (List.drop p1 pblk) = [] := by
          rw [hp1e]; simp
        have hCondSignF : EvE Gen.prog ⟨lc1, m, false⟩ f64ExpSignCond (boolVal false) := by
          have h := evPtrLtLandFalse (lc := lc1) (m := m)
            (.lor (f64ByteCmp .eq 43) (f64ByteCmp .eq 45)) h3_1 h1_1 (by omega)
          simpa [f64ExpSignCond] using h
        have hSignSkip : ExS Gen.prog ⟨lc1, m, false⟩ f64ScanExpSignStmt .normal
            ⟨lc1, m, false⟩ := by
          have hite := ExS.ite (p := Gen.prog) (s := ⟨lc1, m, false⟩)
            (c := f64ExpSignCond) (a := .seq f64StoreExpSign f64AdvP) (b := .skip)
            (vc := boolVal false) (bc := false) hCondSignF (truthy_boolVal false)
            (ExS.skip (p := Gen.prog) (s := ⟨lc1, m, false⟩))
          simpa [f64ScanExpSignStmt] using hite
        have h1o : lc1 1 = lc 1 := by simp [lc1]
        have h2o : lc1 2 = lc 2 := by simp [lc1]
        have hSSEq : S = S.setField .expSign (expSignWordOf none) := by
          have hs : S.setField .expSign (expSignWordOf none) = S := by
            simpa [expSignWordOf, hExpSign] using F64Sc.setField_expSign_self S
          exact hs.symm
        have hM2 : ∃ blkM : Block, m = m.upd sp blkM :=
          ⟨blk, (Mem.upd_of_same (b := sp) (blk := blk) hmS).symm⟩
        have hParseEq : parseExp ds =
            expAfterSign none (List.take (e - p1) (List.drop p1 pblk)) := by
          rw [hds, show List.take (e - (p + 1)) (List.drop (p + 1) pblk) = [] from by
            simpa [p1] using hrest0]
          have h : parseExp (c :: []) = none := parseExp_exp_nil hcmark
          simpa [expAfterSign, takeDigits, hrest0] using h
        exact f64_exp_stmt_after_sign_exs (lc := lc) (l1 := lc1) (l2 := lc1)
          (m := m) (m1 := m) (m2 := m) (pb := pb) (sp := sp) (e := e)
          (p1 := p1) (pS := p1) (pblk := pblk) (blkS := blk) (S := S) (SS := S)
          none hCondT hAdv hSignSkip h1_1 h2_1 h3_1
          (by simp [lc1]) (by simp [lc1])
          hmP hmS hspne he (by omega) hAt hExpMag hSSEq hM2 ds hParseEq
      · -- sign position exists
        have hlt1 : p1 < pblk.length := by omega
        have hp1lt : p1 < e := by omega
        let c1 := pblk.get ⟨p1, hlt1⟩
        have hc1get : pblk[p1]? = some c1 := by dsimp only [c1]; exact List.getElem?_eq_getElem hlt1
        have hslice1 := sw_slice_step pblk p1 e hp1lt he c1 hc1get
        have hSignDec := evPtrLtOrEqAt (lc := lc1) (m := m) (pb := pb) (off := p1)
          (e := e) (pblk := pblk) (c := c1) 43 45 h3_1 h1_1 hmP he hp1lt hc1get
          (by decide) (by decide)
        have hSignEv : EvE Gen.prog ⟨lc1, m, false⟩ f64ExpSignCond
            (boolVal (decide (c1.toNat = 43 ∨ c1.toNat = 45))) := by
          simpa [f64ExpSignCond, f64_decide_or] using hSignDec
        by_cases hsign : c1.toNat = 43 ∨ c1.toNat = 45
        · -- optional sign consumed
          have hdecS : decide (c1.toNat = 43 ∨ c1.toNat = 45) = true :=
            decide_eq_true hsign
          have hSignT : EvE Gen.prog ⟨lc1, m, false⟩ f64ExpSignCond (boolVal true) := by
            simpa [hdecS] using hSignEv
          let sw := if c1 = 0x2D then 4294967295 else 1
          let blkStore := splice blk 3036 (encodeLE 4 sw)
          let Sstore := S.setField .expSign sw
          have hStoreRaw := exsStoreExpSign (lc := lc1) (m := m) (sp := sp)
            (pb := pb) (p := p1) (pblk := pblk) (blk := blk) (S := S) (c := c1)
            h2_1 h3_1 hmS hmP hAt hlt1 hc1get
          obtain ⟨hStoreEx, hAtStore⟩ := hStoreRaw
          have hStoreEx' : ExS Gen.prog ⟨lc1, m, false⟩ f64StoreExpSign .normal
              ⟨lc1, m.upd sp blkStore, false⟩ := by
            simpa [blkStore, sw] using hStoreEx
          have hAtStore' : F64ScratchAt blkStore Sstore := by
            simpa [blkStore, Sstore, sw] using hAtStore
          let p2 := p1 + 1
          let lc2 := lc1.upd 3 (.ptr pb p2)
          have hmPstore : (m.upd sp blkStore) pb = some pblk := by
            simp [Mem.upd, Ne.symm hspne, hmP]
          have h3p1 : lc1 3 = some (.ptr pb p1) := h3_1
          have hAdv2 : ExS Gen.prog ⟨lc1, m.upd sp blkStore, false⟩ f64AdvP .normal
              ⟨lc2, m.upd sp blkStore, false⟩ := by
            have h := exsAdvP (lc := lc1) (m := m.upd sp blkStore) (pb := pb)
              (off := p1) (blk := pblk) h3_1 hmPstore (by omega)
            simpa [p2, lc2] using h
          have hSignEx : ExS Gen.prog ⟨lc1, m, false⟩ f64ScanExpSignStmt .normal
              ⟨lc2, m.upd sp blkStore, false⟩ := by
            have hseq := ExS.seq hStoreEx' hAdv2
            have hite := ExS.ite (p := Gen.prog) (s := ⟨lc1, m, false⟩)
              (c := f64ExpSignCond) (a := .seq f64StoreExpSign f64AdvP) (b := .skip)
              (vc := boolVal true) (bc := true) hSignT (truthy_boolVal true) hseq
            simpa [f64ScanExpSignStmt] using hite
          let sgnOpt : Option Bool := if c1 = 0x2D then some false else some true
          have h1_2 : lc2 1 = some (.ptr pb e) := by simpa [lc2, lc1] using h1
          have h2_2 : lc2 2 = some (.ptr sp 0) := by simpa [lc2, lc1] using h2
          have h3_2 : lc2 3 = some (.ptr pb p2) := by simp [lc2]
          have h1o2 : lc2 1 = lc 1 := by simpa [lc2, lc1] using h1
          have h2o2 : lc2 2 = lc 2 := by simpa [lc2, lc1] using h2
          have hmSstore : (m.upd sp blkStore) sp = some blkStore := by simp [Mem.upd]
          have hMagStore : Sstore.expMag = 0 := by
            simp [Sstore, F64Sc.setField, hExpMag]
          have hSSEq : Sstore = S.setField .expSign (expSignWordOf sgnOpt) := by
            dsimp only [Sstore, sw, sgnOpt]
            by_cases hm : c1 = 0x2D
            · simp [hm, expSignWordOf]
            · simp [hm, expSignWordOf]
          have hM2 : ∃ blkM : Block, m.upd sp blkStore = m.upd sp blkM :=
            ⟨blkStore, rfl⟩
          have hParseEq : parseExp ds =
              expAfterSign sgnOpt (List.take (e - p2) (List.drop p2 pblk)) := by
            have hrest0 : List.take (e - p1) (List.drop p1 pblk) =
                c1 :: List.take (e - p2) (List.drop p2 pblk) := by
              simpa [p2] using hslice1
            rw [hds, hrest0]
            have hp2eq : p + 1 = p1 := rfl
            -- rewrite suffix expression matches p2
            change parseExp (c :: c1 :: List.take (e - p2) (List.drop p2 pblk)) =
              expAfterSign sgnOpt (List.take (e - p2) (List.drop p2 pblk))
            by_cases hminus : c1 = 0x2D
            · have h := parseExp_exp_minus (c := c) (rest := List.take (e - p2) (List.drop p2 pblk)) hcmark
              simpa [sgnOpt, hminus] using h
            · have hplus : c1 = 0x2B := by
                rcases hsign with h43 | h45
                · apply UInt8.toNat_inj.mp
                  rw [h43]; rfl
                · have hc45 : c1 = 0x2D := by
                    apply UInt8.toNat_inj.mp
                    rw [h45]; rfl
                  exact absurd hc45 hminus
              have h := parseExp_exp_plus (c := c) (rest := List.take (e - p2) (List.drop p2 pblk)) hcmark
              simpa [sgnOpt, hplus, hminus] using h
          exact f64_exp_stmt_after_sign_exs (lc := lc) (l1 := lc1) (l2 := lc2)
            (m := m) (m1 := m) (m2 := m.upd sp blkStore) (pb := pb) (sp := sp)
            (e := e) (p1 := p1) (pS := p2) (pblk := pblk) (blkS := blkStore)
            (S := S) (SS := Sstore) sgnOpt hCondT hAdv hSignEx
            h1_2 h2_2 h3_2 h1o2 h2o2 hmPstore hmSstore hspne he (by omega)
            hAtStore' hMagStore hSSEq hM2 ds hParseEq
        · -- no sign: skip
          have hdecF : decide (c1.toNat = 43 ∨ c1.toNat = 45) = false := by
            simp [hsign]
          have hSignF : EvE Gen.prog ⟨lc1, m, false⟩ f64ExpSignCond (boolVal false) := by
            simpa [hdecF] using hSignEv
          have hSignSkip : ExS Gen.prog ⟨lc1, m, false⟩ f64ScanExpSignStmt .normal
              ⟨lc1, m, false⟩ := by
            have hite := ExS.ite (p := Gen.prog) (s := ⟨lc1, m, false⟩)
              (c := f64ExpSignCond) (a := .seq f64StoreExpSign f64AdvP) (b := .skip)
              (vc := boolVal false) (bc := false) hSignF (truthy_boolVal false)
              (ExS.skip (p := Gen.prog) (s := ⟨lc1, m, false⟩))
            simpa [f64ScanExpSignStmt] using hite
          have h1o : lc1 1 = lc 1 := by simp [lc1]
          have h2o : lc1 2 = lc 2 := by simp [lc1]
          have hSSEq : S = S.setField .expSign (expSignWordOf none) := by
            have hs : S.setField .expSign (expSignWordOf none) = S := by
              simpa [expSignWordOf, hExpSign] using F64Sc.setField_expSign_self S
            exact hs.symm
          have hM2 : ∃ blkM : Block, m = m.upd sp blkM :=
            ⟨blk, (Mem.upd_of_same (b := sp) (blk := blk) hmS).symm⟩
          have hParseEq : parseExp ds =
              expAfterSign none (List.take (e - p1) (List.drop p1 pblk)) := by
            -- avoid p2 lets
            have hc1NotPlus : c1 ≠ 0x2B := by
              intro h
              apply hsign
              left
              rw [h]; rfl
            have hc1NotMinus : c1 ≠ 0x2D := by
              intro h
              apply hsign
              right
              rw [h]; rfl
            have hpar := parseExp_exp_other (c := c) (c1 := c1)
              (rest := List.take (e - (p1 + 1)) (List.drop (p1 + 1) pblk))
              hcmark hc1NotPlus hc1NotMinus
            have hslice1' : List.take (e - (p + 1)) (List.drop (p + 1) pblk) =
                c1 :: List.take (e - (p1 + 1)) (List.drop (p1 + 1) pblk) := by
              simpa [p1] using hslice1
            have htake : List.take (e - p1) (List.drop p1 pblk) =
                c1 :: List.take (e - (p1 + 1)) (List.drop (p1 + 1) pblk) := by
              simpa [p1] using hslice1
            rw [hds, hslice1']
            exact hpar
          exact f64_exp_stmt_after_sign_exs (lc := lc) (l1 := lc1) (l2 := lc1)
            (m := m) (m1 := m) (m2 := m) (pb := pb) (sp := sp) (e := e)
            (p1 := p1) (pS := p1) (pblk := pblk) (blkS := blk) (S := S) (SS := S)
            none hCondT hAdv hSignSkip h1_1 h2_1 h3_1
            (by simp [lc1]) (by simp [lc1])
            hmP hmS hspne he (by omega) hAt hExpMag hSSEq hM2 ds hParseEq
    · -- not an exponent marker
      have hdecF : decide (c.toNat = 101 ∨ c.toNat = 69) = false := by
        simp [hcExp]
      have hCondF : EvE Gen.prog ⟨lc, m, false⟩ f64ExpCond (boolVal false) := by
        simpa [hdecF] using hCondEv
      have hStmtEx : ExS Gen.prog ⟨lc, m, false⟩ f64ScanExpStmt .normal
          ⟨lc, m, false⟩ := by
        have hite := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64ExpCond) (a := f64ScanExpBranch) (b := .skip)
          (vc := boolVal false) (bc := false) hCondF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
        simpa [f64ScanExpStmt] using hite
      have hc1 : c ≠ 0x65 := by
        intro h; apply hcExp; left; rw [h]; rfl
      have hc2 : c ≠ 0x45 := by
        intro h; apply hcExp; right; rw [h]; rfl
      have hpar : parseExp ds = some (none, none, c ::
          List.take (e - (p + 1)) (List.drop (p + 1) pblk)) := by
        rw [hds]
        exact parseExp_nonexp hc1 hc2
      rw [hpar]
      dsimp only
      have hmu := Mem.upd_of_same (b := sp) (blk := blk) hmS
      have hlenD : ds.length = e - p := by
        dsimp only [ds]
        exact take_drop_length_eq pblk p e hp he
      have hlenTake : ds.length = (c ::
          List.take (e - (p + 1)) (List.drop (p + 1) pblk)).length :=
        congrArg List.length (by simpa using hds)
      have hlenGoal : p + (c ::
          List.take (e - (p + 1)) (List.drop (p + 1) pblk)).length = e := by
        rw [← hlenTake, hlenD]; omega
      refine ⟨lc, blk, S, p, ?_, by simpa using h1, by simpa using h2,
        by simpa using h3, (by omega : p ≤ e), hlenGoal,
        by simpa using hAt, hAtExpPhaseNone⟩
      · simpa [hmu] using hStmtEx


theorem f64_scan_exp_phase_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S)
    (hExpSign : S.expSign = 1) (hExpMag : S.expMag = 0) :
    let ds := List.take (e - p) (List.drop p pblk)
    match parseExp ds with
    | none =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    | some (sgn, ed, r) =>
      if r = [] then
        ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
            (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' ∧
          S' = (S.setField .expSign (expSignWordOf sgn)).setField .expMag (expMagOf ed)
      else
        ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' := by
  intro ds
  have hStmt := f64_exp_stmt_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
    (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
    h1 h2 h3 hmP hmS hspne he hp hAt hExpSign hExpMag
  dsimp only [ds] at hStmt ⊢
  cases hPE : parseExp (List.take (e - p) (List.drop p pblk)) with
  | none =>
    simp only [hPE] at hStmt ⊢
    obtain ⟨l', blk', S', hEx, hAt'⟩ := hStmt
    have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := f64ScanExpStmt) (b := f64ScanFinal) hEx
    exact ⟨l', blk', S', by simpa [f64ScanAfterDot] using hWhole, hAt'⟩
  | some x =>
    rcases x with ⟨sgn, ed, r⟩
    simp only [hPE] at hStmt ⊢
    obtain ⟨l', blk', S', p2, hEx, hl1, hl2, hl3, hp2le, hsum,
      hAt', hExpPhase⟩ := hStmt
    have hmP' : (m.upd sp blk') pb = some pblk := by
      simp [Mem.upd, Ne.symm hspne, hmP]
    have hmS' : (m.upd sp blk') sp = some blk' := by simp [Mem.upd]
    have hFin := f64_final_check_exs (lc := l') (m := m.upd sp blk')
      (pb := pb) (sp := sp) (e := e) (p := p2) (S := S') (pblk := pblk)
      (blk := blk')
      (by rw [hl1]; exact h1) (by rw [hl2]; exact h2) hl3 hmP' hmS'
      hp2le hAt'
    by_cases hr : r = []
    · have hp2e : p2 = e := by
        have := hsum
        rw [hr] at this
        simp at this
        omega
      rw [if_pos hp2e] at hFin
      obtain ⟨l'', hFinEx, hl''eq⟩ := hFin
      have hWhole := ExS.seq hEx hFinEx
      rw [if_pos hr]
      refine ⟨l'', blk', S', ?_, hAt', ?_⟩
      · simpa [f64ScanAfterDot] using hWhole
      · simpa [ExpPhase] using hExpPhase
    · have hp2ne : p2 ≠ e := by
        intro hpe2
        apply hr
        have hl0 : r.length = 0 := by
          rw [hpe2] at hsum
          omega
        exact List.eq_nil_of_length_eq_zero hl0
      rw [if_neg hp2ne] at hFin
      obtain ⟨l'', hFinEx, hl''eq⟩ := hFin
      have hWhole := ExS.seq hEx hFinEx
      rw [if_neg hr]
      exact ⟨l'', blk', S', by simpa [f64ScanAfterDot] using hWhole, hAt'⟩


theorem F64Sc.stepFrac_expSign (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).expSign = S.expSign := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_expMag (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).expMag = S.expMag := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_intCount (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).intCount = S.intCount := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_neg (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).neg = S.neg := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_seen_one (S : F64Sc) (c : UInt8) (h : S.seen = 1) :
    (S.stepFrac c).seen = 1 := by
  unfold F64Sc.stepFrac
  simp only [h]
  split
  · omega
  · split
    · simp [h, F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [h, F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_seen_one_leadZeros (S : F64Sc) (c : UInt8) (h : S.seen = 1) :
    (S.stepFrac c).leadZeros = S.leadZeros := by
  unfold F64Sc.stepFrac
  simp only [h]
  split
  · omega
  · split
    · simp [h, F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [h, F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_seen_zero_zero (S : F64Sc) (c : UInt8)
    (hs : S.seen = 0) (hc : c.toNat = 48) :
    S.stepFrac c = S.setField .leadZeros (S.leadZeros + 1) := by
  unfold F64Sc.stepFrac
  simp [hs, hc]

theorem F64Sc.stepFrac_seen_zero_nz (S : F64Sc) (c : UInt8)
    (hs : S.seen = 0) (hc : c.toNat ≠ 48) :
    S.stepFrac c = F64Sc.pushDigit (S.setField .seen 1) c := by
  unfold F64Sc.stepFrac
  simp [hs, hc]

theorem F64Sc.stepInt_expSign (S : F64Sc) (c : UInt8) :
    (S.stepInt c).expSign = S.expSign := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_expMag (S : F64Sc) (c : UInt8) :
    (S.stepInt c).expMag = S.expMag := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_leadZeros (S : F64Sc) (c : UInt8) :
    (S.stepInt c).leadZeros = S.leadZeros := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_neg (S : F64Sc) (c : UInt8) :
    (S.stepInt c).neg = S.neg := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem foldStep_stepFrac_expSign (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).expSign = S.expSign := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_expSign, ih]

theorem foldStep_stepFrac_expMag (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).expMag = S.expMag := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_expMag, ih]

theorem foldStep_stepFrac_intCount (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).intCount = S.intCount := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_intCount, ih]

theorem foldStep_stepFrac_neg (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).neg = S.neg := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_neg, ih]

theorem foldStep_stepFrac_seen_one_leadZeros (S : F64Sc) (ds : Bytes)
    (h : S.seen = 1) :
    (foldStep F64Sc.stepFrac S ds).leadZeros = S.leadZeros := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih =>
    simp [foldStep]
    rw [ih (S := F64Sc.stepFrac S c) (F64Sc.stepFrac_seen_one S c h)]
    exact F64Sc.stepFrac_seen_one_leadZeros S c h

theorem foldStep_stepFrac_seen_one_seen (S : F64Sc) (ds : Bytes)
    (h : S.seen = 1) :
    (foldStep F64Sc.stepFrac S ds).seen = 1 := by
  induction ds generalizing S with
  | nil => exact h
  | cons c cs ih =>
    simp [foldStep]
    exact ih (S := F64Sc.stepFrac S c) (F64Sc.stepFrac_seen_one S c h)

theorem foldStep_stepInt_expSign (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).expSign = S.expSign := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_expSign, ih]

theorem foldStep_stepInt_expMag (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).expMag = S.expMag := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_expMag, ih]

theorem foldStep_stepInt_leadZeros (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).leadZeros = S.leadZeros := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_leadZeros, ih]

theorem foldStep_stepInt_neg (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).neg = S.neg := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_neg, ih]

theorem foldStep_stepInt_intCount (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).intCount = S.intCount + ds.length := by
  induction ds generalizing S with
  | nil => simp [foldStep]
  | cons c cs ih =>
    simp [foldStep, F64Sc.stepInt_intCount, ih]
    omega


theorem foldStep_stepFrac_seen_one_capture {S : F64Sc} (ds : Bytes)
    (hseen : S.seen = 1) (hlen : S.digs.length = S.ndig)
    (hle : S.ndig ≤ 800) (hst : S.sticky < 2) :
    let T := foldStep F64Sc.stepFrac S ds
    T.digs = S.digs ++ ds.take (800 - S.ndig) ∧
    T.ndig = S.ndig + (ds.take (800 - S.ndig)).length ∧
    T.sticky = (if (decide (S.sticky ≠ 0) ||
      (ds.drop (800 - S.ndig)).any (fun b => b != 0x30)) then 1 else 0) ∧
    T.seen = 1 ∧ T.leadZeros = S.leadZeros := by
  induction ds generalizing S with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [foldStep]
    · simp [foldStep]
    · simp only [foldStep]
      by_cases hz : S.sticky = 0
      · simp [hz]
      · have hz1 : S.sticky = 1 := by omega
        simp [hz, hz1]
    · simp [foldStep, hseen]
    · simp [foldStep]
  | cons c cs ih =>
    by_cases hlt : S.ndig < 800
    · have hstep : F64Sc.stepFrac S c = F64Sc.pushDigit S c := by
        unfold F64Sc.stepFrac
        simp only [hseen]
        split
        · omega
        · simp [hlt, F64Sc.pushDigit]
      rw [foldStep, hstep]
      let S1 := F64Sc.pushDigit S c
      have hseen1 : S1.seen = 1 := by simp [S1, F64Sc.pushDigit, hseen]
      have hlen1 : S1.digs.length = S1.ndig := by
        simp [S1, F64Sc.pushDigit, hlen]
      have hle1 : S1.ndig ≤ 800 := by simp [S1, F64Sc.pushDigit]; omega
      have hst1 : S1.sticky < 2 := by simp [S1, F64Sc.pushDigit]; exact hst
      have hres := ih (S := S1) hseen1 hlen1 hle1 hst1
      obtain ⟨hdigs, hndig, hsticky, hseen', hlead⟩ := hres
      have htake' : (c :: cs).take (800 - S.ndig) =
          c :: cs.take (799 - S.ndig) := by
        have hs : 800 - S.ndig = (799 - S.ndig) + 1 := by omega
        rw [hs, List.take_succ_cons]
      have hdrop' : (c :: cs).drop (800 - S.ndig) =
          cs.drop (799 - S.ndig) := by
        have hs : 800 - S.ndig = (799 - S.ndig) + 1 := by omega
        rw [hs, List.drop_succ_cons]
      have hp : S1.digs = S.digs ++ [c] := by simp [S1, F64Sc.pushDigit]
      have hndp : S1.ndig = S.ndig + 1 := by simp [S1, F64Sc.pushDigit]
      have hstp : S1.sticky = S.sticky := by simp [S1, F64Sc.pushDigit]
      have hrem1 : 800 - S1.ndig = 799 - S.ndig := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hdigs, hrem1, htake', hp]
        simp [List.append_assoc]
      · rw [hndig, hrem1, htake', hndp]
        simp [List.length_append]
        omega
      · rw [hsticky, hrem1, hdrop', hstp]
      · rw [hseen']
      · rw [hlead]
        simp [S1, F64Sc.pushDigit]
    · have hge : S.ndig = 800 := by omega
      by_cases hc : c.toNat = 48
      · have hstep : F64Sc.stepFrac S c = S := by
          unfold F64Sc.stepFrac
          simp [hseen, hge, hc, F64Sc.setField]
        rw [foldStep, hstep]
        have hres := ih (S := S) hseen hlen hle hst
        obtain ⟨hdigs, hndig, hsticky, hseen', hlead⟩ := hres
        have hrem : 800 - S.ndig = 0 := by omega
        have htake0 : (c :: cs).take (800 - S.ndig) = [] := by simp [hrem]
        have hdropc : (c :: cs).drop (800 - S.ndig) = c :: cs := by simp [hrem]
        have hceq : c = 0x30 := by
          apply UInt8.toNat_inj.mp
          rw [hc]; rfl
        have hany : ((c :: cs).any (fun b => b != 0x30)) = cs.any (fun b => b != 0x30) := by
          simp [List.any_cons, hceq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hdigs, hrem]; simp
        · rw [hndig, hrem]; simp
        · rw [hsticky, hdropc, hany]
          simp [hrem]
        · exact hseen'
        · exact hlead
      · have hstep : F64Sc.stepFrac S c = S.setField .sticky 1 := by
          unfold F64Sc.stepFrac
          simp [hseen, hge, hc, F64Sc.setField]
        rw [foldStep, hstep]
        let S1 := S.setField .sticky 1
        have hseen1 : S1.seen = 1 := by simp [S1, F64Sc.setField, hseen]
        have hlen1 : S1.digs.length = S1.ndig := by simpa [S1, F64Sc.setField] using hlen
        have hle1 : S1.ndig ≤ 800 := by simpa [S1, F64Sc.setField] using hle
        have hst1 : S1.sticky < 2 := by simp [S1, F64Sc.setField]
        have hres := ih (S := S1) hseen1 hlen1 hle1 hst1
        obtain ⟨hdigs, hndig, hsticky, hseen', hlead⟩ := hres
        have hrem : 800 - S.ndig = 0 := by omega
        have htake0 : (c :: cs).take (800 - S.ndig) = [] := by simp [hrem]
        have hdropc : (c :: cs).drop (800 - S.ndig) = c :: cs := by simp [hrem]
        have hcne : c ≠ 0x30 := by
          intro h
          apply hc
          rw [h]; rfl
        have hany : ((c :: cs).any (fun b => b != 0x30)) = true := by
          simp [List.any_cons, hcne]
        have hS1digs : S1.digs = S.digs := by simp [S1, F64Sc.setField]
        have hS1nd : S1.ndig = S.ndig := by simp [S1, F64Sc.setField]
        have hS1lead : S1.leadZeros = S.leadZeros := by simp [S1, F64Sc.setField]
        have hS1st : S1.sticky = 1 := by simp [S1, F64Sc.setField]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hdigs, hS1nd, hS1digs]
          simp [hrem]
        · rw [hndig, hS1nd]
          simp [hrem]
        · rw [hsticky]
          simp [hS1nd, hS1st, hrem, hdropc, hany]
        · exact hseen'
        · rw [hlead, hS1lead]


theorem F64Sc.stepInt_eq_stepFrac_seen_one (S : F64Sc) (c : UInt8)
    (hseen : S.seen = 1) :
    S.stepInt c =
      (S.stepFrac c).setField .intCount (S.intCount + 1) := by
  unfold F64Sc.stepInt F64Sc.stepFrac
  by_cases hnd : S.ndig < 800
  · simp [hseen, hnd, F64Sc.setField, F64Sc.pushDigit]
  · by_cases hc : c.toNat = 48
    · simp [hseen, hnd, hc, F64Sc.setField, F64Sc.pushDigit]
    · simp [hseen, hnd, hc, F64Sc.setField, F64Sc.pushDigit]

theorem foldStep_stepInt_seen_one_capture {S : F64Sc} (ds : Bytes)
    (hseen : S.seen = 1) (hlen : S.digs.length = S.ndig)
    (hle : S.ndig ≤ 800) (hst : S.sticky < 2) :
    let T := foldStep F64Sc.stepInt S ds
    T.digs = S.digs ++ ds.take (800 - S.ndig) ∧
    T.ndig = S.ndig + (ds.take (800 - S.ndig)).length ∧
    T.sticky = (if (decide (S.sticky ≠ 0) ||
      (ds.drop (800 - S.ndig)).any (fun b => b != 0x30)) then 1 else 0) ∧
    T.seen = 1 ∧ T.leadZeros = S.leadZeros ∧
    T.intCount = S.intCount + ds.length := by
  induction ds generalizing S with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [foldStep]
    · simp [foldStep]
    · simp only [foldStep]
      by_cases hz : S.sticky = 0
      · simp [hz]
      · have hz1 : S.sticky = 1 := by omega
        simp [hz, hz1]
    · simp [foldStep, hseen]
    · simp [foldStep]
    · simp [foldStep]
  | cons c cs ih =>
    have hstep := F64Sc.stepInt_eq_stepFrac_seen_one S c hseen
    rw [foldStep, hstep]
    let S1 := (S.stepFrac c).setField .intCount (S.intCount + 1)
    by_cases hlt : S.ndig < 800
    · have hfrac : S.stepFrac c = F64Sc.pushDigit S c := by
        unfold F64Sc.stepFrac
        simp [hseen, hlt, F64Sc.pushDigit]
      have hS1 : S1 = F64Sc.pushDigit (S.setField .intCount (S.intCount + 1)) c := by
        simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]
      -- capture fields plus intCount
      have hseen1 : S1.seen = 1 := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit, hseen]
      have hlen1 : S1.digs.length = S1.ndig := by
        simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit, hlen]
      have hle1 : S1.ndig ≤ 800 := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]; omega
      have hst1 : S1.sticky < 2 := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]; exact hst
      have hres := ih (S := S1) hseen1 hlen1 hle1 hst1
      obtain ⟨hdigs, hndig, hsticky, hseen', hlead, hint⟩ := hres
      have htake' : (c :: cs).take (800 - S.ndig) =
          c :: cs.take (799 - S.ndig) := by
        have hs : 800 - S.ndig = (799 - S.ndig) + 1 := by omega
        rw [hs, List.take_succ_cons]
      have hdrop' : (c :: cs).drop (800 - S.ndig) =
          cs.drop (799 - S.ndig) := by
        have hs : 800 - S.ndig = (799 - S.ndig) + 1 := by omega
        rw [hs, List.drop_succ_cons]
      have hp : S1.digs = S.digs ++ [c] := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]
      have hndp : S1.ndig = S.ndig + 1 := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]
      have hstp : S1.sticky = S.sticky := by simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]
      have hintp : S1.intCount = S.intCount + 1 := by simp [S1, F64Sc.setField]
      have hrem1 : 800 - S1.ndig = 799 - S.ndig := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdigs, hrem1, htake', hp]
        simp [List.append_assoc]
      · rw [hndig, hrem1, htake', hndp]
        simp [List.length_append]
        omega
      · rw [hsticky, hrem1, hdrop', hstp]
      · rw [hseen']
      · rw [hlead]
        simp [S1, hfrac, F64Sc.setField, F64Sc.pushDigit]
      · rw [hint, hintp]
        simp
        omega
    · have hge : S.ndig = 800 := by omega
      by_cases hc : c.toNat = 48
      · have hfrac : S.stepFrac c = S := by
          unfold F64Sc.stepFrac
          simp [hseen, hge, hc, F64Sc.setField]
        have hS1 : S1 = S.setField .intCount (S.intCount + 1) := by
          simp [S1, hfrac, F64Sc.setField]
        have hseen1 : S1.seen = 1 := by simp [hS1, F64Sc.setField, hseen]
        have hlen1 : S1.digs.length = S1.ndig := by simpa [hS1, F64Sc.setField] using hlen
        have hle1 : S1.ndig ≤ 800 := by simpa [hS1, F64Sc.setField] using hle
        have hst1 : S1.sticky < 2 := by simpa [hS1, F64Sc.setField] using hst
        have hres := ih (S := S1) hseen1 hlen1 hle1 hst1
        obtain ⟨hdigs, hndig, hsticky, hseen', hlead, hint⟩ := hres
        have hrem : 800 - S.ndig = 0 := by omega
        have hdropc : (c :: cs).drop (800 - S.ndig) = c :: cs := by simp [hrem]
        have hceq : c = 0x30 := by
          apply UInt8.toNat_inj.mp
          rw [hc]; rfl
        have hany : ((c :: cs).any (fun b => b != 0x30)) = cs.any (fun b => b != 0x30) := by
          simp [List.any_cons, hceq]
        have hS1rem : 800 - S1.ndig = 0 := by simp [hS1, F64Sc.setField]; omega
        have hS1digs : S1.digs = S.digs := by simp [hS1, F64Sc.setField]
        have hS1nd : S1.ndig = S.ndig := by simp [hS1, F64Sc.setField]
        have hS1lead : S1.leadZeros = S.leadZeros := by simp [hS1, F64Sc.setField]
        have hS1st : S1.sticky = S.sticky := by simp [hS1, F64Sc.setField]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdigs, hS1nd, hS1digs]; simp [hrem, hS1rem]
        · rw [hndig, hS1nd]; simp [hrem, hS1rem]
        · rw [hsticky, hS1rem]
          simp [hrem, hS1st, hS1nd, hdropc, hany]
        · exact hseen'
        · rw [hlead, hS1lead]
        · rw [hint, hS1, F64Sc.setField]
          simp
          omega
      · have hfrac : S.stepFrac c = S.setField .sticky 1 := by
          unfold F64Sc.stepFrac
          simp [hseen, hge, hc, F64Sc.setField]
        let S2 := S.setField .sticky 1
        have hS1 : S1 = (S.setField .intCount (S.intCount + 1)).setField .sticky 1 := by
          simp [S1, hfrac, F64Sc.setField]
        have hseen1 : S1.seen = 1 := by simp [hS1, F64Sc.setField, hseen]
        have hlen1 : S1.digs.length = S1.ndig := by simpa [hS1, F64Sc.setField] using hlen
        have hle1 : S1.ndig ≤ 800 := by simpa [hS1, F64Sc.setField] using hle
        have hst1 : S1.sticky < 2 := by simp [hS1, F64Sc.setField]
        have hres := ih (S := S1) hseen1 hlen1 hle1 hst1
        obtain ⟨hdigs, hndig, hsticky, hseen', hlead, hint⟩ := hres
        have hrem : 800 - S.ndig = 0 := by omega
        have hdropc : (c :: cs).drop (800 - S.ndig) = c :: cs := by simp [hrem]
        have hcne : c ≠ 0x30 := by
          intro h; apply hc; rw [h]; rfl
        have hany : ((c :: cs).any (fun b => b != 0x30)) = true := by
          simp [List.any_cons, hcne]
        have hS1rem : 800 - S1.ndig = 0 := by simp [hS1, F64Sc.setField]; omega
        have hS1digs : S1.digs = S.digs := by simp [hS1, F64Sc.setField]
        have hS1nd : S1.ndig = S.ndig := by simp [hS1, F64Sc.setField]
        have hS1lead : S1.leadZeros = S.leadZeros := by simp [hS1, F64Sc.setField]
        have hS1st : S1.sticky = 1 := by simp [hS1, F64Sc.setField]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdigs, hS1nd, hS1digs]; simp [hrem, hS1rem]
        · rw [hndig, hS1nd]; simp [hrem, hS1rem]
        · rw [hsticky]
          simp [hS1st, hS1nd, hS1rem, hrem, hdropc, hany]
        · exact hseen'
        · rw [hlead, hS1lead]
        · rw [hint]
          simp [hS1, F64Sc.setField]
          omega


theorem foldStep_stepFrac_seen_zero_capture {S : F64Sc} (ds : Bytes)
    (hseen : S.seen = 0) (hdigs : S.digs = []) (hnd : S.ndig = 0)
    (hst : S.sticky = 0) :
    let T := foldStep F64Sc.stepFrac S ds
    T.digs = (stripLeadingZeros ds).take 800 ∧
    T.ndig = ((stripLeadingZeros ds).take 800).length ∧
    T.sticky = (if (stripLeadingZeros ds).drop 800 |>.any (fun b => b != 0x30)
      then 1 else 0) ∧
    T.seen = (if stripLeadingZeros ds = [] then 0 else 1) ∧
    T.leadZeros = S.leadZeros + leadingZerosBytes ds := by
  induction ds generalizing S with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [foldStep, hseen, hdigs, hnd, hst, stripLeadingZeros, leadingZerosBytes]
  | cons c cs ih =>
    by_cases hc : c.toNat = 48
    · have hceq : c = 0x30 := by
        apply UInt8.toNat_inj.mp
        rw [hc]; rfl
      have hstep : F64Sc.stepFrac S c = S.setField .leadZeros (S.leadZeros + 1) :=
        F64Sc.stepFrac_seen_zero_zero S c hseen hc
      rw [foldStep, hstep]
      let S1 := S.setField .leadZeros (S.leadZeros + 1)
      have hseen1 : S1.seen = 0 := by simp [S1, F64Sc.setField, hseen]
      have hdigs1 : S1.digs = [] := by simp [S1, F64Sc.setField, hdigs]
      have hnd1 : S1.ndig = 0 := by simp [S1, F64Sc.setField, hnd]
      have hst1 : S1.sticky = 0 := by simp [S1, F64Sc.setField, hst]
      have hres := ih (S := S1) hseen1 hdigs1 hnd1 hst1
      obtain ⟨hdigs', hnd', hst', hseen', hlead⟩ := hres
      have hstrip : stripLeadingZeros (c :: cs) = stripLeadingZeros cs := by
        simp [stripLeadingZeros, hceq]
      have hleadB : leadingZerosBytes (c :: cs) = 1 + leadingZerosBytes cs := by
        simp [leadingZerosBytes, hceq]
      have hS1lead : S1.leadZeros = S.leadZeros + 1 := by simp [S1, F64Sc.setField]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hdigs', hstrip]
      · rw [hnd', hstrip]
      · rw [hst', hstrip]
      · rw [hseen', hstrip]
      · rw [hlead, hS1lead, hleadB]
        omega
    · have hceq : c ≠ 0x30 := by
        intro h
        apply hc
        rw [h]; rfl
      have hstep : F64Sc.stepFrac S c = F64Sc.pushDigit (S.setField .seen 1) c :=
        F64Sc.stepFrac_seen_zero_nz S c hseen hc
      rw [foldStep, hstep]
      let S1 := F64Sc.pushDigit (S.setField .seen 1) c
      have hseen1 : S1.seen = 1 := by simp [S1, F64Sc.pushDigit, F64Sc.setField]
      have hdigs1 : S1.digs = [c] := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hdigs]
      have hnd1 : S1.ndig = 1 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hnd]
      have hst1 : S1.sticky < 2 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hst]
      have hlen1 : S1.digs.length = S1.ndig := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hdigs, hnd]
      have hle1 : S1.ndig ≤ 800 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hnd]
      have hstickyS1 : S1.sticky = 0 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hst]
      have hres := foldStep_stepFrac_seen_one_capture (S := S1) cs hseen1 hlen1 hle1 hst1
      obtain ⟨hdigs', hnd', hst', hseen', hlead'⟩ := hres
      have hstrip : stripLeadingZeros (c :: cs) = c :: cs := by
        simp [stripLeadingZeros, hceq]
      have hleadB : leadingZerosBytes (c :: cs) = 0 := by
        simp [leadingZerosBytes, hceq]
      have hS1lead : S1.leadZeros = S.leadZeros := by simp [S1, F64Sc.pushDigit, F64Sc.setField]
      have htake : (c :: cs).take 800 = c :: cs.take 799 := by
        rw [show 800 = 799 + 1 by rfl, List.take_succ_cons]
      have hdrop : (c :: cs).drop 800 = cs.drop 799 := by
        rw [show 800 = 799 + 1 by rfl, List.drop_succ_cons]
      have hp : S1.digs = S.digs ++ [c] := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hdigs]
      have hrem : 800 - S1.ndig = 799 := by simp [hnd1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hdigs', hrem, hstrip, htake, hp, hdigs]
        simp
      · rw [hnd', hrem, hstrip, htake, hnd1]
        simp
        omega
      · rw [hst', hrem, hstrip, hdrop, hstickyS1]
        simp
      · rw [hseen', hstrip]
        simp [hceq]
      · rw [hlead', hS1lead, hleadB]
        omega


theorem parseFracExp_nondot {c : UInt8} {rest : Bytes} (hc : c ≠ 0x2E) :
    parseFracExp (c :: rest) =
      (match parseExp (c :: rest) with
       | none => none
       | some (sgn, ed, r) => some (none, sgn, ed, r)) := by
  unfold parseFracExp
  simp [hc]
  rfl

theorem fracAfter_digits_nil {rest : Bytes} (h : (takeDigits rest).1 = []) :
    fracAfter rest = none := by
  simp [fracAfter, h]

theorem fracAfter_digits_some {rest : Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes}
    (h : (takeDigits rest).1 ≠ [])
    (hp : parseExp (takeDigits rest).2 = some (sgn, ed, r)) :
    fracAfter rest = some (some (takeDigits rest).1, sgn, ed, r) := by
  simp [fracAfter, h, hp]

theorem fracAfter_digits_none {rest : Bytes}
    (h : (takeDigits rest).1 ≠ [])
    (hp : parseExp (takeDigits rest).2 = none) :
    fracAfter rest = none := by
  simp [fracAfter, h, hp]


theorem f64_scan_tail_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hdwf : S.DigWf)
    (hExpSign : S.expSign = 1) (hExpMag : S.expMag = 0)
    (hlead : S.leadZeros + (e - p) ≤ 9223372036854775807) :
    let ds := List.take (e - p) (List.drop p pblk)
    match parseFracExp ds with
    | none =>
      ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanTail
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        F64ScratchAt blk' S'
    | some (frac, sgn, ed, r) =>
      if r = [] then
        ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanTail
            (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' ∧ TailState S S' frac sgn ed
      else
        ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanTail
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' := by
  intro ds
  by_cases hpe : p = e
  · -- empty tail
    have hsuf : List.take (e - p) (List.drop p pblk) = [] := by
      have hl := take_drop_length_eq pblk p e hp he
      have hlen : (List.take (e - p) (List.drop p pblk)).length = 0 := by
        rw [hl]; omega
      exact List.eq_nil_of_length_eq_zero hlen
    have hds : ds = [] := by simpa [ds] using hsuf
    have hpar : parseFracExp ds = some (none, none, none, []) := by
      rw [hds]; simp [parseFracExp, parseExp]
    have hDotF : EvE Gen.prog ⟨lc, m, false⟩ f64DotCond (boolVal false) := by
      have h := evPtrLtLandFalse (lc := lc) (m := m) (f64ByteCmp .eq 46) h3 h1 (by omega)
      simpa [f64DotCond] using h
    have hDotSkip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite f64DotCond f64ScanFracBranch .skip) .normal ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64DotCond) (a := f64ScanFracBranch) (b := .skip)
        (vc := boolVal false) (bc := false) hDotF (truthy_boolVal false)
        (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
      simpa using h
    have hExp := f64_scan_exp_phase_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
      (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
      h1 h2 h3 hmP hmS hspne he hp hAt hExpSign hExpMag
    dsimp only at hExp
    rw [hsuf] at hExp
    simp only [parseExp] at hExp
    obtain ⟨lE, blkE, SE, hExpEx, hAtE, hEqE⟩ := hExp
    have hWhole := ExS.seq hDotSkip hExpEx
    rw [hpar]
    dsimp only
    rw [if_pos rfl]
    refine ⟨lE, blkE, SE, by simpa [f64ScanTail] using hWhole, hAtE, ?_⟩
    simpa [TailState, ExpPhase] using hEqE
  · have hpLtE : p < e := by omega
    have hlt : p < pblk.length := by omega
    let c := pblk.get ⟨p, hlt⟩
    have hc : pblk[p]? = some c := by dsimp only [c]; exact List.getElem?_eq_getElem hlt
    have hds : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := by
      dsimp only [ds, c]
      exact sw_slice_step pblk p e hpLtE he (pblk.get ⟨p, hlt⟩) hc
    have hDotDec := evPtrLtEqAt (lc := lc) (m := m) (pb := pb) (off := p) (e := e)
      (pblk := pblk) (c := c) 46 h3 h1 hmP he hpLtE hc (by decide)
    have hDotEv : EvE Gen.prog ⟨lc, m, false⟩ f64DotCond
        (boolVal (decide (c.toNat = 46))) := by
      simpa [f64DotCond] using hDotDec
    by_cases hcDot : c.toNat = 46
    · -- fraction branch
      have hdecT : decide (c.toNat = 46) = true := decide_eq_true hcDot
      have hDotT : EvE Gen.prog ⟨lc, m, false⟩ f64DotCond (boolVal true) := by
        simpa [hdecT] using hDotEv
      have cEqDot : c = 0x2E := by
        apply UInt8.toNat_inj.mp
        rw [hcDot]; rfl
      let p1 := p + 1
      have hp1le : p1 ≤ e := by omega
      let rest1 := List.take (e - p1) (List.drop p1 pblk)
      have hds' : ds = c :: rest1 := by
        rw [hds]
      let lc1 := lc.upd 3 (.ptr pb p1)
      have h3_1 : lc1 3 = some (.ptr pb p1) := by simp [lc1]
      have h1_1 : lc1 1 = some (.ptr pb e) := by simpa [lc1] using h1
      have h2_1 : lc1 2 = some (.ptr sp 0) := by simpa [lc1] using h2
      have hAdv : ExS Gen.prog ⟨lc, m, false⟩ f64AdvP .normal
          ⟨lc1, m, false⟩ := by
        have h := exsAdvP (lc := lc) (m := m) (pb := pb) (off := p)
          (blk := pblk) h3 hmP (by omega)
        simpa [p1, lc1] using h
      have hleadFrac : S.leadZeros + (e - p1) ≤ 9223372036854775807 := by
        have h0 : e - p1 ≤ e - p := by omega
        omega
      have hFrac := f64_frac_digits_exs (lc := lc1) (m := m) (pb := pb) (sp := sp)
        (p := p1) (e := e) (S := S) (pblk := pblk) (blk := blk)
        h1_1 h2_1 h3_1 hmP hmS hspne he hp1le hAt hdwf hleadFrac
      dsimp only at hFrac
      by_cases htd : (takeDigits (List.take (e - p1) (List.drop p1 pblk))).1 = []
      · -- no fraction digit
        have hFracR : ∃ l' blk' S', ExS Gen.prog ⟨lc1, m, false⟩ f64ScanFracDigits
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
            F64ScratchAt blk' S' := by
          simpa [rest1, if_pos htd] using hFrac
        obtain ⟨lF, blkF, SF, hFracEx, hAtF⟩ := hFracR
        have hFracBranchEx : ExS Gen.prog ⟨lc, m, false⟩ f64ScanFracBranch
            (.ret (some (.int IntTy.i32 0))) ⟨lF, m.upd sp blkF, false⟩ := by
          have h := ExS.seq hAdv hFracEx
          simpa [f64ScanFracBranch] using h
        have hDotEx : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64DotCond f64ScanFracBranch .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨lF, m.upd sp blkF, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64DotCond) (a := f64ScanFracBranch) (b := .skip)
            (vc := boolVal true) (bc := true) hDotT (truthy_boolVal true) hFracBranchEx
          simpa using h
        have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (a := .ite f64DotCond f64ScanFracBranch .skip) (b := f64ScanAfterDot) hDotEx
        have hpar : parseFracExp ds = none := by
          rw [hds', cEqDot]
          exact fracAfter_digits_nil (rest := rest1) (by simpa [rest1] using htd)
        rw [hpar]
        refine ⟨lF, blkF, SF, by simpa [f64ScanTail] using hWhole, hAtF⟩
      · -- digits present
        have hFracN : ∃ l' blk' S', ExS Gen.prog ⟨lc1, m, false⟩ f64ScanFracDigits .normal
            ⟨l', m.upd sp blk', false⟩ ∧
            l' 1 = lc1 1 ∧ l' 2 = lc1 2 ∧
            l' 3 = some (.ptr pb (p1 + (takeDigits (List.take (e - p1) (List.drop p1 pblk))).1.length)) ∧
            F64ScratchAt blk' S' ∧
            S' = foldStep F64Sc.stepFrac S (takeDigits (List.take (e - p1) (List.drop p1 pblk))).1 ∧
            S'.DigWf := by
          simpa [rest1, if_neg htd] using hFrac
        obtain ⟨lF, blkF, SF, hFracEx, hl1F, hl2F, hl3F, hAtF, hSfEq, hSfWf⟩ := hFracN
        let digits := (takeDigits rest1).1
        let rem := (takeDigits rest1).2
        let p2 := p1 + digits.length
        have htakeF : (takeDigits (List.take (e - p1) (List.drop p1 pblk))).1 = digits := rfl
        have hSfEq' : SF = foldStep F64Sc.stepFrac S digits := by
          simpa [digits, rest1] using hSfEq
        have h3F : lF 3 = some (.ptr pb p2) := by
          have h := hl3F
          rw [htakeF] at h
          simpa [p2] using h
        have h1F : lF 1 = some (.ptr pb e) := by rw [hl1F]; exact h1_1
        have h2F : lF 2 = some (.ptr sp 0) := by rw [hl2F]; exact h2_1
        have hlenRest : rest1.length = e - p1 := by
          dsimp only [rest1]
          exact take_drop_length_eq pblk p1 e hp1le he
        have htds : rest1 = digits ++ rem := by
          dsimp only [digits, rem]; exact takeDigits_append rest1
        have hlenTD := congrArg List.length htds
        simp only [List.length_append] at hlenTD
        have hp2le : p2 ≤ e := by
          dsimp only [p2]; omega
        have hremLen : p2 + rem.length = e := by
          dsimp only [p2]; omega
        have hsuf2 : List.take (e - p2) (List.drop p2 pblk) = rem := by
          let dsTmp := List.take (e - p1) (List.drop p1 pblk)
          have h := take_drop_after_takeDigits pblk p1 e hp1le he
          have htake : (takeDigits dsTmp).1 = digits := by
            simpa [dsTmp] using htakeF
          have hp2eq : p1 + (takeDigits dsTmp).1.length = p2 := rfl
          rw [← hp2eq, h]
        have hmPF : (m.upd sp blkF) pb = some pblk := by
          simp [Mem.upd, Ne.symm hspne, hmP]
        have hmSF : (m.upd sp blkF) sp = some blkF := by simp [Mem.upd]
        have hExpSignF : SF.expSign = 1 := by
          rw [hSfEq']; simpa [foldStep_stepFrac_expSign] using hExpSign
        have hExpMagF : SF.expMag = 0 := by
          rw [hSfEq']; simpa [foldStep_stepFrac_expMag] using hExpMag
        have hExp := f64_scan_exp_phase_exs (lc := lF) (m := m.upd sp blkF)
          (pb := pb) (sp := sp) (p := p2) (e := e) (S := SF) (pblk := pblk)
          (blk := blkF) h1F h2F h3F hmPF hmSF hspne he hp2le hAtF
          hExpSignF hExpMagF
        dsimp only at hExp
        rw [hsuf2] at hExp
        have hFracBranchExN : ExS Gen.prog ⟨lc, m, false⟩ f64ScanFracBranch .normal
            ⟨lF, m.upd sp blkF, false⟩ := by
          have h := ExS.seq hAdv hFracEx
          simpa [f64ScanFracBranch] using h
        have hDotExN : ExS Gen.prog ⟨lc, m, false⟩
            (.ite f64DotCond f64ScanFracBranch .skip)
            .normal ⟨lF, m.upd sp blkF, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
            (c := f64DotCond) (a := f64ScanFracBranch) (b := .skip)
            (vc := boolVal true) (bc := true) hDotT (truthy_boolVal true) hFracBranchExN
          simpa using h
        cases hPE : parseExp rem with
        | none =>
          have hExp' : ∃ l' blk' S', ExS Gen.prog ⟨lF, m.upd sp blkF, false⟩
              f64ScanAfterDot (.ret (some (.int IntTy.i32 0)))
              ⟨l', (m.upd sp blkF).upd sp blk', false⟩ ∧ F64ScratchAt blk' S' := by
            simpa [hPE] using hExp
          obtain ⟨lE, blkE, SE, hAfterEx, hAtE⟩ := hExp'
          have hWhole := ExS.seq hDotExN hAfterEx
          have hpar : parseFracExp ds = none := by
            rw [hds', cEqDot]
            have := fracAfter_digits_none (rest := rest1) htd (by simpa [rem] using hPE)
            exact this
          rw [hpar]
          refine ⟨lE, blkE, SE, ?_, hAtE⟩
          have hWhole' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanTail
              (.ret (some (.int IntTy.i32 0))) ⟨lE, m.upd sp blkE, false⟩ := by
            have hmem : (m.upd sp blkF).upd sp blkE = m.upd sp blkE :=
              Mem.upd_upd_same m sp blkF blkE
            have hw := hWhole
            -- rewrite memory in state
            rw [hmem] at hw
            simpa [f64ScanTail] using hw
          exact hWhole'
        | some x =>
          rcases x with ⟨sgn, ed, r⟩
          have hExp' : (if r = [] then
              ∃ l' blk' S', ExS Gen.prog ⟨lF, m.upd sp blkF, false⟩
                f64ScanAfterDot (.ret (some (.int IntTy.i32 1)))
                ⟨l', (m.upd sp blkF).upd sp blk', false⟩ ∧
              F64ScratchAt blk' S' ∧
              S' = (SF.setField .expSign (expSignWordOf sgn)).setField .expMag (expMagOf ed)
            else
              ∃ l' blk' S', ExS Gen.prog ⟨lF, m.upd sp blkF, false⟩
                f64ScanAfterDot (.ret (some (.int IntTy.i32 0)))
                ⟨l', (m.upd sp blkF).upd sp blk', false⟩ ∧
              F64ScratchAt blk' S') := by
            simpa [hPE] using hExp
          have hpar : parseFracExp ds =
              some (some digits, sgn, ed, r) := by
            rw [hds', cEqDot]
            change fracAfter rest1 = some (some digits, sgn, ed, r)
            exact fracAfter_digits_some (rest := rest1) htd (by simpa [rem] using hPE)
          rw [hpar]
          dsimp only
          by_cases hr : r = []
          · rw [if_pos hr]
            rw [if_pos hr] at hExp'
            obtain ⟨lE, blkE, SE, hAfterEx, hAtE, hEqE⟩ := hExp'
            have hWhole := ExS.seq hDotExN hAfterEx
            have hmem : (m.upd sp blkF).upd sp blkE = m.upd sp blkE :=
              Mem.upd_upd_same m sp blkF blkE
            rw [hmem] at hWhole
            have hWhole' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanTail
                (.ret (some (.int IntTy.i32 1))) ⟨lE, m.upd sp blkE, false⟩ := by
              simpa [f64ScanTail] using hWhole
            refine ⟨lE, blkE, SE, hWhole', hAtE, ?_⟩
            unfold TailState ExpPhase
            simpa [hSfEq'] using hEqE
          · rw [if_neg hr]
            rw [if_neg hr] at hExp'
            obtain ⟨lE, blkE, SE, hAfterEx, hAtE⟩ := hExp'
            have hWhole := ExS.seq hDotExN hAfterEx
            have hmem : (m.upd sp blkF).upd sp blkE = m.upd sp blkE :=
              Mem.upd_upd_same m sp blkF blkE
            rw [hmem] at hWhole
            exact ⟨lE, blkE, SE, by simpa [f64ScanTail] using hWhole, hAtE⟩
    · -- no dot
      have hdecF : decide (c.toNat = 46) = false := by simp [hcDot]
      have hDotF : EvE Gen.prog ⟨lc, m, false⟩ f64DotCond (boolVal false) := by
        simpa [hdecF] using hDotEv
      have hDotSkip : ExS Gen.prog ⟨lc, m, false⟩
          (.ite f64DotCond f64ScanFracBranch .skip) .normal ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64DotCond) (a := f64ScanFracBranch) (b := .skip)
          (vc := boolVal false) (bc := false) hDotF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
        simpa using h
      have hcNotDot : c ≠ 0x2E := by
        intro h; apply hcDot; rw [h]; rfl
      have hds' : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := hds
      have hExp := f64_scan_exp_phase_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
        (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
        h1 h2 h3 hmP hmS hspne he hp hAt hExpSign hExpMag
      dsimp only at hExp
      have hFracExpEq : parseFracExp ds =
          (match parseExp ds with
           | none => none
           | some (sgn, ed, r) => some (none, sgn, ed, r)) := by
        rw [hds']
        exact parseFracExp_nondot hcNotDot
      cases hPE : parseExp ds with
      | none =>
        have hPEd : parseExp (List.take (e - p) (List.drop p pblk)) = none := by
          simpa [ds] using hPE
        have hExp' : ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
            F64ScratchAt blk' S' := by
          simpa [hPEd] using hExp
        obtain ⟨lE, blkE, SE, hAfterEx, hAtE⟩ := hExp'
        have hWhole := ExS.seq hDotSkip hAfterEx
        rw [hFracExpEq, hPE]
        exact ⟨lE, blkE, SE, by simpa [f64ScanTail] using hWhole, hAtE⟩
      | some x =>
        rcases x with ⟨sgn, ed, r⟩
        have hPEd : parseExp (List.take (e - p) (List.drop p pblk)) = some (sgn, ed, r) := by
          simpa [ds] using hPE
        have hExp' : (if r = [] then
            ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
              (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
            F64ScratchAt blk' S' ∧
            S' = (S.setField .expSign (expSignWordOf sgn)).setField .expMag (expMagOf ed)
          else
            ∃ l' blk' S', ExS Gen.prog ⟨lc, m, false⟩ f64ScanAfterDot
              (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
            F64ScratchAt blk' S') := by
          simpa [hPEd] using hExp
        rw [hFracExpEq, hPE]
        dsimp only
        by_cases hr : r = []
        · rw [if_pos hr]
          rw [if_pos hr] at hExp'
          obtain ⟨lE, blkE, SE, hAfterEx, hAtE, hEqE⟩ := hExp'
          have hWhole := ExS.seq hDotSkip hAfterEx
          refine ⟨lE, blkE, SE, by simpa [f64ScanTail] using hWhole, hAtE, ?_⟩
          unfold TailState ExpPhase
          simpa using hEqE
        · rw [if_neg hr]
          rw [if_neg hr] at hExp'
          obtain ⟨lE, blkE, SE, hAfterEx, hAtE⟩ := hExp'
          have hWhole := ExS.seq hDotSkip hAfterEx
          exact ⟨lE, blkE, SE, by simpa [f64ScanTail] using hWhole, hAtE⟩


def f64I64Cast32 (k : Nat) : Expr := .cast ⟨64, true⟩ (f64C32 k)
def f64U64Cast32 (k : Nat) : Expr := .cast ⟨64, false⟩ (f64C32 k)
def f64NestedFld (o1 o2 : Nat) : Expr := .field (.field (.var 2) o1) o2
def f64StoreNestedI32 (o1 o2 v : Nat) : Stmt :=
  .store (.int ⟨32, true⟩) (f64NestedFld o1 o2) (f64C32 v)

def f64ScanInitThen (rest : Stmt) : Stmt :=
  .seq (.set 3 (.var 0))
    (.seq (f64StoreI32 3020 0)
      (.seq (f64StoreI32 3024 0)
        (.seq (f64StoreI32 3028 0)
          (.seq (f64StoreI32 3032 0)
            (.seq (f64StoreI32 3036 1)
              (.seq (f64StoreI64E 3040 (f64I64Cast32 0))
                (.seq (f64StoreI64E 3048 (f64I64Cast32 0))
                  (.seq (f64StoreU64E 3056 (f64U64Cast32 0))
                    (.seq (f64StoreNestedI32 800 736 0)
                      (.seq (f64StoreNestedI32 1540 736 0)
                        (.seq (f64StoreNestedI32 2280 736 0) rest)))))))))))

def f64ScanMinusStmt : Stmt :=
  .ite f64MinusCond (.seq (f64StoreI32 3020 1) f64AdvP) .skip

def f64ScanEmptyStmt : Stmt := .ite f64PtrGeP (f64Ret 0) .skip

def f64ScanZeroBranch : Stmt :=
  .seq (f64StoreI64E 3040 (f64I64Cast32 1))
    (.seq (f64StoreI64E 3048 (f64I64Cast32 1)) f64AdvP)

def f64ScanIntBranch : Stmt :=
  .ite (f64ByteCmp .eq 48)
    f64ScanZeroBranch
    (.ite f64FirstDigitCond Gen.tg3json__f64_scan_loop0 (f64Ret 0))

def f64ScanScanBody : Stmt :=
  f64ScanInitThen
    (.seq f64ScanMinusStmt
      (.seq f64ScanEmptyStmt
        (.seq f64ScanIntBranch f64ScanTail)))

theorem f64_scan_body_eq : Gen.tg3json__f64_scan.body = f64ScanScanBody := by
  simp only [Gen.tg3json__f64_scan, f64ScanScanBody, f64ScanInitThen, f64ScanMinusStmt,
    f64ScanEmptyStmt, f64ScanIntBranch, f64ScanZeroBranch, f64ScanTail,
    f64ScanFracBranch, f64ScanAfterDot, f64ScanFracDigits, f64ScanExpStmt,
    f64ScanExpDigits, f64ScanExpBranch, f64ScanExpSignStmt, f64ExpSignExpr,
    f64StoreExpSign, f64ScanBadStmt, f64ScanFinal,
    f64AdvP, f64Ret, f64StoreI32, f64StoreI32E, f64StoreI64E, f64StoreU64E, f64StoreNestedI32,
    f64NestedFld, f64I64Cast32, f64U64Cast32, f64C32, f64C32u, f64C64u, f64Fld, f64LoadI32,
    f64LoadI64, f64LoadU64, f64PtrGeP, f64PtrNeP, f64PtrLtP,
    f64MinusCond, f64ByteP, f64ByteCmp, f64DotCond, f64ExpCond, f64ExpSignCond,
    f64BadDigitCond, f64FirstDigitCond, f64LoopCond, f64ByteEq48, f64ByteNe48,
    f64NDigLt800, f64SeenZeroCond,
    Gen.tg3json__f64_scan_loop0, IntTy.i32]


def f64InitialSc : F64Sc :=
  { digs := [], numLen := 0, denLen := 0, tmpLen := 0, neg := 0, ndig := 0,
    sticky := 0, seen := 0, expSign := 1, intCount := 0, leadZeros := 0, expMag := 0 }

theorem f64_scan_init_then_exs
    {lc : Locals} {m : Mem} {pb sp o e : Nat} {pblk sblk : Block}
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (hmP : m pb = some pblk) (hmS : m sp = some sblk)
    (hspne : sp ≠ pb) (hlen : sblk.length = F64ScratchSize)
    (rest : Stmt) (out : Outcome) (lF : Locals) (mF : Mem)
    (hRest : ∀ (blkI : Block), F64ScratchAt blkI f64InitialSc →
      ExS Gen.prog ⟨lc.upd 3 (.ptr pb o), m.upd sp blkI, false⟩ rest out
        ⟨lF, mF, false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩ (f64ScanInitThen rest) out ⟨lF, mF, false⟩ := by
  let lc3 := lc.upd 3 (.ptr pb o)
  have h3 : lc3 3 = some (.ptr pb o) := by simp [lc3]
  have h1_3 : lc3 1 = some (.ptr pb e) := by simpa [lc3] using h1
  have h2_3 : lc3 2 = some (.ptr sp 0) := by simpa [lc3] using h2
  let S00 := F64Sc.fromBlk sblk
  have hAt00 : F64ScratchAt sblk S00 := F64ScratchAt.fromBlk hlen
  -- field store chain
  obtain ⟨hExNeg, hAtNegRaw⟩ := exsSetField32Const (lc := lc3) (m := m) (sp := sp)
    (blk := sblk) (S := S00) (f := .neg) (v := 0) h2_3 hmS hAt00 rfl
    (by decide : 0 < 256 ^ F64Field.neg.width)
  let b1 := splice sblk 3020 (encodeLE 4 0)
  let S1 := S00.setField .neg 0
  have hAt1 : F64ScratchAt b1 S1 := by simpa [b1, S1] using hAtNegRaw
  have hmS1 : (m.upd sp b1) sp = some b1 := by simp [Mem.upd]
  have hExNeg' : ExS Gen.prog ⟨lc3, m, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b1, false⟩ := by
    simpa [b1, f64StoreI32, f64Fld, f64C32] using hExNeg
  obtain ⟨hExNd, hAtNdRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b1)
    (sp := sp) (blk := b1) (S := S1) (f := .ndig) (v := 0) h2_3 hmS1 hAt1 rfl
    (by decide : 0 < 256 ^ F64Field.ndig.width)
  let b2 := splice b1 3024 (encodeLE 4 0)
  let S2 := S1.setField .ndig 0
  have hAt2 : F64ScratchAt b2 S2 := by simpa [b2, S2] using hAtNdRaw
  have hmS2 : (m.upd sp b2) sp = some b2 := by simp [Mem.upd]
  have hExNd' : ExS Gen.prog ⟨lc3, m.upd sp b1, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3024) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b2, false⟩ := by
    simpa [b2, f64StoreI32, f64Fld, f64C32] using hExNd
  obtain ⟨hExSt, hAtStRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b2)
    (sp := sp) (blk := b2) (S := S2) (f := .sticky) (v := 0) h2_3 hmS2 hAt2 rfl
    (by decide : 0 < 256 ^ F64Field.sticky.width)
  let b3 := splice b2 3028 (encodeLE 4 0)
  let S3 := S2.setField .sticky 0
  have hAt3 : F64ScratchAt b3 S3 := by simpa [b3, S3] using hAtStRaw
  have hmS3 : (m.upd sp b3) sp = some b3 := by simp [Mem.upd]
  have hExSt' : ExS Gen.prog ⟨lc3, m.upd sp b2, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3028) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b3, false⟩ := by
    simpa [b3, f64StoreI32, f64Fld, f64C32] using hExSt
  obtain ⟨hExSe, hAtSeRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b3)
    (sp := sp) (blk := b3) (S := S3) (f := .seen) (v := 0) h2_3 hmS3 hAt3 rfl
    (by decide : 0 < 256 ^ F64Field.seen.width)
  let b4 := splice b3 3032 (encodeLE 4 0)
  let S4 := S3.setField .seen 0
  have hAt4 : F64ScratchAt b4 S4 := by simpa [b4, S4] using hAtSeRaw
  have hmS4 : (m.upd sp b4) sp = some b4 := by simp [Mem.upd]
  have hExSe' : ExS Gen.prog ⟨lc3, m.upd sp b3, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3032) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b4, false⟩ := by
    simpa [b4, f64StoreI32, f64Fld, f64C32] using hExSe
  obtain ⟨hExFn, hAtFnRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b4)
    (sp := sp) (blk := b4) (S := S4) (f := .expSign) (v := 1) h2_3 hmS4 hAt4 rfl
    (by decide : 1 < 256 ^ F64Field.expSign.width)
  let b5 := splice b4 3036 (encodeLE 4 1)
  let S5 := S4.setField .expSign 1
  have hAt5 : F64ScratchAt b5 S5 := by simpa [b5, S5] using hAtFnRaw
  have hmS5 : (m.upd sp b5) sp = some b5 := by simp [Mem.upd]
  have hExFn' : ExS Gen.prog ⟨lc3, m.upd sp b4, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3036) (f64C32 1)) .normal
      ⟨lc3, m.upd sp b5, false⟩ := by
    simpa [b5, f64StoreI32, f64Fld, f64C32] using hExFn
  -- i64 intCount
  have hcastI0 : EvE Gen.prog ⟨lc3, m.upd sp b5, false⟩
      (f64I64Cast32 0) (.int IntTy.i64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b5, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b5, false⟩)
        (.int IntTy.i32 0)) (evalCast_i64_i32_lit 0 (by decide))
  obtain ⟨hExIc, hAtIcRaw⟩ := exsSetField64Const (lc := lc3) (m := m.upd sp b5)
    (sp := sp) (blk := b5) (S := S5) (f := .intCount) (v := 0)
    (e := f64I64Cast32 0) h2_3 hmS5 hAt5 rfl
    (by decide : 0 < 256 ^ F64Field.intCount.width)
    (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI0)
  let b6 := splice b5 3040 (encodeLE 8 0)
  let S6 := S5.setField .intCount 0
  have hAt6 : F64ScratchAt b6 S6 := by simpa [b6, S6] using hAtIcRaw
  have hmS6 : (m.upd sp b6) sp = some b6 := by simp [Mem.upd]
  have hExIc' : ExS Gen.prog ⟨lc3, m.upd sp b5, false⟩
      (.store (.int ⟨64, true⟩) (f64Fld 3040) (f64I64Cast32 0)) .normal
      ⟨lc3, m.upd sp b6, false⟩ := by
    simpa [b6, f64StoreI64E, f64Fld] using hExIc
  -- i64 leadZeros
  have hcastI0' : EvE Gen.prog ⟨lc3, m.upd sp b6, false⟩
      (f64I64Cast32 0) (.int IntTy.i64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b6, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b6, false⟩)
        (.int IntTy.i32 0)) (evalCast_i64_i32_lit 0 (by decide))
  obtain ⟨hExLz, hAtLzRaw⟩ := exsSetField64Const (lc := lc3) (m := m.upd sp b6)
    (sp := sp) (blk := b6) (S := S6) (f := .leadZeros) (v := 0)
    (e := f64I64Cast32 0) h2_3 hmS6 hAt6 rfl
    (by decide : 0 < 256 ^ F64Field.leadZeros.width)
    (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI0')
  let b7 := splice b6 3048 (encodeLE 8 0)
  let S7 := S6.setField .leadZeros 0
  have hAt7 : F64ScratchAt b7 S7 := by simpa [b7, S7] using hAtLzRaw
  have hmS7 : (m.upd sp b7) sp = some b7 := by simp [Mem.upd]
  have hExLz' : ExS Gen.prog ⟨lc3, m.upd sp b6, false⟩
      (.store (.int ⟨64, true⟩) (f64Fld 3048) (f64I64Cast32 0)) .normal
      ⟨lc3, m.upd sp b7, false⟩ := by
    simpa [b7, f64StoreI64E, f64Fld] using hExLz
  -- u64 expMag
  have hcastU0 : evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by
    have h := evalCast_u64_i32_small 0 (by decide)
    simpa [evalCast, IntTy.toInt, IntTy.i32] using h
  have hcastUE : EvE Gen.prog ⟨lc3, m.upd sp b7, false⟩
      (f64U64Cast32 0) (.int IntTy.u64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b7, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b7, false⟩)
        (.int IntTy.i32 0)) hcastU0
  have hExEmRaw := exsSetFieldU64Expr (lc := lc3) (m := m.upd sp b7)
    (sp := sp) (blk := b7) (S := S7) (f := .expMag) (v := 0)
    (e := f64U64Cast32 0) h2_3 hmS7 hAt7 rfl
    (by decide : 0 < 256 ^ F64Field.expMag.width) hcastUE
  let b8 := splice b7 3056 (encodeLE 8 0)
  let S8 := S7.setField .expMag 0
  have hAt8 : F64ScratchAt b8 S8 := by simpa [b8, S8] using hExEmRaw.2
  have hmS8 : (m.upd sp b8) sp = some b8 := by simp [Mem.upd]
  have hExEm' : ExS Gen.prog ⟨lc3, m.upd sp b7, false⟩
      (.store (.int ⟨64, false⟩) (f64Fld 3056) (f64U64Cast32 0)) .normal
      ⟨lc3, m.upd sp b8, false⟩ := by
    simpa [b8, f64StoreU64E, f64Fld] using hExEmRaw.1
  -- nested numLen, denLen, tmpLen
  have hExNl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b8)
    (sp := sp) (blk := b8) (o1 := 800) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS8 (by rw [hAt8.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b8, false⟩) (.int IntTy.i32 0))
  let b9 := splice b8 1536 (encodeLE 4 0)
  have hAt9 : F64ScratchAt b9 (S8.setField .numLen 0) := by
    have h := F64ScratchAt.setField (blk := b8) (S := S8) (f := .numLen) (v := 0) hAt8
      (by decide : 0 < 256 ^ F64Field.numLen.width)
    have hoff : (800 + 736) = F64Field.numLen.off := by decide
    -- b9 definitional splice at 1536
    simpa [b9, F64Field.off_numLen] using h
  have hmS9 : (m.upd sp b9) sp = some b9 := by simp [Mem.upd]
  have hExNl' : ExS Gen.prog ⟨lc3, m.upd sp b8, false⟩
      (f64StoreNestedI32 800 736 0) .normal ⟨lc3, m.upd sp b9, false⟩ := by
    have h := hExNl
    simpa [b9, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hExDl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b9)
    (sp := sp) (blk := b9) (o1 := 1540) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS9 (by rw [hAt9.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b9, false⟩) (.int IntTy.i32 0))
  let b10 := splice b9 2276 (encodeLE 4 0)
  have hAt10 : F64ScratchAt b10 ((S8.setField .numLen 0).setField .denLen 0) := by
    have h := F64ScratchAt.setField (blk := b9) (S := S8.setField .numLen 0)
      (f := .denLen) (v := 0) hAt9 (by decide : 0 < 256 ^ F64Field.denLen.width)
    simpa [b10, F64Field.off_denLen] using h
  have hmS10 : (m.upd sp b10) sp = some b10 := by simp [Mem.upd]
  have hExDl' : ExS Gen.prog ⟨lc3, m.upd sp b9, false⟩
      (f64StoreNestedI32 1540 736 0) .normal ⟨lc3, m.upd sp b10, false⟩ := by
    have h := hExDl
    simpa [b10, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hExTl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b10)
    (sp := sp) (blk := b10) (o1 := 2280) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS10 (by rw [hAt10.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b10, false⟩) (.int IntTy.i32 0))
  let b11 := splice b10 3016 (encodeLE 4 0)
  let SI := ((S8.setField .numLen 0).setField .denLen 0).setField .tmpLen 0
  have hAt11 : F64ScratchAt b11 SI := by
    have h := F64ScratchAt.setField (blk := b10)
      (S := (S8.setField .numLen 0).setField .denLen 0)
      (f := .tmpLen) (v := 0) hAt10 (by decide : 0 < 256 ^ F64Field.tmpLen.width)
    simpa [b11, SI, F64Field.off_tmpLen] using h
  have hExTl' : ExS Gen.prog ⟨lc3, m.upd sp b10, false⟩
      (f64StoreNestedI32 2280 736 0) .normal ⟨lc3, m.upd sp b11, false⟩ := by
    have h := hExTl
    simpa [b11, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hSIeq : SI = f64InitialSc := by
    simp [SI, S8, S7, S6, S5, S4, S3, S2, S1, S00, F64Sc.setField,
      F64Sc.fromBlk, f64InitialSc]
  have hAt11' : F64ScratchAt b11 f64InitialSc := by rw [← hSIeq]; exact hAt11
  have hRestEx := hRest b11 hAt11'
  have hSet3 : ExS Gen.prog ⟨lc, m, false⟩ (.set 3 (.var 0)) .normal
      ⟨lc3, m, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h0)
    simpa [lc3] using h
  have hWhole : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 3 (.var 0))
        (.seq (f64StoreI32 3020 0)
          (.seq (f64StoreI32 3024 0)
            (.seq (f64StoreI32 3028 0)
              (.seq (f64StoreI32 3032 0)
                (.seq (f64StoreI32 3036 1)
                  (.seq (f64StoreI64E 3040 (f64I64Cast32 0))
                    (.seq (f64StoreI64E 3048 (f64I64Cast32 0))
                      (.seq (f64StoreU64E 3056 (f64U64Cast32 0))
                        (.seq (f64StoreNestedI32 800 736 0)
                          (.seq (f64StoreNestedI32 1540 736 0)
                            (.seq (f64StoreNestedI32 2280 736 0) rest))))))))))))
      out ⟨lF, mF, false⟩ :=
    ExS.seq hSet3
      (ExS.seq hExNeg'
        (ExS.seq hExNd'
          (ExS.seq hExSt'
            (ExS.seq hExSe'
              (ExS.seq hExFn'
                (ExS.seq hExIc'
                  (ExS.seq hExLz'
                    (ExS.seq hExEm'
                      (ExS.seq hExNl'
                        (ExS.seq hExDl'
                          (ExS.seq hExTl' hRestEx)))))))))))
  simpa [f64ScanInitThen, f64StoreI32, f64StoreI64E, f64StoreU64E,
    f64StoreNestedI32, f64NestedFld, f64I64Cast32, f64U64Cast32, f64C32,
    f64Fld] using hWhole


theorem f64_scan_init_rest_exs
    {lc : Locals} {m : Mem} {pb sp o e : Nat} {pblk sblk : Block}
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (hmP : m pb = some pblk) (hmS : m sp = some sblk)
    (hspne : sp ≠ pb) (hlen : sblk.length = F64ScratchSize)
    (rest : Stmt) (out : Outcome) (P : Locals → Mem → Prop)
    (hRest : ∀ (blkI : Block), F64ScratchAt blkI f64InitialSc →
      ∃ (l' : Locals) (mF : Mem),
        ExS Gen.prog ⟨lc.upd 3 (.ptr pb o), m.upd sp blkI, false⟩ rest out
          ⟨l', mF, false⟩ ∧ P l' mF) :
    ∃ (l' : Locals) (mF : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (f64ScanInitThen rest) out
        ⟨l', mF, false⟩ ∧ P l' mF := by
  let lc3 := lc.upd 3 (.ptr pb o)
  have h3 : lc3 3 = some (.ptr pb o) := by simp [lc3]
  have h1_3 : lc3 1 = some (.ptr pb e) := by simpa [lc3] using h1
  have h2_3 : lc3 2 = some (.ptr sp 0) := by simpa [lc3] using h2
  let S00 := F64Sc.fromBlk sblk
  have hAt00 : F64ScratchAt sblk S00 := F64ScratchAt.fromBlk hlen
  -- field store chain
  obtain ⟨hExNeg, hAtNegRaw⟩ := exsSetField32Const (lc := lc3) (m := m) (sp := sp)
    (blk := sblk) (S := S00) (f := .neg) (v := 0) h2_3 hmS hAt00 rfl
    (by decide : 0 < 256 ^ F64Field.neg.width)
  let b1 := splice sblk 3020 (encodeLE 4 0)
  let S1 := S00.setField .neg 0
  have hAt1 : F64ScratchAt b1 S1 := by simpa [b1, S1] using hAtNegRaw
  have hmS1 : (m.upd sp b1) sp = some b1 := by simp [Mem.upd]
  have hExNeg' : ExS Gen.prog ⟨lc3, m, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b1, false⟩ := by
    simpa [b1, f64StoreI32, f64Fld, f64C32] using hExNeg
  obtain ⟨hExNd, hAtNdRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b1)
    (sp := sp) (blk := b1) (S := S1) (f := .ndig) (v := 0) h2_3 hmS1 hAt1 rfl
    (by decide : 0 < 256 ^ F64Field.ndig.width)
  let b2 := splice b1 3024 (encodeLE 4 0)
  let S2 := S1.setField .ndig 0
  have hAt2 : F64ScratchAt b2 S2 := by simpa [b2, S2] using hAtNdRaw
  have hmS2 : (m.upd sp b2) sp = some b2 := by simp [Mem.upd]
  have hExNd' : ExS Gen.prog ⟨lc3, m.upd sp b1, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3024) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b2, false⟩ := by
    simpa [b2, f64StoreI32, f64Fld, f64C32] using hExNd
  obtain ⟨hExSt, hAtStRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b2)
    (sp := sp) (blk := b2) (S := S2) (f := .sticky) (v := 0) h2_3 hmS2 hAt2 rfl
    (by decide : 0 < 256 ^ F64Field.sticky.width)
  let b3 := splice b2 3028 (encodeLE 4 0)
  let S3 := S2.setField .sticky 0
  have hAt3 : F64ScratchAt b3 S3 := by simpa [b3, S3] using hAtStRaw
  have hmS3 : (m.upd sp b3) sp = some b3 := by simp [Mem.upd]
  have hExSt' : ExS Gen.prog ⟨lc3, m.upd sp b2, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3028) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b3, false⟩ := by
    simpa [b3, f64StoreI32, f64Fld, f64C32] using hExSt
  obtain ⟨hExSe, hAtSeRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b3)
    (sp := sp) (blk := b3) (S := S3) (f := .seen) (v := 0) h2_3 hmS3 hAt3 rfl
    (by decide : 0 < 256 ^ F64Field.seen.width)
  let b4 := splice b3 3032 (encodeLE 4 0)
  let S4 := S3.setField .seen 0
  have hAt4 : F64ScratchAt b4 S4 := by simpa [b4, S4] using hAtSeRaw
  have hmS4 : (m.upd sp b4) sp = some b4 := by simp [Mem.upd]
  have hExSe' : ExS Gen.prog ⟨lc3, m.upd sp b3, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3032) (f64C32 0)) .normal
      ⟨lc3, m.upd sp b4, false⟩ := by
    simpa [b4, f64StoreI32, f64Fld, f64C32] using hExSe
  obtain ⟨hExFn, hAtFnRaw⟩ := exsSetField32Const (lc := lc3) (m := m.upd sp b4)
    (sp := sp) (blk := b4) (S := S4) (f := .expSign) (v := 1) h2_3 hmS4 hAt4 rfl
    (by decide : 1 < 256 ^ F64Field.expSign.width)
  let b5 := splice b4 3036 (encodeLE 4 1)
  let S5 := S4.setField .expSign 1
  have hAt5 : F64ScratchAt b5 S5 := by simpa [b5, S5] using hAtFnRaw
  have hmS5 : (m.upd sp b5) sp = some b5 := by simp [Mem.upd]
  have hExFn' : ExS Gen.prog ⟨lc3, m.upd sp b4, false⟩
      (.store (.int ⟨32, true⟩) (f64Fld 3036) (f64C32 1)) .normal
      ⟨lc3, m.upd sp b5, false⟩ := by
    simpa [b5, f64StoreI32, f64Fld, f64C32] using hExFn
  -- i64 intCount
  have hcastI0 : EvE Gen.prog ⟨lc3, m.upd sp b5, false⟩
      (f64I64Cast32 0) (.int IntTy.i64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b5, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b5, false⟩)
        (.int IntTy.i32 0)) (evalCast_i64_i32_lit 0 (by decide))
  obtain ⟨hExIc, hAtIcRaw⟩ := exsSetField64Const (lc := lc3) (m := m.upd sp b5)
    (sp := sp) (blk := b5) (S := S5) (f := .intCount) (v := 0)
    (e := f64I64Cast32 0) h2_3 hmS5 hAt5 rfl
    (by decide : 0 < 256 ^ F64Field.intCount.width)
    (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI0)
  let b6 := splice b5 3040 (encodeLE 8 0)
  let S6 := S5.setField .intCount 0
  have hAt6 : F64ScratchAt b6 S6 := by simpa [b6, S6] using hAtIcRaw
  have hmS6 : (m.upd sp b6) sp = some b6 := by simp [Mem.upd]
  have hExIc' : ExS Gen.prog ⟨lc3, m.upd sp b5, false⟩
      (.store (.int ⟨64, true⟩) (f64Fld 3040) (f64I64Cast32 0)) .normal
      ⟨lc3, m.upd sp b6, false⟩ := by
    simpa [b6, f64StoreI64E, f64Fld] using hExIc
  -- i64 leadZeros
  have hcastI0' : EvE Gen.prog ⟨lc3, m.upd sp b6, false⟩
      (f64I64Cast32 0) (.int IntTy.i64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b6, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b6, false⟩)
        (.int IntTy.i32 0)) (evalCast_i64_i32_lit 0 (by decide))
  obtain ⟨hExLz, hAtLzRaw⟩ := exsSetField64Const (lc := lc3) (m := m.upd sp b6)
    (sp := sp) (blk := b6) (S := S6) (f := .leadZeros) (v := 0)
    (e := f64I64Cast32 0) h2_3 hmS6 hAt6 rfl
    (by decide : 0 < 256 ^ F64Field.leadZeros.width)
    (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI0')
  let b7 := splice b6 3048 (encodeLE 8 0)
  let S7 := S6.setField .leadZeros 0
  have hAt7 : F64ScratchAt b7 S7 := by simpa [b7, S7] using hAtLzRaw
  have hmS7 : (m.upd sp b7) sp = some b7 := by simp [Mem.upd]
  have hExLz' : ExS Gen.prog ⟨lc3, m.upd sp b6, false⟩
      (.store (.int ⟨64, true⟩) (f64Fld 3048) (f64I64Cast32 0)) .normal
      ⟨lc3, m.upd sp b7, false⟩ := by
    simpa [b7, f64StoreI64E, f64Fld] using hExLz
  -- u64 expMag
  have hcastU0 : evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by
    have h := evalCast_u64_i32_small 0 (by decide)
    simpa [evalCast, IntTy.toInt, IntTy.i32] using h
  have hcastUE : EvE Gen.prog ⟨lc3, m.upd sp b7, false⟩
      (f64U64Cast32 0) (.int IntTy.u64 0) :=
    EvE.cast (p := Gen.prog) (s := ⟨lc3, m.upd sp b7, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b7, false⟩)
        (.int IntTy.i32 0)) hcastU0
  have hExEmRaw := exsSetFieldU64Expr (lc := lc3) (m := m.upd sp b7)
    (sp := sp) (blk := b7) (S := S7) (f := .expMag) (v := 0)
    (e := f64U64Cast32 0) h2_3 hmS7 hAt7 rfl
    (by decide : 0 < 256 ^ F64Field.expMag.width) hcastUE
  let b8 := splice b7 3056 (encodeLE 8 0)
  let S8 := S7.setField .expMag 0
  have hAt8 : F64ScratchAt b8 S8 := by simpa [b8, S8] using hExEmRaw.2
  have hmS8 : (m.upd sp b8) sp = some b8 := by simp [Mem.upd]
  have hExEm' : ExS Gen.prog ⟨lc3, m.upd sp b7, false⟩
      (.store (.int ⟨64, false⟩) (f64Fld 3056) (f64U64Cast32 0)) .normal
      ⟨lc3, m.upd sp b8, false⟩ := by
    simpa [b8, f64StoreU64E, f64Fld] using hExEmRaw.1
  -- nested numLen, denLen, tmpLen
  have hExNl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b8)
    (sp := sp) (blk := b8) (o1 := 800) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS8 (by rw [hAt8.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b8, false⟩) (.int IntTy.i32 0))
  let b9 := splice b8 1536 (encodeLE 4 0)
  have hAt9 : F64ScratchAt b9 (S8.setField .numLen 0) := by
    have h := F64ScratchAt.setField (blk := b8) (S := S8) (f := .numLen) (v := 0) hAt8
      (by decide : 0 < 256 ^ F64Field.numLen.width)
    have hoff : (800 + 736) = F64Field.numLen.off := by decide
    -- b9 definitional splice at 1536
    simpa [b9, F64Field.off_numLen] using h
  have hmS9 : (m.upd sp b9) sp = some b9 := by simp [Mem.upd]
  have hExNl' : ExS Gen.prog ⟨lc3, m.upd sp b8, false⟩
      (f64StoreNestedI32 800 736 0) .normal ⟨lc3, m.upd sp b9, false⟩ := by
    have h := hExNl
    simpa [b9, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hExDl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b9)
    (sp := sp) (blk := b9) (o1 := 1540) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS9 (by rw [hAt9.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b9, false⟩) (.int IntTy.i32 0))
  let b10 := splice b9 2276 (encodeLE 4 0)
  have hAt10 : F64ScratchAt b10 ((S8.setField .numLen 0).setField .denLen 0) := by
    have h := F64ScratchAt.setField (blk := b9) (S := S8.setField .numLen 0)
      (f := .denLen) (v := 0) hAt9 (by decide : 0 < 256 ^ F64Field.denLen.width)
    simpa [b10, F64Field.off_denLen] using h
  have hmS10 : (m.upd sp b10) sp = some b10 := by simp [Mem.upd]
  have hExDl' : ExS Gen.prog ⟨lc3, m.upd sp b9, false⟩
      (f64StoreNestedI32 1540 736 0) .normal ⟨lc3, m.upd sp b10, false⟩ := by
    have h := hExDl
    simpa [b10, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hExTl := exsStoreScratchNestedI32 (lc := lc3) (m := m.upd sp b10)
    (sp := sp) (blk := b10) (o1 := 2280) (o2 := 736) (v := 0)
    (e := f64C32 0) h2_3 hmS10 (by rw [hAt10.hlen]; decide)
    (EvE.const (p := Gen.prog) (s := ⟨lc3, m.upd sp b10, false⟩) (.int IntTy.i32 0))
  let b11 := splice b10 3016 (encodeLE 4 0)
  let SI := ((S8.setField .numLen 0).setField .denLen 0).setField .tmpLen 0
  have hAt11 : F64ScratchAt b11 SI := by
    have h := F64ScratchAt.setField (blk := b10)
      (S := (S8.setField .numLen 0).setField .denLen 0)
      (f := .tmpLen) (v := 0) hAt10 (by decide : 0 < 256 ^ F64Field.tmpLen.width)
    simpa [b11, SI, F64Field.off_tmpLen] using h
  have hExTl' : ExS Gen.prog ⟨lc3, m.upd sp b10, false⟩
      (f64StoreNestedI32 2280 736 0) .normal ⟨lc3, m.upd sp b11, false⟩ := by
    have h := hExTl
    simpa [b11, f64StoreNestedI32, f64NestedFld, f64C32, IntTy.i32] using h
  have hSIeq : SI = f64InitialSc := by
    simp [SI, S8, S7, S6, S5, S4, S3, S2, S1, S00, F64Sc.setField,
      F64Sc.fromBlk, f64InitialSc]
  have hAt11' : F64ScratchAt b11 f64InitialSc := by rw [← hSIeq]; exact hAt11
  obtain ⟨lF, mF, hRestEx, hP⟩ := hRest b11 hAt11'
  have hSet3 : ExS Gen.prog ⟨lc, m, false⟩ (.set 3 (.var 0)) .normal
      ⟨lc3, m, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h0)
    simpa [lc3] using h
  have hWhole : ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 3 (.var 0))
        (.seq (f64StoreI32 3020 0)
          (.seq (f64StoreI32 3024 0)
            (.seq (f64StoreI32 3028 0)
              (.seq (f64StoreI32 3032 0)
                (.seq (f64StoreI32 3036 1)
                  (.seq (f64StoreI64E 3040 (f64I64Cast32 0))
                    (.seq (f64StoreI64E 3048 (f64I64Cast32 0))
                      (.seq (f64StoreU64E 3056 (f64U64Cast32 0))
                        (.seq (f64StoreNestedI32 800 736 0)
                          (.seq (f64StoreNestedI32 1540 736 0)
                            (.seq (f64StoreNestedI32 2280 736 0) rest))))))))))))
      out ⟨lF, mF, false⟩ :=
    ExS.seq hSet3
      (ExS.seq hExNeg'
        (ExS.seq hExNd'
          (ExS.seq hExSt'
            (ExS.seq hExSe'
              (ExS.seq hExFn'
                (ExS.seq hExIc'
                  (ExS.seq hExLz'
                    (ExS.seq hExEm'
                      (ExS.seq hExNl'
                        (ExS.seq hExDl'
                          (ExS.seq hExTl' hRestEx)))))))))))
  have hInit : ExS Gen.prog ⟨lc, m, false⟩ (f64ScanInitThen rest) out
      ⟨lF, mF, false⟩ := by
    simpa [f64ScanInitThen, f64StoreI32, f64StoreI64E, f64StoreU64E,
      f64StoreNestedI32, f64NestedFld, f64I64Cast32, f64U64Cast32, f64C32,
      f64Fld] using hWhole
  exact ⟨lF, mF, hInit, hP⟩



theorem F64Sc.stepFrac_numLen (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).numLen = S.numLen := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_denLen (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).denLen = S.denLen := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepFrac_tmpLen (S : F64Sc) (c : UInt8) :
    (S.stepFrac c).tmpLen = S.tmpLen := by
  unfold F64Sc.stepFrac
  split
  · split <;> simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_numLen (S : F64Sc) (c : UInt8) :
    (S.stepInt c).numLen = S.numLen := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_denLen (S : F64Sc) (c : UInt8) :
    (S.stepInt c).denLen = S.denLen := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem F64Sc.stepInt_tmpLen (S : F64Sc) (c : UInt8) :
    (S.stepInt c).tmpLen = S.tmpLen := by
  unfold F64Sc.stepInt
  dsimp only
  split
  · simp [F64Sc.setField, F64Sc.pushDigit]
  · split
    · simp [F64Sc.setField, F64Sc.pushDigit]
    · split <;> simp [F64Sc.setField, F64Sc.pushDigit]

theorem foldStep_stepFrac_numLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).numLen = S.numLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_numLen, ih]

theorem foldStep_stepFrac_denLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).denLen = S.denLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_denLen, ih]

theorem foldStep_stepFrac_tmpLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepFrac S ds).tmpLen = S.tmpLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepFrac_tmpLen, ih]

theorem foldStep_stepInt_numLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).numLen = S.numLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_numLen, ih]

theorem foldStep_stepInt_denLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).denLen = S.denLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_denLen, ih]

theorem foldStep_stepInt_tmpLen (S : F64Sc) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).tmpLen = S.tmpLen := by
  induction ds generalizing S with
  | nil => rfl
  | cons c cs ih => simp [foldStep, F64Sc.stepInt_tmpLen, ih]


theorem foldStep_stepInt_canonical_capture {S : F64Sc} {c : UInt8} {cs : Bytes}
    (hseen : S.seen = 0) (hdigs : S.digs = []) (hnd : S.ndig = 0)
    (hst : S.sticky = 0) (hcne : c ≠ 0x30) :
    let ds := c :: cs
    let T := foldStep F64Sc.stepInt S ds
    T.digs = ds.take 800 ∧
    T.ndig = (ds.take 800).length ∧
    T.sticky = (if (ds.drop 800).any (fun b => b != 0x30) then 1 else 0) ∧
    T.seen = 1 ∧ T.leadZeros = S.leadZeros ∧
    T.intCount = S.intCount + ds.length := by
  intro ds T
  dsimp only [ds, T]
  have hStepEq : F64Sc.stepInt S c =
      F64Sc.pushDigit ((S.setField .intCount (S.intCount + 1)).setField .seen 1) c := by
    unfold F64Sc.stepInt
    simp [F64Sc.setField, hseen]
  rw [foldStep, hStepEq]
  let S1 := F64Sc.pushDigit ((S.setField .intCount (S.intCount + 1)).setField .seen 1) c
  have hS1digs : S1.digs = [c] := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hdigs]
  have hS1nd : S1.ndig = 1 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hnd]
  have hS1seen : S1.seen = 1 := by simp [S1, F64Sc.pushDigit, F64Sc.setField]
  have hS1st : S1.sticky = 0 := by simp [S1, F64Sc.pushDigit, F64Sc.setField, hst]
  have hS1len : S1.digs.length = S1.ndig := by simp [hS1digs, hS1nd]
  have hS1le : S1.ndig ≤ 800 := by simp [hS1nd]
  have hS1stlt : S1.sticky < 2 := by simp [hS1st]
  have hS1int : S1.intCount = S.intCount + 1 := by simp [S1, F64Sc.pushDigit, F64Sc.setField]
  have hS1lead : S1.leadZeros = S.leadZeros := by simp [S1, F64Sc.pushDigit, F64Sc.setField]
  have hRes := foldStep_stepInt_seen_one_capture (S := S1) cs hS1seen hS1len hS1le hS1stlt
  obtain ⟨hdigs', hnd', hst', hseen', hlead', hint'⟩ := hRes
  have htake : (c :: cs).take 800 = c :: cs.take 799 := by
    rw [show 800 = 799 + 1 by rfl, List.take_succ_cons]
  have hdrop : (c :: cs).drop 800 = cs.drop 799 := by
    rw [show 800 = 799 + 1 by rfl, List.drop_succ_cons]
  have hrem : 800 - S1.ndig = 799 := by rw [hS1nd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdigs', hrem, hS1digs, htake]; simp
  · rw [hnd', hrem, htake, hS1nd]
    simp
    omega
  · rw [hst', hrem, hdrop, hS1st]
    simp
  · rw [hseen']
  · rw [hlead', hS1lead]
  · rw [hint', hS1int]
    simp [List.length_cons]
    omega



@[simp] theorem F64Sc.setField_expMag_digs (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).digs = S.digs := rfl
@[simp] theorem F64Sc.setField_expMag_numLen (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).numLen = S.numLen := rfl
@[simp] theorem F64Sc.setField_expMag_denLen (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).denLen = S.denLen := rfl
@[simp] theorem F64Sc.setField_expMag_tmpLen (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).tmpLen = S.tmpLen := rfl
@[simp] theorem F64Sc.setField_expMag_neg (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).neg = S.neg := rfl
@[simp] theorem F64Sc.setField_expMag_ndig (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).ndig = S.ndig := rfl
@[simp] theorem F64Sc.setField_expMag_sticky (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).sticky = S.sticky := rfl
@[simp] theorem F64Sc.setField_expMag_seen (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).seen = S.seen := rfl
@[simp] theorem F64Sc.setField_expMag_intCount (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).intCount = S.intCount := rfl
@[simp] theorem F64Sc.setField_expMag_leadZeros (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).leadZeros = S.leadZeros := rfl
@[simp] theorem F64Sc.setField_expMag_expSign (S : F64Sc) (v : Nat) :
    (S.setField .expMag v).expSign = S.expSign := rfl
@[simp] theorem F64Sc.setField_expSign_digs (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).digs = S.digs := rfl
@[simp] theorem F64Sc.setField_expSign_numLen (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).numLen = S.numLen := rfl
@[simp] theorem F64Sc.setField_expSign_denLen (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).denLen = S.denLen := rfl
@[simp] theorem F64Sc.setField_expSign_tmpLen (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).tmpLen = S.tmpLen := rfl
@[simp] theorem F64Sc.setField_expSign_neg (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).neg = S.neg := rfl
@[simp] theorem F64Sc.setField_expSign_ndig (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).ndig = S.ndig := rfl
@[simp] theorem F64Sc.setField_expSign_sticky (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).sticky = S.sticky := rfl
@[simp] theorem F64Sc.setField_expSign_seen (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).seen = S.seen := rfl
@[simp] theorem F64Sc.setField_expSign_intCount (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).intCount = S.intCount := rfl
@[simp] theorem F64Sc.setField_expSign_leadZeros (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).leadZeros = S.leadZeros := rfl
@[simp] theorem F64Sc.setField_expSign_expMag (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).expMag = S.expMag := rfl
@[simp] theorem F64Sc.setField_expSign_expSign (S : F64Sc) (v : Nat) :
    (S.setField .expSign v).expSign = v := rfl


theorem take_append_take_eq (a b : Bytes) (n : Nat) :
    (a ++ b).take n = a.take n ++ b.take (n - (a.take n).length) := by
  induction a generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons, Nat.add_sub_add_left]
      rw [ih k]
      simp [List.cons_append]

theorem drop_append_any_eq (a b : Bytes) (n : Nat) (p : UInt8 → Bool) :
    ((a ++ b).drop n).any p =
      ((a.drop n).any p || (b.drop (n - (a.take n).length)).any p) := by
  by_cases h : n ≤ a.length
  · have htake : (a.take n).length = n := List.length_take_of_le h
    have hdrop : (a ++ b).drop n = a.drop n ++ b :=
      List.drop_append_of_le_length h
    rw [hdrop, htake, Nat.sub_self, List.drop_zero, List.any_append]
  · have hgt : a.length < n := by omega
    have htake : a.take n = a := List.take_of_length_le (by omega)
    have hdrop : (a ++ b).drop n = b.drop (n - a.length) := by
      rw [List.drop_append]
      have hd : a.drop n = [] := List.drop_eq_nil_of_le (by omega)
      simp [htake, hd]
    have hda : (a.drop n).any p = false := by
      have hd : a.drop n = [] := List.drop_eq_nil_of_le (by omega)
      simp [hd]
    rw [hdrop, htake, hda]
    simp

theorem ScanOf.of_zero_tail {neg : Bool} {S S' : F64Sc} {frac : Option Bytes}
    {sgn : Option Bool} {ed : Option Bytes}
    (hwf : (NumberLexeme.mk neg [0x30] frac sgn ed).WellFormed)
    (hSneg : S.neg = (if neg then 1 else 0))
    (hSint : S.intCount = 1) (hSlead : S.leadZeros = 1)
    (hSdigs : S.digs = []) (hSnd : S.ndig = 0) (hSst : S.sticky = 0)
    (hSseen : S.seen = 0) (hSexpSign : S.expSign = 1) (hSexpMag : S.expMag = 0)
    (hSnum : S.numLen = 0) (hSden : S.denLen = 0) (hStmp : S.tmpLen = 0)
    (hTail : TailState S S' frac sgn ed) :
    ScanOf S' (NumberLexeme.mk neg [0x30] frac sgn ed) := by
  have hdv0 : digitVal (0x30 : UInt8) = 0 := by decide
  have hsignWord : NumberLexeme.expSignWord (NumberLexeme.mk neg [0x30] frac sgn ed) =
      expSignWordOf sgn := by
    cases sgn with
    | none => simp [NumberLexeme.expSignWord, expSignWordOf]
    | some b => cases b <;> simp [NumberLexeme.expSignWord, expSignWordOf]
  unfold TailState ExpPhase at hTail
  cases frac with
  | none =>
    -- S' = (S.setField expSign sw).setField expMag em
    subst S'
    unfold ScanOf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [NumberLexeme.neg, F64Sc.setField, hSneg]
    · simpa [NumberLexeme.intDigits, hSint]
    · simp [NumberLexeme.leadZerosOf, NumberLexeme.fracDigits, hSlead, leadingZerosBytes]
    · simp [NumberLexeme.keptDigits, NumberLexeme.sigDigits, NumberLexeme.allDigits,
        NumberLexeme.fracDigits, stripLeadingZeros, hSdigs]
    · simp [NumberLexeme.keptDigits, NumberLexeme.sigDigits, NumberLexeme.allDigits,
        NumberLexeme.fracDigits, stripLeadingZeros, hSnd]
    · simp [NumberLexeme.hasSticky, NumberLexeme.tailDigits, NumberLexeme.sigDigits,
        NumberLexeme.allDigits, NumberLexeme.fracDigits, stripLeadingZeros, hSst]
    · simp [NumberLexeme.mantissa, NumberLexeme.allDigits, NumberLexeme.fracDigits,
        NumberLexeme.intDigits, digitsToNat, hdv0, hSseen]
    · rw [hsignWord]
      cases sgn <;> simp [expSignWordOf]
    · cases ed <;> simp [expMagOf, digitsToNat, hSexpMag]
    · simp [F64Sc.setField, hSnum]
    · simp [F64Sc.setField, hSden]
    · simp [F64Sc.setField, hStmp]
  | some ds =>
    let Tf := foldStep F64Sc.stepFrac S ds
    have hcap := foldStep_stepFrac_seen_zero_capture (S := S) ds hSseen hSdigs hSnd hSst
    obtain ⟨hdg, hndg, hstg, hseg, hleadg⟩ := hcap
    dsimp only at hTail
    subst S'
    unfold ScanOf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [foldStep_stepFrac_neg, hSneg]
    · simpa [foldStep_stepFrac_intCount, hSint]
    · -- leadZeros
      have hleadEq : NumberLexeme.leadZerosOf
          { neg := neg, intDigits := [0x30], fracDigits := some ds, expSign := sgn, expDigits := ed } =
          1 + leadingZerosBytes ds := by
        simp [NumberLexeme.leadZerosOf, leadingZerosBytes]
      rw [hleadEq]
      have hlf : F64Sc.leadZeros (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.leadZeros := by simp [F64Sc.setField]
      rw [hlf, hleadg, hSlead]
    · -- digs
      have hdigsEq : NumberLexeme.keptDigits
          { neg := neg, intDigits := [0x30], fracDigits := some ds, expSign := sgn, expDigits := ed } =
          (stripLeadingZeros ds).take 800 := by
        simp [NumberLexeme.keptDigits, NumberLexeme.sigDigits, NumberLexeme.allDigits,
          stripLeadingZeros]
      rw [hdigsEq]
      have hdf : F64Sc.digs (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.digs := by simp [F64Sc.setField]
      rw [hdf, hdg]
    · -- ndig
      have hndEq : (NumberLexeme.keptDigits
          { neg := neg, intDigits := [0x30], fracDigits := some ds, expSign := sgn, expDigits := ed }).length =
          ((stripLeadingZeros ds).take 800).length := by
        simp [NumberLexeme.keptDigits, NumberLexeme.sigDigits, NumberLexeme.allDigits,
          stripLeadingZeros]
      rw [hndEq]
      have hnf : F64Sc.ndig (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.ndig := by simp [F64Sc.setField]
      rw [hnf, hndg]
    · -- sticky
      have hstEq : NumberLexeme.hasSticky
          { neg := neg, intDigits := [0x30], fracDigits := some ds, expSign := sgn, expDigits := ed } =
          ((stripLeadingZeros ds).drop 800).any (fun b => b != 0x30) := by
        simp [NumberLexeme.hasSticky, NumberLexeme.tailDigits, NumberLexeme.sigDigits,
          NumberLexeme.allDigits, stripLeadingZeros]
      rw [hstEq]
      have hsf : F64Sc.sticky (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.sticky := by simp [F64Sc.setField]
      rw [hsf, hstg]
    · -- seen
      have hseenEq : (if (NumberLexeme.mantissa
            { neg := neg, intDigits := [0x30], fracDigits := some ds, expSign := sgn, expDigits := ed } = 0)
          then (0 : Nat) else 1) =
          (if stripLeadingZeros ds = [] then 0 else 1) := by
        have hd := NumberLexeme.allDigits_isDigit hwf
        have hdDs : ∀ b ∈ ds, isDigit b = true := by
          intro b hb
          have hmem : b ∈ (NumberLexeme.mk neg [0x30] (some ds) sgn ed).allDigits := by
            simp [NumberLexeme.allDigits, NumberLexeme.fracDigits, hb]
          exact hd b hmem
        have hmant : (NumberLexeme.mk neg [0x30] (some ds) sgn ed).mantissa =
            digitsToNat ds := by
          simp [NumberLexeme.mantissa, NumberLexeme.allDigits, NumberLexeme.fracDigits,
            digitsToNat, hdv0]
        have hzero : (NumberLexeme.mk neg [0x30] (some ds) sgn ed).mantissa = 0 ↔
            stripLeadingZeros ds = [] := by
          rw [hmant, digitsToNat_eq_zero_iff hdDs, stripLeadingZeros_nil_iff]
        simp only [hzero]
      rw [hseenEq]
      have hsn : F64Sc.seen (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.seen := by simp [F64Sc.setField]
      rw [hsn, hseg]
    · -- expSign
      rw [hsignWord]
      cases sgn <;> simp [expSignWordOf, F64Sc.setField]
    · -- expMag
      cases ed <;> simp [expMagOf, digitsToNat, F64Sc.setField]
    · simpa [foldStep_stepFrac_numLen, hSnum]
    · simpa [foldStep_stepFrac_denLen, hSden]
    · simpa [foldStep_stepFrac_tmpLen, hStmp]


theorem ScanOf.of_nz_tail {neg : Bool} {c : UInt8} {dc : Bytes}
    {S S' : F64Sc} {frac : Option Bytes} {sgn : Option Bool} {ed : Option Bytes}
    (hwf : (NumberLexeme.mk neg (c :: dc) frac sgn ed).WellFormed)
    (hcne : c ≠ 0x30)
    (hSneg : S.neg = (if neg then 1 else 0))
    (hSint : S.intCount = (c :: dc).length)
    (hSlead : S.leadZeros = 0)
    (hSdigs : S.digs = (c :: dc).take 800)
    (hSnd : S.ndig = ((c :: dc).take 800).length)
    (hSst : S.sticky = (if (((c :: dc).drop 800).any (fun b => b != 0x30)) then 1 else 0))
    (hSseen : S.seen = 1) (hSexpSign : S.expSign = 1) (hSexpMag : S.expMag = 0)
    (hSnum : S.numLen = 0) (hSden : S.denLen = 0) (hStmp : S.tmpLen = 0)
    (hTail : TailState S S' frac sgn ed) :
    ScanOf S' (NumberLexeme.mk neg (c :: dc) frac sgn ed) := by
  have hsignWord : NumberLexeme.expSignWord (NumberLexeme.mk neg (c :: dc) frac sgn ed) =
      expSignWordOf sgn := by
    cases sgn with
    | none => simp [NumberLexeme.expSignWord, expSignWordOf]
    | some b => cases b <;> simp [NumberLexeme.expSignWord, expSignWordOf]
  have hdAll : ∀ b ∈ (NumberLexeme.mk neg (c :: dc) frac sgn ed).allDigits,
      isDigit b = true := NumberLexeme.allDigits_isDigit hwf
  have hdInt : ∀ b ∈ (c :: dc), isDigit b = true := by
    intro b hb
    apply hdAll
    exact List.mem_append_left _ hb
  have hstripInt : stripLeadingZeros (c :: dc) = c :: dc := by
    simp [stripLeadingZeros, hcne]
  have hleadNZ : NumberLexeme.leadZerosOf
      (NumberLexeme.mk neg (c :: dc) frac sgn ed) = 0 := by
    have hne : (c :: dc) ≠ [0x30] := by
      intro h
      exact hcne (by simpa using congrArg List.head? h)
    simp [NumberLexeme.leadZerosOf, hne]
  have hmantNZ : (NumberLexeme.mk neg (c :: dc) frac sgn ed).mantissa ≠ 0 := by
    intro h0
    have h0' : digitsToNat (NumberLexeme.allDigits (NumberLexeme.mk neg (c :: dc) frac sgn ed)) = 0 := by
      simpa [NumberLexeme.mantissa] using h0
    have hall := (digitsToNat_eq_zero_iff hdAll).mp h0'
    have hc0 := hall c (by simp [NumberLexeme.allDigits, NumberLexeme.fracDigits])
    exact hcne hc0
  have hsgn : ((NumberLexeme.mk neg (c :: dc) frac sgn ed).expDigits.getD []) =
      ed.getD [] := by simp
  unfold TailState ExpPhase at hTail
  cases frac with
  | none =>
    dsimp only at hTail
    subst S'
    unfold ScanOf
    have hsig : (NumberLexeme.mk neg (c :: dc) none sgn ed).sigDigits = c :: dc := by
      simp [NumberLexeme.sigDigits, NumberLexeme.allDigits, NumberLexeme.fracDigits, hstripInt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [NumberLexeme.neg, hSneg]
    · simp [NumberLexeme.intDigits, hSint]
    · rw [hleadNZ]; simp [hSlead]
    · rw [show (NumberLexeme.mk neg (c :: dc) none sgn ed).keptDigits =
        ((NumberLexeme.mk neg (c :: dc) none sgn ed).sigDigits).take 800 from rfl, hsig]
      simpa using hSdigs
    · rw [show (NumberLexeme.mk neg (c :: dc) none sgn ed).keptDigits =
        ((NumberLexeme.mk neg (c :: dc) none sgn ed).sigDigits).take 800 from rfl, hsig]
      simpa using hSnd
    · unfold NumberLexeme.hasSticky NumberLexeme.tailDigits
      rw [hsig]
      simpa using hSst
    · have hmEq : (NumberLexeme.mk neg (c :: dc) none sgn ed).mantissa =
          digitsToNat (c :: dc) := by
        simp [NumberLexeme.mantissa, NumberLexeme.allDigits, NumberLexeme.fracDigits]
      rw [hmEq]
      have hdigNZ : digitsToNat (c :: dc) ≠ 0 := by
        intro h0; exact hmantNZ (by rw [hmEq]; exact h0)
      simp [hdigNZ, hSseen]
    · rw [hsignWord]; cases sgn <;> simp [expSignWordOf]
    · cases ed <;> simp [expMagOf, digitsToNat, hSexpMag]
    · simp [hSnum]
    · simp [hSden]
    · simp [hStmp]
  | some ds =>
    let Tf := foldStep F64Sc.stepFrac S ds
    have hlenS : S.digs.length = S.ndig := by rw [hSdigs, hSnd]
    have hleS : S.ndig ≤ 800 := by rw [hSnd]; exact List.length_take_le _ _
    have hstSlt : S.sticky < 2 := by
      rw [hSst]
      split <;> omega
    have hcap := foldStep_stepFrac_seen_one_capture (S := S) ds hSseen hlenS hleS hstSlt
    obtain ⟨hdg, hndg, hstg, hseg, hleadg⟩ := hcap
    dsimp only at hTail
    subst S'
    unfold ScanOf
    have hsignTf : F64Sc.expSign (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
        .expMag (expMagOf ed)) = expSignWordOf sgn := by simp
    have hmagTf : F64Sc.expMag (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
        .expMag (expMagOf ed)) = expMagOf ed := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [foldStep_stepFrac_neg, hSneg]
    · simpa [foldStep_stepFrac_intCount, hSint]
    · rw [hleadNZ]
      have hl : F64Sc.leadZeros (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.leadZeros := by simp
      rw [hl, hleadg, hSlead]
    · -- digs
      have hstripAll : stripLeadingZeros (NumberLexeme.allDigits
          (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed)) = c :: (dc ++ ds) := by
        simp [NumberLexeme.allDigits, NumberLexeme.fracDigits, stripLeadingZeros, hcne]
      have hkept := take_append_take_eq (c :: dc) ds 800
      have hEq : NumberLexeme.keptDigits (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed) =
          S.digs ++ ds.take (800 - S.ndig) := by
        unfold NumberLexeme.keptDigits NumberLexeme.sigDigits
        rw [hstripAll]
        have hkept' : ((c :: (dc ++ ds)).take 800) =
            (c :: dc).take 800 ++ ds.take (800 - ((c :: dc).take 800).length) := by
          simpa using hkept
        rw [hkept', hSdigs, hSnd]
      rw [hEq]
      have hd : F64Sc.digs (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.digs := by simp
      rw [hd, hdg]
    · -- ndig
      have hstripAll : stripLeadingZeros (NumberLexeme.allDigits
          (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed)) = c :: (dc ++ ds) := by
        simp [NumberLexeme.allDigits, NumberLexeme.fracDigits, stripLeadingZeros, hcne]
      have hkept := take_append_take_eq (c :: dc) ds 800
      have hEq : NumberLexeme.keptDigits (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed) =
          S.digs ++ ds.take (800 - S.ndig) := by
        unfold NumberLexeme.keptDigits NumberLexeme.sigDigits
        rw [hstripAll]
        have hkept' : ((c :: (dc ++ ds)).take 800) =
            (c :: dc).take 800 ++ ds.take (800 - ((c :: dc).take 800).length) := by
          simpa using hkept
        rw [hkept', hSdigs, hSnd]
      rw [hEq]
      have hndTf : F64Sc.ndig (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.ndig := by simp
      rw [hndTf, hndg, hSnd, hSdigs]
      simp [List.length_append]
      omega
    · -- sticky
      have hstripAll : stripLeadingZeros (NumberLexeme.allDigits
          (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed)) = c :: (dc ++ ds) := by
        simp [NumberLexeme.allDigits, NumberLexeme.fracDigits, stripLeadingZeros, hcne]
      have htailEq : NumberLexeme.tailDigits (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed) =
          ((c :: dc) ++ ds).drop 800 := by
        unfold NumberLexeme.tailDigits NumberLexeme.sigDigits
        rw [hstripAll]
        rfl
      have hdrop := drop_append_any_eq (c :: dc) ds 800 (fun b => b != 0x30)
      have hstEq : NumberLexeme.hasSticky (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed) =
          ((((c :: dc).drop 800).any (fun b => b != 0x30)) ||
            ((ds.drop (800 - ((c :: dc).take 800).length)).any (fun b => b != 0x30))) := by
        unfold NumberLexeme.hasSticky
        rw [htailEq, hdrop]
      rw [hstEq, ← hSnd]
      have hstTf : F64Sc.sticky (F64Sc.setField (F64Sc.setField Tf .expSign (expSignWordOf sgn))
          .expMag (expMagOf ed)) = Tf.sticky := by simp
      rw [hstTf, hstg, hSst]
      by_cases h1 : (((c :: dc).drop 800).any (fun b => b != 0x30)) = true
      · simp [h1]
      · have h1f : (((c :: dc).drop 800).any (fun b => b != 0x30)) = false := by
          cases h : ((c :: dc).drop 800).any (fun b => b != 0x30) with
          | false => rfl
          | true => exact absurd h h1
        simp [h1f]
    · -- seen
      have hstripAll : stripLeadingZeros (NumberLexeme.allDigits
          (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed)) = c :: (dc ++ ds) := by
        simp [NumberLexeme.allDigits, NumberLexeme.fracDigits, stripLeadingZeros, hcne]
      have hmantNe : (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed).mantissa ≠ 0 := by
        intro h0
        have hdAll2 : ∀ b ∈ (c :: dc ++ ds), isDigit b = true := by
          intro b hb
          have hmem : b ∈ (NumberLexeme.mk neg (c :: dc) (some ds) sgn ed).allDigits := by
            simpa [NumberLexeme.allDigits, NumberLexeme.fracDigits, List.append_assoc] using hb
          exact hdAll b hmem
        have h0' : digitsToNat (c :: (dc ++ ds)) = 0 := by
          simpa [NumberLexeme.mantissa, NumberLexeme.allDigits, NumberLexeme.fracDigits,
            List.append_assoc] using h0
        have hall := (digitsToNat_eq_zero_iff hdAll2).mp h0'
        have hc0 := hall c (by simp)
        exact hcne hc0
      simp [hmantNe]
      simpa [Tf] using hseg
    · rw [hsignWord]; exact hsignTf
    · cases ed <;> simp [expMagOf, digitsToNat]
    · simp [foldStep_stepFrac_numLen, hSnum]
    · simp [foldStep_stepFrac_denLen, hSden]
    · simp [foldStep_stepFrac_tmpLen, hStmp]


theorem evFirstDigitCond {lc : Locals} {m : Mem} {pb off : Nat} {blk : Block}
    {c : UInt8} (h3 : lc 3 = some (.ptr pb off)) (hm : m pb = some blk)
    (ho : off < blk.length) (hc : blk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ f64FirstDigitCond
      (boolVal (decide (49 ≤ c.toNat ∧ c.toNat ≤ 57))) := by
  have hge := evByteGe (lc := lc) (m := m) (pb := pb) (off := off) (k := 49)
    (blk := blk) (c := c) h3 hm ho hc (by decide)
  have hle := evByteLe (lc := lc) (m := m) (pb := pb) (off := off) (k := 57)
    (blk := blk) (c := c) h3 hm ho hc (by decide)
  have hcond := evLandBool lc m false (f64ByteCmp .ge 49) (f64ByteCmp .le 57)
    (decide (IntTy.i32.toInt (byteI32 c) ≥ (49 : Int)))
    (decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) hge hle
  have hb : (decide (IntTy.i32.toInt (byteI32 c) ≥ (49 : Int)) &&
      decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) =
      decide (49 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rw [← decide_and_eq]
    exact decide_eq_decide.mpr (byteI32_range_iff c 49 57 (by decide) (by decide))
  simpa [f64FirstDigitCond, hb] using hcond

theorem f64_scan_int_loop_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hdwf : S.DigWf) (hint0 : S.intCount = 0)
    (hspan : e - p ≤ 9223372036854775807) :
    ∃ l' blk',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan_loop0 .normal
          ⟨l', m.upd sp blk', false⟩ ∧
        l' 1 = lc 1 ∧ l' 2 = lc 2 ∧
        l' 3 = some (.ptr pb
          (p + (takeDigits (List.take (e - p) (List.drop p pblk))).1.length)) ∧
        F64ScratchAt blk'
          (foldStep F64Sc.stepInt S
            (takeDigits (List.take (e - p) (List.drop p pblk))).1) := by
  let P : Nat → Nat → F64Sc → Prop := fun e0 off S0 =>
    e0 = e ∧ S0.DigWf ∧ p ≤ off ∧ S0.intCount = off - p
  have hbody : ∀ {lc0 : Locals} {m0 : Mem} {pb0 sp0 : Nat}
      {pblk0 blk0 : Block} {e0 off : Nat} {S0 : F64Sc} {c0 : UInt8},
      lc0 1 = some (.ptr pb0 e0) → lc0 2 = some (.ptr sp0 0) →
      lc0 3 = some (.ptr pb0 off) → m0 pb0 = some pblk0 → m0 sp0 = some blk0 →
      sp0 ≠ pb0 → e0 ≤ pblk0.length → off < e0 → pblk0[off]? = some c0 →
      isDigit c0 = true → F64ScratchAt blk0 S0 → P e0 off S0 →
      ∃ l' blk', ExS Gen.prog ⟨lc0, m0, false⟩ f64IntDigitBody .normal
          ⟨l', m0.upd sp0 blk', false⟩ ∧
        l' 1 = lc0 1 ∧ l' 2 = lc0 2 ∧ l' 3 = some (.ptr pb0 (off + 1)) ∧
        F64ScratchAt blk' (F64Sc.stepInt S0 c0) := by
    intro lc0 m0 pb0 sp0 pblk0 blk0 e0 off S0 c0 h1 h2 h3 hmP hmS hspne he hoff
      hbyte hdigc hAt0 hP0
    obtain ⟨he0eq, hwf0, hp0le, hintP⟩ := hP0
    have hcnt : S0.intCount < 9223372036854775807 := by omega
    obtain ⟨blk', hEx, hAt'⟩ :=
      f64IntDigitBody_exs (lc := lc0) (m := m0) (sp := sp0) (pb := pb0)
        (pblk := pblk0) (blk := blk0) (e := e0) (off := off) (S := S0) (c := c0)
        h1 h2 h3 hmP hmS hspne he hoff hbyte hdigc hAt0 hwf0 hcnt
    refine ⟨lc0.upd 3 (.ptr pb0 (off + 1)), blk', ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hEx
    · simp [Locals.upd]
    · simp [Locals.upd]
    · simp [Locals.upd]
    · exact hAt'
  have hPstep : ∀ (e0 : Nat) (off : Nat) (S0 : F64Sc) (c0 : UInt8),
      off < e0 → P e0 off S0 → isDigit c0 = true → P e0 (off + 1) (F64Sc.stepInt S0 c0) := by
    intro e0 off S0 c0 hoff hP0 hdigc
    obtain ⟨he0eq, hwf0, hp0le, hintP⟩ := hP0
    refine ⟨he0eq, ?_, ?_, ?_⟩
    · exact hwf0.stepInt c0
    · omega
    · rw [F64Sc.stepInt_intCount, hintP]
      omega
  have hP0 : P e p S := ⟨rfl, hdwf, by omega, by rw [hint0]; omega⟩
  have hloop := f64_digit_loop_exs (body := f64IntDigitBody) (trueStmt := f64IntTrue)
    (step := F64Sc.stepInt) (P := P) f64IntDigitBody_eq hbody hPstep
    (lc := lc) (m := m) (pb := pb) (sp := sp) (e := e) (off := p) (S := S)
    (pblk := pblk) (blk := blk) h1 h2 h3 hmP hmS hspne he hp hAt hP0
  obtain ⟨l', blk', hLoopEx, hl1, hl2, hl3, hAt'⟩ := hloop
  refine ⟨l', blk', ?_, hl1, hl2, hl3, hAt'⟩
  simpa [f64_loop0_eq] using hLoopEx


theorem foldStep_stepInt_DigWf {S : F64Sc} (h : S.DigWf) (ds : Bytes) :
    (foldStep F64Sc.stepInt S ds).DigWf := by
  induction ds generalizing S with
  | nil => simpa [foldStep] using h
  | cons c cs ih => exact ih (h.stepInt c)

theorem F64MemOnly_upd (m : Mem) (sp : Nat) (blk : Block) :
    F64MemOnly m (m.upd sp blk) sp := by
  intro x hx
  simp [Mem.upd, hx]


abbrev f64ScanIntTailStmt : Stmt := .seq f64ScanIntBranch f64ScanTail

theorem mem_upd_of_eq_scan (m : Mem) (b : Nat) (blk : Block)
    (h : m b = some blk) : m.upd b blk = m := by
  funext x
  by_cases hx : x = b
  · subst hx; simp [Mem.upd, h]
  · simp [Mem.upd, hx]

def F64InitState (S : F64Sc) (neg : Bool) : Prop :=
  S.neg = (if neg then 1 else 0) ∧
  S.digs = [] ∧ S.numLen = 0 ∧ S.denLen = 0 ∧ S.tmpLen = 0 ∧
  S.ndig = 0 ∧ S.sticky = 0 ∧ S.seen = 0 ∧ S.expSign = 1 ∧
  S.intCount = 0 ∧ S.leadZeros = 0 ∧ S.expMag = 0

theorem F64InitState.digWf {S : F64Sc} {neg : Bool} (h : F64InitState S neg) :
    S.DigWf := by
  rcases h with ⟨_, hdigs, _, _, _, hnd, hst, hseen, _, _, _, _⟩
  simp [F64Sc.DigWf, hdigs, hnd, hst, hseen]

theorem f64_initialSc_init : F64InitState f64InitialSc false := by
  simp [F64InitState, f64InitialSc]

theorem f64_scan_int_tail_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (neg : Bool)
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p < e)
    (hAt : F64ScratchAt blk S) (hstate : F64InitState S neg)
    (hspan : e - p ≤ 9223372036854775807) :
    let ds := List.take (e - p) (List.drop p pblk)
    match numAfter neg ds with
    | some (n, []) =>
      ∃ l' blk' S',
        ExS Gen.prog ⟨lc, m, false⟩ (.seq f64ScanIntBranch f64ScanTail)
            (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' ∧ ScanOf S' n ∧ F64MemOnly m (m.upd sp blk') sp
    | _ =>
      ∃ l' blk',
        ExS Gen.prog ⟨lc, m, false⟩ (.seq f64ScanIntBranch f64ScanTail)
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          F64MemOnly m (m.upd sp blk') sp := by
  intro ds
  have hlt : p < pblk.length := by omega
  let c := pblk.get ⟨p, hlt⟩
  have hc : pblk[p]? = some c := by dsimp only [c]; exact List.getElem?_eq_getElem hlt
  have hds : ds = c :: List.take (e - (p + 1)) (List.drop (p + 1) pblk) := by
    dsimp only [ds, c]
    exact sw_slice_step pblk p e hp he (pblk.get ⟨p, hlt⟩) hc
  let rest := List.take (e - (p + 1)) (List.drop (p + 1) pblk)
  have hds' : ds = c :: rest := hds
  have hEq48Ev : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq 48)
      (boolVal (decide (c.toNat = 48))) :=
    evByteEqNat (lc := lc) (m := m) (pb := pb) (off := p) (blk := pblk) (c := c)
      h3 hmP hlt hc 48 (by decide)
  by_cases hc0 : c.toNat = 48
  · -- integer part is exactly "0"
    have hEqT : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq 48) (boolVal true) := by
      have hdec : decide (c.toNat = 48) = true := decide_eq_true hc0
      simpa [hdec] using hEq48Ev
    have hcEq0 : c = 0x30 := by
      apply UInt8.toNat_inj.mp; rw [hc0]; rfl
    rcases hstate with ⟨hnegS, hdigsS, hnumS, hdenS, htmpS, hndS, hstS, hseenS,
      hexpSignS, hintS, hleadS, hexpMagS⟩
    have hdwfS : S.DigWf := F64InitState.digWf ⟨hnegS, hdigsS, hnumS, hdenS, htmpS, hndS,
      hstS, hseenS, hexpSignS, hintS, hleadS, hexpMagS⟩
    have hcastI1 : EvE Gen.prog ⟨lc, m, false⟩ (f64I64Cast32 1) (.int IntTy.i64 1) :=
      EvE.cast (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 1))
        (evalCast_i64_i32_lit 1 (by decide))
    obtain ⟨hExIc, hAtIcRaw⟩ := exsSetField64Const (lc := lc) (m := m) (sp := sp)
      (blk := blk) (S := S) (f := .intCount) (v := 1) (e := f64I64Cast32 1)
      h2 hmS hAt rfl (by decide : 1 < 256 ^ F64Field.intCount.width)
      (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI1)
    let b1 := splice blk 3040 (encodeLE 8 1)
    let S1 := S.setField .intCount 1
    have hAt1 : F64ScratchAt b1 S1 := by simpa [b1, S1] using hAtIcRaw
    have hmS1 : (m.upd sp b1) sp = some b1 := by simp [Mem.upd]
    have hExIc' : ExS Gen.prog ⟨lc, m, false⟩
        (f64StoreI64E 3040 (f64I64Cast32 1)) .normal
        ⟨lc, m.upd sp b1, false⟩ := by
      simpa [b1, f64StoreI64E, f64Fld] using hExIc
    have hcastI1' : EvE Gen.prog ⟨lc, m.upd sp b1, false⟩
        (f64I64Cast32 1) (.int IntTy.i64 1) :=
      EvE.cast (p := Gen.prog) (s := ⟨lc, m.upd sp b1, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m.upd sp b1, false⟩)
          (.int IntTy.i32 1)) (evalCast_i64_i32_lit 1 (by decide))
    obtain ⟨hExLz, hAtLzRaw⟩ := exsSetField64Const (lc := lc) (m := m.upd sp b1)
      (sp := sp) (blk := b1) (S := S1) (f := .leadZeros) (v := 1)
      (e := f64I64Cast32 1) h2 hmS1 hAt1 rfl
      (by decide : 1 < 256 ^ F64Field.leadZeros.width)
      (by simpa [f64I64Cast32, f64C32, IntTy.i32] using hcastI1')
    let b2 := splice b1 3048 (encodeLE 8 1)
    let S2 := S1.setField .leadZeros 1
    have hAt2 : F64ScratchAt b2 S2 := by simpa [b2, S2] using hAtLzRaw
    have hmS2 : (m.upd sp b2) sp = some b2 := by simp [Mem.upd]
    have hmP2 : (m.upd sp b2) pb = some pblk := by
      simp [Mem.upd, Ne.symm hspne, hmP]
    have hExLz' : ExS Gen.prog ⟨lc, m.upd sp b1, false⟩
        (f64StoreI64E 3048 (f64I64Cast32 1)) .normal
        ⟨lc, m.upd sp b2, false⟩ := by
      simpa [b2, f64StoreI64E, f64Fld] using hExLz
    let p1 := p + 1
    let lcP := lc.upd 3 (.ptr pb p1)
    have hAdv : ExS Gen.prog ⟨lc, m.upd sp b2, false⟩ f64AdvP .normal
        ⟨lcP, m.upd sp b2, false⟩ := by
      have h := exsAdvP (lc := lc) (m := m.upd sp b2) (pb := pb) (off := p)
        (blk := pblk) h3 hmP2 (by omega)
      simpa [p1, lcP] using h
    have hZeroBranch : ExS Gen.prog ⟨lc, m, false⟩ f64ScanZeroBranch .normal
        ⟨lcP, m.upd sp b2, false⟩ := by
      have h := ExS.seq hExIc' (ExS.seq hExLz' hAdv)
      simpa [f64ScanZeroBranch] using h
    have hIntEx : ExS Gen.prog ⟨lc, m, false⟩ f64ScanIntBranch .normal
        ⟨lcP, m.upd sp b2, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64ByteCmp .eq 48) (a := f64ScanZeroBranch)
        (b := .ite f64FirstDigitCond Gen.tg3json__f64_scan_loop0 (f64Ret 0))
        (vc := boolVal true) (bc := true) hEqT (truthy_boolVal true) hZeroBranch
      simpa [f64ScanIntBranch] using h
    have h1P : lcP 1 = some (.ptr pb e) := by simpa [lcP] using h1
    have h2P : lcP 2 = some (.ptr sp 0) := by simpa [lcP] using h2
    have h3P : lcP 3 = some (.ptr pb p1) := by simp [lcP]
    have hdwf2 : S2.DigWf := by
      have h1' := hdwfS.setIntCount 1
      exact h1'.setLeadZeros 1
    have hExpSign2 : S2.expSign = 1 := by simp [S2, S1, F64Sc.setField, hexpSignS]
    have hExpMag2 : S2.expMag = 0 := by simp [S2, S1, F64Sc.setField, hexpMagS]
    have hlead2 : S2.leadZeros + (e - p1) ≤ 9223372036854775807 := by
      simp [S2, S1, F64Sc.setField]
      omega
    have hsuf1 : List.take (e - p1) (List.drop p1 pblk) = rest := rfl
    have hTail := f64_scan_tail_exs (lc := lcP) (m := m.upd sp b2)
      (pb := pb) (sp := sp) (p := p1) (e := e) (S := S2) (pblk := pblk)
      (blk := b2) h1P h2P h3P hmP2 hmS2 hspne he (by omega) hAt2 hdwf2
      hExpSign2 hExpMag2 hlead2
    dsimp only at hTail
    rw [hsuf1] at hTail
    cases hPE : parseFracExp rest with
    | none =>
      have hNum : numAfter neg ds = none := by
        rw [hds', hcEq0]
        change (match parseFracExp rest with
          | none => none
          | some (frac, sgn, ed, r) =>
            some (NumberLexeme.mk neg [0x30] frac sgn ed, r)) = none
        rw [hPE]
      have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lcP, m.upd sp b2, false⟩
          f64ScanTail (.ret (some (.int IntTy.i32 0)))
          ⟨l', (m.upd sp b2).upd sp blk', false⟩ ∧ F64ScratchAt blk' S' := by
        simpa [hPE] using hTail
      obtain ⟨l', blk', S', hTailEx, hAt'⟩ := hTail'
      have hWhole := ExS.seq hIntEx hTailEx
      have hmem : (m.upd sp b2).upd sp blk' = m.upd sp blk' :=
        Mem.upd_upd_same m sp b2 blk'
      rw [hmem] at hWhole
      rw [hNum]
      refine ⟨l', blk', ?_, ?_⟩
      · simpa [f64ScanIntTailStmt] using hWhole
      · exact F64MemOnly_upd m sp blk'
    | some x =>
      rcases x with ⟨frac, sgn, ed, r⟩
      cases r with
      | nil =>
        have hNum : numAfter neg ds =
              some (NumberLexeme.mk neg [0x30] frac sgn ed, []) := by
          rw [hds', hcEq0]
          change (match parseFracExp rest with
            | none => none
            | some (frac, sgn, ed, r) =>
              some (NumberLexeme.mk neg [0x30] frac sgn ed, r)) = _
          rw [hPE]
        have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lcP, m.upd sp b2, false⟩
            f64ScanTail (.ret (some (.int IntTy.i32 1)))
            ⟨l', (m.upd sp b2).upd sp blk', false⟩ ∧
            F64ScratchAt blk' S' ∧ TailState S2 S' frac sgn ed := by
          simpa [hPE] using hTail
        obtain ⟨l', blk', S', hTailEx, hAt', hTailState⟩ := hTail'
        have hWhole := ExS.seq hIntEx hTailEx
        have hmem : (m.upd sp b2).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp b2 blk'
        rw [hmem] at hWhole
        rw [hNum]
        have hwf : (NumberLexeme.mk neg [0x30] frac sgn ed).WellFormed :=
          numAfter_wellFormed hNum
        have hScan := ScanOf.of_zero_tail (neg := neg) (S := S2) (S' := S')
          (frac := frac) (sgn := sgn) (ed := ed) hwf
          (by simp [S2, S1, F64Sc.setField, hnegS])
          (by simp [S2, S1, F64Sc.setField])
          (by simp [S2, S1, F64Sc.setField])
          (by simp [S2, S1, F64Sc.setField, hdigsS])
          (by simp [S2, S1, F64Sc.setField, hndS])
          (by simp [S2, S1, F64Sc.setField, hstS])
          (by simp [S2, S1, F64Sc.setField, hseenS])
          (by simp [S2, S1, F64Sc.setField, hexpSignS])
          (by simp [S2, S1, F64Sc.setField, hexpMagS])
          (by simp [S2, S1, F64Sc.setField, hnumS])
          (by simp [S2, S1, F64Sc.setField, hdenS])
          (by simp [S2, S1, F64Sc.setField, htmpS])
          hTailState
        exact ⟨l', blk', S', by simpa [f64ScanIntTailStmt] using hWhole, hAt', hScan,
          F64MemOnly_upd m sp blk'⟩
      | cons rb rs =>
        have hNum : numAfter neg ds =
              some (NumberLexeme.mk neg [0x30] frac sgn ed, rb :: rs) := by
          rw [hds', hcEq0]
          change (match parseFracExp rest with
            | none => none
            | some (frac, sgn, ed, r) =>
              some (NumberLexeme.mk neg [0x30] frac sgn ed, r)) = _
          rw [hPE]
        have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lcP, m.upd sp b2, false⟩
            f64ScanTail (.ret (some (.int IntTy.i32 0)))
            ⟨l', (m.upd sp b2).upd sp blk', false⟩ ∧ F64ScratchAt blk' S' := by
          simpa [hPE] using hTail
        obtain ⟨l', blk', S', hTailEx, hAt'⟩ := hTail'
        have hWhole := ExS.seq hIntEx hTailEx
        have hmem : (m.upd sp b2).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp b2 blk'
        rw [hmem] at hWhole
        rw [hNum]
        exact ⟨l', blk', by simpa [f64ScanIntTailStmt] using hWhole,
          F64MemOnly_upd m sp blk'⟩
  · -- nonzero leading digit or invalid first byte
    have hEqF : EvE Gen.prog ⟨lc, m, false⟩ (f64ByteCmp .eq 48) (boolVal false) := by
      have hdec : decide (c.toNat = 48) = false := by simp [hc0]
      simpa [hdec] using hEq48Ev
    have hFirstEv := evFirstDigitCond (lc := lc) (m := m) (pb := pb) (off := p)
      (blk := pblk) (c := c) h3 hmP hlt hc
    by_cases hfirst : 49 ≤ c.toNat ∧ c.toNat ≤ 57
    · -- integer part starts with 1..9
      have hFirstT : EvE Gen.prog ⟨lc, m, false⟩ f64FirstDigitCond (boolVal true) := by
        have hdec : decide (49 ≤ c.toNat ∧ c.toNat ≤ 57) = true := decide_eq_true hfirst
        simpa [hdec] using hFirstEv
      have hdigC : isDigit c = true := by
        unfold isDigit
        simp
        omega
      have hcne : c ≠ 0x30 := by
        intro h; apply hc0; rw [h]; rfl
      rcases hstate with ⟨hnegS, hdigsS, hnumS, hdenS, htmpS, hndS, hstS, hseenS,
        hexpSignS, hintS, hleadS, hexpMagS⟩
      have hdwfS : S.DigWf := F64InitState.digWf ⟨hnegS, hdigsS, hnumS, hdenS, htmpS, hndS,
        hstS, hseenS, hexpSignS, hintS, hleadS, hexpMagS⟩
      have hLoop := f64_scan_int_loop_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
        (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk)
        h1 h2 h3 hmP hmS hspne he (by omega) hAt hdwfS hintS hspan
      obtain ⟨lL, blkL, hLoopEx, hl1, hl2, hl3, hAtL⟩ := hLoop
      -- capture facts about the integer digit run
      let digits := (takeDigits ds).1
      let rem := (takeDigits ds).2
      have hTA : takeDigits ds =
          (c :: (takeDigits rest).1, (takeDigits rest).2) := by
        rw [hds']
        simp only [takeDigits, hdigC, if_true]
      let dc := (takeDigits rest).1
      have hDigitsEq : digits = c :: dc := by
        dsimp only [digits, dc]
        rw [hTA]
      have hRemEq : rem = (takeDigits rest).2 := by
        dsimp only [rem]; rw [hTA]
      have hNumEq : numAfter neg (c :: rest) =
          match parseFracExp (takeDigits rest).snd with
          | none => none
          | some (frac, sgn, ed, r) =>
            some (NumberLexeme.mk neg (c :: (takeDigits rest).1) frac sgn ed, r) := by
        unfold numAfter
        simp only [hcne, hdigC, if_false, if_true]
        cases parseFracExp (takeDigits rest).snd with
        | none => rfl
        | some p => rcases p with ⟨frac, sgn, ed, rest'⟩; rfl
      have hLoopEx' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan_loop0 .normal
          ⟨lL, m.upd sp blkL, false⟩ := hLoopEx
      have hIntBranch : ExS Gen.prog ⟨lc, m, false⟩ f64ScanIntBranch .normal
          ⟨lL, m.upd sp blkL, false⟩ := by
        have hFirstIte := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64FirstDigitCond) (a := Gen.tg3json__f64_scan_loop0) (b := f64Ret 0)
          (vc := boolVal true) (bc := true) hFirstT (truthy_boolVal true) hLoopEx'
        have hOuter := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64ByteCmp .eq 48) (a := f64ScanZeroBranch)
          (b := .ite f64FirstDigitCond Gen.tg3json__f64_scan_loop0 (f64Ret 0))
          (vc := boolVal false) (bc := false) hEqF (truthy_boolVal false) hFirstIte
        simpa [f64ScanIntBranch] using hOuter
      let Si := foldStep F64Sc.stepInt S digits
      have hAtSi : F64ScratchAt blkL Si := by simpa [Si, digits] using hAtL
      have hdwfSi : Si.DigWf := foldStep_stepInt_DigWf hdwfS digits
      have hExpSignSi : Si.expSign = 1 := by
        rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_expSign, hexpSignS]
      have hExpMagSi : Si.expMag = 0 := by
        rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_expMag, hexpMagS]
      have hleadSi : Si.leadZeros = 0 := by
        rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_leadZeros, hleadS]
      have hlenDs : ds.length = e - p := by
        dsimp only [ds]
        exact take_drop_length_eq pblk p e (by omega) he
      have htdDs : ds = digits ++ rem := by dsimp only [digits, rem]; exact takeDigits_append ds
      have hlenTD := congrArg List.length htdDs
      simp only [List.length_append] at hlenTD
      have hprem : p + digits.length ≤ e := by omega
      have hsuf : List.take (e - (p + digits.length)) (List.drop (p + digits.length) pblk) = rem := by
        let dsTmp := List.take (e - p) (List.drop p pblk)
        have h := take_drop_after_takeDigits pblk p e (by omega) he
        have htake : (takeDigits dsTmp).1 = digits := rfl
        have hrem2 : (takeDigits dsTmp).2 = rem := rfl
        have hpEq : p + (takeDigits dsTmp).1.length = p + digits.length := by rw [htake]
        rw [← hpEq, h]
      have hleadSi' : Si.leadZeros + (e - (p + digits.length)) ≤ 9223372036854775807 := by
        rw [hleadSi]
        have hremLen : rem.length = e - (p + digits.length) := by omega
        omega
      have h3L : lL 3 = some (.ptr pb (p + digits.length)) := by
        have h := hl3
        simpa [digits, ds] using h
      have hTail := f64_scan_tail_exs (lc := lL) (m := m.upd sp blkL)
        (pb := pb) (sp := sp) (p := p + digits.length) (e := e) (S := Si)
        (pblk := pblk) (blk := blkL)
        (by rw [hl1]; exact h1) (by rw [hl2]; exact h2) h3L
        (by simp [Mem.upd, Ne.symm hspne, hmP]) (by simp [Mem.upd])
        hspne he hprem hAtSi hdwfSi hExpSignSi hExpMagSi hleadSi'
      dsimp only at hTail
      rw [hsuf] at hTail
      cases hPE : parseFracExp rem with
      | none =>
        have hNum : numAfter neg ds = none := by
          rw [hds', hNumEq, ← hRemEq, hPE]
        have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lL, m.upd sp blkL, false⟩
            f64ScanTail (.ret (some (.int IntTy.i32 0)))
            ⟨l', (m.upd sp blkL).upd sp blk', false⟩ ∧ F64ScratchAt blk' S' := by
          simpa [hPE] using hTail
        obtain ⟨l', blk', S', hTailEx, hAt'⟩ := hTail'
        have hWhole := ExS.seq hIntBranch hTailEx
        have hmem : (m.upd sp blkL).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp blkL blk'
        rw [hmem] at hWhole
        rw [hNum]
        exact ⟨l', blk', by simpa [f64ScanIntTailStmt] using hWhole,
          F64MemOnly_upd m sp blk'⟩
      | some x =>
        rcases x with ⟨frac, sgn, ed, r⟩
        cases r with
        | nil =>
          have hNum : numAfter neg ds =
                some (NumberLexeme.mk neg (c :: dc) frac sgn ed, []) := by
            rw [hds', hNumEq, ← hRemEq, hPE]
          have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lL, m.upd sp blkL, false⟩
              f64ScanTail (.ret (some (.int IntTy.i32 1)))
              ⟨l', (m.upd sp blkL).upd sp blk', false⟩ ∧
              F64ScratchAt blk' S' ∧ TailState Si S' frac sgn ed := by
            simpa [hPE] using hTail
          obtain ⟨l', blk', S', hTailEx, hAt', hTailState⟩ := hTail'
          have hWhole := ExS.seq hIntBranch hTailEx
          have hmem : (m.upd sp blkL).upd sp blk' = m.upd sp blk' :=
            Mem.upd_upd_same m sp blkL blk'
          rw [hmem] at hWhole
          rw [hNum]
          have hcap := foldStep_stepInt_canonical_capture (S := S) (c := c) (cs := dc)
            hseenS hdigsS hndS hstS hcne
          have hDigitsCap : digits = c :: dc := hDigitsEq
          have hSiEq : Si = foldStep F64Sc.stepInt S (c :: dc) := by
            dsimp only [Si]
            rw [hDigitsCap]
          obtain ⟨hcapDigs, hcapNd, hcapSt, hcapSeen, hcapLead, hcapInt⟩ := hcap
          have hSiDigs : Si.digs = (c :: dc).take 800 := by
            rw [hSiEq]; exact hcapDigs
          have hSiNd : Si.ndig = ((c :: dc).take 800).length := by
            rw [hSiEq]; exact hcapNd
          have hSiSt : Si.sticky =
              (if (((c :: dc).drop 800).any (fun b => b != 0x30)) then 1 else 0) := by
            rw [hSiEq]; exact hcapSt
          have hSiSeen : Si.seen = 1 := by rw [hSiEq]; exact hcapSeen
          have hSiLead : Si.leadZeros = 0 := by
            rw [hSiEq, hcapLead, hleadS]
          have hSiNeg : Si.neg = (if neg then 1 else 0) := by
            rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_neg, hnegS]
          have hSiExpSign : Si.expSign = 1 := hExpSignSi
          have hSiExpMag : Si.expMag = 0 := hExpMagSi
          have hSiNum : Si.numLen = 0 := by
            rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_numLen, hnumS]
          have hSiDen : Si.denLen = 0 := by
            rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_denLen, hdenS]
          have hSiTmp : Si.tmpLen = 0 := by
            rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_tmpLen, htmpS]
          have hSiInt : Si.intCount = (c :: dc).length := by
            rw [show Si = foldStep F64Sc.stepInt S digits from rfl, foldStep_stepInt_intCount, hDigitsCap, hintS]
            simp
          have hwfN : (NumberLexeme.mk neg (c :: dc) frac sgn ed).WellFormed :=
            numAfter_wellFormed hNum
          have hScan := ScanOf.of_nz_tail (neg := neg) (c := c) (dc := dc)
            (S := Si) (S' := S') (frac := frac) (sgn := sgn) (ed := ed)
            hwfN hcne hSiNeg hSiInt hSiLead hSiDigs hSiNd hSiSt hSiSeen hSiExpSign
            hSiExpMag hSiNum hSiDen hSiTmp hTailState
          exact ⟨l', blk', S', by simpa [f64ScanIntTailStmt] using hWhole, hAt',
            hScan, F64MemOnly_upd m sp blk'⟩
        | cons rb rs =>
          have hNum : numAfter neg ds =
                some (NumberLexeme.mk neg (c :: dc) frac sgn ed, rb :: rs) := by
            rw [hds', hNumEq, ← hRemEq, hPE]
          have hTail' : ∃ l' blk' S', ExS Gen.prog ⟨lL, m.upd sp blkL, false⟩
              f64ScanTail (.ret (some (.int IntTy.i32 0)))
              ⟨l', (m.upd sp blkL).upd sp blk', false⟩ ∧ F64ScratchAt blk' S' := by
            simpa [hPE] using hTail
          obtain ⟨l', blk', S', hTailEx, hAt'⟩ := hTail'
          have hWhole := ExS.seq hIntBranch hTailEx
          have hmem : (m.upd sp blkL).upd sp blk' = m.upd sp blk' :=
            Mem.upd_upd_same m sp blkL blk'
          rw [hmem] at hWhole
          rw [hNum]
          exact ⟨l', blk', by simpa [f64ScanIntTailStmt] using hWhole,
            F64MemOnly_upd m sp blk'⟩
    · -- invalid leading byte
      have hFirstF : EvE Gen.prog ⟨lc, m, false⟩ f64FirstDigitCond (boolVal false) := by
        have hdec : decide (49 ≤ c.toNat ∧ c.toNat ≤ 57) = false := by simp [hfirst]
        simpa [hdec] using hFirstEv
      have hdigFalse : isDigit c = false := by
        cases h : isDigit c with
        | false => rfl
        | true =>
          exfalso
          have hs := isDigit_spec h
          apply hfirst
          constructor <;> omega
      have hRet0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
        simpa [f64Ret, f64C32, IntTy.i32] using h
      have hFirstFStmt := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64FirstDigitCond) (a := Gen.tg3json__f64_scan_loop0) (b := f64Ret 0)
        (vc := boolVal false) (bc := false) hFirstF (truthy_boolVal false) hRet0
      have hIntRet : ExS Gen.prog ⟨lc, m, false⟩ f64ScanIntBranch
          (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
        have hOuter := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64ByteCmp .eq 48) (a := f64ScanZeroBranch)
          (b := .ite f64FirstDigitCond Gen.tg3json__f64_scan_loop0 (f64Ret 0))
          (vc := boolVal false) (bc := false) hEqF (truthy_boolVal false) hFirstFStmt
        simpa [f64ScanIntBranch] using hOuter
      have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (a := f64ScanIntBranch) (b := f64ScanTail) hIntRet
      have hcne0 : c ≠ 0x30 := fun h => hc0 (by rw [h]; rfl)
      have hNum : numAfter neg ds = none := by
        rw [hds']
        simp [numAfter, hcne0, hdigFalse]
      rw [hNum]
      have hupd := mem_upd_of_eq_scan m sp blk hmS
      exact ⟨lc, blk, by simpa [hupd, f64ScanIntTailStmt] using hWhole,
        F64MemOnly_upd m sp blk⟩


theorem f64_scan_empty_int_exs
    {lc : Locals} {m : Mem} {pb sp p e : Nat} {S : F64Sc} {pblk blk : Block}
    (neg : Bool)
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb p))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (he : e ≤ pblk.length) (hp : p ≤ e)
    (hAt : F64ScratchAt blk S) (hstate : F64InitState S neg)
    (hspan : e - p ≤ 9223372036854775807) :
    match numAfter neg (List.take (e - p) (List.drop p pblk)) with
    | some (n, []) =>
      ∃ l' blk' S',
        ExS Gen.prog ⟨lc, m, false⟩
            (.seq f64ScanEmptyStmt f64ScanIntTailStmt)
            (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' ∧ ScanOf S' n ∧ F64MemOnly m (m.upd sp blk') sp
    | _ =>
      ∃ l' blk',
        ExS Gen.prog ⟨lc, m, false⟩
            (.seq f64ScanEmptyStmt f64ScanIntTailStmt)
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          F64MemOnly m (m.upd sp blk') sp := by
  by_cases hlt : p < e
  · have hGeEv := evPtrGeP (lc := lc) (m := m) (pb := pb) (o := p) (e := e) h3 h1
    have hGeF : EvE Gen.prog ⟨lc, m, false⟩ f64PtrGeP (boolVal false) := by
      have hdec : decide (p ≥ e) = false := decide_eq_false (by omega)
      simpa [hdec] using hGeEv
    have hSkip := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64PtrGeP) (a := f64Ret 0) (b := .skip)
      (vc := boolVal false) (bc := false) hGeF (truthy_boolVal false)
      (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hSkip' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanEmptyStmt .normal
        ⟨lc, m, false⟩ := by simpa [f64ScanEmptyStmt] using hSkip
    have hInt := f64_scan_int_tail_exs (lc := lc) (m := m) (pb := pb) (sp := sp)
      (p := p) (e := e) (S := S) (pblk := pblk) (blk := blk) neg
      h1 h2 h3 hmP hmS hspne he hlt hAt hstate hspan
    cases hNum : numAfter neg (List.take (e - p) (List.drop p pblk)) with
    | none =>
      simp only [hNum] at hInt
      obtain ⟨l', blk', hEx, hmem⟩ := hInt
      have hWhole := ExS.seq hSkip' hEx
      dsimp only
      exact ⟨l', blk', by simpa using hWhole, hmem⟩
    | some nr =>
      obtain ⟨n, r⟩ := nr
      cases r with
      | nil =>
        simp only [hNum] at hInt
        obtain ⟨l', blk', S', hEx, hAt', hScan, hmem⟩ := hInt
        have hWhole := ExS.seq hSkip' hEx
        dsimp only
        exact ⟨l', blk', S', by simpa using hWhole, hAt', hScan, hmem⟩
      | cons rb rs =>
        simp only [hNum] at hInt
        obtain ⟨l', blk', hEx, hmem⟩ := hInt
        have hWhole := ExS.seq hSkip' hEx
        dsimp only
        exact ⟨l', blk', by simpa using hWhole, hmem⟩
  · have hpe : p = e := by omega
    subst p
    have hGeEv := evPtrGeP (lc := lc) (m := m) (pb := pb) (o := e) (e := e) h3 h1
    have hGeT : EvE Gen.prog ⟨lc, m, false⟩ f64PtrGeP (boolVal true) := by
      have hdec : decide (e ≥ e) = true := by simp
      simpa [hdec] using hGeEv
    have hRet0 : ExS Gen.prog ⟨lc, m, false⟩ (f64Ret 0)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      have h := ExS.ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 0))
      simpa [f64Ret, f64C32, IntTy.i32] using h
    have hEmptyRet := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64PtrGeP) (a := f64Ret 0) (b := .skip)
      (vc := boolVal true) (bc := true) hGeT (truthy_boolVal true) hRet0
    have hEmptyRet' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanEmptyStmt
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ := by
      simpa [f64ScanEmptyStmt] using hEmptyRet
    have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (a := f64ScanEmptyStmt) (b := f64ScanIntTailStmt) hEmptyRet'
    have hNum : numAfter neg (List.take (e - e) (List.drop e pblk)) = none := by
      have hds : List.take (e - e) (List.drop e pblk) = [] := by simp
      rw [hds]; rfl
    rw [hNum]
    have hupd := mem_upd_of_eq_scan m sp blk hmS
    exact ⟨lc, blk, by simpa [hupd] using hWhole, F64MemOnly_upd m sp blk⟩


theorem F64InitState.setNeg1 {S : F64Sc} (h : F64InitState S false) :
    F64InitState (S.setField .neg 1) true := by
  rcases h with ⟨hneg, hdigs, hnum, hden, htmp, hnd, hst, hseen, hexpSign,
    hint, hlead, hexpMag⟩
  simp [F64InitState, F64Sc.setField, hdigs, hnum, hden, htmp, hnd, hst, hseen,
    hexpSign, hint, hlead, hexpMag]

theorem f64_scan_rest_exs
    {lc : Locals} {m : Mem} {pb sp o e : Nat} {S : F64Sc} {pblk blk : Block}
    (h1 : lc 1 = some (.ptr pb e)) (h2 : lc 2 = some (.ptr sp 0))
    (h3 : lc 3 = some (.ptr pb o))
    (hmP : m pb = some pblk) (hmS : m sp = some blk)
    (hspne : sp ≠ pb) (ho : o ≤ e) (he : e ≤ pblk.length)
    (hAt : F64ScratchAt blk S) (hstate : F64InitState S false)
    (hspan : e - o ≤ 9223372036854775807) :
    let rest : Stmt := .seq f64ScanMinusStmt
      (.seq f64ScanEmptyStmt f64ScanIntTailStmt)
    let span := List.take (e - o) (List.drop o pblk)
    match parseNumber span with
    | some (n, []) =>
      ∃ l' blk' S',
        ExS Gen.prog ⟨lc, m, false⟩ rest
            (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          F64ScratchAt blk' S' ∧ ScanOf S' n ∧ F64MemOnly m (m.upd sp blk') sp
    | _ =>
      ∃ l' blk',
        ExS Gen.prog ⟨lc, m, false⟩ rest
            (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          F64MemOnly m (m.upd sp blk') sp := by
  intro rest span
  by_cases hlt : o < e
  · have holt : o < pblk.length := by omega
    let c := pblk.get ⟨o, holt⟩
    have hc : pblk[o]? = some c := by dsimp only [c]; exact List.getElem?_eq_getElem holt
    have hMinusEv := evPtrLtEqAt 45 (lc := lc) (m := m) (pb := pb) (off := o)
      (e := e) (pblk := pblk) (c := c) h3 h1 hmP he hlt hc (by decide)
    by_cases hminus : c.toNat = 45
    · -- leading minus sign: store neg=1 and advance, then empty+int scan
      have hMinusT : EvE Gen.prog ⟨lc, m, false⟩ f64MinusCond (boolVal true) := by
        have hdec : decide (c.toNat = 45) = true := decide_eq_true hminus
        simpa [f64MinusCond, hdec] using hMinusEv
      have hc2d : c = 0x2D := by
        apply UInt8.toNat_inj.mp
        rw [hminus]; rfl
      obtain ⟨hExStoreRaw, hAtStoreRaw⟩ := exsSetField32Const (lc := lc) (m := m)
        (sp := sp) (blk := blk) (S := S) (f := .neg) (v := 1) h2 hmS hAt rfl
        (by decide : 1 < 256 ^ F64Field.neg.width)
      let blkM := splice blk 3020 (encodeLE 4 1)
      let S1 := S.setField .neg 1
      have hAt1 : F64ScratchAt blkM S1 := by simpa [blkM, S1] using hAtStoreRaw
      have hExStore : ExS Gen.prog ⟨lc, m, false⟩
          (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 1)) .normal
          ⟨lc, m.upd sp blkM, false⟩ := by simpa [blkM] using hExStoreRaw
      have hmS1 : (m.upd sp blkM) sp = some blkM := by simp [Mem.upd]
      have hmP1 : (m.upd sp blkM) pb = some pblk := by
        simp [Mem.upd, Ne.symm hspne, hmP]
      let o1 := o + 1
      let lcA := lc.upd 3 (.ptr pb o1)
      have hAdv : ExS Gen.prog ⟨lc, m.upd sp blkM, false⟩ f64AdvP .normal
          ⟨lcA, m.upd sp blkM, false⟩ := by
        have h := exsAdvP (lc := lc) (m := m.upd sp blkM) (pb := pb) (off := o)
          (blk := pblk) h3 hmP1 (by omega)
        simpa [o1, lcA] using h
      have hMinusBranch : ExS Gen.prog ⟨lc, m, false⟩
          (.seq (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 1)) f64AdvP)
          .normal ⟨lcA, m.upd sp blkM, false⟩ := ExS.seq hExStore hAdv
      have hMinusEx : ExS Gen.prog ⟨lc, m, false⟩ f64ScanMinusStmt .normal
          ⟨lcA, m.upd sp blkM, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := f64MinusCond)
          (a := .seq (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 1)) f64AdvP)
          (b := .skip) (vc := boolVal true) (bc := true) hMinusT
          (truthy_boolVal true) hMinusBranch
        simpa [f64ScanMinusStmt, f64StoreI32, f64Fld, f64C32] using h
      have h1A : lcA 1 = some (.ptr pb e) := by simpa [lcA] using h1
      have h2A : lcA 2 = some (.ptr sp 0) := by simpa [lcA] using h2
      have h3A : lcA 3 = some (.ptr pb o1) := by simp [lcA]
      have hstate1 : F64InitState S1 true := F64InitState.setNeg1 hstate
      have hspan1 : e - o1 ≤ 9223372036854775807 := by omega
      have hEmpty := f64_scan_empty_int_exs (lc := lcA) (m := m.upd sp blkM)
        (pb := pb) (sp := sp) (p := o1) (e := e) (S := S1)
        (pblk := pblk) (blk := blkM) true h1A h2A h3A hmP1 hmS1 hspne he
        (by omega) hAt1 hstate1 hspan1
      have hsplit : span = c :: List.take (e - o1) (List.drop o1 pblk) := by
        dsimp only [span, c]
        exact sw_slice_step pblk o e (by omega) he (pblk.get ⟨o, holt⟩) hc
      have hparse : parseNumber span =
          numAfter true (List.take (e - o1) (List.drop o1 pblk)) := by
        rw [hsplit, hc2d]
        simp [parseNumber]
      cases hNum : numAfter true (List.take (e - o1) (List.drop o1 pblk)) with
      | none =>
        rw [hNum] at hEmpty
        dsimp only at hEmpty
        obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
        have hWhole := ExS.seq hMinusEx hEx
        have hmemEq : (m.upd sp blkM).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp blkM blk'
        rw [hmemEq] at hWhole
        rw [hparse, hNum]
        exact ⟨l', blk', by simpa [rest] using hWhole, F64MemOnly_upd m sp blk'⟩
      | some nr =>
        obtain ⟨n, r⟩ := nr
        cases r with
        | nil =>
          rw [hNum] at hEmpty
          dsimp only at hEmpty
          obtain ⟨l', blk', S', hEx, hAt', hScan, hmem⟩ := hEmpty
          have hWhole := ExS.seq hMinusEx hEx
          have hmemEq : (m.upd sp blkM).upd sp blk' = m.upd sp blk' :=
            Mem.upd_upd_same m sp blkM blk'
          rw [hmemEq] at hWhole
          rw [hparse, hNum]
          exact ⟨l', blk', S', by simpa [rest] using hWhole, hAt', hScan, F64MemOnly_upd m sp blk'⟩
        | cons rb rs =>
          rw [hNum] at hEmpty
          dsimp only at hEmpty
          obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
          have hWhole := ExS.seq hMinusEx hEx
          have hmemEq : (m.upd sp blkM).upd sp blk' = m.upd sp blk' :=
            Mem.upd_upd_same m sp blkM blk'
          rw [hmemEq] at hWhole
          rw [hparse, hNum]
          exact ⟨l', blk', by simpa [rest] using hWhole, F64MemOnly_upd m sp blk'⟩
    · -- not a minus: skip minus and scan from o
      have hMinusF : EvE Gen.prog ⟨lc, m, false⟩ f64MinusCond (boolVal false) := by
        have hdec : decide (c.toNat = 45) = false := by simp [hminus]
        simpa [f64MinusCond, hdec] using hMinusEv
      have hSkip := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := f64MinusCond)
        (a := .seq (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 1)) f64AdvP)
        (b := .skip) (vc := boolVal false) (bc := false) hMinusF
        (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hSkip' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanMinusStmt .normal
          ⟨lc, m, false⟩ := by simpa [f64ScanMinusStmt, f64StoreI32] using hSkip
      have hEmpty := f64_scan_empty_int_exs (lc := lc) (m := m)
        (pb := pb) (sp := sp) (p := o) (e := e) (S := S)
        (pblk := pblk) (blk := blk) false h1 h2 h3 hmP hmS hspne he
        (by omega) hAt hstate hspan
      have hcne2d : c ≠ 0x2D := by
        intro h; apply hminus; rw [h]; rfl
      have hsplit : span = c :: List.take (e - (o + 1)) (List.drop (o + 1) pblk) := by
        dsimp only [span, c]
        exact sw_slice_step pblk o e (by omega) he (pblk.get ⟨o, holt⟩) hc
      have hparse : parseNumber span =
          numAfter false span := by
        rw [hsplit]
        simp [parseNumber, hcne2d]
      cases hNum : numAfter false span with
      | none =>
        rw [hNum] at hEmpty
        dsimp only at hEmpty
        obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
        have hWhole := ExS.seq hSkip' hEx
        rw [hparse, hNum]
        exact ⟨l', blk', by simpa [rest] using hWhole, F64MemOnly_upd m sp blk'⟩
      | some nr =>
        obtain ⟨n, r⟩ := nr
        cases r with
        | nil =>
          rw [hNum] at hEmpty
          dsimp only at hEmpty
          obtain ⟨l', blk', S', hEx, hAt', hScan, hmem⟩ := hEmpty
          have hWhole := ExS.seq hSkip' hEx
          rw [hparse, hNum]
          exact ⟨l', blk', S', by simpa [rest] using hWhole, hAt', hScan, F64MemOnly_upd m sp blk'⟩
        | cons rb rs =>
          rw [hNum] at hEmpty
          dsimp only at hEmpty
          obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
          have hWhole := ExS.seq hSkip' hEx
          rw [hparse, hNum]
          exact ⟨l', blk', by simpa [rest] using hWhole, hmem⟩
  · -- o = e: optional minus skipped, empty span rejected
    have hoe : o = e := by omega
    subst hoe
    have hMinusF := evPtrLtLandFalse (lc := lc) (m := m) (pb := pb) (off := o) (e := o)
      (f64ByteCmp .eq 45) h3 h1 (by omega)
    have hMinusF' : EvE Gen.prog ⟨lc, m, false⟩ f64MinusCond (boolVal false) := by
      simpa [f64MinusCond] using hMinusF
    have hSkip := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := f64MinusCond)
      (a := .seq (.store (.int ⟨32, true⟩) (f64Fld 3020) (f64C32 1)) f64AdvP)
      (b := .skip) (vc := boolVal false) (bc := false) hMinusF'
      (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hSkip' : ExS Gen.prog ⟨lc, m, false⟩ f64ScanMinusStmt .normal
        ⟨lc, m, false⟩ := by simpa [f64ScanMinusStmt, f64StoreI32] using hSkip
    have hEmpty := f64_scan_empty_int_exs (lc := lc) (m := m)
      (pb := pb) (sp := sp) (p := o) (e := o) (S := S)
      (pblk := pblk) (blk := blk) false h1 h2 h3 hmP hmS hspne he
      (by omega) hAt hstate (by omega)
    have hspanEmpty : span = [] := by
      dsimp only [span]
      simp
    have hparse : parseNumber span = numAfter false span := by
      rw [hspanEmpty]
      simp [parseNumber]
    cases hNum : numAfter false span with
    | none =>
      rw [hNum] at hEmpty
      dsimp only at hEmpty
      obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
      have hWhole := ExS.seq hSkip' hEx
      rw [hparse, hNum]
      exact ⟨l', blk', by simpa [rest] using hWhole, hmem⟩
    | some nr =>
      obtain ⟨n, r⟩ := nr
      cases r with
      | nil =>
        rw [hNum] at hEmpty
        dsimp only at hEmpty
        obtain ⟨l', blk', S', hEx, hAt', hScan, hmem⟩ := hEmpty
        have hWhole := ExS.seq hSkip' hEx
        rw [hparse, hNum]
        exact ⟨l', blk', S', by simpa [rest] using hWhole, hAt', hScan, F64MemOnly_upd m sp blk'⟩
      | cons rb rs =>
        rw [hNum] at hEmpty
        dsimp only at hEmpty
        obtain ⟨l', blk', hEx, hmem⟩ := hEmpty
        have hWhole := ExS.seq hSkip' hEx
        rw [hparse, hNum]
        exact ⟨l', blk', by simpa [rest] using hWhole, hmem⟩


theorem f64_scan_correct_core
    (lc : Locals) (m : Mem) (pb sp o e : Nat) (pblk sblk : Block)
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (hmP : m pb = some pblk) (hmS : m sp = some sblk)
    (hspne : sp ≠ pb) (ho : o ≤ e) (he : e ≤ pblk.length)
    (hlen : sblk.length = F64ScratchSize)
    (hspan : e - o ≤ 9223372036854775807) :
    let span := List.take (e - o) (List.drop o pblk)
    match parseNumber span with
    | some (n, []) =>
      ∃ l' blk' S,
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
          True ∧ F64ScratchAt blk' S ∧ ScanOf S n ∧
          F64MemOnly m (m.upd sp blk') sp
    | _ =>
      ∃ l' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
          True ∧ F64MemOnly m (m.upd sp blk') sp := by
  intro span
  let rest0 : Stmt := .seq f64ScanMinusStmt
    (.seq f64ScanEmptyStmt f64ScanIntTailStmt)
  have hspanEq : List.take (e - o) (List.drop o pblk) = span := rfl
  cases hp : parseNumber span with
  | none =>
    dsimp only
    let P : Locals → Mem → Prop := fun _ mF =>
      ∃ blk', mF = m.upd sp blk' ∧ F64MemOnly m mF sp
    have hRest : ∀ (blkI : Block), F64ScratchAt blkI f64InitialSc →
        ∃ (l' : Locals) (mF : Mem),
          ExS Gen.prog ⟨lc.upd 3 (.ptr pb o), m.upd sp blkI, false⟩ rest0
            (.ret (some (.int IntTy.i32 0))) ⟨l', mF, false⟩ ∧ P l' mF := by
      intro blkI hAtI
      have hmP0 : (m.upd sp blkI) pb = some pblk := by
        simp [Mem.upd, Ne.symm hspne, hmP]
      have hmS0 : (m.upd sp blkI) sp = some blkI := by simp [Mem.upd]
      have h3 : (lc.upd 3 (.ptr pb o)) 3 = some (.ptr pb o) := by simp
      have h1' : (lc.upd 3 (.ptr pb o)) 1 = some (.ptr pb e) := by simpa using h1
      have h2' : (lc.upd 3 (.ptr pb o)) 2 = some (.ptr sp 0) := by simpa using h2
      have hR := f64_scan_rest_exs (lc := lc.upd 3 (.ptr pb o)) (m := m.upd sp blkI)
        (pb := pb) (sp := sp) (o := o) (e := e) (S := f64InitialSc)
        (pblk := pblk) (blk := blkI) h1' h2' h3 hmP0 hmS0 hspne ho he hAtI
        f64_initialSc_init (by simpa using hspan)
      dsimp only at hR
      have hpRaw : parseNumber (List.take (e - o) (List.drop o pblk)) = none := by
        rw [hspanEq]; exact hp
      rw [hpRaw] at hR
      dsimp only at hR
      obtain ⟨l', blk', hEx, hmem⟩ := hR
      have hmemEq : (m.upd sp blkI).upd sp blk' = m.upd sp blk' :=
        Mem.upd_upd_same m sp blkI blk'
      rw [hmemEq] at hEx
      exact ⟨l', m.upd sp blk', by simpa [rest0] using hEx,
        blk', rfl, F64MemOnly_upd m sp blk'⟩
    obtain ⟨l', mF, hBody, blk', hmF, hmem⟩ :=
      f64_scan_init_rest_exs (lc := lc) (m := m) (pb := pb) (sp := sp) (o := o)
          (e := e) (pblk := pblk) (sblk := sblk) h0 h1 h2 hmP hmS hspne hlen
        rest0 (.ret (some (.int IntTy.i32 0))) P hRest
    subst hmF
    have hBody' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
        (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ := by
      simpa [f64_scan_body_eq, f64ScanScanBody, rest0, f64ScanIntTailStmt] using hBody
    exact ⟨l', blk', hBody', trivial, hmem⟩
  | some nr =>
    obtain ⟨n, r⟩ := nr
    cases r with
    | cons rb rs =>
      dsimp only
      let P : Locals → Mem → Prop := fun _ mF =>
        ∃ blk', mF = m.upd sp blk' ∧ F64MemOnly m mF sp
      have hRest : ∀ (blkI : Block), F64ScratchAt blkI f64InitialSc →
          ∃ (l' : Locals) (mF : Mem),
            ExS Gen.prog ⟨lc.upd 3 (.ptr pb o), m.upd sp blkI, false⟩ rest0
              (.ret (some (.int IntTy.i32 0))) ⟨l', mF, false⟩ ∧ P l' mF := by
        intro blkI hAtI
        have hmP0 : (m.upd sp blkI) pb = some pblk := by
          simp [Mem.upd, Ne.symm hspne, hmP]
        have hmS0 : (m.upd sp blkI) sp = some blkI := by simp [Mem.upd]
        have h3 : (lc.upd 3 (.ptr pb o)) 3 = some (.ptr pb o) := by simp
        have h1' : (lc.upd 3 (.ptr pb o)) 1 = some (.ptr pb e) := by simpa using h1
        have h2' : (lc.upd 3 (.ptr pb o)) 2 = some (.ptr sp 0) := by simpa using h2
        have hR := f64_scan_rest_exs (lc := lc.upd 3 (.ptr pb o)) (m := m.upd sp blkI)
          (pb := pb) (sp := sp) (o := o) (e := e) (S := f64InitialSc)
          (pblk := pblk) (blk := blkI) h1' h2' h3 hmP0 hmS0 hspne ho he hAtI
          f64_initialSc_init (by simpa using hspan)
        dsimp only at hR
        have hpRaw : parseNumber (List.take (e - o) (List.drop o pblk)) =
            some (n, rb :: rs) := by
          rw [hspanEq]; exact hp
        rw [hpRaw] at hR
        dsimp only at hR
        obtain ⟨l', blk', hEx, hmem⟩ := hR
        have hmemEq : (m.upd sp blkI).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp blkI blk'
        rw [hmemEq] at hEx
        exact ⟨l', m.upd sp blk', by simpa [rest0] using hEx,
          blk', rfl, F64MemOnly_upd m sp blk'⟩
      obtain ⟨l', mF, hBody, blk', hmF, hmem⟩ :=
        f64_scan_init_rest_exs (lc := lc) (m := m) (pb := pb) (sp := sp) (o := o)
          (e := e) (pblk := pblk) (sblk := sblk) h0 h1 h2 hmP hmS hspne hlen
          rest0 (.ret (some (.int IntTy.i32 0))) P hRest
      subst hmF
      have hBody' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ := by
        simpa [f64_scan_body_eq, f64ScanScanBody, rest0, f64ScanIntTailStmt] using hBody
      exact ⟨l', blk', hBody', trivial, hmem⟩
    | nil =>
      dsimp only
      let P : Locals → Mem → Prop := fun _ mF =>
        ∃ blk' S, mF = m.upd sp blk' ∧ F64ScratchAt blk' S ∧ ScanOf S n ∧
          F64MemOnly m mF sp
      have hRest : ∀ (blkI : Block), F64ScratchAt blkI f64InitialSc →
          ∃ (l' : Locals) (mF : Mem),
            ExS Gen.prog ⟨lc.upd 3 (.ptr pb o), m.upd sp blkI, false⟩ rest0
              (.ret (some (.int IntTy.i32 1))) ⟨l', mF, false⟩ ∧ P l' mF := by
        intro blkI hAtI
        have hmP0 : (m.upd sp blkI) pb = some pblk := by
          simp [Mem.upd, Ne.symm hspne, hmP]
        have hmS0 : (m.upd sp blkI) sp = some blkI := by simp [Mem.upd]
        have h3 : (lc.upd 3 (.ptr pb o)) 3 = some (.ptr pb o) := by simp
        have h1' : (lc.upd 3 (.ptr pb o)) 1 = some (.ptr pb e) := by simpa using h1
        have h2' : (lc.upd 3 (.ptr pb o)) 2 = some (.ptr sp 0) := by simpa using h2
        have hR := f64_scan_rest_exs (lc := lc.upd 3 (.ptr pb o)) (m := m.upd sp blkI)
          (pb := pb) (sp := sp) (o := o) (e := e) (S := f64InitialSc)
          (pblk := pblk) (blk := blkI) h1' h2' h3 hmP0 hmS0 hspne ho he hAtI
          f64_initialSc_init (by simpa using hspan)
        dsimp only at hR
        have hpRaw : parseNumber (List.take (e - o) (List.drop o pblk)) =
            some (n, []) := by
          rw [hspanEq]; exact hp
        rw [hpRaw] at hR
        dsimp only at hR
        obtain ⟨l', blk', S', hEx, hAt', hScan, hmem⟩ := hR
        have hmemEq : (m.upd sp blkI).upd sp blk' = m.upd sp blk' :=
          Mem.upd_upd_same m sp blkI blk'
        rw [hmemEq] at hEx
        exact ⟨l', m.upd sp blk', by simpa [rest0] using hEx,
          blk', S', rfl, hAt', hScan, F64MemOnly_upd m sp blk'⟩
      obtain ⟨l', mF, hBody, blk', S, hmF, hAt', hScan, hmem⟩ :=
        f64_scan_init_rest_exs (lc := lc) (m := m) (pb := pb) (sp := sp) (o := o)
          (e := e) (pblk := pblk) (sblk := sblk) h0 h1 h2 hmP hmS hspne hlen
          rest0 (.ret (some (.int IntTy.i32 1))) P hRest
      subst hmF
      have hBody' : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ := by
        simpa [f64_scan_body_eq, f64ScanScanBody, rest0, f64ScanIntTailStmt] using hBody
      exact ⟨l', blk', S, hBody', trivial, hAt', hScan, hmem⟩


abbrev f64_scan_correct := f64_scan_correct_core


def D_r : Stmt := (.seq (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 3056))) (.seq (.set 1 (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩) (.load (.int ⟨64, true⟩) (.field (.var 0) 3040)) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.load (.int ⟨64, true⟩) (.field (.var 0) 3048)))) (.seq (.ite (.bin .eq (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3))))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))) .skip) (.seq (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))))))))))
def D_ra : Stmt := (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 3056)))
def D_rb : Stmt := (.seq (.set 1 (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩) (.load (.int ⟨64, true⟩) (.field (.var 0) 3040)) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.load (.int ⟨64, true⟩) (.field (.var 0) 3048)))) (.seq (.ite (.bin .eq (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3))))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))) .skip) (.seq (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))))))))))
def D_rba : Stmt := (.set 1 (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩) (.load (.int ⟨64, true⟩) (.field (.var 0) 3040)) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.load (.int ⟨64, true⟩) (.field (.var 0) 3048))))
def D_rbb : Stmt := (.seq (.ite (.bin .eq (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3))))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))) .skip) (.seq (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))))))))
def D_rbba : Stmt := (.ite (.bin .eq (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3))))))) .skip)
def D_rbbat : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3)))))))
def D_rbbata : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))) .skip)
def D_rbbatat : Stmt := (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1000)) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))))
def D_rbbatb : Stmt := (.ret (some (.cond (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.cast ⟨32, true⟩ (.var 3)) (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3))))))
def D_rbbb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))) .skip) (.seq (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))))))))
def D_rbbba : Stmt := (.ite (.bin .gt (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))) .skip)
def D_rbbbat : Stmt := (.seq (.set 2 (.cast ⟨64, false⟩ (.var 1))) (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))))))
def D_rbbbata : Stmt := (.set 2 (.cast ⟨64, false⟩ (.var 1)))
def D_rbbbatb : Stmt := (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))))
def D_rbbbatba : Stmt := (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))) .skip)
def D_rbbbatbat : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))))))))
def D_rbbbatbata : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip)
def D_rbbbatbatat : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1000))))
def D_rbbbatbatb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))))
def D_rbbbatbatba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip)
def D_rbbbatbatbat : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1000))))
def D_rbbbatbatbb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))))))
def D_rbbbatbatbba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip)
def D_rbbbatbatbbat : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1000))))
def D_rbbbatbatbbb : Stmt := (.ret (some (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))))
def D_rbbbatbb : Stmt := (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))))
def D_rbbbatbba : Stmt := (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))) .skip)
def D_rbbbatbbat : Stmt := (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))))
def D_rbbbatbbata : Stmt := (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2)))
def D_rbbbatbbatb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))
def D_rbbbatbbatba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip)
def D_rbbbatbbatbat : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))
def D_rbbbatbbatbb : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))
def D_rbbbatbbb : Stmt := (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))
def D_rbbbatbbba : Stmt := (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3)))
def D_rbbbatbbbb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))
def D_rbbbatbbbba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip)
def D_rbbbatbbbbat : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1000))))
def D_rbbbatbbbbb : Stmt := (.ret (some (.cast ⟨32, true⟩ (.var 4))))
def D_rbbbb : Stmt := (.seq (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))) (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))))))
def D_rbbbba : Stmt := (.set 2 (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1))))
def D_rbbbbb : Stmt := (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))))))
def D_rbbbbba : Stmt := (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 3036)) (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))) .skip)
def D_rbbbbbat : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5)))))))))
def D_rbbbbbata : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip)
def D_rbbbbbatat : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))
def D_rbbbbbatb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))))
def D_rbbbbbatba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip)
def D_rbbbbbatbat : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))
def D_rbbbbbatbb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5)))))))
def D_rbbbbbatbba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 2) (.bin .sub (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip)
def D_rbbbbbatbbat : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))
def D_rbbbbbatbbb : Stmt := (.seq (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5))))))
def D_rbbbbbatbbba : Stmt := (.set 5 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))))
def D_rbbbbbatbbbb : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5)))))
def D_rbbbbbb : Stmt := (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))))
def D_rbbbbbba : Stmt := (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))) .skip)
def D_rbbbbbbat : Stmt := (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4))))))
def D_rbbbbbbata : Stmt := (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2)))
def D_rbbbbbbatb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip) (.ret (some (.cast ⟨32, true⟩ (.var 4)))))
def D_rbbbbbbatba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.const (.int ⟨32, true⟩ 1000)))) .skip)
def D_rbbbbbbatbat : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1000))))
def D_rbbbbbbatbb : Stmt := (.ret (some (.cast ⟨32, true⟩ (.var 4))))
def D_rbbbbbbb : Stmt := (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))))
def D_rbbbbbbba : Stmt := (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3)))
def D_rbbbbbbbb : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip) (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4))))))
def D_rbbbbbbbba : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000))))) .skip)
def D_rbbbbbbbbat : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))))
def D_rbbbbbbbbb : Stmt := (.ret (some (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))))
theorem gen_dec_exp_body_eq_D_r : Gen.tg3json__f64_dec_exp.body = D_r := by rfl



theorem evLoadScratch0I32 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) f.off))
      (.int IntTy.i32 (F64Sc.get S f)) := by
  have hbound : f.off + 4 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 0 sp 0 blk h0 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.i32 4 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem evLoadScratch0I64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i64) (.field (.var 0) f.off))
      (.int IntTy.i64 (F64Sc.get S f)) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 0 sp 0 blk h0 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.i64 8 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem evLoadScratch0U64 {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    {f : F64Field} (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (h : F64ScratchAt blk S) (hf : f.width = 8) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) f.off))
      (.int IntTy.u64 (F64Sc.get S f)) := by
  have hbound : f.off + 8 ≤ blk.length := by
    have := (h.hfields f).1; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) f.off) (.ptr sp f.off) := by
    have := evFieldPtr lc m false 0 sp 0 blk h0 hm f.off (by omega)
    simpa using this
  exact EvE.load haddr (loadIntAt m sp f.off blk IntTy.u64 8 (F64Sc.get S f) rfl hm
    hbound (by simpa [hf] using h.hwf.2 f)
    (by simpa [hf] using (h.hfields f).2))

theorem d64_toInt_i64_lt (v : Nat) (hv : v < 9223372036854775808) :
    IntTy.i64.toInt v = (v : Int) := by
  simp [IntTy.toInt, IntTy.i64, IntTy.modulus]; omega

theorem d64_i64_wrap_nonneg (v : Nat) (hv : v < 9223372036854775808) :
    IntTy.i64.wrap (v : Int) = v := by
  unfold IntTy.wrap
  simp only [IntTy.i64, IntTy.modulus]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide]
  change ((v : Int) % (18446744073709551616 : Int)).toNat = v
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem d64_inRange_i64 (z : Int) (h1 : -9223372036854775808 ≤ z)
    (h2 : z < 9223372036854775808) : IntTy.i64.inRange z = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i64 IntTy.width
  simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor <;> omega

theorem d64_i64_toInt_wrap (z : Int)
    (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    IntTy.toInt IntTy.i64 (IntTy.i64.wrap z) = z := by
  unfold IntTy.toInt IntTy.wrap
  simp only [IntTy.modulus, IntTy.i64, show 64 - 1 = 63 from rfl]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide,
      show (2 : Nat) ^ 63 = 9223372036854775808 by decide]
  simp only [true_and]
  let B : Int := 18446744073709551616
  change (if (z % B).toNat ≥ 9223372036854775808 then
      ((z % B).toNat : Int) - B else ((z % B).toNat : Int)) = z
  by_cases hz : 0 ≤ z
  · have hzltB : z < B := by change z < (18446744073709551616 : Int); omega
    have hem : z % B = z := Int.emod_eq_of_lt hz hzltB
    rw [hem]
    have hzto := Int.toNat_of_nonneg hz
    have hnot : ¬ z.toNat ≥ 9223372036854775808 := by omega
    simp only [hnot, if_false]
    exact hzto
  · have hzneg : z < 0 := by omega
    have hsub : (z - (z + B)) % B = 0 := by
      have hd : (z - (z + B)) = -B := by omega
      rw [hd]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by decide⟩
    have hem : z % B = (z + B) % B :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
    have hpos2 : 0 ≤ z + B := by omega
    have hlt2 : z + B < B := by omega
    rw [hem, Int.emod_eq_of_lt hpos2 (by omega)]
    have hto : ((z + B).toNat : Int) = z + B := Int.toNat_of_nonneg hpos2
    have hgenat : (z + B).toNat ≥ 9223372036854775808 := by omega
    simp only [hgenat, if_true]
    rw [hto]
    omega

theorem d64_i64_wrap_lt (z : Int) : IntTy.i64.wrap z < 18446744073709551616 := by
  unfold IntTy.wrap
  simp only [IntTy.i64, IntTy.modulus]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 by decide]
  have hnonneg : 0 ≤ z % (18446744073709551616 : Int) :=
    Int.emod_nonneg z (by decide)
  exact (Int.toNat_lt (n := 18446744073709551616)
    (z := z % (18446744073709551616 : Int)) hnonneg).mpr
    (Int.emod_lt_of_pos z (by decide))

theorem d64_evalBin_sub_i64 {ra rb : Nat} {za zb : Int}
    (ha : IntTy.i64.toInt ra = za) (hb : IntTy.i64.toInt rb = zb)
    (hr1 : -9223372036854775808 ≤ za - zb)
    (hr2 : za - zb < 9223372036854775808) :
    evalBin .sub (some IntTy.i64) (.int IntTy.i64 ra) (.int IntTy.i64 rb)
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))) := by
  have hrange : IntTy.i64.inRange (za - zb) = true := d64_inRange_i64 _ hr1 hr2
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [ha, hb]
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  change (arith IntTy.i64 (za - zb) = .ok (.int IntTy.i64 (IntTy.i64.wrap (za - zb))))
  unfold arith
  simp only [show IntTy.i64.signed = true from rfl, if_true]
  rw [if_pos hrange]

theorem d64_evalUn_neg_i64_wrap {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808)
    (hn : -9223372036854775808 ≤ -z ∧ -z < 9223372036854775808) :
    evalUn .neg IntTy.i64 (.int IntTy.i64 (IntTy.i64.wrap z))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (-z))) := by
  have ht := d64_i64_toInt_wrap z hz.1 hz.2
  have hr := d64_inRange_i64 (-z) hn.1 hn.2
  simp only [evalUn, intOf, if_true, Res.bind_eq, Res.bind_ok, arith, ht, hr,
    show IntTy.i64.signed = true from rfl, if_true]

theorem d64_evalBin_eq_i64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .eq (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.i64.toInt a = IntTy.i64.toInt c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem d64_evalBin_gt_i64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .gt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.i64.toInt a > IntTy.i64.toInt c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem d64_evalBin_lt_i64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.i64.toInt a < IntTy.i64.toInt c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem d64_evalCastU64I64Wrap (z : Int)
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalCast IntTy.u64 (.int IntTy.i64 (IntTy.i64.wrap z))
      = .ok (.int IntTy.u64 (IntTy.i64.wrap z)) := by
  have ht := d64_i64_toInt_wrap z hz.1 hz.2
  have hw := d64_i64_wrap_lt z
  simp only [evalCast, show IntTy.i64.signed = true from rfl, if_true, ht]
  unfold IntTy.wrap IntTy.u64 IntTy.i64 IntTy.modulus
  simp only [IntTy.width]

theorem d64_evalCastI64U64 (v : Nat) (hv : v < 18446744073709551616) :
    evalCast IntTy.i64 (.int IntTy.u64 v) = .ok (.int IntTy.i64 v) := by
  simp [evalCast, IntTy.i64, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem d64_evalCastI32U64Small (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.u64 v) = .ok (.int IntTy.i32 v) := by
  have hv32 : v < 4294967296 := by omega
  simp [evalCast, IntTy.i32, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hv32]

theorem d64_evalUnNegI32Small (v : Nat) (hv : v < 2147483648) :
    evalUn .neg IntTy.i32 (.int IntTy.i32 v)
      = .ok (.int IntTy.i32 (IntTy.i32.wrap (-(v : Int)))) := by
  have h1 : IntTy.i32.toInt v = (v : Int) := toInt_i32_lit v hv
  have hir : IntTy.i32.inRange (-(v : Int)) = true := by
    unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.i32 IntTy.width
    simp only [Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor <;> omega
  simp only [evalUn, arith, intOf, h1, hir, if_true, Res.bind_eq, Res.bind_ok]
  simp [IntTy.i32]





theorem d64_i32_wrap_nonneg (v : Nat) (hv : v < 4294967296) :
    IntTy.i32.wrap (v : Int) = v := by
  unfold IntTy.wrap
  simp only [IntTy.i32, IntTy.modulus]
  rw [show (2 : Nat) ^ 32 = 4294967296 by decide]
  change ((v : Int) % (4294967296 : Int)).toNat = v
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem d64_evalUnNegI64Wrap {z : Int}
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808)
    (hnz : -9223372036854775808 ≤ -z ∧ -z < 9223372036854775808) :
    evalUn .neg IntTy.i64 (.int IntTy.i64 (IntTy.i64.wrap z))
      = .ok (.int IntTy.i64 (IntTy.i64.wrap (-z))) := by
  have ht := d64_i64_toInt_wrap z hz.1 hz.2
  have hir : IntTy.i64.inRange (-z) = true := d64_inRange_i64 (-z) hnz.1 hnz.2
  simp only [evalUn, arith, intOf, show IntTy.i64.signed = true from rfl,
    show IntTy.i64 = IntTy.i64 from rfl, if_true, ht, hir, Res.bind_eq, Res.bind_ok]

theorem d64_evalCastI32I64Small (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i64 v) = .ok (.int IntTy.i32 v) := by
  have hti : IntTy.i64.toInt v = (v : Int) := d64_toInt_i64_lt v (by omega)
  have hw : IntTy.i32.wrap (v : Int) = v := d64_i32_wrap_nonneg v (by omega)
  simp only [evalCast, show IntTy.i64.signed = true from rfl, if_true, hti]
  rw [hw]

theorem d64_evESGtTrue {lc m sp blk S}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hES : S.expSign = 1) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32)
        (.load (.int IntTy.i32) (.field (.var 0) 3036))
        (.const (.int IntTy.i32 0))) (boolVal true) := by
  have hESlt : S.expSign < 4294967296 := by
    have := hAt.hwf.2 F64Field.expSign
    simpa [F64Field.width_expSign, F64Sc.get] using this
  have hld := evLoadScratch0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expSign) h0 hm hAt (by decide)
  have hcmp := EvE.bin hld (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (.int IntTy.i32 0))
    (evalBin_gt_i32_toInt S.expSign 0 hESlt (by decide))
  rw [hES] at hcmp
  have hEq : decide (IntTy.i32.toInt 0 < IntTy.i32.toInt 1) = true := by decide
  rw [hEq] at hcmp
  simpa [IntTy.i32] using hcmp

theorem d64_evESGtFalse {lc m sp blk S}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hES : S.expSign = 4294967295) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32)
        (.load (.int IntTy.i32) (.field (.var 0) 3036))
        (.const (.int IntTy.i32 0))) (boolVal false) := by
  have hESlt : S.expSign < 4294967296 := by
    have := hAt.hwf.2 F64Field.expSign
    simpa [F64Field.width_expSign, F64Sc.get] using this
  have hld := evLoadScratch0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expSign) h0 hm hAt (by decide)
  have hcmp := EvE.bin hld (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (.int IntTy.i32 0))
    (evalBin_gt_i32_toInt S.expSign 0 hESlt (by decide))
  rw [hES] at hcmp
  have hEq : decide (IntTy.i32.toInt 0 < IntTy.i32.toInt 4294967295) = false := by decide
  rw [hEq] at hcmp
  simpa [IntTy.i32] using hcmp

theorem d64_evESLtTrue {lc m sp blk S}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hES : S.expSign = 4294967295) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .lt (some IntTy.i32)
        (.load (.int IntTy.i32) (.field (.var 0) 3036))
        (.const (.int IntTy.i32 0))) (boolVal true) := by
  have hESlt : S.expSign < 4294967296 := by
    have := hAt.hwf.2 F64Field.expSign
    simpa [F64Field.width_expSign, F64Sc.get] using this
  have hld := evLoadScratch0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expSign) h0 hm hAt (by decide)
  have hcmp := EvE.bin hld (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (.int IntTy.i32 0))
    (evalBin_lt_i32_toInt S.expSign 0 hESlt (by decide))
  rw [hES] at hcmp
  have hEq : decide (IntTy.i32.toInt 4294967295 < IntTy.i32.toInt 0) = true := by decide
  rw [hEq] at hcmp
  simpa [IntTy.i32] using hcmp

theorem d64_evESLtFalse {lc m sp blk S}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk) (hAt : F64ScratchAt blk S)
    (hES : S.expSign = 1) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .lt (some IntTy.i32)
        (.load (.int IntTy.i32) (.field (.var 0) 3036))
        (.const (.int IntTy.i32 0))) (boolVal false) := by
  have hESlt : S.expSign < 4294967296 := by
    have := hAt.hwf.2 F64Field.expSign
    simpa [F64Field.width_expSign, F64Sc.get] using this
  have hld := evLoadScratch0I32 (lc := lc) (m := m) (sp := sp) (blk := blk)
    (S := S) (f := .expSign) h0 hm hAt (by decide)
  have hcmp := EvE.bin hld (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (.int IntTy.i32 0))
    (evalBin_lt_i32_toInt S.expSign 0 hESlt (by decide))
  rw [hES] at hcmp
  have hEq : decide (IntTy.i32.toInt 1 < IntTy.i32.toInt 0) = false := by decide
  rw [hEq] at hcmp
  simpa [IntTy.i32] using hcmp

theorem d64_evConstU64_1000 {lc : Locals} {m : Mem} :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.int IntTy.u64 1000) :=
  EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int ⟨32, true⟩ 1000))
    (evalCast_u64_i32_small 1000 (by decide))

theorem d64_evConstI64_0 {lc : Locals} {m : Mem} :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))) (.int IntTy.i64 0) :=
  EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int ⟨32, true⟩ 0))
    (evalCast_i64_i32_lit 0 (by decide))

theorem d64_evConstRet1000 {lc : Locals} {m : Mem} :
    EvE Gen.prog ⟨lc, m, false⟩ (.const (.int ⟨32, true⟩ 1000)) (.int IntTy.i32 1000) :=
  EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int ⟨32, true⟩ 1000)

theorem d64_evConstRetNeg1000 {lc : Locals} {m : Mem} :
    EvE Gen.prog ⟨lc, m, false⟩
      (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))
      (.int IntTy.i32 (IntTy.i32.wrap (-1000))) :=
  EvE.un (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int ⟨32, true⟩ 1000))
    (d64_evalUnNegI32Small 1000 (by decide))

theorem f64_dec_exp_correct
    {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S)
    (hsign : S.expSign = 1 ∨ S.expSign = 4294967295)
    (hcnt : 1 ≤ S.intCount)
    (hcntMax : S.intCount ≤ 9223372036854775807)
    (hlz : S.leadZeros ≤ 9223372036854775807) :
    ∃ l', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_dec_exp.body
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
      ⟨l', m, false⟩ := by
  have hEMlt : S.expMag < 18446744073709551616 := by
    have := hAt.hwf.2 F64Field.expMag
    simpa [F64Field.width_expMag, F64Sc.get] using this
  have hESlt : S.expSign < 4294967296 := by
    have := hAt.hwf.2 F64Field.expSign
    simpa [F64Field.width_expSign, F64Sc.get] using this
  have hIClt : S.intCount < 18446744073709551616 := by
    have := hAt.hwf.2 F64Field.intCount
    simpa [F64Field.width_intCount, F64Sc.get] using this
  have hLZlt : S.leadZeros < 18446744073709551616 := by
    have := hAt.hwf.2 F64Field.leadZeros
    simpa [F64Field.width_leadZeros, F64Sc.get] using this
  let z : Int := (S.intCount : Int) - 1 - (S.leadZeros : Int)
  let R : Nat := IntTy.i64.wrap z
  have hzdef : z = (S.intCount : Int) - 1 - (S.leadZeros : Int) := rfl
  have hzrlo : -9223372036854775808 ≤ z := by omega
  have hzrhi : z < 9223372036854775808 := by omega
  have hRlt : R < 18446744073709551616 := d64_i64_wrap_lt z
  have hRto : IntTy.i64.toInt R = z := d64_i64_toInt_wrap z hzrlo hzrhi
  let lc1 := lc.upd 3 (.int IntTy.u64 S.expMag)
  have hLoad3 : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨64, false⟩) (.field (.var 0) 3056)) (.int IntTy.u64 S.expMag) := by
    have h := evLoadScratch0U64 (lc := lc) (m := m) (sp := sp) (blk := blk)
      (S := S) (f := .expMag) h0 hm hAt (by decide)
    simpa [F64Sc.get, IntTy.u64] using h
  have hSet3 : ExS Gen.prog ⟨lc, m, false⟩ D_ra .normal ⟨lc1, m, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 3) hLoad3
    exact h
  have h01 : lc1 0 = some (.ptr sp 0) := by simpa [lc1] using h0
  let R1 : Nat := IntTy.i64.wrap ((S.intCount : Int) - 1)
  have hR1range : -9223372036854775808 ≤ (S.intCount : Int) - 1 ∧
      (S.intCount : Int) - 1 < 9223372036854775808 := by omega
  have hLoadIC : EvE Gen.prog ⟨lc1, m, false⟩
      (.load (.int ⟨64, true⟩) (.field (.var 0) 3040)) (.int IntTy.i64 S.intCount) := by
    have h := evLoadScratch0I64 (lc := lc1) (m := m) (sp := sp) (blk := blk)
      (S := S) (f := .intCount) h01 hm hAt (by decide)
    simpa [F64Sc.get, IntTy.i64] using h
  have hCast1 : EvE Gen.prog ⟨lc1, m, false⟩
      (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1))) (.int IntTy.i64 1) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := ⟨lc1, m, false⟩) (.int ⟨32, true⟩ 1))
      (evalCast_i64_i32_lit 1 (by decide))
  have hICto : IntTy.i64.toInt S.intCount = (S.intCount : Int) :=
    d64_toInt_i64_lt S.intCount (by omega)
  have hSub1 : EvE Gen.prog ⟨lc1, m, false⟩
      (.bin .sub (some ⟨64, true⟩)
        (.load (.int ⟨64, true⟩) (.field (.var 0) 3040))
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.int IntTy.i64 R1) := by
    have h := EvE.bin hLoadIC hCast1
      (d64_evalBin_sub_i64 (ra := S.intCount) (rb := 1) (za := (S.intCount : Int)) (zb := 1)
        hICto (by simp [IntTy.toInt, IntTy.i64, IntTy.modulus])
        (by omega) (by omega))
    simpa [R1, IntTy.i64] using h
  have hLoadLZ : EvE Gen.prog ⟨lc1, m, false⟩
      (.load (.int ⟨64, true⟩) (.field (.var 0) 3048)) (.int IntTy.i64 S.leadZeros) := by
    have h := evLoadScratch0I64 (lc := lc1) (m := m) (sp := sp) (blk := blk)
      (S := S) (f := .leadZeros) h01 hm hAt (by decide)
    simpa [F64Sc.get, IntTy.i64] using h
  have hR1to : IntTy.i64.toInt R1 = (S.intCount : Int) - 1 :=
    d64_i64_toInt_wrap ((S.intCount : Int) - 1) hR1range.1 hR1range.2
  have hLZto : IntTy.i64.toInt S.leadZeros = (S.leadZeros : Int) :=
    d64_toInt_i64_lt S.leadZeros (by omega)
  have hSub2 : EvE Gen.prog ⟨lc1, m, false⟩
      (.bin .sub (some ⟨64, true⟩)
        (.bin .sub (some ⟨64, true⟩)
          (.load (.int ⟨64, true⟩) (.field (.var 0) 3040))
          (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1))))
        (.load (.int ⟨64, true⟩) (.field (.var 0) 3048))) (.int IntTy.i64 R) := by
    have h := EvE.bin hSub1 hLoadLZ
      (d64_evalBin_sub_i64 (ra := R1) (rb := S.leadZeros)
        (za := (S.intCount : Int) - 1) (zb := (S.leadZeros : Int))
        hR1to hLZto (by omega) (by omega))
    simpa [R, z, IntTy.i64, hzdef] using h
  let lc2 := lc1.upd 1 (.int IntTy.i64 R)
  have hSet1 : ExS Gen.prog ⟨lc1, m, false⟩ D_rba .normal ⟨lc2, m, false⟩ := by
    have h := ExS.set (p := Gen.prog) (s := ⟨lc1, m, false⟩) (i := 1) hSub2
    exact h
  have h02 : lc2 0 = some (.ptr sp 0) := by simpa [lc2] using h01
  have h12 : lc2 1 = some (.int IntTy.i64 R) := by simp [lc2]
  have h32 : lc2 3 = some (.int IntTy.u64 S.expMag) := by simp [lc2, lc1]
  have hRest : ∃ l', ExS Gen.prog ⟨lc2, m, false⟩ D_rbb
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
      ⟨l', m, false⟩ := by
    change ∃ l', ExS Gen.prog ⟨lc2, m, false⟩ (.seq D_rbba D_rbbb)
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
      ⟨l', m, false⟩
    by_cases hz0 : z = 0
    · -- var1 == 0
      have hEqEv := EvE.bin (p := Gen.prog) (s := ⟨lc2, m, false⟩)
        (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
        (d64_evConstI64_0 (lc := lc2) (m := m))
        (d64_evalBin_eq_i64 R 0 hRlt (by decide))
      have hti0 : IntTy.i64.toInt 0 = 0 := by decide
      have hEqT : EvE Gen.prog ⟨lc2, m, false⟩
          (.bin .eq (some ⟨64, true⟩) (.var 1)
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
        have hb : decide (IntTy.i64.toInt R = IntTy.i64.toInt 0) = true := by
          rw [hRto, hti0, hz0]; decide
        have h := hEqEv
        rw [hb] at h
        simpa [IntTy.i64] using h
      have hRaw0 : f64DecExpRaw S = if S.expSign = 4294967295 then
          -(S.expMag : Int) else (S.expMag : Int) := by
        unfold f64DecExpRaw
        have hzr : (S.intCount : Int) - 1 - (S.leadZeros : Int) = z := rfl
        rw [hzr, hz0]
        simp
      have hVar3 : EvE Gen.prog ⟨lc2, m, false⟩ (.var 3) (.int IntTy.u64 S.expMag) :=
        EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) h32
      have hCond3 := EvE.bin (p := Gen.prog) (s := ⟨lc2, m, false⟩) hVar3
        (d64_evConstU64_1000 (lc := lc2) (m := m))
        (evalBin_gt_u64 S.expMag 1000 hEMlt (by decide))
      by_cases hEMgt : S.expMag > 1000
      · -- var3 > 1000
        have hCond3T : EvE Gen.prog ⟨lc2, m, false⟩
            (.bin .gt (some ⟨64, false⟩) (.var 3)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
          have hb : decide (S.expMag > 1000) = true := decide_eq_true hEMgt
          simpa [IntTy.u64, hb] using hCond3
        rcases hsign with hES1 | hESneg
        · -- expSign positive
          have hCondES := d64_evESGtTrue (lc := lc2) (m := m) (sp := sp) (blk := blk)
            (S := S) h02 hm hAt hES1
          have hRetEv := EvE.cond (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := .const (.int ⟨32, true⟩ 1000))
            (b := .un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))
            (vc := boolVal true) (bc := true)
            (by
              simpa only [Ty.int, IntTy.i32] using hCondES)
            (truthy_boolVal true) (d64_evConstRet1000 (lc := lc2) (m := m))
          have hRetA : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbatat
              (.ret (some (.int IntTy.i32 1000))) ⟨lc2, m, false⟩ := by
            have h := ExS.ret (p := Gen.prog) (s := ⟨lc2, m, false⟩) hRetEv
            exact h
          have hIte3 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbata
              (.ret (some (.int IntTy.i32 1000))) ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
              (a := D_rbbatat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.u64] using hCond3T) (truthy_boolVal true) hRetA
            exact h
          have hBranch : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbat
              (.ret (some (.int IntTy.i32 1000))) ⟨lc2, m, false⟩ := by
            have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (a := D_rbbata) (b := D_rbbatb) hIte3
            exact h
          have hIte0 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbba
              (.ret (some (.int IntTy.i32 1000))) ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .eq (some ⟨64, true⟩) (.var 1)
                (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
              (a := D_rbbat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.i64] using hEqT) (truthy_boolVal true) hBranch
            exact h
          have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := D_rbba) (b := D_rbbb) hIte0
          refine ⟨lc2, ?_⟩
          have hdec : f64DecExp S = 1000 := by
            have hgtI : (1000 : Int) < (S.expMag : Int) := by omega
            simp [f64DecExp, hRaw0, hES1, hgtI]
          have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
            rw [hdec]; decide
          rw [hwrap]
          exact hWhole
        · -- expSign negative
          have hCondES := d64_evESGtFalse (lc := lc2) (m := m) (sp := sp) (blk := blk)
            (S := S) h02 hm hAt hESneg
          have hRetEv := EvE.cond (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := .const (.int ⟨32, true⟩ 1000))
            (b := .un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1000)))
            (vc := boolVal false) (bc := false)
            (by simpa [IntTy.i32] using hCondES)
            (truthy_boolVal false) (d64_evConstRetNeg1000 (lc := lc2) (m := m))
          have hRetA : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbatat
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000))))) ⟨lc2, m, false⟩ := by
            have h := ExS.ret (p := Gen.prog) (s := ⟨lc2, m, false⟩) hRetEv
            exact h
          have hIte3 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbata
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000))))) ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
              (a := D_rbbatat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.u64] using hCond3T) (truthy_boolVal true) hRetA
            exact h
          have hBranch : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbat
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000))))) ⟨lc2, m, false⟩ := by
            have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (a := D_rbbata) (b := D_rbbatb) hIte3
            exact h
          have hIte0 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbba
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000))))) ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .eq (some ⟨64, true⟩) (.var 1)
                (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
              (a := D_rbbat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.i64] using hEqT) (truthy_boolVal true) hBranch
            exact h
          have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := D_rbba) (b := D_rbbb) hIte0
          refine ⟨lc2, ?_⟩
          have hdec : f64DecExp S = -1000 := by
            have hltI : -(S.expMag : Int) < -1000 := by omega
            simp [f64DecExp, hRaw0, hESneg, hltI]
          have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
            rw [hdec]
          rw [hwrap]
          exact hWhole
      · -- var3 <= 1000
        have hCond3F : EvE Gen.prog ⟨lc2, m, false⟩
            (.bin .gt (some ⟨64, false⟩) (.var 3)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
          have hb : decide (S.expMag > 1000) = false := decide_eq_false hEMgt
          simpa [IntTy.u64, hb] using hCond3
        have hSkip3 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbata .normal ⟨lc2, m, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (c := .bin .gt (some ⟨64, false⟩) (.var 3)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
            (a := D_rbbatat) (b := .skip) (vc := boolVal false) (bc := false)
            (by simpa [IntTy.u64] using hCond3F) (truthy_boolVal false)
            (ExS.skip (p := Gen.prog) (s := ⟨lc2, m, false⟩))
          exact h
        have hCastVar3 : EvE Gen.prog ⟨lc2, m, false⟩
            (.cast ⟨32, true⟩ (.var 3)) (.int IntTy.i32 S.expMag) :=
          EvE.cast hVar3 (d64_evalCastI32U64Small S.expMag (by omega))
        rcases hsign with hES1 | hESneg
        · -- expSign positive
          have hCondES := d64_evESGtTrue (lc := lc2) (m := m) (sp := sp) (blk := blk)
            (S := S) h02 hm hAt hES1
          have hRetEv := EvE.cond (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := .cast ⟨32, true⟩ (.var 3))
            (b := .un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3)))
            (vc := boolVal true) (bc := true)
            (by simpa [IntTy.i32] using hCondES)
            (truthy_boolVal true) hCastVar3
          have hRetB : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbatb
              (.ret (some (.int IntTy.i32 S.expMag))) ⟨lc2, m, false⟩ := by
            have h := ExS.ret (p := Gen.prog) (s := ⟨lc2, m, false⟩) hRetEv
            exact h
          have hBranch : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbat
              (.ret (some (.int IntTy.i32 S.expMag))) ⟨lc2, m, false⟩ := by
            have h := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkip3 hRetB
            exact h
          have hIte0 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbba
              (.ret (some (.int IntTy.i32 S.expMag))) ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .eq (some ⟨64, true⟩) (.var 1)
                (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
              (a := D_rbbat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.i64] using hEqT) (truthy_boolVal true) hBranch
            exact h
          have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := D_rbba) (b := D_rbbb) hIte0
          refine ⟨lc2, ?_⟩
          have hdec : f64DecExp S = (S.expMag : Int) := by
            have h1 : ¬ ((1000 : Int) < (S.expMag : Int)) := by omega
            have h2 : ¬ ((S.expMag : Int) < -1000) := by omega
            simp [f64DecExp, hRaw0, hES1, h1, h2]
          have hwrap : IntTy.i32.wrap (f64DecExp S) = S.expMag := by
            rw [hdec]
            exact d64_i32_wrap_nonneg S.expMag (by omega)
          rw [hwrap]
          exact hWhole
        · -- expSign negative
          have hCondES := d64_evESGtFalse (lc := lc2) (m := m) (sp := sp) (blk := blk)
            (S := S) h02 hm hAt hESneg
          have hNegCast := EvE.un (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := .cast ⟨32, true⟩ (.var 3)) hCastVar3
            (d64_evalUnNegI32Small S.expMag (by omega))
          have hRetEv := EvE.cond (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := .cast ⟨32, true⟩ (.var 3))
            (b := .un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 3)))
            (vc := boolVal false) (bc := false)
            (by simpa [IntTy.i32] using hCondES)
            (truthy_boolVal false) hNegCast
          have hRetB : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbatb
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(S.expMag : Int))))))
              ⟨lc2, m, false⟩ := by
            have h := ExS.ret (p := Gen.prog) (s := ⟨lc2, m, false⟩) hRetEv
            exact h
          have hBranch : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbat
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(S.expMag : Int))))))
              ⟨lc2, m, false⟩ := by
            have h := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkip3 hRetB
            exact h
          have hIte0 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbba
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(S.expMag : Int))))))
              ⟨lc2, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (c := .bin .eq (some ⟨64, true⟩) (.var 1)
                (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
              (a := D_rbbat) (b := .skip) (vc := boolVal true) (bc := true)
              (by simpa [IntTy.i64] using hEqT) (truthy_boolVal true) hBranch
            exact h
          have hWhole := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (a := D_rbba) (b := D_rbbb) hIte0
          refine ⟨lc2, ?_⟩
          have hdec : f64DecExp S = -(S.expMag : Int) := by
            have h1 : ¬ ((1000 : Int) < -(S.expMag : Int)) := by omega
            have h2 : ¬ ((1000 : Int) < (S.expMag : Int)) := by omega
            simp [f64DecExp, hRaw0, hESneg, h1, h2]
          rw [hdec]
          exact hWhole
    · -- var1 != 0
      have hEqEv := EvE.bin (p := Gen.prog) (s := ⟨lc2, m, false⟩)
        (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
        (d64_evConstI64_0 (lc := lc2) (m := m))
        (d64_evalBin_eq_i64 R 0 hRlt (by decide))
      have hti0 : IntTy.i64.toInt 0 = 0 := by decide
      have hEqF : EvE Gen.prog ⟨lc2, m, false⟩
          (.bin .eq (some ⟨64, true⟩) (.var 1)
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal false) := by
        have hb : decide (IntTy.i64.toInt R = IntTy.i64.toInt 0) = false := by
          rw [hRto, hti0]; simp [hz0]
        have h := hEqEv
        rw [hb] at h
        simpa [IntTy.i64] using h
      have hSkip0 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbba .normal ⟨lc2, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
          (c := .bin .eq (some ⟨64, true⟩) (.var 1)
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
          (a := D_rbbat) (b := .skip) (vc := boolVal false) (bc := false)
          (by simpa [IntTy.i64] using hEqF) (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc2, m, false⟩))
        exact h
      by_cases hzpos : 0 < z
      · -- var1 > 0
        have hGtEv := EvE.bin (p := Gen.prog) (s := ⟨lc2, m, false⟩)
          (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
          (d64_evConstI64_0 (lc := lc2) (m := m))
          (d64_evalBin_gt_i64 R 0 hRlt (by decide))
        have hGtT : EvE Gen.prog ⟨lc2, m, false⟩
            (.bin .gt (some ⟨64, true⟩) (.var 1)
              (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
          have hb : decide (IntTy.i64.toInt R > IntTy.i64.toInt 0) = true := by
            rw [hRto, hti0]; simp [hzpos]
          have h := hGtEv
          rw [hb] at h
          simpa [IntTy.i64] using h
        let A : Nat := z.toNat
        have hzA : (A : Int) = z := Int.toNat_of_nonneg (by omega)
        have hAlt64 : A < 18446744073709551616 := by omega
        have hRwrapA : IntTy.i64.wrap z = A := by
          rw [← hzA]
          exact d64_i64_wrap_nonneg A (by omega)
        have hCastVar1 : EvE Gen.prog ⟨lc2, m, false⟩
            (.cast ⟨64, false⟩ (.var 1)) (.int IntTy.u64 A) := by
          have h := EvE.cast (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
            (d64_evalCastU64I64Wrap z ⟨hzrlo, hzrhi⟩)
          simpa [hRwrapA, IntTy.u64] using h
        let lc3 := lc2.upd 2 (.int IntTy.u64 A)
        have hSet2 : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbbata .normal
            ⟨lc3, m, false⟩ := by
          have h := ExS.set (p := Gen.prog) (s := ⟨lc2, m, false⟩) (i := 2) hCastVar1
          exact h
        have h03 : lc3 0 = some (.ptr sp 0) := by simpa [lc3] using h02
        have h13 : lc3 1 = some (.int IntTy.i64 R) := by simpa [lc3] using h12
        have h23 : lc3 2 = some (.int IntTy.u64 A) := by simp [lc3]
        have h33 : lc3 3 = some (.int IntTy.u64 S.expMag) := by simpa [lc3] using h32
        have hzr : (S.intCount : Int) - 1 - (S.leadZeros : Int) = z := rfl
        have hRawPos : f64DecExpRaw S =
            (A : Int) + (if S.expSign = 4294967295 then -(S.expMag : Int)
              else (S.expMag : Int)) := by
          unfold f64DecExpRaw
          rw [hzr, hzA]
        rcases hsign with hES1 | hESneg
        · -- expSign positive: raw = A + EM
          have hRawES : f64DecExpRaw S = (A : Int) + (S.expMag : Int) := by
            rw [hRawPos, hES1]; simp
          have hVar2 : EvE Gen.prog ⟨lc3, m, false⟩ (.var 2) (.int IntTy.u64 A) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3, m, false⟩) h23
          have hVar3 : EvE Gen.prog ⟨lc3, m, false⟩ (.var 3) (.int IntTy.u64 S.expMag) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3, m, false⟩) h33
          have hCondAEv := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar2
            (d64_evConstU64_1000 (lc := lc3) (m := m))
            (evalBin_gt_u64 A 1000 hAlt64 (by decide))
          have hCondES := d64_evESGtTrue (lc := lc3) (m := m) (sp := sp) (blk := blk)
            (S := S) h03 hm hAt hES1
          have hCondES' : EvE Gen.prog ⟨lc3, m, false⟩
              (.bin .gt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
            simpa [IntTy.i32] using hCondES
          have wrapBat : ∀ (v : Nat),
              ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbat
                (.ret (some (.int IntTy.i32 v))) ⟨lc3, m, false⟩ →
              ExS Gen.prog ⟨lc2, m, false⟩ D_rbb
                (.ret (some (.int IntTy.i32 v))) ⟨lc3, m, false⟩ := by
            intro v hbat
            have hIteExp : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatba
                (.ret (some (.int IntTy.i32 v))) ⟨lc3, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (c := .bin .gt (some ⟨32, true⟩)
                  (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                  (.const (.int ⟨32, true⟩ 0)))
                (a := D_rbbbatbat) (b := .skip) (vc := boolVal true) (bc := true)
                hCondES' (truthy_boolVal true) hbat
              exact h
            have hBatb := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
              (a := D_rbbbatba) (b := D_rbbbatbb) hIteExp
            have hBat := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSet2 hBatb
            have hIteGt : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbba
                (.ret (some (.int IntTy.i32 v))) ⟨lc3, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
                (c := .bin .gt (some ⟨64, true⟩) (.var 1)
                  (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
                (a := D_rbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                (by simpa [IntTy.i64] using hGtT) (truthy_boolVal true) hBat
              exact h
            have hBbb := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (a := D_rbbba) (b := D_rbbbb) hIteGt
            exact ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkip0 hBbb
          by_cases hAM : A > 1000
          · -- var2 > 1000
            have hCondAT : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .gt (some ⟨64, false⟩) (.var 2)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
              have hb : decide (A > 1000) = true := decide_eq_true hAM
              simpa [IntTy.u64, hb] using hCondAEv
            have hRetLeaf : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatat
                (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
              have h := ExS.ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (d64_evConstRet1000 (lc := lc3) (m := m))
              exact h
            have hIteA : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbata
                (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                (a := D_rbbbatbatat) (b := .skip) (vc := boolVal true) (bc := true)
                hCondAT (truthy_boolVal true) hRetLeaf
              exact h
            have hBat : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbat
                (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
              have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (a := D_rbbbatbata) (b := D_rbbbatbatb) hIteA
              exact h
            have hWhole := wrapBat 1000 hBat
            refine ⟨lc3, ?_⟩
            have hraw : f64DecExpRaw S = (A : Int) + (S.expMag : Int) := hRawES
            have hdec : f64DecExp S = 1000 := by
              have hgt : f64DecExpRaw S > 1000 := by rw [hraw]; omega
              simp [f64DecExp, hgt]
            have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
              rw [hdec]; exact d64_i32_wrap_nonneg 1000 (by decide)
            rw [hwrap]
            exact hWhole
          · -- var2 <= 1000
            have hCondAF : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .gt (some ⟨64, false⟩) (.var 2)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
              have hb : decide (A > 1000) = false := by simp [hAM]
              simpa [IntTy.u64, hb] using hCondAEv
            have hSkipA : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbata .normal ⟨lc3, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                (a := D_rbbbatbatat) (b := .skip) (vc := boolVal false) (bc := false)
                hCondAF (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := ⟨lc3, m, false⟩))
              exact h
            have hCondEEv := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar3
              (d64_evConstU64_1000 (lc := lc3) (m := m))
              (evalBin_gt_u64 S.expMag 1000 hEMlt (by decide))
            by_cases hEMgt : S.expMag > 1000
            · -- var3 > 1000
              have hCondET : EvE Gen.prog ⟨lc3, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 3)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (S.expMag > 1000) = true := decide_eq_true hEMgt
                simpa [IntTy.u64, hb] using hCondEEv
              have hRetLeaf : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbat
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (d64_evConstRet1000 (lc := lc3) (m := m))
                exact h
              have hIteB : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatba
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbatbat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCondET (truthy_boolVal true) hRetLeaf
                exact h
              have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (a := D_rbbbatbatba) (b := D_rbbbatbatbb) hIteB
                exact h
              have hBat : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbat
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipA hBatb
              have hWhole := wrapBat 1000 hBat
              refine ⟨lc3, ?_⟩
              have hdec : f64DecExp S = 1000 := by
                have hgt : f64DecExpRaw S > 1000 := by rw [hRawES]; omega
                simp [f64DecExp, hgt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
                rw [hdec]; exact d64_i32_wrap_nonneg 1000 (by decide)
              rw [hwrap]; exact hWhole
            · -- var3 <= 1000
              have hCondEF : EvE Gen.prog ⟨lc3, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 3)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (S.expMag > 1000) = false := by simp [hEMgt]
                simpa [IntTy.u64, hb] using hCondEEv
              have hSkipB : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatba .normal ⟨lc3, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbatbat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCondEF (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := ⟨lc3, m, false⟩))
                exact h
              have hleEM : S.expMag ≤ 1000 := by omega
              have hRhsEv : EvE Gen.prog ⟨lc3, m, false⟩
                  (.bin .sub (some ⟨64, false⟩)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))
                  (.int IntTy.u64 (1000 - S.expMag)) := by
                have hsub := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (d64_evConstU64_1000 (lc := lc3) (m := m)) hVar3
                  (evalBin_sub_u64 1000 S.expMag (by decide) hEMlt)
                simpa [hleEM, IntTy.u64] using hsub
              have hCondOverEv := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar2 hRhsEv
                (evalBin_gt_u64 A (1000 - S.expMag) hAlt64 (by omega))
              by_cases hOver : A > 1000 - S.expMag
              · -- overflow after addition
                have hCondOT : EvE Gen.prog ⟨lc3, m, false⟩
                    (.bin .gt (some ⟨64, false⟩) (.var 2)
                      (.bin .sub (some ⟨64, false⟩)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                    (boolVal true) := by
                  have hb : decide (A > 1000 - S.expMag) = true := decide_eq_true hOver
                  simpa [IntTy.u64, hb] using hCondOverEv
                have hRetLeaf : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbbat
                    (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                  have h := ExS.ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                    (d64_evConstRet1000 (lc := lc3) (m := m))
                  exact h
                have hIteC : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbba
                    (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                  have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                    (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                      (.bin .sub (some ⟨64, false⟩)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                    (a := D_rbbbatbatbbat) (b := .skip) (vc := boolVal true) (bc := true)
                    hCondOT (truthy_boolVal true) hRetLeaf
                  exact h
                have hSeqC : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbb
                    (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ := by
                  have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                    (a := D_rbbbatbatbba) (b := D_rbbbatbatbbb) hIteC
                  exact h
                have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatb
                    (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ :=
                  ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipB hSeqC
                have hBat : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbat
                    (.ret (some (.int IntTy.i32 1000))) ⟨lc3, m, false⟩ :=
                  ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipA hBatb
                have hWhole := wrapBat 1000 hBat
                refine ⟨lc3, ?_⟩
                have hdec : f64DecExp S = 1000 := by
                  have hgt : f64DecExpRaw S > 1000 := by rw [hRawES]; omega
                  simp [f64DecExp, hgt]
                have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
                  rw [hdec]; exact d64_i32_wrap_nonneg 1000 (by decide)
                rw [hwrap]; exact hWhole
              · -- exact result A + EM
                have hCondOF : EvE Gen.prog ⟨lc3, m, false⟩
                    (.bin .gt (some ⟨64, false⟩) (.var 2)
                      (.bin .sub (some ⟨64, false⟩)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                    (boolVal false) := by
                  have hb : decide (A > 1000 - S.expMag) = false := by simp [hOver]
                  simpa [IntTy.u64, hb] using hCondOverEv
                have hSkipC : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbba .normal ⟨lc3, m, false⟩ := by
                  have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                    (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                      (.bin .sub (some ⟨64, false⟩)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                    (a := D_rbbbatbatbbat) (b := .skip) (vc := boolVal false) (bc := false)
                    hCondOF (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := ⟨lc3, m, false⟩))
                  exact h
                have hSumLe : A + S.expMag ≤ 1000 := by omega
                have hAddEv : EvE Gen.prog ⟨lc3, m, false⟩
                    (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))
                    (.int IntTy.u64 (A + S.expMag)) := by
                  have h := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar2 hVar3
                    (evalBin_add_u64' A S.expMag hAlt64 hEMlt)
                  have hlt : A + S.expMag < 18446744073709551616 := by omega
                  simpa [IntTy.u64, Nat.mod_eq_of_lt hlt] using h
                have hCastAdd : EvE Gen.prog ⟨lc3, m, false⟩
                    (.cast ⟨32, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))
                    (.int IntTy.i32 (A + S.expMag)) :=
                  EvE.cast hAddEv (d64_evalCastI32U64Small (A + S.expMag) (by omega))
                have hRetLeaf : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbbb
                    (.ret (some (.int IntTy.i32 (A + S.expMag)))) ⟨lc3, m, false⟩ := by
                  have h := ExS.ret (p := Gen.prog) (s := ⟨lc3, m, false⟩) hCastAdd
                  exact h
                have hSeqC : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatbb
                    (.ret (some (.int IntTy.i32 (A + S.expMag)))) ⟨lc3, m, false⟩ :=
                  ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipC hRetLeaf
                have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbatb
                    (.ret (some (.int IntTy.i32 (A + S.expMag)))) ⟨lc3, m, false⟩ :=
                  ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipB hSeqC
                have hBat : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbat
                    (.ret (some (.int IntTy.i32 (A + S.expMag)))) ⟨lc3, m, false⟩ :=
                  ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipA hBatb
                have hWhole := wrapBat (A + S.expMag) hBat
                refine ⟨lc3, ?_⟩
                have hdec : f64DecExp S = ((A + S.expMag : Nat) : Int) := by
                  unfold f64DecExp
                  rw [hRawES]
                  have hle : ¬ ((A : Int) + (S.expMag : Int)) > 1000 := by omega
                  have hge : ¬ ((A : Int) + (S.expMag : Int)) < -1000 := by omega
                  simp [hle, hge]
                have hwrap : IntTy.i32.wrap (f64DecExp S) = A + S.expMag := by
                  rw [hdec]
                  exact d64_i32_wrap_nonneg (A + S.expMag) (by omega)
                rw [hwrap]; exact hWhole

        · -- expSign negative: raw = A - EM
          have hRawES : f64DecExpRaw S = (A : Int) - (S.expMag : Int) := by
            rw [hRawPos, hESneg]; simp; omega
          have hVar2 : EvE Gen.prog ⟨lc3, m, false⟩ (.var 2) (.int IntTy.u64 A) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3, m, false⟩) h23
          have hVar3 : EvE Gen.prog ⟨lc3, m, false⟩ (.var 3) (.int IntTy.u64 S.expMag) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3, m, false⟩) h33
          have hCondES := d64_evESGtFalse (lc := lc3) (m := m) (sp := sp) (blk := blk)
            (S := S) h03 hm hAt hESneg
          have hCondES' : EvE Gen.prog ⟨lc3, m, false⟩
              (.bin .gt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
            simpa [IntTy.i32] using hCondES
          have hSkipExp : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatba .normal
              ⟨lc3, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
              (c := .bin .gt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0)))
              (a := D_rbbbatbat) (b := .skip) (vc := boolVal false) (bc := false)
              hCondES' (truthy_boolVal false)
              (ExS.skip (p := Gen.prog) (s := ⟨lc3, m, false⟩))
            exact h
          have wrapBat2 : ∀ {lX : Locals} {v : Nat},
              ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatb
                (.ret (some (.int IntTy.i32 v))) ⟨lX, m, false⟩ →
              ExS Gen.prog ⟨lc2, m, false⟩ D_rbb
                (.ret (some (.int IntTy.i32 v))) ⟨lX, m, false⟩ := by
            intro lX v hbatb
            have hBat := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSet2 hbatb
            have hIteGt : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbba
                (.ret (some (.int IntTy.i32 v))) ⟨lX, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
                (c := .bin .gt (some ⟨64, true⟩) (.var 1)
                  (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
                (a := D_rbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                (by simpa [IntTy.i64] using hGtT) (truthy_boolVal true) hBat
              exact h
            have hBbb := ExS.seq_ret (p := Gen.prog) (s := ⟨lc2, m, false⟩)
              (a := D_rbbba) (b := D_rbbbb) hIteGt
            exact ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkip0 hBbb
          have hCondGEv := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar3 hVar2
            (evalBin_ge_u64 S.expMag A hEMlt hAlt64)
          by_cases hge : S.expMag ≥ A
          · -- var3 >= var2, result -(EM - A)
            have hCondGT : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (boolVal true) := by
              have hb : decide (S.expMag ≥ A) = true := decide_eq_true hge
              simpa [IntTy.u64, hb] using hCondGEv
            let B : Nat := S.expMag - A
            have hBcast : (B : Int) = (S.expMag : Int) - (A : Int) := by
              dsimp only [B]; omega
            have hBlt64 : B < 18446744073709551616 := by omega
            have hSubEv : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))
                (.int IntTy.u64 B) := by
              have h := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar3 hVar2
                (evalBin_sub_u64 S.expMag A hEMlt hAlt64)
              have hle : A ≤ S.expMag := hge
              simpa [B, hle, IntTy.u64] using h
            let lc4 := lc3.upd 4 (.int IntTy.u64 B)
            have hSet4 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbata .normal
                ⟨lc4, m, false⟩ := by
              have h := ExS.set (p := Gen.prog) (s := ⟨lc3, m, false⟩) (i := 4) hSubEv
              exact h
            have h44 : lc4 4 = some (.int IntTy.u64 B) := by simp [lc4]
            have hVar4 : EvE Gen.prog ⟨lc4, m, false⟩ (.var 4) (.int IntTy.u64 B) :=
              EvE.var (p := Gen.prog) (s := ⟨lc4, m, false⟩) h44
            have hCond4Ev := EvE.bin (p := Gen.prog) (s := ⟨lc4, m, false⟩) hVar4
              (d64_evConstU64_1000 (lc := lc4) (m := m))
              (evalBin_gt_u64 B 1000 hBlt64 (by decide))
            by_cases hBgt : B > 1000
            · -- EM - A > 1000
              have hCond4T : EvE Gen.prog ⟨lc4, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (B > 1000) = true := decide_eq_true hBgt
                simpa [IntTy.u64, hb] using hCond4Ev
              have hRetLeaf : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatbat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (d64_evConstRetNeg1000 (lc := lc4) (m := m))
                exact h
              have hIte4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatba
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbbatbat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCond4T (truthy_boolVal true) hRetLeaf
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (a := D_rbbbatbbatba) (b := D_rbbbatbbatbb) hIte4
                exact h
              have hBody4 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSet4 hSeq4
              have hIteGe : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbba
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                  (a := D_rbbbatbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  (by simpa [IntTy.u64] using hCondGT) (truthy_boolVal true) hBody4
                exact h
              have hBB2 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (a := D_rbbbatbba) (b := D_rbbbatbbb) hIteGe
                exact h
              have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipExp hBB2
              have hWhole := wrapBat2 hBatb
              refine ⟨lc4, ?_⟩
              have hrawNeg : f64DecExpRaw S = -(B : Int) := by
                rw [hRawES, hBcast]; omega
              have hdec : f64DecExp S = -1000 := by
                have hlt : f64DecExpRaw S < -1000 := by rw [hrawNeg]; omega
                have hnot : ¬ f64DecExpRaw S > 1000 := by omega
                simp [f64DecExp, hnot, hlt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
                rw [hdec]
              rw [hwrap]; exact hWhole
            · -- EM - A <= 1000
              have hBle : B ≤ 1000 := by omega
              have hCond4F : EvE Gen.prog ⟨lc4, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (B > 1000) = false := by simp [hBgt]
                simpa [IntTy.u64, hb] using hCond4Ev
              have hSkip4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatba .normal
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbbatbat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCond4F (truthy_boolVal false)
                  (ExS.skip (p := Gen.prog) (s := ⟨lc4, m, false⟩))
                exact h
              have hCast4 : EvE Gen.prog ⟨lc4, m, false⟩
                  (.cast ⟨32, true⟩ (.var 4)) (.int IntTy.i32 B) :=
                EvE.cast hVar4 (d64_evalCastI32U64Small B (by omega))
              have hNeg4 : EvE Gen.prog ⟨lc4, m, false⟩
                  (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))
                  (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int)))) :=
                EvE.un hCast4 (d64_evalUnNegI32Small B (by omega))
              have hRetLeaf : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4, m, false⟩) hNeg4
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbatbbatb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc4, m, false⟩) hSkip4 hRetLeaf
              have hBody4 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSet4 hSeq4
              have hIteGe : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbba
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                  (a := D_rbbbatbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  (by simpa [IntTy.u64] using hCondGT) (truthy_boolVal true) hBody4
                exact h
              have hBB2 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                  (a := D_rbbbatbba) (b := D_rbbbatbbb) hIteGe
                exact h
              have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B : Int))))))
                  ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipExp hBB2
              have hWhole := wrapBat2 hBatb
              refine ⟨lc4, ?_⟩
              have hrawNeg : f64DecExpRaw S = -(B : Int) := by
                rw [hRawES, hBcast]; omega
              have hdec : f64DecExp S = -(B : Int) := by
                have hle : ¬ (f64DecExpRaw S > 1000) := by rw [hrawNeg]; omega
                have hge : ¬ (f64DecExpRaw S < -1000) := by rw [hrawNeg]; omega
                unfold f64DecExp
                rw [hrawNeg]
                simp [show ¬ (-(B : Int)) > 1000 from by omega,
                  show ¬ (-(B : Int)) < -1000 from by omega]
              rw [hdec]; exact hWhole
          · -- var3 < var2, result A - EM
            have hCondGF : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (boolVal false) := by
              have hb : decide (S.expMag ≥ A) = false := by simp [hge]
              simpa [IntTy.u64, hb] using hCondGEv
            have hSkipGe : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbba .normal
                ⟨lc3, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc3, m, false⟩)
                (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                (a := D_rbbbatbbat) (b := .skip) (vc := boolVal false) (bc := false)
                hCondGF (truthy_boolVal false)
                (ExS.skip (p := Gen.prog) (s := ⟨lc3, m, false⟩))
              exact h
            let B2 : Nat := A - S.expMag
            have hAEM : S.expMag ≤ A := by omega
            have hB2cast : (B2 : Int) = (A : Int) - (S.expMag : Int) := by
              dsimp only [B2]; omega
            have hB2lt : B2 < 18446744073709551616 := by omega
            have hSub2Ev : EvE Gen.prog ⟨lc3, m, false⟩
                (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))
                (.int IntTy.u64 B2) := by
              have h := EvE.bin (p := Gen.prog) (s := ⟨lc3, m, false⟩) hVar2 hVar3
                (evalBin_sub_u64 A S.expMag hAlt64 hEMlt)
              simpa [B2, hAEM, IntTy.u64] using h
            let lc4b := lc3.upd 4 (.int IntTy.u64 B2)
            have hSet4b : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbba .normal
                ⟨lc4b, m, false⟩ := by
              have h := ExS.set (p := Gen.prog) (s := ⟨lc3, m, false⟩) (i := 4) hSub2Ev
              exact h
            have h44b : lc4b 4 = some (.int IntTy.u64 B2) := by simp [lc4b]
            have hVar4b : EvE Gen.prog ⟨lc4b, m, false⟩ (.var 4) (.int IntTy.u64 B2) :=
              EvE.var (p := Gen.prog) (s := ⟨lc4b, m, false⟩) h44b
            have hCond4bEv := EvE.bin (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hVar4b
              (d64_evConstU64_1000 (lc := lc4b) (m := m))
              (evalBin_gt_u64 B2 1000 hB2lt (by decide))
            by_cases hB2gt : B2 > 1000
            · -- A - EM > 1000
              have hCond4T : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (B2 > 1000) = true := decide_eq_true hB2gt
                simpa [IntTy.u64, hb] using hCond4bEv
              have hRetLeaf : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbbat
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (d64_evConstRet1000 (lc := lc4b) (m := m))
                exact h
              have hIte4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbba
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCond4T (truthy_boolVal true) hRetLeaf
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (a := D_rbbbatbbbba) (b := D_rbbbatbbbbb) hIte4
                exact h
              have hBody4 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSet4b hSeq4
              have hBB2 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipGe hBody4
              have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipExp hBB2
              have hWhole := wrapBat2 hBatb
              refine ⟨lc4b, ?_⟩
              have hraw : f64DecExpRaw S = (B2 : Int) := by
                rw [hRawES, hB2cast]
              have hdec : f64DecExp S = 1000 := by
                have hgt : f64DecExpRaw S > 1000 := by rw [hraw]; omega
                simp [f64DecExp, hgt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
                rw [hdec]; exact d64_i32_wrap_nonneg 1000 (by decide)
              rw [hwrap]; exact hWhole
            · -- A - EM <= 1000
              have hCond4F : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (B2 > 1000) = false := by simp [hB2gt]
                simpa [IntTy.u64, hb] using hCond4bEv
              have hSkip4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbba .normal
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbatbbbbat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCond4F (truthy_boolVal false)
                  (ExS.skip (p := Gen.prog) (s := ⟨lc4b, m, false⟩))
                exact h
              have hCast4b : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.cast ⟨32, true⟩ (.var 4)) (.int IntTy.i32 B2) :=
                EvE.cast hVar4b (d64_evalCastI32U64Small B2 (by omega))
              have hRetLeaf : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbbb
                  (.ret (some (.int IntTy.i32 B2))) ⟨lc4b, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hCast4b
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbatbbbb
                  (.ret (some (.int IntTy.i32 B2))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hSkip4 hRetLeaf
              have hBody4 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbbb
                  (.ret (some (.int IntTy.i32 B2))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSet4b hSeq4
              have hBB2 : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatbb
                  (.ret (some (.int IntTy.i32 B2))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipGe hBody4
              have hBatb : ExS Gen.prog ⟨lc3, m, false⟩ D_rbbbatb
                  (.ret (some (.int IntTy.i32 B2))) ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3, m, false⟩) hSkipExp hBB2
              have hWhole := wrapBat2 hBatb
              refine ⟨lc4b, ?_⟩
              have hraw : f64DecExpRaw S = (B2 : Int) := by
                rw [hRawES, hB2cast]
              have hdec : f64DecExp S = (B2 : Int) := by
                have hnotgt : ¬ f64DecExpRaw S > 1000 := by rw [hraw]; omega
                have hnotlt : ¬ f64DecExpRaw S < -1000 := by rw [hraw]; omega
                unfold f64DecExp
                rw [hraw]
                simp [show ¬ (B2 : Int) > 1000 from by omega,
                  show ¬ (B2 : Int) < -1000 from by omega]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = B2 := by
                rw [hdec]
                exact d64_i32_wrap_nonneg B2 (by omega)
              rw [hwrap]; exact hWhole


      · -- var1 < 0: raw = -A + signed EM
        have hzneg : z < 0 := by omega
        let A : Nat := (-z).toNat
        have hAcast : (A : Int) = -z := Int.toNat_of_nonneg (by omega)
        have hAneg : z = -(A : Int) := by omega
        have hAlt64 : A < 18446744073709551616 := by omega
        have hAlt63 : A < 9223372036854775808 := by omega
        have hGtEv := EvE.bin (p := Gen.prog) (s := ⟨lc2, m, false⟩)
          (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
          (d64_evConstI64_0 (lc := lc2) (m := m))
          (d64_evalBin_gt_i64 R 0 hRlt (by decide))
        have hGtF : EvE Gen.prog ⟨lc2, m, false⟩
            (.bin .gt (some ⟨64, true⟩) (.var 1)
              (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal false) := by
          have hb : decide (IntTy.i64.toInt R > IntTy.i64.toInt 0) = false := by
            apply decide_eq_false
            rw [hRto, hti0]; omega
          have h := hGtEv
          rw [hb] at h
          simpa [IntTy.i64] using h
        have hSkipGt : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbba .normal
            ⟨lc2, m, false⟩ := by
          have h := ExS.ite (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (c := .bin .gt (some ⟨64, true⟩) (.var 1)
              (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
            (a := D_rbbbat) (b := .skip) (vc := boolVal false) (bc := false)
            (by simpa [IntTy.i64] using hGtF) (truthy_boolVal false)
            (ExS.skip (p := Gen.prog) (s := ⟨lc2, m, false⟩))
          exact h
        have hNegVar1 : EvE Gen.prog ⟨lc2, m, false⟩
            (.un .neg ⟨64, true⟩ (.var 1)) (.int IntTy.i64 (IntTy.i64.wrap (-z))) := by
          have h := EvE.un (p := Gen.prog) (s := ⟨lc2, m, false⟩)
            (EvE.var (p := Gen.prog) (s := ⟨lc2, m, false⟩) (by simpa using h12))
            (d64_evalUnNegI64Wrap ⟨hzrlo, hzrhi⟩ ⟨by omega, by omega⟩)
          exact h
        have hAwrap : IntTy.i64.wrap (-z) = A := by
          rw [← hAcast]
          exact d64_i64_wrap_nonneg A hAlt63
        have hCastNeg : EvE Gen.prog ⟨lc2, m, false⟩
            (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 1)))
            (.int IntTy.u64 A) := by
          have h := EvE.cast (p := Gen.prog) (s := ⟨lc2, m, false⟩) hNegVar1
            (d64_evalCastU64I64Wrap (-z) ⟨by omega, by omega⟩)
          simpa [hAwrap, IntTy.u64] using h
        let lc3n := lc2.upd 2 (.int IntTy.u64 A)
        have hSet2Neg : ExS Gen.prog ⟨lc2, m, false⟩ D_rbbbba .normal
            ⟨lc3n, m, false⟩ := by
          have h := ExS.set (p := Gen.prog) (s := ⟨lc2, m, false⟩) (i := 2) hCastNeg
          exact h
        have h0n : lc3n 0 = some (.ptr sp 0) := by simpa [lc3n] using h02
        have h2n : lc3n 2 = some (.int IntTy.u64 A) := by simp [lc3n]
        have h3n : lc3n 3 = some (.int IntTy.u64 S.expMag) := by simpa [lc3n] using h32
        have hzr : (S.intCount : Int) - 1 - (S.leadZeros : Int) = z := rfl
        have hRawNeg : f64DecExpRaw S = -(A : Int) +
            (if S.expSign = 4294967295 then -(S.expMag : Int)
              else (S.expMag : Int)) := by
          unfold f64DecExpRaw
          rw [hzr, hAneg]
        have wrapNeg : ∀ {lX : Locals} {v : Nat},
            ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
              (.ret (some (.int IntTy.i32 v))) ⟨lX, m, false⟩ →
            ExS Gen.prog ⟨lc2, m, false⟩ D_rbb
              (.ret (some (.int IntTy.i32 v))) ⟨lX, m, false⟩ := by
          intro lX v hbbb
          have hBB := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSet2Neg hbbb
          have hBBB := ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkipGt hBB
          exact ExS.seq (p := Gen.prog) (s := ⟨lc2, m, false⟩) hSkip0 hBBB
        rcases hsign with hES1 | hESneg
        · -- expSign positive: raw = EM - A
          have hRawES : f64DecExpRaw S = (S.expMag : Int) - (A : Int) := by
            rw [hRawNeg, hES1]; simp; omega
          have hCondES := d64_evESLtFalse (lc := lc3n) (m := m) (sp := sp) (blk := blk)
            (S := S) h0n hm hAt hES1
          have hCondES' : EvE Gen.prog ⟨lc3n, m, false⟩
              (.bin .lt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
            simpa [IntTy.i32] using hCondES
          have hSkipLt : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbba .normal
              ⟨lc3n, m, false⟩ := by
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
              (c := .bin .lt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0)))
              (a := D_rbbbbbat) (b := .skip) (vc := boolVal false) (bc := false)
              hCondES' (truthy_boolVal false)
              (ExS.skip (p := Gen.prog) (s := ⟨lc3n, m, false⟩))
            exact h
          have hVar2 : EvE Gen.prog ⟨lc3n, m, false⟩ (.var 2) (.int IntTy.u64 A) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3n, m, false⟩) h2n
          have hVar3 : EvE Gen.prog ⟨lc3n, m, false⟩ (.var 3) (.int IntTy.u64 S.expMag) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3n, m, false⟩) h3n
          have hCondGEv := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar3 hVar2
            (evalBin_ge_u64 S.expMag A hEMlt hAlt64)
          by_cases hge : S.expMag ≥ A
          · -- EM >= A: result EM - A
            have hCondGT : EvE Gen.prog ⟨lc3n, m, false⟩
                (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (boolVal true) := by
              have hb : decide (S.expMag ≥ A) = true := decide_eq_true hge
              simpa [IntTy.u64, hb] using hCondGEv
            let B : Nat := S.expMag - A
            have hBcast : (B : Int) = (S.expMag : Int) - (A : Int) := by
              dsimp only [B]; omega
            have hBlt64 : B < 18446744073709551616 := by omega
            have hSubEv : EvE Gen.prog ⟨lc3n, m, false⟩
                (.bin .sub (some ⟨64, false⟩) (.var 3) (.var 2))
                (.int IntTy.u64 B) := by
              have h := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar3 hVar2
                (evalBin_sub_u64 S.expMag A hEMlt hAlt64)
              have hle : A ≤ S.expMag := hge
              simpa [B, hle, IntTy.u64] using h
            let lc4 := lc3n.upd 4 (.int IntTy.u64 B)
            have hSet4 : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbata .normal
                ⟨lc4, m, false⟩ := by
              have h := ExS.set (p := Gen.prog) (s := ⟨lc3n, m, false⟩) (i := 4) hSubEv
              exact h
            have h44 : lc4 4 = some (.int IntTy.u64 B) := by simp [lc4]
            have hVar4 : EvE Gen.prog ⟨lc4, m, false⟩ (.var 4) (.int IntTy.u64 B) :=
              EvE.var (p := Gen.prog) (s := ⟨lc4, m, false⟩) h44
            have hCond4Ev := EvE.bin (p := Gen.prog) (s := ⟨lc4, m, false⟩) hVar4
              (d64_evConstU64_1000 (lc := lc4) (m := m))
              (evalBin_gt_u64 B 1000 hBlt64 (by decide))
            by_cases hBgt : B > 1000
            · -- clamp to +1000
              have hCond4T : EvE Gen.prog ⟨lc4, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (B > 1000) = true := decide_eq_true hBgt
                simpa [IntTy.u64, hb] using hCond4Ev
              have hRetLeaf : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatbat
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (d64_evConstRet1000 (lc := lc4) (m := m))
                exact h
              have hIte4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatba
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbbatbat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCond4T (truthy_boolVal true) hRetLeaf
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (a := D_rbbbbbbatba) (b := D_rbbbbbbatbb) hIte4
                exact h
              have hBody : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbat
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSet4 hSeq4
              have hIteGe : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbba
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                  (a := D_rbbbbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  (by simpa [IntTy.u64] using hCondGT) (truthy_boolVal true) hBody
                exact h
              have hBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (a := D_rbbbbbba) (b := D_rbbbbbbb) hIteGe
                exact h
              have hBBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
                  (.ret (some (.int IntTy.i32 1000))) ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipLt hBB
              have hWhole := wrapNeg hBBB
              refine ⟨lc4, ?_⟩
              have hraw : f64DecExpRaw S = (B : Int) := by rw [hRawES, hBcast]
              have hdec : f64DecExp S = 1000 := by
                have hgt : f64DecExpRaw S > 1000 := by rw [hraw]; omega
                simp [f64DecExp, hgt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = 1000 := by
                rw [hdec]; exact d64_i32_wrap_nonneg 1000 (by decide)
              rw [hwrap]; exact hWhole
            · -- exact result EM - A
              have hBle : B ≤ 1000 := by omega
              have hCond4F : EvE Gen.prog ⟨lc4, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (B > 1000) = false := by simp [hBgt]
                simpa [IntTy.u64, hb] using hCond4Ev
              have hSkip4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatba .normal
                  ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbbatbat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCond4F (truthy_boolVal false)
                  (ExS.skip (p := Gen.prog) (s := ⟨lc4, m, false⟩))
                exact h
              have hCast4 : EvE Gen.prog ⟨lc4, m, false⟩
                  (.cast ⟨32, true⟩ (.var 4)) (.int IntTy.i32 B) :=
                EvE.cast hVar4 (d64_evalCastI32U64Small B (by omega))
              have hRetLeaf : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatbb
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4, m, false⟩) hCast4
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4, m, false⟩ D_rbbbbbbatb
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc4, m, false⟩) hSkip4 hRetLeaf
              have hBody : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbat
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSet4 hSeq4
              have hIteGe : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbba
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                  (a := D_rbbbbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  (by simpa [IntTy.u64] using hCondGT) (truthy_boolVal true) hBody
                exact h
              have hBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbb
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (a := D_rbbbbbba) (b := D_rbbbbbbb) hIteGe
                exact h
              have hBBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
                  (.ret (some (.int IntTy.i32 B))) ⟨lc4, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipLt hBB
              have hWhole := wrapNeg hBBB
              refine ⟨lc4, ?_⟩
              have hraw : f64DecExpRaw S = (B : Int) := by rw [hRawES, hBcast]
              have hdec : f64DecExp S = (B : Int) := by
                have hle : ¬ f64DecExpRaw S > 1000 := by rw [hraw]; omega
                have hge : ¬ f64DecExpRaw S < -1000 := by rw [hraw]; omega
                unfold f64DecExp
                rw [hraw]
                simp [show ¬ (B : Int) > 1000 from by omega,
                  show ¬ (B : Int) < -1000 from by omega]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = B := by
                rw [hdec]; exact d64_i32_wrap_nonneg B (by omega)
              rw [hwrap]; exact hWhole
          · -- EM < A: result -(A - EM)
            have hCondGF : EvE Gen.prog ⟨lc3n, m, false⟩
                (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 2)) (boolVal false) := by
              have hb : decide (S.expMag ≥ A) = false := by simp [hge]
              simpa [IntTy.u64, hb] using hCondGEv
            have hSkipGe : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbba .normal
                ⟨lc3n, m, false⟩ := by
              have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                (c := .bin .ge (some ⟨64, false⟩) (.var 3) (.var 2))
                (a := D_rbbbbbbat) (b := .skip) (vc := boolVal false) (bc := false)
                hCondGF (truthy_boolVal false)
                (ExS.skip (p := Gen.prog) (s := ⟨lc3n, m, false⟩))
              exact h
            let B2 : Nat := A - S.expMag
            have hAEM : S.expMag ≤ A := by omega
            have hB2cast : (B2 : Int) = (A : Int) - (S.expMag : Int) := by
              dsimp only [B2]; omega
            have hB2lt : B2 < 18446744073709551616 := by omega
            have hSubEv : EvE Gen.prog ⟨lc3n, m, false⟩
                (.bin .sub (some ⟨64, false⟩) (.var 2) (.var 3))
                (.int IntTy.u64 B2) := by
              have h := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar2 hVar3
                (evalBin_sub_u64 A S.expMag hAlt64 hEMlt)
              simpa [B2, hAEM, IntTy.u64] using h
            let lc4b := lc3n.upd 4 (.int IntTy.u64 B2)
            have hSet4b : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbba .normal
                ⟨lc4b, m, false⟩ := by
              have h := ExS.set (p := Gen.prog) (s := ⟨lc3n, m, false⟩) (i := 4) hSubEv
              exact h
            have h44b : lc4b 4 = some (.int IntTy.u64 B2) := by simp [lc4b]
            have hVar4b : EvE Gen.prog ⟨lc4b, m, false⟩ (.var 4) (.int IntTy.u64 B2) :=
              EvE.var (p := Gen.prog) (s := ⟨lc4b, m, false⟩) h44b
            have hCond4bEv := EvE.bin (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hVar4b
              (d64_evConstU64_1000 (lc := lc4b) (m := m))
              (evalBin_gt_u64 B2 1000 hB2lt (by decide))
            by_cases hB2gt : B2 > 1000
            · -- clamp to -1000
              have hCond4T : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (B2 > 1000) = true := decide_eq_true hB2gt
                simpa [IntTy.u64, hb] using hCond4bEv
              have hRetLeaf : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbbat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (d64_evConstRetNeg1000 (lc := lc4b) (m := m))
                exact h
              have hIte4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbba
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbbbbat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCond4T (truthy_boolVal true) hRetLeaf
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (a := D_rbbbbbbbba) (b := D_rbbbbbbbbb) hIte4
                exact h
              have hBody : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSet4b hSeq4
              have hBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipGe hBody
              have hBBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipLt hBB
              have hWhole := wrapNeg hBBB
              refine ⟨lc4b, ?_⟩
              have hraw : f64DecExpRaw S = -(B2 : Int) := by
                rw [hRawES, hB2cast]; omega
              have hdec : f64DecExp S = -1000 := by
                have hlt : f64DecExpRaw S < -1000 := by rw [hraw]; omega
                have hnot : ¬ f64DecExpRaw S > 1000 := by omega
                simp [f64DecExp, hnot, hlt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
                rw [hdec]
              rw [hwrap]; exact hWhole
            · -- exact result -(A - EM)
              have hCond4F : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (B2 > 1000) = false := by simp [hB2gt]
                simpa [IntTy.u64, hb] using hCond4bEv
              have hSkip4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbba .normal
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc4b, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 4)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbbbbat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCond4F (truthy_boolVal false)
                  (ExS.skip (p := Gen.prog) (s := ⟨lc4b, m, false⟩))
                exact h
              have hCast4b : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.cast ⟨32, true⟩ (.var 4)) (.int IntTy.i32 B2) :=
                EvE.cast hVar4b (d64_evalCastI32U64Small B2 (by omega))
              have hNeg4b : EvE Gen.prog ⟨lc4b, m, false⟩
                  (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 4)))
                  (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int)))) :=
                EvE.un hCast4b (d64_evalUnNegI32Small B2 (by omega))
              have hRetLeaf : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int))))))
                  ⟨lc4b, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hNeg4b
                exact h
              have hSeq4 : ExS Gen.prog ⟨lc4b, m, false⟩ D_rbbbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int))))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc4b, m, false⟩) hSkip4 hRetLeaf
              have hBody : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int))))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSet4b hSeq4
              have hBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int))))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipGe hBody
              have hBBB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-(B2 : Int))))))
                  ⟨lc4b, m, false⟩ :=
                ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipLt hBB
              have hWhole := wrapNeg hBBB
              refine ⟨lc4b, ?_⟩
              have hraw : f64DecExpRaw S = -(B2 : Int) := by
                rw [hRawES, hB2cast]; omega
              have hdec : f64DecExp S = -(B2 : Int) := by
                have hle : ¬ f64DecExpRaw S > 1000 := by rw [hraw]; omega
                have hge : ¬ f64DecExpRaw S < -1000 := by rw [hraw]; omega
                unfold f64DecExp
                rw [hraw]
                simp [show ¬ (-(B2 : Int)) > 1000 from by omega,
                  show ¬ (-(B2 : Int)) < -1000 from by omega]
              rw [hdec]; exact hWhole
        · -- expSign negative: raw = -(A + EM)
          have hRawES : f64DecExpRaw S = -((A + S.expMag : Nat) : Int) := by
            rw [hRawNeg, hESneg]
            simp
            omega
          have hVar2 : EvE Gen.prog ⟨lc3n, m, false⟩ (.var 2) (.int IntTy.u64 A) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3n, m, false⟩) h2n
          have hVar3 : EvE Gen.prog ⟨lc3n, m, false⟩ (.var 3) (.int IntTy.u64 S.expMag) :=
            EvE.var (p := Gen.prog) (s := ⟨lc3n, m, false⟩) h3n
          have hCondES := d64_evESLtTrue (lc := lc3n) (m := m) (sp := sp) (blk := blk)
            (S := S) h0n hm hAt hESneg
          have hCondES' : EvE Gen.prog ⟨lc3n, m, false⟩
              (.bin .lt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
            simpa [IntTy.i32] using hCondES
          have hCondAEv := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar2
            (d64_evConstU64_1000 (lc := lc3n) (m := m))
            (evalBin_gt_u64 A 1000 hAlt64 (by decide))
          have hBat : ∃ lX : Locals, ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbat
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
              ⟨lX, m, false⟩ := by
            by_cases hAgt : A > 1000
            · -- A > 1000: clamp to -1000
              have hCondAT : EvE Gen.prog ⟨lc3n, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 2)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                have hb : decide (A > 1000) = true := decide_eq_true hAgt
                simpa [IntTy.u64, hb] using hCondAEv
              have hRetLeaf : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc3n, m, false⟩ := by
                have h := ExS.ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (d64_evConstRetNeg1000 (lc := lc3n) (m := m))
                exact h
              have hIteA : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbata
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc3n, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbatat) (b := .skip) (vc := boolVal true) (bc := true)
                  hCondAT (truthy_boolVal true) hRetLeaf
                exact h
              have hSeq : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbat
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                  ⟨lc3n, m, false⟩ := by
                have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (a := D_rbbbbbata) (b := D_rbbbbbatb) hIteA
                exact h
              have hdec : f64DecExp S = -1000 := by
                have hlt : f64DecExpRaw S < -1000 := by rw [hRawES]; omega
                have hnot : ¬ f64DecExpRaw S > 1000 := by omega
                simp [f64DecExp, hnot, hlt]
              have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
                rw [hdec]
              rw [hwrap]
              exact ⟨lc3n, hSeq⟩
            · -- A <= 1000
              have hCondAF : EvE Gen.prog ⟨lc3n, m, false⟩
                  (.bin .gt (some ⟨64, false⟩) (.var 2)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                have hb : decide (A > 1000) = false := by simp [hAgt]
                simpa [IntTy.u64, hb] using hCondAEv
              have hSkipA : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbata .normal
                  ⟨lc3n, m, false⟩ := by
                have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                  (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                  (a := D_rbbbbbatat) (b := .skip) (vc := boolVal false) (bc := false)
                  hCondAF (truthy_boolVal false)
                  (ExS.skip (p := Gen.prog) (s := ⟨lc3n, m, false⟩))
                exact h
              have hCondEEv := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar3
                (d64_evConstU64_1000 (lc := lc3n) (m := m))
                (evalBin_gt_u64 S.expMag 1000 hEMlt (by decide))
              have hBatb : ∃ lX : Locals, ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatb
                  (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
                  ⟨lX, m, false⟩ := by
                by_cases hEMgt : S.expMag > 1000
                · -- EM > 1000: clamp
                  have hCondET : EvE Gen.prog ⟨lc3n, m, false⟩
                      (.bin .gt (some ⟨64, false⟩) (.var 3)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal true) := by
                    have hb : decide (S.expMag > 1000) = true := decide_eq_true hEMgt
                    simpa [IntTy.u64, hb] using hCondEEv
                  have hRetLeaf : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbat
                      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                      ⟨lc3n, m, false⟩ := by
                    have h := ExS.ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                      (d64_evConstRetNeg1000 (lc := lc3n) (m := m))
                    exact h
                  have hIteB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatba
                      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                      ⟨lc3n, m, false⟩ := by
                    have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                      (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                      (a := D_rbbbbbatbat) (b := .skip) (vc := boolVal true) (bc := true)
                      hCondET (truthy_boolVal true) hRetLeaf
                    exact h
                  have hSeqB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatb
                      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                      ⟨lc3n, m, false⟩ := by
                    have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                      (a := D_rbbbbbatba) (b := D_rbbbbbatbb) hIteB
                    exact h
                  have hdec : f64DecExp S = -1000 := by
                    have hlt : f64DecExpRaw S < -1000 := by rw [hRawES]; omega
                    have hnot : ¬ f64DecExpRaw S > 1000 := by omega
                    simp [f64DecExp, hnot, hlt]
                  have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
                    rw [hdec]
                  rw [hwrap]
                  exact ⟨lc3n, hSeqB⟩
                · -- EM <= 1000
                  have hCondEF : EvE Gen.prog ⟨lc3n, m, false⟩
                      (.bin .gt (some ⟨64, false⟩) (.var 3)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000)))) (boolVal false) := by
                    have hb : decide (S.expMag > 1000) = false := by simp [hEMgt]
                    simpa [IntTy.u64, hb] using hCondEEv
                  have hSkipB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatba .normal
                      ⟨lc3n, m, false⟩ := by
                    have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                      (c := .bin .gt (some ⟨64, false⟩) (.var 3)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))))
                      (a := D_rbbbbbatbat) (b := .skip) (vc := boolVal false) (bc := false)
                      hCondEF (truthy_boolVal false)
                      (ExS.skip (p := Gen.prog) (s := ⟨lc3n, m, false⟩))
                    exact h
                  have hleEM : S.expMag ≤ 1000 := by omega
                  have hRhsEv : EvE Gen.prog ⟨lc3n, m, false⟩
                      (.bin .sub (some ⟨64, false⟩)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3))
                      (.int IntTy.u64 (1000 - S.expMag)) := by
                    have h := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                      (d64_evConstU64_1000 (lc := lc3n) (m := m)) hVar3
                      (evalBin_sub_u64 1000 S.expMag (by decide) hEMlt)
                    simpa [hleEM, IntTy.u64] using h
                  have hCondOverEv := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar2 hRhsEv
                    (evalBin_gt_u64 A (1000 - S.expMag) hAlt64 (by omega))
                  by_cases hOver : A > 1000 - S.expMag
                  · -- A + EM > 1000: clamp
                    have hCondOT : EvE Gen.prog ⟨lc3n, m, false⟩
                        (.bin .gt (some ⟨64, false⟩) (.var 2)
                          (.bin .sub (some ⟨64, false⟩)
                            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                        (boolVal true) := by
                      have hb : decide (A > 1000 - S.expMag) = true := decide_eq_true hOver
                      simpa [IntTy.u64, hb] using hCondOverEv
                    have hRetLeaf : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbbat
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                        ⟨lc3n, m, false⟩ := by
                      have h := ExS.ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                        (d64_evConstRetNeg1000 (lc := lc3n) (m := m))
                      exact h
                    have hIteC : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbba
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                        ⟨lc3n, m, false⟩ := by
                      have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                        (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                          (.bin .sub (some ⟨64, false⟩)
                            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                        (a := D_rbbbbbatbbat) (b := .skip) (vc := boolVal true) (bc := true)
                        hCondOT (truthy_boolVal true) hRetLeaf
                      exact h
                    have hSeqC : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                        ⟨lc3n, m, false⟩ := by
                      have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                        (a := D_rbbbbbatbba) (b := D_rbbbbbatbbb) hIteC
                      exact h
                    have hSeqB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-1000)))))
                        ⟨lc3n, m, false⟩ :=
                      ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipB hSeqC
                    have hdec : f64DecExp S = -1000 := by
                      have hlt : f64DecExpRaw S < -1000 := by rw [hRawES]; omega
                      have hnot : ¬ f64DecExpRaw S > 1000 := by omega
                      simp [f64DecExp, hnot, hlt]
                    have hwrap : IntTy.i32.wrap (f64DecExp S) = IntTy.i32.wrap (-1000) := by
                      rw [hdec]
                    rw [hwrap]
                    exact ⟨lc3n, hSeqB⟩
                  · -- exact result -(A + EM)
                    have hCondOF : EvE Gen.prog ⟨lc3n, m, false⟩
                        (.bin .gt (some ⟨64, false⟩) (.var 2)
                          (.bin .sub (some ⟨64, false⟩)
                            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                        (boolVal false) := by
                      have hb : decide (A > 1000 - S.expMag) = false := by simp [hOver]
                      simpa [IntTy.u64, hb] using hCondOverEv
                    have hSkipC : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbba .normal
                        ⟨lc3n, m, false⟩ := by
                      have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
                        (c := .bin .gt (some ⟨64, false⟩) (.var 2)
                          (.bin .sub (some ⟨64, false⟩)
                            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1000))) (.var 3)))
                        (a := D_rbbbbbatbbat) (b := .skip) (vc := boolVal false) (bc := false)
                        hCondOF (truthy_boolVal false)
                        (ExS.skip (p := Gen.prog) (s := ⟨lc3n, m, false⟩))
                      exact h
                    have hSumLe : A + S.expMag ≤ 1000 := by omega
                    have hAddEv : EvE Gen.prog ⟨lc3n, m, false⟩
                        (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))
                        (.int IntTy.u64 (A + S.expMag)) := by
                      have h := EvE.bin (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hVar2 hVar3
                        (evalBin_add_u64' A S.expMag hAlt64 hEMlt)
                      have hlt : A + S.expMag < 18446744073709551616 := by omega
                      simpa [Nat.mod_eq_of_lt hlt, IntTy.u64] using h
                    have hCastI64 : EvE Gen.prog ⟨lc3n, m, false⟩
                        (.cast ⟨64, true⟩ (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)))
                        (.int IntTy.i64 (A + S.expMag)) :=
                      EvE.cast hAddEv (d64_evalCastI64U64 (A + S.expMag) (by omega))
                    let lc5 := lc3n.upd 5 (.int IntTy.i64 (A + S.expMag))
                    have hSet5 : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbbba .normal
                        ⟨lc5, m, false⟩ := by
                      have h := ExS.set (p := Gen.prog) (s := ⟨lc3n, m, false⟩) (i := 5)
                        hCastI64
                      exact h
                    have h55 : lc5 5 = some (.int IntTy.i64 (A + S.expMag)) := by simp [lc5]
                    have hVar5 : EvE Gen.prog ⟨lc5, m, false⟩ (.var 5)
                        (.int IntTy.i64 (A + S.expMag)) :=
                      EvE.var (p := Gen.prog) (s := ⟨lc5, m, false⟩) h55
                    have hCast5 : EvE Gen.prog ⟨lc5, m, false⟩
                        (.cast ⟨32, true⟩ (.var 5))
                        (.int IntTy.i32 (A + S.expMag)) :=
                      EvE.cast hVar5 (d64_evalCastI32I64Small (A + S.expMag) (by omega))
                    have hNeg5 : EvE Gen.prog ⟨lc5, m, false⟩
                        (.un .neg ⟨32, true⟩ (.cast ⟨32, true⟩ (.var 5)))
                        (.int IntTy.i32 (IntTy.i32.wrap (-((A + S.expMag : Nat) : Int)))) :=
                      EvE.un hCast5 (d64_evalUnNegI32Small (A + S.expMag) (by omega))
                    have hRetLeaf : ExS Gen.prog ⟨lc5, m, false⟩ D_rbbbbbatbbbb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-((A + S.expMag : Nat) : Int))))))
                        ⟨lc5, m, false⟩ := by
                      have h := ExS.ret (p := Gen.prog) (s := ⟨lc5, m, false⟩) hNeg5
                      exact h
                    have hSeqC : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbbb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-((A + S.expMag : Nat) : Int))))))
                        ⟨lc5, m, false⟩ :=
                      ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSet5 hRetLeaf
                    have hSeqCC : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatbb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-((A + S.expMag : Nat) : Int))))))
                        ⟨lc5, m, false⟩ :=
                      ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipC hSeqC
                    have hSeqB : ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbbatb
                        (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (-((A + S.expMag : Nat) : Int))))))
                        ⟨lc5, m, false⟩ :=
                      ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipB hSeqCC
                    have hdec : f64DecExp S = -((A + S.expMag : Nat) : Int) := by
                      unfold f64DecExp
                      rw [hRawES]
                      have h1 : ¬ ((1000 : Int) < -((A + S.expMag : Nat) : Int)) := by omega
                      have h2 : ¬ ((1000 : Int) < ((A + S.expMag : Nat) : Int)) := by omega
                      simp [h1, h2]
                      omega
                    rw [hdec]
                    exact ⟨lc5, hSeqB⟩
              -- combine hSkipA and hBatb
              obtain ⟨lX, hBatbEx⟩ := hBatb
              have hBat := ExS.seq (p := Gen.prog) (s := ⟨lc3n, m, false⟩) hSkipA hBatbEx
              exact ⟨lX, hBat⟩
          -- wrap expSign test and leading tests
          have hIteExp : ∃ lX : Locals, ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbba
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
              ⟨lX, m, false⟩ := by
            obtain ⟨lX, hBatEx⟩ := hBat
            have h := ExS.ite (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
              (c := .bin .lt (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 3036))
                (.const (.int ⟨32, true⟩ 0)))
              (a := D_rbbbbbat) (b := .skip) (vc := boolVal true) (bc := true)
              hCondES' (truthy_boolVal true) hBatEx
            exact ⟨lX, h⟩
          have hBB : ∃ lX : Locals, ExS Gen.prog ⟨lc3n, m, false⟩ D_rbbbbb
              (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
              ⟨lX, m, false⟩ := by
            obtain ⟨lX, hIteExpEx⟩ := hIteExp
            have h := ExS.seq_ret (p := Gen.prog) (s := ⟨lc3n, m, false⟩)
              (a := D_rbbbbba) (b := D_rbbbbbb) hIteExpEx
            exact ⟨lX, h⟩
          obtain ⟨lX, hBBEx⟩ := hBB
          exact ⟨lX, wrapNeg hBBEx⟩





  obtain ⟨l', hRestEx⟩ := hRest
  have hBody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_dec_exp.body
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
      ⟨l', m, false⟩ := by
    rw [gen_dec_exp_body_eq_D_r]
    change ExS Gen.prog ⟨lc, m, false⟩ (.seq D_ra (.seq D_rba D_rbb))
      (.ret (some (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S)))))
      ⟨l', m, false⟩
    exact ExS.seq hSet3 (ExS.seq hSet1 hRestEx)
  exact ⟨l', hBody⟩

/-- Statement-level refinement of `tg3json__f64_dec_exp` (function 98). -/
theorem f64_dec_exp_call_correct
    {lc : Locals} {m : Mem} {sp : Nat} {blk : Block} {S : F64Sc} {d : Nat}
    (h0 : lc 0 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hAt : F64ScratchAt blk S)
    (hsign : S.expSign = 1 ∨ S.expSign = 4294967295)
    (hcnt : 1 ≤ S.intCount)
    (hcntMax : S.intCount ≤ 9223372036854775807)
    (hlz : S.leadZeros ≤ 9223372036854775807) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.call (some d) 98 [(.var 0)]) .normal
      ⟨lc.upd d (.int IntTy.i32 (IntTy.i32.wrap (f64DecExp S))), m, false⟩ := by
  have hframe0 : frameLocals [0] [.ptr sp 0] 0 = some (.ptr sp 0) := by
    simp [frameLocals]
  obtain ⟨l', hB⟩ := f64_dec_exp_correct (lc := frameLocals [0] [.ptr sp 0])
    hframe0 hm hAt hsign hcnt hcntMax hlz
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [(.var 0)] [.ptr sp 0] :=
    EvArgs.cons (EvE.var h0) EvArgs.nil
  exact ExS.call_dst (fn := Gen.tg3json__f64_dec_exp) hargs rfl rfl hB

end GlTF.C.Proofs
