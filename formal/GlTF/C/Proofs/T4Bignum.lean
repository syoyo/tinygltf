/-
  T4: fixed-capacity bignum helpers for the JSON number parser.

  This file defines the memory representation relation `BnAt` for a
  `tg3json__bn` (184 little-endian 32-bit limbs and a length field) and
  proves the translated bignum routines in `GlTF.C.Gen` correct against
  their mathematical value.
-/
import GlTF.C.Proofs.T4Int64
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Representation and basic byte facts -/

def bnCapLimbs : Nat := 184
def bnCapBits : Nat := 5888
def bnStructSize : Nat := 740
def bnLenOff : Nat := 736

/-- Mathematical value of little-endian 32-bit limbs. -/
def bnVal : List Nat → Nat
  | [] => 0
  | w :: ws => w + 4294967296 * bnVal ws

@[simp] theorem bnVal_nil : bnVal [] = 0 := rfl
@[simp] theorem bnVal_cons (w : Nat) (ws : List Nat) :
    bnVal (w :: ws) = w + 4294967296 * bnVal ws := rfl

theorem bnVal_append (a b : List Nat) :
    bnVal (a ++ b) = bnVal a + 4294967296 ^ a.length * bnVal b := by
  induction a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.cons_append, bnVal_cons, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add]
    ac_rfl

theorem bnVal_single (a : List Nat) (w : Nat) :
    bnVal (a ++ [w]) = bnVal a + 4294967296 ^ a.length * w := by
  have h := bnVal_append a [w]
  simpa [bnVal_cons, bnVal_nil] using h

theorem bnVal_lt_pow {ws : List Nat} (h : ∀ w ∈ ws, w < 4294967296) :
    bnVal ws < 4294967296 ^ ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : w < 4294967296 := h w (by simp)
    have hws : ∀ x ∈ ws, x < 4294967296 := fun x hx => h x (by simp [hx])
    have := ih hws
    simp only [bnVal_cons, List.length_cons, Nat.pow_succ]
    have : 4294967296 * bnVal ws < 4294967296 * 4294967296 ^ ws.length := by
      exact Nat.mul_lt_mul_of_pos_left this (by decide)
    omega

/-- A 4-byte little-endian field. -/
def Fld32 (blk : Block) (o v : Nat) : Prop :=
  o + 4 ≤ blk.length ∧ List.take 4 (List.drop o blk) = encodeLE 4 v ∧ v < 4294967296

theorem Fld32.splice_same {blk : Block} {o v : Nat} (h : o + 4 ≤ blk.length)
    (hv : v < 4294967296) :
    Fld32 (splice blk o (encodeLE 4 v)) o v := by
  have hl : o + (encodeLE 4 v).length ≤ blk.length := by
    have := encodeLE_length 4 v; omega
  refine ⟨?_, ?_, hv⟩
  · rw [splice_length _ _ _ hl]; exact h
  · have hs := splice_inside blk o (encodeLE 4 v) hl
    have he : (encodeLE 4 v).length = 4 := encodeLE_length 4 v
    rw [he] at hs
    exact hs

theorem Fld32.splice_other {blk : Block} {o o' w : Nat} {bs : Block}
    (hf : Fld32 blk o' w) (hl : o + bs.length ≤ blk.length)
    (hd : o' + 4 ≤ o ∨ o + bs.length ≤ o') :
    Fld32 (splice blk o bs) o' w := by
  refine ⟨?_, ?_, hf.2.2⟩
  · rw [splice_length _ _ _ hl]; exact hf.1
  · rcases hd with hd | hd
    · rw [read_prefix blk o bs hl o' 4 hd]; exact hf.2.1
    · rw [read_suffix blk o bs hl o' 4 hd]; exact hf.2.1

/-- The structural content of a `tg3json__bn` block excluding the length field. -/
def BnBody (blk : Block) (o : Nat) (ws : List Nat) : Prop :=
  o + bnStructSize ≤ blk.length ∧
  ws.length ≤ bnCapLimbs ∧
  (∀ i (hi : i < ws.length), ws[i] < 4294967296) ∧
  (∀ i (hi : i < ws.length), Fld32 blk (o + 4 * i) ws[i])

/-- A complete `tg3json__bn` block: body plus `len = ws.length`. -/
def BnFields (blk : Block) (o : Nat) (ws : List Nat) : Prop :=
  BnBody blk o ws ∧ Fld32 blk (o + bnLenOff) ws.length

/-- No trailing zero limb in a significant-limb list. -/
def BnCanon (ws : List Nat) : Prop := ws.getLast? ≠ some 0

/-- A `tg3json__bn` struct at block `b`, byte offset `o`, with significant
    little-endian limbs `ws` and `len = ws.length`. -/
def BnAt (m : Mem) (b o : Nat) (ws : List Nat) : Prop :=
  ∃ blk : Block, m b = some blk ∧ BnFields blk o ws ∧ BnCanon ws

theorem BnAt.blk_some {m b o ws} (h : BnAt m b o ws) : ∃ blk, m b = some blk := by
  rcases h with ⟨blk, hm, _, _⟩; exact ⟨blk, hm⟩

theorem BnAt.fields {m b o ws} (h : BnAt m b o ws) {blk : Block}
    (hm : m b = some blk) : BnFields blk o ws := by
  rcases h with ⟨blk', hm', hf, _⟩
  have heq : blk' = blk := Option.some.inj (hm'.symm.trans hm)
  subst heq
  exact hf

theorem BnAt.canon {m b o ws} (h : BnAt m b o ws) : BnCanon ws := by
  rcases h with ⟨_, _, _, hc⟩; exact hc

theorem BnBody.spliceLimb {blk : Block} {o : Nat} {ws : List Nat}
    (hb : BnBody blk o ws) (i : Nat) (hi : i < ws.length)
    (v : Nat) (hv : v < 4294967296) :
    BnBody (splice blk (o + 4 * i) (encodeLE 4 v)) o (ws.set i v) := by
  rcases hb with ⟨hsize, hlen, hwords, hlimbs⟩
  have hqlen : (o + 4 * i) + (encodeLE 4 v).length ≤ blk.length := by
    have hle := encodeLE_length 4 v
    have hpos := (hlimbs i hi).1
    omega
  have hsetlen : (ws.set i v).length = ws.length := List.length_set
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splice_length _ _ _ hqlen]; exact hsize
  · rw [hsetlen]; exact hlen
  · intro j hj
    rw [hsetlen] at hj
    by_cases hji : j = i
    · subst j
      have hji' : i < (ws.set i v).length := by rw [hsetlen]; exact hj
      rw [List.getElem_set (l := ws) (i := i) (j := i) (a := v) hji']
      simp [hv]
    · have hji' : i ≠ j := Ne.symm hji
      have hj' : j < (ws.set i v).length := by rw [hsetlen]; exact hj
      rw [List.getElem_set_ne hji' hj']
      exact hwords j hj
  · intro j hj
    rw [hsetlen] at hj
    by_cases hji : j = i
    · subst j
      have hji' : i < (ws.set i v).length := by rw [hsetlen]; exact hj
      have hsetelem : (ws.set i v)[i]'hji' = v := by
        rw [List.getElem_set (l := ws) (i := i) (j := i) (a := v) hji']
        simp
      rw [hsetelem]
      exact Fld32.splice_same (hlimbs i hj).1 hv
    · have hji' : i ≠ j := Ne.symm hji
      have hj' : j < (ws.set i v).length := by rw [hsetlen]; exact hj
      rw [List.getElem_set_ne hji' hj']
      have hdisj : o + 4 * j + 4 ≤ o + 4 * i ∨
          o + 4 * i + (encodeLE 4 v).length ≤ o + 4 * j := by
        have hle := encodeLE_length 4 v
        rcases Nat.lt_or_gt_of_ne (Ne.symm hji) with hlt | hgt
        · right; omega
        · left; omega
      exact (hlimbs j hj).splice_other hqlen hdisj

theorem BnBody.spliceLimbExtend {blk : Block} {o : Nat} {ws : List Nat}
    (hb : BnBody blk o ws) (hcap : ws.length < bnCapLimbs)
    (v : Nat) (hv : v < 4294967296) :
    BnBody (splice blk (o + 4 * ws.length) (encodeLE 4 v)) o (ws ++ [v]) := by
  rcases hb with ⟨hsize, hlen, hwords, hlimbs⟩
  simp only [bnCapLimbs] at hcap hlen ⊢
  have hqlen : (o + 4 * ws.length) + (encodeLE 4 v).length ≤ blk.length := by
    have hle := encodeLE_length 4 v
    have hs := hsize; simp only [bnStructSize] at hs
    omega
  have hnewlen : (ws ++ [v]).length = ws.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splice_length _ _ _ hqlen]; exact hsize
  · rw [hnewlen]; simp only [bnCapLimbs] at hcap hlen ⊢; omega
  · intro j hj
    rw [hnewlen] at hj
    by_cases hjl : j < ws.length
    · rw [List.getElem_append_left hjl]; exact hwords j hjl
    · have hjeq : j = ws.length := by omega
      subst j
      have hval : (ws ++ [v])[ws.length]'(by simp) = v := by simp
      rw [hval]
      exact hv
  · intro j hj
    rw [hnewlen] at hj
    by_cases hjl : j < ws.length
    · have hval : (ws ++ [v])[j]'(by omega) = ws[j] := List.getElem_append_left hjl
      rw [hval]
      have hdisj : o + 4 * j + 4 ≤ o + 4 * ws.length ∨
          o + 4 * ws.length + (encodeLE 4 v).length ≤ o + 4 * j := by
        have hle := encodeLE_length 4 v; left; omega
      exact (hlimbs j hjl).splice_other hqlen hdisj
    · have hjeq : j = ws.length := by omega
      subst j
      have hval : (ws ++ [v])[ws.length]'(by simp) = v := by simp
      rw [hval]
      have hs := hsize; simp only [bnStructSize] at hs
      have hle := encodeLE_length 4 v
      exact Fld32.splice_same (by omega) hv

theorem BnFields.spliceLimb {blk : Block} {o : Nat} {ws : List Nat}
    (hf : BnFields blk o ws) (i : Nat) (hi : i < ws.length)
    (v : Nat) (hv : v < 4294967296) :
    BnFields (splice blk (o + 4 * i) (encodeLE 4 v)) o (ws.set i v) := by
  obtain ⟨hb, hlenf⟩ := hf
  refine ⟨hb.spliceLimb i hi v hv, ?_⟩
  have hqlen : (o + 4 * i) + (encodeLE 4 v).length ≤ blk.length := by
    have hle := encodeLE_length 4 v
    have hpos := (hb.2.2.2 i hi).1
    omega
  have hsetlen : (ws.set i v).length = ws.length := List.length_set
  rw [hsetlen]
  have hdisj : o + bnLenOff + 4 ≤ o + 4 * i ∨
      o + 4 * i + (encodeLE 4 v).length ≤ o + bnLenOff := by
    have hle := encodeLE_length 4 v
    have hi184 : i < 184 := by
      have := hb.2.1; simp only [bnCapLimbs] at this; omega
    right; simp only [bnLenOff]; omega
  exact hlenf.splice_other hqlen hdisj

theorem BnBody.spliceLen {blk : Block} {o : Nat} {ws : List Nat} {l : Nat}
    (hb : BnBody blk o ws) :
    BnBody (splice blk (o + bnLenOff) (encodeLE 4 l)) o ws := by
  rcases hb with ⟨hsize, hlen, hwords, hlimbs⟩
  have hqlen : (o + bnLenOff) + (encodeLE 4 l).length ≤ blk.length := by
    have hle := encodeLE_length 4 l
    have hs := hsize; simp only [bnStructSize, bnLenOff] at hs ⊢; omega
  refine ⟨?_, hlen, hwords, ?_⟩
  · rw [splice_length _ _ _ hqlen]; exact hsize
  · intro i hi
    have hle := encodeLE_length 4 l
    have hi184 : i < 184 := by
      have := hlen; simp only [bnCapLimbs] at this; omega
    have hdisj : o + 4 * i + 4 ≤ o + bnLenOff ∨
        o + bnLenOff + (encodeLE 4 l).length ≤ o + 4 * i := by
      left; simp only [bnLenOff]; omega
    exact (hlimbs i hi).splice_other hqlen hdisj

theorem BnFields.setLen {blk : Block} {o : Nat} {ws ws' : List Nat}
    (hf : BnFields blk o ws) (hlen' : ws'.length ≤ bnCapLimbs)
    (hwords' : ∀ i (hi : i < ws'.length), ws'[i] < 4294967296)
    (hlimbs' : ∀ i (hi : i < ws'.length),
      ∃ (hi' : i < ws.length), ws'[i]'hi = ws[i]'hi') :
    BnFields (splice blk (o + bnLenOff) (encodeLE 4 ws'.length)) o ws' := by
  obtain ⟨hb, hlenf⟩ := hf
  rcases hb with ⟨hsize, hlen, hwords, hlimbs⟩
  have hqlen : (o + bnLenOff) + (encodeLE 4 ws'.length).length ≤ blk.length := by
    have hle := encodeLE_length 4 ws'.length
    have hs := hsize; simp only [bnStructSize, bnLenOff] at hs ⊢; omega
  refine ⟨?_, ?_⟩
  · refine ⟨?_, hlen', hwords', ?_⟩
    · rw [splice_length _ _ _ hqlen]; exact hsize
    · intro i hi
      obtain ⟨hiold, hone⟩ := hlimbs' i hi
      have hvi := hwords' i hi
      refine ⟨?_, ?_, hvi⟩
      · rw [splice_length _ _ _ hqlen]; exact (hlimbs i hiold).1
      · have hi184 : i < 184 := by
          have := hlen'; simp only [bnCapLimbs] at this; omega
        have hdisj : o + 4 * i + 4 ≤ o + bnLenOff ∨
            o + bnLenOff + (encodeLE 4 ws'.length).length ≤ o + 4 * i := by
          left; simp only [bnLenOff]; omega
        rw [hone]
        exact (Fld32.splice_other (hlimbs i hiold) hqlen hdisj).2.1
  · have hs := hsize; simp only [bnStructSize] at hs
    have hle := encodeLE_length 4 ws'.length
    have hlenf' : o + bnLenOff + 4 ≤ blk.length := by
      simp only [bnLenOff] at *; omega
    exact Fld32.splice_same hlenf' (by
      have := hlen'; simp only [bnCapLimbs] at this; omega)

/-- After extending a limb and then storing the new length, the block is a
    valid `BnFields` for `ws ++ [v]`. -/
theorem BnFields.spliceLimbExtendSetLen {blk : Block} {o : Nat} {ws : List Nat}
    (hf : BnFields blk o ws) (hcap : ws.length < bnCapLimbs)
    (v : Nat) (hv : v < 4294967296) :
    BnFields (splice (splice blk (o + 4 * ws.length) (encodeLE 4 v))
        (o + bnLenOff) (encodeLE 4 (ws.length + 1))) o (ws ++ [v]) := by
  obtain ⟨hb, hlenf⟩ := hf
  have hb1 := hb.spliceLimbExtend hcap v hv
  have hlen1 : (o + bnLenOff) + (encodeLE 4 (ws.length + 1)).length ≤
      (splice blk (o + 4 * ws.length) (encodeLE 4 v)).length := by
    have hle := encodeLE_length 4 (ws.length + 1)
    have hle' := encodeLE_length 4 v
    have hqlen : (o + 4 * ws.length) + (encodeLE 4 v).length ≤ blk.length := by
      simp only [bnCapLimbs] at hcap
      have hs := hb.1; simp only [bnStructSize] at hs
      have := hle'; omega
    rw [splice_length _ _ _ hqlen]
    have hs := hb.1; simp only [bnStructSize, bnLenOff] at hs ⊢
    omega
  refine ⟨?_, ?_⟩
  · have h := hb1.spliceLen (l := ws.length + 1)
    simpa using h
  · have hle := encodeLE_length 4 v
    have hle' := encodeLE_length 4 (ws.length + 1)
    have hqlen : (o + 4 * ws.length) + (encodeLE 4 v).length ≤ blk.length := by
      simp only [bnCapLimbs] at hcap
      have hs := hb.1; simp only [bnStructSize] at hs
      omega
    have hlen0 : Fld32 (splice blk (o + 4 * ws.length) (encodeLE 4 v))
        (o + bnLenOff) ws.length := by
      have hi184 : ws.length < 184 := by simp only [bnCapLimbs] at hcap; exact hcap
      have hdisj : o + bnLenOff + 4 ≤ o + 4 * ws.length ∨
          o + 4 * ws.length + (encodeLE 4 v).length ≤ o + bnLenOff := by
        right; simp only [bnLenOff]; omega
      exact hlenf.splice_other hqlen hdisj
    have hlenf' : o + bnLenOff + 4 ≤
        (splice blk (o + 4 * ws.length) (encodeLE 4 v)).length := hlen0.1
    rw [show (ws ++ [v]).length = ws.length + 1 from by simp]
    exact Fld32.splice_same hlenf' (by
      have := hb.2.1; simp only [bnCapLimbs] at this; omega)

/-! ## Memory frames -/

/-- `blk'` agrees with `blk` outside byte range `[lo, hi)` and has the same length. -/
def BlockSameOutside (blk blk' : Block) (lo hi : Nat) : Prop :=
  blk'.length = blk.length ∧ ∀ j, (j < lo ∨ hi ≤ j) → blk'[j]? = blk[j]?

theorem BlockSameOutside.refl (blk : Block) (lo hi : Nat) :
    BlockSameOutside blk blk lo hi :=
  ⟨rfl, fun _ _ => rfl⟩

theorem BlockSameOutside.take_drop {blk blk' : Block} {lo hi a n : Nat}
    (h : BlockSameOutside blk blk' lo hi)
    (hdisj : a + n ≤ lo ∨ hi ≤ a) :
    List.take n (List.drop a blk') = List.take n (List.drop a blk) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hj : j < n
  · simp only [hj, if_true]
    have hout : a + j < lo ∨ hi ≤ a + j := by omega
    exact h.2 (a + j) hout
  · simp only [hj, if_false]

theorem BlockSameOutside.splice {blk blk' : Block} {lo hi q : Nat} {bs : Block}
    (h : BlockSameOutside blk blk' lo hi)
    (hlo : lo ≤ q) (hhi : q + bs.length ≤ hi)
    (hqlen : q + bs.length ≤ blk'.length) :
    BlockSameOutside blk (splice blk' q bs) lo hi := by
  refine ⟨?_, ?_⟩
  · rw [splice_length _ _ _ hqlen]; exact h.1
  · intro j hj
    rw [splice_getElem? blk' q bs hqlen j]
    by_cases c1 : j < q
    · simp only [c1, if_true]
      have hjl : j < lo := by omega
      exact h.2 j (Or.inl hjl)
    · simp only [c1, if_false]
      by_cases c2 : j < q + bs.length
      · exfalso; omega
      · simp only [c2, if_false]
        exact h.2 j hj

/-- Only bytes in `[o, o + 740)` of block `b` may differ. -/
def MemFrame (m m' : Mem) (b o : Nat) : Prop :=
  (∀ x, x ≠ b → m' x = m x) ∧
  ∀ blk, m b = some blk → ∃ blk', m' b = some blk' ∧
    BlockSameOutside blk blk' o (o + bnStructSize)

theorem MemFrame.refl (m : Mem) (b o : Nat) : MemFrame m m b o := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro blk hm
  exact ⟨blk, hm, BlockSameOutside.refl blk o (o + bnStructSize)⟩

theorem MemFrame.upd_splice {m m' : Mem} {b o q : Nat} {blk' : Block} {bs : Block}
    (hf : MemFrame m m' b o) (hlo : o ≤ q) (hhi : q + bs.length ≤ o + bnStructSize)
    (hm' : m' b = some blk') (hqlen : q + bs.length ≤ blk'.length) :
    MemFrame m (m'.upd b (splice blk' q bs)) b o := by
  obtain ⟨hoth, hframe⟩ := hf
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [Mem.upd_ne _ _ hx]; exact hoth x hx
  · intro blk0 hm0
    obtain ⟨bk', hm'0, hsame⟩ := hframe blk0 hm0
    have hbk'eq : bk' = blk' := by
      rw [hm'0] at hm'
      exact Option.some.inj hm'
    subst bk'
    exact ⟨splice blk' q bs, Mem.upd_same m' b (splice blk' q bs),
      hsame.splice hlo hhi hqlen⟩

theorem BnAt.of_memFrame {m m' : Mem} {b o ws} {b' o' : Nat}
    (h : BnAt m b' o' ws) (hf : MemFrame m m' b o)
    (hdisj : b ≠ b' ∨ o' + bnStructSize ≤ o ∨ o + bnStructSize ≤ o') :
    BnAt m' b' o' ws := by
  rcases h with ⟨blk, hm, hfields, hcanon⟩
  rcases hfields with ⟨hbody, hlenf⟩
  rcases hbody with ⟨hsize, hlen, hwords, hlimbs⟩
  by_cases hbb : b = b'
  · subst hbb
    obtain ⟨blk', hm', hsame⟩ := (hf.2 blk hm)
    have honeL : o' + bnLenOff + 4 ≤ o ∨ o + bnStructSize ≤ o' + bnLenOff := by
      simp only [bnStructSize, bnLenOff] at *
      rcases hdisj with hd | hd | hd
      · exact absurd rfl hd
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have honeI : ∀ i, i < ws.length →
        o' + 4 * i + 4 ≤ o ∨ o + bnStructSize ≤ o' + 4 * i := by
      intro i hi
      simp only [bnStructSize, bnCapLimbs] at *
      have hi184 : i < 184 := by omega
      rcases hdisj with hd | hd | hd
      · exact absurd rfl hd
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ⟨blk', hm', ⟨?_, ?_⟩, hcanon⟩
    · refine ⟨?_, hlen, hwords, ?_⟩
      · rw [hsame.1]; exact hsize
      · intro i hi
        have hli := hlimbs i hi
        refine ⟨?_, ?_, hli.2.2⟩
        · rw [hsame.1]; exact hli.1
        · rw [hsame.take_drop (a := o' + 4 * i) (n := 4) (honeI i hi)]
          exact hli.2.1
    · refine ⟨?_, ?_, hlenf.2.2⟩
      · rw [hsame.1]; exact hlenf.1
      · rw [hsame.take_drop (a := o' + bnLenOff) (n := 4) honeL]
        exact hlenf.2.1
  · have hm'b : m' b' = some blk := by
      rw [hf.1 b' (Ne.symm hbb), hm]
    exact ⟨blk, hm'b, ⟨⟨hsize, hlen, hwords, hlimbs⟩, hlenf⟩, hcanon⟩

/-! ## Expression and memory-step helpers -/

theorem bnToInt_i32_lt_half {n : Nat} (hn : n < 2147483648) :
    IntTy.toInt IntTy.i32 n = (n : Int) := by
  rw [toInt_i32_eq n (by omega), if_pos hn]

theorem bnCast_u32_i32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.u32 (.int IntTy.i32 v) = .ok (.int IntTy.u32 v) := by
  have hmod : ((v : Int) % 4294967296).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hev : evalCast IntTy.u32 (.int IntTy.i32 v) =
      .ok (.int IntTy.u32 (IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev, bnToInt_i32_lt_half hv]
  simp only [IntTy.wrap, IntTy.u32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  change Res.ok (Val.int IntTy.u32 ((v : Int) % 4294967296).toNat) =
    Res.ok (Val.int IntTy.u32 v)
  rw [hmod]

theorem bnCast_i32_u32 (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.u32 v) = .ok (.int IntTy.i32 v) := by
  have hev : evalCast IntTy.i32 (.int IntTy.u32 v) =
      .ok (.int IntTy.i32 (v % IntTy.i32.modulus)) := by
    rw [show evalCast IntTy.i32 (.int IntTy.u32 v) =
      (if IntTy.u32.signed then
        Res.ok (Val.int IntTy.i32 (IntTy.i32.wrap (IntTy.u32.toInt v)))
       else Res.ok (Val.int IntTy.i32 (v % IntTy.i32.modulus))) from rfl]
    rfl
  rw [hev]
  simp only [IntTy.i32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide, Nat.mod_eq_of_lt (by omega : v < 4294967296)]

theorem bnCast_i64_u32 (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.i64 (.int IntTy.u32 v) = .ok (.int IntTy.i64 v) := by
  have hev : evalCast IntTy.i64 (.int IntTy.u32 v) =
      .ok (.int IntTy.i64 (v % IntTy.i64.modulus)) := by
    rw [show evalCast IntTy.i64 (.int IntTy.u32 v) =
      (if IntTy.u32.signed then
        Res.ok (Val.int IntTy.i64 (IntTy.i64.wrap (IntTy.u32.toInt v)))
       else Res.ok (Val.int IntTy.i64 (v % IntTy.i64.modulus))) from rfl]
    rfl
  rw [hev]
  simp only [IntTy.i64, IntTy.modulus]
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 by decide]
  rw [Nat.mod_eq_of_lt (by omega : v < 18446744073709551616)]

theorem bnInRange_i32 {n : Nat} (hn : n < 2147483648) :
    IntTy.i32.inRange (n : Int) = true := by
  unfold IntTy.inRange IntTy.minVal IntTy.maxVal IntTy.modulus IntTy.width
  simp only [IntTy.i32, Int.reduceNeg, Int.reducePow, Int.reduceOfNat, if_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> omega

theorem bnEvalBin_add_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hab : a + b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a + b)) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have hz : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  have hrange : IntTy.i32.inRange ((a : Int) + (b : Int)) = true := by
    rw [hz]; exact bnInRange_i32 hab
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) + (b : Int)) = .ok (.int IntTy.i32 (a + b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]
  simp only [IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat) : Int)) = 4294967296 by decide, hz]
  have h0 : (0 : Int) ≤ ((a + b : Nat) : Int) := by omega
  have h1 : ((a + b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]

theorem bnEvalBin_sub_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hba : b ≤ a) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a - b)) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have hz : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
  have hlt : a - b < 2147483648 := by omega
  have hrange : IntTy.i32.inRange ((a : Int) - (b : Int)) = true := by
    rw [hz]; exact bnInRange_i32 hlt
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) - (b : Int)) = .ok (.int IntTy.i32 (a - b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]
  simp only [IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat) : Int)) = 4294967296 by decide, hz]
  have h0 : (0 : Int) ≤ ((a - b : Nat) : Int) := by omega
  have h1 : ((a - b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]

theorem bnEvalBin_gt_i32_zero (a : Nat) (ha : a < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (a > 0)) := by
  rw [show evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a > IntTy.toInt IntTy.i32 0)) from
      evalBin_gt_i32_toInt a 0 (by omega) (by decide)]
  rw [bnToInt_i32_lt_half ha, toInt_i32_zero]
  have hiff : ((a : Int) > 0) ↔ (a > 0) := by omega
  exact congrArg (fun b => Res.ok (boolVal b)) (decide_eq_decide.mpr hiff)

theorem bnEvalBin_ge_i32_zero (a : Nat) (ha : a < 2147483648) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (a ≥ 0)) :=
  evalBin_ge_i32 a 0 ha (by decide)

theorem bnEvalBin_div_i32 (a b : Nat) (ha : a < 2147483648)
    (hb0 : 0 < b) (hb : b < 2147483648) :
    evalBin .div (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a / b)) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have htdiv : ((a : Int).tdiv (b : Int)) = ((a / b : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_ediv]
  have hdlt : a / b < 2147483648 := by
    have hle : a / b ≤ a := Nat.div_le_self a b
    omega
  have hrange : IntTy.i32.inRange ((a : Int).tdiv (b : Int)) = true := by
    rw [htdiv]; exact bnInRange_i32 hdlt
  have hbn : ¬ ((b : Int) = 0) := by omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (if (b : Int) = 0 then Res.ub else arith IntTy.i32 ((a : Int).tdiv (b : Int))) =
    Res.ok (Val.int IntTy.i32 (a / b))
  simp only [if_neg hbn]
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]
  simp only [IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat) : Int)) = 4294967296 by decide, htdiv]
  have h0 : (0 : Int) ≤ ((a / b : Nat) : Int) := Int.natCast_nonneg (a / b)
  have h1 : ((a / b : Nat) : Int) < 4294967296 := by
    rw [show (4294967296 : Int) = ((4294967296 : Nat) : Int) from rfl]
    exact Int.ofNat_lt.mpr (Nat.lt_trans hdlt (by decide))
  rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]

theorem bnEvalBin_mod_i32 (a b : Nat) (ha : a < 2147483648)
    (hb0 : 0 < b) (hb : b < 2147483648) :
    evalBin .mod (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a % b)) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have htdiv : ((a : Int).tdiv (b : Int)) = ((a / b : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_ediv]
  have hdlt : a / b < 2147483648 := by
    have hle : a / b ≤ a := Nat.div_le_self a b
    omega
  have hrange : IntTy.i32.inRange ((a : Int).tdiv (b : Int)) = true := by
    rw [htdiv]; exact bnInRange_i32 hdlt
  have htmod : ((a : Int).tmod (b : Int)) = ((a % b : Nat) : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ (a : Int)), ← Int.natCast_emod]
  have hbn : ¬ ((b : Int) = 0) := by omega
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (if (b : Int) = 0 then Res.ub
    else if IntTy.i32.inRange ((a : Int).tdiv (b : Int)) then
      Res.ok (Val.int IntTy.i32 (IntTy.i32.wrap ((a : Int).tmod (b : Int))))
    else Res.ub) = Res.ok (Val.int IntTy.i32 (a % b))
  simp only [if_neg hbn]
  rw [if_pos hrange]
  simp only [IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat) : Int)) = 4294967296 by decide, htmod]
  have h0 : (0 : Int) ≤ ((a % b : Nat) : Int) := Int.natCast_nonneg (a % b)
  have h1 : ((a % b : Nat) : Int) < 4294967296 := by
    rw [show (4294967296 : Int) = ((4294967296 : Nat) : Int) from rfl]
    exact Int.ofNat_lt.mpr (Nat.lt_trans (Nat.mod_lt a hb0) (by omega))
  rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]

theorem bnEvalBin_shl_u32 (a k : Nat) (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u32 (a * 2 ^ k % 4294967296)) := by
  have hki : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31 : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hki, hk31, show (k : Int) < 32 from by omega,
    Nat.mod_eq_of_lt ha, C.guard]

theorem bnEvalBin_add_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hab : a + b < 4294967296) :
    evalBin .add (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a + b)) :=
  evalBin_add_u32 a b ha hb hab

theorem bnEvalBin_mul_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hab : a * b < 4294967296) :
    evalBin .mul (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a * b)) :=
  evalBin_mul_u32 a b ha hb hab

theorem evLoadU32Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q : Nat}
    {blk : Block} {v : Nat} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld32 blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 v) := by
  refine evLoadIntAt lc m ro e b q blk IntTy.u32 4 v he rfl hm hf.1 ?_ hf.2.1
  rw [show (256 : Nat) ^ 4 = 4294967296 by decide]
  exact hf.2.2

theorem evLoadI32Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q : Nat}
    {blk : Block} {v : Nat} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld32 blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) e) (.int IntTy.i32 v) := by
  refine evLoadIntAt lc m ro e b q blk IntTy.i32 4 v he rfl hm hf.1 ?_ hf.2.1
  rw [show (256 : Nat) ^ 4 = 4294967296 by decide]
  exact hf.2.2

theorem evLoadU32At {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q : Nat}
    {blk : Block} {v : Nat} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hlt : List.take 4 (List.drop q blk) = encodeLE 4 v)
    (hv : v < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 v) := by
  have hlen : q + 4 ≤ blk.length := by
    have h := congrArg List.length hlt
    simp only [List.length_take, List.length_drop, encodeLE_length] at h
    omega
  exact evLoadU32Fld he hm ⟨hlen, hlt, hv⟩

theorem evLoadI32At {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q : Nat}
    {blk : Block} {v : Nat} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hlt : List.take 4 (List.drop q blk) = encodeLE 4 v)
    (hv : v < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) e) (.int IntTy.i32 v) := by
  have hlen : q + 4 ≤ blk.length := by
    have h := congrArg List.length hlt
    simp only [List.length_take, List.length_drop, encodeLE_length] at h
    omega
  exact evLoadI32Fld he hm ⟨hlen, hlt, hv⟩

theorem evIndexI32_4 {lc : Locals} {m : Mem} {ro : Bool} {base idxE : Expr}
    {b p k : Nat} {blk : Block}
    (hb : EvE Gen.prog ⟨lc, m, ro⟩ base (.ptr b p))
    (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 k))
    (hk : k < 2147483648) (hm : m b = some blk) (hbound : p + 4 * k ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index base idxE 4) (.ptr b (p + 4 * k)) := by
  refine EvE.index hb hi ?_
  have hti := bnToInt_i32_lt_half hk
  have hcond : 0 ≤ (p : Int) + (IntTy.toInt IntTy.i32 k * (4 : Nat)) ∧
      (p : Int) + (IntTy.toInt IntTy.i32 k * (4 : Nat)) ≤ (blk.length : Int) := by
    rw [hti]; omega
  have htoNat : ((p : Int) + (IntTy.toInt IntTy.i32 k * (4 : Nat))).toNat =
      p + 4 * k := by
    rw [hti]; omega
  show (if IntTy.i32.signed then
      ptrAdd m (.ptr b p) (IntTy.i32.toInt k * (4 : Nat))
    else ptrAddN m (.ptr b p) (k * (4 : Nat))) = .ok (.ptr b (p + 4 * k))
  rw [show IntTy.i32.signed = true from rfl]
  simp only [if_true]
  unfold ptrAdd
  simp only [hm]
  rw [if_pos hcond, htoNat]

theorem exsStoreU32At {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {v : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.u32 v))
    (hro : ro = false) (hm : m b = some blk) (hq : q + 4 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store (.int IntTy.u32) addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 4 v)), ro⟩ := by
  refine ExS.store ha hv hro ?_
  have h := store_int m b q blk hm IntTy.u32 v (by
    simpa [IntTy.bytes, IntTy.u32, IntTy.width] using hq)
  simpa [IntTy.bytes, IntTy.u32, IntTy.width] using h

theorem exsStoreI32At {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {v : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.i32 v))
    (hro : ro = false) (hm : m b = some blk) (hq : q + 4 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store (.int IntTy.i32) addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 4 v)), ro⟩ := by
  refine ExS.store ha hv hro ?_
  have h := store_int m b q blk hm IntTy.i32 v (by
    simpa [IntTy.bytes, IntTy.i32, IntTy.width] using hq)
  simpa [IntTy.bytes, IntTy.i32, IntTy.width] using h

theorem MemFrame.upd_splice_self {m : Mem} {b o q : Nat} {blk : Block} {bs : Block}
    (hm : m b = some blk) (hlo : o ≤ q) (hhi : q + bs.length ≤ o + bnStructSize)
    (hqlen : q + bs.length ≤ blk.length) :
    MemFrame m (m.upd b (splice blk q bs)) b o := by
  simpa using (MemFrame.refl m b o).upd_splice (m := m) (m' := m) (blk' := blk)
    hlo hhi hm hqlen


/-! ## Bignum field access helpers -/

theorem bnLen_lt_cap {ws : List Nat} (hlen : ws.length ≤ bnCapLimbs) :
    ws.length < 4294967296 := by
  simp only [bnCapLimbs] at hlen; omega

theorem bnLenLtHalf {ws : List Nat} (hlen : ws.length ≤ bnCapLimbs) :
    ws.length < 2147483648 := by
  simp only [bnCapLimbs] at hlen; omega

theorem evBnBaseVar {lc : Locals} {m : Mem} {ro : Bool} {j b o : Nat} {blk : Block}
    (hj : lc j = some (.ptr b o)) (hm : m b = some blk)
    (hsz : o + bnStructSize ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var j) 0) (.ptr b o) := by
  have h := evFieldPtr lc m ro j b o blk hj hm 0 (by omega)
  simpa using h

theorem evBnBase {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hsz : o + bnStructSize ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
  evBnBaseVar h0 hm hsz

theorem evBnLenVar {lc : Locals} {m : Mem} {ro : Bool} {j b o : Nat} {blk : Block}
    {ws : List Nat} (hj : lc j = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var j) 736))
      (.int IntTy.i32 ws.length) := by
  have hsz := hf.1.1
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var j) 736) (.ptr b (o + 736)) :=
    evFieldPtr lc m ro j b o blk hj hm 736 (by
      simp only [bnStructSize] at hsz; omega)
  have hlenf : Fld32 blk (o + 736) ws.length := by simpa [bnLenOff] using hf.2
  exact evLoadI32Fld hptr hm hlenf

theorem evBnLenFld {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) bnLenOff))
      (.int IntTy.i32 ws.length) := by
  have h := evBnLenVar (ro := ro) (j := 0) h0 hm hf
  simpa [bnLenOff] using h

theorem evBnLen736 {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
      (.int IntTy.i32 ws.length) := by
  have h : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
      (.int IntTy.i32 ws.length) := evBnLenVar (ro := ro) (j := 0) h0 hm hf
  exact h

theorem evBnLimb {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} {base idxE : Expr} {k : Nat}
    (hm : m b = some blk) (hf : BnFields blk o ws)
    (hbase : EvE Gen.prog ⟨lc, m, ro⟩ base (.ptr b o))
    (hidx : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 k))
    (hk : k < ws.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) (.index base idxE 4))
      (.int IntTy.u32 ws[k]) := by
  have hlen := hf.1.2.1
  have hk31 := bnLenLtHalf hlen
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.index base idxE 4) (.ptr b (o + 4 * k)) := by
    refine evIndexI32_4 hbase hidx (by omega) hm ?_
    have hsz := hf.1.1
    have hlimb := (hf.1.2.2.2 k hk).1
    simp only [bnStructSize] at hsz
    omega
  have hfld := hf.1.2.2.2 k hk
  have hval := hf.1.2.2.1 k hk
  exact evLoadU32Fld hptr hm hfld

theorem exsBnStoreLimb {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {base idxE valE : Expr} {k v : Nat}
    (hbase : EvE Gen.prog ⟨lc, m, ro⟩ base (.ptr b o))
    (hidx : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.i32 k))
    (hk : k < 2147483648)
    (hval : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.u32 v))
    (hro : ro = false) (hm : m b = some blk)
    (hbound : o + 4 * k + 4 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.u32) (.index base idxE 4) valE) .normal
      ⟨lc, m.upd b (splice blk (o + 4 * k) (encodeLE 4 v)), ro⟩ := by
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.index base idxE 4) (.ptr b (o + 4 * k)) :=
    evIndexI32_4 hbase hidx hk hm (by omega)
  exact exsStoreU32At hptr hval hro hm (by omega)

theorem exsBnStoreLen {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} {valE : Expr} {v : Nat}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hf : BnFields blk o ws)
    (hval : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.i32 v))
    (hro : ro = false) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.store (.int IntTy.i32) (.field (.var 0) 736) valE) .normal
      ⟨lc, m.upd b (splice blk (o + bnLenOff) (encodeLE 4 v)), ro⟩ := by
  have hsz := hf.1.1
  have hptr : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 736) (.ptr b (o + bnLenOff)) := by
    have h := evFieldPtr lc m ro 0 b o blk h0 hm 736 (by
      simp only [bnStructSize] at hsz; omega)
    simpa [bnLenOff] using h
  have hq : o + bnLenOff + 4 ≤ blk.length := by
    simp only [bnStructSize, bnLenOff] at hsz ⊢; omega
  have hst := exsStoreI32At hptr hval hro hm hq
  have heq : o + bnLenOff = o + 736 := by simp [bnLenOff]
  simpa [heq] using hst

/-! ## `tg3json__bn_zero` -/

theorem tg3json__bn_zero_core
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (blk : Block) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hf : BnFields blk o ws)
    (hro : ro = false) :
    let blk' := splice blk (o + bnLenOff) (encodeLE 4 0)
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_zero.body .normal
        ⟨lc, m.upd b blk', ro⟩ ∧
    BnFields blk' o [] ∧ MemFrame m (m.upd b blk') b o := by
  intro blk'
  have hbody : Gen.tg3json__bn_zero.body =
      .store (.int IntTy.i32) (.field (.var 0) 736)
        (.const (.int IntTy.i32 0)) := rfl
  have hval : EvE Gen.prog ⟨lc, m, ro⟩
      (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
  have hst := exsBnStoreLen (ro := ro) (b := b) (o := o) (blk := blk) (ws := ws)
    (valE := .const (.int IntTy.i32 0)) (v := 0) h0 hm hf hval hro
  have hst' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_zero.body .normal
      ⟨lc, m.upd b blk', ro⟩ := by
    rw [hbody]; exact hst
  have hbf : BnFields blk' o [] := by
    have h := hf.setLen (blk := blk) (o := o) (ws := ws) (ws' := [])
      (by simp [bnCapLimbs])
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
    simpa [blk', bnLenOff] using h
  have hframe : MemFrame m (m.upd b blk') b o := by
    have hsz := hf.1.1
    have hq : o + bnLenOff + (encodeLE 4 0).length ≤ blk.length := by
      have := encodeLE_length 4 0; simp only [bnStructSize, bnLenOff] at hsz ⊢; omega
    have hhi : o + bnLenOff + (encodeLE 4 0).length ≤ o + bnStructSize := by
      have := encodeLE_length 4 0; simp only [bnStructSize, bnLenOff]; omega
    exact MemFrame.upd_splice_self hm (by simp [bnLenOff]) hhi hq
  exact ⟨hst', hbf, hframe⟩


/-! ## Trimming trailing zero limbs -/

def trimZeros : List Nat → List Nat
  | [] => []
  | w :: ws => if trimZeros ws = [] ∧ w = 0 then [] else w :: trimZeros ws

theorem trimZeros_append_zero (ws : List Nat) :
    trimZeros (ws ++ [0]) = trimZeros ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, trimZeros, ih]

theorem trimZeros_eq_of_append_ne_zero {ps : List Nat} {v : Nat} (hv : v ≠ 0) :
    trimZeros (ps ++ [v]) = ps ++ [v] := by
  induction ps with
  | nil => simp [trimZeros, hv]
  | cons w ps ih =>
    simp only [List.cons_append, trimZeros, ih]
    have hne : ps ++ [v] ≠ [] := by simp
    simp [hne]

theorem trimZeros_idem (ws : List Nat) :
    trimZeros (trimZeros ws) = trimZeros ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hstep : trimZeros (w :: ws) =
        if trimZeros ws = [] ∧ w = 0 then [] else w :: trimZeros ws := rfl
    rw [hstep]
    by_cases h : trimZeros ws = [] ∧ w = 0
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      have hstep2 : trimZeros (w :: trimZeros ws) =
          if trimZeros (trimZeros ws) = [] ∧ w = 0 then [] else w :: trimZeros (trimZeros ws) := rfl
      rw [hstep2, ih, if_neg h]

theorem bnVal_trimZeros (ws : List Nat) : bnVal (trimZeros ws) = bnVal ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hstep : trimZeros (w :: ws) =
        if trimZeros ws = [] ∧ w = 0 then [] else w :: trimZeros ws := rfl
    rw [hstep]
    by_cases h : trimZeros ws = [] ∧ w = 0
    · rw [if_pos h]
      have hb : bnVal ws = 0 := by
        rw [← ih, h.1]; rfl
      simp [bnVal_cons, hb, h.2]
    · rw [if_neg h]
      simp [bnVal_cons, ih]

theorem bnCanon_nil : BnCanon [] := by simp [BnCanon]

theorem bnCanon_append_single {ws : List Nat} {v : Nat} (hv : v ≠ 0) :
    BnCanon (ws ++ [v]) := by
  simp [BnCanon, hv]

theorem trimZeros_canon (ws : List Nat) : BnCanon (trimZeros ws) := by
  induction ws with
  | nil => exact bnCanon_nil
  | cons w ws ih =>
    have hstep : trimZeros (w :: ws) =
        if trimZeros ws = [] ∧ w = 0 then [] else w :: trimZeros ws := rfl
    rw [hstep]
    by_cases h : trimZeros ws = [] ∧ w = 0
    · rw [if_pos h]; exact bnCanon_nil
    · rw [if_neg h]
      by_cases ht : trimZeros ws = []
      · have hw : w ≠ 0 := by intro hw; exact h ⟨ht, hw⟩
        have hsingle : BnCanon [w] := by simpa using bnCanon_append_single (ws := []) hw
        rwa [show w :: trimZeros ws = [w] by simp [ht]]
      · show (w :: trimZeros ws).getLast? ≠ some 0
        rw [List.getLast?_cons_of_ne_nil ht]
        exact ih

/-- Disjointness of two bignum structs in memory. -/
def BnDisj (b1 o1 b2 o2 : Nat) : Prop :=
  b1 ≠ b2 ∨ o1 + bnStructSize ≤ o2 ∨ o2 + bnStructSize ≤ o1

theorem BnAt.preserve {m m' : Mem} {b o b' o' : Nat} {ws : List Nat}
    (h : BnAt m b' o' ws) (hf : MemFrame m m' b o) (hd : BnDisj b o b' o') :
    BnAt m' b' o' ws := by
  refine BnAt.of_memFrame h hf ?_
  rcases hd with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

/-- Number of significant bits in one 32-bit limb (0 for 0). -/
def wordBitLen (w : Nat) : Nat := if w = 0 then 0 else Nat.log2 w + 1

/-- The bit length computed by `tg3json__bn_bitlen`. -/
def bnBitLen (ws : List Nat) : Nat :=
  match ws.getLast? with
  | none => 0
  | some w => (ws.length - 1) * 32 + wordBitLen w

/-- Bit length of a `uint64_t` value. -/
def u64BitLen (v : Nat) : Nat := if v = 0 then 0 else Nat.log2 v + 1

/-- Lexicographic comparison from the most significant limb downward. -/
def cmpLimbsDown : List Nat → List Nat → Nat
  | x :: xs, y :: ys => if x < y then 4294967295 else if x > y then 1 else cmpLimbsDown xs ys
  | _, _ => 0

/-- The comparison value computed by `tg3json__bn_cmp` (-1 wrapped as i32). -/
def bnCmpVal (a b : List Nat) : Nat :=
  if a.length < b.length then 4294967295
  else if a.length > b.length then 1
  else cmpLimbsDown a.reverse b.reverse

/-- Capacity test used by `tg3json__bn_shl` for a nonnegative shift `k`. -/
def bnShlFits (ws : List Nat) (k : Nat) : Prop :=
  bnBitLen ws + k ≤ 5888 ∧
  ws.length + k / 32 + (if k % 32 = 0 then 0 else 1) ≤ 184

/-! ## `tg3json__bn_norm` -/

def bnLenExpr : Expr := .load (.int IntTy.i32) (.field (.var 0) 736)

def bnNormIdxExpr : Expr :=
  .bin .sub (some IntTy.i32) bnLenExpr (.const (.int IntTy.i32 1))

def bnNormCond : Expr :=
  .land (.bin .gt (some IntTy.i32) bnLenExpr (.const (.int IntTy.i32 0)))
    (.bin .eq (some IntTy.u32)
      (.load (.int IntTy.u32) (.index (.field (.var 0) 0) bnNormIdxExpr 4))
      (.const (.int IntTy.u32 0)))

def bnNormDecr : Expr :=
  .cast IntTy.i32 (.bin .sub (some IntTy.i32)
    (.cast IntTy.i32 bnLenExpr)
    (.cast IntTy.i32 (.const (.int IntTy.i32 1))))

def bnNormStore : Stmt := .store (.int IntTy.i32) (.field (.var 0) 736) bnNormDecr

theorem bn_norm_loop_eq :
    Gen.tg3json__bn_norm_loop0 = .loop (.ite bnNormCond bnNormStore .brk) .skip := rfl

theorem bn_norm_body_eq : Gen.tg3json__bn_norm.body = Gen.tg3json__bn_norm_loop0 := rfl

theorem evBnNormIdx {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) (hpos : 0 < ws.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ bnNormIdxExpr (.int IntTy.i32 (ws.length - 1)) := by
  have hlen := evBnLen736 (ro := ro) h0 hm hf
  exact EvE.bin hlen (EvE.const (.int IntTy.i32 1))
    (bnEvalBin_sub_i32 ws.length 1 (bnLenLtHalf hf.1.2.1) (by decide) (by omega))

theorem evBnNormDecr {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) (hpos : 0 < ws.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ bnNormDecr (.int IntTy.i32 (ws.length - 1)) := by
  have hlen := evBnLen736 (ro := ro) h0 hm hf
  have hn := bnLenLtHalf hf.1.2.1
  have hca : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 bnLenExpr)
      (.int IntTy.i32 ws.length) :=
    EvE.cast hlen (evalCast_i32_i32_lt ws.length hn)
  have h1 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 1) :=
    EvE.cast (EvE.const (.int IntTy.i32 1)) (evalCast_i32_i32_lt 1 (by decide))
  have hsub : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .sub (some IntTy.i32) (.cast IntTy.i32 bnLenExpr)
        (.cast IntTy.i32 (.const (.int IntTy.i32 1))))
      (.int IntTy.i32 (ws.length - 1)) :=
    EvE.bin hca h1 (bnEvalBin_sub_i32 ws.length 1 hn (by decide) (by omega))
  exact EvE.cast hsub (evalCast_i32_i32_lt (ws.length - 1) (by omega))

theorem evBnNormCond_pos {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) (hpos : 0 < ws.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ bnNormCond
      (boolVal (decide (ws[ws.length - 1] = 0))) := by
  have hlen := evBnLen736 (ro := ro) h0 hm hf
  have hn := bnLenLtHalf hf.1.2.1
  have hgt := EvE.bin hlen (EvE.const (.int IntTy.i32 0))
    (bnEvalBin_gt_i32_zero ws.length hn)
  have hgtT : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .gt (some IntTy.i32) bnLenExpr (.const (.int IntTy.i32 0)))
      (boolVal true) := by
    have hpos' : ws.length > 0 := hpos
    simpa [bnLenExpr, hpos'] using hgt
  have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
    evBnBase h0 hm hf.1.1
  have hidx := evBnNormIdx (ro := ro) h0 hm hf hpos
  have hk : ws.length - 1 < ws.length := by omega
  have hload := evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := bnNormIdxExpr)
    hm hf hbase hidx hk
  have heq := EvE.bin hload (EvE.const (.int IntTy.u32 0))
    (evalBin_eq_u32 (ws[ws.length - 1]) 0 (hf.1.2.2.1 _ hk) (by decide))
  have hland := EvE.land_true hgtT (truthy_boolVal true) heq
    (truthy_boolVal (decide (ws[ws.length - 1] = 0)))
  simpa [bnNormCond, bnLenExpr] using hland

theorem evBnNormCond_nil {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat} {blk : Block}
    {ws : List Nat} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hf : BnFields blk o ws) (hlen0 : ws.length = 0) :
    EvE Gen.prog ⟨lc, m, ro⟩ bnNormCond (boolVal false) := by
  have hlen := evBnLen736 (ro := ro) h0 hm hf
  have hn := bnLenLtHalf hf.1.2.1
  have hgt := EvE.bin hlen (EvE.const (.int IntTy.i32 0))
    (bnEvalBin_gt_i32_zero ws.length hn)
  have hgtF : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .gt (some IntTy.i32) bnLenExpr (.const (.int IntTy.i32 0)))
      (boolVal false) := by
    simpa [bnLenExpr, hlen0] using hgt
  exact EvE.land_false hgtF (truthy_boolVal false)

theorem boltz_norm_dropLast (ws : List Nat) (hpos : 0 < ws.length)
    (hlast : ws[ws.length - 1] = 0) :
    trimZeros ws = trimZeros ws.dropLast := by
  have hne : ws ≠ [] := by intro h; subst h; simp at hpos
  have hlastEq : ws.getLast hne = ws[ws.length - 1] := List.getLast_eq_getElem hne
  have hdecomp : ws.dropLast ++ [ws.getLast hne] = ws := List.dropLast_concat_getLast hne
  have hws : ws.dropLast ++ [0] = ws := by
    have h := hdecomp
    rw [hlastEq, hlast] at h
    exact h
  have h1 : trimZeros ws = trimZeros (ws.dropLast ++ [0]) := by
    rw [show ws.dropLast ++ [0] = ws from hws]
  rw [h1]
  exact trimZeros_append_zero ws.dropLast

theorem bn_norm_loop_correct
    (ro : Bool) (b o : Nat) (hro : ro = false) (ws0 : List Nat) (orig : Mem) :
    ∀ (fuel : Nat) (lc : Locals) (m : Mem) (blk : Block) (ws : List Nat),
      ws.length ≤ fuel → lc 0 = some (.ptr b o) → m b = some blk →
      BnFields blk o ws → trimZeros ws = trimZeros ws0 →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm_loop0 .normal
          ⟨lc', m', ro⟩ ∧ lc' = lc ∧
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (trimZeros ws0) ∧
          MemFrame orig m' b o := by
  intro fuel
  induction fuel with
  | zero =>
    intro lc m blk ws hlen h0 hm hf htrim hfrm
    have hws0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    have htrim'l : trimZeros ws0 = [] := by
      rw [← htrim, hws0]; rfl
    have hcond := evBnNormCond_nil (ro := ro) h0 hm hf (by simpa [hws0])
    have hbrk : ExS Gen.prog ⟨lc, m, ro⟩ (.ite bnNormCond bnNormStore .brk) .brk
        ⟨lc, m, ro⟩ :=
      ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm_loop0 .normal
        ⟨lc, m, ro⟩ := by
      rw [bn_norm_loop_eq]
      exact ExS.loop_brk hbrk
    refine ⟨lc, m, hloop, rfl, blk, hm, ?_, hfrm⟩
    rw [htrim'l]
    simpa [hws0] using hf
  | succ f ih =>
    intro lc m blk ws hlen h0 hm hf htrim hfrm
    by_cases hpos : 0 < ws.length
    · have hcond := evBnNormCond_pos (ro := ro) h0 hm hf hpos
      by_cases hlast0 : ws[ws.length - 1] = 0
      · have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ bnNormCond (boolVal true) := by
          have := hcond
          rw [hlast0] at this
          simpa using this
        have hdecr := evBnNormDecr (ro := ro) h0 hm hf hpos
        have hstore : ExS Gen.prog ⟨lc, m, ro⟩ bnNormStore .normal
            ⟨lc, m.upd b (splice blk (o + bnLenOff) (encodeLE 4 (ws.length - 1))), ro⟩ :=
          exsBnStoreLen (ro := ro) h0 hm hf hdecr hro
        let m1 := m.upd b (splice blk (o + bnLenOff) (encodeLE 4 (ws.length - 1)))
        have hbody : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite bnNormCond bnNormStore .brk) .normal ⟨lc, m1, ro⟩ :=
          ExS.ite (bc := true) hcondT (truthy_boolVal true) hstore
        have hdrop_len : ws.dropLast.length = ws.length - 1 := List.length_dropLast
        have hf1 : BnFields (splice blk (o + bnLenOff) (encodeLE 4 (ws.length - 1))) o
            ws.dropLast := by
          have h := hf.setLen (blk := blk) (o := o) (ws := ws) (ws' := ws.dropLast)
            (by rw [hdrop_len]; have := hf.1.2.1; simp only [bnCapLimbs] at this ⊢; omega)
            (by
              intro i hi
              rw [List.getElem_dropLast hi]
              exact hf.1.2.2.1 i (by omega))
            (by
              intro i hi
              rw [List.getElem_dropLast hi]
              have hlt : i < ws.length := by omega
              exact ⟨hlt, rfl⟩)
          have heq : (ws.dropLast).length = ws.length - 1 := hdrop_len
          rw [heq] at h
          exact h
        have hm1 : m1 b = some (splice blk (o + bnLenOff) (encodeLE 4 (ws.length - 1))) :=
          Mem.upd_same m b _
        have htrim1 : trimZeros ws.dropLast = trimZeros ws0 := by
          rw [← htrim]
          exact (boltz_norm_dropLast ws hpos hlast0).symm
        have hlen1 : ws.dropLast.length ≤ f := by
          rw [hdrop_len]; omega
        have hqlen : (o + bnLenOff) + (encodeLE 4 (ws.length - 1)).length ≤ blk.length := by
          have hle := encodeLE_length 4 (ws.length - 1)
          have hs := hf.1.1
          simp only [bnStructSize, bnLenOff] at hs ⊢
          omega
        have hhi : (o + bnLenOff) + (encodeLE 4 (ws.length - 1)).length ≤ o + bnStructSize := by
          have hle := encodeLE_length 4 (ws.length - 1)
          simp only [bnStructSize, bnLenOff]; omega
        have hfrm1 : MemFrame orig m1 b o := by
          have h := hfrm.upd_splice (b := b) (o := o) (q := o + bnLenOff)
            (blk' := blk) (bs := encodeLE 4 (ws.length - 1))
            (by simp [bnLenOff]) hhi hm hqlen
          simpa [m1] using h
        obtain ⟨lc', m', hloop, hlceq, blk', hm', hbf', hfr'⟩ :=
          ih lc m1 (splice blk (o + bnLenOff) (encodeLE 4 (ws.length - 1)))
            ws.dropLast hlen1 h0 hm1 hf1 htrim1 hfrm1
        have hloop0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm_loop0 .normal
            ⟨lc', m', ro⟩ := by
          rw [bn_norm_loop_eq]
          exact ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop
        exact ⟨lc', m', hloop0, hlceq, blk', hm', hbf', hfr'⟩
      · have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ bnNormCond (boolVal false) := by
          have := hcond
          simp [hlast0] at this
          exact this
        have hbrk : ExS Gen.prog ⟨lc, m, ro⟩ (.ite bnNormCond bnNormStore .brk) .brk
            ⟨lc, m, ro⟩ :=
          ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm_loop0 .normal
            ⟨lc, m, ro⟩ := by
          rw [bn_norm_loop_eq]
          exact ExS.loop_brk hbrk
        have hne : ws ≠ [] := by intro h; subst h; simp at hpos
        have hlastEq : ws.getLast hne = ws[ws.length - 1] := List.getLast_eq_getElem hne
        have hdecomp : ws.dropLast ++ [ws.getLast hne] = ws := List.dropLast_concat_getLast hne
        have htrimself : trimZeros ws = ws := by
          have hv : ws.getLast hne ≠ 0 := by rw [hlastEq]; exact hlast0
          have h2 : trimZeros ws = trimZeros (ws.dropLast ++ [ws.getLast hne]) := by
            rw [show ws.dropLast ++ [ws.getLast hne] = ws from hdecomp]
          rw [h2, trimZeros_eq_of_append_ne_zero hv, hdecomp]
        have hwsEq : ws = trimZeros ws0 := by
          rw [← htrimself]; exact htrim
        refine ⟨lc, m, hloop, rfl, blk, hm, ?_, hfrm⟩
        rw [← hwsEq]; exact hf
    · have hlen0 : ws.length = 0 := by omega
      have hws0 : ws = [] := List.eq_nil_of_length_eq_zero hlen0
      have hcond := evBnNormCond_nil (ro := ro) h0 hm hf hlen0
      have hbrk : ExS Gen.prog ⟨lc, m, ro⟩ (.ite bnNormCond bnNormStore .brk) .brk
          ⟨lc, m, ro⟩ :=
        ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [bn_norm_loop_eq]
        exact ExS.loop_brk hbrk
      have htrim'l : trimZeros ws0 = [] := by
        rw [← htrim, hws0]; rfl
      refine ⟨lc, m, hloop, rfl, blk, hm, ?_, hfrm⟩
      rw [htrim'l]
      simpa [hws0] using hf

theorem tg3json__bn_norm_core
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (blk : Block) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hf : BnFields blk o ws)
    (hro : ro = false) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm.body .normal
        ⟨lc', m', ro⟩ ∧ lc' = lc ∧
      ∃ blk', m' b = some blk' ∧ BnFields blk' o (trimZeros ws) ∧
        bnVal (trimZeros ws) = bnVal ws ∧ MemFrame m m' b o := by
  obtain ⟨lc', m', hloop, hlceq, blk', hm', hbf', hfrm'⟩ :=
    bn_norm_loop_correct ro b o hro ws m ws.length lc m blk ws (Nat.le_refl _) h0 hm hf rfl
      (MemFrame.refl m b o)
  refine ⟨lc', m', ?_, hlceq, blk', hm', hbf', bnVal_trimZeros ws, hfrm'⟩
  rw [bn_norm_body_eq]
  exact hloop


theorem BnAt.mk' {m : Mem} {b o : Nat} {ws : List Nat} {blk : Block}
    (hm : m b = some blk) (hf : BnFields blk o ws) (hc : BnCanon ws) :
    BnAt m b o ws := ⟨blk, hm, hf, hc⟩

theorem tg3json__bn_zero_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hAt : BnAt m b o ws) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_zero.body .normal
        ⟨lc, m', ro⟩ ∧ BnAt m' b o [] ∧ MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, _⟩
  obtain ⟨hEx, hbf, hfr⟩ := tg3json__bn_zero_core lc m ro b o blk ws h0 hm hf hro
  refine ⟨m.upd b (splice blk (o + bnLenOff) (encodeLE 4 0)), ?_, ?_, hfr⟩
  · exact hEx
  · exact ⟨splice blk (o + bnLenOff) (encodeLE 4 0), Mem.upd_same m b _, hbf, bnCanon_nil⟩

theorem tg3json__bn_norm_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hAt : BnAt m b o ws) (hro : ro = false) :
    ∃ m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_norm.body .normal
        ⟨lc, m', ro⟩ ∧ BnAt m' b o (trimZeros ws) ∧
        bnVal (trimZeros ws) = bnVal ws ∧ MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, _⟩
  obtain ⟨lc', m', hEx, hlceq, blk', hm', hbf', hval, hfr⟩ :=
    tg3json__bn_norm_core lc m ro b o blk ws h0 hm hf hro
  refine ⟨m', ?_, ⟨blk', hm', hbf', trimZeros_canon ws⟩, hval, hfr⟩
  simpa [hlceq] using hEx


/-! ## `tg3json__bn_copy` -/

def bnIncExpr (j : Nat) : Expr :=
  .cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var j))
    (.const (.int IntTy.i32 1)))

theorem evI32AddOne {lc : Locals} {m : Mem} {ro : Bool} {j i : Nat}
    (hj : lc j = some (.int IntTy.i32 i)) (hi : i < 2147483647) :
    EvE Gen.prog ⟨lc, m, ro⟩ (bnIncExpr j) (.int IntTy.i32 (i + 1)) := by
  have hi31 : i < 2147483648 := by omega
  have hi1 : i + 1 < 2147483648 := by omega
  have hc1 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var j))
      (.int IntTy.i32 i) :=
    EvE.cast (EvE.var hj) (evalCast_i32_i32_lt i hi31)
  have hk : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.i32 1))
      (.int IntTy.i32 1) :=
    EvE.const (.int IntTy.i32 1)
  have hadd : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var j))
        (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (i + 1)) :=
    EvE.bin hc1 hk (bnEvalBin_add_i32 i 1 hi31 (by decide) hi1)
  exact EvE.cast hadd (evalCast_i32_i32_lt (i + 1) hi1)

def bnCopyCond : Expr :=
  .bin .lt (some IntTy.i32) (.var 2) (.load (.int IntTy.i32) (.field (.var 1) 736))

def bnCopyStoreLimb : Stmt :=
  .store (.int IntTy.u32)
    (.index (.field (.var 0) 0) (.var 2) 4)
    (.load (.int IntTy.u32) (.index (.field (.var 1) 0) (.var 2) 4))

def bnCopyLoopBody : Stmt := .ite bnCopyCond bnCopyStoreLimb .brk

def bnCopyStep : Stmt := .set 2 (bnIncExpr 2)

def bnCopyStoreLen : Stmt :=
  .store (.int IntTy.i32) (.field (.var 0) 736)
    (.load (.int IntTy.i32) (.field (.var 1) 736))

theorem bn_copy_loop_eq : Gen.tg3json__bn_copy_loop0 =
    .loop bnCopyLoopBody bnCopyStep := rfl

theorem bn_copy_body_eq : Gen.tg3json__bn_copy.body =
    .seq (.seq (.set 2 (.const (.int IntTy.i32 0))) Gen.tg3json__bn_copy_loop0)
      bnCopyStoreLen := rfl

theorem bn_copy_loop_correct
    (ro : Bool) (bd od bs os : Nat) (ws : List Nat) (orig : Mem)
    (hro : ro = false) (hdisj : BnDisj bd od bs os) :
    ∀ (fuel : Nat) (lc : Locals) (m : Mem) (blk : Block) (i : Nat),
      ws.length - i ≤ fuel →
      i ≤ ws.length → i < 2147483648 →
      lc 0 = some (.ptr bd od) →
      lc 1 = some (.ptr bs os) →
      lc 2 = some (.int IntTy.i32 i) →
      m bd = some blk →
      od + bnStructSize ≤ blk.length →
      (∀ j (hj : j < ws.length), j < i → Fld32 blk (od + 4 * j) ws[j]) →
      BnAt m bs os ws →
      MemFrame orig m bd od →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy_loop0 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr bd od) ∧ lc' 1 = some (.ptr bs os) ∧
        lc' 2 = some (.int IntTy.i32 ws.length) ∧
        ∃ blk', m' bd = some blk' ∧ od + bnStructSize ≤ blk'.length ∧
          (∀ j (hj : j < ws.length), Fld32 blk' (od + 4 * j) ws[j]) ∧
          BnAt m' bs os ws ∧ MemFrame orig m' bd od := by
  intro fuel
  induction fuel with
  | zero =>
    intro lc m blk i hfuel hile hi31 h0 h1 h2 hm hsize hlimb hSrc hfrm
    have hiEq : i = ws.length := by omega
    subst i
    obtain ⟨blkS, hmS, hfS, hcanonS⟩ := hSrc
    have hSrcR : BnAt m bs os ws := ⟨blkS, hmS, hfS, hcanonS⟩
    have hlenE := evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
    have hlen31 := bnLenLtHalf hfS.1.2.1
    have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
      hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
    have hnot : ¬ (ws.length < ws.length) := by omega
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ bnCopyCond (boolVal false) := by
      simpa [bnCopyCond, hnot] using hcmp
    have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ bnCopyLoopBody .brk ⟨lc, m, ro⟩ := by
      unfold bnCopyLoopBody
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy_loop0 .normal
        ⟨lc, m, ro⟩ := by
      rw [bn_copy_loop_eq]
      exact ExS.loop_brk hbodyBrk
    have hlimbFull : ∀ j (hj : j < ws.length), Fld32 blk (od + 4 * j) ws[j] := by
      intro j hj
      exact hlimb j hj (by omega)
    exact ⟨lc, m, hloop, h0, h1, h2, blk, hm, hsize, hlimbFull, hSrcR, hfrm⟩
  | succ f ih =>
    intro lc m blk i hfuel hile hi31 h0 h1 h2 hm hsize hlimb hSrc hfrm
    by_cases hlt : i < ws.length
    · obtain ⟨blkS, hmS, hfS, hcanonS⟩ := hSrc
      have hSrcR : BnAt m bs os ws := ⟨blkS, hmS, hfS, hcanonS⟩
      have hlenE := evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
      have hlen31 := bnLenLtHalf hfS.1.2.1
      have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
        hlenE (evalBin_lt_i32_small i ws.length hi31 hlen31)
      have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ bnCopyCond (boolVal true) := by
        have hlt' : i < ws.length := hlt
        simpa [bnCopyCond, hlt'] using hcmp
      -- source limb
      have hbaseS : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
        evBnBaseVar h1 hmS hfS.1.1
      have hloadVal : EvE Gen.prog ⟨lc, m, ro⟩
          (.load (.int IntTy.u32) (.index (.field (.var 1) 0) (.var 2) 4))
          (.int IntTy.u32 ws[i]) :=
        evBnLimb (ro := ro) (base := .field (.var 1) 0) (idxE := .var 2)
          hmS hfS hbaseS (EvE.var h2) hlt
      -- destination address
      have hbaseD : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr bd od) :=
        evBnBaseVar h0 hm hsize
      have hlen184 : ws.length ≤ 184 := by
        simpa [bnCapLimbs] using hfS.1.2.1
      have hbnd : od + 4 * i ≤ blk.length := by
        have hs := hsize; simp only [bnStructSize] at hs
        omega
      have hq : od + 4 * i + 4 ≤ blk.length := by
        have hs := hsize; simp only [bnStructSize] at hs
        omega
      have hptrD : EvE Gen.prog ⟨lc, m, ro⟩
          (.index (.field (.var 0) 0) (.var 2) 4) (.ptr bd (od + 4 * i)) :=
        evIndexI32_4 hbaseD (EvE.var h2) hi31 hm hbnd
      let blk1 := splice blk (od + 4 * i) (encodeLE 4 ws[i])
      let m1 := m.upd bd blk1
      have hstore : ExS Gen.prog ⟨lc, m, ro⟩ bnCopyStoreLimb .normal ⟨lc, m1, ro⟩ := by
        have h := exsStoreU32At hptrD hloadVal hro hm hq
        simpa [bnCopyStoreLimb, m1, blk1] using h
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ bnCopyLoopBody .normal ⟨lc, m1, ro⟩ := by
        unfold bnCopyLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hstore
      have hqlen : (od + 4 * i) + (encodeLE 4 ws[i]).length ≤ blk.length := by
        have hle := encodeLE_length 4 ws[i]
        omega
      have hsize1 : od + bnStructSize ≤ blk1.length := by
        have hl : blk1.length = blk.length := splice_length blk (od + 4 * i) (encodeLE 4 ws[i]) hqlen
        omega
      have hm1 : m1 bd = some blk1 := by simp [m1]
      have hlimb1 : ∀ j (hj : j < ws.length), j < i + 1 →
          Fld32 blk1 (od + 4 * j) ws[j] := by
        intro j hj hjlt1
        by_cases hji : j = i
        · subst j
          exact Fld32.splice_same (blk := blk) (o := od + 4 * i) (v := ws[i])
            (by omega) (hfS.1.2.2.1 i hlt)
        · have hjlt : j < i := by omega
          have hdisjlimb : od + 4 * j + 4 ≤ od + 4 * i ∨
              od + 4 * i + (encodeLE 4 ws[i]).length ≤ od + 4 * j := by
            have hle := encodeLE_length 4 ws[i]
            left; omega
          exact (hlimb j hj hjlt).splice_other hqlen hdisjlimb
      have hlo : od ≤ od + 4 * i := by omega
      have hhi : (od + 4 * i) + (encodeLE 4 ws[i]).length ≤ od + bnStructSize := by
        have hle := encodeLE_length 4 ws[i]
        simp only [bnStructSize]
        omega
      have hfrm1 : MemFrame orig m1 bd od := by
        have h := hfrm.upd_splice (b := bd) (o := od) (q := od + 4 * i)
          (blk' := blk) (bs := encodeLE 4 ws[i]) hlo hhi hm hqlen
        simpa [m1, blk1] using h
      have hfrmStep : MemFrame m m1 bd od := by
        have h := (MemFrame.refl m bd od).upd_splice (b := bd) (o := od) (q := od + 4 * i)
          (blk' := blk) (bs := encodeLE 4 ws[i]) hlo hhi hm hqlen
        simpa [m1, blk1] using h
      have hSrc1 : BnAt m1 bs os ws := hSrcR.preserve hfrmStep hdisj
      have hstepEv : EvE Gen.prog ⟨lc, m1, ro⟩ (bnIncExpr 2) (.int IntTy.i32 (i + 1)) :=
        evI32AddOne (m := m1) (ro := ro) (j := 2) h2 (by omega)
      have hstepExs : ExS Gen.prog ⟨lc, m1, ro⟩ bnCopyStep .normal
          ⟨lc.upd 2 (.int IntTy.i32 (i + 1)), m1, ro⟩ := by
        unfold bnCopyStep
        exact ExS.set hstepEv
      let lc1 := lc.upd 2 (.int IntTy.i32 (i + 1))
      have h0' : lc1 0 = some (.ptr bd od) := by
        simp [lc1, Locals.upd, h0]
      have h1' : lc1 1 = some (.ptr bs os) := by
        simp [lc1, Locals.upd, h1]
      have h2' : lc1 2 = some (.int IntTy.i32 (i + 1)) := by
        simp [lc1, Locals.upd]
      have hlen1 : ws.length - (i + 1) ≤ f := by omega
      have hi1le : i + 1 ≤ ws.length := by omega
      have hi1lt : i + 1 < 2147483648 := by omega
      obtain ⟨lc', m', hloop, h0'', h1'', h2'', blk', hm', hsize', hlimb', hSrc', hfrm'⟩ :=
        ih lc1 m1 blk1 (i + 1) hlen1 hi1le hi1lt h0' h1' h2' hm1 hsize1 hlimb1 hSrc1 hfrm1
      have hloopExs : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy_loop0 .normal
          ⟨lc', m', ro⟩ := by
        rw [bn_copy_loop_eq]
        refine ExS.loop_next hbody (Or.inl rfl) ?_ hloop
        simpa [lc1] using hstepExs
      exact ⟨lc', m', hloopExs, h0'', h1'', h2'', blk', hm', hsize', hlimb', hSrc', hfrm'⟩
    · have hiEq : i = ws.length := by omega
      subst i
      obtain ⟨blkS, hmS, hfS, hcanonS⟩ := hSrc
      have hSrcR : BnAt m bs os ws := ⟨blkS, hmS, hfS, hcanonS⟩
      have hlenE := evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
      have hlen31 := bnLenLtHalf hfS.1.2.1
      have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
        hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
      have hnot : ¬ (ws.length < ws.length) := by omega
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ bnCopyCond (boolVal false) := by
        simpa [bnCopyCond, hnot] using hcmp
      have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ bnCopyLoopBody .brk ⟨lc, m, ro⟩ := by
        unfold bnCopyLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [bn_copy_loop_eq]
        exact ExS.loop_brk hbodyBrk
      have hlimbFull : ∀ j (hj : j < ws.length), Fld32 blk (od + 4 * j) ws[j] := by
        intro j hj
        exact hlimb j hj (by omega)
      exact ⟨lc, m, hloop, h0, h1, h2, blk, hm, hsize, hlimbFull, hSrcR, hfrm⟩

theorem tg3json__bn_copy_correct
    (lc : Locals) (m : Mem) (ro : Bool) (bd od bs os : Nat) (wd ws : List Nat)
    (h0 : lc 0 = some (.ptr bd od)) (h1 : lc 1 = some (.ptr bs os))
    (hD : BnAt m bd od wd) (hS : BnAt m bs os ws)
    (hdisj : BnDisj bd od bs os) (hro : ro = false) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy.body .normal
        ⟨lc', m', ro⟩ ∧ BnAt m' bd od ws ∧ BnAt m' bs os ws ∧ MemFrame m m' bd od := by
  rcases hD with ⟨blkD, hmD, hfD, hcanonD⟩
  let lc0 := lc.upd 2 (.int IntTy.i32 0)
  have hset0 : ExS Gen.prog ⟨lc, m, ro⟩ (.set 2 (.const (.int IntTy.i32 0))) .normal
      ⟨lc0, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.i32 0))
  have h0c : lc0 0 = some (.ptr bd od) := by simp [lc0, Locals.upd, h0]
  have h1c : lc0 1 = some (.ptr bs os) := by simp [lc0, Locals.upd, h1]
  have h2c : lc0 2 = some (.int IntTy.i32 0) := by simp [lc0, Locals.upd]
  obtain ⟨lc', m', hloop, h0', h1', h2', blk', hm', hsize', hlimb', hSrc', hfrm'⟩ :=
    bn_copy_loop_correct ro bd od bs os ws m hro hdisj ws.length lc0 m blkD 0
      (by simpa using Nat.le_refl ws.length) (Nat.zero_le _) (by decide)
      h0c h1c h2c hmD hfD.1.1 (by intro j hj hji; omega) hS (MemFrame.refl m bd od)
  obtain ⟨blkS', hmS', hfS', hcanonS'⟩ := hSrc'
  have hSrcAt' : BnAt m' bs os ws := ⟨blkS', hmS', hfS', hcanonS'⟩
  -- final length store
  have hsz := hsize'
  have haddr : EvE Gen.prog ⟨lc', m', ro⟩ (.field (.var 0) 736) (.ptr bd (od + 736)) := by
    have h := evFieldPtr lc' m' ro 0 bd od blk' h0' hm' 736 (by
      simp only [bnStructSize] at hsz; omega)
    exact h
  have hvalLen : EvE Gen.prog ⟨lc', m', ro⟩
      (.load (.int IntTy.i32) (.field (.var 1) 736)) (.int IntTy.i32 ws.length) :=
    evBnLenVar (ro := ro) (j := 1) h1' hmS' hfS'
  have hq : od + 736 + 4 ≤ blk'.length := by
    simp only [bnStructSize] at hsz; omega
  have hstoreLen : ExS Gen.prog ⟨lc', m', ro⟩ bnCopyStoreLen .normal
      ⟨lc', m'.upd bd (splice blk' (od + 736) (encodeLE 4 ws.length)), ro⟩ := by
    have h := exsStoreI32At haddr hvalLen hro hm' hq
    simpa [bnCopyStoreLen] using h
  let blk'' := splice blk' (od + 736) (encodeLE 4 ws.length)
  let m'' := m'.upd bd blk''
  have hm'' : m'' bd = some blk'' := by simp [m'']
  have hqlenLen : (od + 736) + (encodeLE 4 ws.length).length ≤ blk'.length := by
    have hle := encodeLE_length 4 ws.length
    simp only [bnStructSize] at hsz; omega
  have hfrm'' : MemFrame m m'' bd od := by
    have hhi : (od + 736) + (encodeLE 4 ws.length).length ≤ od + bnStructSize := by
      have hle := encodeLE_length 4 ws.length
      simp only [bnStructSize]; omega
    have h := hfrm'.upd_splice (b := bd) (o := od) (q := od + 736)
      (blk' := blk') (bs := encodeLE 4 ws.length) (by omega) hhi hm' hqlenLen
    simpa [m'', blk''] using h
  have hsize'' : od + bnStructSize ≤ blk''.length := by
    have hl : blk''.length = blk'.length := splice_length blk' (od + 736)
      (encodeLE 4 ws.length) hqlenLen
    omega
  have hlen'' : ws.length ≤ bnCapLimbs := hfS'.1.2.1
  have hwords'' : ∀ i (hi : i < ws.length), ws[i] < 4294967296 := hfS'.1.2.2.1
  have hlenf'' : Fld32 blk'' (od + bnLenOff) ws.length := by
    have hq' : od + bnLenOff + 4 ≤ blk'.length := by
      have hs := hsize'; simp only [bnStructSize] at hs
      simp only [bnLenOff]; omega
    have h := Fld32.splice_same (blk := blk') (o := od + bnLenOff)
      (v := ws.length) (by simpa [bnLenOff] using hq')
      (by have := bnLen_lt_cap hlen''; exact this)
    simpa [blk'', bnLenOff] using h
  have hlimbs'' : ∀ i (hi : i < ws.length), Fld32 blk'' (od + 4 * i) ws[i] := by
    intro i hi
    have hi184 : i < 184 := by
      have := hlen''; simp only [bnCapLimbs] at this; omega
    have hdisjf : od + 4 * i + 4 ≤ od + 736 ∨
        od + 736 + (encodeLE 4 ws.length).length ≤ od + 4 * i := by
      left; omega
    have h := (hlimb' i hi).splice_other hqlenLen hdisjf
    simpa [blk'', bnLenOff] using h
  have hbf'' : BnFields blk'' od ws :=
    ⟨⟨hsize'', hlen'', hwords'', hlimbs''⟩, hlenf''⟩
  have hdst'' : BnAt m'' bd od ws := ⟨blk'', hm'', hbf'', hcanonS'⟩
  have hfrmStep2 : MemFrame m' m'' bd od := by
    have hhi : (od + 736) + (encodeLE 4 ws.length).length ≤ od + bnStructSize := by
      have hle := encodeLE_length 4 ws.length
      simp only [bnStructSize]; omega
    have h := (MemFrame.refl m' bd od).upd_splice (b := bd) (o := od) (q := od + 736)
      (blk' := blk') (bs := encodeLE 4 ws.length) (by omega) hhi hm' hqlenLen
    simpa [m'', blk''] using h
  have hsrc'' : BnAt m'' bs os ws := hSrcAt'.preserve hfrmStep2 hdisj
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_copy.body .normal
      ⟨lc', m'', ro⟩ := by
    rw [bn_copy_body_eq]
    exact ExS.seq (ExS.seq hset0 hloop) (by simpa [m'', blk''] using hstoreLen)
  exact ⟨lc', m'', hbody, hdst'', hsrc'', hfrm''⟩


/-! ## Arithmetic helper evaluations -/

theorem bnCast_u64_u32 (n : Nat) :
    evalCast IntTy.u32 (.int IntTy.u64 n) =
      .ok (.int IntTy.u32 (n % 4294967296)) := by
  simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus]

theorem bnCast_u32_u64 (n : Nat) (hn : n < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 n) = .ok (.int IntTy.u64 n) := by
  have hn64 : n < 18446744073709551616 := by omega
  simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hn64]

theorem bnCast_u64_u64 (n : Nat) (hn : n < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 n) = .ok (.int IntTy.u64 n) := by
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem bnCast_u32_u32 (n : Nat) (hn : n < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u32 n) = .ok (.int IntTy.u32 n) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem bnEvalBin_add_u64 (a b : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (hab : a + b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

theorem bnEvalBin_add_u64_mod (a b : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 ((a + b) % 18446744073709551616)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_shr_u64_32 (a : Nat) (ha : a < 18446744073709551616) :
    evalBin .shr (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.i32 32)
      = .ok (.int IntTy.u64 (a / 4294967296)) := by
  have h32 : IntTy.i32.toInt 32 = 32 := by decide
  have hsign : IntTy.u64.signed = false := rfl
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.i32,
    IntTy.toInt, IntTy.wrap, IntTy.modulus, guard, h32, hsign, ha]

theorem bnEvalBin_ne_u64 (a b : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    evalBin .ne (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_ne_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .ne (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_ne_i32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.i32.toInt a ≠ IntTy.i32.toInt b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_eq_i32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.i32.toInt a = IntTy.i32.toInt b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_le_i32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .le (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.i32.toInt a ≤ IntTy.i32.toInt b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_ge_i32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.i32.toInt a ≥ IntTy.i32.toInt b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_gt_i32' (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (IntTy.i32.toInt a > IntTy.i32.toInt b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_ge_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .ge (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (boolVal (decide (a ≥ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_lt_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .lt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (boolVal (decide (a < b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_gt_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .gt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (boolVal (decide (a > b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_eq_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .eq (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (boolVal (decide (a = b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnEvalBin_shl_u32' (a k : Nat)
    (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u32 ((a * 2 ^ k) % 4294967296)) := by
  have hk0 : IntTy.i32.toInt k = (k : Int) := by
    simp [IntTy.i32, IntTy.toInt]; omega
  have hk0n : (0 : Int) ≤ (k : Int) := by omega
  have hklt : (k : Int) < IntTy.u32.width := by simp [IntTy.u32]; omega
  have hklt' : (k : Int) < 32 := by simpa [IntTy.u32] using hklt
  have hktoNat : (IntTy.i32.toInt k).toNat = k := by
    rw [hk0]; exact Int.toNat_natCast k
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, hk0, hk0n, hklt', hktoNat, guard]

theorem bnEvalBin_shr_u32_by_i32 (a k : Nat)
    (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shr (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u32 (a / 2 ^ k)) := by
  have hk0 : IntTy.i32.toInt k = (k : Int) := by
    simp [IntTy.i32, IntTy.toInt]; omega
  have hk0n : (0 : Int) ≤ (k : Int) := by omega
  have hklt : (k : Int) < IntTy.u32.width := by simp [IntTy.u32]; omega
  have hklt' : (k : Int) < 32 := by simpa [IntTy.u32] using hklt
  have hktoNat : (IntTy.i32.toInt k).toNat = k := by
    rw [hk0]; exact Int.toNat_natCast k
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, hk0, hk0n, hklt', hktoNat, guard]

theorem bnEvalBin_bor_u32 (a b : Nat)
    (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .bor (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (Nat.lor a b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bnCast_i32_u64_zero :
    evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

theorem bnCast_i32_u32_zero :
    evalCast IntTy.u32 (.int IntTy.i32 0) = .ok (.int IntTy.u32 0) := by
  simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

/-! ## Scan specifications for `mul_small` and `add_small` -/

def mulStepState (m : Nat) (st : List Nat × Nat) (w : Nat) : List Nat × Nat :=
  let cur := w * m + st.2
  (st.1 ++ [cur % 4294967296], cur / 4294967296)

def mulScan (ws : List Nat) (m c : Nat) : List Nat × Nat :=
  ws.foldl (mulStepState m) ([], c)

def mulResult (ws : List Nat) (m : Nat) : List Nat :=
  let r := mulScan ws m 0
  if r.2 = 0 then r.1 else r.1 ++ [r.2]

abbrev mulFits (ws : List Nat) (m : Nat) : Prop :=
  (mulScan ws m 0).2 = 0 ∨ ws.length < 184

theorem mulScan_acc_val (l : List Nat) (m c : Nat) (acc : List Nat) :
    bnVal (l.foldl (mulStepState m) (acc, c)).1 +
      4294967296 ^ (acc.length + l.length) * (l.foldl (mulStepState m) (acc, c)).2 =
    bnVal acc + 4294967296 ^ acc.length * (bnVal l * m + c) := by
  induction l generalizing acc c with
  | nil => simp [bnVal]
  | cons w rest ih =>
    let lo := (w * m + c) % 4294967296
    let car := (w * m + c) / 4294967296
    have hstep : mulStepState m (acc, c) w = (acc ++ [lo], car) := rfl
    rw [List.foldl_cons, hstep]
    have h := ih car (acc ++ [lo])
    have hexp : acc.length + (w :: rest).length = (acc ++ [lo]).length + rest.length := by
      simp [lo]; omega
    rw [hexp, h]
    have hcur : w * m + c = lo + 4294967296 * car := by
      dsimp [lo, car]
      exact (Nat.mod_add_div (w * m + c) 4294967296).symm
    have hlen : (acc ++ [lo]).length = acc.length + 1 := by simp [lo]
    have hvalacc : bnVal (acc ++ [lo]) = bnVal acc + 4294967296 ^ acc.length * lo := by
      rw [bnVal_append]
      simp [bnVal_cons]
    rw [hlen, hvalacc]
    have hpow : 4294967296 ^ (acc.length + 1) = 4294967296 ^ acc.length * 4294967296 :=
      Nat.pow_succ _ _
    rw [hpow]
    simp only [bnVal_cons]
    have hcur' : (w + 4294967296 * bnVal rest) * m + c =
        lo + 4294967296 * (car + bnVal rest * m) := by
      calc
        (w + 4294967296 * bnVal rest) * m + c =
            w * m + (4294967296 * bnVal rest) * m + c := by rw [Nat.add_mul]
        _ = w * m + 4294967296 * (bnVal rest * m) + c := by rw [Nat.mul_assoc]
        _ = (w * m + c) + 4294967296 * (bnVal rest * m) := by ac_rfl
        _ = lo + 4294967296 * car + 4294967296 * (bnVal rest * m) := by rw [hcur]
        _ = lo + 4294967296 * (car + bnVal rest * m) := by
              rw [Nat.mul_add]; ac_rfl
    rw [hcur']
    rw [Nat.mul_add (4294967296 ^ acc.length) lo (4294967296 * (car + bnVal rest * m))]
    rw [← Nat.mul_assoc (4294967296 ^ acc.length) 4294967296 (car + bnVal rest * m)]
    ac_rfl

def addStepState (st : List Nat × Nat) (w : Nat) : List Nat × Nat :=
  let cur := w + st.2
  (st.1 ++ [cur % 4294967296], cur / 4294967296)

def addScan (ws : List Nat) (c : Nat) : List Nat × Nat :=
  ws.foldl addStepState ([], c)

def addResult (ws : List Nat) (v : Nat) : List Nat :=
  let r := addScan ws v
  if r.2 = 0 then r.1 else r.1 ++ [r.2]

abbrev addFits (ws : List Nat) (v : Nat) : Prop :=
  (addScan ws v).2 = 0 ∨ ws.length < 184


theorem mulStepState_fst_length (m c acc w : Nat) :
    (mulStepState m ([], c) w).1.length = 1 := by simp [mulStepState]

theorem mulScan_acc_fst_length (l : List Nat) (m c : Nat) (acc : List Nat) :
    (l.foldl (mulStepState m) (acc, c)).1.length = acc.length + l.length := by
  induction l generalizing acc c with
  | nil => simp
  | cons w rest ih =>
    have hstep : mulStepState m (acc, c) w =
        (acc ++ [(w * m + c) % 4294967296], (w * m + c) / 4294967296) := rfl
    rw [List.foldl_cons, hstep, ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mulScan_fst_length (l : List Nat) (m c : Nat) :
    (mulScan l m c).1.length = l.length := by
  have h := mulScan_acc_fst_length l m c []
  simpa [mulScan] using h

theorem addScan_acc_fst_length (l : List Nat) (c : Nat) (acc : List Nat) :
    (l.foldl addStepState (acc, c)).1.length = acc.length + l.length := by
  induction l generalizing acc c with
  | nil => simp
  | cons w rest ih =>
    have hstep : addStepState (acc, c) w =
        (acc ++ [(w + c) % 4294967296], (w + c) / 4294967296) := rfl
    rw [List.foldl_cons, hstep, ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem addScan_fst_length (l : List Nat) (c : Nat) :
    (addScan l c).1.length = l.length := by
  have h := addScan_acc_fst_length l c []
  simpa [addScan] using h

theorem mulScan_take_succ {ws : List Nat} {i : Nat} (hi : i < ws.length) (m : Nat) :
    mulScan (ws.take (i + 1)) m 0 =
      ((mulScan (ws.take i) m 0).1 ++
          [(ws[i] * m + (mulScan (ws.take i) m 0).2) % 4294967296],
        (ws[i] * m + (mulScan (ws.take i) m 0).2) / 4294967296) := by
  unfold mulScan
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  simp [mulStepState]

theorem addScan_take_succ {ws : List Nat} {i : Nat} (hi : i < ws.length) (v : Nat) :
    addScan (ws.take (i + 1)) v =
      ((addScan (ws.take i) v).1 ++
          [(ws[i] + (addScan (ws.take i) v).2) % 4294967296],
        (ws[i] + (addScan (ws.take i) v).2) / 4294967296) := by
  unfold addScan
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  simp [addStepState]

def mulPref (ws : List Nat) (m i : Nat) : List Nat :=
  (mulScan (ws.take i) m 0).1 ++ ws.drop i

theorem mulPref_zero (ws : List Nat) (m : Nat) : mulPref ws m 0 = ws := by
  simp [mulPref, mulScan]

theorem mulPref_end (ws : List Nat) (m : Nat) :
    mulPref ws m ws.length = (mulScan ws m 0).1 := by
  simp [mulPref, mulScan]

theorem mulPref_length {ws : List Nat} {m i : Nat} (hi : i ≤ ws.length) :
    (mulPref ws m i).length = ws.length := by
  unfold mulPref
  rw [List.length_append, mulScan_fst_length]
  simp [List.length_take, List.length_drop]
  omega

theorem mulPref_get {ws : List Nat} {m i : Nat} (hi : i < ws.length) :
    (mulPref ws m i)[i]'(by rw [mulPref_length (Nat.le_of_lt hi)]; exact hi) = ws[i] := by
  unfold mulPref
  have hlen : (mulScan (ws.take i) m 0).1.length = i := by
    rw [mulScan_fst_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [List.getElem_append_right (by omega)]
  have heq : i - (mulScan (ws.take i) m 0).1.length = 0 := by omega
  simp only [heq]
  have hdrop : (ws.drop i)[0]'(by rw [List.length_drop]; omega) = ws[i] := by
    have h := List.getElem_drop' (xs := ws) (i := i) (j := 0) (by omega)
    simpa using h
  exact hdrop

theorem mulPref_set_succ {ws : List Nat} {m i : Nat} (hi : i < ws.length) :
    (mulPref ws m i).set i
        ((ws[i] * m + (mulScan (ws.take i) m 0).2) % 4294967296) =
      mulPref ws m (i + 1) := by
  have hleni : (mulScan (ws.take i) m 0).1.length = i := by
    rw [mulScan_fst_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlenpref : (mulPref ws m i).length = ws.length := mulPref_length (Nat.le_of_lt hi)
  have hset := List.set_eq_take_append_cons_drop (l := mulPref ws m i) (i := i)
    (a := (ws[i] * m + (mulScan (ws.take i) m 0).2) % 4294967296)
  rw [if_pos (by rw [hlenpref]; exact hi)] at hset
  have htake : (mulPref ws m i).take i = (mulScan (ws.take i) m 0).1 := by
    unfold mulPref
    exact List.take_left' hleni
  have hdrop : (mulPref ws m i).drop (i + 1) = ws.drop (i + 1) := by
    unfold mulPref
    rw [List.drop_append]
    simp [hleni, List.drop_drop]
  rw [hset, htake, hdrop]
  have hnext := mulScan_take_succ (m := m) hi
  unfold mulPref
  rw [hnext]
  simp [List.append_assoc]

theorem addPref_zero (ws : List Nat) (v : Nat) :
    (addScan (ws.take 0) v).1 ++ ws.drop 0 = ws := by
  simp [addScan]

def addPref (ws : List Nat) (v i : Nat) : List Nat :=
  (addScan (ws.take i) v).1 ++ ws.drop i

theorem addPref_length {ws : List Nat} {v i : Nat} (hi : i ≤ ws.length) :
    (addPref ws v i).length = ws.length := by
  unfold addPref
  rw [List.length_append, addScan_fst_length]
  simp [List.length_take, List.length_drop]
  omega

theorem addPref_get {ws : List Nat} {v i : Nat} (hi : i < ws.length) :
    (addPref ws v i)[i]'(by rw [addPref_length (Nat.le_of_lt hi)]; exact hi) = ws[i] := by
  unfold addPref
  have hlen : (addScan (ws.take i) v).1.length = i := by
    rw [addScan_fst_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [List.getElem_append_right (by omega)]
  have heq : i - (addScan (ws.take i) v).1.length = 0 := by omega
  simp only [heq]
  have hdrop : (ws.drop i)[0]'(by rw [List.length_drop]; omega) = ws[i] := by
    have h := List.getElem_drop' (xs := ws) (i := i) (j := 0) (by omega)
    simpa using h
  exact hdrop

theorem addPref_set_succ {ws : List Nat} {v i : Nat} (hi : i < ws.length) :
    (addPref ws v i).set i
        ((ws[i] + (addScan (ws.take i) v).2) % 4294967296) =
      addPref ws v (i + 1) := by
  have hleni : (addScan (ws.take i) v).1.length = i := by
    rw [addScan_fst_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlenpref : (addPref ws v i).length = ws.length := addPref_length (Nat.le_of_lt hi)
  have hset := List.set_eq_take_append_cons_drop (l := addPref ws v i) (i := i)
    (a := (ws[i] + (addScan (ws.take i) v).2) % 4294967296)
  rw [if_pos (by rw [hlenpref]; exact hi)] at hset
  have htake : (addPref ws v i).take i = (addScan (ws.take i) v).1 := by
    unfold addPref; exact List.take_left' hleni
  have hdrop : (addPref ws v i).drop (i + 1) = ws.drop (i + 1) := by
    unfold addPref
    rw [List.drop_append]
    simp [hleni, List.drop_drop]
  rw [hset, htake, hdrop]
  have hnext := addScan_take_succ (v := v) hi
  unfold addPref
  rw [hnext]
  simp [List.append_assoc]


theorem BnFields.spliceLimbExtendOnly {blk : Block} {o : Nat} {ws : List Nat}
    (hf : BnFields blk o ws) (hcap : ws.length < bnCapLimbs)
    (v : Nat) (hv : v < 4294967296) :
    BnFields (splice blk (o + 4 * ws.length) (encodeLE 4 v)) o ws := by
  obtain ⟨hb, hlenf⟩ := hf
  rcases hb with ⟨hsize, hlen, hwords, hlimbs⟩
  simp only [bnCapLimbs] at hcap hlen ⊢
  have hqlen : (o + 4 * ws.length) + (encodeLE 4 v).length ≤ blk.length := by
    have hle := encodeLE_length 4 v
    have hs := hsize; simp only [bnStructSize] at hs
    omega
  have hsize1 : o + bnStructSize ≤
      (splice blk (o + 4 * ws.length) (encodeLE 4 v)).length := by
    rw [splice_length _ _ _ hqlen]; exact hsize
  have hlimbs1 : ∀ i (hi : i < ws.length),
      Fld32 (splice blk (o + 4 * ws.length) (encodeLE 4 v)) (o + 4 * i) ws[i] := by
    intro i hi
    have hdisj : o + 4 * i + 4 ≤ o + 4 * ws.length ∨
        o + 4 * ws.length + (encodeLE 4 v).length ≤ o + 4 * i := by
      left; omega
    exact (hlimbs i hi).splice_other hqlen hdisj
  have hlenf1 : Fld32 (splice blk (o + 4 * ws.length) (encodeLE 4 v)) (o + bnLenOff) ws.length := by
    have hdisj : o + bnLenOff + 4 ≤ o + 4 * ws.length ∨
        o + 4 * ws.length + (encodeLE 4 v).length ≤ o + bnLenOff := by
      right
      have hle := encodeLE_length 4 v
      simp only [bnLenOff]; omega
    exact hlenf.splice_other hqlen hdisj
  exact ⟨⟨hsize1, hlen, hwords, hlimbs1⟩, hlenf1⟩

/-! ## `tg3json__bn_mul_small` -/

def mulCond : Expr :=
  .bin .lt (some IntTy.i32) (.var 3) (.load (.int IntTy.i32) (.field (.var 0) 736))

def mulLoadLimbExpr : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)

def mulCurExpr : Expr :=
  .bin .add (some IntTy.u64)
    (.bin .mul (some IntTy.u64)
      (.cast IntTy.u64 (.load (.int IntTy.u32)
        (.index (.field (.var 0) 0) (.var 3) 4)))
      (.cast IntTy.u64 (.var 1)))
    (.var 2)

def mulStoreLimbStmt : Stmt :=
  .store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)
    (.cast IntTy.u32 (.var 4))

def mulCarryStmt : Stmt :=
  .set 2 (.bin .shr (some IntTy.u64) (.var 4) (.const (.int IntTy.i32 32)))

def mulLoopBody : Stmt :=
  .ite mulCond (.seq (.set 4 mulCurExpr) (.seq mulStoreLimbStmt mulCarryStmt)) .brk

def mulLoopStep : Stmt := .set 3 (bnIncExpr 3)

theorem mul_loop_eq : Gen.tg3json__bn_mul_small_loop0 =
    .loop mulLoopBody mulLoopStep := rfl

def mulCarryNeExpr : Expr :=
  .bin .ne (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))

def mulCapCheckStmt : Stmt :=
  .ite (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
      (.const (.int IntTy.i32 184)))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip

def mulStoreExtLimbStmt : Stmt :=
  .store (.int IntTy.u32)
    (.index (.field (.var 0) 0) (.load (.int IntTy.i32) (.field (.var 0) 736)) 4)
    (.cast IntTy.u32 (.var 2))

def mulStoreLenStmt : Stmt :=
  .store (.int IntTy.i32) (.field (.var 0) 736)
    (.cast IntTy.i32 (.bin .add (some IntTy.i32)
      (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
      (.const (.int IntTy.i32 1))))

def mulExtendStmt : Stmt :=
  .seq mulCapCheckStmt (.seq mulStoreExtLimbStmt mulStoreLenStmt)

def mulTailStmt : Stmt :=
  .seq (.ite mulCarryNeExpr mulExtendStmt .skip)
    (.ret (some (.const (.int IntTy.i32 1))))

def mulBodyStmt : Stmt :=
  .seq (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.seq (.seq (.set 3 (.const (.int IntTy.i32 0))) Gen.tg3json__bn_mul_small_loop0)
      mulTailStmt)

theorem mul_body_eq : Gen.tg3json__bn_mul_small.body = mulBodyStmt := rfl

theorem bnVal_attach_mul (ws : List Nat) (m : Nat) :
    bnVal (mulScan ws m 0).1 +
      4294967296 ^ ws.length * (mulScan ws m 0).2 = bnVal ws * m := by
  have h := mulScan_acc_val ws m 0 []
  simpa [mulScan] using h

theorem mulResult_val {ws m} (hcarry : (mulScan ws m 0).2 ≠ 0) :
    bnVal (mulResult ws m) = bnVal ws * m := by
  unfold mulResult
  have hne : (mulScan ws m 0).2 ≠ 0 := hcarry
  simp [hne]
  rw [bnVal_single, mulScan_fst_length]
  have h := bnVal_attach_mul ws m
  simpa [Nat.mul_comm] using h

theorem mulResult_val_zero {ws m} (hcarry : (mulScan ws m 0).2 = 0) :
    bnVal (mulResult ws m) = bnVal ws * m := by
  unfold mulResult
  have hzero : (mulScan ws m 0).2 = 0 := hcarry
  simp [hzero]
  have h := bnVal_attach_mul ws m
  rw [hzero, Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem bn_mul_loop_correct
    (ro : Bool) (b o : Nat) (ws : List Nat) (small : Nat) (orig : Mem)
    (hro : ro = false) (hsmall : small < 4294967296) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem) (blk : Block),
      ws.length - i ≤ fuel →
      i ≤ ws.length → i < 2147483648 →
      lc 0 = some (.ptr b o) →
      lc 1 = some (.int IntTy.u32 small) →
      lc 2 = some (.int IntTy.u64 (mulScan (ws.take i) small 0).2) →
      lc 3 = some (.int IntTy.i32 i) →
      (mulScan (ws.take i) small 0).2 < 4294967296 →
      m b = some blk →
      BnFields blk o (mulPref ws small i) →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small_loop0 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧ lc' 1 = some (.int IntTy.u32 small) ∧
        lc' 2 = some (.int IntTy.u64 (mulScan ws small 0).2) ∧
        lc' 3 = some (.int IntTy.i32 ws.length) ∧
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (mulScan ws small 0).1 ∧
          MemFrame orig m' b o ∧ (mulScan ws small 0).2 < 4294967296 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m blk hfuel hile hi31 h0 h1 h2 h3 hcarry hm hf hfrm
    have hiEq : i = ws.length := by omega
    subst i
    have hprefEq : mulPref ws small ws.length = (mulScan ws small 0).1 := mulPref_end ws small
    have htakeEq : ws.take ws.length = ws := by simp
    have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
    have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.int IntTy.i32 ws.length) := by
      have hprefLen : (mulPref ws small ws.length).length = ws.length := by
        rw [mulPref_length (Nat.le_refl _)]
      simpa [hprefLen] using hlenE0
    have hlen31 : ws.length < 2147483648 := by
      have := hf.1.2.1; simp only [bnCapLimbs] at this; omega
    have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
      hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
    have hnot : ¬ (ws.length < ws.length) := by omega
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ mulCond (boolVal false) := by
      simpa [mulCond, hnot] using hcmp
    have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ mulLoopBody .brk ⟨lc, m, ro⟩ := by
      unfold mulLoopBody
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small_loop0 .normal
        ⟨lc, m, ro⟩ := by
      rw [mul_loop_eq]
      exact ExS.loop_brk hbodyBrk
    have hfEnd : BnFields blk o (mulScan ws small 0).1 := by
      have h := hf
      rw [hprefEq] at h
      exact h
    have h2' : lc 2 = some (.int IntTy.u64 (mulScan ws small 0).2) := by
      simpa [htakeEq] using h2
    have hcarryEnd : (mulScan ws small 0).2 < 4294967296 := by
      simpa [htakeEq] using hcarry
    exact ⟨lc, m, hloop, h0, h1, h2', h3, blk, hm, hfEnd, hfrm, hcarryEnd⟩
  | succ f ih =>
    intro i lc m blk hfuel hile hi31 h0 h1 h2 h3 hcarry hm hf hfrm
    by_cases hlt : i < ws.length
    · have hprefLen : (mulPref ws small i).length = ws.length :=
        mulPref_length (Nat.le_of_lt hlt)
      have hlenws : ws.length ≤ 184 := by
        have := hf.1.2.1; rw [hprefLen] at this; simpa [bnCapLimbs] using this
      -- loop condition true
      have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
      have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.int IntTy.i32 ws.length) := by
        simpa [hprefLen] using hlenE0
      have hlen31 : ws.length < 2147483648 := by omega
      have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
        hlenE (evalBin_lt_i32_small i ws.length hi31 hlen31)
      have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ mulCond (boolVal true) := by
        have hlt' : i < ws.length := hlt
        simpa [mulCond, hlt'] using hcmp
      -- load current limb
      have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBaseVar h0 hm hf.1.1
      have hbnd : o + 4 * i ≤ blk.length := by
        have hs := hf.1.1; simp only [bnStructSize] at hs
        omega
      have hq : o + 4 * i + 4 ≤ blk.length := by
        have hs := hf.1.1; simp only [bnStructSize] at hs
        omega
      have hptrIdx : EvE Gen.prog ⟨lc, m, ro⟩
          (.index (.field (.var 0) 0) (.var 3) 4) (.ptr b (o + 4 * i)) :=
        evIndexI32_4 hbase (EvE.var h3) hi31 hm hbnd
      have hkind : i < (mulPref ws small i).length := by
        rw [hprefLen]; exact hlt
      have hloadRaw : EvE Gen.prog ⟨lc, m, ro⟩ mulLoadLimbExpr
          (.int IntTy.u32 ((mulPref ws small i)[i]'hkind)) :=
        evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := .var 3)
          hm hf hbase (EvE.var h3) hkind
      have hget := mulPref_get (ws := ws) (m := small) (i := i) hlt
      have hload : EvE Gen.prog ⟨lc, m, ro⟩
          (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4))
          (.int IntTy.u32 ws[i]) := by
        have hvalEq : ((mulPref ws small i)[i]'hkind) = ws[i] := hget
        simpa [mulLoadLimbExpr, hvalEq] using hloadRaw
      have hw : ws[i] < 4294967296 := by
        have := hf.1.2.2.1 i hkind
        simpa [hget] using this
      -- evaluate cur expression
      have hcastLimb : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.load (.int IntTy.u32)
            (.index (.field (.var 0) 0) (.var 3) 4)))
          (.int IntTy.u64 ws[i]) :=
        evCastU64ofU32 hload hw
      have hcastSmall : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.var 1))
          (.int IntTy.u64 small) :=
        evCastU64ofU32 (EvE.var h1) hsmall
      have hprod_lt : ws[i] * small < 18446744073709551616 := by
        have hmul := Nat.mul_lt_mul_of_lt_of_lt hw hsmall
        have hB2 : 4294967296 * 4294967296 = 18446744073709551616 := by decide
        omega
      have hmulE0 : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .mul (some IntTy.u64)
            (.cast IntTy.u64 (.load (.int IntTy.u32)
              (.index (.field (.var 0) 0) (.var 3) 4)))
            (.cast IntTy.u64 (.var 1)))
          (.int IntTy.u64 ((ws[i] * small) % 18446744073709551616)) :=
        EvE.bin hcastLimb hcastSmall (evalBin_mul_u64 ws[i] small (by omega) (by omega))
      have hmulE : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .mul (some IntTy.u64)
            (.cast IntTy.u64 (.load (.int IntTy.u32)
              (.index (.field (.var 0) 0) (.var 3) 4)))
            (.cast IntTy.u64 (.var 1)))
          (.int IntTy.u64 (ws[i] * small)) := by
        simpa [Nat.mod_eq_of_lt hprod_lt] using hmulE0
      have hcarry64 : (mulScan (ws.take i) small 0).2 < 18446744073709551616 := by omega
      have hcur_lt : ws[i] * small + (mulScan (ws.take i) small 0).2 < 18446744073709551616 := by
        have hw1 : ws[i] ≤ 4294967295 := by omega
        have hs1 : small ≤ 4294967295 := by omega
        have hc1 : (mulScan (ws.take i) small 0).2 ≤ 4294967295 := by omega
        have hmul : ws[i] * small ≤ 4294967295 * 4294967295 := Nat.mul_le_mul hw1 hs1
        have hsum : ws[i] * small + (mulScan (ws.take i) small 0).2 ≤
            4294967295 * 4294967295 + 4294967295 := Nat.add_le_add hmul hc1
        have hbig : 4294967295 * 4294967295 + 4294967295 < 18446744073709551616 := by decide
        exact Nat.lt_of_le_of_lt hsum hbig
      have hcurMod : (ws[i] * small + (mulScan (ws.take i) small 0).2) %
          4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
      have haddE : EvE Gen.prog ⟨lc, m, ro⟩ mulCurExpr
          (.int IntTy.u64 (ws[i] * small + (mulScan (ws.take i) small 0).2)) := by
        unfold mulCurExpr
        exact EvE.bin hmulE (EvE.var h2)
          (bnEvalBin_add_u64 (ws[i] * small) (mulScan (ws.take i) small 0).2
            hprod_lt hcarry64 hcur_lt)
      -- local 4 set
      let cur := ws[i] * small + (mulScan (ws.take i) small 0).2
      let lc4 := lc.upd 4 (.int IntTy.u64 cur)
      have hset4 : ExS Gen.prog ⟨lc, m, ro⟩ (.set 4 mulCurExpr) .normal
          ⟨lc4, m, ro⟩ := by
        unfold lc4
        exact ExS.set (by simpa [cur] using haddE)
      have lc4_0 : lc4 0 = some (.ptr b o) := by simp [lc4, Locals.upd, h0]
      have lc4_1 : lc4 1 = some (.int IntTy.u32 small) := by simp [lc4, Locals.upd, h1]
      have lc4_2 : lc4 2 = some (.int IntTy.u64 (mulScan (ws.take i) small 0).2) := by
        simp [lc4, Locals.upd, h2]
      have lc4_3 : lc4 3 = some (.int IntTy.i32 i) := by simp [lc4, Locals.upd, h3]
      have lc4_4 : lc4 4 = some (.int IntTy.u64 cur) := by simp [lc4, Locals.upd]
      -- store low limb
      have hbase4 : EvE Gen.prog ⟨lc4, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBaseVar lc4_0 hm hf.1.1
      have hptrIdx4 : EvE Gen.prog ⟨lc4, m, ro⟩
          (.index (.field (.var 0) 0) (.var 3) 4) (.ptr b (o + 4 * i)) :=
        evIndexI32_4 hbase4 (EvE.var lc4_3) hi31 hm hbnd
      have hcastLow : EvE Gen.prog ⟨lc4, m, ro⟩ (.cast IntTy.u32 (.var 4))
          (.int IntTy.u32 (cur % 4294967296)) :=
        EvE.cast (EvE.var lc4_4) (bnCast_u64_u32 cur)
      have hstoreLimb : ExS Gen.prog ⟨lc4, m, ro⟩ mulStoreLimbStmt .normal
          ⟨lc4, m.upd b (splice blk (o + 4 * i) (encodeLE 4 (cur % 4294967296))), ro⟩ := by
        have h := exsStoreU32At hptrIdx4 hcastLow hro hm hq
        simpa [mulStoreLimbStmt] using h
      let blk1 := splice blk (o + 4 * i) (encodeLE 4 (cur % 4294967296))
      let m1 := m.upd b blk1
      have hm1 : m1 b = some blk1 := by simp [m1]
      have hf1raw : BnFields blk1 o ((mulPref ws small i).set i (cur % 4294967296)) :=
        hf.spliceLimb i hkind (cur % 4294967296) hcurMod
      have hprefSet : (mulPref ws small i).set i (cur % 4294967296) =
          mulPref ws small (i + 1) := by
        have h := mulPref_set_succ (ws := ws) (m := small) (i := i) hlt
        simpa [cur] using h
      have hf1 : BnFields blk1 o (mulPref ws small (i + 1)) := by
        have := hf1raw; rwa [hprefSet] at this
      -- internal frame update
      have hqlen1 : (o + 4 * i) + (encodeLE 4 (cur % 4294967296)).length ≤ blk.length := by
        have hle := encodeLE_length 4 (cur % 4294967296); omega
      have hlo : o ≤ o + 4 * i := by omega
      have hhi : (o + 4 * i) + (encodeLE 4 (cur % 4294967296)).length ≤ o + bnStructSize := by
        have hle := encodeLE_length 4 (cur % 4294967296)
        have hs := hf.1.1; simp only [bnStructSize] at hs
        simp only [bnStructSize]; omega
      have hfrmStep : MemFrame m m1 b o := by
        have h := (MemFrame.refl m b o).upd_splice (b := b) (o := o) (q := o + 4 * i)
          (blk' := blk) (bs := encodeLE 4 (cur % 4294967296)) hlo hhi hm hqlen1
        simpa [m1, blk1] using h
      have hfrm1 : MemFrame orig m1 b o := by
        have h := hfrm.upd_splice (b := b) (o := o) (q := o + 4 * i)
          (blk' := blk) (bs := encodeLE 4 (cur % 4294967296)) hlo hhi hm hqlen1
        simpa [m1, blk1] using h
      -- set carry
      have hcarryEqNext : (mulScan (ws.take (i + 1)) small 0).2 = cur / 4294967296 := by
        have hnext := mulScan_take_succ (ws := ws) (i := i) hlt small
        rw [hnext]
      have hshrE : EvE Gen.prog ⟨lc4, m1, ro⟩
          (.bin .shr (some IntTy.u64) (.var 4) (.const (.int IntTy.i32 32)))
          (.int IntTy.u64 (cur / 4294967296)) :=
        EvE.bin (EvE.var lc4_4) (EvE.const (.int IntTy.i32 32))
          (bnEvalBin_shr_u64_32 cur (by simpa [cur] using hcur_lt))
      let lc5 := lc4.upd 2 (.int IntTy.u64 (cur / 4294967296))
      have hsetCarry : ExS Gen.prog ⟨lc4, m1, ro⟩ mulCarryStmt .normal
          ⟨lc5, m1, ro⟩ := by
        unfold mulCarryStmt lc5
        exact ExS.set hshrE
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ mulLoopBody .normal ⟨lc5, m1, ro⟩ := by
        unfold mulLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hset4 (ExS.seq (by simpa [m1, blk1, cur] using hstoreLimb)
            (by simpa [m1] using hsetCarry)))
      -- step i -> i+1
      have lc5_0 : lc5 0 = some (.ptr b o) := by simp [lc5, Locals.upd, lc4_0]
      have lc5_1 : lc5 1 = some (.int IntTy.u32 small) := by simp [lc5, Locals.upd, lc4_1]
      have lc5_3 : lc5 3 = some (.int IntTy.i32 i) := by simp [lc5, Locals.upd, lc4_3]
      have lc5_2 : lc5 2 = some (.int IntTy.u64 (mulScan (ws.take (i + 1)) small 0).2) := by
        simp [lc5, Locals.upd, hcarryEqNext]
      have hstepEv : EvE Gen.prog ⟨lc5, m1, ro⟩ (bnIncExpr 3) (.int IntTy.i32 (i + 1)) :=
        evI32AddOne (lc := lc5) (m := m1) (ro := ro) (j := 3) lc5_3 (by omega)
      have hstepExs : ExS Gen.prog ⟨lc5, m1, ro⟩ mulLoopStep .normal
          ⟨lc5.upd 3 (.int IntTy.i32 (i + 1)), m1, ro⟩ := by
        unfold mulLoopStep
        exact ExS.set hstepEv
      let lc6 := lc5.upd 3 (.int IntTy.i32 (i + 1))
      have lc6_0 : lc6 0 = some (.ptr b o) := by simp [lc6, Locals.upd, lc5_0]
      have lc6_1 : lc6 1 = some (.int IntTy.u32 small) := by simp [lc6, Locals.upd, lc5_1]
      have lc6_2 : lc6 2 = some (.int IntTy.u64 (mulScan (ws.take (i + 1)) small 0).2) := by
        simp [lc6, Locals.upd, lc5_2]
      have lc6_3 : lc6 3 = some (.int IntTy.i32 (i + 1)) := by simp [lc6, Locals.upd]
      -- carry bound for next
      have hcarryNext : (mulScan (ws.take (i + 1)) small 0).2 < 4294967296 := by
        rw [hcarryEqNext]
        have hcurB2 : cur < 4294967296 * 4294967296 := by
          have hc := hcur_lt
          have hB2 : 4294967296 * 4294967296 = 18446744073709551616 := by decide
          omega
        exact Nat.div_lt_of_lt_mul (n := 4294967296) (k := 4294967296) hcurB2
      have hfuel1 : ws.length - (i + 1) ≤ f := by omega
      have hile1 : i + 1 ≤ ws.length := by omega
      have hi31_1 : i + 1 < 2147483648 := by omega
      obtain ⟨lc', m', hloop, h0', h1', h2', h3', blk', hm', hf', hfrm', hcarryEnd'⟩ :=
        ih (i + 1) lc6 m1 blk1 hfuel1 hile1 hi31_1 lc6_0 lc6_1 lc6_2 lc6_3 hcarryNext
          hm1 hf1 hfrm1
      have hloopExs : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small_loop0 .normal
          ⟨lc', m', ro⟩ := by
        rw [mul_loop_eq]
        refine ExS.loop_next hbody (Or.inl rfl) ?_ hloop
        simpa [lc6] using hstepExs
      exact ⟨lc', m', hloopExs, h0', h1', h2', h3', blk', hm', hf', hfrm', hcarryEnd'⟩
    · have hiEq : i = ws.length := by omega
      subst i
      have hprefEq : mulPref ws small ws.length = (mulScan ws small 0).1 := mulPref_end ws small
      have htakeEq : ws.take ws.length = ws := by simp
      have hprefLen : (mulPref ws small ws.length).length = ws.length := by
        rw [mulPref_length (Nat.le_refl _)]
      have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
      have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.int IntTy.i32 ws.length) := by simpa [hprefLen] using hlenE0
      have hlen31 : ws.length < 2147483648 := by
        have := hf.1.2.1; simp only [bnCapLimbs] at this; omega
      have hcmp := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
        hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
      have hnot : ¬ (ws.length < ws.length) := by omega
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ mulCond (boolVal false) := by
        simpa [mulCond, hnot] using hcmp
      have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ mulLoopBody .brk ⟨lc, m, ro⟩ := by
        unfold mulLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [mul_loop_eq]
        exact ExS.loop_brk hbodyBrk
      have hfEnd : BnFields blk o (mulScan ws small 0).1 := by
        have h := hf; rw [hprefEq] at h; exact h
      have h2' : lc 2 = some (.int IntTy.u64 (mulScan ws small 0).2) := by
        simpa [htakeEq] using h2
      have hcarryEnd : (mulScan ws small 0).2 < 4294967296 := by
        simpa [htakeEq] using hcarry
      exact ⟨lc, m, hloop, h0, h1, h2', h3, blk, hm, hfEnd, hfrm, hcarryEnd⟩


theorem mulResult_eq_zero {ws m} (h : (mulScan ws m 0).2 = 0) :
    mulResult ws m = (mulScan ws m 0).1 := by
  unfold mulResult
  dsimp only
  rw [if_pos h]

theorem mulResult_eq_append {ws m} (h : (mulScan ws m 0).2 ≠ 0) :
    mulResult ws m = (mulScan ws m 0).1 ++ [(mulScan ws m 0).2] := by
  unfold mulResult
  dsimp only
  rw [if_neg h]

theorem tg3json__bn_mul_small_spec
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (small : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 small))
    (hAt : BnAt m b o ws) (hsmall : small < 4294967296) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
        (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
        ⟨lc', m', ro⟩ ∧
      (mulFits ws small →
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (mulResult ws small) ∧
          bnVal (mulResult ws small) = bnVal ws * small ∧ MemFrame m m' b o) ∧
      (¬ mulFits ws small →
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (mulScan ws small 0).1 ∧
          MemFrame m m' b o) := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  let lcA := lc.upd 2 (.int IntTy.u64 0)
  have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const (.int IntTy.i32 0)) bnCast_i32_u64_zero
  have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 2 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcA, m, ro⟩ :=
    ExS.set hcast0
  have h0A : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have h1A : lcA 1 = some (.int IntTy.u32 small) := by simp [lcA, Locals.upd, h1]
  have h2A : lcA 2 = some (.int IntTy.u64 0) := by simp [lcA, Locals.upd]
  let lcB := lcA.upd 3 (.int IntTy.i32 0)
  have hset3 : ExS Gen.prog ⟨lcA, m, ro⟩
      (.set 3 (.const (.int IntTy.i32 0))) .normal ⟨lcB, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.i32 0))
  have h0B : lcB 0 = some (.ptr b o) := by simp [lcB, Locals.upd, h0A]
  have h1B : lcB 1 = some (.int IntTy.u32 small) := by simp [lcB, Locals.upd, h1A]
  have hscan0 : (mulScan (ws.take 0) small 0).2 = 0 := by
    change (0 : Nat) = 0
    rfl
  have h2B : lcB 2 = some (.int IntTy.u64 (mulScan (ws.take 0) small 0).2) := by
    have h2B0 : lcB 2 = lcA 2 := by simp [lcB, Locals.upd]
    rw [hscan0]
    exact h2B0.trans h2A
  have h3B : lcB 3 = some (.int IntTy.i32 0) := by simp [lcB, Locals.upd]
  have hcarry0B : (mulScan (ws.take 0) small 0).2 < 4294967296 := by
    rw [hscan0]; decide
  have hf0 : BnFields blk o (mulPref ws small 0) := by
    rw [mulPref_zero]; exact hf
  obtain ⟨lc', m', hloop, h0', h1', h2', h3', blk', hm', hf', hfrm', hcarryLt'⟩ :=
    bn_mul_loop_correct ro b o ws small m hro hsmall ws.length 0 lcB m blk
      (by simp) (Nat.zero_le _) (by decide) h0B h1B h2B h3B hcarry0B hm hf0
      (MemFrame.refl m b o)
  let list0 := (mulScan ws small 0).1
  let carry := (mulScan ws small 0).2
  have hlistLen : list0.length = ws.length := by
    unfold list0; rw [mulScan_fst_length]
  have h2'c : lc' 2 = some (.int IntTy.u64 carry) := h2'
  have hcarry64 : carry < 18446744073709551616 := by omega
  have hcastZero64 : EvE Gen.prog ⟨lc', m', ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const (.int IntTy.i32 0)) bnCast_i32_u64_zero
  have hneE : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr
      (boolVal (decide (carry ≠ 0))) :=
    EvE.bin (EvE.var h2'c) hcastZero64
      (bnEvalBin_ne_u64 carry 0 hcarry64 (by decide))
  have hlenAll0 := evBnLen736 (ro := ro) h0' hm' hf'
  have hlenAll : EvE Gen.prog ⟨lc', m', ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) := by
    simpa [list0, hlistLen] using hlenAll0
  have hlenSmall : ws.length < 2147483648 := by
    have h := hf'.1.2.1
    rw [hlistLen] at h
    simp only [bnCapLimbs] at h
    omega
  have hgeRaw := EvE.bin hlenAll (EvE.const (.int IntTy.i32 184))
    (evalBin_ge_i32 ws.length 184 hlenSmall (by decide))
  have hgeE : EvE Gen.prog ⟨lc', m', ro⟩
      (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.const (.int IntTy.i32 184)))
      (boolVal (decide (ws.length ≥ 184))) := by
    simpa using hgeRaw
  by_cases hcarry0 : carry = 0
  · -- carry = 0: no extension, return 1
    have hfits : mulFits ws small := Or.inl hcarry0
    have hcondF : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr (boolVal false) := by
      have hdec : ¬ (carry ≠ 0) := by simp [hcarry0]
      simpa [hdec] using hneE
    have hiteSkip : ExS Gen.prog ⟨lc', m', ro⟩
        (.ite mulCarryNeExpr mulExtendStmt .skip) .normal ⟨lc', m', ro⟩ :=
      ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    have hret1 : ExS Gen.prog ⟨lc', m', ro⟩
        (.ret (some (.const (.int IntTy.i32 1)))) (.ret (some (.int IntTy.i32 1)))
        ⟨lc', m', ro⟩ :=
      ExS.ret (EvE.const (.int IntTy.i32 1))
    have htail : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ := by
      unfold mulTailStmt
      exact ExS.seq hiteSkip hret1
    have htail' : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
        (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
        ⟨lc', m', ro⟩ := by
      simpa [hfits] using htail
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
        (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
        ⟨lc', m', ro⟩ := by
      rw [mul_body_eq]
      unfold mulBodyStmt
      exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
    have hresEq : mulResult ws small = list0 := mulResult_eq_zero hcarry0
    have hfRes : BnFields blk' o (mulResult ws small) := by
      rw [hresEq]; exact hf'
    have hvalRes : bnVal (mulResult ws small) = bnVal ws * small :=
      mulResult_val_zero hcarry0
    refine ⟨lc', m', hbody, ?_, ?_⟩
    · intro _; exact ⟨blk', hm', hfRes, hvalRes, hfrm'⟩
    · intro hnot; exact absurd hfits hnot
  · -- carry ≠ 0: capacity check, then extend
    have hcondT : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr (boolVal true) := by
      have hdec : decide (carry ≠ 0) = true := by simp [hcarry0]
      simpa [hdec] using hneE
    by_cases hcap : ws.length ≥ 184
    · -- overflow: return 0, leave *a at low limbs
      have hfitsFalse : ¬ mulFits ws small := by
        intro h
        rcases h with hc | hlen
        · exact hcarry0 hc
        · omega
      have hcapT : EvE Gen.prog ⟨lc', m', ro⟩
          (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 184))) (boolVal true) := by
        have hdec : decide (ws.length ≥ 184) = true := by simp [hcap]
        simpa [hdec] using hgeE
      have hcapExs : ExS Gen.prog ⟨lc', m', ro⟩ mulCapCheckStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
        unfold mulCapCheckStmt
        exact ExS.ite (bc := true) hcapT (truthy_boolVal true)
          (ExS.ret (EvE.const (.int IntTy.i32 0)))
      have hExt : ExS Gen.prog ⟨lc', m', ro⟩ mulExtendStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ :=
        ExS.seq_ret hcapExs
      have hiteRet : ExS Gen.prog ⟨lc', m', ro⟩
          (.ite mulCarryNeExpr mulExtendStmt .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hExt
      have htail : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
        unfold mulTailStmt
        exact ExS.seq_ret hiteRet
      have htail' : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
          (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
          ⟨lc', m', ro⟩ := by
        simpa [hfitsFalse] using htail
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
          (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
          ⟨lc', m', ro⟩ := by
        rw [mul_body_eq]
        unfold mulBodyStmt
        exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
      refine ⟨lc', m', hbody, ?_, ?_⟩
      · intro hfit; exact absurd hfit hfitsFalse
      · intro _; exact ⟨blk', hm', hf', hfrm'⟩
    · -- fits: extend limbs and length, return 1
      have hlenLt : ws.length < 184 := by omega
      have hfitsTrue : mulFits ws small := Or.inr hlenLt
      have hcapF : EvE Gen.prog ⟨lc', m', ro⟩
          (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 184))) (boolVal false) := by
        have hdec : ¬ (ws.length ≥ 184) := by omega
        simpa [hdec] using hgeE
      -- first store: w[len] = carry
      have hbase1 : EvE Gen.prog ⟨lc', m', ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBaseVar h0' hm' hf'.1.1
      have hboundExt : o + 4 * ws.length ≤ blk'.length := by
        have hs := hf'.1.1; simp only [bnStructSize] at hs; omega
      have hptrExt : EvE Gen.prog ⟨lc', m', ro⟩
          (.index (.field (.var 0) 0)
            (.load (.int IntTy.i32) (.field (.var 0) 736)) 4)
          (.ptr b (o + 4 * ws.length)) :=
        evIndexI32_4 hbase1 hlenAll (by omega) hm' hboundExt
      have hcastCarry : EvE Gen.prog ⟨lc', m', ro⟩
          (.cast IntTy.u32 (.var 2)) (.int IntTy.u32 carry) := by
        have h := EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc', m', ro⟩) h2'c) (bnCast_u64_u32 carry)
        have hmod : carry % 4294967296 = carry := by
          change (mulScan ws small 0).2 % 4294967296 = (mulScan ws small 0).2
          exact Nat.mod_eq_of_lt hcarryLt'
        simpa [hmod] using h
      have hqExt : o + 4 * ws.length + 4 ≤ blk'.length := by
        have hs := hf'.1.1; simp only [bnStructSize] at hs; omega
      let blk1 := splice blk' (o + 4 * ws.length) (encodeLE 4 carry)
      let m1 := m'.upd b blk1
      have hstoreLimb : ExS Gen.prog ⟨lc', m', ro⟩ mulStoreExtLimbStmt .normal
          ⟨lc', m1, ro⟩ := by
        have h := exsStoreU32At hptrExt hcastCarry hro hm' hqExt
        simpa [mulStoreExtLimbStmt, m1, blk1] using h
      have hm1 : m1 b = some blk1 := by simp [m1]
      have hcapList : list0.length < bnCapLimbs := by
        simp only [bnCapLimbs]; omega
      have hfInter : BnFields blk1 o list0 := by
        have h := BnFields.spliceLimbExtendOnly (blk := blk') (o := o) (ws := list0)
          hf' hcapList carry hcarryLt'
        rw [hlistLen] at h
        exact h
      -- second store: len = len + 1
      have haddrLen : EvE Gen.prog ⟨lc', m1, ro⟩ (.field (.var 0) 736)
          (.ptr b (o + 736)) := by
        have hs := hfInter.1.1; simp only [bnStructSize] at hs
        exact evFieldPtr lc' m1 ro 0 b o blk1 h0' hm1 736 (by omega)
      have hlen2_0 := evBnLen736 (ro := ro) h0' hm1 hfInter
      have hlen2 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) := by
        simpa [hlistLen] using hlen2_0
      have hcastLen0 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
          (.int IntTy.i32 ws.length) :=
        EvE.cast hlen2 (evalCast_i32_i32_lt ws.length (by omega))
      have hconst1 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.const (.int IntTy.i32 1)) (.int IntTy.i32 1) :=
        EvE.const (.int IntTy.i32 1)
      have haddLen : EvE Gen.prog ⟨lc', m1, ro⟩
          (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (ws.length + 1)) :=
        EvE.bin hcastLen0 hconst1
          (bnEvalBin_add_i32 ws.length 1 (by omega) (by decide) (by omega))
      have hcastLen : EvE Gen.prog ⟨lc', m1, ro⟩
          (.cast IntTy.i32 (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (ws.length + 1)) :=
        EvE.cast haddLen (evalCast_i32_i32_lt (ws.length + 1) (by omega))
      have hqLenField : o + 736 + 4 ≤ blk1.length := by
        have hs := hfInter.1.1; simp only [bnStructSize] at hs; omega
      let blkFinal := splice blk1 (o + 736) (encodeLE 4 (ws.length + 1))
      let mF := m'.upd b blkFinal
      have hmEq : m1.upd b blkFinal = mF := by
        simp [m1, mF, Mem.upd_upd]
      have hstoreLen : ExS Gen.prog ⟨lc', m1, ro⟩ mulStoreLenStmt .normal
          ⟨lc', mF, ro⟩ := by
        have h := exsStoreI32At haddrLen hcastLen hro hm1 hqLenField
        have h' : ExS Gen.prog ⟨lc', m1, ro⟩ mulStoreLenStmt .normal
            ⟨lc', m1.upd b blkFinal, ro⟩ := by
          simpa [mulStoreLenStmt, blkFinal] using h
        simpa [hmEq] using h'
      -- field result and value
      have hresEq : mulResult ws small = list0 ++ [carry] := mulResult_eq_append hcarry0
      have hfFinal := BnFields.spliceLimbExtendSetLen (blk := blk') (o := o)
        (ws := list0) hf' hcapList carry hcarryLt'
      have hfRes : BnFields blkFinal o (mulResult ws small) := by
        rw [hresEq]
        simpa [blkFinal, blk1, hlistLen, bnLenOff] using hfFinal
      have hvalRes : bnVal (mulResult ws small) = bnVal ws * small :=
        mulResult_val hcarry0
      -- frame
      have hqLen1 : (o + 4 * ws.length) + (encodeLE 4 carry).length ≤ blk'.length := by
        have hle := encodeLE_length 4 carry; omega
      have hlo1 : o ≤ o + 4 * ws.length := by omega
      have hhi1 : (o + 4 * ws.length) + (encodeLE 4 carry).length ≤ o + bnStructSize := by
        have hle := encodeLE_length 4 carry
        simp only [bnStructSize]; omega
      have hfrm1 : MemFrame m m1 b o := by
        have h := hfrm'.upd_splice (b := b) (o := o) (q := o + 4 * ws.length)
          (blk' := blk') (bs := encodeLE 4 carry) hlo1 hhi1 hm' hqLen1
        simpa [m1, blk1] using h
      have hqLen2 : (o + 736) + (encodeLE 4 (ws.length + 1)).length ≤ blk1.length := by
        have hle := encodeLE_length 4 (ws.length + 1)
        have hs := hfInter.1.1; simp only [bnStructSize] at hs; omega
      have hhi2 : (o + 736) + (encodeLE 4 (ws.length + 1)).length ≤ o + bnStructSize := by
        have hle := encodeLE_length 4 (ws.length + 1)
        simp only [bnStructSize]; omega
      have hfrmF : MemFrame m mF b o := by
        have h := hfrm1.upd_splice (b := b) (o := o) (q := o + 736)
          (blk' := blk1) (bs := encodeLE 4 (ws.length + 1)) (by omega) hhi2 hm1 hqLen2
        simpa [m1, mF, blkFinal, Mem.upd_upd] using h
      -- assemble ExS
      have hcapExs : ExS Gen.prog ⟨lc', m', ro⟩ mulCapCheckStmt .normal ⟨lc', m', ro⟩ := by
        unfold mulCapCheckStmt
        exact ExS.ite (bc := false) hcapF (truthy_boolVal false) ExS.skip
      have hstores : ExS Gen.prog ⟨lc', m', ro⟩
          (.seq mulStoreExtLimbStmt mulStoreLenStmt) .normal ⟨lc', mF, ro⟩ :=
        ExS.seq hstoreLimb hstoreLen
      have hExt : ExS Gen.prog ⟨lc', m', ro⟩ mulExtendStmt .normal ⟨lc', mF, ro⟩ := by
        unfold mulExtendStmt
        exact ExS.seq hcapExs hstores
      have hiteNorm : ExS Gen.prog ⟨lc', m', ro⟩
          (.ite mulCarryNeExpr mulExtendStmt .skip) .normal ⟨lc', mF, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hExt
      have hret1 : ExS Gen.prog ⟨lc', mF, ro⟩
          (.ret (some (.const (.int IntTy.i32 1)))) (.ret (some (.int IntTy.i32 1)))
          ⟨lc', mF, ro⟩ :=
        ExS.ret (EvE.const (.int IntTy.i32 1))
      have htail : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
          (.ret (some (.int IntTy.i32 1))) ⟨lc', mF, ro⟩ := by
        unfold mulTailStmt
        exact ExS.seq hiteNorm hret1
      have htail' : ExS Gen.prog ⟨lc', m', ro⟩ mulTailStmt
          (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
          ⟨lc', mF, ro⟩ := by
        simpa [hfitsTrue] using htail
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
          (.ret (some (.int IntTy.i32 (if mulFits ws small then 1 else 0))))
          ⟨lc', mF, ro⟩ := by
        rw [mul_body_eq]
        unfold mulBodyStmt
        exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
      refine ⟨lc', mF, hbody, ?_, ?_⟩
      · intro _
        exact ⟨blkFinal, by simp [mF], hfRes, hvalRes, hfrmF⟩
      · intro hnot; exact absurd hfitsTrue hnot


theorem mulScan_acc_words_lt (l : List Nat) (m c : Nat) (acc : List Nat)
    (hacc : ∀ w ∈ acc, w < 4294967296) :
    ∀ w ∈ (l.foldl (mulStepState m) (acc, c)).1, w < 4294967296 := by
  induction l generalizing acc c with
  | nil => simpa using hacc
  | cons w rest ih =>
    have hstep : mulStepState m (acc, c) w =
        (acc ++ [(w * m + c) % 4294967296], (w * m + c) / 4294967296) := rfl
    rw [List.foldl_cons, hstep]
    apply ih
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hacc x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.mod_lt _ (by decide)

theorem mulScan_words_lt (l : List Nat) (m c : Nat) (i : Nat)
    (hi : i < (mulScan l m c).1.length) :
    (mulScan l m c).1[i] < 4294967296 := by
  have hmem : (mulScan l m c).1[i]'hi ∈ (mulScan l m c).1 :=
    List.getElem_mem hi
  have hall := mulScan_acc_words_lt l m c [] (by intro w hw; simp at hw)
  exact hall _ hmem

theorem mulResult_canon {ws : List Nat} {m : Nat}
    (hcanon : BnCanon ws) (hm : m ≠ 0)
    (hwords : ∀ i (hi : i < ws.length), ws[i] < 4294967296) :
    BnCanon (mulResult ws m) := by
  by_cases hcarry : (mulScan ws m 0).2 = 0
  · rw [mulResult_eq_zero hcarry]
    let l := (mulScan ws m 0).1
    have hlen : l.length = ws.length := by
      unfold l; exact mulScan_fst_length ws m 0
    have hwordsL : ∀ w ∈ l, w < 4294967296 := by
      intro w hw
      rw [List.mem_iff_getElem] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      exact mulScan_words_lt ws m 0 i hi
    have hval : bnVal l = bnVal ws * m := by
      have h := bnVal_attach_mul ws m
      rw [hcarry, Nat.mul_zero, Nat.add_zero] at h
      exact h
    have hlast : l.getLast? ≠ some 0 := by
      intro hlast
      have hlne : l ≠ [] := by
        intro hnil; rw [hnil] at hlast; simp at hlast
      have hwsne : ws ≠ [] := by
        intro hnil; apply hlne
        have : l.length = 0 := by rw [hlen, hnil]; rfl
        exact List.eq_nil_of_length_eq_zero this
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      have hvalL : bnVal l = bnVal ys := by
        rw [hys]
        simp [bnVal_single]
      have hyswords : ∀ w ∈ ys, w < 4294967296 := by
        intro w hw
        apply hwordsL
        rw [hys]
        exact List.mem_append_left _ hw
      have hyslt : bnVal ys < 4294967296 ^ ys.length := bnVal_lt_pow hyswords
      have hlenys : ys.length = l.length - 1 := by
        rw [hys]; simp
      -- lower bound from canonical ws
      have hwslast : ws.getLast? ≠ none := by
        intro hnone
        rw [List.getLast?_eq_none_iff] at hnone
        exact hwsne hnone
      cases hwl : ws.getLast? with
      | none => exact hwslast hwl
      | some v =>
        have hv : v ≠ 0 := by
          intro hv0; apply hcanon; rw [hwl, hv0]
        obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.mp hwl
        have hpslen : ps.length = ws.length - 1 := by
          rw [hps]; simp
        have hwsv : bnVal ws = bnVal ps + 4294967296 ^ ps.length * v := by
          rw [hps, bnVal_single]
        have hpos : 4294967296 ^ ps.length ≤ bnVal ws := by
          rw [hwsv]
          have hv1 : 1 ≤ v := by omega
          have hmul : 4294967296 ^ ps.length * 1 ≤ 4294967296 ^ ps.length * v :=
            Nat.mul_le_mul_left _ hv1
          have hadd : 4294967296 ^ ps.length ≤
              bnVal ps + 4294967296 ^ ps.length * v := by omega
          exact hadd
        have hm1 : 1 ≤ m := by omega
        have hlow : 4294967296 ^ (l.length - 1) ≤ bnVal ws * m := by
          have hlowps : 4294967296 ^ ps.length ≤ bnVal ws * m := by
            have hmul := Nat.mul_le_mul hpos hm1
            simpa using hmul
          have hexp : ps.length = l.length - 1 := by
            rw [hpslen, ← hlen]
          rw [← hexp]
          exact hlowps
        have hlt : bnVal l < 4294967296 ^ (l.length - 1) := by
          rw [hvalL, ← hlenys]
          exact hyslt
        have heq : bnVal l = bnVal ws * m := hval
        omega
    exact hlast
  · rw [mulResult_eq_append hcarry]
    exact bnCanon_append_single hcarry

theorem tg3json__bn_mul_small_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (small : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 small))
    (hAt : BnAt m b o ws) (hsmall : small < 4294967296) (hsmallnz : small ≠ 0)
    (hfit : mulFits ws small) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ ∧
      BnAt m' b o (mulResult ws small) ∧
      bnVal (mulResult ws small) = bnVal ws * small ∧
      MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  obtain ⟨lc', m', hEx, hpost, _⟩ :=
    tg3json__bn_mul_small_spec lc m ro b o ws small h0 h1
      ⟨blk, hm, hf, hcanon⟩ hsmall hro
  have hEx1 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ := by
    simpa [hfit] using hEx
  obtain ⟨blk', hm', hf', hval, hfrm⟩ := hpost hfit
  have hbn : BnCanon (mulResult ws small) :=
    mulResult_canon hcanon hsmallnz hf.1.2.2.1
  exact ⟨lc', m', hEx1, ⟨blk', hm', hf', hbn⟩, hval, hfrm⟩

theorem tg3json__bn_mul_small_fail
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (small : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 small))
    (hAt : BnAt m b o ws) (hsmall : small < 4294967296)
    (hnotfit : ¬ mulFits ws small) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ ∧
      ∃ blk', m' b = some blk' ∧ BnFields blk' o (mulScan ws small 0).1 ∧
        MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  obtain ⟨lc', m', hEx, _, hfail⟩ :=
    tg3json__bn_mul_small_spec lc m ro b o ws small h0 h1
      ⟨blk, hm, hf, hcanon⟩ hsmall hro
  have hEx0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_mul_small.body
      (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
    simpa [hnotfit] using hEx
  exact ⟨lc', m', hEx0, hfail hnotfit⟩


/-! ## `tg3json__bn_add_small` -/

theorem addScan_acc_val (l : List Nat) (c : Nat) (acc : List Nat) :
    bnVal (l.foldl addStepState (acc, c)).1 +
      4294967296 ^ (acc.length + l.length) * (l.foldl addStepState (acc, c)).2 =
    bnVal acc + 4294967296 ^ acc.length * (bnVal l + c) := by
  induction l generalizing acc c with
  | nil => simp [bnVal]
  | cons w rest ih =>
    let lo := (w + c) % 4294967296
    let car := (w + c) / 4294967296
    have hstep : addStepState (acc, c) w = (acc ++ [lo], car) := rfl
    rw [List.foldl_cons, hstep]
    have h := ih car (acc ++ [lo])
    have hexp : acc.length + (w :: rest).length = (acc ++ [lo]).length + rest.length := by
      simp [lo]; omega
    rw [hexp, h]
    have hcur : w + c = lo + 4294967296 * car := by
      dsimp [lo, car]
      exact (Nat.mod_add_div (w + c) 4294967296).symm
    have hlen : (acc ++ [lo]).length = acc.length + 1 := by simp [lo]
    have hvalacc : bnVal (acc ++ [lo]) = bnVal acc + 4294967296 ^ acc.length * lo := by
      rw [bnVal_append]; simp [bnVal_cons]
    rw [hlen, hvalacc]
    have hpow : 4294967296 ^ (acc.length + 1) = 4294967296 ^ acc.length * 4294967296 :=
      Nat.pow_succ _ _
    rw [hpow]
    simp only [bnVal_cons]
    have hcur' : w + 4294967296 * bnVal rest + c =
        lo + 4294967296 * (car + bnVal rest) := by
      calc
        w + 4294967296 * bnVal rest + c =
            (w + c) + 4294967296 * bnVal rest := by ac_rfl
        _ = lo + 4294967296 * car + 4294967296 * bnVal rest := by rw [hcur]
        _ = lo + 4294967296 * (car + bnVal rest) := by
              rw [Nat.mul_add]; ac_rfl
    rw [hcur']
    rw [Nat.mul_add (4294967296 ^ acc.length) lo (4294967296 * (car + bnVal rest))]
    rw [← Nat.mul_assoc (4294967296 ^ acc.length) 4294967296 (car + bnVal rest)]
    ac_rfl

theorem addScan_attach (ws : List Nat) (v : Nat) :
    bnVal (addScan ws v).1 + 4294967296 ^ ws.length * (addScan ws v).2 =
      bnVal ws + v := by
  have h := addScan_acc_val ws v []
  simpa [addScan] using h

theorem addResult_val (ws : List Nat) (v : Nat) :
    bnVal (addResult ws v) = bnVal ws + v := by
  unfold addResult
  dsimp only
  by_cases hc : (addScan ws v).2 = 0
  · rw [if_pos hc]
    have h := addScan_attach ws v
    rw [hc, Nat.mul_zero, Nat.add_zero] at h
    exact h
  · rw [if_neg hc]
    rw [bnVal_single, addScan_fst_length]
    exact addScan_attach ws v

theorem addScan_zero_tail (l : List Nat) (acc : List Nat)
    (hwords : ∀ i (hi : i < l.length), l[i] < 4294967296) :
    l.foldl addStepState (acc, 0) = (acc ++ l, 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons w rest ih =>
    have hw : w < 4294967296 := hwords 0 (by simp)
    have hstep : addStepState (acc, 0) w = (acc ++ [w], 0) := by
      simp [addStepState, Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw]
    rw [List.foldl_cons, hstep, ih]
    · simp
    · intro i hi
      exact hwords (i + 1) (by simp [hi])

theorem addScan_stop_zero {ws : List Nat} {v i : Nat} (hi : i ≤ ws.length)
    (hcarry : (addScan (ws.take i) v).2 = 0)
    (hwords : ∀ j (hj : j < ws.length), ws[j] < 4294967296) :
    addPref ws v i = (addScan ws v).1 ∧ (addScan ws v).2 = 0 := by
  have hsplit : addScan ws v =
      (ws.drop i).foldl addStepState (addScan (ws.take i) v) := by
    calc
      addScan ws v = (ws.take i ++ ws.drop i).foldl addStepState ([], v) := by
        unfold addScan
        rw [List.take_append_drop]
      _ = (ws.drop i).foldl addStepState ((ws.take i).foldl addStepState ([], v)) := by
        rw [List.foldl_append]
      _ = (ws.drop i).foldl addStepState (addScan (ws.take i) v) := rfl
  have hdropwords : ∀ j (hj : j < (ws.drop i).length),
      (ws.drop i)[j] < 4294967296 := by
    intro j hj
    have hlen : (ws.drop i).length = ws.length - i := List.length_drop
    have hji : i + j < ws.length := by omega
    have heq := List.getElem_drop' (xs := ws) (i := i) (j := j) hji
    rw [← heq]
    exact hwords (i + j) hji
  have hzero := addScan_zero_tail (ws.drop i) (addScan (ws.take i) v).1 hdropwords
  have hpair : addScan (ws.take i) v = ((addScan (ws.take i) v).1, 0) := by
    cases hst : addScan (ws.take i) v with
    | mk a b =>
      simp [hst] at hcarry ⊢
      exact hcarry
  have hscan : addScan ws v = (addPref ws v i, 0) := by
    calc
      addScan ws v = (ws.drop i).foldl addStepState (addScan (ws.take i) v) := hsplit
      _ = (ws.drop i).foldl addStepState ((addScan (ws.take i) v).1, 0) := by rw [hpair]
      _ = ((addScan (ws.take i) v).1 ++ ws.drop i, 0) := hzero
      _ = (addPref ws v i, 0) := rfl
  constructor
  · rw [hscan]
  · rw [hscan]

def addCond1 : Expr :=
  .bin .lt (some IntTy.i32) (.var 3) (.load (.int IntTy.i32) (.field (.var 0) 736))

def addCond2 : Expr :=
  .bin .ne (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))

def addCond : Expr := .land addCond1 addCond2

def addLoadLimbExpr : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)

def addCurExpr : Expr :=
  .bin .add (some IntTy.u64)
    (.cast IntTy.u64 (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)))
    (.var 2)

def addLoopBody : Stmt :=
  .ite addCond
    (.seq (.set 4 addCurExpr)
      (.seq (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)
          (.cast IntTy.u32 (.var 4)))
        (.set 2 (.bin .shr (some IntTy.u64) (.var 4) (.const (.int IntTy.i32 32))))))
    .brk

def addLoopStep : Stmt := .set 3 (bnIncExpr 3)

theorem add_loop_eq : Gen.tg3json__bn_add_small_loop0 =
    .loop addLoopBody addLoopStep := rfl

def addSpecialCond : Expr :=
  .land
    (.bin .eq (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
      (.const (.int IntTy.i32 0)))
    (.bin .ne (some IntTy.u32) (.var 1) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))

def addSpecialStmt : Stmt :=
  .ite addSpecialCond
    (.seq (.store (.int IntTy.u32)
        (.index (.field (.var 0) 0) (.const (.int IntTy.i32 0)) 4) (.var 1))
      (.store (.int IntTy.i32) (.field (.var 0) 736) (.const (.int IntTy.i32 1))))
    .skip

def addTailStmt : Stmt :=
  .seq (.ite mulCarryNeExpr mulExtendStmt .skip)
    (.seq addSpecialStmt (.ret (some (.const (.int IntTy.i32 1)))))

def addBodyStmt : Stmt :=
  .seq (.set 2 (.cast IntTy.u64 (.var 1)))
    (.seq (.seq (.set 3 (.const (.int IntTy.i32 0))) Gen.tg3json__bn_add_small_loop0)
      addTailStmt)

theorem add_body_eq : Gen.tg3json__bn_add_small.body = addBodyStmt := rfl

theorem bn_add_loop_correct
    (ro : Bool) (b o : Nat) (ws : List Nat) (v : Nat) (orig : Mem)
    (hro : ro = false) (hv : v < 4294967296)
    (hwords : ∀ j (hj : j < ws.length), ws[j] < 4294967296) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem) (blk : Block),
      ws.length - i ≤ fuel →
      i ≤ ws.length → i < 2147483648 →
      lc 0 = some (.ptr b o) →
      lc 1 = some (.int IntTy.u32 v) →
      lc 2 = some (.int IntTy.u64 (addScan (ws.take i) v).2) →
      lc 3 = some (.int IntTy.i32 i) →
      (addScan (ws.take i) v).2 < 4294967296 →
      m b = some blk →
      BnFields blk o (addPref ws v i) →
      MemFrame orig m b o →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small_loop0 .normal
          ⟨lc', m', ro⟩ ∧
        lc' 0 = some (.ptr b o) ∧ lc' 1 = some (.int IntTy.u32 v) ∧
        lc' 2 = some (.int IntTy.u64 (addScan ws v).2) ∧
        (∃ blk', m' b = some blk' ∧ BnFields blk' o (addScan ws v).1 ∧
          MemFrame orig m' b o ∧ (addScan ws v).2 < 4294967296) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m blk hfuel hile hi31 h0 h1 h2 h3 hcarryLt hm hf hfrm
    have hiEq : i = ws.length := by omega
    subst i
    have hprefLen : (addPref ws v ws.length).length = ws.length := by
      rw [addPref_length (Nat.le_refl _)]
    have hprefEnd : addPref ws v ws.length = (addScan ws v).1 := by simp [addPref]
    have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
    have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.int IntTy.i32 ws.length) := by simpa [hprefLen] using hlenE0
    have hlen31 : ws.length < 2147483648 := by
      have h := hf.1.2.1; rw [hprefLen] at h; simp only [bnCapLimbs] at h; omega
    have hc1 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
      hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
    have hnot : ¬ (ws.length < ws.length) := by omega
    have hcond1F : EvE Gen.prog ⟨lc, m, ro⟩ addCond1 (boolVal false) := by
      simpa [addCond1, hnot] using hc1
    have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ addCond (boolVal false) :=
      EvE.land_false hcond1F (truthy_boolVal false)
    have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ addLoopBody .brk ⟨lc, m, ro⟩ := by
      unfold addLoopBody
      exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small_loop0 .normal
        ⟨lc, m, ro⟩ := by
      rw [add_loop_eq]; exact ExS.loop_brk hbodyBrk
    have hfEnd : BnFields blk o (addScan ws v).1 := by
      have h := hf; rw [hprefEnd] at h; exact h
    have h2' : lc 2 = some (.int IntTy.u64 (addScan ws v).2) := by
      have htake : ws.take ws.length = ws := by simp
      simpa [htake] using h2
    have hcarryEnd : (addScan ws v).2 < 4294967296 := by
      have htake : ws.take ws.length = ws := by simp
      simpa [htake] using hcarryLt
    exact ⟨lc, m, hloop, h0, h1, h2', blk, hm, hfEnd, hfrm, hcarryEnd⟩
  | succ f ih =>
    intro i lc m blk hfuel hile hi31 h0 h1 h2 h3 hcarryLt hm hf hfrm
    by_cases hlt : i < ws.length
    · have hprefLen : (addPref ws v i).length = ws.length :=
        addPref_length (Nat.le_of_lt hlt)
      have hlenws : ws.length ≤ 184 := by
        have h := hf.1.2.1
        rw [hprefLen] at h
        simpa [bnCapLimbs] using h
      have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
      have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.int IntTy.i32 ws.length) := by simpa [hprefLen] using hlenE0
      have hlen31 : ws.length < 2147483648 := by
        have h := hf.1.2.1; rw [hprefLen] at h; simp only [bnCapLimbs] at h; omega
      have hc1 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
        hlenE (evalBin_lt_i32_small i ws.length hi31 hlen31)
      have hcond1T : EvE Gen.prog ⟨lc, m, ro⟩ addCond1 (boolVal true) := by
        have hlt' : i < ws.length := hlt
        simpa [addCond1, hlt'] using hc1
      have hcarry64 : (addScan (ws.take i) v).2 < 18446744073709551616 := by omega
      have hcastZero64 : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (p := Gen.prog) (EvE.const (.int IntTy.i32 0)) bnCast_i32_u64_zero
      have hc2 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
        hcastZero64
        (bnEvalBin_ne_u64 (addScan (ws.take i) v).2 0 hcarry64 (by decide))
      by_cases hcarry0 : (addScan (ws.take i) v).2 = 0
      · -- early stop because carry became zero
        have hcond2F : EvE Gen.prog ⟨lc, m, ro⟩ addCond2 (boolVal false) := by
          have hdec : ¬ ((addScan (ws.take i) v).2 ≠ 0) := by simp [hcarry0]
          simpa [addCond2, hdec] using hc2
        have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ addCond (boolVal false) :=
          EvE.land_true hcond1T (truthy_boolVal true) hcond2F (truthy_boolVal false)
        have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ addLoopBody .brk ⟨lc, m, ro⟩ := by
          unfold addLoopBody
          exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small_loop0 .normal
            ⟨lc, m, ro⟩ := by
          rw [add_loop_eq]; exact ExS.loop_brk hbodyBrk
        obtain ⟨hlowEq, hcarryEq⟩ :=
          addScan_stop_zero (ws := ws) (v := v) (i := i) (Nat.le_of_lt hlt) hcarry0 hwords
        have hfEnd : BnFields blk o (addScan ws v).1 := by
          have h := hf; rw [hlowEq] at h; exact h
        have h2' : lc 2 = some (.int IntTy.u64 (addScan ws v).2) := by
          rw [hcarryEq]
          have h := h2
          rw [hcarry0] at h
          exact h
        have hcarryEnd : (addScan ws v).2 < 4294967296 := by
          rw [hcarryEq]; decide
        exact ⟨lc, m, hloop, h0, h1, h2', blk, hm, hfEnd, hfrm, hcarryEnd⟩
      · -- carry nonzero and i < len: execute one limb addition
        have hcond2T : EvE Gen.prog ⟨lc, m, ro⟩ addCond2 (boolVal true) := by
          have hdec : decide ((addScan (ws.take i) v).2 ≠ 0) = true := by simp [hcarry0]
          simpa [addCond2, hdec] using hc2
        have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ addCond (boolVal true) :=
          EvE.land_true hcond1T (truthy_boolVal true) hcond2T (truthy_boolVal true)
        have hbase : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
          evBnBaseVar h0 hm hf.1.1
        have hbound : o + 4 * i ≤ blk.length := by
          have hs := hf.1.1; simp only [bnStructSize] at hs; omega
        have hq : o + 4 * i + 4 ≤ blk.length := by
          have hs := hf.1.1; simp only [bnStructSize] at hs; omega
        have hptrIdx : EvE Gen.prog ⟨lc, m, ro⟩
            (.index (.field (.var 0) 0) (.var 3) 4) (.ptr b (o + 4 * i)) :=
          evIndexI32_4 hbase (EvE.var h3) hi31 hm hbound
        have hkind : i < (addPref ws v i).length := by rw [hprefLen]; exact hlt
        have hloadRaw : EvE Gen.prog ⟨lc, m, ro⟩ addLoadLimbExpr
            (.int IntTy.u32 ((addPref ws v i)[i]'hkind)) :=
          evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := .var 3)
            hm hf hbase (EvE.var h3) hkind
        have hget := addPref_get (ws := ws) (v := v) (i := i) hlt
        have hload : EvE Gen.prog ⟨lc, m, ro⟩
            (.load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4))
            (.int IntTy.u32 ws[i]) := by
          have hvalEq : ((addPref ws v i)[i]'hkind) = ws[i] := hget
          simpa [addLoadLimbExpr, hvalEq] using hloadRaw
        have hw : ws[i] < 4294967296 := hwords i hlt
        have hcastLimb : EvE Gen.prog ⟨lc, m, ro⟩
            (.cast IntTy.u64 (.load (.int IntTy.u32)
              (.index (.field (.var 0) 0) (.var 3) 4)))
            (.int IntTy.u64 ws[i]) :=
          evCastU64ofU32 hload hw
        let cur := ws[i] + (addScan (ws.take i) v).2
        have hcur64 : cur < 18446744073709551616 := by
          dsimp [cur]; omega
        have haddE : EvE Gen.prog ⟨lc, m, ro⟩ addCurExpr (.int IntTy.u64 cur) := by
          unfold addCurExpr
          exact EvE.bin hcastLimb (EvE.var h2)
            (bnEvalBin_add_u64 ws[i] (addScan (ws.take i) v).2
              (by omega) hcarry64 hcur64)
        let lc4 := lc.upd 4 (.int IntTy.u64 cur)
        have hset4 : ExS Gen.prog ⟨lc, m, ro⟩ (.set 4 addCurExpr) .normal
            ⟨lc4, m, ro⟩ := by
          dsimp [lc4]
          exact ExS.set (by simpa [cur] using haddE)
        have lc4_0 : lc4 0 = some (.ptr b o) := by simp [lc4, Locals.upd, h0]
        have lc4_1 : lc4 1 = some (.int IntTy.u32 v) := by simp [lc4, Locals.upd, h1]
        have lc4_3 : lc4 3 = some (.int IntTy.i32 i) := by simp [lc4, Locals.upd, h3]
        have lc4_4 : lc4 4 = some (.int IntTy.u64 cur) := by simp [lc4, Locals.upd]
        have hcurMod : cur % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
        have hbase4 : EvE Gen.prog ⟨lc4, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
          evBnBaseVar lc4_0 hm hf.1.1
        have hptrIdx4 : EvE Gen.prog ⟨lc4, m, ro⟩
            (.index (.field (.var 0) 0) (.var 3) 4) (.ptr b (o + 4 * i)) :=
          evIndexI32_4 hbase4 (EvE.var lc4_3) hi31 hm hbound
        have hcastLow : EvE Gen.prog ⟨lc4, m, ro⟩ (.cast IntTy.u32 (.var 4))
            (.int IntTy.u32 (cur % 4294967296)) :=
          EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) lc4_4) (bnCast_u64_u32 cur)
        let blk1 := splice blk (o + 4 * i) (encodeLE 4 (cur % 4294967296))
        let m1 := m.upd b blk1
        have hstoreLimb : ExS Gen.prog ⟨lc4, m, ro⟩
            (.store (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 3) 4)
              (.cast IntTy.u32 (.var 4))) .normal ⟨lc4, m1, ro⟩ := by
          have h := exsStoreU32At hptrIdx4 hcastLow hro hm hq
          simpa [m1, blk1] using h
        have hm1 : m1 b = some blk1 := by simp [m1]
        have hf1raw : BnFields blk1 o ((addPref ws v i).set i (cur % 4294967296)) :=
          hf.spliceLimb i hkind (cur % 4294967296) hcurMod
        have hprefSet : (addPref ws v i).set i (cur % 4294967296) =
            addPref ws v (i + 1) := by
          have h := addPref_set_succ (ws := ws) (v := v) (i := i) hlt
          simpa [cur] using h
        have hf1 : BnFields blk1 o (addPref ws v (i + 1)) := by
          have := hf1raw; rwa [hprefSet] at this
        have hqlen1 : (o + 4 * i) + (encodeLE 4 (cur % 4294967296)).length ≤ blk.length := by
          have hle := encodeLE_length 4 (cur % 4294967296); omega
        have hlo : o ≤ o + 4 * i := by omega
        have hhi : (o + 4 * i) + (encodeLE 4 (cur % 4294967296)).length ≤ o + bnStructSize := by
          have hle := encodeLE_length 4 (cur % 4294967296)
          have hs := hf.1.1; simp only [bnStructSize] at hs
          simp only [bnStructSize]; omega
        have hfrmStep : MemFrame m m1 b o := by
          have h := (MemFrame.refl m b o).upd_splice (b := b) (o := o) (q := o + 4 * i)
            (blk' := blk) (bs := encodeLE 4 (cur % 4294967296)) hlo hhi hm hqlen1
          simpa [m1, blk1] using h
        have hfrm1 : MemFrame orig m1 b o := by
          have h := hfrm.upd_splice (b := b) (o := o) (q := o + 4 * i)
            (blk' := blk) (bs := encodeLE 4 (cur % 4294967296)) hlo hhi hm hqlen1
          simpa [m1, blk1] using h
        have hcarryEqNext : (addScan (ws.take (i + 1)) v).2 = cur / 4294967296 := by
          have hnext := addScan_take_succ (ws := ws) (i := i) hlt v
          rw [hnext]
        have hshrE : EvE Gen.prog ⟨lc4, m1, ro⟩
            (.bin .shr (some IntTy.u64) (.var 4) (.const (.int IntTy.i32 32)))
            (.int IntTy.u64 (cur / 4294967296)) :=
          EvE.bin (EvE.var lc4_4) (EvE.const (.int IntTy.i32 32))
            (bnEvalBin_shr_u64_32 cur (by dsimp [cur]; omega))
        let lc5 := lc4.upd 2 (.int IntTy.u64 (cur / 4294967296))
        have hsetCarry : ExS Gen.prog ⟨lc4, m1, ro⟩
            (.set 2 (.bin .shr (some IntTy.u64) (.var 4) (.const (.int IntTy.i32 32)))) .normal
            ⟨lc5, m1, ro⟩ := by
          dsimp [lc5]; exact ExS.set hshrE
        have hbody : ExS Gen.prog ⟨lc, m, ro⟩ addLoopBody .normal ⟨lc5, m1, ro⟩ := by
          unfold addLoopBody
          exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
            (ExS.seq hset4 (ExS.seq (by simpa [m1, blk1, cur] using hstoreLimb)
              (by simpa [m1] using hsetCarry)))
        have lc5_0 : lc5 0 = some (.ptr b o) := by simp [lc5, Locals.upd, lc4_0]
        have lc5_1 : lc5 1 = some (.int IntTy.u32 v) := by simp [lc5, Locals.upd, lc4_1]
        have lc5_3 : lc5 3 = some (.int IntTy.i32 i) := by simp [lc5, Locals.upd, lc4_3]
        have lc5_2 : lc5 2 = some (.int IntTy.u64 (addScan (ws.take (i + 1)) v).2) := by
          simp [lc5, Locals.upd, hcarryEqNext]
        have hstepEv : EvE Gen.prog ⟨lc5, m1, ro⟩ (bnIncExpr 3) (.int IntTy.i32 (i + 1)) :=
          evI32AddOne (lc := lc5) (m := m1) (ro := ro) (j := 3) lc5_3 (by omega)
        have hstepExs : ExS Gen.prog ⟨lc5, m1, ro⟩ addLoopStep .normal
            ⟨lc5.upd 3 (.int IntTy.i32 (i + 1)), m1, ro⟩ := by
          unfold addLoopStep; exact ExS.set hstepEv
        let lc6 := lc5.upd 3 (.int IntTy.i32 (i + 1))
        have lc6_0 : lc6 0 = some (.ptr b o) := by simp [lc6, Locals.upd, lc5_0]
        have lc6_1 : lc6 1 = some (.int IntTy.u32 v) := by simp [lc6, Locals.upd, lc5_1]
        have lc6_2 : lc6 2 = some (.int IntTy.u64 (addScan (ws.take (i + 1)) v).2) := by
          simp [lc6, Locals.upd, lc5_2]
        have lc6_3 : lc6 3 = some (.int IntTy.i32 (i + 1)) := by simp [lc6, Locals.upd]
        have hcarryNext : (addScan (ws.take (i + 1)) v).2 < 4294967296 := by
          rw [hcarryEqNext]
          have hcurB2 : cur < 4294967296 * 4294967296 := by
            have hc := hcur64
            have hw := hw
            have hcarryBound := hcarryLt
            have h2B : 2 * 4294967296 ≤ 4294967296 * 4294967296 := by decide
            omega
          exact Nat.div_lt_of_lt_mul (n := 4294967296) (k := 4294967296) hcurB2
        have hfuel1 : ws.length - (i + 1) ≤ f := by omega
        have hile1 : i + 1 ≤ ws.length := by omega
        have hi31_1 : i + 1 < 2147483648 := by omega
        obtain ⟨lc', m', hloop, h0', h1', h2', hblk⟩ :=
          ih (i + 1) lc6 m1 blk1 hfuel1 hile1 hi31_1 lc6_0 lc6_1 lc6_2 lc6_3 hcarryNext
            hm1 hf1 hfrm1
        have hloopExs : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small_loop0 .normal
            ⟨lc', m', ro⟩ := by
          rw [add_loop_eq]
          refine ExS.loop_next hbody (Or.inl rfl) ?_ hloop
          simpa [lc6] using hstepExs
        exact ⟨lc', m', hloopExs, h0', h1', h2', hblk⟩
    · have hiEq : i = ws.length := by omega
      subst i
      have hprefLen : (addPref ws v ws.length).length = ws.length := by
        rw [addPref_length (Nat.le_refl _)]
      have hprefEnd : addPref ws v ws.length = (addScan ws v).1 := by simp [addPref]
      have hlenE0 := evBnLen736 (ro := ro) h0 hm hf
      have hlenE : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.int IntTy.i32 ws.length) := by simpa [hprefLen] using hlenE0
      have hlen31 : ws.length < 2147483648 := by
        have h := hf.1.2.1; rw [hprefLen] at h; simp only [bnCapLimbs] at h; omega
      have hc1 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 3) h3)
        hlenE (evalBin_lt_i32_small ws.length ws.length hi31 hlen31)
      have hnot : ¬ (ws.length < ws.length) := by omega
      have hcond1F : EvE Gen.prog ⟨lc, m, ro⟩ addCond1 (boolVal false) := by
        simpa [addCond1, hnot] using hc1
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ addCond (boolVal false) :=
        EvE.land_false hcond1F (truthy_boolVal false)
      have hbodyBrk : ExS Gen.prog ⟨lc, m, ro⟩ addLoopBody .brk ⟨lc, m, ro⟩ := by
        unfold addLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [add_loop_eq]; exact ExS.loop_brk hbodyBrk
      have hfEnd : BnFields blk o (addScan ws v).1 := by
        have h := hf; rw [hprefEnd] at h; exact h
      have h2' : lc 2 = some (.int IntTy.u64 (addScan ws v).2) := by
        have htake : ws.take ws.length = ws := by simp
        simpa [htake] using h2
      have hcarryEnd : (addScan ws v).2 < 4294967296 := by
        have htake : ws.take ws.length = ws := by simp
        simpa [htake] using hcarryLt
      exact ⟨lc, m, hloop, h0, h1, h2', blk, hm, hfEnd, hfrm, hcarryEnd⟩


theorem addResult_eq_zero {ws v} (h : (addScan ws v).2 = 0) :
    addResult ws v = (addScan ws v).1 := by
  unfold addResult; dsimp only; rw [if_pos h]

theorem addResult_eq_append {ws v} (h : (addScan ws v).2 ≠ 0) :
    addResult ws v = (addScan ws v).1 ++ [(addScan ws v).2] := by
  unfold addResult; dsimp only; rw [if_neg h]

theorem tg3json__bn_add_small_spec
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (v : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 v))
    (hAt : BnAt m b o ws) (hv : v < 4294967296) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
        (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0))))
        ⟨lc', m', ro⟩ ∧
      (addFits ws v →
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (addResult ws v) ∧
          bnVal (addResult ws v) = bnVal ws + v ∧ MemFrame m m' b o) ∧
      (¬ addFits ws v →
        ∃ blk', m' b = some blk' ∧ BnFields blk' o (addScan ws v).1 ∧
          MemFrame m m' b o) := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  let lcA := lc.upd 2 (.int IntTy.u64 v)
  have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.var 1))
      (.int IntTy.u64 v) :=
    EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
      (bnCast_u32_u64 v hv)
  have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 2 (.cast IntTy.u64 (.var 1))) .normal ⟨lcA, m, ro⟩ :=
    ExS.set hcast0
  have h0A : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have h1A : lcA 1 = some (.int IntTy.u32 v) := by simp [lcA, Locals.upd, h1]
  have h2A : lcA 2 = some (.int IntTy.u64 v) := by simp [lcA, Locals.upd]
  let lcB := lcA.upd 3 (.int IntTy.i32 0)
  have hset3 : ExS Gen.prog ⟨lcA, m, ro⟩
      (.set 3 (.const (.int IntTy.i32 0))) .normal ⟨lcB, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.i32 0))
  have h0B : lcB 0 = some (.ptr b o) := by simp [lcB, Locals.upd, h0A]
  have h1B : lcB 1 = some (.int IntTy.u32 v) := by simp [lcB, Locals.upd, h1A]
  have hcarry0v : (addScan (ws.take 0) v).2 = v := by
    change v = v; rfl
  have h2B : lcB 2 = some (.int IntTy.u64 (addScan (ws.take 0) v).2) := by
    have h2B0 : lcB 2 = lcA 2 := by simp [lcB, Locals.upd]
    rw [hcarry0v]
    exact h2B0.trans h2A
  have h3B : lcB 3 = some (.int IntTy.i32 0) := by simp [lcB, Locals.upd]
  have hcarry0B : (addScan (ws.take 0) v).2 < 4294967296 := by
    rw [hcarry0v]; exact hv
  have hf0 : BnFields blk o (addPref ws v 0) := by
    have hp : addPref ws v 0 = ws := by simp [addPref, addScan]
    rw [hp]; exact hf
  obtain ⟨lc', m', hloop, h0', h1', h2', hblk'⟩ :=
    bn_add_loop_correct ro b o ws v m hro hv hf.1.2.2.1 ws.length 0 lcB m blk
      (by simp) (Nat.zero_le _) (by decide) h0B h1B h2B h3B hcarry0B hm hf0
      (MemFrame.refl m b o)
  obtain ⟨blk', hm', hf', hfrm', hcarryLt'⟩ := hblk'
  let list0 := (addScan ws v).1
  let carry := (addScan ws v).2
  have hlistLen : list0.length = ws.length := by
    unfold list0; rw [addScan_fst_length]
  have h2'c : lc' 2 = some (.int IntTy.u64 carry) := h2'
  have hcarry64 : carry < 18446744073709551616 := by omega
  have hcastZero64 : EvE Gen.prog ⟨lc', m', ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (p := Gen.prog) (EvE.const (.int IntTy.i32 0)) bnCast_i32_u64_zero
  have hneE : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr
      (boolVal (decide (carry ≠ 0))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc', m', ro⟩) h2'c) hcastZero64
      (bnEvalBin_ne_u64 carry 0 hcarry64 (by decide))
  have hlenAll0 := evBnLen736 (ro := ro) h0' hm' hf'
  have hlenAll : EvE Gen.prog ⟨lc', m', ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) := by
    simpa [list0, hlistLen] using hlenAll0
  have hlenSmall : ws.length < 2147483648 := by
    have h := hf'.1.2.1
    rw [hlistLen] at h
    simp only [bnCapLimbs] at h
    omega
  have hgeRaw := EvE.bin hlenAll (EvE.const (.int IntTy.i32 184))
    (evalBin_ge_i32 ws.length 184 hlenSmall (by decide))
  have hgeE : EvE Gen.prog ⟨lc', m', ro⟩
      (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.const (.int IntTy.i32 184)))
      (boolVal (decide (ws.length ≥ 184))) := by
    simpa using hgeRaw
  have hcastZero32 : EvE Gen.prog ⟨lc', m', ro⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) :=
    EvE.cast (p := Gen.prog) (EvE.const (.int IntTy.i32 0)) bnCast_i32_u32_zero
  by_cases hcarry0 : carry = 0
  · -- carry = 0: skip extension, skip special, return 1
    have hfits : addFits ws v := Or.inl hcarry0
    have hcondF : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr (boolVal false) := by
      have hdec : ¬ (carry ≠ 0) := by simp [hcarry0]
      simpa [hdec] using hneE
    have hiteSkip : ExS Gen.prog ⟨lc', m', ro⟩
        (.ite mulCarryNeExpr mulExtendStmt .skip) .normal ⟨lc', m', ro⟩ :=
      ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    -- special branch condition is always false here
    have hspecF : EvE Gen.prog ⟨lc', m', ro⟩ addSpecialCond (boolVal false) := by
      by_cases hlen0 : ws.length = 0
      · have hwsnil : ws = [] := List.eq_nil_of_length_eq_zero hlen0
        have hcarryv : carry = v := by simp [carry, hwsnil, addScan]
        have hv0 : v = 0 := by omega
        have hlenEq : EvE Gen.prog ⟨lc', m', ro⟩
            (.bin .eq (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
              (.const (.int IntTy.i32 0))) (boolVal true) := by
          have hraw := EvE.bin hlenAll (EvE.const (.int IntTy.i32 0))
            (evalBin_eq_i32_zero ws.length (by omega))
          simpa [hlen0] using hraw
        have hcastV0 : EvE Gen.prog ⟨lc', m', ro⟩
            (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) := hcastZero32
        have hneV : EvE Gen.prog ⟨lc', m', ro⟩
            (.bin .ne (some IntTy.u32) (.var 1) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
            (boolVal false) := by
          have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc', m', ro⟩) h1') hcastV0
            (bnEvalBin_ne_u32 v 0 hv (by decide))
          have hnot : ¬ (v ≠ 0) := by simp [hv0]
          simpa [hnot] using hraw
        exact EvE.land_true hlenEq (truthy_boolVal true) hneV (truthy_boolVal false)
      · have hlenEqF : EvE Gen.prog ⟨lc', m', ro⟩
            (.bin .eq (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
              (.const (.int IntTy.i32 0))) (boolVal false) := by
          have hraw := EvE.bin hlenAll (EvE.const (.int IntTy.i32 0))
            (evalBin_eq_i32_zero ws.length (by omega))
          have hdec : ¬ (ws.length = 0) := hlen0
          simpa [hdec] using hraw
        exact EvE.land_false hlenEqF (truthy_boolVal false)
    have hspecSkip : ExS Gen.prog ⟨lc', m', ro⟩ addSpecialStmt .normal ⟨lc', m', ro⟩ := by
      unfold addSpecialStmt
      exact ExS.ite (bc := false) hspecF (truthy_boolVal false) ExS.skip
    have hret1 : ExS Gen.prog ⟨lc', m', ro⟩
        (.ret (some (.const (.int IntTy.i32 1)))) (.ret (some (.int IntTy.i32 1)))
        ⟨lc', m', ro⟩ :=
      ExS.ret (EvE.const (.int IntTy.i32 1))
    have htail : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ := by
      unfold addTailStmt
      exact ExS.seq hiteSkip (ExS.seq hspecSkip hret1)
    have htail' : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
        (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', m', ro⟩ := by
      simpa [hfits] using htail
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
        (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', m', ro⟩ := by
      rw [add_body_eq]
      unfold addBodyStmt
      exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
    have hresEq : addResult ws v = list0 := addResult_eq_zero hcarry0
    have hfRes : BnFields blk' o (addResult ws v) := by rw [hresEq]; exact hf'
    refine ⟨lc', m', hbody, ?_, ?_⟩
    · intro _; exact ⟨blk', hm', hfRes, addResult_val ws v, hfrm'⟩
    · intro hnot; exact absurd hfits hnot
  · -- carry ≠ 0
    have hcondT : EvE Gen.prog ⟨lc', m', ro⟩ mulCarryNeExpr (boolVal true) := by
      have hdec : decide (carry ≠ 0) = true := by simp [hcarry0]
      simpa [hdec] using hneE
    by_cases hcap : ws.length ≥ 184
    · -- overflow
      have hfitsFalse : ¬ addFits ws v := by
        intro h; rcases h with hc | hlen; exact hcarry0 hc; omega
      have hcapT : EvE Gen.prog ⟨lc', m', ro⟩
          (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 184))) (boolVal true) := by
        have hdec : decide (ws.length ≥ 184) = true := by simp [hcap]
        simpa [hdec] using hgeE
      have hcapExs : ExS Gen.prog ⟨lc', m', ro⟩ mulCapCheckStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
        unfold mulCapCheckStmt
        exact ExS.ite (bc := true) hcapT (truthy_boolVal true)
          (ExS.ret (EvE.const (.int IntTy.i32 0)))
      have hExt : ExS Gen.prog ⟨lc', m', ro⟩ mulExtendStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := ExS.seq_ret hcapExs
      have hiteRet : ExS Gen.prog ⟨lc', m', ro⟩
          (.ite mulCarryNeExpr mulExtendStmt .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hExt
      have htail : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
        unfold addTailStmt
        exact ExS.seq_ret hiteRet
      have htail' : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
          (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', m', ro⟩ := by
        simpa [hfitsFalse] using htail
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
          (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', m', ro⟩ := by
        rw [add_body_eq]
        unfold addBodyStmt
        exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
      refine ⟨lc', m', hbody, ?_, ?_⟩
      · intro hfit; exact absurd hfit hfitsFalse
      · intro _; exact ⟨blk', hm', hf', hfrm'⟩
    · -- fits: extend and skip special
      have hlenLt : ws.length < 184 := by omega
      have hfitsTrue : addFits ws v := Or.inr hlenLt
      have hcapF : EvE Gen.prog ⟨lc', m', ro⟩
          (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 184))) (boolVal false) := by
        have hdec : ¬ (ws.length ≥ 184) := by omega
        simpa [hdec] using hgeE
      have hbase1 : EvE Gen.prog ⟨lc', m', ro⟩ (.field (.var 0) 0) (.ptr b o) :=
        evBnBaseVar h0' hm' hf'.1.1
      have hboundExt : o + 4 * ws.length ≤ blk'.length := by
        have hs := hf'.1.1; simp only [bnStructSize] at hs; omega
      have hptrExt : EvE Gen.prog ⟨lc', m', ro⟩
          (.index (.field (.var 0) 0) (.load (.int IntTy.i32) (.field (.var 0) 736)) 4)
          (.ptr b (o + 4 * ws.length)) :=
        evIndexI32_4 hbase1 hlenAll (by omega) hm' hboundExt
      have hcastCarry : EvE Gen.prog ⟨lc', m', ro⟩
          (.cast IntTy.u32 (.var 2)) (.int IntTy.u32 carry) := by
        have h := EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc', m', ro⟩) h2'c)
          (bnCast_u64_u32 carry)
        have hmod : carry % 4294967296 = carry := by
          change (addScan ws v).2 % 4294967296 = (addScan ws v).2
          exact Nat.mod_eq_of_lt hcarryLt'
        simpa [hmod] using h
      have hqExt : o + 4 * ws.length + 4 ≤ blk'.length := by
        have hs := hf'.1.1; simp only [bnStructSize] at hs; omega
      let blk1 := splice blk' (o + 4 * ws.length) (encodeLE 4 carry)
      let m1 := m'.upd b blk1
      have hstoreLimb : ExS Gen.prog ⟨lc', m', ro⟩ mulStoreExtLimbStmt .normal
          ⟨lc', m1, ro⟩ := by
        have h := exsStoreU32At hptrExt hcastCarry hro hm' hqExt
        simpa [mulStoreExtLimbStmt, m1, blk1] using h
      have hm1 : m1 b = some blk1 := by simp [m1]
      have hcapList : list0.length < bnCapLimbs := by
        simp only [bnCapLimbs]; omega
      have hfInter : BnFields blk1 o list0 := by
        have h := BnFields.spliceLimbExtendOnly (blk := blk') (o := o) (ws := list0)
          hf' hcapList carry hcarryLt'
        rw [hlistLen] at h
        exact h
      have haddrLen : EvE Gen.prog ⟨lc', m1, ro⟩ (.field (.var 0) 736)
          (.ptr b (o + 736)) := by
        have hs := hfInter.1.1; simp only [bnStructSize] at hs
        exact evFieldPtr lc' m1 ro 0 b o blk1 h0' hm1 736 (by omega)
      have hlen2_0 := evBnLen736 (ro := ro) h0' hm1 hfInter
      have hlen2 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 ws.length) := by
        simpa [hlistLen] using hlen2_0
      have hcastLen0 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
          (.int IntTy.i32 ws.length) :=
        EvE.cast hlen2 (evalCast_i32_i32_lt ws.length (by omega))
      have hconst1 : EvE Gen.prog ⟨lc', m1, ro⟩
          (.const (.int IntTy.i32 1)) (.int IntTy.i32 1) :=
        EvE.const (.int IntTy.i32 1)
      have haddLen : EvE Gen.prog ⟨lc', m1, ro⟩
          (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (ws.length + 1)) :=
        EvE.bin hcastLen0 hconst1
          (bnEvalBin_add_i32 ws.length 1 (by omega) (by decide) (by omega))
      have hcastLen : EvE Gen.prog ⟨lc', m1, ro⟩
          (.cast IntTy.i32 (.bin .add (some IntTy.i32)
            (.cast IntTy.i32 (.load (.int IntTy.i32) (.field (.var 0) 736)))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 (ws.length + 1)) :=
        EvE.cast haddLen (evalCast_i32_i32_lt (ws.length + 1) (by omega))
      have hqLenField : o + 736 + 4 ≤ blk1.length := by
        have hs := hfInter.1.1; simp only [bnStructSize] at hs; omega
      let blkFinal := splice blk1 (o + 736) (encodeLE 4 (ws.length + 1))
      let mF := m'.upd b blkFinal
      have hmEq : m1.upd b blkFinal = mF := by
        simp [m1, mF, Mem.upd_upd]
      have hstoreLen : ExS Gen.prog ⟨lc', m1, ro⟩ mulStoreLenStmt .normal
          ⟨lc', mF, ro⟩ := by
        have h := exsStoreI32At haddrLen hcastLen hro hm1 hqLenField
        have h' : ExS Gen.prog ⟨lc', m1, ro⟩ mulStoreLenStmt .normal
            ⟨lc', m1.upd b blkFinal, ro⟩ := by
          simpa [mulStoreLenStmt, blkFinal] using h
        simpa [hmEq] using h'
      have hresEq : addResult ws v = list0 ++ [carry] := addResult_eq_append hcarry0
      have hfFinal := BnFields.spliceLimbExtendSetLen (blk := blk') (o := o)
        (ws := list0) hf' hcapList carry hcarryLt'
      have hfRes : BnFields blkFinal o (addResult ws v) := by
        rw [hresEq]
        simpa [blkFinal, blk1, hlistLen, bnLenOff] using hfFinal
      have hqLen1 : (o + 4 * ws.length) + (encodeLE 4 carry).length ≤ blk'.length := by
        have hle := encodeLE_length 4 carry; omega
      have hlo1 : o ≤ o + 4 * ws.length := by omega
      have hhi1 : (o + 4 * ws.length) + (encodeLE 4 carry).length ≤ o + bnStructSize := by
        have hle := encodeLE_length 4 carry; simp only [bnStructSize]; omega
      have hfrm1 : MemFrame m m1 b o := by
        have h := hfrm'.upd_splice (b := b) (o := o) (q := o + 4 * ws.length)
          (blk' := blk') (bs := encodeLE 4 carry) hlo1 hhi1 hm' hqLen1
        simpa [m1, blk1] using h
      have hqLen2 : (o + 736) + (encodeLE 4 (ws.length + 1)).length ≤ blk1.length := by
        have hle := encodeLE_length 4 (ws.length + 1)
        have hs := hfInter.1.1; simp only [bnStructSize] at hs; omega
      have hhi2 : (o + 736) + (encodeLE 4 (ws.length + 1)).length ≤ o + bnStructSize := by
        have hle := encodeLE_length 4 (ws.length + 1); simp only [bnStructSize]; omega
      have hfrmF : MemFrame m mF b o := by
        have h := hfrm1.upd_splice (b := b) (o := o) (q := o + 736)
          (blk' := blk1) (bs := encodeLE 4 (ws.length + 1)) (by omega) hhi2 hm1 hqLen2
        simpa [m1, mF, blkFinal, Mem.upd_upd] using h
      -- cap check false, extension normal
      have hcapExs : ExS Gen.prog ⟨lc', m', ro⟩ mulCapCheckStmt .normal ⟨lc', m', ro⟩ := by
        unfold mulCapCheckStmt
        exact ExS.ite (bc := false) hcapF (truthy_boolVal false) ExS.skip
      have hstores : ExS Gen.prog ⟨lc', m', ro⟩
          (.seq mulStoreExtLimbStmt mulStoreLenStmt) .normal ⟨lc', mF, ro⟩ :=
        ExS.seq hstoreLimb hstoreLen
      have hExt : ExS Gen.prog ⟨lc', m', ro⟩ mulExtendStmt .normal ⟨lc', mF, ro⟩ := by
        unfold mulExtendStmt
        exact ExS.seq hcapExs hstores
      have hiteNorm : ExS Gen.prog ⟨lc', m', ro⟩
          (.ite mulCarryNeExpr mulExtendStmt .skip) .normal ⟨lc', mF, ro⟩ :=
        ExS.ite (bc := true) hcondT (truthy_boolVal true) hExt
      -- special branch false after extension (len = ws.length+1 > 0)
      have hmF : mF b = some blkFinal := by
        simpa [mF] using Mem.upd_same m' b blkFinal
      have hlenSpec0 := evBnLen736 (ro := ro) h0' hmF hfRes
      have hlenSpec : EvE Gen.prog ⟨lc', mF, ro⟩
          (.load (.int IntTy.i32) (.field (.var 0) 736)) (.int IntTy.i32 (ws.length + 1)) := by
        have hrLen : (addResult ws v).length = ws.length + 1 := by
          rw [hresEq]
          rw [List.length_append]
          simp [hlistLen]
        simpa [hrLen] using hlenSpec0
      have hspecF : EvE Gen.prog ⟨lc', mF, ro⟩ addSpecialCond (boolVal false) := by
        have hlenEqF : EvE Gen.prog ⟨lc', mF, ro⟩
            (.bin .eq (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
              (.const (.int IntTy.i32 0))) (boolVal false) := by
          have hraw := EvE.bin hlenSpec (EvE.const (.int IntTy.i32 0))
            (evalBin_eq_i32_zero (ws.length + 1) (by omega))
          have hne0 : ¬ (ws.length + 1 = 0) := by omega
          simpa [hne0] using hraw
        exact EvE.land_false hlenEqF (truthy_boolVal false)
      have hspecSkip : ExS Gen.prog ⟨lc', mF, ro⟩ addSpecialStmt .normal ⟨lc', mF, ro⟩ := by
        unfold addSpecialStmt
        exact ExS.ite (bc := false) hspecF (truthy_boolVal false) ExS.skip
      have hret1 : ExS Gen.prog ⟨lc', mF, ro⟩
          (.ret (some (.const (.int IntTy.i32 1)))) (.ret (some (.int IntTy.i32 1)))
          ⟨lc', mF, ro⟩ :=
        ExS.ret (EvE.const (.int IntTy.i32 1))
      have htail : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
          (.ret (some (.int IntTy.i32 1))) ⟨lc', mF, ro⟩ := by
        unfold addTailStmt
        exact ExS.seq hiteNorm (ExS.seq hspecSkip hret1)
      have htail' : ExS Gen.prog ⟨lc', m', ro⟩ addTailStmt
          (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', mF, ro⟩ := by
        simpa [hfitsTrue] using htail
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
          (.ret (some (.int IntTy.i32 (if addFits ws v then 1 else 0)))) ⟨lc', mF, ro⟩ := by
        rw [add_body_eq]
        unfold addBodyStmt
        exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) htail')
      refine ⟨lc', mF, hbody, ?_, ?_⟩
      · intro _
        exact ⟨blkFinal, hmF, hfRes, addResult_val ws v, hfrmF⟩
      · intro hnot; exact absurd hfitsTrue hnot


theorem addScan_acc_words_lt (l : List Nat) (c : Nat) (acc : List Nat)
    (hacc : ∀ w ∈ acc, w < 4294967296) :
    ∀ w ∈ (l.foldl addStepState (acc, c)).1, w < 4294967296 := by
  induction l generalizing acc c with
  | nil => simpa using hacc
  | cons w rest ih =>
    have hstep : addStepState (acc, c) w =
        (acc ++ [(w + c) % 4294967296], (w + c) / 4294967296) := rfl
    rw [List.foldl_cons, hstep]
    apply ih
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hacc x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.mod_lt _ (by decide)

theorem addScan_words_lt (l : List Nat) (c : Nat) (i : Nat)
    (hi : i < (addScan l c).1.length) :
    (addScan l c).1[i] < 4294967296 := by
  have hmem : (addScan l c).1[i]'hi ∈ (addScan l c).1 := List.getElem_mem hi
  have hall := addScan_acc_words_lt l c [] (by intro w hw; simp at hw)
  exact hall _ hmem

theorem bnVal_ge_pow_pred_of_canon {ws : List Nat} (hcanon : BnCanon ws)
    (hne : ws ≠ []) :
    4294967296 ^ (ws.length - 1) ≤ bnVal ws := by
  have hsome : ws.getLast? ≠ none := by
    intro h; rw [List.getLast?_eq_none_iff] at h; exact hne h
  cases hwl : ws.getLast? with
  | none => exact absurd hwl hsome
  | some v =>
    have hv : v ≠ 0 := by intro hv0; apply hcanon; rw [hwl, hv0]
    obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.mp hwl
    have hpslen : ps.length = ws.length - 1 := by rw [hps]; simp
    have hwsv : bnVal ws = bnVal ps + 4294967296 ^ ps.length * v := by
      rw [hps, bnVal_single]
    rw [← hpslen, hwsv]
    have hv1 : 1 ≤ v := by omega
    have hmul : 4294967296 ^ ps.length * 1 ≤ 4294967296 ^ ps.length * v :=
      Nat.mul_le_mul (Nat.le_refl _) hv1
    omega

theorem bnVal_lt_pow_pred_of_last_zero {l : List Nat} (hne : l ≠ [])
    (hlast : l.getLast? = some 0)
    (hwords : ∀ w ∈ l, w < 4294967296) :
    bnVal l < 4294967296 ^ (l.length - 1) := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : l.length = ys.length + 1 := by rw [hys]; simp
  have hval : bnVal l = bnVal ys := by rw [hys]; simp [bnVal_single]
  have hyswords : ∀ w ∈ ys, w < 4294967296 := by
    intro w hw; apply hwords; rw [hys]; exact List.mem_append_left _ hw
  have hlt := bnVal_lt_pow hyswords
  rw [hval, hlen]
  simpa using hlt

theorem addResult_canon {ws : List Nat} {v : Nat} (hcanon : BnCanon ws)
    (hwords : ∀ i (hi : i < ws.length), ws[i] < 4294967296) :
    BnCanon (addResult ws v) := by
  by_cases hc : (addScan ws v).2 = 0
  · rw [addResult_eq_zero hc]
    let l := (addScan ws v).1
    have hlen : l.length = ws.length := by
      unfold l; exact addScan_fst_length ws v
    have hwordsL : ∀ w ∈ l, w < 4294967296 := by
      intro w hw
      rw [List.mem_iff_getElem] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      exact addScan_words_lt ws v i hi
    have hval : bnVal l = bnVal ws + v := by
      have h := addScan_attach ws v
      rw [hc, Nat.mul_zero, Nat.add_zero] at h
      exact h
    have hlast : l.getLast? ≠ some 0 := by
      intro hl
      by_cases hwsnil : ws = []
      · have hlen0 : l.length = 0 := by rw [hlen, hwsnil]; rfl
        have hnil : l = [] := List.eq_nil_of_length_eq_zero hlen0
        rw [hnil] at hl; simp at hl
      · have hlne : l ≠ [] := by
          intro hnil; apply hwsnil
          apply List.eq_nil_of_length_eq_zero
          rw [← hlen, hnil]; rfl
        have hlt := bnVal_lt_pow_pred_of_last_zero hlne hl hwordsL
        have hge := bnVal_ge_pow_pred_of_canon hcanon hwsnil
        have hlt2 : bnVal l < 4294967296 ^ (ws.length - 1) := by
          have h0 := hlt
          rw [hlen] at h0
          exact h0
        have hvalE : bnVal l = bnVal ws + v := hval
        omega
    exact hlast
  · rw [addResult_eq_append hc]
    exact bnCanon_append_single hc

theorem tg3json__bn_add_small_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (v : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 v))
    (hAt : BnAt m b o ws) (hv : v < 4294967296)
    (hfit : addFits ws v) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ ∧
      BnAt m' b o (addResult ws v) ∧
      bnVal (addResult ws v) = bnVal ws + v ∧
      MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  obtain ⟨lc', m', hEx, hpost, _⟩ :=
    tg3json__bn_add_small_spec lc m ro b o ws v h0 h1
      ⟨blk, hm, hf, hcanon⟩ hv hro
  have hEx1 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc', m', ro⟩ := by
    simpa [hfit] using hEx
  obtain ⟨blk', hm', hf', hval, hfrm⟩ := hpost hfit
  have hbn : BnCanon (addResult ws v) := addResult_canon hcanon hf.1.2.2.1
  exact ⟨lc', m', hEx1, ⟨blk', hm', hf', hbn⟩, hval, hfrm⟩

theorem tg3json__bn_add_small_fail
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat) (v : Nat)
    (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 v))
    (hAt : BnAt m b o ws) (hv : v < 4294967296)
    (hnotfit : ¬ addFits ws v) (hro : ro = false) :
    ∃ lc' m',
      ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ ∧
      ∃ blk', m' b = some blk' ∧ BnFields blk' o (addScan ws v).1 ∧
        MemFrame m m' b o := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  obtain ⟨lc', m', hEx, _, hfail⟩ :=
    tg3json__bn_add_small_spec lc m ro b o ws v h0 h1
      ⟨blk, hm, hf, hcanon⟩ hv hro
  have hEx0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_add_small.body
      (.ret (some (.int IntTy.i32 0))) ⟨lc', m', ro⟩ := by
    simpa [hnotfit] using hEx
  exact ⟨lc', m', hEx0, hfail hnotfit⟩


theorem bnEvalBin_mul_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hab : a * b < 2147483648) :
    evalBin .mul (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (.int IntTy.i32 (a * b)) := by
  have h1 := bnToInt_i32_lt_half ha
  have h2 := bnToInt_i32_lt_half hb
  have hz : (a : Int) * (b : Int) = ((a * b : Nat) : Int) := by
    simp
  have hrange : IntTy.i32.inRange ((a : Int) * (b : Int)) = true := by
    rw [hz]; exact bnInRange_i32 hab
  simp only [evalBin, isPtr, Bool.and_false, Bool.false_eq_true, if_false,
    evalBinInt, binInt, intOf, if_true, Res.bind_eq, Res.bind_ok]
  rw [h1, h2]
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  change (arith IntTy.i32 ((a : Int) * (b : Int)) = .ok (.int IntTy.i32 (a * b)))
  unfold arith
  simp only [show IntTy.i32.signed = true from rfl, if_true]
  rw [if_pos hrange]
  simp only [IntTy.wrap, IntTy.modulus, IntTy.i32, IntTy.width]
  rw [show (((2 ^ 32 : Nat) : Int)) = 4294967296 by decide, hz]
  have h0 : (0 : Int) ≤ ((a * b : Nat) : Int) := by omega
  have h1 : ((a * b : Nat) : Int) < 4294967296 := by omega
  rw [Int.emod_eq_of_lt h0 h1, Int.toNat_natCast]

theorem wordBitLen_step {x : Nat} (hx : x ≠ 0) :
    wordBitLen x = wordBitLen (x / 2) + 1 := by
  unfold wordBitLen
  have hlog := Nat.log2_def x
  by_cases h1 : x = 1
  · subst h1
    have hnot2 : ¬ (2 ≤ 1) := by omega
    have hld : Nat.log2 1 = 0 := by rw [Nat.log2_def]; simp [hnot2]
    have hdiv : 1 / 2 = 0 := rfl
    rw [hld, hdiv]; simp
  · have hx2 : 2 ≤ x := by omega
    have hdivpos : x / 2 ≠ 0 := by
      have hp : 0 < x / 2 := Nat.div_pos hx2 (by decide)
      omega
    rw [hlog, if_pos hx2]
    have hld2 : Nat.log2 (x / 2) = Nat.log2 (x / 2) := rfl
    simp [hdivpos]
    omega

theorem wordBitLen_le_32 {x : Nat} (hx : x < 4294967296) : wordBitLen x ≤ 32 := by
  unfold wordBitLen
  by_cases h0 : x = 0
  · simp [h0]
  · have hlt := (Nat.log2_lt (n := x) (k := 32) h0).mpr (by omega)
    simp [h0]; omega

/-! ## `tg3json__bn_bitlen` -/

def blCond : Expr :=
  .bin .eq (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
    (.const (.int IntTy.i32 0))

def blSet1 : Stmt :=
  .set 1 (.load (.int IntTy.u32)
    (.index (.field (.var 0) 0)
      (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.const (.int IntTy.i32 1))) 4))

def blLoopCond : Expr :=
  .bin .ne (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 0))

def blLoopBody : Stmt :=
  .ite blLoopCond
    (.seq
      (.set 1 (.cast IntTy.u32
        (.bin .shr (some IntTy.u32) (.cast IntTy.u32 (.var 1))
          (.const (.int IntTy.i32 1)))))
      (.set 2 (.cast IntTy.i32
        (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 2))
          (.const (.int IntTy.i32 1))))))
    .brk

theorem bl_loop_eq : Gen.tg3json__bn_bitlen_loop0 = .loop blLoopBody .skip := rfl

def blRetExpr : Expr :=
  .bin .add (some IntTy.i32)
    (.bin .mul (some IntTy.i32)
      (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
        (.const (.int IntTy.i32 1)))
      (.const (.int IntTy.i32 32)))
    (.var 2)

def blBodyStmt : Stmt :=
  .seq (.set 2 (.const (.int IntTy.i32 0)))
    (.seq (.ite blCond (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq blSet1
        (.seq Gen.tg3json__bn_bitlen_loop0 (.ret (some blRetExpr)))))

theorem bl_body_eq : Gen.tg3json__bn_bitlen.body = blBodyStmt := rfl

theorem bn_bitlen_loop_correct (ro : Bool) :
    ∀ (fuel x b : Nat) (lc : Locals) (m : Mem),
      wordBitLen x ≤ fuel → x < 4294967296 →
      b + wordBitLen x < 2147483648 →
      lc 1 = some (.int IntTy.u32 x) →
      lc 2 = some (.int IntTy.i32 b) →
      ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_loop0 .normal
          ⟨lc', m, ro⟩ ∧
        lc' 1 = some (.int IntTy.u32 0) ∧
        lc' 2 = some (.int IntTy.i32 (b + wordBitLen x)) ∧
        lc' 0 = lc 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x b lc m hfuel hx hbsum h1 h2
    by_cases hx0 : x = 0
    · have hw0 : wordBitLen x = 0 := by simp [wordBitLen, hx0]
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ blLoopCond (boolVal false) := by
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 1) h1)
          (EvE.const (.int IntTy.u32 0))
          (bnEvalBin_ne_u32 x 0 hx (by decide))
        have hnot : ¬ (x ≠ 0) := by simp [hx0]
        simpa [blLoopCond, hnot] using hraw
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ blLoopBody .brk ⟨lc, m, ro⟩ := by
        unfold blLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [bl_loop_eq]; exact ExS.loop_brk hbody
      have h1' : lc 1 = some (.int IntTy.u32 0) := by simpa [hx0] using h1
      have h2' : lc 2 = some (.int IntTy.i32 (b + wordBitLen x)) := by
        simpa [hw0] using h2
      exact ⟨lc, hloop, h1', h2', rfl⟩
    · have hwpos : 1 ≤ wordBitLen x := by
        unfold wordBitLen
        simp [hx0]
      omega
  | succ f ih =>
    intro x b lc m hfuel hx hbsum h1 h2
    by_cases hx0 : x = 0
    · have hw0 : wordBitLen x = 0 := by simp [wordBitLen, hx0]
      have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ blLoopCond (boolVal false) := by
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 1) h1)
          (EvE.const (.int IntTy.u32 0))
          (bnEvalBin_ne_u32 x 0 hx (by decide))
        have hnot : ¬ (x ≠ 0) := by simp [hx0]
        simpa [blLoopCond, hnot] using hraw
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ blLoopBody .brk ⟨lc, m, ro⟩ := by
        unfold blLoopBody
        exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_loop0 .normal
          ⟨lc, m, ro⟩ := by
        rw [bl_loop_eq]; exact ExS.loop_brk hbody
      have h1' : lc 1 = some (.int IntTy.u32 0) := by simpa [hx0] using h1
      have h2' : lc 2 = some (.int IntTy.i32 (b + wordBitLen x)) := by
        simpa [hw0] using h2
      exact ⟨lc, hloop, h1', h2', rfl⟩
    · have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ blLoopCond (boolVal true) := by
        have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 1) h1)
          (EvE.const (.int IntTy.u32 0))
          (bnEvalBin_ne_u32 x 0 hx (by decide))
        have hdec : decide (x ≠ 0) = true := by simp [hx0]
        simpa [blLoopCond, hdec] using hraw
      have hb31 : b < 2147483648 := by omega
      have hb1sum : b + 1 < 2147483648 := by
        have hstep := wordBitLen_step hx0
        omega
      -- first set: shift x
      have hcastX : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u32 (.var 1))
          (.int IntTy.u32 x) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1)
          (bnCast_u32_u32 x hx)
      have hshr : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .shr (some IntTy.u32) (.cast IntTy.u32 (.var 1))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.u32 (x / 2)) := by
        have h := EvE.bin hcastX (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_shr_u32_by_i32 x 1 hx (by decide))
        simpa using h
      have hhalfLt : x / 2 < 4294967296 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self x 2) hx
      have hset1 : ExS Gen.prog ⟨lc, m, ro⟩
          (.set 1 (.cast IntTy.u32
            (.bin .shr (some IntTy.u32) (.cast IntTy.u32 (.var 1))
              (.const (.int IntTy.i32 1))))) .normal
          ⟨lc.upd 1 (.int IntTy.u32 (x / 2)), m, ro⟩ :=
        ExS.set (EvE.cast (p := Gen.prog) hshr (bnCast_u32_u32 (x / 2) hhalfLt))
      let lcA := lc.upd 1 (.int IntTy.u32 (x / 2))
      have lcA1 : lcA 1 = some (.int IntTy.u32 (x / 2)) := by simp [lcA, Locals.upd]
      have lcA2 : lcA 2 = some (.int IntTy.i32 b) := by simp [lcA, Locals.upd, h2]
      have lcA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
      -- second set: increment b
      have hcastB : EvE Gen.prog ⟨lcA, m, ro⟩ (.cast IntTy.i32 (.var 2))
          (.int IntTy.i32 b) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lcA, m, ro⟩) lcA2)
          (evalCast_i32_i32_lt b hb31)
      have hadd1 : EvE Gen.prog ⟨lcA, m, ro⟩
          (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 2))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (b + 1)) :=
        EvE.bin hcastB (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_add_i32 b 1 hb31 (by decide) hb1sum)
      have hset2 : ExS Gen.prog ⟨lcA, m, ro⟩
          (.set 2 (.cast IntTy.i32
            (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 2))
              (.const (.int IntTy.i32 1))))) .normal
          ⟨lcA.upd 2 (.int IntTy.i32 (b + 1)), m, ro⟩ :=
        ExS.set (EvE.cast (p := Gen.prog) hadd1 (evalCast_i32_i32_lt (b + 1) hb1sum))
      let lcB := lcA.upd 2 (.int IntTy.i32 (b + 1))
      have lcB0 : lcB 0 = lc 0 := by simp [lcB, Locals.upd, lcA0]
      have lcB1 : lcB 1 = some (.int IntTy.u32 (x / 2)) := by simp [lcB, Locals.upd, lcA1]
      have lcB2 : lcB 2 = some (.int IntTy.i32 (b + 1)) := by simp [lcB, Locals.upd]
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ blLoopBody .normal ⟨lcB, m, ro⟩ := by
        unfold blLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq (by simpa [lcA] using hset1) (by simpa [lcB, lcA] using hset2))
      have hstepWord : wordBitLen x = wordBitLen (x / 2) + 1 := wordBitLen_step hx0
      have hfuel' : wordBitLen (x / 2) ≤ f := by omega
      have hbsum' : (b + 1) + wordBitLen (x / 2) < 2147483648 := by omega
      obtain ⟨lc', hloop, h1', h2', h0'⟩ :=
        ih (x / 2) (b + 1) lcB m hfuel' hhalfLt hbsum' lcB1 lcB2
      have hloopExs : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen_loop0 .normal
          ⟨lc', m, ro⟩ := by
        rw [bl_loop_eq]
        refine ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop
      have h2final : lc' 2 = some (.int IntTy.i32 (b + wordBitLen x)) := by
        have h2' := h2'
        rw [show b + 1 + wordBitLen (x / 2) = b + wordBitLen x by omega] at h2'
        exact h2'
      exact ⟨lc', hloopExs, h1', h2final, by rw [h0', lcB0]⟩

theorem tg3json__bn_bitlen_correct_any
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hAt : BnAt m b o ws) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen.body
        (.ret (some (.int IntTy.i32 (bnBitLen ws)))) ⟨lc', m, ro⟩ := by
  rcases hAt with ⟨blk, hm, hf, hcanon⟩
  let lcA := lc.upd 2 (.int IntTy.i32 0)
  have hset2 : ExS Gen.prog ⟨lc, m, ro⟩
      (.set 2 (.const (.int IntTy.i32 0))) .normal ⟨lcA, m, ro⟩ :=
    ExS.set (EvE.const (.int IntTy.i32 0))
  have lcA0 : lcA 0 = some (.ptr b o) := by simp [lcA, Locals.upd, h0]
  have lcA2 : lcA 2 = some (.int IntTy.i32 0) := by simp [lcA, Locals.upd]
  have hlenE0 := evBnLen736 (ro := ro) lcA0 hm hf
  have hlen31 : ws.length < 2147483648 := by
    have h := hf.1.2.1; simp only [bnCapLimbs] at h; omega
  have heqRaw := EvE.bin hlenE0 (EvE.const (.int IntTy.i32 0))
    (evalBin_eq_i32_zero ws.length (by omega))
  by_cases hlen0 : ws.length = 0
  · have hwsnil : ws = [] := List.eq_nil_of_length_eq_zero hlen0
    have hcondT : EvE Gen.prog ⟨lcA, m, ro⟩ blCond (boolVal true) := by
      have hraw := EvE.bin hlenE0 (EvE.const (.int IntTy.i32 0))
        (evalBin_eq_i32_zero ws.length (by omega))
      simpa [blCond, hlen0] using hraw
    have hite : ExS Gen.prog ⟨lcA, m, ro⟩
        (.ite blCond (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lcA, m, ro⟩ := by
      unfold blCond
      exact ExS.ite (bc := true) (by simpa [blCond] using hcondT) (truthy_boolVal true)
        (ExS.ret (EvE.const (.int IntTy.i32 0)))
    have hretExpr0 : ExS Gen.prog ⟨lcA, m, ro⟩
        (.ret (some (.const (.int IntTy.i32 0)))) (.ret (some (.int IntTy.i32 0)))
        ⟨lcA, m, ro⟩ := ExS.ret (EvE.const (.int IntTy.i32 0))
    -- Actually ite returns ret 0 directly
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen.body
        (.ret (some (.int IntTy.i32 (bnBitLen ws)))) ⟨lcA, m, ro⟩ := by
      rw [bl_body_eq]
      unfold blBodyStmt
      have hval0 : bnBitLen ws = 0 := by simp [bnBitLen, hwsnil]
      have hite' : ExS Gen.prog ⟨lcA, m, ro⟩
          (.ite blCond (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 (bnBitLen ws)))) ⟨lcA, m, ro⟩ := by
        simpa [hval0] using hite
      exact ExS.seq hset2 (ExS.seq_ret hite')
    exact ⟨lcA, hbody⟩
  · have hcondF : EvE Gen.prog ⟨lcA, m, ro⟩ blCond (boolVal false) := by
      have hraw := EvE.bin hlenE0 (EvE.const (.int IntTy.i32 0))
        (evalBin_eq_i32_zero ws.length (by omega))
      simpa [blCond, hlen0] using hraw
    have hiteSkip : ExS Gen.prog ⟨lcA, m, ro⟩
        (.ite blCond (.ret (some (.const (.int IntTy.i32 0)))) .skip) .normal
        ⟨lcA, m, ro⟩ := by
      unfold blCond
      exact ExS.ite (bc := false) (by simpa [blCond] using hcondF) (truthy_boolVal false) ExS.skip
    -- compute last index ws.length - 1
    have hbase : EvE Gen.prog ⟨lcA, m, ro⟩ (.field (.var 0) 0) (.ptr b o) :=
      evBnBaseVar lcA0 hm hf.1.1
    have hsub : EvE Gen.prog ⟨lcA, m, ro⟩
        (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (ws.length - 1)) :=
      EvE.bin hlenE0 (EvE.const (.int IntTy.i32 1))
        (bnEvalBin_sub_i32 ws.length 1 hlen31 (by decide) (by omega))
    have hlastLt : ws.length - 1 < 2147483648 := by omega
    have hbndIdx : o + 4 * (ws.length - 1) ≤ blk.length := by
      have hs := hf.1.1; have hc := hf.1.2.1; simp only [bnStructSize, bnCapLimbs] at hs hc; omega
    have hptrIdx : EvE Gen.prog ⟨lcA, m, ro⟩
        (.index (.field (.var 0) 0)
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1))) 4)
        (.ptr b (o + 4 * (ws.length - 1))) :=
      evIndexI32_4 hbase hsub hlastLt hm hbndIdx
    have hk : ws.length - 1 < ws.length := by omega
    have hloadTop : EvE Gen.prog ⟨lcA, m, ro⟩
        (.load (.int IntTy.u32)
          (.index (.field (.var 0) 0)
            (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
              (.const (.int IntTy.i32 1))) 4))
        (.int IntTy.u32 ws[ws.length - 1]) :=
      evBnLimb (ro := ro) (base := .field (.var 0) 0)
        (idxE := .bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.const (.int IntTy.i32 1)))
        hm hf hbase hsub hk
    have hset1 : ExS Gen.prog ⟨lcA, m, ro⟩ blSet1 .normal
        ⟨lcA.upd 1 (.int IntTy.u32 ws[ws.length - 1]), m, ro⟩ := by
      unfold blSet1
      exact ExS.set hloadTop
    let lcB := lcA.upd 1 (.int IntTy.u32 ws[ws.length - 1])
    have lcB0 : lcB 0 = some (.ptr b o) := by simp [lcB, Locals.upd, lcA0]
    have lcB1 : lcB 1 = some (.int IntTy.u32 ws[ws.length - 1]) := by simp [lcB, Locals.upd]
    have lcB2 : lcB 2 = some (.int IntTy.i32 0) := by simp [lcB, Locals.upd, lcA2]
    -- loop
    have htopLt : ws[ws.length - 1] < 4294967296 := hf.1.2.2.1 (ws.length - 1) hk
    have hwle : wordBitLen ws[ws.length - 1] ≤ 32 := wordBitLen_le_32 htopLt
    have hsumBound : 0 + wordBitLen ws[ws.length - 1] < 2147483648 := by omega
    obtain ⟨lc', hloop, hlc'1, hlc'2, hlc'0⟩ :=
      bn_bitlen_loop_correct ro (wordBitLen ws[ws.length - 1])
        (ws[ws.length - 1]) 0 lcB m (Nat.le_refl _) htopLt hsumBound lcB1 lcB2
    have hlc'0ptr : lc' 0 = some (.ptr b o) := by rw [hlc'0, lcB0]
    -- evaluate final return expression
    have hgetLast : ws.getLast? = some ws[ws.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk]
    have hlenL0 := evBnLen736 (ro := ro) hlc'0ptr hm hf
    have hsubE : EvE Gen.prog ⟨lc', m, ro⟩
        (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
          (.const (.int IntTy.i32 1)))
        (.int IntTy.i32 (ws.length - 1)) :=
      EvE.bin hlenL0 (EvE.const (.int IntTy.i32 1))
        (bnEvalBin_sub_i32 ws.length 1 hlen31 (by decide) (by omega))
    have hmulE : EvE Gen.prog ⟨lc', m, ro⟩
        (.bin .mul (some IntTy.i32)
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1)))
          (.const (.int IntTy.i32 32)))
        (.int IntTy.i32 ((ws.length - 1) * 32)) := by
      have hprod : (ws.length - 1) * 32 < 2147483648 := by
        have hc := hf.1.2.1; simp only [bnCapLimbs] at hc; omega
      exact EvE.bin hsubE (EvE.const (.int IntTy.i32 32))
        (bnEvalBin_mul_i32 (ws.length - 1) 32 (by omega) (by decide) hprod)
    have hlc2val : lc' 2 = some (.int IntTy.i32 (0 + wordBitLen ws[ws.length - 1])) := hlc'2
    have hb2eq : (0 + wordBitLen ws[ws.length - 1]) = wordBitLen ws[ws.length - 1] := by
      omega
    have hsumLt : (ws.length - 1) * 32 + wordBitLen ws[ws.length - 1] < 2147483648 := by
      have hc := hf.1.2.1; simp only [bnCapLimbs] at hc; omega
    have haddE : EvE Gen.prog ⟨lc', m, ro⟩ blRetExpr
        (.int IntTy.i32 ((ws.length - 1) * 32 + wordBitLen ws[ws.length - 1])) := by
      have ha : (ws.length - 1) * 32 < 2147483648 := by
        have hc := hf.1.2.1
        simp only [bnCapLimbs] at hc
        omega
      have hb : wordBitLen ws[ws.length - 1] < 2147483648 := by omega
      have hvar : EvE Gen.prog ⟨lc', m, ro⟩ (.var 2)
          (.int IntTy.i32 (0 + wordBitLen ws[ws.length - 1])) :=
        EvE.var (p := Gen.prog) (s := ⟨lc', m, ro⟩) hlc'2
      have hactual : EvE Gen.prog ⟨lc', m, ro⟩ (.var 2)
          (.int IntTy.i32 (wordBitLen ws[ws.length - 1])) := by
        simpa [hb2eq] using hvar
      unfold blRetExpr
      exact EvE.bin hmulE hactual
        (bnEvalBin_add_i32 ((ws.length - 1) * 32) (wordBitLen ws[ws.length - 1])
          ha hb hsumLt)
    have hretVal : bnBitLen ws =
        (ws.length - 1) * 32 + wordBitLen ws[ws.length - 1] := by
      unfold bnBitLen
      rw [hgetLast]
    have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen.body
        (.ret (some (.int IntTy.i32 (bnBitLen ws)))) ⟨lc', m, ro⟩ := by
      rw [bl_body_eq]
      unfold blBodyStmt
      have hret : ExS Gen.prog ⟨lc', m, ro⟩
          (.ret (some blRetExpr)) (.ret (some (.int IntTy.i32 (bnBitLen ws))))
          ⟨lc', m, ro⟩ := by
        have hv : EvE Gen.prog ⟨lc', m, ro⟩ blRetExpr
            (.int IntTy.i32 (bnBitLen ws)) := by
          simpa [hretVal] using haddE
        exact ExS.ret hv
      exact ExS.seq hset2
        (ExS.seq hiteSkip
          (ExS.seq (by simpa [lcB] using hset1)
            (ExS.seq (by simpa [lcB] using hloop) hret)))
    exact ⟨lc', hbody⟩


theorem bnEvalBin_ge_i32_small (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (a ≥ b))) := by
  rw [bnEvalBin_ge_i32 a b (by omega) (by omega)]
  have h1 : IntTy.i32.toInt a = (a : Int) := by
    rw [toInt_i32_eq a (by omega)]; simp [ha]
  have h2 : IntTy.i32.toInt b = (b : Int) := by
    rw [toInt_i32_eq b (by omega)]; simp [hb]
  rw [h1, h2]; simp [Int.ofNat_le]

theorem bnEvalBin_ne_i32_small (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (a ≠ b))) := by
  rw [bnEvalBin_ne_i32 a b (by omega) (by omega)]
  have h1 : IntTy.i32.toInt a = (a : Int) := by
    rw [toInt_i32_eq a (by omega)]; simp [ha]
  have h2 : IntTy.i32.toInt b = (b : Int) := by
    rw [toInt_i32_eq b (by omega)]; simp [hb]
  rw [h1, h2]
  have heq : ((a : Int) = (b : Int)) ↔ (a = b) := by
    constructor
    · intro h; omega
    · intro h; exact congrArg (fun n : Nat => (n : Int)) h
  simp [heq]

theorem bnEvalBin_gt_i32_small (a b : Nat)
    (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b)
      = .ok (boolVal (decide (a > b))) := by
  rw [bnEvalBin_gt_i32' a b (by omega) (by omega)]
  have h1 : IntTy.i32.toInt a = (a : Int) := by
    rw [toInt_i32_eq a (by omega)]; simp [ha]
  have h2 : IntTy.i32.toInt b = (b : Int) := by
    rw [toInt_i32_eq b (by omega)]; simp [hb]
  rw [h1, h2]; simp [Int.ofNat_lt]

theorem bnEvalBin_ge_i32_neg1_zero :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 4294967295) (.int IntTy.i32 0)
      = .ok (boolVal false) := by
  have h := bnEvalBin_ge_i32 4294967295 0 (by decide) (by decide)
  have h1 : IntTy.i32.toInt 4294967295 = -1 := by
    rw [toInt_i32_eq 4294967295 (by decide)]
    have hn : ¬ (4294967295 < 2147483648) := by decide
    simp [hn]
  have h0 : IntTy.i32.toInt 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  simpa [h1, h0] using h

theorem bnEvalBin_sub_i32_zero_one :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 0) (.int IntTy.i32 1)
      = .ok (.int IntTy.i32 4294967295) := by
  have h0 : IntTy.i32.toInt 0 = 0 := by
    rw [toInt_i32_eq 0 (by decide)]; simp
  have h1 : IntTy.i32.toInt 1 = 1 := by
    rw [toInt_i32_eq 1 (by decide)]; simp
  have hsigned : IntTy.i32.signed = true := rfl
  have hir : IntTy.i32.inRange (-1) = true := by decide
  have hw : IntTy.wrap IntTy.i32 (-1) = 4294967295 := by decide
  have hsub : ((0 : Int) - 1) = -1 := rfl
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, h0, h1, hsigned, hir, hw, hsub]


/-! ## `tg3json__bn_cmp` -/

theorem bnCast_i32_i32_neg1 :
    evalCast IntTy.i32 (.int IntTy.i32 4294967295) = .ok (.int IntTy.i32 4294967295) := by
  have hsigned : IntTy.i32.signed = true := rfl
  have hto : IntTy.i32.toInt 4294967295 = -1 := by
    rw [toInt_i32_eq 4294967295 (by decide)]
    have hn : ¬ (4294967295 < 2147483648) := by decide
    simp [hn]
  have hw : IntTy.i32.wrap (-1) = 4294967295 := by decide
  simp [evalCast, hsigned, hto, hw]

def cmpLoopCond : Expr :=
  .bin .ge (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))

def cmpLoadAExpr : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 0) 0) (.var 2) 4)

def cmpLoadBExpr : Expr :=
  .load (.int IntTy.u32) (.index (.field (.var 1) 0) (.var 2) 4)

def cmpLimbNeExpr : Expr :=
  .bin .ne (some IntTy.u32) cmpLoadAExpr cmpLoadBExpr

def cmpLimbGtExpr : Expr :=
  .bin .gt (some IntTy.u32) cmpLoadAExpr cmpLoadBExpr

def cmpLimbRetExpr : Expr :=
  .cond cmpLimbGtExpr (.const (.int IntTy.i32 1))
    (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))

def cmpLimbIte : Stmt :=
  .ite cmpLimbNeExpr (.ret (some cmpLimbRetExpr)) .skip

def cmpLoopBody : Stmt := .ite cmpLoopCond cmpLimbIte .brk

def cmpLoopStep : Stmt :=
  .set 2 (.cast IntTy.i32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
    (.const (.int IntTy.i32 1))))

theorem cmp_loop_eq : Gen.tg3json__bn_cmp_loop0 = .loop cmpLoopBody cmpLoopStep := rfl

def cmpLenAExpr : Expr := .load (.int IntTy.i32) (.field (.var 0) 736)
def cmpLenBExpr : Expr := .load (.int IntTy.i32) (.field (.var 1) 736)

def cmpLenNeExpr : Expr := .bin .ne (some IntTy.i32) cmpLenAExpr cmpLenBExpr
def cmpLenGtExpr : Expr := .bin .gt (some IntTy.i32) cmpLenAExpr cmpLenBExpr

def cmpLenRetExpr : Expr :=
  .cond cmpLenGtExpr (.const (.int IntTy.i32 1))
    (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))

def cmpSetI : Stmt :=
  .set 2 (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
    (.const (.int IntTy.i32 1)))

def cmpBodyStmt : Stmt :=
  .seq (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip)
    (.seq (.seq cmpSetI Gen.tg3json__bn_cmp_loop0)
      (.ret (some (.const (.int IntTy.i32 0)))))

theorem cmp_body_eq : Gen.tg3json__bn_cmp.body = cmpBodyStmt := rfl

theorem evCmpRetExpr {lc : Locals} {m : Mem} {ro : Bool}
    {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u32 x))
    (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.cond (.bin .gt (some IntTy.u32) a b)
        (.const (.int IntTy.i32 1)) (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (.int IntTy.i32 (if x > y then 1 else 4294967295)) := by
  have hgt := EvE.bin ha hb (bnEvalBin_gt_u32 x y hx hy)
  by_cases hxy : x > y
  · have hdec : decide (x > y) = true := by simp [hxy]
    have hcond : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.u32) a b) (boolVal true) := by
      simpa [hdec] using hgt
    have hres := EvE.cond (c := .bin .gt (some IntTy.u32) a b)
      (a := .const (.int IntTy.i32 1))
      (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      hcond (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
    simpa [hxy] using hres
  · have hdec : ¬ (x > y) := hxy
    have hcond : EvE Gen.prog ⟨lc, m, ro⟩
        (.bin .gt (some IntTy.u32) a b) (boolVal false) := by
      simpa [hdec] using hgt
    have hres := EvE.cond (c := .bin .gt (some IntTy.u32) a b)
      (a := .const (.int IntTy.i32 1))
      (b := .un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      hcond (truthy_boolVal false)
      (EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one)
    simpa [hdec] using hres

theorem bn_cmp_loop_neg_exit (ro : Bool) (lc : Locals) (m : Mem)
    (h2 : lc 2 = some (.int IntTy.i32 4294967295)) :
    ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0 .normal ⟨lc, m, ro⟩ := by
  have hcondF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoopCond (boolVal false) := by
    have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
      (EvE.const (.int IntTy.i32 0)) bnEvalBin_ge_i32_neg1_zero
    simpa [cmpLoopCond] using hraw
  have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopBody .brk ⟨lc, m, ro⟩ := by
    unfold cmpLoopBody
    exact ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.brk
  rw [cmp_loop_eq]
  exact ExS.loop_brk hbody

theorem cmp_loop_correct
    (ro : Bool) (m : Mem)
    (bd od bs os : Nat) (blkD blkS : Block) (wd ws : List Nat)
    (hmD : m bd = some blkD) (hmS : m bs = some blkS)
    (hfD : BnFields blkD od wd) (hfS : BnFields blkS os ws)
    (hlenEq : wd.length = ws.length) :
    ∀ (k : Nat) (lc : Locals),
      k < wd.length →
      lc 0 = some (.ptr bd od) →
      lc 1 = some (.ptr bs os) →
      lc 2 = some (.int IntTy.i32 k) →
      cmpLimbsDown wd.reverse ws.reverse =
        cmpLimbsDown (wd.take (k + 1)).reverse (ws.take (k + 1)).reverse →
      (∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
          (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
          ⟨lf, m, ro⟩)
      ∨ (∃ lf, ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0 .normal
          ⟨lf, m, ro⟩ ∧ cmpLimbsDown wd.reverse ws.reverse = 0) := by
  intro k
  have hlen184 : wd.length ≤ 184 := by
    have h := hfD.1.2.1
    simpa [bnCapLimbs] using h
  induction k with
  | zero =>
    intro lc hk h0 h1 h2 hcmpInv
    have hkws : 0 < ws.length := by omega
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoopCond (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small 0 0 (by decide) (by decide))
      simpa [cmpLoopCond] using hraw
    have hbaseA : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr bd od) :=
      evBnBaseVar h0 hmD hfD.1.1
    have hbaseB : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
      evBnBaseVar h1 hmS hfS.1.1
    have hbndA : od + 4 * 0 ≤ blkD.length := by
      have hs := hfD.1.1; simp only [bnStructSize] at hs; omega
    have hbndB : os + 4 * 0 ≤ blkS.length := by
      have hs := hfS.1.1; simp only [bnStructSize] at hs; omega
    have hptrA : EvE Gen.prog ⟨lc, m, ro⟩
        (.index (.field (.var 0) 0) (.var 2) 4) (.ptr bd (od + 4 * 0)) :=
      evIndexI32_4 hbaseA (EvE.var h2) (by decide) hmD hbndA
    have hptrB : EvE Gen.prog ⟨lc, m, ro⟩
        (.index (.field (.var 1) 0) (.var 2) 4) (.ptr bs (os + 4 * 0)) :=
      evIndexI32_4 hbaseB (EvE.var h2) (by decide) hmS hbndB
    have hloadA : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoadAExpr
        (.int IntTy.u32 wd[0]) :=
      evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := .var 2)
        hmD hfD hbaseA (EvE.var h2) hk
    have hloadB : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoadBExpr
        (.int IntTy.u32 ws[0]) :=
      evBnLimb (ro := ro) (base := .field (.var 1) 0) (idxE := .var 2)
        hmS hfS hbaseB (EvE.var h2) hkws
    have hwd0lt : wd[0] < 4294967296 := hfD.1.2.2.1 0 hk
    have hws0lt : ws[0] < 4294967296 := hfS.1.2.2.1 0 hkws
    have hneRaw := EvE.bin hloadA hloadB (bnEvalBin_ne_u32 wd[0] ws[0] hwd0lt hws0lt)
    have htakeD : wd.take (0 + 1) = [wd[0]] := by
      have h := List.take_succ_eq_append_getElem (i := 0) hk
      simpa [List.take_zero] using h
    have htakeS : ws.take (0 + 1) = [ws[0]] := by
      have h := List.take_succ_eq_append_getElem (i := 0) hkws
      simpa [List.take_zero] using h
    by_cases heq0 : wd[0] = ws[0]
    · have hneF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLimbNeExpr (boolVal false) := by
        have hnot : ¬ (wd[0] ≠ ws[0]) := by simp [heq0]
        simpa [cmpLimbNeExpr, cmpLoadAExpr, cmpLoadBExpr, hnot] using hneRaw
      have hinner : ExS Gen.prog ⟨lc, m, ro⟩ cmpLimbIte .normal ⟨lc, m, ro⟩ := by
        unfold cmpLimbIte
        exact ExS.ite (bc := false) hneF (truthy_boolVal false) ExS.skip
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopBody .normal ⟨lc, m, ro⟩ := by
        unfold cmpLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hinner
      -- step 0 -> -1
      have hcast0 : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var 2))
          (.int IntTy.i32 0) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
          (evalCast_i32_i32_lt 0 (by decide))
      have hsub0 : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin hcast0 (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      have hcastOut : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.i32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 4294967295) :=
        EvE.cast (p := Gen.prog) hsub0 bnCast_i32_i32_neg1
      let lcS := lc.upd 2 (.int IntTy.i32 4294967295)
      have hstep : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopStep .normal ⟨lcS, m, ro⟩ := by
        unfold cmpLoopStep lcS
        exact ExS.set hcastOut
      have hneg := bn_cmp_loop_neg_exit ro lcS m (by simp [lcS, Locals.upd])
      have hloopNorm : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0 .normal
          ⟨lcS, m, ro⟩ := by
        rw [cmp_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hneg
      have hcmp0 : cmpLimbsDown wd.reverse ws.reverse = 0 := by
        have h0' := hcmpInv
        rw [htakeD, htakeS] at h0'
        have hxlt : ¬ (wd[0] < ws[0]) := by omega
        have hxgt : ¬ (wd[0] > ws[0]) := by omega
        simpa [cmpLimbsDown, heq0, hxlt, hxgt] using h0'
      exact Or.inr ⟨lcS, hloopNorm, hcmp0⟩
    · have hneT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLimbNeExpr (boolVal true) := by
        have hdec : decide (wd[0] ≠ ws[0]) = true := by simp [heq0]
        simpa [cmpLimbNeExpr, cmpLoadAExpr, cmpLoadBExpr, hdec] using hneRaw
      have hretExpr := evCmpRetExpr (lc := lc) (m := m) (ro := ro)
        (a := cmpLoadAExpr) (b := cmpLoadBExpr) hloadA hloadB hwd0lt hws0lt
      have hinner : ExS Gen.prog ⟨lc, m, ro⟩ cmpLimbIte
          (.ret (some (.int IntTy.i32 (if wd[0] > ws[0] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        unfold cmpLimbIte
        exact ExS.ite (bc := true) hneT (truthy_boolVal true)
          (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopBody
          (.ret (some (.int IntTy.i32 (if wd[0] > ws[0] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        unfold cmpLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hinner
      have hloopRet : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
          (.ret (some (.int IntTy.i32 (if wd[0] > ws[0] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        rw [cmp_loop_eq]
        exact ExS.loop_ret hbody
      have hcmpVal : cmpLimbsDown wd.reverse ws.reverse =
          (if wd[0] > ws[0] then 1 else 4294967295) := by
        have h0' := hcmpInv
        rw [htakeD, htakeS] at h0'
        have h0'' : cmpLimbsDown wd.reverse ws.reverse =
            cmpLimbsDown [wd[0]] [ws[0]] := by simpa using h0'
        by_cases hgt : wd[0] > ws[0]
        · have hnotlt : ¬ (wd[0] < ws[0]) := by omega
          have hsingle : cmpLimbsDown [wd[0]] [ws[0]] = 1 := by
            simp [cmpLimbsDown, hnotlt, hgt]
          rw [h0'', hsingle]; simp [hgt]
        · have hlt : wd[0] < ws[0] := by omega
          have hsingle : cmpLimbsDown [wd[0]] [ws[0]] = 4294967295 := by
            simp [cmpLimbsDown, hlt, hgt]
          rw [h0'', hsingle]; simp [hgt]
      have hloopRet' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
          (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
          ⟨lc, m, ro⟩ := by
        simpa [hcmpVal] using hloopRet
      exact Or.inl ⟨lc, hloopRet'⟩
  | succ k ih =>
    intro lc hk h0 h1 h2 hcmpInv
    have hkws : k + 1 < ws.length := by omega
    have hcondT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoopCond (boolVal true) := by
      have hraw := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) (i := 2) h2)
        (EvE.const (.int IntTy.i32 0))
        (bnEvalBin_ge_i32_small (k + 1) 0 (by omega) (by decide))
      have hpos : k + 1 ≥ 0 := Nat.zero_le _
      simpa [cmpLoopCond, hpos] using hraw
    have hbaseA : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr bd od) :=
      evBnBaseVar h0 hmD hfD.1.1
    have hbaseB : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 1) 0) (.ptr bs os) :=
      evBnBaseVar h1 hmS hfS.1.1
    have hbndA : od + 4 * (k + 1) ≤ blkD.length := by
      have hs := hfD.1.1; have hc := hfD.1.2.1
      simp only [bnStructSize, bnCapLimbs] at hs hc; omega
    have hbndB : os + 4 * (k + 1) ≤ blkS.length := by
      have hs := hfS.1.1; have hc := hfS.1.2.1
      simp only [bnStructSize, bnCapLimbs] at hs hc; omega
    have hptrA : EvE Gen.prog ⟨lc, m, ro⟩
        (.index (.field (.var 0) 0) (.var 2) 4) (.ptr bd (od + 4 * (k + 1))) :=
      evIndexI32_4 hbaseA (EvE.var h2) (by omega) hmD hbndA
    have hptrB : EvE Gen.prog ⟨lc, m, ro⟩
        (.index (.field (.var 1) 0) (.var 2) 4) (.ptr bs (os + 4 * (k + 1))) :=
      evIndexI32_4 hbaseB (EvE.var h2) (by omega) hmS hbndB
    have hloadA : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoadAExpr
        (.int IntTy.u32 wd[k + 1]) :=
      evBnLimb (ro := ro) (base := .field (.var 0) 0) (idxE := .var 2)
        hmD hfD hbaseA (EvE.var h2) hk
    have hloadB : EvE Gen.prog ⟨lc, m, ro⟩ cmpLoadBExpr
        (.int IntTy.u32 ws[k + 1]) :=
      evBnLimb (ro := ro) (base := .field (.var 1) 0) (idxE := .var 2)
        hmS hfS hbaseB (EvE.var h2) hkws
    have hwdlt : wd[k + 1] < 4294967296 := hfD.1.2.2.1 (k + 1) hk
    have hwslt : ws[k + 1] < 4294967296 := hfS.1.2.2.1 (k + 1) hkws
    have hneRaw := EvE.bin hloadA hloadB
      (bnEvalBin_ne_u32 wd[k + 1] ws[k + 1] hwdlt hwslt)
    have htakeD : (wd.take (k + 1 + 1)).reverse =
        wd[k + 1] :: (wd.take (k + 1)).reverse := by
      rw [List.take_succ_eq_append_getElem hk]
      simp
    have htakeS : (ws.take (k + 1 + 1)).reverse =
        ws[k + 1] :: (ws.take (k + 1)).reverse := by
      rw [List.take_succ_eq_append_getElem hkws]
      simp
    by_cases heqk : wd[k + 1] = ws[k + 1]
    · have hneF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLimbNeExpr (boolVal false) := by
        have hnot : ¬ (wd[k + 1] ≠ ws[k + 1]) := by simp [heqk]
        simpa [cmpLimbNeExpr, cmpLoadAExpr, cmpLoadBExpr, hnot] using hneRaw
      have hinner : ExS Gen.prog ⟨lc, m, ro⟩ cmpLimbIte .normal ⟨lc, m, ro⟩ := by
        unfold cmpLimbIte
        exact ExS.ite (bc := false) hneF (truthy_boolVal false) ExS.skip
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopBody .normal ⟨lc, m, ro⟩ := by
        unfold cmpLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hinner
      -- step k+1 -> k
      have hcastK : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.i32 (.var 2))
          (.int IntTy.i32 (k + 1)) :=
        EvE.cast (p := Gen.prog) (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h2)
          (evalCast_i32_i32_lt (k + 1) (by omega))
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (k + 1 - 1)) :=
        EvE.bin hcastK (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 (k + 1) 1 (by omega) (by decide) (by omega))
      have hsubEq : k + 1 - 1 = k := by omega
      have hcastOut : EvE Gen.prog ⟨lc, m, ro⟩
          (.cast IntTy.i32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
            (.const (.int IntTy.i32 1))))
          (.int IntTy.i32 k) := by
        have hsub' : EvE Gen.prog ⟨lc, m, ro⟩
            (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 2))
              (.const (.int IntTy.i32 1))) (.int IntTy.i32 k) := by
          simpa [hsubEq] using hsub
        exact EvE.cast (p := Gen.prog) hsub' (evalCast_i32_i32_lt k (by omega))
      let lcA := lc.upd 2 (.int IntTy.i32 k)
      have hstep : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopStep .normal ⟨lcA, m, ro⟩ := by
        unfold cmpLoopStep lcA
        exact ExS.set hcastOut
      have lcA0 : lcA 0 = some (.ptr bd od) := by simp [lcA, Locals.upd, h0]
      have lcA1 : lcA 1 = some (.ptr bs os) := by simp [lcA, Locals.upd, h1]
      have lcA2 : lcA 2 = some (.int IntTy.i32 k) := by simp [lcA, Locals.upd]
      have hcmpInv' : cmpLimbsDown wd.reverse ws.reverse =
          cmpLimbsDown (wd.take (k + 1)).reverse (ws.take (k + 1)).reverse := by
        have h0' := hcmpInv
        rw [htakeD, htakeS] at h0'
        have hxlt : ¬ (wd[k + 1] < ws[k + 1]) := by omega
        have hxgt : ¬ (wd[k + 1] > ws[k + 1]) := by omega
        simpa [cmpLimbsDown, heqk, hxlt, hxgt] using h0'
      have hk' : k < wd.length := by omega
      obtain hrec := ih lcA hk' lcA0 lcA1 lcA2 hcmpInv'
      rcases hrec with hret | hnorm
      · obtain ⟨lf, hEx⟩ := hret
        refine Or.inl ⟨lf, ?_⟩
        have hloop : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
            (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
            ⟨lf, m, ro⟩ := by
          rw [cmp_loop_eq]
          exact ExS.loop_next hbody (Or.inl rfl) hstep hEx
        exact hloop
      · obtain ⟨lf, hEx, hzero⟩ := hnorm
        refine Or.inr ⟨lf, ?_, hzero⟩
        rw [cmp_loop_eq]
        exact ExS.loop_next hbody (Or.inl rfl) hstep hEx
    · have hneT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLimbNeExpr (boolVal true) := by
        have hdec : decide (wd[k + 1] ≠ ws[k + 1]) = true := by simp [heqk]
        simpa [cmpLimbNeExpr, cmpLoadAExpr, cmpLoadBExpr, hdec] using hneRaw
      have hretExpr := evCmpRetExpr (lc := lc) (m := m) (ro := ro)
        (a := cmpLoadAExpr) (b := cmpLoadBExpr) hloadA hloadB hwdlt hwslt
      have hinner : ExS Gen.prog ⟨lc, m, ro⟩ cmpLimbIte
          (.ret (some (.int IntTy.i32
            (if wd[k + 1] > ws[k + 1] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        unfold cmpLimbIte
        exact ExS.ite (bc := true) hneT (truthy_boolVal true)
          (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ cmpLoopBody
          (.ret (some (.int IntTy.i32
            (if wd[k + 1] > ws[k + 1] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        unfold cmpLoopBody
        exact ExS.ite (bc := true) hcondT (truthy_boolVal true) hinner
      have hloopRet : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
          (.ret (some (.int IntTy.i32
            (if wd[k + 1] > ws[k + 1] then 1 else 4294967295))))
          ⟨lc, m, ro⟩ := by
        rw [cmp_loop_eq]
        exact ExS.loop_ret hbody
      have hcmpVal : cmpLimbsDown wd.reverse ws.reverse =
          (if wd[k + 1] > ws[k + 1] then 1 else 4294967295) := by
        have h0' := hcmpInv
        rw [htakeD, htakeS] at h0'
        by_cases hgt : wd[k + 1] > ws[k + 1]
        · have hnotlt : ¬ (wd[k + 1] < ws[k + 1]) := by omega
          have heqDiff : cmpLimbsDown
              (wd[k + 1] :: (wd.take (k + 1)).reverse)
              (ws[k + 1] :: (ws.take (k + 1)).reverse) = 1 := by
            simp [cmpLimbsDown, hnotlt, hgt]
          rw [heqDiff] at h0'
          simpa [hgt] using h0' 
        · have hlt : wd[k + 1] < ws[k + 1] := by omega
          have heqDiff : cmpLimbsDown
              (wd[k + 1] :: (wd.take (k + 1)).reverse)
              (ws[k + 1] :: (ws.take (k + 1)).reverse) = 4294967295 := by
            simp [cmpLimbsDown, hlt, hgt]
          rw [heqDiff] at h0'
          simpa [hgt] using h0' 
      have hloopRet' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp_loop0
          (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
          ⟨lc, m, ro⟩ := by
        simpa [hcmpVal] using hloopRet
      exact Or.inl ⟨lc, hloopRet'⟩


theorem tg3json__bn_cmp_correct
    (lc : Locals) (m : Mem) (ro : Bool)
    (bd od bs os : Nat) (wd ws : List Nat)
    (h0 : lc 0 = some (.ptr bd od))
    (h1 : lc 1 = some (.ptr bs os))
    (hD : BnAt m bd od wd) (hS : BnAt m bs os ws) (hro : ro = false) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
        (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc', m, ro⟩ := by
  rcases hD with ⟨blkD, hmD, hfD, hcanonD⟩
  rcases hS with ⟨blkS, hmS, hfS, hcanonS⟩
  have hlenA0 := evBnLenVar (ro := ro) (j := 0) h0 hmD hfD
  have hlenA : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenAExpr (.int IntTy.i32 wd.length) := by
    simpa [cmpLenAExpr] using hlenA0
  have hlenB0 := evBnLenVar (ro := ro) (j := 1) h1 hmS hfS
  have hlenB : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenBExpr (.int IntTy.i32 ws.length) := by
    simpa [cmpLenBExpr] using hlenB0
  have hlenSA : wd.length < 2147483648 := by
    have h := hfD.1.2.1; simp only [bnCapLimbs] at h; omega
  have hlenSB : ws.length < 2147483648 := by
    have h := hfS.1.2.1; simp only [bnCapLimbs] at h; omega
  have hneRaw := EvE.bin hlenA hlenB
    (bnEvalBin_ne_i32_small wd.length ws.length hlenSA hlenSB)
  have hgtRaw := EvE.bin hlenA hlenB
    (bnEvalBin_gt_i32_small wd.length ws.length hlenSA hlenSB)
  by_cases hlenNe : wd.length ≠ ws.length
  · -- unequal lengths: early return
    have hneT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenNeExpr (boolVal true) := by
      have hdec : decide (wd.length ≠ ws.length) = true := by simp [hlenNe]
      simpa [cmpLenNeExpr, hdec] using hneRaw
    have hneB : wd.length ≠ ws.length := hlenNe
    by_cases hgt : wd.length > ws.length
    · have hgtT : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenGtExpr (boolVal true) := by
        have hdec : decide (wd.length > ws.length) = true := by simp [hgt]
        simpa [cmpLenGtExpr, hdec] using hgtRaw
      have hretExpr : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenRetExpr (.int IntTy.i32 1) := by
        unfold cmpLenRetExpr
        exact EvE.cond hgtT (truthy_boolVal true) (EvE.const (.int IntTy.i32 1))
      have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip)
          (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
        exact ExS.ite (bc := true) hneT (truthy_boolVal true) (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq_ret hEarly
      have hval : bnCmpVal wd ws = 1 := by
        unfold bnCmpVal
        have hnotlt : ¬ wd.length < ws.length := by omega
        simp [hnotlt, hgt]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc, m, ro⟩ := by
        simpa [hval] using hbody
      exact ⟨lc, hbody'⟩
    · have hlt : wd.length < ws.length := by omega
      have hgtF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenGtExpr (boolVal false) := by
        have hdec : ¬ (wd.length > ws.length) := by omega
        simpa [cmpLenGtExpr, hdec] using hgtRaw
      have hneg : EvE Gen.prog ⟨lc, m, ro⟩
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.un (EvE.const (.int IntTy.i32 1)) evalUn_neg_i32_one
      have hretExpr : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenRetExpr
          (.int IntTy.i32 4294967295) := by
        unfold cmpLenRetExpr
        exact EvE.cond hgtF (truthy_boolVal false) hneg
      have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip)
          (.ret (some (.int IntTy.i32 4294967295))) ⟨lc, m, ro⟩ := by
        exact ExS.ite (bc := true) hneT (truthy_boolVal true) (ExS.ret hretExpr)
      have hbody : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 4294967295))) ⟨lc, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq_ret hEarly
      have hval : bnCmpVal wd ws = 4294967295 := by
        unfold bnCmpVal
        simp [hlt]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lc, m, ro⟩ := by
        simpa [hval] using hbody
      exact ⟨lc, hbody'⟩
  · have hlenEq : wd.length = ws.length := by omega
    have hneF : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenNeExpr (boolVal false) := by
      have hdec : ¬ (wd.length ≠ ws.length) := by omega
      simpa [cmpLenNeExpr, hdec] using hneRaw
    have hEarly : ExS Gen.prog ⟨lc, m, ro⟩
        (.ite cmpLenNeExpr (.ret (some cmpLenRetExpr)) .skip) .normal
        ⟨lc, m, ro⟩ := by
      exact ExS.ite (bc := false) hneF (truthy_boolVal false) ExS.skip
    have hcmpEq : bnCmpVal wd ws = cmpLimbsDown wd.reverse ws.reverse := by
      unfold bnCmpVal
      have hnotlt : ¬ wd.length < ws.length := by omega
      have hnotgt : ¬ wd.length > ws.length := by omega
      simp [hnotlt, hnotgt]
    by_cases hlen0 : wd.length = 0
    · -- empty both: set i=-1, loop exits, return 0
      have hlenA0ev : EvE Gen.prog ⟨lc, m, ro⟩ cmpLenAExpr (.int IntTy.i32 0) := by
        simpa [hlen0] using hlenA
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 4294967295) :=
        EvE.bin hlenA0ev (EvE.const (.int IntTy.i32 1)) bnEvalBin_sub_i32_zero_one
      let lcA := lc.upd 2 (.int IntTy.i32 4294967295)
      have hsetI : ExS Gen.prog ⟨lc, m, ro⟩ cmpSetI .normal ⟨lcA, m, ro⟩ := by
        unfold cmpSetI lcA
        exact ExS.set hsub
      have hneg := bn_cmp_loop_neg_exit ro lcA m (by simp [lcA, Locals.upd])
      have hret0 : ExS Gen.prog ⟨lcA, m, ro⟩
          (.ret (some (.const (.int IntTy.i32 0)))) (.ret (some (.int IntTy.i32 0)))
          ⟨lcA, m, ro⟩ := ExS.ret (EvE.const (.int IntTy.i32 0))
      have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 0))) ⟨lcA, m, ro⟩ := by
        rw [cmp_body_eq]
        unfold cmpBodyStmt
        exact ExS.seq hEarly
          (ExS.seq (ExS.seq hsetI hneg) hret0)
      have hwsnil : ws = [] := by
        have : ws.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      have hwdnil : wd = [] := List.eq_nil_of_length_eq_zero hlen0
      have hval0 : bnCmpVal wd ws = 0 := by
        simp [bnCmpVal, hwdnil, hwsnil, cmpLimbsDown]
      have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
          (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lcA, m, ro⟩ := by
        simpa [hval0] using hbody0
      exact ⟨lcA, hbody'⟩
    · -- common nonempty length: set i = len-1 and run loop
      have hlenPos : 1 ≤ wd.length := by omega
      have hsub : EvE Gen.prog ⟨lc, m, ro⟩
          (.bin .sub (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 0) 736))
            (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (wd.length - 1)) :=
        EvE.bin hlenA (EvE.const (.int IntTy.i32 1))
          (bnEvalBin_sub_i32 wd.length 1 hlenSA (by decide) hlenPos)
      let lcA := lc.upd 2 (.int IntTy.i32 (wd.length - 1))
      have hsetI : ExS Gen.prog ⟨lc, m, ro⟩ cmpSetI .normal ⟨lcA, m, ro⟩ := by
        unfold cmpSetI lcA
        exact ExS.set hsub
      have lcA0 : lcA 0 = some (.ptr bd od) := by simp [lcA, Locals.upd, h0]
      have lcA1 : lcA 1 = some (.ptr bs os) := by simp [lcA, Locals.upd, h1]
      have lcA2 : lcA 2 = some (.int IntTy.i32 (wd.length - 1)) := by
        simp [lcA, Locals.upd]
      have hk : wd.length - 1 < wd.length := by omega
      have htakeEq : wd.take (wd.length - 1 + 1) = wd := by
        have h : wd.length - 1 + 1 = wd.length := by omega
        rw [h]; simp
      have htakeEqS : ws.take (wd.length - 1 + 1) = ws := by
        have h : wd.length - 1 + 1 = ws.length := by omega
        rw [h]; simp
      have hcmpInv : cmpLimbsDown wd.reverse ws.reverse =
          cmpLimbsDown (wd.take (wd.length - 1 + 1)).reverse
            (ws.take (wd.length - 1 + 1)).reverse := by
        rw [htakeEq, htakeEqS]
      obtain hloop := cmp_loop_correct ro m bd od bs os blkD blkS wd ws
        hmD hmS hfD hfS hlenEq (wd.length - 1) lcA hk lcA0 lcA1 lcA2 hcmpInv
      rcases hloop with hret | hnorm
      · obtain ⟨lf, hEx⟩ := hret
        have hleft0 : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq cmpSetI Gen.tg3json__bn_cmp_loop0)
            (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
            ⟨lf, m, ro⟩ :=
          ExS.seq hsetI hEx
        have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (cmpLimbsDown wd.reverse ws.reverse))))
            ⟨lf, m, ro⟩ := by
          rw [cmp_body_eq]
          unfold cmpBodyStmt
          exact ExS.seq hEarly (ExS.seq_ret hleft0)
        have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lf, m, ro⟩ := by
          simpa [hcmpEq] using hbody0
        exact ⟨lf, hbody'⟩
      · obtain ⟨lf, hEx, hzero⟩ := hnorm
        have hleft : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq cmpSetI Gen.tg3json__bn_cmp_loop0) .normal ⟨lf, m, ro⟩ :=
          ExS.seq hsetI hEx
        have hret0 : ExS Gen.prog ⟨lf, m, ro⟩
            (.ret (some (.const (.int IntTy.i32 0))))
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ :=
          ExS.ret (EvE.const (.int IntTy.i32 0))
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.seq (.seq cmpSetI Gen.tg3json__bn_cmp_loop0)
              (.ret (some (.const (.int IntTy.i32 0)))))
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ :=
          ExS.seq hleft hret0
        have hbody0 : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 0))) ⟨lf, m, ro⟩ := by
          rw [cmp_body_eq]
          unfold cmpBodyStmt
          exact ExS.seq hEarly hinner
        have hval0 : bnCmpVal wd ws = 0 := by
          rw [hcmpEq, hzero]
        have hbody' : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_cmp.body
            (.ret (some (.int IntTy.i32 (bnCmpVal wd ws)))) ⟨lf, m, ro⟩ := by
          simpa [hval0] using hbody0
        exact ⟨lf, hbody'⟩


theorem tg3json__bn_bitlen_correct
    (lc : Locals) (m : Mem) (ro : Bool) (b o : Nat) (ws : List Nat)
    (h0 : lc 0 = some (.ptr b o)) (hAt : BnAt m b o ws) (hro : ro = false) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3json__bn_bitlen.body
        (.ret (some (.int IntTy.i32 (bnBitLen ws)))) ⟨lc', m, ro⟩ :=
  tg3json__bn_bitlen_correct_any lc m ro b o ws h0 hAt

end GlTF.C.Proofs
