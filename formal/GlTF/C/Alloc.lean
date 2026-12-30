/-
  Shared abstract allocator/arena model for the verified core.

  Allocation is represented as a relation on the MiniC memory (`Mem`): an
  allocation either fails (leaving memory unchanged) or installs a fresh block
  of the requested size; free removes an existing block; realloc installs a
  block of the new size preserving the common prefix.  These are the contracts
  the T3/T5 proofs use; the concrete libc allocator remains outside the model.
-/
import GlTF.C.Semantics

namespace GlTF.C.Alloc
open GlTF.C

/-! ## Memory operations -/

/-- Remove a block from memory (free). -/
def eraseMem (m : Mem) (b : Nat) : Mem :=
  fun b' => if b' = b then none else m b'
@[simp] theorem eraseMem_same (m : Mem) (b : Nat) : eraseMem m b b = none := by
  simp [eraseMem]
@[simp] theorem eraseMem_ne {m : Mem} {b b' : Nat} (h : b' ≠ b) :
    eraseMem m b b' = m b' := by
  simp [eraseMem, h]

/-- New block contents after realloc: preserve the available prefix and
    zero-extend. -/
def resizeBlock (old : Block) (newSize : Nat) : Block :=
  old.take newSize ++ List.replicate (newSize - min old.length newSize) 0

theorem resizeBlock_length (old : Block) (newSize : Nat) :
    (resizeBlock old newSize).length = newSize := by
  simp [resizeBlock]
  omega

theorem resizeBlock_prefix (old : Block) (newSize : Nat) :
    (resizeBlock old newSize).take (min old.length newSize) =
      old.take (min old.length newSize) := by
  unfold resizeBlock
  by_cases h : newSize ≤ old.length
  · have hm : min old.length newSize = newSize := Nat.min_eq_right h
    rw [hm, Nat.sub_self]
    simp [List.take_take]
  · have hlt : old.length < newSize := Nat.lt_of_not_ge h
    have hm : min old.length newSize = old.length := Nat.min_eq_left (Nat.le_of_lt hlt)
    have htake : old.take newSize = old := List.take_of_length_le (Nat.le_of_lt hlt)
    rw [hm, htake]
    simp [List.take_append]

/-! ## Allocation -/

inductive AllocOutcome where
  | ok (id : Nat) (m' : Mem)
  | fail (m' : Mem)

/-- Contract of one allocator call.  On success it returns a fresh block id
    containing `size` zero bytes; on failure memory is unchanged. -/
def AllocValid (m : Mem) (size : Nat) : AllocOutcome → Prop
  | .ok id m' =>
      m id = none ∧ id < 4294967296 ∧ m' = m.upd id (List.replicate size 0)
  | .fail m' => m' = m

theorem allocValid_other {m m' : Mem} {size id b : Nat}
    (h : AllocValid m size (.ok id m')) (hb : b ≠ id) : m' b = m b := by
  rcases h with ⟨_, _, rfl⟩
  simp [Mem.upd, hb]

theorem allocValid_id {m m' : Mem} {size id : Nat}
    (h : AllocValid m size (.ok id m')) :
    m' id = some (List.replicate size 0) := by
  rcases h with ⟨_, _, rfl⟩
  simp [Mem.upd]

theorem allocValid_fresh {m m' : Mem} {size id : Nat}
    (h : AllocValid m size (.ok id m')) : m id = none := h.1

theorem allocValid_block_length {m m' : Mem} {size id : Nat}
    (h : AllocValid m size (.ok id m')) :
    ∃ blk, m' id = some blk ∧ blk.length = size := by
  refine ⟨List.replicate size 0, allocValid_id h, by simp⟩

theorem allocValid_fail {m m' : Mem} {size : Nat}
    (h : AllocValid m size (.fail m')) : m' = m := h

theorem allocValid_fail_self (m : Mem) (size : Nat) :
    AllocValid m size (.fail m) := rfl

theorem allocStep_success {m m' : Mem} {size id : Nat}
    (h : allocStep m size = .ok (some id, m')) :
    m id = none ∧ id < stackBlockBase ∧
      ∃ blk, m' id = some blk ∧ blk.length = size := by
  unfold allocStep at h
  cases hm : readAllocMeta m with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨next, rem⟩ := p
    simp only [hm] at h
    by_cases cond : size > rem ∨ 4294967296 ≤ next ∨
        next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨ (m next).isSome
    · simp [cond] at h
    · simp only [cond, if_false] at h
      simp only [Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hid, hm'⟩ := h
      have hnext : next = id := Option.some.inj hid
      subst id
      have hlt : next < stackBlockBase := by omega
      have hneMeta : next ≠ allocMetaBlockId := by
        intro he; exact cond (by simp [he])
      have hfresh : m next = none := by
        cases hb : m next with
        | none => rfl
        | some blk =>
            have hsome : (m next).isSome = true := by simp [hb]
            exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hsome)))) cond
      refine ⟨hfresh, hlt, ?_⟩
      refine ⟨List.replicate size 0, ?_, by simp⟩
      rw [← hm']
      simp [Mem.upd, hneMeta]

theorem allocStep_success_other {m m' : Mem} {size id b : Nat}
    (h : allocStep m size = .ok (some id, m'))
    (hbmeta : b ≠ allocMetaBlockId) (hbid : b ≠ id) : m' b = m b := by
  unfold allocStep at h
  cases hm : readAllocMeta m with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨next, rem⟩ := p
    simp only [hm] at h
    by_cases cond : size > rem ∨ 4294967296 ≤ next ∨
        next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨ (m next).isSome
    · simp [cond] at h
    · simp only [cond, if_false] at h
      simp only [Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hid, hm'⟩ := h
      have hnext : next = id := Option.some.inj hid
      subst id
      rw [← hm']
      simp [Mem.upd, writeAllocMeta, hbmeta, hbid]

theorem allocStep_failure {m m' : Mem} {size : Nat}
    (h : allocStep m size = .ok (none, m')) : m' = m := by
  unfold allocStep at h
  cases hm : readAllocMeta m with
  | none => simp [hm] at h; exact h.symm
  | some p =>
    obtain ⟨next, rem⟩ := p
    simp only [hm] at h
    by_cases cond : size > rem ∨ 4294967296 ≤ next ∨
        next = allocMetaBlockId ∨ stackBlockBase ≤ next ∨ (m next).isSome
    · simp [cond] at h; exact h.symm
    · simp [cond] at h

/-! ## Free -/

inductive FreeOutcome where
  | ok (m' : Mem)
  | fail (m' : Mem)

/-- Free succeeds only on a live block and removes exactly it. -/
def FreeValid (m : Mem) (id : Nat) : FreeOutcome → Prop
  | .ok m' => m id ≠ none ∧ m' = eraseMem m id
  | .fail m' => m' = m

theorem freeValid_same {m m' : Mem} {id : Nat}
    (h : FreeValid m id (.ok m')) : m' id = none := by
  rcases h with ⟨_, rfl⟩; simp [eraseMem]

theorem freeValid_other {m m' : Mem} {id b : Nat}
    (h : FreeValid m id (.ok m')) (hb : b ≠ id) : m' b = m b := by
  rcases h with ⟨_, rfl⟩; simp [eraseMem, hb]

theorem freeValid_live {m m' : Mem} {id : Nat}
    (h : FreeValid m id (.ok m')) : ∃ blk, m id = some blk := by
  rcases h with ⟨hne, _⟩
  cases hb : m id with
  | none => exact absurd hb hne
  | some blk => exact ⟨blk, rfl⟩

theorem freeValid_fail {m m' : Mem} {id : Nat}
    (h : FreeValid m id (.fail m')) : m' = m := h

theorem freeValid_fail_self (m : Mem) (id : Nat) :
    FreeValid m id (.fail m) := rfl

/-! ## Realloc -/

inductive ReallocOutcome where
  | ok (m' : Mem)
  | fail (m' : Mem)

/-- Realloc succeeds when the old block exists and the target id is either the
    same live block or a fresh id; the new contents are `resizeBlock` of the
    old block. -/
def ReallocValid (m : Mem) (oldId newId newSize : Nat) :
    ReallocOutcome → Prop
  | .ok m' =>
      ∃ oldBlk, m oldId = some oldBlk ∧
        (newId = oldId ∨ m newId = none) ∧
        m' = ((if newId = oldId then m else eraseMem m oldId).upd
          newId (resizeBlock oldBlk newSize))
  | .fail m' => m' = m

theorem reallocValid_at {m m' : Mem} {oldId newId newSize : Nat}
    (h : ReallocValid m oldId newId newSize (.ok m')) :
    ∃ oldBlk, m oldId = some oldBlk ∧
      m' newId = some (resizeBlock oldBlk newSize) := by
  rcases h with ⟨oldBlk, hold, hfresh, rfl⟩
  refine ⟨oldBlk, hold, ?_⟩
  by_cases hEq : newId = oldId <;> simp [hEq, Mem.upd]

theorem reallocValid_fail {m m' : Mem} {oldId newId newSize : Nat}
    (h : ReallocValid m oldId newId newSize (.fail m')) : m' = m := h

theorem free_double_free_rejected {m m' : Mem} {id : Nat}
    (h : FreeValid (eraseMem m id) id (.ok m')) : False := by
  rcases h with ⟨hne, _⟩
  exact hne (by simp [eraseMem])

/-! ## Abstract arena invariants and allocation contract -/

/-- A live arena block: unique block id, capacity, used high-water mark, and
    invariant bounds. -/
structure ArenaBlock where
  blockId : Nat
  cap : Nat
  used : Nat
  deriving DecidableEq, Repr

def ArenaBlock.Inv (b : ArenaBlock) : Prop := b.used ≤ b.cap

/-- Arena state matching the fields of `tg3_arena` plus its live blocks. -/
structure ArenaState where
  blocks : List ArenaBlock
  current : Option Nat
  totalAllocated : Nat
  memoryBudget : Nat
  maxSingleAlloc : Nat
  blockSize : Nat

def ArenaState.Inv (s : ArenaState) : Prop :=
  (∀ b ∈ s.blocks, b.Inv) ∧
  (∀ b₁ ∈ s.blocks, ∀ b₂ ∈ s.blocks, b₁.blockId = b₂.blockId → b₁ = b₂) ∧
  (s.current = none ∨ ∃ b ∈ s.blocks, s.current = some b.blockId) ∧
  s.totalAllocated ≤ s.memoryBudget

/-- Abstract arena allocation result: failure leaves the arena unchanged, or
    returns a block/offset pair whose aligned size fits at `offset` in that
    block's capacity and whose region starts at the old `used` mark. -/
inductive ArenaAllocOutcome where
  | ok (state : ArenaState) (blockId offset : Nat)
  | fail (state : ArenaState)

def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Contract of one arena allocation after the C-level size/budget checks.
    The returned `offset` is 8-byte aligned (the caller's `used` grows by the
    aligned size), `offset + align8 size ≤ cap`, and other blocks are
    untouched. -/
def ArenaAllocValid (s : ArenaState) (size : Nat) : ArenaAllocOutcome → Prop
  | .ok s' bid off =>
      ∃ b b' : ArenaBlock, b ∈ s.blocks ∧ b'.blockId = bid ∧ b'.blockId = b.blockId ∧
        b'.cap = b.cap ∧ b'.used = b.used + align8 size ∧
        off = b.used ∧ off + align8 size ≤ b'.cap ∧
        s'.blocks = b' :: s.blocks.filter (fun x => x.blockId ≠ b.blockId) ∧
        s'.memoryBudget = s.memoryBudget ∧ s'.maxSingleAlloc = s.maxSingleAlloc ∧
        s'.blockSize = s.blockSize
  | .fail s' => s' = s

theorem arenaAllocValid_bounds {s s' : ArenaState} {size bid off : Nat}
    (h : ArenaAllocValid s size (.ok s' bid off)) :
    ∃ b b' : ArenaBlock, b ∈ s.blocks ∧ b'.blockId = bid ∧ off = b.used ∧
      b'.used = b.used + align8 size ∧ off + align8 size ≤ b'.cap ∧
      b'.used ≤ b'.cap := by
  rcases h with ⟨b, b', hmem, hbid, hbid', hcap, hused, hoff, hfit, hblocks, _⟩
  refine ⟨b, b', hmem, hbid, hoff, hused, hfit, ?_⟩
  omega

theorem arenaAllocValid_fail {s s' : ArenaState} {size : Nat}
    (h : ArenaAllocValid s size (.fail s')) : s' = s := h

end GlTF.C.Alloc
