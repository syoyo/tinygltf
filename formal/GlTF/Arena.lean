/-
  Specification of the tinygltf arena (`tg3__arena_*` in tiny_gltf_v3.c).

  The arena is a chain of blocks, each a 32-byte header followed by `cap`
  payload bytes.  Allocations are rounded up to 8 bytes and carved from the
  last block; when it lacks room a new block of `max blockSize size` bytes is
  requested from the user allocator, subject to `maxSingle` and the memory
  budget.  The user allocator is modelled like MiniC's `allocStep`: it hands
  out ids `next, next+1, …` and fails once its byte budget `rem` is
  exhausted.

  `Arena.alloc` returns the (block id, byte offset) of the allocation, or
  `none` on failure (state unchanged).
-/
namespace GlTF

/-- One arena block: its id, bytes used and payload capacity. -/
structure ABlock where
  id : Nat
  used : Nat
  cap : Nat
  deriving Repr, DecidableEq

structure Arena where
  blocks : List ABlock
  total : Nat
  budget : Nat
  maxSingle : Nat
  blockSize : Nat
  /-- user-allocator state: next block id and remaining byte budget -/
  next : Nat
  rem : Nat
  deriving Repr

namespace Arena

def hdr : Nat := 32
def defaultBlockSize : Nat := 256 * 1024
def defaultBudget : Nat := 2 ^ 30
def u64max : Nat := 2 ^ 64 - 1

/-- `(n + 7) & ~7`. -/
def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- `tg3__arena_init` on a fresh arena, with the allocator state. -/
def init (budget maxSingle blockSize next rem : Nat) : Arena :=
  { blocks := [], total := 0,
    budget := if budget > 0 then budget else defaultBudget,
    maxSingle := maxSingle,
    blockSize := if blockSize > 0 then blockSize else defaultBlockSize,
    next := next, rem := rem }

/-- `tg3__arena_new_block A size`: the new block's id, or `none`. -/
def newBlock (A : Arena) (size : Nat) : Option (Nat × Arena) :=
  let cap := if A.blockSize < size then size else A.blockSize
  if A.maxSingle ≠ 0 ∧ cap > A.maxSingle then none
  else if A.budget < hdr then none
  else if cap > A.budget - hdr then none
  else if A.total > A.budget - hdr - cap then none
  else if hdr > u64max - cap then none
  -- The allocator reserves ids from C.stackBlockBase for stack blocks.
  -- T3Arena.newBlock_unfold checks agreement by definitional equality.
  else if hdr + cap > A.rem ∨ 4000000000 ≤ A.next then none
  else some (A.next, { A with
    blocks := A.blocks ++ [⟨A.next, 0, cap⟩],
    total := A.total + (hdr + cap),
    next := A.next + 1, rem := A.rem - (hdr + cap) })

/-- Bump `used` of the last block. -/
def bumpLast : List ABlock → Nat → List ABlock
  | [], _ => []
  | [b], k => [{ b with used := b.used + k }]
  | b :: bs, k => b :: bumpLast bs k

/-- `tg3__arena_alloc A n`. -/
def alloc (A : Arena) (n : Nat) : Option (Nat × Nat) × Arena :=
  if n = 0 then (none, A)
  else if A.maxSingle ≠ 0 ∧ n > A.maxSingle then (none, A)
  else if n > u64max - 7 then (none, A)
  else
    let sz := align8 n
    let fits : Bool := match A.blocks.getLast? with
      | some b => decide (b.used ≤ b.cap ∧ sz ≤ b.cap - b.used)
      | none => false
    if fits then
      match A.blocks.getLast? with
      | some b => (some (b.id, hdr + b.used), { A with blocks := bumpLast A.blocks sz })
      | none => (none, A)
    else
      match newBlock A sz with
      | none => (none, A)
      | some (id, A') => (some (id, hdr), { A' with blocks := bumpLast A'.blocks sz })

/-- Run a sequence of allocations. -/
def allocMany (A : Arena) : List Nat → List (Option (Nat × Nat)) × Arena
  | [] => ([], A)
  | n :: ns =>
    let (r, A1) := A.alloc n
    let (rs, A2) := A1.allocMany ns
    (r :: rs, A2)

end Arena
end GlTF
