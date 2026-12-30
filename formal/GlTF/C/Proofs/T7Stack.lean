import GlTF.C.Proofs.ExtStep

/-! Stack allocation and call boundaries for the model writer. The prefix
    describes only the search window, so metadata and high reserved blocks
    are independent of the current depth. -/
namespace GlTF.C.Proofs

def stackSlot (i : Nat) := stackBlockBase + i

structure StackPrefix (m : Mem) (depth : Nat) : Prop where
  bound : depth ≤ 65536
  used : ∀ i, i < depth → (m (stackSlot i)).isSome
  free : ∀ i, depth ≤ i → i < 65536 → m (stackSlot i) = none

variable {m m' m₀ : Mem} {depth i n : Nat}

theorem stackSlot_bounds (hi : i < 65536) :
    stackBlockBase ≤ stackSlot i ∧ stackSlot i < stackBlockBase + 65536 ∧
    stackSlot i < allocMetaBlockId := by
  unfold stackSlot stackBlockBase allocMetaBlockId
  omega

private theorem find_after (m : Mem) (start count fuel : Nat)
    (h : count < fuel) (busy : ∀ i, i < count → (m (start + i)).isSome)
    (empty : m (start + count) = none) :
    findFreeBlock m start fuel = some (start + count) := by
  induction count generalizing start fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [findFreeBlock, show m start = none from empty]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hs : (m start).isSome := busy 0 (by omega)
      rw [findFreeBlock, ite_eq_left hs, show start + (k+1) = start + 1 + k by omega]
      apply ih _ _ (by omega)
      · intro j hj
        rw [show start + 1 + j = start + (j+1) by omega]
        exact busy _ (by omega)
      · rw [show start + 1 + k = start + (k+1) by omega]
        exact empty

theorem StackPrefix.find (h : StackPrefix m depth) (room : depth < 65536) :
    findFreeBlock m stackBlockBase 65536 = some (stackSlot depth) :=
  find_after m _ _ _ room h.used (h.free _ (Nat.le_refl _) room)

theorem StackPrefix.push (h : StackPrefix m depth) (room : depth < 65536) (blk : Block) :
    StackPrefix (m.upd (stackSlot depth) blk) (depth+1) := by
  refine ⟨room, ?_, ?_⟩
  · intro j hj
    by_cases e : j = depth
    · simp [e, Mem.upd]
    · simpa [Mem.upd, stackSlot, e] using h.used j (by omega)
  · intro j hj hj'
    have e : j ≠ depth := by omega
    simpa [Mem.upd, stackSlot, e] using h.free j (by omega) hj'

theorem StackPrefix.alloc (h : StackPrefix m depth) (room : depth < 65536)
    (size : n < 4294967296) :
    extStep (.stack n) m [] =
      .ok (.ptr (stackSlot depth) 0, m.upd (stackSlot depth) (List.replicate n 0)) := by
  simp [extStep, size, h.find room]

theorem StackPrefix.exec {p : Prog} {lc : Locals} {d : Nat}
    (h : StackPrefix m depth) (room : depth < 65536) (size : n < 4294967296) :
    ExS p ⟨lc, m, false⟩ (.ext (.stack n) (some d) []) .normal
      ⟨lc.upd d (.ptr (stackSlot depth) 0),
       m.upd (stackSlot depth) (List.replicate n 0), false⟩ :=
  ExS.ext EvArgs.nil rfl (h.alloc room size)

theorem restore_heap (lt : i < stackBlockBase) : restoreStack m₀ m i = m i := by
  simp [restoreStack, lt]

theorem restore_live (live : (m₀ i).isSome) : restoreStack m₀ m i = m i := by
  cases he : m₀ i with
  | none => simp [he] at live
  | some b => simp [restoreStack, he]

theorem restore_new (hi : stackBlockBase ≤ i) (empty : m₀ i = none) :
    restoreStack m₀ m i = none := by
  simp [restoreStack, Nat.not_lt.mpr hi, empty]

theorem restore_metadata (live : (m₀ allocMetaBlockId).isSome) :
    readAllocMeta (restoreStack m₀ m) = readAllocMeta m := by
  unfold readAllocMeta
  rw [restore_live live]

theorem restore_frame (same : m i = m₀ i) : restoreStack m₀ m i = m₀ i := by
  unfold restoreStack
  rw [same]
  cases m₀ i <;> simp

theorem StackPrefix.restore (h : StackPrefix m₀ depth)
    (live : ∀ j, j < depth → (m (stackSlot j)).isSome) :
    StackPrefix (restoreStack m₀ m) depth := by
  refine ⟨h.bound, ?_, ?_⟩
  · intro j hj
    rw [restore_live (h.used j hj)]
    exact live j hj
  · intro j hj hj'
    exact restore_new (stackSlot_bounds hj').1 (h.free j hj hj')

theorem StackPrefix.call_dst {p : Prog} {lc : Locals} {d f args vs fn v s'}
    (h : StackPrefix m depth)
    (ha : EvArgs p ⟨lc, m, false⟩ args vs) (hf : p f = some fn)
    (len : fn.params.length = vs.length)
    (body : ExS p ⟨frameLocals fn.params vs, m, false⟩ fn.body (.ret (some v)) s')
    (live : ∀ j, j < depth → (s'.mem (stackSlot j)).isSome) :
    ExS p ⟨lc, m, false⟩ (.callS (some d) f args) .normal
      ⟨lc.upd d v, restoreStack m s'.mem, false⟩ ∧
    StackPrefix (restoreStack m s'.mem) depth :=
  ⟨ExS.callS_dst ha hf len body, h.restore live⟩

end GlTF.C.Proofs
