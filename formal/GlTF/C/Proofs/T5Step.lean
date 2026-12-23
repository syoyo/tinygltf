/-
  T5: what a step of the model builder may change. A step allocates from the
  arena, writes one output region and may set the two error flags of the parse
  context; everything that was readable before stays as it was.
-/
import GlTF.C.Proofs.T3ArenaOps
import GlTF.C.Proofs.T5Field

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Byte `i` of block `x` is caller data: all bytes of a block outside the
    arena, and the allocated payload of an arena block. -/
def Vis (A : Arena) (x i : Nat) : Prop := ∀ B ∈ A.blocks, B.id = x → 32 ≤ i ∧ i < 32 + B.used

/-- Blocks the builder manages itself: the arena struct, the allocator state
    and the parse context. The world of the callbacks is off limits as well. -/
def Own (ap cb x : Nat) : Prop := x = ap ∨ x = allocMetaBlockId ∨ x = cb ∨ x = extBlockId

/-- From `(m, A)` to `(m', A')` the arena only grows, and caller data outside
    the region `R` is unchanged. -/
structure StepW (ap cb : Nat) (m m' : Mem) (A A' : Arena) (R : Nat → Nat → Prop) : Prop where
  sub : ∀ B ∈ A.blocks, ∃ C ∈ A'.blocks, C.id = B.id ∧ B.used ≤ C.used
  fresh : ∀ x ∈ ids A', x ∈ ids A ∨ m x = none
  keep : ∀ x blk, ¬ Own ap cb x → m x = some blk →
    ∃ blk', m' x = some blk' ∧ blk'.length = blk.length ∧
      ∀ i, Vis A x i → ¬ R x i → blk'[i]? = blk[i]?

theorem StepW.refl (ap cb : Nat) (m : Mem) (A : Arena) (R : Nat → Nat → Prop) :
    StepW ap cb m m A A R :=
  ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx,
    fun x blk _ h => ⟨blk, h, rfl, fun _ _ _ => rfl⟩⟩

theorem StepW.mono {ap cb : Nat} {m m' : Mem} {A A' : Arena} {R R' : Nat → Nat → Prop}
    (h : StepW ap cb m m' A A' R) (hR : ∀ x i, R x i → R' x i) : StepW ap cb m m' A A' R' :=
  ⟨h.sub, h.fresh, fun x blk ho hm => by
    obtain ⟨blk', h1, h2, h3⟩ := h.keep x blk ho hm
    exact ⟨blk', h1, h2, fun i hv hr => h3 i hv (fun hh => hr (hR _ _ hh))⟩⟩

/-- Caller data stays caller data. -/
theorem StepW.vis {ap cb : Nat} {m m' : Mem} {A A' : Arena} {R : Nat → Nat → Prop}
    (h : StepW ap cb m m' A A' R) (hnd : (ids A').Nodup) {x i : Nat} {blk : Block}
    (hm : m x = some blk) (hv : Vis A x i) : Vis A' x i := by
  intro C hC hid
  have hx : x ∈ ids A' := hid ▸ List.mem_map_of_mem hC
  rcases h.fresh x hx with hx | hx
  · obtain ⟨B, hB, hBx⟩ := List.mem_map.mp hx
    obtain ⟨C', hC', hid', hu⟩ := h.sub B hB
    have : C' = C := ids_nodup_eq hnd hC' hC (by rw [hid', hBx, hid])
    subst this
    have := hv B hB hBx
    omega
  · rw [hx] at hm; cases hm

theorem StepW.trans {ap cb : Nat} {m m1 m2 : Mem} {A A1 A2 : Arena} {R : Nat → Nat → Prop}
    (h1 : StepW ap cb m m1 A A1 R) (h2 : StepW ap cb m1 m2 A1 A2 R) (hnd : (ids A1).Nodup)
    (hown : ∀ x ∈ ids A2, ¬ Own ap cb x) : StepW ap cb m m2 A A2 R := by
  refine ⟨fun B hB => ?_, fun x hx => ?_, fun x blk ho hm => ?_⟩
  · obtain ⟨C, hC, e, u⟩ := h1.sub B hB
    obtain ⟨D, hD, e', u'⟩ := h2.sub C hC
    exact ⟨D, hD, e'.trans e, by omega⟩
  · rcases h2.fresh x hx with h | h
    · exact h1.fresh x h
    · right
      cases hm : m x with
      | none => rfl
      | some blk =>
        obtain ⟨blk', h', _⟩ := h1.keep x blk (hown x hx) hm
        rw [h] at h'; cases h'
  · obtain ⟨b1, e1, l1, g1⟩ := h1.keep x blk ho hm
    obtain ⟨b2, e2, l2, g2⟩ := h2.keep x b1 ho e1
    exact ⟨b2, e2, l2.trans l1, fun i hv hr =>
      (g2 i (h1.vis hnd hm hv) hr).trans (g1 i hv hr)⟩

/-- A block outside the arena and the region is unchanged. -/
theorem StepW.same {ap cb : Nat} {m m' : Mem} {A A' : Arena} {R : Nat → Nat → Prop}
    (h : StepW ap cb m m' A A' R) {x : Nat} {blk : Block} (ho : ¬ Own ap cb x) (hx : x ∉ ids A)
    (hR : ∀ i, ¬ R x i) (hm : m x = some blk) : m' x = some blk := by
  obtain ⟨blk', h1, h2, h3⟩ := h.keep x blk ho hm
  rw [h1]; congr 1
  exact List.ext_getElem? fun i => h3 i (fun B hB e => absurd (e ▸ List.mem_map_of_mem hB) hx) (hR i)

/-- A step that calls no callback. -/
structure StepTo (ap cb : Nat) (m m' : Mem) (A A' : Arena) (R : Nat → Nat → Prop) : Prop extends StepW ap cb m m' A A' R where
  ext : m' extBlockId = m extBlockId

instance {ap cb : Nat} {m m' : Mem} {A A' : Arena} {R : Nat → Nat → Prop} : CoeOut (StepTo ap cb m m' A A' R) (StepW ap cb m m' A A' R) :=
  ⟨StepTo.toStepW⟩

theorem StepTo.refl (ap cb : Nat) (m : Mem) (A : Arena) (R : Nat → Nat → Prop) : StepTo ap cb m m A A R :=
  ⟨.refl .., rfl⟩

theorem StepTo.mono {ap cb : Nat} {m m' : Mem} {A A' : Arena} {R R' : Nat → Nat → Prop}
    (h : StepTo ap cb m m' A A' R) (hR : ∀ x i, R x i → R' x i) : StepTo ap cb m m' A A' R' :=
  ⟨h.toStepW.mono hR, h.ext⟩

theorem StepTo.trans {ap cb : Nat} {m m1 m2 : Mem} {A A1 A2 : Arena} {R : Nat → Nat → Prop}
    (h1 : StepTo ap cb m m1 A A1 R) (h2 : StepTo ap cb m1 m2 A1 A2 R) (hnd : (ids A1).Nodup)
    (hown : ∀ x ∈ ids A2, ¬ Own ap cb x) : StepTo ap cb m m2 A A2 R :=
  ⟨h1.toStepW.trans h2.toStepW hnd hown, h2.ext.trans h1.ext⟩

/-! ### The parse context -/

/-- 32-bit flag at offset `o` of the context. -/
def flagAt (blk : Block) (o : Nat) : Nat := decodeLE ((blk.drop o).take 4)
def hasErr (blk : Block) : Prop := flagAt blk 284 ≠ 0
def oomErr (blk : Block) : Prop := flagAt blk 288 ≠ 0

/-- Only the error flags and the scratch objects after them may change, and a
    flag that is set stays set. -/
structure CtxTo (c c' : Block) : Prop where
  len : c'.length = c.length
  same : ∀ i, i < 284 → c'[i]? = c[i]?
  err : hasErr c → hasErr c'
  oom : oomErr c → oomErr c'

theorem CtxTo.refl (c : Block) : CtxTo c c := ⟨rfl, fun _ _ => rfl, id, id⟩
theorem CtxTo.trans {a b c : Block} (h1 : CtxTo a b) (h2 : CtxTo b c) : CtxTo a c :=
  ⟨h2.len.trans h1.len, fun i h => (h2.same i h).trans (h1.same i h), h2.err ∘ h1.err, h2.oom ∘ h1.oom⟩

private theorem flagAt_splice_same {c : Block} {o : Nat} (h : o + 4 ≤ c.length) :
    flagAt (splice c o (encodeLE 4 1)) o = 1 := by
  have := splice_inside c o (encodeLE 4 1) (by rw [encodeLE_length]; exact h)
  rw [encodeLE_length] at this
  rw [flagAt, this, decodeLE_encodeLE]

private theorem flagAt_splice_other {c : Block} {o o' : Nat} (h : o + 4 ≤ c.length)
    (hd : o' + 4 ≤ o ∨ o + 4 ≤ o') : flagAt (splice c o (encodeLE 4 1)) o' = flagAt c o' := by
  have hl : o + (encodeLE 4 1).length ≤ c.length := by rw [encodeLE_length]; exact h
  unfold flagAt
  rcases hd with hd | hd
  · rw [read_prefix c o _ hl o' 4 hd]
  · rw [read_suffix c o _ hl o' 4 (by rw [encodeLE_length]; exact hd)]

theorem CtxTo.setErr {c : Block} (h : 304 ≤ c.length) :
    CtxTo c (splice c 284 (encodeLE 4 1)) ∧ hasErr (splice c 284 (encodeLE 4 1)) := by
  have hl : 284 + (encodeLE 4 1).length ≤ c.length := by rw [encodeLE_length]; omega
  have he : hasErr (splice c 284 (encodeLE 4 1)) := by
    rw [hasErr, flagAt_splice_same (by omega)]; decide
  refine ⟨⟨splice_length _ _ _ hl, fun i hi => ?_, fun _ => he, fun ho => ?_⟩, he⟩
  · rw [splice_getElem? _ _ _ hl, encodeLE_length]
    split
    · rfl
    · first | rfl | rw [if_neg (by omega)]
  · rw [oomErr, flagAt_splice_other (by omega) (by omega)]; exact ho

theorem CtxTo.setOom {c : Block} (h : 304 ≤ c.length) :
    CtxTo c (splice c 288 (encodeLE 4 1)) ∧ oomErr (splice c 288 (encodeLE 4 1)) := by
  have hl : 288 + (encodeLE 4 1).length ≤ c.length := by rw [encodeLE_length]; omega
  have he : oomErr (splice c 288 (encodeLE 4 1)) := by
    rw [oomErr, flagAt_splice_same (by omega)]; decide
  refine ⟨⟨splice_length _ _ _ hl, fun i hi => ?_, fun ho => ?_, fun _ => he⟩, he⟩
  · rw [splice_getElem? _ _ _ hl, encodeLE_length]
    split
    · rfl
    · first | rfl | rw [if_neg (by omega)]
  · rw [hasErr, flagAt_splice_other (by omega) (by omega)]; exact ho

theorem ErrAt.ctxTo {c c' : Block} (h : ErrAt c 8) (hc : CtxTo c c') : ErrAt c' 8 :=
  h.congr hc.len fun i _ _ => hc.same i (by omega)

theorem Fld.ctxTo {c c' : Block} {o v : Nat} (hf : Fld c o v) (h : CtxTo c c') (ho : o + 8 ≤ 284) :
    Fld c' o v := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨by rw [h.len]; exact h1, ?_, h3⟩
  rw [← h2]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.same _ (by omega)
  · rfl

/-- The builder state: an arena at `ap`, and a parse context at block `cb`
    that points to it. -/
structure Env (ap cb : Nat) (m : Mem) (A : Arena) (c : Block) : Prop where
  arena : ArenaAt m ap A
  ctx : m cb = some c
  ctxRoom : 4416 ≤ c.length
  ctxArena : Fld c 0 (ptrPack (.ptr ap 0))
  /-- `ctx->errors` is the caller's error stack or null. -/
  ctxErr : ErrAt c 8
  cbAp : cb ≠ ap
  cbMeta : cb ≠ allocMetaBlockId
  cbIds : cb ∉ ids A
  extMem : ∃ blk, m extBlockId = some blk
  apExt : extBlockId ≠ ap
  cbExt : extBlockId ≠ cb
  extIds : extBlockId ∉ ids A
  /-- Offsets into arena blocks fit the packed pointer representation. -/
  budget : A.budget < 4294967296

theorem Env.ctxLen {ap cb : Nat} {m : Mem} {A : Arena} {c : Block} (E : Env ap cb m A c) : 304 ≤ c.length :=
  Nat.le_trans (by decide) E.ctxRoom

theorem Env.own {ap cb : Nat} {m : Mem} {A : Arena} {c : Block} (E : Env ap cb m A c) :
    ∀ x ∈ ids A, ¬ Own ap cb x := by
  intro x hx
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hids, _, _, hnx, _⟩ := E.arena
  have := hids B hB
  rintro (h | h | h | h)
  · exact this.2 h
  · have h' := this.1; rw [h] at h'; simp [allocMetaBlockId] at h'; omega
  · exact E.cbIds (h ▸ hx)
  · exact E.extIds (h ▸ hx)

theorem Env.nodup {ap cb : Nat} {m : Mem} {A : Arena} {c : Block} (E : Env ap cb m A c) :
    (ids A).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := E.arena; exact h

theorem Env.ap_lt {ap cb : Nat} {m : Mem} {A : Arena} {c : Block} (E : Env ap cb m A c) :
    ap < 4294967295 := by
  obtain ⟨ab, hm, _, hmeta, _, _, _, _, _, _, _, _, _, _, hfr, hnx, _⟩ := E.arena
  refine Nat.lt_of_not_le fun hc => ?_
  rw [hfr ap (by omega) hmeta] at hm; cases hm

/-- Evaluating `ctx->arena`. -/
theorem Env.ev_arena {ap cb : Nat} {m : Mem} {A : Arena} {c : Block} (E : Env ap cb m A c)
    {lc : Locals} {ro : Bool} {j : Nat} (h : lc j = some (.ptr cb 0)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr (.field (.var j) 0)) (.ptr ap 0) :=
  vfree_evLoadPtrAt (by simpa using evFieldVar (o := 0) h E.ctx (by omega)) E.ctx E.ctxArena E.ap_lt

/-- Changing the flags of the context. -/
theorem Env.setCtx {ap cb : Nat} {m : Mem} {A : Arena} {c c' : Block} (E : Env ap cb m A c)
    (h : CtxTo c c') (R : Nat → Nat → Prop) :
    Env ap cb (m.upd cb c') A c' ∧ StepTo ap cb m (m.upd cb c') A A R := by
  refine ⟨⟨E.arena.upd_foreign E.ctx E.cbAp E.cbMeta E.cbIds, by simp [Mem.upd], by
    rw [h.len]; exact E.ctxRoom, E.ctxArena.ctxTo h (by omega), E.ctxErr.ctxTo h, E.cbAp, E.cbMeta, E.cbIds, by simpa [Mem.upd, E.cbExt] using E.extMem, E.apExt, E.cbExt, E.extIds, E.budget⟩,
    ⟨⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ?_⟩, by simp [Mem.upd, E.cbExt]⟩⟩
  have : x ≠ cb := fun e => ho (Or.inr (Or.inr (Or.inl e)))
  exact ⟨blk, by simp [Mem.upd, this, hm], rfl, fun _ _ _ => rfl⟩

/-! ### Output regions -/

/-- The bytes `[qo, qo + w)` of block `q`. -/
def Reg (q qo w : Nat) (x i : Nat) : Prop := x = q ∧ qo ≤ i ∧ i < qo + w

/-- A writable output of `w` bytes: caller data, not one of the builder's own
    blocks. It may lie inside an arena block. -/
structure OutAt (ap cb : Nat) (m : Mem) (A : Arena) (q qo w : Nat) (qblk : Block) : Prop where
  mem : m q = some qblk
  len : qo + w ≤ qblk.length
  own : ¬ Own ap cb q
  vis : ∀ i, qo ≤ i → i < qo + w → Vis A q i

/-- The output is still there after a step. -/
theorem OutAt.step {ap cb : Nat} {m m' : Mem} {A A' : Arena} {q qo w : Nat} {qblk : Block}
    {R : Nat → Nat → Prop} (h : OutAt ap cb m A q qo w qblk) (hs : StepW ap cb m m' A A' R)
    (hnd : (ids A').Nodup) : ∃ qblk', OutAt ap cb m' A' q qo w qblk' ∧ qblk'.length = qblk.length ∧
      ∀ i, Vis A q i → ¬ R q i → qblk'[i]? = qblk[i]? := by
  obtain ⟨b', h1, h2, h3⟩ := hs.keep q qblk h.own h.mem
  exact ⟨b', ⟨h1, by rw [h2]; exact h.len, h.own, fun i a b => hs.vis hnd h.mem (h.vis i a b)⟩, h2, h3⟩

theorem OutAt.sub {ap cb : Nat} {m : Mem} {A : Arena} {q qo w qo' w' : Nat} {qblk : Block}
    (h : OutAt ap cb m A q qo w qblk) (h1 : qo ≤ qo') (h2 : qo' + w' ≤ qo + w) :
    OutAt ap cb m A q qo' w' qblk :=
  ⟨h.mem, by have := h.len; omega, h.own, fun i a b => h.vis i (by omega) (by omega)⟩

/-- Writing inside an output region. -/
theorem Env.write {ap cb : Nat} {m : Mem} {A : Arena} {c qblk : Block} {q qo w d : Nat} {bs : Block}
    (E : Env ap cb m A c) (O : OutAt ap cb m A q qo w qblk) (hd : qo ≤ d)
    (hw : d + bs.length ≤ qo + w) (hne : bs ≠ []) :
    Env ap cb (m.upd q (splice qblk d bs)) A c ∧
    OutAt ap cb (m.upd q (splice qblk d bs)) A q qo w (splice qblk d bs) ∧
    StepTo ap cb m (m.upd q (splice qblk d bs)) A A (Reg q qo w) := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hl : d + bs.length ≤ qblk.length := by have := O.len; omega
  have hq1 : q ≠ ap := fun e => O.own (Or.inl e)
  have hq2 : q ≠ allocMetaBlockId := fun e => O.own (Or.inr (Or.inl e))
  have hq3 : q ≠ cb := fun e => O.own (Or.inr (Or.inr (Or.inl e)))
  have hq4 : extBlockId ≠ q := fun e => O.own (Or.inr (Or.inr (Or.inr e.symm)))
  have hA : ArenaAt (m.upd q (splice qblk d bs)) ap A := by
    by_cases hx : q ∈ ids A
    · obtain ⟨B, hB, e⟩ := List.mem_map.mp hx
      have := O.vis d hd (by omega) B hB e
      exact E.arena.upd_payload hx O.mem this.1 hl
    · exact E.arena.upd_foreign O.mem hq1 hq2 hx
  refine ⟨⟨hA, by simp [Mem.upd, Ne.symm hq3, E.ctx], E.ctxRoom, E.ctxArena, E.ctxErr, E.cbAp, E.cbMeta,
    E.cbIds, by simpa [Mem.upd, hq4] using E.extMem, E.apExt, E.cbExt, E.extIds, E.budget⟩, ⟨by simp [Mem.upd], by rw [splice_length _ _ _ hl]; exact O.len, O.own, O.vis⟩,
    ⟨⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ?_⟩, by simp [Mem.upd, hq4]⟩⟩
  by_cases hx : x = q
  · subst hx
    rw [O.mem] at hm; cases hm
    refine ⟨_, by simp [Mem.upd], splice_length _ _ _ hl, fun i _ hr => ?_⟩
    rw [splice_getElem? _ _ _ hl]
    split
    · rfl
    · rw [if_neg (fun h => hr ⟨rfl, by omega, by omega⟩)]
  · exact ⟨blk, by simp [Mem.upd, hx, hm], rfl, fun _ _ _ => rfl⟩

/-! ### Allocations -/

theorem newBlock_budget {A A' : Arena} {sz id : Nat} (h : A.newBlock sz = some (id, A')) :
    A'.budget = A.budget := by
  have := newBlock_unfold A sz _ rfl
  rw [h] at this
  repeat' split at this
  all_goals first
    | (cases this; done)
    | (cases this; rfl)

theorem alloc_budget (A : Arena) (n : Nat) : (A.alloc n).2.budget = A.budget := by
  unfold Arena.alloc
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (rename_i h; have := newBlock_budget h; exact this)

/-- An arena operation that keeps the old payload is a step that writes
    nothing. -/
theorem Env.alloc {ap cb : Nat} {m m' : Mem} {A : Arena} {c : Block} {n : Nat}
    (E : Env ap cb m A c) (hA' : ArenaAt m' ap (A.alloc n).2) (hk : ArenaKeep m m' A)
    (hf : ∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids (A.alloc n).2 → m' x = m x)
    (R : Nat → Nat → Prop) :
    Env ap cb m' (A.alloc n).2 c ∧ StepTo ap cb m m' A (A.alloc n).2 R := by
  have hcb := alloc_foreign (n := n) E.arena E.ctx E.cbIds E.cbMeta
  obtain ⟨xb, hxb⟩ := E.extMem
  have hx := alloc_foreign (n := n) E.arena hxb E.extIds (by decide)
  refine ⟨⟨hA', by rw [hf cb E.cbAp E.cbMeta hcb]; exact E.ctx, E.ctxRoom, E.ctxArena, E.ctxErr, E.cbAp,
    E.cbMeta, hcb, ⟨xb, by rw [hf _ E.apExt (by decide) hx]; exact hxb⟩, E.apExt, E.cbExt, hx, by rw [alloc_budget]; exact E.budget⟩, ⟨⟨alloc_sub A n, fun x hx => ?_,
    fun x blk ho hm => ?_⟩, hf _ E.apExt (by decide) hx⟩⟩
  · by_cases hin : x ∈ ids A
    · exact Or.inl hin
    · right
      cases hm : m x with
      | none => rfl
      | some blk =>
        have hmeta : x ≠ allocMetaBlockId := by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hids, _, _, hnx, _⟩ := hA'
          have := (hids B hB).1
          intro h; rw [h] at this; simp [allocMetaBlockId] at this; omega
        exact absurd hx (alloc_foreign E.arena hm hin hmeta)
  · have h1 : x ≠ ap := fun e => ho (Or.inl e)
    have h2 : x ≠ allocMetaBlockId := fun e => ho (Or.inr (Or.inl e))
    by_cases hx : x ∈ ids A
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
      obtain ⟨blk', g1, g2, g3⟩ := hk B hB blk hm
      exact ⟨blk', g1, g2, fun i hv _ => g3 i (hv B hB rfl).1 (hv B hB rfl).2⟩
    · exact ⟨blk, by rw [hf x h1 h2 (alloc_foreign E.arena hm hx h2)]; exact hm, rfl,
        fun _ _ _ => rfl⟩

/-- Bytes `[o, o + n)` of block `b` were allocated between `(m, A)` and `A'`:
    caller data now, but not before. -/
structure FreshAt (m : Mem) (A A' : Arena) (b o n : Nat) : Prop where
  mem : b ∈ ids A'
  now : ∀ i, o ≤ i → i < o + n → Vis A' b i
  before : ∀ i, o ≤ i → i < o + n → ∀ blk, m b = some blk → ¬ Vis A b i
  small : b < 4294967295 ∧ o + n < 4294967296

theorem Env.fresh' {ap cb : Nat} {m m' : Mem} {A : Arena} {c' : Block} {n b o : Nat}
    (hA : ArenaAt m ap A) (E' : Env ap cb m' (A.alloc n).2 c') (h : (A.alloc n).1 = some (b, o)) :
    FreshAt m A (A.alloc n).2 b o n := by
  obtain ⟨L, hL, hid, hle, ho, hsub⟩ := alloc_some_spec h
  have hLm := List.mem_of_getLast? hL
  have hn8 : n ≤ Arena.align8 n := by rw [align8_eq]; omega
  have hbm : b ∈ ids (A.alloc n).2 := hid ▸ List.mem_map_of_mem hLm
  refine ⟨hbm, fun i h1 h2 B hB e => ?_, fun i h1 h2 blk hm hv => ?_, ?_⟩
  · have : B = L := ids_nodup_eq E'.nodup hB hLm (by rw [e, hid])
    subst this; omega
  · by_cases hin : b ∈ ids A
    · obtain ⟨B, hB, e⟩ := List.mem_map.mp hin
      have := alloc_fresh_slice hA h B hB e
      have := hv B hB e
      omega
    · exact alloc_foreign (n := n) hA hm hin
        (fun e => E'.own b hbm (Or.inr (Or.inl e))) hbm
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hch, _, hids, _, _, hnx, htot, hbud⟩ := E'.arena
    obtain ⟨_, _, _, _, _, _, _, hu, _⟩ := hch.last hL
    have h1 := (hids L hLm).1
    have h2 : Arena.hdr + L.cap ≤ (A.alloc n).2.total := by
      rw [htot]
      exact nat_le_sum_of_mem (List.mem_map.mpr ⟨L, hLm, rfl⟩)
    have h3 := E'.budget
    simp only [Arena.hdr] at h2
    omega

theorem Env.fresh {ap cb : Nat} {m m' : Mem} {A : Arena} {c c' : Block} {n b o : Nat}
    (E : Env ap cb m A c) (E' : Env ap cb m' (A.alloc n).2 c') (h : (A.alloc n).1 = some (b, o)) :
    FreshAt m A (A.alloc n).2 b o n := Env.fresh' E.arena E' h

theorem FreshAt.pull {ap cb : Nat} {m m1 : Mem} {A A' : Arena} {R : Nat → Nat → Prop} {b o n : Nat}
    (h : FreshAt m1 A A' b o n) (hs : StepW ap cb m m1 A A R) (hb : ¬ Own ap cb b) :
    FreshAt m A A' b o n :=
  ⟨h.mem, h.now, fun i h1 h2 blk hm => by
    obtain ⟨blk', hm', _⟩ := hs.keep b blk hb hm
    exact h.before i h1 h2 blk' hm', h.small⟩

/-! ### Reading equal bytes -/

theorem take_drop_congr {l l' : Block} {o n : Nat} (h : ∀ i, o ≤ i → i < o + n → l'[i]? = l[i]?) :
    (l'.drop o).take n = (l.drop o).take n := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h _ (by omega) (by omega)
  · rfl

theorem Fld.congr {l l' : Block} {o v : Nat} (hf : Fld l o v) (hl : l'.length = l.length)
    (h : ∀ i, o ≤ i → i < o + 8 → l'[i]? = l[i]?) : Fld l' o v :=
  ⟨by rw [hl]; exact hf.1, by rw [take_drop_congr h]; exact hf.2.1, hf.2.2⟩

theorem Fld32.congr {l l' : Block} {o v : Nat} (hf : Fld32 l o v) (hl : l'.length = l.length)
    (h : ∀ i, o ≤ i → i < o + 4 → l'[i]? = l[i]?) : Fld32 l' o v :=
  ⟨by rw [hl]; exact hf.1, by rw [take_drop_congr h]; exact hf.2.1, hf.2.2⟩

end GlTF.C.Proofs
