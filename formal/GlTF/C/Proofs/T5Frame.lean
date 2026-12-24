/-
  T5: the state of the model builder and the shape of every parser theorem.

  A parser writes one output region and allocates. What it stores there is
  described by a predicate on memory together with a proof that no later step
  can invalidate it (`Holds`), as long as such steps keep to the bytes they own.
  That lets the results of consecutive parsers be combined without tracking
  which arena blocks they live in.
-/
import GlTF.C.Proofs.T5String
import GlTF.C.Proofs.T5Fits
import GlTF.C.Proofs.T4TreeFrame
import GlTF.C.Proofs.ExtStep

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### Steps that write their own allocations -/

/-- Byte `i` of block `x` holds caller data in `(m, A)`. -/
def Old (m : Mem) (A : Arena) (x i : Nat) : Prop := (∃ blk, m x = some blk) ∧ Vis A x i

variable {ap cb : Nat}

theorem StepW.weaken {m m' : Mem} {A A' : Arena} {R R' : Nat → Nat → Prop}
    (h : StepW ap cb m m' A A' R) (hR : ∀ x i, ¬ Own ap cb x → Old m A x i → R x i → R' x i) :
    StepW ap cb m m' A A' R' :=
  ⟨h.sub, h.fresh, fun x blk ho hm => by
    obtain ⟨blk', h1, h2, h3⟩ := h.keep x blk ho hm
    exact ⟨blk', h1, h2, fun i hv hr => h3 i hv (fun hh => hr (hR _ _ ho ⟨⟨_, hm⟩, hv⟩ hh))⟩⟩

theorem StepW.old {m m' : Mem} {A A' : Arena} {R : Nat → Nat → Prop}
    (h : StepW ap cb m m' A A' R) (hnd : (ids A').Nodup) {x i : Nat} (hx : ¬ Own ap cb x)
    (ho : Old m A x i) : Old m' A' x i := by
  obtain ⟨⟨blk, hm⟩, hv⟩ := ho
  obtain ⟨blk', h1, _⟩ := h.keep x blk hx hm
  exact ⟨⟨_, h1⟩, h.vis hnd hm hv⟩

/-- The second step may also write memory allocated by the first one. -/
theorem StepW.trans' {m m1 m2 : Mem} {A A1 A2 : Arena} {R R2 : Nat → Nat → Prop}
    (h1 : StepW ap cb m m1 A A1 R) (h2 : StepW ap cb m1 m2 A1 A2 R2)
    (hR : ∀ x i, ¬ Own ap cb x → Old m A x i → R2 x i → R x i) (hnd : (ids A1).Nodup)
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
      (g2 i (h1.vis hnd hm hv) (fun h => hr (hR x i ho ⟨⟨_, hm⟩, hv⟩ h))).trans (g1 i hv hr)⟩

/-! ### Facts that later steps cannot invalidate -/

/-- `mz` is `m'` except for blocks whose old caller data lies in `W` as a whole:
    those may have been overwritten or freed. -/
def Lost (ap cb : Nat) (m : Mem) (A : Arena) (W : Nat → Nat → Prop) (m' mz : Mem) : Prop :=
  ∀ x, mz x = m' x ∨ (¬ Own ap cb x ∧ ∀ i, Old m A x i → W x i)

theorem Lost.refl {m m' : Mem} {A : Arena} {W : Nat → Nat → Prop} : Lost ap cb m A W m' m' :=
  fun _ => Or.inl rfl

theorem Lost.weaken {m m' mz : Mem} {A : Arena} {W W' : Nat → Nat → Prop} (h : Lost ap cb m A W' m' mz)
    (hW : ∀ x i, ¬ Own ap cb x → Old m A x i → W' x i → W x i) : Lost ap cb m A W m' mz :=
  fun x => (h x).imp id fun h => ⟨h.1, fun i hi => hW x i h.1 hi (h.2 i hi)⟩

/-- `P` is true after every sequence of steps from `(m, A)` that changes caller
    data only inside `W`, also if blocks inside `W` are freed afterwards. -/
def Holds (ap cb : Nat) (m : Mem) (A : Arena) (W : Nat → Nat → Prop) (P : Mem → Prop) : Prop :=
  ∀ m' A' mz, StepW ap cb m m' A A' W → (∀ x ∈ ids A', ¬ Own ap cb x) → Lost ap cb m A W m' mz → P mz

namespace Holds
variable {m m' : Mem} {A A' : Arena} {W W' R : Nat → Nat → Prop} {P Q : Mem → Prop}

theorem now (h : Holds ap cb m A W P) (hown : ∀ x ∈ ids A, ¬ Own ap cb x) : P m :=
  h m A m (StepW.refl _ _ _ _ _) hown Lost.refl

theorem imp (h : Holds ap cb m A W P) (hPQ : ∀ m, P m → Q m) : Holds ap cb m A W Q :=
  fun m' A' mz h1 h2 h3 => hPQ _ (h m' A' mz h1 h2 h3)

theorem and (h : Holds ap cb m A W P) (h' : Holds ap cb m A W Q) :
    Holds ap cb m A W (fun m => P m ∧ Q m) :=
  fun m' A' mz h1 h2 h3 => ⟨h m' A' mz h1 h2 h3, h' m' A' mz h1 h2 h3⟩

theorem mono (h : Holds ap cb m A W P) (hW : ∀ x i, ¬ Own ap cb x → Old m A x i → W' x i → W x i) :
    Holds ap cb m A W' P :=
  fun m' A' mz h1 h2 h3 => h m' A' mz (h1.weaken hW) h2 (h3.weaken hW)

theorem step (h : Holds ap cb m A W P) (hs : StepW ap cb m m' A A' R)
    (hR : ∀ x i, ¬ Own ap cb x → Old m A x i → R x i → W x i) (hnd : (ids A').Nodup) : Holds ap cb m' A' W P :=
  fun m2 A2 mz h1 h2 h3 => h m2 A2 mz ((hs.weaken hR).trans h1 hnd h2) h2 fun x =>
    (h3 x).imp id fun h => ⟨h.1, fun i hi => h.2 i (hs.old hnd h.1 hi)⟩

theorem const {p : Prop} (h : p) : Holds ap cb m A W (fun _ => p) := fun _ _ _ _ _ _ => h

theorem all {ι : Sort _} {P : ι → Mem → Prop} (h : ∀ i, Holds ap cb m A W (P i)) :
    Holds ap cb m A W (fun m => ∀ i, P i m) := fun m' A' mz h1 h2 h3 i => h i m' A' mz h1 h2 h3

end Holds

/-! ### Bytes in memory -/

/-- The bytes `bs` are stored at offset `qo` of block `q`. -/
def At (m : Mem) (q qo : Nat) (bs : Bytes) : Prop :=
  ∃ blk, m q = some blk ∧ qo + bs.length ≤ blk.length ∧ (blk.drop qo).take bs.length = bs

theorem At.get {m : Mem} {q qo : Nat} {bs blk : Bytes} (h : At m q qo bs) (hm : m q = some blk) :
    qo + bs.length ≤ blk.length ∧ (blk.drop qo).take bs.length = bs := by
  obtain ⟨b, h1, h2⟩ := h; rw [hm] at h1; cases h1; exact h2

theorem At.left {m : Mem} {q qo : Nat} {a b : Bytes} (h : At m q qo (a ++ b)) : At m q qo a := by
  obtain ⟨blk, hm, hl, ht⟩ := h
  rw [List.length_append] at hl ht
  refine ⟨blk, hm, by omega, ?_⟩
  have := congrArg (List.take a.length) ht
  simpa [List.take_take] using this

theorem At.right {m : Mem} {q qo : Nat} {a b : Bytes} (h : At m q qo (a ++ b)) :
    At m q (qo + a.length) b := by
  obtain ⟨blk, hm, hl, ht⟩ := h
  rw [List.length_append] at hl ht
  refine ⟨blk, hm, by omega, ?_⟩
  have := congrArg (List.drop a.length) ht
  rw [List.drop_take, List.drop_drop] at this
  simpa using this

theorem At.fld {m : Mem} {q qo v : Nat} {blk : Block} (h : At m q qo (encodeLE 8 v))
    (hm : m q = some blk) (hv : v < 18446744073709551616) : Fld blk qo v := by
  have := h.get hm
  rw [encodeLE_length] at this
  exact ⟨this.1, this.2, hv⟩

theorem At.fld32 {m : Mem} {q qo v : Nat} {blk : Block} (h : At m q qo (encodeLE 4 v))
    (hm : m q = some blk) (hv : v < 4294967296) : Fld32 blk qo v := by
  have := h.get hm
  rw [encodeLE_length] at this
  exact ⟨this.1, this.2, hv⟩

theorem at_of_fld {m : Mem} {q qo v : Nat} {blk : Block} (hm : m q = some blk) (h : Fld blk qo v) :
    At m q qo (encodeLE 8 v) :=
  ⟨blk, hm, by rw [encodeLE_length]; exact h.1, by rw [encodeLE_length]; exact h.2.1⟩

theorem at_of_fld32 {m : Mem} {q qo v : Nat} {blk : Block} (hm : m q = some blk) (h : Fld32 blk qo v) :
    At m q qo (encodeLE 4 v) :=
  ⟨blk, hm, by rw [encodeLE_length]; exact h.1, by rw [encodeLE_length]; exact h.2.1⟩

theorem at_splice {m : Mem} {q qo : Nat} {blk bs : Bytes} (hl : qo + bs.length ≤ blk.length) :
    At (m.upd q (splice blk qo bs)) q qo bs :=
  ⟨_, by simp [Mem.upd], by rw [splice_length _ _ _ hl]; exact hl, splice_inside _ _ _ hl⟩

/-- Visible bytes that a step does not touch stay. -/
theorem StepW.at {m m' : Mem} {A A' : Arena} {W : Nat → Nat → Prop} {q qo : Nat} {bs : Bytes}
    (hs : StepW ap cb m m' A A' W)
    (h : At m q qo bs) (ho : ¬ Own ap cb q) (hv : ∀ i, qo ≤ i → i < qo + bs.length → Vis A q i)
    (hW : ∀ i, qo ≤ i → i < qo + bs.length → ¬ W q i) : At m' q qo bs := by
  obtain ⟨blk, hm, hl, ht⟩ := h
  obtain ⟨blk', hm', hl', hk⟩ := hs.keep q blk ho hm
  refine ⟨blk', hm', by omega, ?_⟩
  rw [take_drop_congr fun i h1 h2 => hk i (hv i h1 h2) (hW i h1 h2)]
  exact ht

/-- Visible bytes outside the region of later writes stay. -/
theorem Holds.at {m : Mem} {A : Arena} {W : Nat → Nat → Prop} {q qo : Nat} {bs : Bytes}
    (h : At m q qo bs) (ho : ¬ Own ap cb q) (hv : ∀ i, qo ≤ i → i < qo + bs.length → Vis A q i)
    (hW : ∀ i, qo ≤ i → i < qo + bs.length → ¬ W q i) (hne : 0 < bs.length) : Holds ap cb m A W (At · q qo bs) := by
  intro m' A' mz hs _ hz
  rcases hz q with e | ⟨_, e⟩
  · obtain ⟨blk, h1, h2⟩ := hs.at h ho hv hW
    exact ⟨blk, e.trans h1, h2⟩
  · obtain ⟨blk, h1, _⟩ := h
    exact absurd (e qo ⟨⟨blk, h1⟩, hv qo (Nat.le_refl _) (by omega)⟩) (hW qo (Nat.le_refl _) (by omega))

/-! ### The builder state -/

/-- What stays fixed while a model is built: the arena struct `ap`, the parse
    context `cb` with initial contents `c0`, and the blocks `J` that nobody
    writes (JSON tree, literals, BIN chunk), whose contents are those in `mj`.
    External files are relative to `dir`. -/
structure World where
  ap : Nat
  cb : Nat
  J : Nat → Prop
  mj : Mem
  c0 : Block
  /-- `ctx->base_dir`, empty if it is null -/
  dir : Bytes

/-- Strings and keys whose length fits `uint32_t`, at any depth. -/
inductive Small : Value → Prop
  | null : Small .null
  | bool (b : Bool) : Small (.bool b)
  | int (n : Int) : Small (.int n)
  | real (x : Binary64) : Small (.real x)
  | string {s : Bytes} : s.length < 4294967296 → Small (.string s)
  | array {vs : List Value} : (∀ v ∈ vs, Small v) → Small (.array vs)
  | object {es : List (Bytes × Value)} :
      (∀ e ∈ es, e.1.length < 4294967296) → (∀ e ∈ es, Small e.2) → Small (.object es)

theorem Small.elem {vs : List Value} (h : Small (.array vs)) {i : Nat} {v : Value}
    (hv : vs[i]? = some v) : Small v := by
  cases h with | array h => exact h v (List.mem_of_getElem? hv)

theorem Small.entry {es : List (Bytes × Value)} (h : Small (.object es)) {i : Nat}
    {e : Bytes × Value} (hv : es[i]? = some e) : e.1.length < 4294967296 ∧ Small e.2 := by
  cases h with
  | object h h' => exact ⟨h e (List.mem_of_getElem? hv), h' e (List.mem_of_getElem? hv)⟩

theorem Small.str {s : Bytes} (h : Small (.string s)) : s.length < 4294967296 := by
  cases h with | string h => exact h

theorem Small.get? {v u : Value} {key : Bytes} (h : Small v) (hu : FromJson.get? v key = some u) :
    Small u := by
  cases h with
  | object _ h =>
    simp only [FromJson.get?, Option.map_eq_some_iff] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact h e (List.mem_of_find?_eq_some he)
  | _ => simp [FromJson.get?] at hu

namespace World
variable (w : World)

/-- The callbacks follow the script `sc` and are somewhere in it. -/
def Script (sc : Bytes) (m : Mem) : Prop := ∃ os k, m extBlockId = some (extMk os (scriptAt sc k)) ∧ os.length < 4294967296

/-- The callbacks only go forward in their script. -/
def Keeps (m m' : Mem) : Prop := ∀ sc, Script sc m → Script sc m'

/-- The bytes `d` are the answer to a call of `read_file` for `path`, at `m` or
    later: for some `k`, the script gives them for `path` in call `k`. -/
def Served (m : Mem) (path d : Bytes) : Prop := ∀ sc, Script sc m → ∃ k, fileOf (scriptAt sc k) path = some d

theorem Keeps.refl (m : Mem) : Keeps m m := fun _ h => h
theorem Keeps.trans {m m1 m2 : Mem} (h1 : Keeps m m1) (h2 : Keeps m1 m2) : Keeps m m2 := fun s h => h2 s (h1 s h)
theorem Keeps.same {m m' : Mem} (h : m' extBlockId = m extBlockId) : Keeps m m' := fun _ ⟨os, k, h1, h2⟩ => ⟨os, k, h.trans h1, h2⟩
theorem Served.back {m m' : Mem} {p d : Bytes} (h : Served m' p d) (k : Keeps m m') : Served m p d := fun s hs => h s (k s hs)

structure St (m : Mem) (A : Arena) (c : Block) : Prop where
  env : Env w.ap w.cb m A c
  inv : oomErr c → hasErr c
  ctx : CtxTo w.c0 c
  ro : ∀ x, w.J x → m x = w.mj x ∧ (∃ b, w.mj x = some b) ∧ ¬ Own w.ap w.cb x ∧ x ∉ ids A
  /-- The world of the callbacks: files `os` are open. -/
  ext : ∃ os s, m extBlockId = some (extMk os s) ∧ os.length < 4294967296
  scr : Keeps w.mj m
  litJ : w.J 4096
  lit : w.mj 4096 = some Gen.literals

/-- `free_file` is set in the options. -/
def freeSet (w : World) : Prop := ¬ Fld w.c0 96 0

/-- Files that were open stay open, and with `free_file` no others are left. -/
def ExtTo (fre : Prop) (m m' : Mem) : Prop :=
  Keeps m m' ∧ ∀ os s, m extBlockId = some (extMk os s) → os.length < 4294967296 → ∃ os' s', m' extBlockId = some (extMk (os' ++ os) s') ∧ (os' ++ os).length < 4294967296 ∧ (fre → os' = [])

theorem ExtTo.same {fre : Prop} {m m' : Mem} (h : m' extBlockId = m extBlockId) : ExtTo fre m m' :=
  ⟨.same h, fun os s he hl => ⟨[], s, h.trans he, hl, fun _ => rfl⟩⟩

theorem ExtTo.trans {fre : Prop} {m m1 m2 : Mem} (h1 : ExtTo fre m m1) (h2 : ExtTo fre m1 m2) : ExtTo fre m m2 := by
  refine ⟨h1.1.trans h2.1, fun os s he hl => ?_⟩
  obtain ⟨o1, s1, e1, l1, g1⟩ := h1.2 os s he hl
  obtain ⟨o2, s2, e2, l2, g2⟩ := h2.2 _ s1 e1 l1
  exact ⟨o2 ++ o1, s2, by rw [e2, List.append_assoc], by simpa [Nat.add_assoc] using l2, fun h => by rw [g1 h, g2 h]; rfl⟩

/-- One step of the builder, writing old data only inside `R`. -/
structure To (m : Mem) (A : Arena) (c : Block) (m' : Mem) (A' : Arena) (c' : Block)
    (R : Nat → Nat → Prop) : Prop where
  st : w.St m' A' c'
  step : StepW w.ap w.cb m m' A A' R
  ctx : CtxTo c c'
  ext : ExtTo w.freeSet m m'

variable {w}

theorem St.nextX {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop} (S : w.St m A c)
    (E : Env w.ap w.cb m' A' c') (hc : CtxTo c c') (hi : oomErr c' → hasErr c')
    (h : StepW w.ap w.cb m m' A A' R) (hX : ExtTo w.freeSet m m') (hR : ∀ x i, w.J x → ¬ R x i) : w.To m A c m' A' c' R := by
  refine ⟨⟨E, hi, S.ctx.trans hc, fun x hx => ?_, ?_, S.scr.trans hX.1, S.litJ, S.lit⟩, h, hc, hX⟩
  rotate_left
  · obtain ⟨os, s, e, l⟩ := S.ext
    obtain ⟨os', s', e', l', _⟩ := hX.2 os s e l
    exact ⟨_, _, e', l'⟩
  obtain ⟨h1, ⟨b, h2⟩, h3, h4⟩ := S.ro x hx
  have hm : m x = some b := h1.trans h2
  refine ⟨by rw [h.same h3 h4 (fun i => hR x i hx) hm, h2], ⟨b, h2⟩, h3, fun hin => ?_⟩
  rcases h.fresh x hin with h' | h'
  · exact h4 h'
  · rw [hm] at h'; cases h'

theorem St.next {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop} (S : w.St m A c)
    (E : Env w.ap w.cb m' A' c') (hc : CtxTo c c') (hi : oomErr c' → hasErr c')
    (h : StepTo w.ap w.cb m m' A A' R) (hR : ∀ x i, w.J x → ¬ R x i) : w.To m A c m' A' c' R :=
  S.nextX E hc hi h.toStepW (.same h.ext) hR

theorem St.refl {m : Mem} {A : Arena} {c : Block} (S : w.St m A c) (R : Nat → Nat → Prop) :
    w.To m A c m A c R := ⟨S, StepW.refl _ _ _ _ _, CtxTo.refl _, .same rfl⟩

theorem To.trans {m m1 m2 : Mem} {A A1 A2 : Arena} {c c1 c2 : Block} {R R2 : Nat → Nat → Prop}
    (h1 : w.To m A c m1 A1 c1 R) (h2 : w.To m1 A1 c1 m2 A2 c2 R2)
    (hR : ∀ x i, ¬ Own w.ap w.cb x → Old m A x i → R2 x i → R x i) : w.To m A c m2 A2 c2 R :=
  ⟨h2.st, h1.step.trans' h2.step hR h1.st.env.nodup h2.st.env.own, h1.ctx.trans h2.ctx, h1.ext.trans h2.ext⟩

theorem To.mono {m m' : Mem} {A A' : Arena} {c c' : Block} {R R' : Nat → Nat → Prop}
    (h : w.To m A c m' A' c' R) (hR : ∀ x i, ¬ Own w.ap w.cb x → Old m A x i → R x i → R' x i) :
    w.To m A c m' A' c' R' := ⟨h.st, h.step.weaken hR, h.ctx, h.ext⟩

theorem To.err {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop}
    (h : w.To m A c m' A' c' R) (he : ¬ hasErr c') : ¬ hasErr c := fun h' => he (h.ctx.err h')

theorem St.lits {m : Mem} {A : Arena} {c : Block} (S : w.St m A c) : m 4096 = some Gen.literals :=
  (S.ro _ S.litJ).1.trans S.lit

/-- `n` writable bytes at offset `qo` of block `q`. -/
structure Out (w : World) (m : Mem) (A : Arena) (q qo n : Nat) : Prop where
  ex : ∃ blk, OutAt w.ap w.cb m A q qo n blk
  notJ : ¬ w.J q

theorem Out.sub {m : Mem} {A : Arena} {q qo n qo' n' : Nat} (h : w.Out m A q qo n) (h1 : qo ≤ qo')
    (h2 : qo' + n' ≤ qo + n) : w.Out m A q qo' n' :=
  ⟨by obtain ⟨b, hb⟩ := h.ex; exact ⟨b, hb.sub h1 h2⟩, h.notJ⟩

theorem Out.next {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop} {q qo n : Nat}
    (h : w.Out m A q qo n) (hs : w.To m A c m' A' c' R) : w.Out m' A' q qo n := by
  obtain ⟨b, hb⟩ := h.ex
  obtain ⟨b', hb', _⟩ := hb.step hs.step hs.st.env.nodup
  exact ⟨⟨b', hb'⟩, h.notJ⟩

theorem Out.old {m : Mem} {A : Arena} {q qo n i : Nat} (h : w.Out m A q qo n) (h1 : qo ≤ i)
    (h2 : i < qo + n) : Old m A q i := by
  obtain ⟨b, hb⟩ := h.ex; exact ⟨⟨b, hb.mem⟩, hb.vis i h1 h2⟩

theorem Out.regJ {m : Mem} {A : Arena} {q qo n : Nat} (h : w.Out m A q qo n) :
    ∀ x i, w.J x → ¬ Reg q qo n x i := fun x i hx hr => h.notJ (hr.1 ▸ hx)

theorem Out.own {m : Mem} {A : Arena} {q qo n : Nat} (h : w.Out m A q qo n) :
    ¬ Own w.ap w.cb q := by obtain ⟨b, hb⟩ := h.ex; exact hb.own

/-! ### JSON values -/

/-- `p` is a `const tg3json_value *` for `ov` in the read-only blocks. -/
structure JV (w : World) (p : Val) (ov : Option Value) : Prop where
  val : OptValIn w.J w.mj p ov
  fits : ∀ v, ov = some v → TreeFits v
  small : ∀ v, ov = some v → Small v

theorem JV.at {m : Mem} {A : Arena} {c : Block} {p : Val} {ov : Option Value} (h : w.JV p ov)
    (S : w.St m A c) : OptValIn w.J m p ov := by
  cases ov with
  | none => exact h.val
  | some v =>
    obtain ⟨b, o, ids, h1, h2, h3, h4⟩ := h.val
    exact ⟨b, o, ids, h1, h2.congr (S.ro b h3).1 (fun x hx => (S.ro x (h4 x hx)).1), h3, h4⟩

theorem JV.of {m : Mem} {A : Arena} {c : Block} {p : Val} {ov : Option Value} (S : w.St m A c)
    (h : OptValIn w.J m p ov) (hf : ∀ v, ov = some v → TreeFits v)
    (hs : ∀ v, ov = some v → Small v) : w.JV p ov := by
  refine ⟨?_, hf, hs⟩
  cases ov with
  | none => exact h
  | some v =>
    obtain ⟨b, o, ids, h1, h2, h3, h4⟩ := h
    exact ⟨b, o, ids, h1, h2.congr (S.ro b h3).1.symm (fun x hx => (S.ro x (h4 x hx)).1.symm), h3, h4⟩

theorem optValIn_imp {F G : Nat → Prop} {m : Mem} {p : Val} {ov : Option Value}
    (h : OptValIn F m p ov) (hFG : ∀ x, F x → G x) : OptValIn G m p ov := by
  cases ov with
  | none => exact h
  | some v =>
    obtain ⟨b, o, ids, h1, h2, h3, h4⟩ := h
    exact ⟨b, o, ids, h1, h2, hFG _ h3, fun x hx => hFG _ (h4 x hx)⟩

theorem St.foreign {m : Mem} {A : Arena} {c : Block} (S : w.St m A c) {q x : Nat} (hq : ¬ w.J q)
    (hx : w.J x) : Foreign w.ap w.cb q A x :=
  ⟨(S.ro x hx).2.2.1, (S.ro x hx).2.2.2, fun e => hq (e ▸ hx)⟩

/-- A key string in the read-only blocks. -/
structure Key (w : World) (k : Val) (key : Bytes) : Prop where
  at' : KeyAt w.mj k key
  inJ : ∀ b o, k = .ptr b o → w.J b
  ne : key ≠ []
  len : key.length < 18446744073709551616

theorem Key.at {m : Mem} {A : Arena} {c : Block} {k : Val} {key : Bytes} (h : w.Key k key)
    (S : w.St m A c) : KeyAt m k key := by
  obtain ⟨b, o, blk, rfl, h2, h3⟩ := h.at'
  exact ⟨b, o, blk, rfl, (S.ro b (h.inJ _ _ rfl)).1.trans h2, h3⟩

/-! ### Results of parsers -/

/-- Later writes that leave the `n` output bytes alone. -/
def Rest (m : Mem) (A : Arena) (q qo n : Nat) (x i : Nat) : Prop := Old m A x i ∧ ¬ Reg q qo n x i

/-- Result `m'` of a parser that fills `n` bytes at `(q, qo)`: they hold some `x`
    in the representation `C`, and `x` is what the specification says unless an
    error is recorded in the context. -/
def Res (w : World) {α : Type} (m : Mem) (A : Arena) (c : Block) (m' : Mem) (q qo n : Nat)
    (C : Nat → Nat → α → Mem → Prop) (spec : Option α) : Prop :=
  ∃ A' c' x, w.To m A c m' A' c' (Reg q qo n) ∧
    Holds w.ap w.cb m' A' (Rest m A q qo n) (C q qo x) ∧ (¬ hasErr c' → spec = some x)

/-- `Res` with a relation instead of a function as the specification. -/
def ResP (w : World) {α : Type} (m : Mem) (A : Arena) (c : Block) (m' : Mem) (q qo n : Nat)
    (C : Nat → Nat → α → Mem → Prop) (P : α → Prop) : Prop :=
  ∃ A' c' x, w.To m A c m' A' c' (Reg q qo n) ∧
    Holds w.ap w.cb m' A' (Rest m A q qo n) (C q qo x) ∧ (¬ hasErr c' → P x)

/-- `C`, and all `n` bytes are readable. -/
def Full {α : Type} (n : Nat) (C : Nat → Nat → α → Mem → Prop) (b o : Nat) (x : α) (m : Mem) : Prop :=
  C b o x m ∧ ∃ blk, m b = some blk ∧ o + n ≤ blk.length

theorem Out.room {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo n : Nat} {R : Nat → Nat → Prop} (O : w.Out m A q qo n)
    (T : w.To m A c m' A' c' R) (hn : 0 < n) :
    Holds w.ap w.cb m' A' (Rest m A q qo n) (fun m => ∃ blk, m q = some blk ∧ qo + n ≤ blk.length) := by
  obtain ⟨b, hb⟩ := (O.next T).ex
  have hold : Old m' A' q qo := ⟨⟨b, hb.mem⟩, hb.vis qo (Nat.le_refl _) (by omega)⟩
  intro m2 A2 mz h1 h2 h3
  obtain ⟨b2, g1, g2, _⟩ := h1.keep q b hb.own hb.mem
  rcases h3 q with e | ⟨_, e⟩
  · exact ⟨b2, e.trans g1, by rw [g2]; exact hb.len⟩
  · exact absurd (e qo hold).2 (by simp [Reg]; omega)

theorem ResP.full {α : Type} {m m' : Mem} {A : Arena} {c : Block} {q qo n : Nat} {C : Nat → Nat → α → Mem → Prop} {P : α → Prop}
    (O : w.Out m A q qo n) (hn : 0 < n) (h : w.ResP m A c m' q qo n C P) : w.ResP m A c m' q qo n (Full n C) P := by
  obtain ⟨A', c', x, T, H, hs⟩ := h
  exact ⟨A', c', x, T, H.and (O.room T hn), hs⟩

end World
end GlTF.C.Proofs
