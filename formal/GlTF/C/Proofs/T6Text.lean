/-
  T6: from JSON text to a validated model. `tg3__parse_text` (213) composes the
  JSON parser (T4), the model builder (T5) and the validator (T2) around the
  set-up steps of `T6Raw`.
-/
import GlTF.C.Proofs.T6Raw
import GlTF.C.Proofs.T6Small

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q qo d n k v : Nat} {lc : Locals} {args : List Expr}

local macro "exacts" "[" ts:term,* "]" : tactic => do
  let ts := ts.getElems
  `(tactic| ($[exact $ts];*))

/-! ### Frames -/

theorem At.same {x o : Nat} {bs : Bytes} (h : At m x o bs) (e : m' x = m x) : At m' x o bs := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, e.trans h1, h2⟩
theorem Room.same {x l : Nat} (h : Room m x l) (e : m' x = m x) : Room m' x l := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, e.trans h1, h2⟩
theorem World.Zs.same {x o l : Nat} (h : World.Zs x o l m) (e : m' x = m x) : World.Zs x o l m' := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, e.trans h1, h2⟩
theorem At.ex {x o : Nat} {bs : Bytes} (h : At m x o bs) : ∃ b, m x = some b := by obtain ⟨b, h1, _⟩ := h; exact ⟨b, h1⟩
theorem Room.ex {x l : Nat} (h : Room m x l) : ∃ b, m x = some b := by obtain ⟨b, h1, _⟩ := h; exact ⟨b, h1⟩

/-- Of the blocks that exist in `m`, only those in `S` may differ in `m'`, and
    in block `q` only the bytes `[qo, qo + 536)` of the output model. -/
structure Fr (S : List Nat) (q qo : Nat) (m m' : Mem) : Prop where
  keep : ∀ x b, m x = some b → x ∉ S → x ≠ q → m' x = some b
  model : ∃ b b' : Block, m q = some b ∧ m' q = some b' ∧ b'.length = b.length ∧ ∀ i, i < qo ∨ qo + 536 ≤ i → b'[i]? = b[i]?

variable {S : List Nat}

theorem Fr.trans (h1 : Fr S q qo m m1) (h2 : Fr S q qo m1 m2) : Fr S q qo m m2 := by
  obtain ⟨k1, b, b1, e1, e2, l1, s1⟩ := h1
  obtain ⟨k2, b1', b2, e3, e4, l2, s2⟩ := h2
  rw [e2] at e3; cases e3
  exact ⟨fun x b hx hS hq => k2 x b (k1 x b hx hS hq) hS hq, b, b2, e1, e4, l2.trans l1, fun i hi => (s2 i hi).trans (s1 i hi)⟩

theorem Fr.of (h : ∀ x b, m x = some b → x ∉ S → m' x = some b) (hq : Room m q n) (hS : q ∉ S) : Fr S q qo m m' := by
  obtain ⟨b, hb⟩ := hq.ex
  exact ⟨fun x b hx h1 _ => h x b hx h1, b, b, hb, h q b hb hS, rfl, fun _ _ => rfl⟩

theorem Fr.wr {d n : Nat} (h : Wr q d n m m') (h1 : qo ≤ d) (h2 : d + n ≤ qo + 536) : Fr S q qo m m' := by
  obtain ⟨a, b, b', e1, e2, l, s⟩ := h
  exact ⟨fun x b hx _ hq => (a x hq).trans hx, b, b', e1, e2, l, fun i hi => s i (by omega)⟩

theorem Fr.eq (h : Fr S q qo m m') {x : Nat} (hx : ∃ b, m x = some b) (hS : x ∉ S) (hq : x ≠ q) : m' x = m x := by
  obtain ⟨b, hb⟩ := hx; rw [hb]; exact h.keep x b hb hS hq

/-- An arena survives the disappearance of blocks that are not its own. -/
theorem ArenaAt.same {ap : Nat} {A : Arena} (h : ArenaAt m ap A) (hk : ∀ x, x = ap ∨ x ∈ ids A ∨ x = allocMetaBlockId → m' x = m x)
    (hn : ∀ x, m x = none → m' x = none) : ArenaAt m' ap A := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := h
  exact ⟨ab, (hk _ (Or.inl rfl)).trans hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch.frame_ids fun b hb => hk _ (Or.inr (Or.inl (List.mem_map_of_mem hb))),
    hnd, hids, by rw [meta_of_eq (hk _ (Or.inr (Or.inr rfl)))]; exact hal, fun k h1 h2 => hn k (hfr k h1 h2), hnx, htot, hle⟩

/-! ### Options -/

def POpts.vo (P : POpts) : Validate.Options :=
  { validateIndices := decide (P.indices ≠ 0), validateRanges := decide (P.ranges ≠ 0),
    strictness := if P.strict = 1 then .strict else .permissive }

/-- `TG3_REQUIRE_ASSET` -/
def POpts.reqAsset (P : POpts) : Bool := decide (P.req % 2 = 1)

/-- The `options` argument: null for the defaults, or a readable struct away
    from the blocks `S` that the parse writes. -/
def OptArg (m : Mem) (S : List Nat) (opv : Val) (P : POpts) : Prop :=
  (opv = .null ∧ P = .default) ∨ ∃ ob oo bs, opv = .ptr ob oo ∧ ob < 4294967296 ∧ At m ob oo bs ∧ OptB bs P ∧ ob ∉ S

theorem opts_step {wb : Nat} {opv : Val} {P : POpts} (h : OptArg m S opv P) (hw : Room m wb (0 + 232)) (h12 : lc 12 = some opv)
    (h2 : lc 2 = some (.ptr wb 0)) :
    ∃ l' m' ob oo bs, ExS Gen.prog ⟨lc, m, false⟩ (.ite (.un .lnot IntTy.i32 (.var 12))
        (.seq (.call none 208 [.field (.var 2) 0]) (.set 12 (.field (.var 2) 0))) .skip) .normal ⟨l', m', false⟩ ∧
      (∀ i, i ≠ 12 → l' i = lc i) ∧ l' 12 = some (.ptr ob oo) ∧ (m' = m ∨ Wr wb 0 232 m m') ∧ At m' ob oo bs ∧ OptB bs P ∧
      (ob ∉ S ∨ ob = wb ∧ oo = 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨ob, oo, bs, rfl, _, h1, h3, h4⟩
  · have e : ∀ m, Room m wb (0 + 232) → EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 0) (.ptr wb (0 + 0)) := fun m h => raw_field (EvE.var h2) (h.le (by omega))
    obtain ⟨m', bs, x, w, a, o⟩ := options_init_raw (qo := 0 + 0) hw (EvArgs.cons (e m hw) EvArgs.nil)
    exact ⟨_, m', wb, 0, bs, ExS.ite (bc := true) (evLnotNull (EvE.var h12)) (truthy_boolVal true) (ExS.seq x (ExS.set (e m' (w.has hw)))),
      fun i hi => by simp [Locals.upd, hi], by simp [Locals.upd], Or.inr w, a, o, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨lc, m, ob, oo, bs, ExS.ite (bc := false) (evLnotPtr (EvE.var h12)) (truthy_boolVal false) ExS.skip, fun _ _ => rfl, h12,
      Or.inl rfl, h1, h3, Or.inl h4⟩

/-! ### The parsed document -/

/-- The type tag of a stored value is `TG3JSON_OBJECT` (6) only for objects. -/
theorem ValAt.tag {b o : Nat} {x : Value} {ids : List Nat} (h : ValAt m b o x ids) : ∃ t, At m b o (encodeLE 4 t) ∧ t < 4294967296 ∧ (t = 6 → ∃ es, x = .object es) := by
  cases h with
  | null h1 _ _ h | bool h1 _ _ h _ | int h1 _ _ h _ | real h1 _ _ h _ | string h1 _ _ h _ _ _ _ _ | array_nil h1 _ _ h _ _ | array_cons h1 _ _ h _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, at_of_fld32 h1 h, h.2.2, fun h => by omega⟩
  | object_nil h1 _ _ h | object_cons h1 _ _ h => exact ⟨6, at_of_fld32 h1 h, h.2.2, fun _ => ⟨_, rfl⟩⟩

theorem ValAt.root {b o : Nat} {x : Value} {ids : List Nat} (h : ValAt m b o x ids) : b ≠ allocMetaBlockId ∧ ∃ blk, m b = some blk := by
  cases h <;> exact ⟨by assumption, _, by assumption⟩

/-- The error position after a document parse, as a value to load. -/
theorem errSlot_ev {pb wb eo : Nat} (h : ErrSlot m m' pb (.ptr wb eo)) :
    ∃ v, (v = .null ∨ ∃ o, v = .ptr pb o) ∧ ∀ {lc e}, EvE Gen.prog ⟨lc, m', false⟩ e (.ptr wb eo) → EvE Gen.prog ⟨lc, m', false⟩ (.load .ptr e) v := by
  rcases h with h | ⟨eb, eo', blk, blk', w, h, _, h2, _, _, _, hf, hw⟩
  · cases h
  · cases h
    rcases hw with rfl | ⟨o, rfl, h3, h4⟩
    · exact ⟨.null, Or.inl rfl, fun he => evLoadFldPtr (x := none) he h2 hf (by simp)⟩
    · exact ⟨.ptr pb o, Or.inr ⟨o, rfl⟩, fun he => evLoadFldPtr' he h2 hf (by omega) h4⟩

/-- Bytes before the error position slot stay. -/
theorem errSlot_at {pb wb eo o : Nat} {bs : Bytes} (h : ErrSlot m m' pb (.ptr wb eo)) (ha : At m wb o bs) (hl : o + bs.length ≤ eo) : At m' wb o bs := by
  rcases h with h | ⟨eb, eo', blk, blk', w, h, h1, h2, h3, h4, h5, _⟩
  · cases h
  · cases h
    obtain ⟨b, g1, g2, g3⟩ := ha
    rw [h1] at g1; cases g1
    refine ⟨blk', h2, by omega, ?_⟩
    rw [take_drop_congr (l := blk) fun i a1 a2 => ?_]
    · exact g3
    · have := congrArg (·[i]?) h5
      simpa [List.getElem?_take, show i < eo by omega] using this

/-! ### `tg3__parse_text` -/

/-- The `n` bytes at offset `o` of the input `inp`, which is in block `ib`, as
    a BIN chunk. The model points at them if `borrow_input_buffers` is set. -/
def chunkAt (ib : Nat) (inp : Bytes) (borrow o n : Nat) : Chunk :=
  { bytes := (inp.drop o).take n, loan := if borrow = 0 then none else some (ib, o) }

/-- The binary chunk arguments `is_binary`, `bin_data` and `bin_size`. The
    chunk lies in the input block `ib`. -/
def BinArg (ib : Nat) (inp : Bytes) (borrow : Nat) (bin : Bin) (isb : Nat) (bdv : Val) (bsz : Nat) : Prop :=
  isb < 4294967296 ∧ bsz < 18446744073709551616 ∧
  ((bin = none ∧ isb = 0 ∧ bdv = .null) ∨ (bin = some none ∧ isb = 1 ∧ bdv = .null) ∨
   ∃ bo, bin = some (some (chunkAt ib inp borrow bo bsz)) ∧ isb = 1 ∧ bdv = .ptr ib bo ∧ bo + bsz ≤ inp.length)

/-- Null, or `n` readable bytes in a block that the parse does not write. -/
def RoArg (m : Mem) (S : List Nat) (v : Val) (n : Nat) : Prop :=
  v = .null ∨ ∃ b o blk, v = .ptr b o ∧ b ∉ S ∧ o < 4294967296 ∧ m b = some blk ∧ o + n ≤ blk.length

theorem RoArg.move {v : Val} (h : RoArg m S v n) (k : ∀ b o, v = .ptr b o → m' b = m b) : RoArg m' S v n := by
  rcases h with h | ⟨b, o, blk, rfl, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, o, blk, rfl, h1, h2, (k b o rfl).trans h3, h4⟩

/-- `dir` is the string that `v` points at, `n` bytes; null is the empty string. -/
def DirArg (m : Mem) (v : Val) (n : Nat) (dir : Bytes) : Prop :=
  v = .null ∧ dir = [] ∨ ∃ b o blk, v = .ptr b o ∧ m b = some blk ∧ dir = (blk.drop o).take n

theorem DirArg.move {v : Val} {n : Nat} {dir : Bytes} (h : DirArg m v n dir) (k : ∀ b o, v = .ptr b o → m' b = m b) : DirArg m' v n dir :=
  h.imp id fun ⟨b, o, blk, e, h1, h2⟩ => ⟨b, o, blk, e, (k b o e).trans h1, h2⟩

/-- What the caller of the core provides: the scratch objects `ctx`, `doc` and
    `work`, the output model, the input block and the options, in different
    blocks. The input may hold any bytes. -/
structure Env6 (m : Mem) (cb db wb q qo ib : Nat) (inp : Bytes) (opv : Val) (P : POpts) (bv : Val) (bl : Nat) (dir sc : Bytes) : Prop where
  inv : AllocInv m
  lit : m 4096 = some Gen.literals
  ctx : Room m cb 4416
  doc : Room m db 24
  work : Room m wb 312
  model : Room m q (qo + 536)
  input : m ib = some inp
  len : inp.length < 4294967296
  opts : OptArg m [cb, db, wb, q, allocMetaBlockId, extBlockId] opv P
  budget : P.budget < 4294967296
  /-- the state of the callbacks: any open files, and the script `sc` -/
  ext : ∃ os, m extBlockId = some (extMk os sc) ∧ os.length < 4294967296
  /-- the base directory with its length -/
  base : RoArg m [cb, db, wb, q, allocMetaBlockId, extBlockId] bv bl
  baseLen : bl < 4294967296
  /-- which is the directory `dir` -/
  dirEq : DirArg m bv bl dir
  /-- the table of stream callbacks: null, or 128 readable bytes -/
  stream : P.stream = 0 ∨ ∃ b o, P.stream = ptrPack (.ptr b o) ∧ RoArg m [cb, db, wb, q, allocMetaBlockId, extBlockId] (.ptr b o) 128
  nodup : [cb, db, wb, q, ib, 4096, allocMetaBlockId, extBlockId].Nodup

/-- `mo` is the model of `doc` by the specification, for some answers of
    `read_file` about the external buffers. Without `read_file` there are none.
    Otherwise the file of a buffer with the URI `u` is the answer to a call for
    the path of `u` in the base directory `dir`: for some `k`, it is what the
    callbacks' script `sc` gives for that path in call `k`. -/
def ParsesP (P : POpts) (dir sc : Bytes) (bin : Bin) (doc : Value) (mo : Model) : Prop :=
  ∃ files : Files, (P.read = 0 → files = fun _ _ => none) ∧ (∀ i u d, files i u = some d → ∃ k, fileOf (scriptAt sc k) (joinPath dir u) = some d) ∧ fromJson bin files P.reqAsset doc = some mo

/-- The text `src` is a JSON document that has a model by the specification,
    the model passes validation, and the output struct holds it, in the memory
    of the arena that the struct owns. This includes the bytes of the buffers
    (`BufferC`), except those that `borrow_input_buffers` leaves in the input:
    for them the struct holds the address. -/
def Parsed (m' : Mem) (q qo : Nat) (src : Bytes) (P : POpts) (dir sc : Bytes) (bin : Bin) : Prop :=
  ∃ doc mo ap A mblk, parseDocument P.f32 src = some doc ∧ ParsesP P dir sc bin doc mo ∧
    Validate.validate P.vo mo = .ok ∧ ArenaAt m' ap A ∧ At m' q qo (encodeLE 8 (ptrPack (.ptr ap 0))) ∧
    World.ModelC q qo mo m' ∧ Nonempty (ModelLayout m' q qo mblk mo)

/-- `m2` is `m'` except for blocks other than the model that existed in `m0`
    already, before the parse: those may have been overwritten or released. -/
def Loses (m0 : Mem) (q : Nat) (m' m2 : Mem) : Prop :=
  ∀ x, m2 x = m' x ∨ (x ≠ q ∧ x ≠ allocMetaBlockId ∧ x ≠ 4096 ∧ (∃ b, m0 x = some b) ∧ (m' x = none → m2 x = none))

/-- `Q` is true at `m'` and stays true whatever becomes of the caller's blocks
    (input text, options, scratch objects, file contents). -/
def Kept (m0 : Mem) (q : Nat) (Q : Mem → Prop) (m' : Mem) : Prop := ∀ m2, Loses m0 q m' m2 → Q m2

theorem Kept.now {Q : Mem → Prop} (h : Kept m q Q m') : Q m' := h m' fun _ => Or.inl rfl
theorem Kept.imp {Q Q' : Mem → Prop} (h : Kept m q Q m') (hQ : ∀ m, Q m → Q' m) : Kept m q Q' m' := fun m2 l => hQ _ (h m2 l)
theorem Kept.of {Q : Mem → Prop} (h : Kept m1 q Q m') (hk : ∀ x b, m x = some b → ∃ b, m1 x = some b) : Kept m q Q m' :=
  fun m2 l => h m2 fun x => (l x).imp id fun ⟨a, b, c, ⟨d, e⟩, f⟩ => ⟨a, b, c, hk x d e, f⟩

theorem Wr.live {d n : Nat} (h : Wr q d n m m') : ∀ x b, m x = some b → ∃ b, m' x = some b := fun x b hb => by
  by_cases hx : x = q
  · obtain ⟨_, _, b', _, e, _⟩ := h; exact ⟨b', hx ▸ e⟩
  · exact ⟨b, (h.other x hx).trans hb⟩

/-- What a parse with return code `r` leaves behind. Whatever the code, only
    the scratch objects and the output model have changed among the blocks of
    the caller, and the allocator is consistent. Code 0 (`TG3_OK`) means `Parsed`. -/
def TextPost (m m' : Mem) (cb db wb q qo : Nat) (src : Bytes) (P : POpts) (dir sc : Bytes) (bin : Bin) (r : Nat) : Prop :=
  r < 4294967296 ∧ AllocInv m' ∧ Fr [cb, db, wb, allocMetaBlockId, extBlockId] q qo m m' ∧
  (r = 0 → Kept m q (fun m' => Parsed m' q qo src P dir sc bin) m') ∧ World.ExtTo (P.free ≠ 0) m m'

theorem World.ModelInit.arena {av : Nat} (h : World.ModelInit 0 q qo m) (w : Wr q (qo + 0) 8 m m') (a : At m' q (qo + 0) (encodeLE 8 av)) :
    World.ModelInit av q qo m' :=
  ⟨a, h.2.1.wr w (by omega), w.at h.2.2.1 (by simp), h.2.2.2.wr w (by omega)⟩

theorem World.ModelInit.same {av : Nat} (h : World.ModelInit av q qo m) (e : m' q = m q) : World.ModelInit av q qo m' :=
  ⟨h.1.same e, h.2.1.same e, h.2.2.1.same e, h.2.2.2.same e⟩

/-- The world of the model builder after a successful JSON parse. -/
def world6 (ap cb db ib : Nat) (ids : List Nat) (R : Nat → Prop) (mj : Mem) (c0 : Block) (dir : Bytes) : World :=
  ⟨ap, cb, fun x => x = 4096 ∨ x = ib ∨ x = db ∨ x ∈ ids ∨ R x, mj, c0, dir⟩

theorem text_ok {cb db wb ib jo jl isb bsz bl i : Nat} {inp dir sc : Bytes} {opv ev bdv bv wv : Val} {P : POpts} {bin : Bin}
    (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (hM : World.ModelInit 0 q qo m) (hj : jo + jl ≤ inp.length) (B : BinArg ib inp P.borrow bin isb bdv bsz) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl,
      .int IntTy.i32 isb, bdv, .int IntTy.u64 bsz, bv, .int IntTy.u32 bl, opv, wv]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 213 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ ∧
      TextPost m m' cb db wb q qo (valueSlice inp jo (jo + jl)) P dir sc bin r := by
  obtain ⟨hI, hlit, hRc, hRd, hRw, hRq, hinp, hil, hopt, hbud, hext, hbase, hbll, hdir, hstr, hnd⟩ := E
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, v1⟩, ⟨n7, n8, n9, n10, n11, v2⟩, ⟨n12, n13, n14, n15, v3⟩, ⟨n16, n17, n18, v4⟩, ⟨n19, n20, v5⟩, ⟨n21, v6⟩, v7⟩ := hnd
  suffices X : World.Wp (fun o s => ∃ r, o = .ret (some (.int IntTy.u32 r)) ∧ TextPost m s.mem cb db wb q qo (valueSlice inp jo (jo + jl)) P dir sc bin r)
      (frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl,
        .int IntTy.i32 isb, bdv, .int IntTy.u64 bsz, bv, .int IntTy.u32 bl, opv, wv]) m Gen.tg3__parse_text.body by
    obtain ⟨o, s', hx, r, rfl, h⟩ := X
    exact ⟨r, s'.mem, ExS.call_dst (fn := Gen.tg3__parse_text) ha rfl rfl hx, h⟩
  clear ha
  have hSq : q ∉ [cb, db, wb, allocMetaBlockId, extBlockId] := by simp; exact ⟨Ne.symm n3, Ne.symm n8, Ne.symm n12, n18, v4⟩
  have L : ∀ {x : Nat}, x = 4096 ∨ x = ib → x ∉ [cb, db, wb, allocMetaBlockId, extBlockId] ∧ x ≠ q := by
    rintro x (rfl | rfl)
    · simp; exact ⟨⟨Ne.symm n5, Ne.symm n10, Ne.symm n14, n21, v6⟩, Ne.symm n17⟩
    · simp; exact ⟨⟨Ne.symm n4, Ne.symm n9, Ne.symm n13, n20, v5⟩, Ne.symm n16⟩
  -- options
  obtain ⟨l1, ma, ob, oo, bs, x1, hl1, l12, wa, oa, hB, hob⟩ := opts_step (wb := wb) (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl, .int IntTy.i32 isb, bdv, .int IntTy.u64 bsz, bv, .int IntTy.u32 bl, opv, wv])
    hopt (hRw.le (by omega)) rfl rfl
  refine World.Goal.seq x1 ?_
  have a0 : l1 0 = some (.ptr cb 0) := hl1 0 (by omega)
  have a1 : l1 1 = some (.ptr db 0) := hl1 1 (by omega)
  have a2 : l1 2 = some (.ptr wb 0) := hl1 2 (by omega)
  have a3 : l1 3 = some (.ptr q qo) := hl1 3 (by omega)
  have a4 : l1 4 = some ev := hl1 4 (by omega)
  have a5 : l1 5 = some (.ptr ib jo) := hl1 5 (by omega)
  have a6 : l1 6 = some (.int IntTy.u64 jl) := hl1 6 (by omega)
  have a7 : l1 7 = some (.int IntTy.i32 isb) := hl1 7 (by omega)
  have a8 : l1 8 = some bdv := hl1 8 (by omega)
  have a9 : l1 9 = some (.int IntTy.u64 bsz) := hl1 9 (by omega)
  have a10 : l1 10 = some bv := hl1 10 (by omega)
  have a11 : l1 11 = some (.int IntTy.u32 bl) := hl1 11 (by omega)
  have a13 : l1 13 = some wv := hl1 13 (by omega)
  clear hl1 x1
  generalize hlA : l1 = lA at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 l12 ⊢
  clear hlA l1
  have hbl := hB.len
  have ka : ∀ x, x ≠ wb → ma x = m x := fun x hx => by rcases wa with rfl | w; exacts [rfl, w.other x hx]
  have hIa : AllocInv ma := by rcases wa with rfl | w; exacts [hI, w.inv n15 hI]
  have hRwa : Room ma wb 312 := by rcases wa with rfl | w; exacts [hRw, w.has hRw]
  have Fa : Fr [cb, db, wb, allocMetaBlockId, extBlockId] q qo m ma := Fr.of (fun x b hx h => (ka x (by simp at h; exact h.2.2.1)).trans hx) hRq hSq
  have obN : ob ≠ cb ∧ ob ≠ db ∧ ob ≠ q ∧ ob ≠ allocMetaBlockId := by
    rcases hob with h | ⟨rfl, _⟩
    · simp at h; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact ⟨Ne.symm n2, Ne.symm n7, n12, n15⟩
  have obW : ob ≠ wb ∨ oo = 0 := by
    rcases hob with h | ⟨_, h⟩
    · simp at h; exact Or.inl h.2.2.1
    · exact Or.inr h
  have hoo : Room ma ob (oo + 232) := by obtain ⟨b, h1, h2, _⟩ := oa; exact ⟨b, h1, by omega⟩
  -- arena
  obtain ⟨wbs, hwl, hwa⟩ := (hRwa.le (show 232 + 32 ≤ 312 by omega)).at
  have ew : ∀ {l : Locals} {mm : Mem} {k}, l 2 = some (.ptr wb 0) → Room mm wb 312 → k ≤ 312 → EvE Gen.prog ⟨l, mm, false⟩ (.field (.var 2) k) (.ptr wb k) :=
    fun {l mm k} h1 h2 h3 => by have := raw_field (a := k) (EvE.var h1) (h2.le (by omega)); rwa [Nat.zero_add] at this
  obtain ⟨av, mb, x2, h2⟩ := arena_create_raw (lc := lA) (i := 14) (args := [.field (.var 12) 8, .field (.var 2) 232]) hIa (oa.sub8 hB.budget)
    (by have := oa.sub8 hB.maxSingle; rwa [show oo + 16 = oo + 8 + 8 by omega] at this) (by have := oa.sub4 hB.blockSize; rwa [show oo + 24 = oo + 8 + 16 by omega] at this)
    hB.budget.2.2 hB.maxSingle.2.2 hB.blockSize.2.2 hwa hwl obN.2.2.2 n15
    (EvArgs.cons (raw_field (EvE.var l12) (hoo.le (by omega))) (EvArgs.cons (ew a2 hRwa (by omega)) EvArgs.nil))
  refine World.Goal.seq x2 ?_
  rcases h2 with ⟨rfl, rfl⟩ | ⟨ap, na, ra, rfl, hap, hapm, hnone, hA, kb⟩
  · refine World.Goal.guard (evLnotNull (EvE.var (i := 14) rfl)) (truthy_boolVal true) (fun _ => ?_) fun h => by cases h
    exact ⟨_, _, ExS.seq (ExS.sink (EvArgs.cons (EvE.var (i := 4) a4) (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
      (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.un (EvE.const _) rfl) rfl) EvArgs.nil)))))) rfl (by simp only [sinkOk, herr, u32Arg]; rfl))
      (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 50) from rfl))), ⟨_, rfl⟩, 50, rfl, by omega, hIa, Fa, fun h => by omega, World.ExtTo.same (ka _ (Ne.symm v3))⟩
  refine World.Goal.guard (evLnotPtr (EvE.var (i := 14) rfl)) (truthy_boolVal false) (fun h => by cases h) fun _ => ?_
  -- a block that exists now is not the arena
  have apN : ∀ {x}, (∃ b, ma x = some b) → x ≠ ap := fun h e => by obtain ⟨b, h⟩ := h; rw [e, hnone] at h; cases h
  have Fb : Fr [cb, db, wb, allocMetaBlockId, extBlockId] q qo ma mb :=
    Fr.of (fun x b hx h => (kb x (apN ⟨b, hx⟩) (by simp at h; exact h.2.2.2.1)).trans hx) (hRq.same (ka q (Ne.symm n12))) hSq
  have kab : ∀ x, x ≠ wb → x ≠ allocMetaBlockId → (∃ b, m x = some b) → mb x = m x := fun x h1 h2 h3 => by
    have e := ka x h1
    rw [kb x (apN (by rw [e]; exact h3)) h2, e]
  have aq : ap ≠ q := fun e => apN (by rw [ka q (Ne.symm n12)]; exact hRq.ex) e.symm
  have acb : ap ≠ cb := fun e => apN (by rw [ka cb n2]; exact hRc.ex) e.symm
  have adb : ap ≠ db := fun e => apN (by rw [ka db n7]; exact hRd.ex) e.symm
  have awb : ap ≠ wb := fun e => apN hRwa.ex e.symm
  have aib : ap ≠ ib := fun e => apN (by rw [ka ib (Ne.symm n13)]; exact ⟨_, hinp⟩) e.symm
  have a4k : ap ≠ 4096 := fun e => apN (by rw [ka 4096 (Ne.symm n14)]; exact ⟨_, hlit⟩) e.symm
  have a14 : (lA.upd 14 (.ptr ap 0)) 14 = some (.ptr ap 0) := rfl
  replace a0 : (lA.upd 14 (.ptr ap 0)) 0 = _ := a0
  replace a1 : (lA.upd 14 (.ptr ap 0)) 1 = _ := a1
  replace a2 : (lA.upd 14 (.ptr ap 0)) 2 = _ := a2
  replace a3 : (lA.upd 14 (.ptr ap 0)) 3 = _ := a3
  replace a4 : (lA.upd 14 (.ptr ap 0)) 4 = _ := a4
  replace a5 : (lA.upd 14 (.ptr ap 0)) 5 = _ := a5
  replace a6 : (lA.upd 14 (.ptr ap 0)) 6 = _ := a6
  replace a7 : (lA.upd 14 (.ptr ap 0)) 7 = _ := a7
  replace a8 : (lA.upd 14 (.ptr ap 0)) 8 = _ := a8
  replace a9 : (lA.upd 14 (.ptr ap 0)) 9 = _ := a9
  replace a10 : (lA.upd 14 (.ptr ap 0)) 10 = _ := a10
  replace a11 : (lA.upd 14 (.ptr ap 0)) 11 = _ := a11
  replace a12 : (lA.upd 14 (.ptr ap 0)) 12 = some (.ptr ob oo) := l12
  replace a13 : (lA.upd 14 (.ptr ap 0)) 13 = _ := a13
  clear x2 l12
  generalize lA.upd 14 (.ptr ap 0) = l at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 ⊢
  have oB : At mb ob oo bs := oa.same (kb ob (apN oa.ex) obN.2.2.2)
  have hRwb : Room mb wb 312 := hRwa.same (kb wb (apN hRwa.ex) n15)
  have eqb := kab q (Ne.symm n12) n18 hRq.ex
  -- model->arena_ = arena
  have hRqb : Room mb q (qo + 0 + 536) := hRq.same eqb
  obtain ⟨mc, x3, wc, ac⟩ := raw_ptr (lc := l) (m := mb) (q := q) (d := qo + 0) (pE := .field (.var 3) 0) (vE := .var 14) (hRqb.le (by omega))
    (raw_field (EvE.var a3) (hRqb.le (by omega))) (EvE.var a14)
  refine World.Goal.seq x3 ?_
  have hMc := (hM.same eqb).arena wc ac
  have oC := wc.at oB (Or.inl obN.2.2.1)
  have hRwc := wc.has hRwb
  -- json options
  obtain ⟨md, x4, wd, j0, j8, j16, j24, j32⟩ := json_options_raw (lc := l) (m := mc) (q := wb) (qo := 264) (args := [.var 12, .field (.var 2) 264]) (hRwc.le (by omega))
    oC hB (by rcases obW with h | h; exacts [Or.inl h, Or.inr (Or.inl (by omega))]) (EvArgs.cons (EvE.var a12) (EvArgs.cons (ew a2 hRwc (by omega)) EvArgs.nil))
  refine World.Goal.seq x4 ?_
  have oD := wd.at oC (by rcases obW with h | h; exacts [Or.inl h, Or.inr (Or.inl (by omega))])
  have hRwd := wd.has hRwc
  -- error_pos = NULL
  obtain ⟨me, x5, we, _⟩ := raw_ptr (lc := l) (m := md) (q := wb) (d := 304) (pE := .field (.var 2) 304) (vE := .const .null) hRwd (ew a2 hRwd (by omega)) (EvE.const _)
  refine World.Goal.seq x5 ?_
  have oE := we.at oD (by rcases obW with h | h; exacts [Or.inl h, Or.inr (Or.inl (by omega))])
  have hRwe := we.has hRwd
  have kce : ∀ x, x ≠ wb → me x = mc x := fun x hx => (we.other x hx).trans (wd.other x hx)
  have kbe : ∀ x, x ≠ wb → x ≠ q → me x = mb x := fun x hx hq => (kce x hx).trans (wc.other x hq)
  have hIe : AllocInv me := we.inv n15 (wd.inv n15 (wc.inv n18 hA.inv))
  have Fe : Fr [cb, db, wb, allocMetaBlockId, extBlockId] q qo m me := (Fa.trans Fb).trans ((Fr.wr wc (by omega) (by omega)).trans
    (Fr.of (fun x b hx h => (kce x (by simp at h; exact h.2.2.1)).trans hx) (wc.has hRqb) hSq))
  have litE : me 4096 = some Gen.literals := Fe.keep _ _ hlit (L (Or.inl rfl)).1 (L (Or.inl rfl)).2
  have inpE : me ib = some inp := Fe.keep _ _ hinp (L (Or.inr rfl)).1 (L (Or.inr rfl)).2
  have dbE : me db = m db := (kbe db n7 n8).trans (kab db n7 n11 hRd.ex)
  have cbE : me cb = m cb := (kbe cb n2 n3).trans (kab cb n2 n6 hRc.ex)
  have apE : me ap = mb ap := kbe ap awb aq
  have hlt : ∀ {x}, x ≠ allocMetaBlockId → (∃ b, me x = some b) → x < 4294967295 := fun hx ⟨b, hb⟩ => by
    obtain ⟨nx, _, _, h2, h3⟩ := hIe
    exact Nat.lt_of_not_le fun h => by rw [h3 _ (by omega) hx] at hb; cases hb
  have hibl := hlt n20 ⟨_, inpE⟩
  -- the JSON parser
  have DA : DocArgs me ib jo jl db 0 inp (.ptr wb 304) := {
    hpb := inpE, hd := hj, hil := hil, hpbl := hibl, hpbM := n20
    hob := by obtain ⟨b, h1, h2⟩ := hRd; exact ⟨b, dbE.trans h1, by omega⟩
    hobM := n11, hpo := (Ne.symm n9), hlit := litE, l_pb := (Ne.symm n19), l_ob := (Ne.symm n10), hA := hIe
    hev := by obtain ⟨b, h1, h2⟩ := hRwe; exact Or.inr ⟨wb, 304, b, rfl, h1, by omega, n15, n13, (Ne.symm n7), n14⟩ }
  obtain ⟨wblk, hwb, _⟩ := id hRwe
  have F : ∀ {o bs}, At md wb o bs → o + bs.length ≤ 304 → At me wb o bs := fun h hl => we.at h (Or.inr (Or.inl hl))
  obtain ⟨r, mf, x6, hD, _⟩ := parse_n_opts_correct (lc := l) (f32 := P.f32) (i := 17) DA (args := [.var 5, .var 6, .field (.var 2) 264, .var 1, .field (.var 2) 304]) (xo := 264) hwb
    ((F j0 (by simp)).fld hwb (by decide)) ((F j8 (by simp)).fld hwb hB.budget.2.2) ((F j16 (by simp)).fld hwb hB.maxSingle.2.2)
    ((F j24 (by simp)).fld hwb (by decide)) ((F j32 (by simp)).fld32 hwb (by cases P.f32 <;> decide))
    (EvArgs.cons (EvE.var a5) (EvArgs.cons (EvE.var a6) (EvArgs.cons (ew a2 hRwe (by omega)) (EvArgs.cons (EvE.var a1) (EvArgs.cons (ew a2 hRwe (by omega)) EvArgs.nil)))))
  refine World.Goal.seq x6 ?_
  obtain ⟨hIf, hES, _, hres⟩ := hD
  replace hres : ∃ doc ids, ValAt mf db 0 doc ids ∧ FreshIds me ids ∧ (∀ x, x ∉ db :: wb :: ids → x ≠ allocMetaBlockId → mf x = me x) ∧
      ((r = 1 ∧ parseDocument P.f32 (valueSlice inp jo (jo + jl)) = some doc) ∨ r = 0) := by
    rcases hres with ⟨h1, doc, ids, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
    · exact ⟨doc, ids, h3, h4, fun x hx => h5 x (by simpa [errIds] using hx), Or.inl ⟨h1, h2⟩⟩
    · exact ⟨.null, [], h2, fun _ h => absurd h List.not_mem_nil, fun x hx => h3 x (by simpa [errIds] using hx), Or.inr h1⟩
  obtain ⟨doc, ids, hV, hfr, kf, hr⟩ := hres
  have hidE : ∀ {x}, (∃ b, me x = some b) → x ∉ ids := fun ⟨b, h⟩ hx => by rw [(hfr _ hx).2] at h; cases h
  have kf' : ∀ {x}, (∃ b, me x = some b) → x ≠ db → x ≠ wb → x ≠ allocMetaBlockId → mf x = me x := fun h h1 h2 h3 =>
    kf _ (by simp only [List.mem_cons, not_or]; exact ⟨h1, h2, hidE h⟩) h3
  have hRwf : Room mf wb 312 := by
    rcases hES with h | ⟨_, _, _, _, _, h, h1, h2, h3, h4, _⟩
    · cases h
    · cases h; exact ⟨_, h2, by omega⟩
  have hRqe : Room me q (qo + 536) := by have := hRqb; exact ((wc.has this).same (kce q (Ne.symm n12))).le (by omega)
  have Ff : Fr [cb, db, wb, allocMetaBlockId, extBlockId] q qo m mf := Fe.trans (Fr.of (fun x b hx h => by
    simp at h; rw [kf' ⟨b, hx⟩ h.2.1 h.2.2.1 h.2.2.2.1, hx]) hRqe hSq)
  have b0 : (l.upd 17 (.int IntTy.i32 r)) 0 = _ := a0
  have b1 : (l.upd 17 (.int IntTy.i32 r)) 1 = _ := a1
  have b2 : (l.upd 17 (.int IntTy.i32 r)) 2 = _ := a2
  have b3 : (l.upd 17 (.int IntTy.i32 r)) 3 = _ := a3
  have b4 : (l.upd 17 (.int IntTy.i32 r)) 4 = _ := a4
  have b5 : (l.upd 17 (.int IntTy.i32 r)) 5 = _ := a5
  have b7 : (l.upd 17 (.int IntTy.i32 r)) 7 = _ := a7
  have b8 : (l.upd 17 (.int IntTy.i32 r)) 8 = _ := a8
  have b9 : (l.upd 17 (.int IntTy.i32 r)) 9 = _ := a9
  have b10 : (l.upd 17 (.int IntTy.i32 r)) 10 = _ := a10
  have b11 : (l.upd 17 (.int IntTy.i32 r)) 11 = _ := a11
  have b12 : (l.upd 17 (.int IntTy.i32 r)) 12 = _ := a12
  have b13 : (l.upd 17 (.int IntTy.i32 r)) 13 = _ := a13
  have b14 : (l.upd 17 (.int IntTy.i32 r)) 14 = _ := a14
  have b17 : (l.upd 17 (.int IntTy.i32 r)) 17 = some (.int IntTy.i32 r) := rfl
  clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x3 x4 x5 x6
  generalize l.upd 17 (.int IntTy.i32 r) = l2 at b0 b1 b2 b3 b4 b5 b7 b8 b9 b10 b11 b12 b13 b14 b17 ⊢
  -- not a JSON object
  obtain ⟨t, tg, t32, tobj⟩ := hV.tag
  have hr2 : r < 2 := by rcases hr with ⟨rfl, _⟩ | rfl <;> omega
  have htd : EvE Gen.prog ⟨l2, mf, false⟩ (.load (.int IntTy.u32) (.field (.var 1) 0)) (.int IntTy.u32 t) := by
    obtain ⟨b, hb, hl, _⟩ := id tg
    refine ld_int IntTy.u32 rfl ?_ tg t32
    simpa using raw_field (a := 0) (EvE.var b1) ⟨b, hb, by omega⟩
  have hc1 : EvE Gen.prog ⟨l2, mf, false⟩ (.un .lnot IntTy.i32 (.var 17)) (boolVal (decide (r = 0))) :=
    EvE.un (EvE.var b17) (by rcases hr with ⟨rfl, _⟩ | rfl <;> simp [evalUn, truthy, boolVal])
  have hc2 : EvE Gen.prog ⟨l2, mf, false⟩ (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 1) 0))) (.cast IntTy.u32 (.const (.int IntTy.i32 6))))
      (boolVal (decide (t ≠ 6))) :=
    EvE.bin (va := .int IntTy.u32 t) (EvE.cast htd (by simp [evalCast, IntTy.u32, IntTy.modulus]; omega)) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 6 (by omega)))
      (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have hc := evLorBool _ _ false _ _ _ _ hc1 hc2
  have hfree : ∃ ml, ExS Gen.prog ⟨l2, mf, false⟩ (.call none 110 [.var 1]) .normal ⟨l2, ml, false⟩ ∧ VFreePost mf ml db 0 ids :=
    value_free_call l2 mf db 0 doc ids _ (EvE.var b1) n11 hV
  refine World.Goal.guard hc (truthy_boolVal _) (fun _ => ?_) fun hok => ?_
  · obtain ⟨pv, hpv, hev⟩ := errSlot_ev hES
    let l3 := l2.upd 15 pv
    have c4 : l3 4 = some ev := b4
    have hdiff : ∃ n, EvE Gen.prog ⟨l3, mf, false⟩ (.cond (.var 15) (.bin .sub none (.var 15) (.var 5)) (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))) (.int IntTy.i64 n) := by
      rcases hpv with rfl | ⟨o, rfl⟩
      · exact ⟨_, EvE.cond (bc := false) (EvE.var (i := 15) (v := .null) rfl) rfl (EvE.cast (EvE.un (EvE.const _) rfl) rfl)⟩
      · exact ⟨_, EvE.cond (bc := true) (EvE.var (i := 15) (v := .ptr ib o) rfl) rfl (EvE.bin (EvE.var (i := 15) (v := .ptr ib o) rfl) (EvE.var (i := 5) (v := .ptr ib jo) b5)
          (by simp [evalBin, isPtr, ptrDiff]; rfl))⟩
    obtain ⟨dv, hdv⟩ := hdiff
    have hfin : ∃ ml, ExS Gen.prog ⟨l3, mf, false⟩ (.ite (.var 17) (.call none 110 [.var 1]) .skip) .normal ⟨l3, ml, false⟩ ∧ AllocInv ml ∧
        ∀ x, x ≠ db → x ∉ ids → ml x = mf x := by
      rcases hr with ⟨rfl, _⟩ | rfl
      · obtain ⟨ml, hx, hp⟩ := value_free_call l3 mf db 0 doc ids _ (EvE.var (i := 1) b1) n11 hV
        exact ⟨ml, ExS.ite (bc := true) (EvE.var (i := 17) b17) rfl hx, hp.2.2.2.2.2 hIf, hp.2.2.2.1⟩
      · exact ⟨mf, ExS.ite (bc := false) (EvE.var (i := 17) b17) rfl ExS.skip, hIf, fun _ _ _ => rfl⟩
    obtain ⟨ml, x7, hIl, kl⟩ := hfin
    refine ⟨_, _, ExS.seq (ExS.set (hev (ew b2 hRwf (by omega)))) (ExS.seq (ExS.sink (EvArgs.cons (EvE.var (i := 4) c4) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
      (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.var (i := 13) b13) (EvArgs.cons (EvE.const _) (EvArgs.cons hdv EvArgs.nil)))))) rfl (by simp only [sinkOk, herr, u32Arg]; rfl))
      (ExS.seq x7 (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 10) from rfl))))), ⟨_, rfl⟩, 10, rfl, by omega, hIl, ?_, fun h => by omega, ?_⟩
    refine ⟨fun x b hx hS hq => ?_, ?_⟩
    · have e1 := Ff.keep x b hx hS hq
      have e0 := Fe.keep x b hx hS hq
      show ml x = some b
      rw [kl x (by simp at hS; exact hS.2.1) (hidE ⟨b, e0⟩)]; exact e1
    · have : ml q = mf q := kl q (Ne.symm n8) (hidE hRqe.ex)
      show ∃ b b' : Block, m q = some b ∧ ml q = some b' ∧ _
      rw [this]; exact Ff.model
    · obtain ⟨os, hx0, hos⟩ := hext
      have e0 : me extBlockId = m extBlockId := (kbe _ (Ne.symm v3) (Ne.symm v4)).trans (kab _ (Ne.symm v3) (Ne.symm v7) ⟨_, hx0⟩)
      have he : ∃ b, me extBlockId = some b := ⟨_, e0.trans hx0⟩
      exact World.ExtTo.same ((kl _ (Ne.symm v2) (hidE he)).trans ((kf' he (Ne.symm v2) (Ne.symm v3) (Ne.symm v7)).trans e0))
  have hrt : r = 1 ∧ t = 6 := by simp at hok; exact ⟨by omega, hok.2⟩
  obtain ⟨rfl, rfl⟩ := hrt
  have hp : parseDocument P.f32 (valueSlice inp jo (jo + jl)) = some doc := by rcases hr with ⟨_, h⟩ | h; exacts [h, by cases h]
  clear hr hr2 hok hc hc1 hc2 htd hfree
  -- the parse context
  have cbF : mf cb = m cb := (kf' (by rw [cbE]; exact hRc.ex) n1 n2 n6).trans cbE
  have oF : At mf ob oo bs := by
    rcases obW with h | rfl
    · exact oE.same (kf' oE.ex obN.2.1 h obN.2.2.2)
    · by_cases h : ob = wb
      · subst h; exact errSlot_at hES oE (by omega)
      · exact oE.same (kf' oE.ex obN.2.1 h obN.2.2.2)
  have hRcf : Room mf cb (0 + 4416) := (hRc.same cbF).le (by omega)
  obtain ⟨mg, x7, wg, c0', c8, c16, cz, c248, c256⟩ := ctx_init_raw (lc := l2) (m := mf) (cb := cb) (ap := ap) (ev := ev) (bv := bv) (bl := bl) (args := [.var 0, .var 14, .var 4, .var 12, .var 10, .var 11])
    hRcf oF hbl (Ne.symm obN.1) (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var b14) (EvArgs.cons (EvE.var b4) (EvArgs.cons (EvE.var b12) (EvArgs.cons (EvE.var b10)
      (EvArgs.cons (EvE.var b11) EvArgs.nil))))))
  refine World.Goal.seq x7 ?_
  have hRcg : Room mg cb (0 + 4416) := wg.has hRcf
  obtain ⟨mh, x8, wh, d280⟩ := raw_i32 (lc := l2) (m := mg) (q := cb) (d := 0 + 280) (v := isb) (hRcg.le (by omega)) (raw_field (EvE.var b0) (hRcg.le (by omega))) (EvE.var b7)
  refine World.Goal.seq x8 ?_
  have hRch := wh.has hRcg
  obtain ⟨mi, x9, wi, d264⟩ := raw_ptr (lc := l2) (m := mh) (q := cb) (d := 0 + 264) (hRch.le (by omega)) (raw_field (EvE.var b0) (hRch.le (by omega))) (EvE.var b8)
  refine World.Goal.seq x9 ?_
  have hRci := wi.has hRch
  obtain ⟨mj, x10, wj, d272⟩ := raw_u64 (lc := l2) (m := mi) (q := cb) (d := 0 + 272) (v := bsz) (hRci.le (by omega)) (raw_field (EvE.var b0) (hRci.le (by omega))) (EvE.var b9)
  refine World.Goal.seq x10 ?_
  have W : Wr cb 0 4416 mf mj := wg.trans ((wh.mono (by omega) (by omega)).trans ((wi.mono (by omega) (by omega)).trans (wj.mono (by omega) (by omega))))
  clear x7 x8 x9 x10
  have g0 : At mj cb 0 (encodeLE 8 (ptrPack (.ptr ap 0))) := wj.at (wi.at (wh.at c0' (by simp)) (by simp)) (by simp)
  have g8 : At mj cb 8 (encodeLE 8 (ptrPack ev)) := wj.at (wi.at (wh.at c8 (by simp)) (by simp)) (by simp)
  have g16 : At mj cb 16 bs := wj.at (wi.at (wh.at c16 (by omega)) (by omega)) (by omega)
  have g264 : At mj cb 264 (encodeLE 8 (ptrPack bdv)) := wj.at d264 (by simp)
  have g280 : At mj cb 280 (encodeLE 4 isb) := wj.at (wi.at d280 (by simp)) (by simp)
  have g248 : At mj cb 248 (encodeLE 8 (ptrPack bv)) := wj.at (wi.at (wh.at c248 (by simp)) (by simp)) (by simp)
  have g256 : At mj cb 256 (encodeLE 4 bl) := wj.at (wi.at (wh.at c256 (by simp)) (by simp)) (by simp)
  have gz : World.Zs cb 284 4132 mj := (((cz.sub (by omega) (by omega)).wr wh (by omega)).wr wi (by omega)).wr wj (by omega)
  have g272 : At mj cb 272 (encodeLE 8 bsz) := d272
  clear c0' c8 c16 cz c248 c256 d280 d264 d272 wg wh wi wj hRcg hRch hRci mg mh mi
  obtain ⟨c0, hc0, hc0l⟩ := W.has hRcf
  have hIj : AllocInv mj := W.inv n6 hIf
  have kj : ∀ {x}, (∃ b, me x = some b) → x ≠ db → x ≠ wb → x ≠ allocMetaBlockId → x ≠ cb → mj x = me x := fun h h1 h2 h3 h4 =>
    (W.other _ h4).trans (kf' h h1 h2 h3)
  have hapE : ∃ b, me ap = some b := by rw [apE]; obtain ⟨b, h, _⟩ := id hA; exact ⟨b, h⟩
  obtain ⟨nj, rj, hAj⟩ := arena_init_move hA ((kj hapE adb awb hapm acb).trans apE) hIj
  generalize hAA : Arena.init P.budget P.maxSingle P.blockSize nj rj = A at hAj
  have hAb : A.blocks = [] := by rw [← hAA]; rfl
  have hids : GlTF.C.Proofs.ids A = [] := by unfold GlTF.C.Proofs.ids; rw [hAb]; rfl
  have hAbud : A.budget < 4294967296 := by
    rw [← hAA]; show (if P.budget > 0 then P.budget else Arena.defaultBudget) < _
    split
    · exact hbud
    · decide
  have litJ : mj 4096 = some Gen.literals := (kj ⟨_, litE⟩ (Ne.symm n10) (Ne.symm n14) n21 (Ne.symm n5)).trans litE
  have inpJ : mj ib = some inp := (kj ⟨_, inpE⟩ (Ne.symm n9) (Ne.symm n13) n20 (Ne.symm n4)).trans inpE
  have hcI : cb ∉ ids := hidE (by rw [cbE]; exact hRc.ex)
  have hqI : q ∉ ids := hidE hRqe.ex
  have haI : ap ∉ ids := hidE hapE
  have hVj : ValAt mj db 0 doc ids := hV.congr (W.other _ (Ne.symm n1)) fun x hx => W.other _ fun e => hcI (e ▸ hx)
  have liveJ : ∀ x ∈ ids, ∃ b, mj x = some b := fun x hx => Option.isSome_iff_exists.1 (hVj.ids_live x hx)
  -- the blocks of the caller that nothing writes
  let R : Nat → Prop := fun x => x ∉ [cb, db, wb, q, allocMetaBlockId, extBlockId] ∧ ∃ b, m x = some b
  have hRR : ∀ {x}, R x → mj x = m x ∧ (∃ b, me x = some b) := fun {x} h => by
    obtain ⟨h, b, hb⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have e := Fe.keep x b hb (by simp; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) h.2.2.2.1
    exact ⟨(kj ⟨b, e⟩ h.2.1 h.2.2.1 h.2.2.2.2.1 h.1).trans (e.trans hb.symm), b, e⟩
  obtain ⟨os, hx0, hos⟩ := hext
  have aext : ap ≠ extBlockId := fun e => apN (by rw [ka _ (Ne.symm v3)]; exact ⟨_, hx0⟩) e.symm
  have extE : me extBlockId = m extBlockId := (kbe _ (Ne.symm v3) (Ne.symm v4)).trans (kab _ (Ne.symm v3) (Ne.symm v7) ⟨_, hx0⟩)
  have extJ : mj extBlockId = m extBlockId := (kj ⟨_, extE.trans hx0⟩ (Ne.symm v2) (Ne.symm v3) (Ne.symm v7) (Ne.symm v1)).trans extE
  have hxI : extBlockId ∉ ids := hidE ⟨_, extE.trans hx0⟩
  let w := world6 ap cb db ib ids R mj c0 dir
  have flg : ∀ k, 284 ≤ k → k + 4 ≤ 4416 → flagAt c0 k = 0 := fun k h1 h2 => by
    have := ((gz.at (d := k) (k := 4) h1 (by omega)).get hc0).2
    rw [encodeLE_length] at this
    rw [flagAt, this, decodeLE_encodeLE]
  have S : w.St mj A c0 := {
    env := { arena := hAj, ctx := hc0, ctxRoom := Nat.le_trans (by omega) hc0l, ctxArena := g0.fld hc0 (ptrPack_lt2 hap (by omega)), ctxErr := ⟨ev, herr, by simpa [encodeLE_length] using g8.get hc0⟩, cbAp := acb.symm, cbMeta := n6,
             cbIds := by rw [show w.cb = cb from rfl, hids]; exact List.not_mem_nil, budget := hAbud, extMem := ⟨_, extJ.trans hx0⟩, apExt := aext.symm, cbExt := Ne.symm v1,
             extIds := by rw [hids]; exact List.not_mem_nil }
    inv := fun h => absurd (flg 288 (by omega) (by omega)) h
    ctx := CtxTo.refl _
    ro := by
      intro x hx
      refine ⟨rfl, ?_, ?_, by rw [hids]; exact List.not_mem_nil⟩
      · rcases hx with rfl | rfl | rfl | hx | hx
        exacts [⟨_, litJ⟩, ⟨_, inpJ⟩, hVj.root.2, liveJ x hx, by obtain ⟨b, hb⟩ := hx.2; exact ⟨b, (hRR hx).1.trans hb⟩]
      · have hr : R x → x ≠ ap ∧ x ≠ allocMetaBlockId ∧ x ≠ cb ∧ x ≠ extBlockId := fun h => by
          have h1 := h.1
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
          exact ⟨apN (by rw [ka x h1.2.2.1]; exact h.2), h1.2.2.2.2.1, h1.1, h1.2.2.2.2.2⟩
        rintro (e | e | e | e) <;> subst e <;> rcases hx with e | e | e | hx | hx
        exacts [a4k e, aib e, adb e, haI hx, (hr hx).1 rfl, n21 e.symm, n20 e.symm, n11 e.symm, (hfr _ hx).1 rfl, (hr hx).2.1 rfl,
          n5 e, n4 e, n1 e, hcI hx, (hr hx).2.2.1 rfl, v6 e.symm, v5 e.symm, v2 e.symm, hxI hx, (hr hx).2.2.2 rfl]
    ext := ⟨os, sc, extJ.trans hx0, hos⟩
    scr := .refl _
    litJ := Or.inl rfl
    lit := litJ }
  have jv : w.JV (.ptr db 0) (some doc) := World.JV.of S ⟨db, 0, ids, rfl, hVj, Or.inr (Or.inr (Or.inl rfl)), fun x hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))⟩
    (fun _ h => by cases h; exact parseDocument_fits hp) (fun _ h => by
      cases h
      exact parseDocument_small (by have : (valueSlice inp jo (jo + jl)).length ≤ inp.length := by simp [valueSlice]; omega
                                    omega) hp)
  have qJ : mj q = me q := kj hRqe.ex (Ne.symm n8) (Ne.symm n12) n18 (Ne.symm n3)
  have hMj : World.ModelInit (ptrPack (.ptr ap 0)) q qo mj := hMc.same (qJ.trans (kce q (Ne.symm n12)))
  have O : w.Out mj A q qo 536 := by
    obtain ⟨b, h1, h2⟩ := hRqe
    refine ⟨⟨b, qJ.trans h1, h2, ?_, fun i _ _ B hB => by rw [hAb] at hB; cases hB⟩, ?_⟩
    · rintro (e | e | e | e)
      exacts [aq e.symm, n18 e, n3 e.symm, v4 e]
    · rintro (e | e | e | hx | hx)
      exacts [n17 e, n16 e, n8 e.symm, hqI hx, hx.1 (by simp)]
  have f8 : ∀ {k v}, Fld bs k v → Fld c0 (16 + k) v := fun h => (g16.sub8 h).fld hc0 h.2.2
  have f4 : ∀ {k v}, Fld32 bs k v → Fld32 c0 (16 + k) v := fun h => (g16.sub4 h).fld32 hc0 h.2.2
  obtain ⟨B1, B2, B3⟩ := B
  have ro : ∀ {b o n}, RoArg m [cb, db, wb, q, allocMetaBlockId, extBlockId] (.ptr b o) n →
      ∃ blk, w.J b ∧ b < 4294967295 ∧ o < 4294967296 ∧ mj b = some blk ∧ o + n ≤ blk.length ∧ m b = some blk := fun {b o n} h => by
    rcases h with h | ⟨b', o', blk, h, h1, h2, h3, h4⟩
    · cases h
    · injection h with e1 e2; subst e1 e2
      have hR : R b := ⟨h1, _, h3⟩
      refine ⟨blk, Or.inr (Or.inr (Or.inr (Or.inr hR))), hlt (fun e => h1 (by simp [e])) (hRR hR).2, h2, (hRR hR).1.trans h3, h4, h3⟩
  have hbaseJ : w.BaseOk := by
    rcases hbase with rfl | hb
    · refine ⟨.null, bl, g248.fld hc0 (by decide), g256.fld32 hc0 hbll, Or.inl ⟨rfl, ?_⟩⟩
      rcases hdir with ⟨_, h⟩ | ⟨_, _, _, h, _⟩
      · exact h
      · cases h
    · obtain ⟨b, o, _, rfl, _⟩ := id hb
      obtain ⟨blk, h1, h2, h3, h4, h5, h6⟩ := ro (Or.inr hb)
      have hd : dir = (blk.drop o).take bl := by
        rcases hdir with ⟨h, _⟩ | ⟨_, _, _, h, h7, h8⟩
        · cases h
        · cases h; rw [h6] at h7; cases h7; exact h8
      exact ⟨.ptr b o, bl, g248.fld hc0 (ptrPack_lt2 h2 h3), g256.fld32 hc0 hbll, Or.inr ⟨b, o, blk, rfl, h1, h2, h3, h4, h5, hd⟩⟩
  have hstrJ : w.StreamOk := by
    rcases hstr with h | ⟨b, o, h, h'⟩
    · exact Or.inl (h ▸ f8 hB.stream)
    · obtain ⟨blk, h1, h2, h3, h4, h5, _⟩ := ro h'
      exact Or.inr ⟨b, o, blk, h ▸ f8 hB.stream, h1, h2, h3, h4, h5⟩
  have H : w.DocOpts bin P.reqAsset P.vo := {
    base := ⟨by obtain ⟨v, h⟩ := hB.skip; exact ⟨v, f4 h⟩, f4 hB.noOrig⟩
    bin := {
      base := hbaseJ
      read := ⟨_, f8 hB.read⟩
      free := ⟨_, f8 hB.free⟩
      maxSize := by obtain ⟨v, h⟩ := hB.maxSize; exact ⟨v, f8 h⟩
      isBin := ⟨isb, g280.fld32 hc0 B1, by rcases B3 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> simp⟩
      chunk := by
        rintro n rfl
        rcases B3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨bo, h, _, rfl, h1⟩
        · cases h
        · cases h
        · cases h
          have : bo < 4294967296 := by omega
          have hl : (chunkAt ib inp P.borrow bo bsz).bytes.length = bsz := by simp only [chunkAt, List.length_take, List.length_drop]; omega
          exact ⟨ib, inp, Or.inr (Or.inl rfl), hibl, inpJ, bo, by omega, this, g264.fld hc0 (ptrPack_lt2 hibl this), by rw [hl]; exact g272.fld hc0 B2,
            by rw [hl]; rfl, by omega, _, f4 hB.borrow, rfl⟩
      noChunk := by
        rintro rfl
        rcases B3 with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _⟩
        · cases h
        · exact g264.fld hc0 (by decide)
        · cases h }
    stream := hstrJ
    req := ⟨P.req, f4 hB.req, rfl⟩
    indices := ⟨P.indices, f4 hB.indices, rfl⟩
    ranges := ⟨P.ranges, f4 hB.ranges, rfl⟩
    strict := ⟨P.strict, f4 hB.strict, by unfold POpts.vo; by_cases h : P.strict = 1 <;> simp [h] <;> rfl⟩ }
  -- the model builder and the validator
  obtain ⟨v, s', x11, hR⟩ := World.from_json_ok (lc := l2) (d := 16) (args := [.var 0, .var 1, .var 3]) H S O hMj jv
    (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var b1) (EvArgs.cons (EvE.var b3) EvArgs.nil)))
  refine World.Goal.seq x11 ?_
  have hR' : ∃ mk, s'.mem = mk ∧ v < 4294967296 ∧ ∃ A' c', w.To mj A c0 mk A' c' (Reg q qo 536) ∧
      (v = 0 → ∃ mo, ParsesP P dir sc bin doc mo ∧ Validate.validate P.vo mo = .ok ∧
        Holds w.ap w.cb mk A' (World.Rest mj A q qo 536) (fun m => At m q (qo + 0) (encodeLE 8 (ptrPack (.ptr ap 0))) ∧ World.ModelC q qo mo m)) := by
    rcases hR with ⟨v', A', c', h1, h2, h3, h4, _⟩ | ⟨mo, A', c', h1, h2, h3, _, h4⟩
    · cases h3; exact ⟨_, rfl, h1, A', c', h4, fun h => absurd h h2⟩
    · cases h1
      refine ⟨_, rfl, Nat.lt_trans World.code_ok (by omega), A', c', h3, fun h => ⟨mo, (by obtain ⟨files, g1, g3, g2⟩ := h2; exact ⟨files, fun h => g1 (h ▸ f8 hB.read), fun i u d hd => g3 i u d hd sc ⟨os, 0, extJ.trans hx0, hos⟩, g2⟩), ?_, h4⟩⟩
      revert h
      cases Validate.validate P.vo mo <;> simp [Code.toC]
  obtain ⟨mk, e, hv32, A', c', T, hok⟩ := hR'
  rw [e]; clear e hR x11
  have kk : ∀ {x}, w.J x → mk x = mj x := fun hx => (T.st.ro _ hx).1
  have hVk : ValAt mk db 0 doc ids := hVj.congr (kk (Or.inr (Or.inr (Or.inl rfl)))) fun x hx => kk (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  -- free the JSON tree
  obtain ⟨ml, x12, hF⟩ := value_free_call (l2.upd 16 (.int IntTy.u32 v)) mk db 0 doc ids _ (EvE.var (i := 1) b1) n11 hVk
  obtain ⟨_, ⟨rb, rb', _, hrb', _⟩, hnone', kl, _, hIl⟩ := hF
  refine ⟨_, _, ExS.seq x12 (ExS.ret (EvE.var (i := 16) rfl)), v, rfl, hv32, hIl T.st.env.arena.inv, ?_, fun h0 => ?_, ?_⟩
  · -- blocks of the caller
    have old : ∀ {x b}, me x = some b → x ∉ [cb, db, wb, allocMetaBlockId, extBlockId] → mj x = some b := fun h hS => by
      simp at hS; exact (kj ⟨_, h⟩ hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.1).trans h
    refine ⟨fun x b hx hS hq => ?_, ?_⟩
    · have e0 := Fe.keep x b hx hS hq
      have e1 := old e0 hS
      simp at hS
      have hap : x ≠ ap := fun e => by
        have h1 : ∃ b, ma x = some b := by
          by_cases h : x = wb
          · exact absurd h hS.2.2.1
          · exact ⟨b, (ka x h).trans hx⟩
        exact apN h1 e
      have e2 : mk x = some b := T.step.same (by rintro (h | h | h | h); exacts [hap h, hS.2.2.2.1 h, hS.1 h, hS.2.2.2.2 h]) (by rw [hids]; exact List.not_mem_nil)
        (fun i h => hq h.1) e1
      exact (kl x hS.2.1 (hidE ⟨b, e0⟩)).trans e2
    · obtain ⟨b, b1, h1, h2, h3, h4⟩ := Fe.model
      obtain ⟨b2, g1, g2, g3⟩ := T.step.keep q b1 O.own (qJ.trans h2)
      refine ⟨b, b2, h1, (kl q (Ne.symm n8) hqI).trans g1, g2.trans h3, fun i hi => ?_⟩
      rw [g3 i (fun B hB => by rw [hAb] at hB; cases hB) (fun h => by have := h.2; omega), h4 i hi]
  · -- the model
    obtain ⟨mo, h1, h2, h3⟩ := hok h0
    intro mz hmz
    have live : ∀ x, (∃ b, m x = some b) → x ≠ allocMetaBlockId → ∃ b, mj x = some b := fun x hx hxm => by
      by_cases h1 : x = cb
      · exact ⟨c0, h1 ▸ hc0⟩
      by_cases h2 : x = db
      · exact h2 ▸ hVj.root.2
      by_cases h3 : x = wb
      · obtain ⟨b, g, _⟩ := hRwf
        exact ⟨b, h3 ▸ (W.other wb (Ne.symm n2)).trans g⟩
      by_cases h4 : x = q
      · obtain ⟨b, g⟩ := hRqe.ex; exact ⟨b, h4 ▸ qJ.trans g⟩
      by_cases h5 : x = extBlockId
      · exact ⟨_, h5 ▸ extJ.trans hx0⟩
      obtain ⟨b, hb⟩ := hx
      exact ⟨b, (hRR ⟨by simp [h1, h2, h3, h4, h5, hxm], b, hb⟩).1.trans hb⟩
    have hids' : ∀ x ∈ GlTF.C.Proofs.ids A', mj x = none := fun x hx => by
      rcases T.step.fresh x hx with h | h
      · rw [hids] at h; cases h
      · exact h
    -- the callbacks' block and the context may be anything
    classical
    let mk2 : Mem := fun x => if Own w.ap w.cb x then mz x else mk x
    have hst : StepW w.ap w.cb mk mk2 A' A' (World.Rest mj A q qo 536) :=
      ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ⟨blk, by simp only [mk2, if_neg ho]; exact hm, rfl, fun _ _ _ => rfl⟩⟩
    have hlost : Lost w.ap w.cb mk A' (World.Rest mj A q qo 536) mk2 mz := by
      intro x
      by_cases ho : Own w.ap w.cb x
      · exact Or.inl (by simp only [mk2, if_pos ho])
      simp only [mk2, if_neg ho]
      by_cases hx : x = db ∨ x ∈ ids
      · have hJ : w.J x := by
          rcases hx with h | h
          exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]
        obtain ⟨_, ⟨b, hb⟩, ho, _⟩ := S.ro x hJ
        exact Or.inr ⟨ho, fun i _ => ⟨⟨⟨b, hb⟩, fun B hB => by rw [hAb] at hB; cases hB⟩, fun h => O.notJ (h.1 ▸ hJ)⟩⟩
      · simp only [not_or] at hx
        rcases hmz x with h | ⟨h1, h2, h3, h4, _⟩
        · exact Or.inl (h.trans (kl x hx.1 hx.2))
        · exact Or.inr ⟨ho, fun i _ => ⟨⟨live x h4 h2, fun B hB => by rw [hAb] at hB; cases hB⟩, fun h => h1 h.1⟩⟩
    obtain ⟨g1, g2⟩ := h3 mk2 A' mz hst T.st.env.own hlost
    have hAl : ArenaAt mz ap A' := by
      refine T.st.env.arena.same (fun x hx => ?_) fun x hx => ?_
      · have hd : x ≠ db ∧ x ∉ ids := by
          have hno : ¬ w.J x := fun hJ => by
            obtain ⟨_, _, ho, hi⟩ := T.st.ro x hJ
            rcases hx with h | h | h
            exacts [ho (Or.inl h), hi h, ho (Or.inr (Or.inl h))]
          exact ⟨fun h => hno (Or.inr (Or.inr (Or.inl h))), fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
        refine Eq.trans ?_ (kl x hd.1 hd.2)
        rcases hmz x with h | ⟨h1, h2, h3, h4, _⟩
        · exact h
        · rcases hx with h | h | h
          · refine absurd ?_ (apN (x := x) ?_)
            · exact h
            · by_cases hw : x = wb
              · exact hw ▸ hRwa.ex
              · rw [ka x hw]; exact h4
          · obtain ⟨b, hb⟩ := live x h4 h2
            rw [hids' x h] at hb; cases hb
          · exact absurd h h2
      · have hl : ml x = none := by
          by_cases hi : x ∈ ids
          · exact hnone' x hi
          · rw [kl x (fun e => by obtain ⟨_, b, hb⟩ := hVk.root; rw [← e, hx] at hb; cases hb) hi]; exact hx
        rcases hmz x with h | ⟨_, _, _, _, h⟩
        exacts [h.trans hl, h hl]
    have litL : mz 4096 = some Gen.literals := by
      rcases hmz 4096 with h | ⟨_, _, h, _⟩
      · exact h.trans ((kl 4096 (Ne.symm n10) (hidE ⟨_, litE⟩)).trans T.st.lits)
      · exact absurd rfl h
    obtain ⟨mblk, hL⟩ := World.modelLayout litL g2
    exact ⟨doc, mo, ap, A', mblk, hp, h1, h2, hAl, g1, g2, hL⟩
  · -- the callbacks
    have hfre : P.free ≠ 0 → w.freeSet := fun h hf => h (World.Fld.inj (f8 hB.free) hf)
    have he : ∃ b, me extBlockId = some b := ⟨_, extE.trans hx0⟩
    refine ⟨((World.Keeps.same extJ).trans T.ext.1).trans (.same (kl _ (Ne.symm v2) hxI)), fun o1 s1 e1 l1 => ?_⟩
    obtain ⟨l, s', g1, g2, g3⟩ := T.ext.2 o1 s1 (extJ.trans e1) l1
    exact ⟨l, s', (kl _ (Ne.symm v2) hxI).trans g1, g2, fun h => g3 (hfre h)⟩

end GlTF.C.Proofs
