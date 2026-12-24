/-
  T6: the entry points. `tg3__parse_json_core` (214), `tg3__parse_glb_core`
  (215) and `tg3__parse_auto_core` (216) compose the GLB framing (T1) with
  `tg3__parse_text`. The public `tg3_parse`, `tg3_parse_glb` and
  `tg3_parse_auto` only declare the scratch objects and call these.
-/
import GlTF.C.Proofs.T6Text
import GlTF.C.Proofs.GlbMain
import GlTF.Safety

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q qo : Nat} {lc : Locals} {args : List Expr} {S : List Nat}

/-! ### Set-up -/

theorem Fr.mono {S' : List Nat} (h : Fr S q qo m m') (hS : ∀ x ∈ S, x ∈ S') : Fr S' q qo m m' :=
  ⟨fun x b hx h1 h2 => h.keep x b hx (fun h3 => h1 (hS x h3)) h2, h.model⟩

theorem AllocInv.other {y : Nat} (hI : AllocInv m) (k : ∀ x, x ≠ y → m' x = m x) (hy : ∃ b, m y = some b) (hm : y ≠ allocMetaBlockId) : AllocInv m' := by
  obtain ⟨nx, rm, h1, h2, h3⟩ := hI
  refine ⟨nx, rm, by rw [meta_of_eq (k _ (Ne.symm hm))]; exact h1, h2, fun x hx hxm => ?_⟩
  have : x ≠ y := by
    rintro rfl
    obtain ⟨b, hb⟩ := hy
    rw [h3 x hx hxm] at hb; cases hb
  rw [k x this]; exact h3 x hx hxm

theorem OptArg.move {opv : Val} {P : POpts} (h : OptArg m S opv P) (k : ∀ ob oo, opv = .ptr ob oo → m' ob = m ob) : OptArg m' S opv P := by
  rcases h with h | ⟨ob, oo, bs, rfl, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨ob, oo, bs, rfl, h1, h2.same (k ob oo rfl), h3, h4⟩

theorem RoArg.keep {v : Val} {y : Nat} (h : RoArg m S v n) (k : ∀ x, x ≠ y → m' x = m x) (hy : y ∈ S ∨ ∀ b o, v = .ptr b o → b ≠ y := by simp) : RoArg m' S v n := by
  rcases h with h | ⟨b, o, blk, rfl, h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨b, o, blk, rfl, h1, h2, (k b ?_).trans h3, h4⟩
    rcases hy with hy | hy
    · exact fun e => h1 (e ▸ hy)
    · exact hy b o rfl

/-- The set-up survives the initialization of the model. -/
theorem Env6.initModel {cb db wb ib : Nat} {inp dir sc : Bytes} {opv bv : Val} {bl : Nat} {P : POpts} (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc)
    (w : Wr q qo 536 m m') : Env6 m' cb db wb q qo ib inp opv P bv bl dir sc := by
  have hnd := E.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, v1⟩, ⟨n7, n8, n9, n10, n11, v2⟩, ⟨n12, n13, n14, n15, v3⟩, ⟨n16, n17, n18, v4⟩, ⟨n19, n20, v5⟩, ⟨n21, v6⟩, v7⟩ := hnd
  refine ⟨w.inv n18 E.inv, (w.other _ (Ne.symm n17)).trans E.lit, w.has E.ctx, w.has E.doc, w.has E.work, w.has E.model,
    (w.other _ (Ne.symm n16)).trans E.input, E.len, ?_, E.budget, by rw [w.other _ (Ne.symm v4)]; exact E.ext, E.base.keep w.other, E.baseLen, E.dirEq.move fun b o h => w.other b (by
      rcases E.base with h' | ⟨_, _, _, h', h2, _⟩
      · rw [h'] at h; cases h
      · rw [h'] at h; cases h; intro e; exact h2 (by simp [e])),
    E.stream.imp id fun ⟨b, o, h, h'⟩ => ⟨b, o, h, h'.keep w.other⟩, E.nodup⟩
  rcases E.opts with h | ⟨ob, oo, bs, rfl, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨ob, oo, bs, rfl, h1, h2.same (w.other _ fun e => h4 (by simp [e])), h3, h4⟩

/-- The set-up survives a change of the block `y` of the GLB frame. -/
theorem Env6.frame {cb db wb ib y : Nat} {inp dir sc : Bytes} {opv bv : Val} {bl : Nat} {P : POpts} (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc)
    (k : ∀ x, x ≠ y → m' x = m x) (hy : ∃ b, m y = some b) (hn : y ∉ [cb, db, wb, q, ib, 4096, allocMetaBlockId, extBlockId])
    (ho : ∀ ob oo, opv = .ptr ob oo → ob ≠ y) (hbv : ∀ b o, bv = .ptr b o → b ≠ y) (hst : ∀ b o, P.stream = ptrPack (.ptr b o) → o < 4294967296 → b ≠ y) : Env6 m' cb db wb q qo ib inp opv P bv bl dir sc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  exact ⟨E.inv.other k hy h7, (k _ (Ne.symm h6)).trans E.lit, E.ctx.same (k _ (Ne.symm h1)), E.doc.same (k _ (Ne.symm h2)),
    E.work.same (k _ (Ne.symm h3)), E.model.same (k _ (Ne.symm h4)), (k _ (Ne.symm h5)).trans E.input, E.len,
    E.opts.move fun ob oo h => k _ (ho ob oo h), E.budget, by rw [k _ (Ne.symm h8)]; exact E.ext, E.base.keep k (Or.inr hbv), E.baseLen, E.dirEq.move fun b o h => k b (hbv b o h),
    E.stream.imp id fun ⟨b, o, h, h'⟩ => ⟨b, o, h, h'.keep k (Or.inr fun _ _ e => by
      cases e
      rcases h' with h' | ⟨_, _, _, e, _, h2, _⟩
      · cases h'
      · cases e; exact hst _ _ h h2)⟩, E.nodup⟩

/-- What an entry point leaves behind, with return code `r`: only the scratch
    objects `S` and the output model have changed among the blocks of the
    caller, the allocator is consistent, and `TG3_OK` (0) implies `Q`, also after the
    blocks of the caller are gone. With a
    `free_file` callback every file that was opened is closed again. -/
def CorePost (P : POpts) (S : List Nat) (m m' : Mem) (q qo r : Nat) (Q : Mem → Prop) : Prop :=
  r < 4294967296 ∧ AllocInv m' ∧ Fr S q qo m m' ∧ (r = 0 → Kept m q Q m') ∧ World.ExtTo (P.free ≠ 0) m m'

theorem valueSlice_all (inp : Bytes) : valueSlice inp 0 (0 + inp.length) = inp := by simp [valueSlice]

/-! ### `tg3__parse_json_core` -/

/-- Without a model struct nothing happens. -/
theorem json_core_no_model {i : Nat} {vs : List Val} (hl : vs.length = 10) (h3 : vs[3]? = some .null) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 214 args) .normal ⟨lc.upd i (.int IntTy.u32 10), m, false⟩ := by
  match vs, hl, h3 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], _, h3 =>
    cases h3
    exact ExS.call_dst (fn := Gen.tg3__parse_json_core) ha rfl rfl
      (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 3) rfl)) (truthy_boolVal true)
        (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 10) from rfl)))))

/-- Without data the model is reset and the call fails. -/
theorem json_core_no_data {i : Nat} {vs : List Val} (hl : vs.length = 10) (h3 : vs[3]? = some (.ptr q qo)) (h5 : vs[5]? = some .null)
    (hq : Room m q (qo + 536)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 214 args) .normal ⟨lc.upd i (.int IntTy.u32 10), m', false⟩ ∧
      Wr q qo 536 m m' ∧ World.ModelInit 0 q qo m' := by
  match vs, hl, h3, h5 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], _, h3, h5 =>
    cases h3; cases h5
    obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v0, v1, v2, .ptr q qo, v4, .null, v6, v7, v8, v9])
      (args := [.var 3]) hq (EvArgs.cons (EvE.var rfl) EvArgs.nil)
    exact ⟨m1, ExS.call_dst (fn := Gen.tg3__parse_json_core) ha rfl rfl
      (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 3) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x1
        (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 5) rfl)) (truthy_boolVal true)
          (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 10) from rfl))))))), w1, hM⟩

/-- **T6 (JSON).** For any bytes `[jo, jo + jl)` of the input block, the parse
    ends without undefined behaviour, and `TG3_OK` means that those bytes are
    a document whose model is valid and held by the output struct. -/
theorem json_core_ok {cb db wb ib jo jl bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts}
    (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (hj : jo + jl ≤ inp.length) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 214 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ ∧
      CorePost P [cb, db, wb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => Parsed m' q qo (valueSlice inp jo (jo + jl)) P dir sc none) := by
  let L := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl, bv, .int IntTy.u32 bl, opv]
  obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := L) (args := [.var 3]) E.model (EvArgs.cons (EvE.var rfl) EvArgs.nil)
  obtain ⟨r, m2, x2, h1, h2, h3, h4, h5⟩ := text_ok (lc := L) (i := 10) (bin := none) (isb := 0) (bdv := .null) (bsz := 0) (ev := ev) (bv := bv) (bl := bl)
    (wv := .ptr 4096 6683) (E.initModel w1) hM hj ⟨by omega, by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩ herr
    (args := [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .const (.int IntTy.i32 0), .const .null, .cast IntTy.u64 (.const (.int IntTy.i32 0)), .var 7, .var 8, .var 9, .const (.ptr 4096 6683)])
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) EvArgs.nil))))))))))))))
  exact ⟨r, m2, ExS.call_dst (fn := Gen.tg3__parse_json_core) ha rfl rfl
    (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 3) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x1
      (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 5) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x2 (ExS.ret (EvE.var (i := 10) rfl)))))),
    h1, h2, (Fr.wr w1 (by omega) (by omega)).trans h3, fun h => (h4 h).of w1.live, (World.ExtTo.same (w1.other _ (by have := E.nodup; simp at this; exact Ne.symm this.2.2.2.1.2.2.2))).trans h5⟩

/-! ### `tg3__parse_glb_core` -/

theorem errArg_cases {v : Val} (h : errArg v = true) : v = .null ∨ v = .ptr errBlockId 0 := by
  cases v with
  | ptr b o => simp [errArg] at h; exact Or.inr (by rw [h.1, h.2])
  | null => exact Or.inl rfl
  | _ => simp [errArg] at h

theorem glb_error_ok {i c : Nat} {ev : Val} (hc : c = 20 ∨ c = 21 ∨ c = 22 ∨ c = 23 ∨ c = 24) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [ev, .int IntTy.u32 c]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 211 args) .normal ⟨lc.upd i (.int IntTy.u32 c), m, false⟩ := by
  have key : ∃ l', ExS Gen.prog ⟨frameLocals [0, 1] [ev, .int IntTy.u32 c], m, false⟩ Gen.tg3__glb_frame_error.body (.ret (some (.int IntTy.u32 c))) ⟨l', m, false⟩ := by
    rcases errArg_cases herr with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, ExS.of_eq 24 (fun n => by msimp [Gen.tg3__glb_frame_error, frameLocals]; rfl)⟩
  obtain ⟨l', h⟩ := key
  exact ExS.call_dst (fn := Gen.tg3__glb_frame_error) ha rfl rfl h

theorem glb_core_no_model {i : Nat} {vs : List Val} (hl : vs.length = 11) (h4 : vs[4]? = some .null) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 215 args) .normal ⟨lc.upd i (.int IntTy.u32 22), m, false⟩ := by
  match vs, hl, h4 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10], _, h4 =>
    cases h4
    exact ExS.call_dst (fn := Gen.tg3__parse_glb_core) ha rfl rfl
      (ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl))
        (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 4) rfl)) (truthy_boolVal true)
          (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 22) from rfl)))))))

theorem glb_core_no_data {i : Nat} {vs : List Val} (hl : vs.length = 11) (h4 : vs[4]? = some (.ptr q qo)) (h6 : vs[6]? = some .null)
    (hq : Room m q (qo + 536)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 215 args) .normal ⟨lc.upd i (.int IntTy.u32 22), m', false⟩ ∧
      Wr q qo 536 m m' ∧ World.ModelInit 0 q qo m' := by
  match vs, hl, h4, h6 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10], _, h4, h6 =>
    cases h4; cases h6
    obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := ((frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [v0, v1, v2, v3, .ptr q qo, v5, .null, v7, v8, v9, v10]).upd 11 .null).upd 12 (.int IntTy.u64 0))
      (args := [.var 4]) hq (EvArgs.cons (EvE.var rfl) EvArgs.nil)
    exact ⟨m1, ExS.call_dst (fn := Gen.tg3__parse_glb_core) ha rfl rfl
      (ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl))
        (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 4) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x1
          (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 6) rfl)) (truthy_boolVal true)
            (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 22) from rfl))))))))), w1, hM⟩

/-- The binary chunk of a frame, as the model builder sees it. -/
def Glb.Frame.bin (f : Glb.Frame) (ib : Nat) (inp : Bytes) (borrow : Nat) : Bin :=
  some (if f.hasBin then some (chunkAt ib inp borrow f.binOff f.binLen) else none)

/-- The container holds a JSON chunk whose document was parsed. -/
def ParsedGlb (m' : Mem) (q qo ib : Nat) (inp : Bytes) (P : POpts) (dir sc : Bytes) : Prop :=
  ∃ f, Glb.parseFrame inp = .ok f ∧ Parsed m' q qo (valueSlice inp f.jsonOff (f.jsonOff + f.jsonLen)) P dir sc (Glb.Frame.bin f ib inp P.borrow)

/-- The scratch object for the GLB frame, in a block of its own. -/
structure FrameArg (m : Mem) (fb cb db wb q ib : Nat) (opv bv : Val) (P : POpts) : Prop where
  room : ∃ blk, m fb = some blk ∧ blk.length = 48
  fresh : fb ∉ [cb, db, wb, q, ib, 4096, allocMetaBlockId, extBlockId]
  opts : ∀ ob oo, opv = .ptr ob oo → ob ≠ fb
  base : ∀ b o, bv = .ptr b o → b ≠ fb
  stream : ∀ b o, P.stream = ptrPack (.ptr b o) → o < 4294967296 → b ≠ fb

theorem evIndex1 {e k : Expr} {b o n : Nat} {blk : Block} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr b o)) (hk : EvE Gen.prog ⟨lc, m, false⟩ k (.int IntTy.u64 n))
    (hb : m b = some blk) (hl : o + n ≤ blk.length) : EvE Gen.prog ⟨lc, m, false⟩ (.index e k 1) (.ptr b (o + n)) :=
  EvE.index he hk (by simp [IntTy.u64, ptrAddN, hb, hl])

/-- **T6 (GLB).** For any input bytes the parse ends without undefined
    behaviour, and `TG3_OK` means that the container is well formed and its
    JSON chunk is a document whose model is valid and held by the output. -/
theorem glb_core_ok {cb db wb fb ib bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts}
    (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (F : FrameArg m fb cb db wb q ib opv bv P) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 215 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ ∧
      CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedGlb m' q qo ib inp P dir sc) := by
  obtain ⟨⟨fblk, hfb, hfl⟩, hfn, hfo, hfb', hfs'⟩ := F
  have hil := E.len
  suffices X : World.Wp (fun o s => ∃ r, o = .ret (some (.int IntTy.u32 r)) ∧ CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m s.mem q qo r (fun m' => ParsedGlb m' q qo ib inp P dir sc))
      (frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv])
      m Gen.tg3__parse_glb_core.body by
    obtain ⟨o, s', hx, r, rfl, h⟩ := X
    exact ⟨r, s'.mem, ExS.call_dst (fn := Gen.tg3__parse_glb_core) ha rfl rfl hx, h⟩
  clear ha
  refine World.Goal.seq (ExS.set (EvE.const _)) (World.Goal.seq (ExS.set (EvE.cast (EvE.const _) (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 0) from rfl))) ?_)
  let L := ((frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]).upd 11 .null).upd 12 (.int IntTy.u64 0)
  change World.Wp _ L m _
  refine World.Goal.guard (evLnotPtr (EvE.var (i := 4) (v := .ptr q qo) rfl)) (truthy_boolVal false) (fun h => by cases h) fun _ => ?_
  obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := L) (args := [.var 4]) E.model (EvArgs.cons (EvE.var rfl) EvArgs.nil)
  refine World.Goal.seq x1 ?_
  refine World.Goal.guard (evLnotPtr (EvE.var (i := 6) (v := .ptr ib 0) rfl)) (truthy_boolVal false) (fun h => by cases h) fun _ => ?_
  have E1 := E.initModel w1
  have hfn' := hfn
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hfn'
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hfn'
  have hfb1 : m1 fb = some fblk := (w1.other _ p4).trans hfb
  -- the container
  obtain ⟨s2, x2, hE, hok⟩ := frame_parse_correct m1 ib fb inp fblk E1.input hfb1 hfl (Ne.symm p5) (by omega)
  have E2 : Env6 s2.mem cb db wb q qo ib inp opv P bv bl dir sc := E1.frame hE.other ⟨_, hfb1⟩ hfn hfo hfb' hfs'
  have Xf : World.ExtTo (P.free ≠ 0) m s2.mem := .same ((hE.other _ (Ne.symm p8)).trans (w1.other _ (by have := E.nodup; simp at this; exact Ne.symm this.2.2.2.1.2.2.2)))
  have hqm : ∀ {x}, x = q → s2.mem x = m1 x := fun h => hE.other _ (by rw [h]; exact Ne.symm p4)
  have Ff : Fr [cb, db, wb, fb, allocMetaBlockId, extBlockId] q qo m s2.mem :=
    (Fr.wr w1 (by omega) (by omega)).trans (Fr.of (fun x b hx h => (hE.other x (by simp at h; exact h.2.2.2.1)).trans hx) E1.model
      (by have := E.nodup; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
          exact ⟨Ne.symm this.1.2.2.1, Ne.symm this.2.1.2.1, Ne.symm this.2.2.1.1, Ne.symm p4, this.2.2.2.1.2.2.1, this.2.2.2.1.2.2.2⟩))
  refine World.Goal.seq (ExS.call_dst (d := 13) (f := 2) (fn := Gen.tg3__glb_frame_parse) (args := [.var 6, .var 7, .var 3])
    (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl) (EvArgs.cons (EvE.var (i := 3) rfl) EvArgs.nil))) rfl rfl x2) ?_
  show World.Wp _ (L.upd 13 _) s2.mem _
  cases hp : Glb.parseFrame inp with
  | error e =>
    have hc : code (.error e) = 20 ∨ code (.error e) = 21 ∨ code (.error e) = 22 ∨ code (.error e) = 23 ∨ code (.error e) = 24 := by cases e <;> simp [code]
    generalize hcc : code (.error e) = c at hc
    have hcond : EvE Gen.prog ⟨L.upd 13 (.int IntTy.u32 c), s2.mem, false⟩ (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.var 13)) (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (boolVal true) := by
      refine EvE.bin (EvE.cast (EvE.var (i := 13) (v := .int IntTy.u32 c) rfl) (v := .int IntTy.u32 c) ?_) (EvE.cast (EvE.const _) rfl) ?_ <;>
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
    refine World.Goal.guard hcond (truthy_boolVal true) (fun _ => ?_) fun h => by cases h
    refine ⟨_, _, ExS.seq (glb_error_ok (ev := ev) hc herr (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 13) rfl) EvArgs.nil))) (ExS.ret (EvE.var (i := 13) rfl)),
      ⟨_, rfl⟩, c, rfl, by omega, E2.inv, Ff, fun h => by omega, Xf⟩
  | ok f =>
    obtain ⟨_, hjl, hbn⟩ := Glb.parseFrame_ok_in inp f hp
    refine World.Goal.guard (x := false) (v := boolVal false) (EvE.bin (EvE.cast (EvE.var (i := 13) (v := .int IntTy.u32 0) rfl) (v := .int IntTy.u32 0) rfl) (EvE.cast (EvE.const _) rfl) rfl)
      (truthy_boolVal false) (fun h => by cases h) fun _ => ?_
    have hfr := hok f hp
    have hlv : ∀ x b, m x = some b → ∃ b, s2.mem x = some b := fun x b hb => by
      by_cases hx : x = fb
      · exact ⟨_, hx ▸ hfr⟩
      · obtain ⟨b', g⟩ := w1.live x b hb; exact ⟨b', (hE.other x hx).trans g⟩
    generalize hL2 : L.upd 13 (.int IntTy.u32 (code (.ok f))) = L2
    have g : ∀ i v, L.upd 13 (.int IntTy.u32 0) i = some v → L2 i = some v := fun i v h => by rw [← hL2]; exact h
    have g3 := g 3 (.ptr fb 0) rfl
    have ht4 : (fblk.drop 44).length = 4 := by simp [hfl]
    generalize fblk.drop 44 = t at hfr ht4
    have hbl : (frameBytes f t).length = 48 := by simp [frameBytes, ht4]
    have fld : ∀ k, k ≤ 48 → EvE Gen.prog ⟨L2, s2.mem, false⟩ (.field (.var 3) k) (.ptr fb k) := fun k hk => by
      have := raw_field (a := k) (EvE.var g3) (m := s2.mem) ⟨_, hfr, by omega⟩
      rwa [Nat.zero_add] at this
    have a0 : At s2.mem fb 0 (encodeLE 8 f.jsonOff) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have a8 : At s2.mem fb 8 (encodeLE 8 f.jsonLen) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have a16 : At s2.mem fb 16 (encodeLE 8 f.binOff) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have a24 : At s2.mem fb 24 (encodeLE 8 f.binLen) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have a36 : At s2.mem fb 36 (encodeLE 4 (b2n f.hasBin)) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have a40 : At s2.mem fb 40 (encodeLE 4 (b2n f.is64)) := ⟨_, hfr, by simp [hbl], by simp [frameBytes, List.drop_append, List.take_append, List.take_of_length_le, List.drop_of_length_le]⟩
    have b2 : ∀ b, b2n b < 4294967296 := fun b => by cases b <;> decide
    have tr : ∀ b, truthy (.int IntTy.i32 (b2n b)) = .ok b := fun b => by cases b <;> rfl
    -- the version 3 warning
    refine World.Goal.seq (lc' := L2) (m' := s2.mem) ?_ ?_
    · refine ExS.ite (ld_int IntTy.i32 rfl (fld 40 (by omega)) a40 (b2 _)) (tr _) ?_
      cases f.is64 with
      | false => exact ExS.skip
      | true => exact ExS.sink (EvArgs.cons (EvE.var (g 5 ev rfl)) (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
          (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.un (EvE.const _) rfl) rfl) EvArgs.nil)))))) rfl (by simp only [sinkOk, herr, u32Arg]; rfl)
    -- the binary chunk
    have hbin : ∃ L3 bdv bsz, ExS Gen.prog ⟨L2, s2.mem, false⟩ (.ite (.load (.int IntTy.i32) (.field (.var 3) 36))
        (.seq (.set 11 (.index (.var 6) (.load (.int IntTy.u64) (.field (.var 3) 16)) 1)) (.set 12 (.load (.int IntTy.u64) (.field (.var 3) 24)))) .skip)
        .normal ⟨L3, s2.mem, false⟩ ∧ (∀ i, i ≠ 11 → i ≠ 12 → L3 i = L2 i) ∧ L3 11 = some bdv ∧ L3 12 = some (.int IntTy.u64 bsz) ∧
        BinArg ib inp P.borrow (Glb.Frame.bin f ib inp P.borrow) 1 bdv bsz := by
      have hcnd := ld_int IntTy.i32 rfl (fld 36 (by omega)) a36 (b2 _)
      cases hb : f.hasBin with
      | false =>
        rw [hb] at hcnd
        exact ⟨L2, .null, 0, ExS.ite hcnd rfl ExS.skip, fun _ _ _ => rfl, g 11 _ rfl, g 12 _ rfl, by omega, by omega,
          Or.inr (Or.inl ⟨by simp [Glb.Frame.bin, hb], rfl, rfl⟩)⟩
      | true =>
        rw [hb] at hcnd
        have hbb := hbn hb
        have e1 := evIndex1 (EvE.var (g 6 (.ptr ib 0) rfl)) (ld_u64 (fld 16 (by omega)) a16 (by omega)) E2.input (by omega)
        rw [Nat.zero_add] at e1
        refine ⟨(L2.upd 11 (.ptr ib f.binOff)).upd 12 (.int IntTy.u64 f.binLen), .ptr ib f.binOff, f.binLen, ExS.ite hcnd rfl (ExS.seq (ExS.set e1) (ExS.set
          (ld_u64 (q := fb) (d := 24) ?_ a24 (by omega)))), fun i h1 h2 => by simp [Locals.upd, h1, h2], rfl, rfl, by omega, by omega,
          Or.inr (Or.inr ⟨f.binOff, by simp [Glb.Frame.bin, hb], rfl, rfl, hbb⟩)⟩
        have := raw_field (a := 24) (lc := L2.upd 11 (.ptr ib f.binOff)) (EvE.var (i := 3) g3) (m := s2.mem) ⟨_, hfr, by omega⟩
        rwa [Nat.zero_add] at this
    obtain ⟨L3, bdv, bsz, x3, hk, h11, h12, hB⟩ := hbin
    refine World.Goal.seq x3 ?_
    have k : ∀ i v, i ≠ 11 → i ≠ 12 → L.upd 13 (.int IntTy.u32 0) i = some v → L3 i = some v := fun i v h1 h2 h => (hk i h1 h2).trans (g i v h)
    have fld3 : ∀ k', k' ≤ 48 → EvE Gen.prog ⟨L3, s2.mem, false⟩ (.field (.var 3) k') (.ptr fb k') := fun k' hk' => by
      have := raw_field (a := k') (EvE.var (k 3 (.ptr fb 0) (by omega) (by omega) rfl)) (m := s2.mem) ⟨_, hfr, by omega⟩
      rwa [Nat.zero_add] at this
    have e2 := evIndex1 (EvE.var (k 6 (.ptr ib 0) (by omega) (by omega) rfl)) (ld_u64 (fld3 0 (by omega)) a0 (by omega)) E2.input (by omega)
    rw [Nat.zero_add] at e2
    obtain ⟨r, m3, x4, h1, h2, h3, h4, h5⟩ := text_ok (lc := L3) (i := 13) (ev := ev) (bv := bv) (bl := bl) (wv := .ptr 4096 6763) E2 (hM.same (hqm rfl)) hjl hB herr
      (EvArgs.cons (EvE.var (k 0 _ (by omega) (by omega) rfl)) (EvArgs.cons (EvE.var (k 1 _ (by omega) (by omega) rfl)) (EvArgs.cons (EvE.var (k 2 _ (by omega) (by omega) rfl))
        (EvArgs.cons (EvE.var (k 4 _ (by omega) (by omega) rfl)) (EvArgs.cons (EvE.var (k 5 _ (by omega) (by omega) rfl)) (EvArgs.cons e2
        (EvArgs.cons (ld_u64 (fld3 8 (by omega)) a8 (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var h11) (EvArgs.cons (EvE.var h12)
        (EvArgs.cons (EvE.var (k 8 _ (by omega) (by omega) rfl)) (EvArgs.cons (EvE.var (k 9 _ (by omega) (by omega) rfl)) (EvArgs.cons (EvE.var (k 10 _ (by omega) (by omega) rfl))
        (EvArgs.cons (EvE.const _) EvArgs.nil))))))))))))))
    exact ⟨_, _, ExS.seq x4 (ExS.ret (EvE.var (i := 13) rfl)), r, rfl, h1, h2, Ff.trans (h3.mono (by simp)), fun h => ((h4 h).of hlv).imp fun _ h => ⟨f, hp, h⟩, Xf.trans h5⟩

/-! ### `tg3__parse_auto_core` -/

/-- The input starts with the GLB magic `glTF`. -/
def isGlb (inp : Bytes) : Bool :=
  decide (4 ≤ inp.length) && decide (Glb.byteAt inp 0 = 103) && decide (Glb.byteAt inp 1 = 108) && decide (Glb.byteAt inp 2 = 84) && decide (Glb.byteAt inp 3 = 70)

/-- What `TG3_OK` means for `tg3_parse_auto`. -/
def ParsedAuto (m' : Mem) (q qo ib : Nat) (inp : Bytes) (P : POpts) (dir sc : Bytes) : Prop :=
  if isGlb inp then ParsedGlb m' q qo ib inp P dir sc else Parsed m' q qo inp P dir sc none

theorem magic_ev {ib j c : Nat} {inp : Bytes} (h6 : lc 6 = some (.ptr ib 0)) (hi : m ib = some inp) (hj : j < inp.length) (hj4 : j < 4) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.var 6) (.const (.int IntTy.i32 j)) 1))) (.const (.int IntTy.u32 c)))
      (boolVal (decide (Glb.byteAt inp j = c))) := by
  have hb : Glb.byteAt inp j < 256 := UInt8.toNat_lt _
  have hidx : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 6) (.const (.int IntTy.i32 j)) 1) (.ptr ib j) := by
    have := evIndexPtrSignedExpr lc m false ib 0 inp (.var 6) (.const (.int IntTy.i32 j)) j j 1 (EvE.var h6) (EvE.const _) (by omega)
      (toInt_i32_small j (by omega)) (by omega) hi
    simpa using this
  have hld := evLoadIntAt lc m false _ ib j inp IntTy.u8 1 (Glb.byteAt inp j) hidx rfl hi (by omega) (by simpa using hb) (by
    rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.take_zero]
    simp [Glb.byteAt, encodeLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
  exact EvE.bin (EvE.cast hld (v := .int IntTy.u32 (Glb.byteAt inp j)) (by simp [evalCast, IntTy.u32, IntTy.u8, IntTy.modulus, Nat.mod_eq_of_lt (show Glb.byteAt inp j < 4294967296 by omega)])) (EvE.const _)
    (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])

def magicE (j c : Nat) : Expr := .bin .eq (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.var 6) (.const (.int IntTy.i32 j)) 1))) (.const (.int IntTy.u32 c))

/-- The magic test of `tg3__parse_auto_core`. -/
def isGlbE : Expr :=
  .land (.land (.land (.land (.land (.var 6) (.bin .ge (some IntTy.u64) (.var 7) (.cast IntTy.u64 (.const (.int IntTy.u32 4))))) (magicE 0 103)) (magicE 1 108)) (magicE 2 84)) (magicE 3 70)

theorem isGlb_ev {ib : Nat} {inp : Bytes} (h6 : lc 6 = some (.ptr ib 0)) (h7 : lc 7 = some (.int IntTy.u64 inp.length)) (hi : m ib = some inp)
    (hl : inp.length < 18446744073709551616) : EvE Gen.prog ⟨lc, m, false⟩ isGlbE (boolVal (isGlb inp)) := by
  have hge : EvE Gen.prog ⟨lc, m, false⟩ (.bin .ge (some IntTy.u64) (.var 7) (.cast IntTy.u64 (.const (.int IntTy.u32 4)))) (boolVal (decide (4 ≤ inp.length))) :=
    EvE.bin (EvE.var h7) (EvE.cast (EvE.const _) (v := .int IntTy.u64 4) rfl)
      (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, boolVal])
  have h0 := EvE.land_true (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h6) rfl hge (truthy_boolVal _)
  by_cases h4 : 4 ≤ inp.length
  · unfold isGlb
    exact evLandBool _ _ _ _ _ _ _ (evLandBool _ _ _ _ _ _ _ (evLandBool _ _ _ _ _ _ _ (evLandBool _ _ _ _ _ _ _ h0
      (magic_ev (j := 0) (c := 103) h6 hi (by omega) (by omega))) (magic_ev (j := 1) (c := 108) h6 hi (by omega) (by omega)))
      (magic_ev (j := 2) (c := 84) h6 hi (by omega) (by omega))) (magic_ev (j := 3) (c := 70) h6 hi (by omega) (by omega))
  · have : isGlb inp = false := by simp [isGlb, h4]
    rw [this]
    rw [show decide (4 ≤ inp.length) = false by simp [h4]] at h0
    exact EvE.land_false (EvE.land_false (EvE.land_false (EvE.land_false h0 rfl) rfl) rfl) rfl

theorem isGlb_null (h6 : lc 6 = some .null) : EvE Gen.prog ⟨lc, m, false⟩ isGlbE (boolVal false) :=
  EvE.land_false (EvE.land_false (EvE.land_false (EvE.land_false (EvE.land_false (EvE.var h6) rfl) rfl) rfl) rfl) rfl

/-- **T6 (auto).** `tg3_parse_auto` picks the GLB parser for inputs that start
    with `glTF` and the JSON parser for all others. -/
theorem auto_core_ok {cb db wb fb ib bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts}
    (E : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (F : FrameArg m fb cb db wb q ib opv bv P) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 216 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ ∧
      CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedAuto m' q qo ib inp P dir sc) := by
  have hil := E.len
  suffices X : World.Wp (fun o s => ∃ r, o = .ret (some (.int IntTy.u32 r)) ∧ CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m s.mem q qo r (fun m' => ParsedAuto m' q qo ib inp P dir sc))
      (frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv])
      m Gen.tg3__parse_auto_core.body by
    obtain ⟨o, s', hx, r, rfl, h⟩ := X
    exact ⟨r, s'.mem, ExS.call_dst (fn := Gen.tg3__parse_auto_core) ha rfl rfl hx, h⟩
  clear ha
  let L := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]
  change World.Wp _ L m _
  have hc := isGlb_ev (lc := L) (m := m) (ib := ib) (inp := inp) rfl rfl E.input (by omega)
  refine World.Goal.guard hc (truthy_boolVal _) (fun hg => ?_) fun hg => ?_
  · obtain ⟨r, m1, x1, h1, h2, h3, h4, h5⟩ := glb_core_ok (lc := L) (i := 11) (ev := ev) (bv := bv) (bl := bl) E F herr
      (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl) (EvArgs.cons (EvE.var (i := 2) rfl) (EvArgs.cons (EvE.var (i := 3) rfl)
        (EvArgs.cons (EvE.var (i := 4) rfl) (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl)
        (EvArgs.cons (EvE.var (i := 8) rfl) (EvArgs.cons (EvE.var (i := 9) rfl) (EvArgs.cons (EvE.var (i := 10) rfl) EvArgs.nil)))))))))))
    exact ⟨_, _, ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 4) (v := .ptr q qo) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x1 (ExS.ret (EvE.var (i := 11) rfl))),
      ⟨_, rfl⟩, r, rfl, h1, h2, h3, fun h => (h4 h).imp fun _ h => by simpa [ParsedAuto, hg] using h, h5⟩
  · obtain ⟨r, m1, x1, h1, h2, h3, h4, h5⟩ := json_core_ok (lc := L) (i := 11) (jo := 0) (jl := inp.length) (ev := ev) (bv := bv) (bl := bl) E (by omega) herr
      (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl) (EvArgs.cons (EvE.var (i := 2) rfl)
        (EvArgs.cons (EvE.var (i := 4) rfl) (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl)
        (EvArgs.cons (EvE.var (i := 8) rfl) (EvArgs.cons (EvE.var (i := 9) rfl) (EvArgs.cons (EvE.var (i := 10) rfl) EvArgs.nil))))))))))
    exact ⟨_, _, ExS.seq x1 (ExS.ret (EvE.var (i := 11) rfl)), r, rfl, h1, h2, h3.mono (by simp), fun h => (h4 h).imp fun _ this => by
      rw [valueSlice_all] at this
      simpa [ParsedAuto, hg] using this, h5⟩

/-- Without a model struct nothing is written. -/
theorem auto_core_no_model {ib i n : Nat} {inp : Bytes} {dv v0 v1 v2 v3 v5 v8 v9 v10 : Val}
    (hd : dv = .null ∨ dv = .ptr ib 0 ∧ m ib = some inp ∧ n = inp.length ∧ inp.length < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [v0, v1, v2, v3, .null, v5, dv, .int IntTy.u64 n, v8, v9, v10]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 216 args) .normal ⟨lc.upd i (.int IntTy.u32 10), m, false⟩ := by
  have hc : ∃ b, EvE Gen.prog ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [v0, v1, v2, v3, .null, v5, dv, .int IntTy.u64 n, v8, v9, v10], m, false⟩ isGlbE (boolVal b) := by
    rcases hd with rfl | ⟨rfl, h1, rfl, h2⟩
    · exact ⟨_, isGlb_null rfl⟩
    · exact ⟨_, isGlb_ev rfl rfl h1 h2⟩
  obtain ⟨b, hc⟩ := hc
  cases b with
  | true =>
    exact ExS.call_dst (fn := Gen.tg3__parse_auto_core) ha rfl rfl (ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true)
      (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 4) rfl)) (truthy_boolVal true)
        (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 10) from rfl)))))))
  | false =>
    exact ExS.call_dst (fn := Gen.tg3__parse_auto_core) ha rfl rfl (ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip)
      (ExS.seq (json_core_no_model (i := 11) (vs := [v0, v1, v2, .null, v5, dv, .int IntTy.u64 n, v8, v9, v10]) rfl rfl
        (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl) (EvArgs.cons (EvE.var (i := 2) rfl) (EvArgs.cons (EvE.var (i := 4) rfl)
        (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl) (EvArgs.cons (EvE.var (i := 8) rfl)
        (EvArgs.cons (EvE.var (i := 9) rfl) (EvArgs.cons (EvE.var (i := 10) rfl) EvArgs.nil))))))))))) (ExS.ret (EvE.var (i := 11) rfl))))

/-- Without data the model is reset and the call fails. -/
theorem auto_core_no_data {i : Nat} {v0 v1 v2 v3 v5 v7 v8 v9 v10 : Val} (hq : Room m q (qo + 536))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [v0, v1, v2, v3, .ptr q qo, v5, .null, v7, v8, v9, v10]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 216 args) .normal ⟨lc.upd i (.int IntTy.u32 10), m', false⟩ ∧
      Wr q qo 536 m m' ∧ World.ModelInit 0 q qo m' := by
  obtain ⟨m1, x1, w1, hM⟩ := json_core_no_data (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [v0, v1, v2, v3, .ptr q qo, v5, .null, v7, v8, v9, v10])
    (i := 11) (vs := [v0, v1, v2, .ptr q qo, v5, .null, v7, v8, v9, v10]) rfl rfl rfl hq
    (EvArgs.cons (EvE.var (i := 0) rfl) (EvArgs.cons (EvE.var (i := 1) rfl) (EvArgs.cons (EvE.var (i := 2) rfl) (EvArgs.cons (EvE.var (i := 4) rfl)
    (EvArgs.cons (EvE.var (i := 5) rfl) (EvArgs.cons (EvE.var (i := 6) rfl) (EvArgs.cons (EvE.var (i := 7) rfl) (EvArgs.cons (EvE.var (i := 8) rfl)
    (EvArgs.cons (EvE.var (i := 9) rfl) (EvArgs.cons (EvE.var (i := 10) rfl) EvArgs.nil))))))))))
  exact ⟨m1, ExS.call_dst (fn := Gen.tg3__parse_auto_core) ha rfl rfl (ExS.seq (ExS.ite (bc := false) (isGlb_null rfl) (truthy_boolVal false) ExS.skip)
    (ExS.seq x1 (ExS.ret (EvE.var (i := 11) rfl)))), w1, hM⟩

/-! ### The guarantees of `TG3_OK` -/

/-- With index and range validation on, as in the default options, a parsed
    model is `WellFormedSafe`. -/
theorem Parsed.safe {src dir sc : Bytes} {P : POpts} {bin : Bin} (h : Parsed m q qo src P dir sc bin) (hi : P.indices ≠ 0) (hr : P.ranges ≠ 0) :
    ∃ doc mo, parseDocument P.f32 src = some doc ∧ ParsesP P dir sc bin doc mo ∧ Validate.WellFormedSafe mo ∧ World.ModelC q qo mo m := by
  obtain ⟨doc, mo, ap, A, mblk, h1, h2, h3, _, _, h6, _⟩ := h
  refine ⟨doc, mo, h1, h2, ?_, h6⟩
  unfold Validate.validate POpts.vo at h3
  unfold Validate.WellFormedSafe
  revert h3
  cases Validate.indicesOk mo <;> cases Validate.rangesOk mo <;> simp [hi, hr]

/-- In strict mode it is `WellFormedStrict` as well. -/
theorem Parsed.strict {src dir sc : Bytes} {P : POpts} {bin : Bin} (h : Parsed m q qo src P dir sc bin) (hi : P.indices ≠ 0) (hr : P.ranges ≠ 0) (hs : P.strict = 1) :
    ∃ doc mo, parseDocument P.f32 src = some doc ∧ ParsesP P dir sc bin doc mo ∧ Validate.WellFormedStrict mo ∧ World.ModelC q qo mo m := by
  obtain ⟨doc, mo, ap, A, mblk, h1, h2, h3, _, _, h6, _⟩ := h
  refine ⟨doc, mo, h1, h2, ?_, h6⟩
  unfold Validate.validate POpts.vo at h3
  unfold Validate.WellFormedStrict Validate.WellFormedSafe
  revert h3
  cases Validate.indicesOk mo <;> cases Validate.rangesOk mo <;> cases Validate.specOk mo <;> simp [hi, hr, hs]

/-! ### The data of the buffers -/

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {xs : List β}, l.mapM f = some xs → ∀ x ∈ xs, ∃ a ∈ l, f a = some x
  | [], xs, h => by simp at h; simp [h]
  | a :: l, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨b, hb, e⟩ := mapM_mem h2 x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

theorem buffer_owned {bin : Bin} {f : Bytes → Option Bytes} {i : Nat} {v : Value} {b : Buffer} (hb : ∀ ck, bin = some (some ck) → ck.loan = none)
    (h : FromJson.buffer bin f i v = some b) : ∃ bs, b.data = .bytes bs ∧ b.dataCount = bs.length.toUInt64 := by
  unfold FromJson.buffer at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, uri, _, bl, _, h⟩ := h
  split at h
  · split at h
    · split at h
      · rename_i ck
        split at h
        · cases h
        · cases h
          refine ⟨ck.bytes.take bl.toNat, by simp [Chunk.data, hb ck rfl], ?_⟩
          rw [List.length_take, Nat.min_eq_left (by omega)]; simp
      · cases h
    · cases h; exact ⟨[], rfl, rfl⟩
  · split at h
    · split at h
      · cases h; exact ⟨_, rfl, rfl⟩
      · split at h
        · cases h
        · cases h; exact ⟨[], rfl, rfl⟩
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl, rfl⟩
        · cases h
      · cases h

/-- The buffers of a model are those of the `buffers` section. -/
theorem fromJson_buffers {bin : Bin} {files : Files} {req : Bool} {doc : Value} {mo : Model}
    (h : fromJson bin files req doc = some mo) : sectionIdx (fun i => FromJson.buffer bin (files i) i) doc "buffers" = some mo.buffers := by
  unfold fromJson at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    iterate 3 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xB, hB, h⟩ := Option.bind_eq_some_iff.1 h
    iterate 15 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h; exact hB
  · split at h
    · simp at h
    · simp only [Option.bind_some] at h
      iterate 3 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨xB, hB, h⟩ := Option.bind_eq_some_iff.1 h
      iterate 15 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h; exact hB

/-- Unless the BIN chunk is on loan, every buffer has its bytes in the memory
    of the model, `data.count` of them. -/
theorem fromJson_owned {bin : Bin} {files : Files} {req : Bool} {doc : Value} {mo : Model} (hb : ∀ ck, bin = some (some ck) → ck.loan = none)
    (h : fromJson bin files req doc = some mo) : ∀ b ∈ mo.buffers, ∃ bs, b.data = .bytes bs ∧ b.dataCount = bs.length.toUInt64 := by
  have hs := fromJson_buffers h
  intro b hx
  obtain ⟨⟨v, i⟩, _, e⟩ := mapM_mem hs b hx
  dsimp only at e
  split at e
  · exact buffer_owned hb e
  · cases e

theorem glb_owned {f : Glb.Frame} {ib : Nat} {inp : Bytes} : ∀ ck, Glb.Frame.bin f ib inp 0 = some (some ck) → ck.loan = none := fun ck h => by
  unfold Glb.Frame.bin at h
  split at h
  · cases h; rfl
  · cases h

/-- What a caller can rely on without `borrow_input_buffers`: each buffer of
    the model is `data.count` bytes at `data.data`, or empty. With `Kept` this
    remains true after the input is released. -/
theorem ParsedAuto.data {ib : Nat} {inp dir sc : Bytes} {P : POpts} (h : ParsedAuto m q qo ib inp P dir sc) (hb : P.borrow = 0) :
    ∃ mo, World.ModelC q qo mo m ∧ ∀ b ∈ mo.buffers, ∃ bs, b.data = .bytes bs ∧ b.dataCount = bs.length.toUInt64 := by
  have key : ∀ {src bin}, Parsed m q qo src P dir sc bin → (∀ ck, bin = some (some ck) → ck.loan = none) →
      ∃ mo, World.ModelC q qo mo m ∧ ∀ b ∈ mo.buffers, ∃ bs, b.data = .bytes bs ∧ b.dataCount = bs.length.toUInt64 := by
    rintro src bin ⟨doc, mo, _, _, _, _, ⟨files, _, _, h2⟩, _, _, _, h6, _⟩ hl
    exact ⟨mo, h6, fromJson_owned hl h2⟩
  unfold ParsedAuto at h
  split at h
  · obtain ⟨f, _, h⟩ := h
    rw [hb] at h
    exact key h glb_owned
  · exact key h fun _ h => by cases h

/-- Without `borrow_input_buffers` it does not matter where the input was, and
    a script delivers the files of its later parts. -/
theorem ParsedAuto.move {ib ib' j : Nat} {inp dir sc : Bytes} {P : POpts} (h : ParsedAuto m q qo ib inp P dir (scriptAt sc j)) (hb : P.borrow = 0) :
    ParsedAuto m q qo ib' inp P dir sc := by
  have key : ∀ {src bin}, Parsed m q qo src P dir (scriptAt sc j) bin → Parsed m q qo src P dir sc bin := by
    rintro src bin ⟨doc, mo, ap, A, mblk, h1, ⟨files, f1, f2, f3⟩, h⟩
    exact ⟨doc, mo, ap, A, mblk, h1, ⟨files, f1, fun i u d hd => by obtain ⟨k, e⟩ := f2 i u d hd; exact ⟨j + k, by rw [← scriptAt_add]; exact e⟩, f3⟩, h⟩
  unfold ParsedAuto at h ⊢
  split
  · rename_i hg
    rw [ite_eq_left hg] at h
    obtain ⟨f, h1, h⟩ := h
    refine ⟨f, h1, ?_⟩
    have e : Glb.Frame.bin f ib' inp P.borrow = Glb.Frame.bin f ib inp P.borrow := by simp [Glb.Frame.bin, chunkAt, hb]
    rw [e]; exact key h
  · rename_i hg
    rw [ite_eq_right hg] at h
    exact key h

/-! ### The assumptions can be met -/

/-- The memory of a caller: input, scratch objects with arbitrary contents, the
    output struct, options `ob`, an allocator with `rm` bytes left, a base
    directory, a table of stream callbacks and the script `sc`. -/
def callerMem (inp ob : Bytes) (rm : Nat) (dir tab sc : Bytes) : Mem := fun b =>
  if b = 0 then some inp
  else if b = 1 then some (List.replicate 4416 0x11)
  else if b = 2 then some (List.replicate 24 0x11)
  else if b = 3 then some (List.replicate 312 0x11)
  else if b = 4 then some (List.replicate 48 0x11)
  else if b = 5 then some (List.replicate 536 0x11)
  else if b = 6 then some ob
  else if b = allocMetaBlockId then some (encodeLE 8 5000 ++ encodeLE 8 rm)
  else if b = 4096 then some Gen.literals
  else if b = 7 then some dir
  else if b = 8 then some tab
  else if b = extBlockId then some (extMk [] sc) else none

/-- `T6` is not vacuous: every input below 4 GiB, with null options or with
    options that `OptB` describes, meets the assumptions, for every base
    directory and every behaviour `sc` of the callbacks. -/
theorem callerMem_env {inp ob dir tab sc : Bytes} {rm : Nat} {opv : Val} {P : POpts} (hl : inp.length < 4294967296) (hr : rm < 18446744073709551616)
    (ho : opv = .null ∧ P = .default ∨ opv = .ptr 6 0 ∧ OptB ob P) (hb : P.budget < 4294967296) (hd : dir.length < 4294967296)
    (ht : tab.length = 128) (hs : P.stream = 0 ∨ P.stream = ptrPack (.ptr 8 0)) :
    Env6 (callerMem inp ob rm dir tab sc) 1 2 3 5 0 0 inp opv P (.ptr 7 0) dir.length dir sc ∧
      FrameArg (callerMem inp ob rm dir tab sc) 4 1 2 3 5 0 opv (.ptr 7 0) P := by
  refine ⟨⟨?_, by simp [callerMem, allocMetaBlockId], ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, rfl, hl, ?_, hb,
    ⟨[], by simp [callerMem, allocMetaBlockId, extBlockId], by simp⟩, Or.inr ⟨7, 0, dir, rfl, by simp [allocMetaBlockId, extBlockId], by omega, rfl, by omega⟩, hd,
    Or.inr ⟨7, 0, dir, rfl, rfl, by simp⟩,
    ?_, by simp [allocMetaBlockId, extBlockId]⟩, ⟨⟨_, rfl, by simp⟩, by simp [allocMetaBlockId, extBlockId], ?_, fun b o h => by cases h; omega, fun b o h ho => ?_⟩⟩
  · refine ⟨5000, rm, ?_, by omega, fun k h1 h2 => ?_⟩
    · simp [readAllocMeta, callerMem, allocMetaBlockId, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, decodeLE_encodeLE, Nat.mod_eq_of_lt hr]
    · unfold callerMem extBlockId
      repeat rw [if_neg (by omega)]
  · rcases ho with h | ⟨rfl, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨6, 0, ob, rfl, by omega, ⟨ob, rfl, by simp, by simp⟩, h, by simp [allocMetaBlockId, extBlockId]⟩
  · rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr ⟨8, 0, h, Or.inr ⟨8, 0, tab, rfl, by simp [allocMetaBlockId, extBlockId], by omega, by simp [callerMem, allocMetaBlockId], by omega⟩⟩
  · rintro b o h rfl
    rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases h
  · have e : (8 : Nat) = b ∨ ptrPack (.ptr b o) = 0 := by
      rcases hs with h' | h'
      · exact Or.inr (h.symm.trans h')
      · rw [h'] at h; simp only [ptrPack] at h; omega
    rcases e with rfl | e
    · decide
    · simp only [ptrPack] at e; omega

end GlTF.C.Proofs
