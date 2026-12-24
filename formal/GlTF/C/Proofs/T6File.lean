/-
  T6: `tg3__parse_file_core` (247), the body of `tg3_parse_file`: read the
  file through the caller's `read_file`, parse it with `tg3__parse_auto_core`,
  release it through `free_file`.
-/
import GlTF.C.Proofs.T6Parse
import GlTF.C.Proofs.ErrParse

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Alloc
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q qo : Nat} {lc : Locals} {args : List Expr} {S : List Nat}

/-- The blocks that the parse writes. -/
def fileW (cb db wb fb lb q : Nat) : List Nat := [cb, db, wb, fb, lb, q, allocMetaBlockId, extBlockId]

/-- What the caller of the core provides: five scratch objects, the output
    model, options, and the NUL-terminated file name `path` of `n` bytes. The callbacks
    have the files `os` open and will behave as the script `sc` says. -/
structure EnvF (m : Mem) (cb db wb fb lb q qo : Nat) (opv : Val) (P : POpts) (nv : Val) (n : Nat) (path : Bytes) (os : List Nat) (sc : Bytes) : Prop where
  inv : AllocInv m
  lit : m 4096 = some Gen.literals
  ctx : Room m cb 4416
  doc : Room m db 24
  work : Room m wb 312
  frame : ∃ b, m fb = some b ∧ b.length = 48
  file : Room m lb 16
  model : Room m q (qo + 536)
  opts : ∃ ob oo bs, opv = .ptr ob oo ∧ ob < 4294967296 ∧ At m ob oo bs ∧ OptB bs P ∧ ob ∉ fileW cb db wb fb lb q
  budget : P.budget < 4294967296
  ext : m extBlockId = some (extMk os sc)
  open32 : os.length < 4294967296
  name : ∃ b o blk, nv = .ptr b o ∧ b ∉ fileW cb db wb fb lb q ∧ o < 4294967296 ∧ m b = some blk ∧
    path.length = n ∧ o + n + 1 ≤ blk.length ∧ (blk.drop o).take (n + 1) = path ++ [0]
  name32 : n < 4294967296
  stream : P.stream = 0 ∨ ∃ b o, P.stream = ptrPack (.ptr b o) ∧ b < 4294967296 ∧ RoArg m (fileW cb db wb fb lb q) (.ptr b o) 128
  nodup : (4096 :: fileW cb db wb fb lb q).Nodup
  /-- the options are a copy that nothing else shares; the core writes to it -/
  own : ∀ ob oo, opv = .ptr ob oo → ob ≠ 4096 ∧ (∀ b o, nv = .ptr b o → b ≠ ob) ∧
    ∀ b o, P.stream = ptrPack (.ptr b o) → o < 4294967296 → b ≠ ob

/-- What `TG3_OK` means for `tg3_parse_file`: the first call of `read_file`,
    for `path`, gave a file. The model comes from its bytes, borrows nothing
    from them, and the external buffers are relative to the directory of `path`. -/
def ParsedFile (m' : Mem) (q qo : Nat) (path sc : Bytes) (P : POpts) : Prop :=
  P.read ≠ 0 ∧ ∃ inp, fileOf sc path = some inp ∧ ParsedAuto m' q qo 0 inp { P with borrow := 0 } (dirOf path) sc

theorem file_core_no_model {i : Nat} {vs : List Val} (hl : vs.length = 10) (h5 : vs[5]? = some .null) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 247 args) .normal ⟨lc.upd i (.int IntTy.u32 1), m, false⟩ := by
  match vs, hl, h5 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], _, h5 =>
    cases h5
    exact ExS.call_dst (fn := Gen.tg3__parse_file_core) ha rfl rfl
      (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 5) rfl)) (truthy_boolVal true)
        (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 1) from rfl)))))

/-- Without a file name the model is reset and the call fails. -/
theorem file_core_no_name {i : Nat} {vs : List Val} (hl : vs.length = 10) (h5 : vs[5]? = some (.ptr q qo)) (h7 : vs[7]? = some .null) {ob oo : Nat} (h9 : vs[9]? = some (.ptr ob oo))
    (hq : Room m q (qo + 536)) (ho : Room m ob (oo + 208 + 4)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) :
    ∃ m1 m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 247 args) .normal ⟨lc.upd i (.int IntTy.u32 1), m', false⟩ ∧
      Wr ob (oo + 208) 4 m m1 ∧ Wr q qo 536 m1 m' ∧ World.ModelInit 0 q qo m' := by
  match vs, hl, h5, h7, h9 with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], _, h5, h7, h9 =>
    cases h5; cases h7; cases h9
    obtain ⟨m0, x0, w0, _⟩ := raw_i32 (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v0, v1, v2, v3, v4, .ptr q qo, v6, .null, v8, .ptr ob oo]) (v := 0) ho
      (raw_field (a := 208) (EvE.var (i := 9) rfl) (ho.le (by omega))) (EvE.const (.int IntTy.i32 0))
    obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [v0, v1, v2, v3, v4, .ptr q qo, v6, .null, v8, .ptr ob oo])
      (args := [.var 5]) (w0.has hq) (EvArgs.cons (EvE.var rfl) EvArgs.nil)
    exact ⟨m0, m1, ExS.call_dst (fn := Gen.tg3__parse_file_core) ha rfl rfl
      (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 5) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x0 (ExS.seq x1
        (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 7) rfl)) (truthy_boolVal true)
          (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 1) from rfl)))))))), w0, w1, hM⟩

theorem ld_raw {e : Expr} {d v : Nat} (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q d)) (h : At m q d (encodeLE 8 v)) (hv : v < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr e) (ptrUnpack v) := by
  obtain ⟨b, h1, h2, h3⟩ := h
  exact evLoadPtrRaw he h1 ⟨by simpa using h2, by simpa using h3, hv⟩

theorem sink_lit {ev : Val} {i c p : Nat} (herr : errArg ev = true) (h : lc i = some ev) (hc : c < 2147483648 := by omega) :
    ExS Gen.prog ⟨lc, m, false⟩ (.sink [.var i, .cast IntTy.u32 (.const (.int IntTy.i32 2)), .cast IntTy.u32 (.const (.int IntTy.i32 c)), .const (.ptr 4096 p), .const .null,
      .cast IntTy.i64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))]) .normal ⟨lc, m, false⟩ := by
  have h1 : evalCast IntTy.u32 (.int IntTy.i32 c) = .ok (.int IntTy.u32 c) := vfree_cast_u32_i32 c hc
  have h2 : c < 4294967296 := by omega
  exact ExS.sink (EvArgs.cons (EvE.var h) (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.cast (EvE.const _) h1)
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.un (EvE.const _) rfl) rfl) EvArgs.nil)))))) rfl
    (by simp only [sinkOk, herr, u32Arg, h2, decide_true]; rfl)

/-- What follows the store to `borrow_input_buffers`. -/
def fileRest : Stmt := match Gen.tg3__parse_file_core.body with
  | .seq _ (.seq _ r) => r
  | _ => .skip

theorem file_rest_ok {cb db wb fb lb n : Nat} {opv ev nv : Val} {P : POpts} {os : List Nat} {path sc : Bytes}
    (E : EnvF m cb db wb fb lb q qo opv P nv n path os sc) (herr : errArg ev = true) (hbor : P.borrow = 0) :
    World.Wp (fun o s => ∃ r, o = .ret (some (.int IntTy.u32 r)) ∧
        CorePost P [cb, db, wb, fb, lb, allocMetaBlockId, extBlockId] m s.mem q qo r (fun m' => P.read ≠ 0 ∧ ∃ inp, fileOf sc path = some inp ∧ ParsedAuto m' q qo 0 inp P (dirOf path) sc))
      (frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr lb 0, .ptr q qo, ev, nv, .int IntTy.u32 n, opv])
      m fileRest := by
  let S7 := [cb, db, wb, fb, lb, allocMetaBlockId, extBlockId]
  let Q : Mem → Prop := fun m' => P.read ≠ 0 ∧ ∃ inp, fileOf sc path = some inp ∧ ParsedAuto m' q qo 0 inp P (dirOf path) sc
  change World.Wp (fun o s => ∃ r, o = .ret (some (.int IntTy.u32 r)) ∧ CorePost P S7 m s.mem q qo r Q) _ m fileRest
  unfold fileRest Gen.tg3__parse_file_core
  obtain ⟨hI, hlit, hRc, hRd, hRw, ⟨fblk, hfb, hfl⟩, hRl, hRq, ⟨ob, oo, bs, rfl, hob, oB, hB, hobW⟩, hbud, hext, hos, ⟨nb, no, nblk, rfl, hnW, hno, hnb, hpl, hnl, hpz⟩, hn32, hstr, hnd, _⟩ := E
  have hnd' := hnd
  simp only [fileW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd'
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b2, b3, b4, b5, b6, b7, b8⟩, ⟨c3, c4, c5, c6, c7, c8⟩, ⟨d4, d5, d6, d7, d8⟩, ⟨e5, e6, e7, e8⟩, ⟨f6, f7, f8⟩, ⟨g7, g8⟩, h8⟩ := hnd'
  generalize hL : frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr lb 0, .ptr q qo, ev, .ptr nb no, .int IntTy.u32 n, .ptr ob oo] = L
  have l0 : L 0 = some (.ptr cb 0) := by rw [← hL]; rfl
  have l1 : L 1 = some (.ptr db 0) := by rw [← hL]; rfl
  have l2 : L 2 = some (.ptr wb 0) := by rw [← hL]; rfl
  have l3 : L 3 = some (.ptr fb 0) := by rw [← hL]; rfl
  have l4 : L 4 = some (.ptr lb 0) := by rw [← hL]; rfl
  have l5 : L 5 = some (.ptr q qo) := by rw [← hL]; rfl
  have l6 : L 6 = some ev := by rw [← hL]; rfl
  have l7 : L 7 = some (.ptr nb no) := by rw [← hL]; rfl
  have l8 : L 8 = some (.int IntTy.u32 n) := by rw [← hL]; rfl
  have l9 : L 9 = some (.ptr ob oo) := by rw [← hL]; rfl
  clear hL
  simp only [fileW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hobW hnW
  have hSq : q ∉ S7 := by simp [S7]; exact ⟨Ne.symm b6, Ne.symm c6, Ne.symm d6, Ne.symm e6, Ne.symm f6, g7, g8⟩
  obtain ⟨m1, x1, w1, hM⟩ := model_init_raw (lc := L) (args := [.var 5]) hRq (EvArgs.cons (EvE.var l5) EvArgs.nil)
  refine World.Goal.seq x1 ?_
  refine World.Goal.guard (evLnotPtr (EvE.var l7)) (truthy_boolVal false) (fun h => by cases h) fun _ => ?_
  have oB1 := w1.at oB (Or.inl hobW.2.2.2.2.2.1)
  have hbl := hB.len
  have ev8 : ∀ {l : Locals} {mm : Mem} {a : Nat}, l 9 = some (.ptr ob oo) → At mm ob oo bs → a ≤ 160 → EvE Gen.prog ⟨l, mm, false⟩ (.field (.field (.var 9) 64) a) (.ptr ob (oo + (64 + a))) :=
    fun {l mm a} h h1 h2 => by
      obtain ⟨b, g1, g2, _⟩ := h1
      have := raw_field (a := a) (raw_field (a := 64) (EvE.var h) ⟨b, g1, by omega⟩) ⟨b, g1, by omega⟩
      rwa [Nat.add_assoc] at this
  have F1 : Fr S7 q qo m m1 := Fr.wr w1 (by omega) (by omega)
  have X1 : m1 extBlockId = m extBlockId := w1.other _ (Ne.symm g8)
  have I1 : AllocInv m1 := w1.inv g7 hI
  have hrd := ld_raw (ev8 (a := 8) l9 oB1 (by omega)) (oB1.sub8 hB.read) hB.read.2.2
  refine World.Goal.guardT (te_ptrRaw hrd).lnot (fun h => ?_) fun h => ?_
  · -- no `read_file`
    exact ⟨_, _, ExS.seq (sink_lit herr l6) (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 61) from rfl))), ⟨_, rfl⟩,
      61, rfl, by omega, I1, F1, fun h => by omega, .same X1⟩
  have hread : P.read ≠ 0 := Classical.not_not.1 h
  -- the file object
  have R1 : Room m1 lb 16 := hRl.same (w1.other _ f6)
  have fl : ∀ {l : Locals} {mm : Mem} {k : Nat}, l 4 = some (.ptr lb 0) → Room mm lb 16 → k ≤ 16 → EvE Gen.prog ⟨l, mm, false⟩ (.field (.var 4) k) (.ptr lb k) :=
    fun {l mm k} h h1 h2 => by have := raw_field (a := k) (EvE.var h) (h1.le (by omega)); rwa [Nat.zero_add] at this
  obtain ⟨m2, x2, w2, _⟩ := raw_ptr (lc := L) (d := 0) (vE := .const .null) (R1.le (by omega)) (fl (k := 0) l4 R1 (by omega)) (EvE.const _)
  refine World.Goal.seq x2 ?_
  have R2 := w2.has R1
  obtain ⟨m3, x3, w3, _⟩ := raw_u64 (lc := L) (d := 8) (v := 0) R2 (fl (k := 8) l4 R2 (by omega)) World.ev0u64
  refine World.Goal.seq x3 ?_
  obtain ⟨c, hc, hcl⟩ := w3.has R2
  have k31 : ∀ x, x ≠ lb → m3 x = m1 x := fun x hx => (w3.other x hx).trans (w2.other x hx)
  have k3 : ∀ x, x ≠ lb → x ≠ q → m3 x = m x := fun x h1 h2 => (k31 x h1).trans (w1.other x h2)
  have I3 : AllocInv m3 := w3.inv f7 (w2.inv f7 I1)
  have X3 : m3 extBlockId = some (extMk os sc) := (k3 _ (Ne.symm f8) (Ne.symm g8)).trans hext
  have N3 : m3 nb = some nblk := (k3 _ hnW.2.2.2.2.1 hnW.2.2.2.2.2.1).trans hnb
  have oB3 : At m3 ob oo bs := oB1.same (k31 _ hobW.2.2.2.2.1)
  have live3 : ∀ x b, m x = some b → ∃ b, m3 x = some b := fun x b hb => by
    obtain ⟨b1, g⟩ := w1.live x b hb
    by_cases hx : x = lb
    · exact ⟨c, hx ▸ hc⟩
    · exact ⟨b1, (k31 x hx).trans g⟩
  -- the call of `read_file`
  obtain ⟨rb, ro, hrp⟩ := ptrUnpack_ne hread
  have erd := ld_raw (ev8 (a := 8) l9 oB3 (by omega)) (oB3.sub8 hB.read) hB.read.2.2
  rw [hrp] at erd
  have R3 : Room m3 lb 16 := ⟨c, hc, hcl⟩
  obtain ⟨r, m4, hstep, hr, hres⟩ := extStep_read (fb := rb) (fo := ro) (q := lb) (d := 0) (b := nb) (o := no) (path := path) (t := IntTy.u32) X3 hos hc (by omega) f7 N3 (by omega)
    (by rw [hpl]; exact hpz)
  rw [hpl] at hstep
  refine World.Goal.seq (ExS.ext (dst := some 11) (EvArgs.cons erd (EvArgs.cons (fl (k := 0) l4 R3 (by omega)) (EvArgs.cons (fl (k := 8) l4 R3 (by omega))
    (EvArgs.cons (EvE.var l7) (EvArgs.cons (EvE.var l8) EvArgs.nil))))) rfl hstep) ?_
  change World.Wp _ (L.upd 11 (.int IntTy.i32 r)) m4 _
  generalize hL4 : L.upd 11 (.int IntTy.i32 r) = M
  have u : ∀ i v, i ≠ 11 → L i = some v → M i = some v := fun i v h h' => by rw [← hL4]; simp [Locals.upd, h, h']
  have t11 : TE ⟨M, m4, false⟩ (.var 11) (r ≠ 0) := ⟨_, _, EvE.var (by rw [← hL4]; simp [Locals.upd]; rfl), World.truthy_i32 _, by simp⟩
  clear hL4 hstep
  have hsk : ∃ k, scriptNext sc = scriptAt sc k := ⟨1, rfl⟩
  generalize hs' : scriptNext sc = s' at hsk hres
  rcases hres with ⟨pv, nv, h1, h2, h3, rfl⟩ | ⟨hr0, id, ma, inp, hal, hdat, hdl, hol, rfl⟩
  · -- the file was not read
    have hcl1 : (splice c 0 pv).length = c.length := splice_length _ _ _ (by omega)
    have hcl2 : (outs c 0 pv nv).length = c.length := (splice_length _ _ _ (by omega)).trans hcl1
    obtain ⟨p, hp1, hp2, hp3⟩ := fld_put (c := c) (d := 0) h1 (by omega)
    have hp4 : Fld (outs c 0 pv nv) 0 p := fld_scratch hp3 (by omega) (Or.inl (by omega))
    have hm4 : ((m3.upd lb (outs c 0 pv nv)).upd extBlockId (extMk os s')) lb = some (outs c 0 pv nv) := by simp [Mem.upd, f8]
    have hld : EvE Gen.prog ⟨M, _, false⟩ (.load .ptr (.field (.var 4) 0)) (ptrUnpack p) :=
      evLoadPtrRaw (fl (k := 0) (u 4 _ (by omega) l4) ⟨_, hm4, by omega⟩ (by omega)) hm4 hp4
    refine World.Goal.guardT (TE.lor t11.lnot fun _ => (te_ptrRaw hld).lnot) (fun _ => ?_) fun h => absurd ?_ h
    · refine ⟨_, _, ExS.seq (sink_lit herr (u 6 _ (by omega) l6)) (ExS.ret (EvE.cast (EvE.const _) (show evalCast IntTy.u32 _ = .ok (.int IntTy.u32 1) from rfl))), ⟨_, rfl⟩,
        1, rfl, by omega, ?_, F1.trans (Fr.of (fun x b hb hx => ?_) (w1.has hRq) hSq), fun h => by omega, ?_⟩
      · exact psr_allocInv_upd (psr_allocInv_upd I3 (by rw [hc]; rfl) f7) (by simp [Mem.upd, Ne.symm f8, X3]) (by decide)
      · simp [S7] at hx
        simp only [Mem.upd, if_neg hx.2.2.2.2.2.2, if_neg hx.2.2.2.2.1]
        exact (k31 x hx.2.2.2.2.1).trans hb
      · exact World.ExtTo.mk (l := []) (s' := s') hext hos (by simp [Mem.upd]) hos (fun _ => rfl) hsk
    · rcases h3 with h3 | ⟨h3, _⟩
      · exact Or.inl (by simpa using h3)
      · right
        have : p = 0 := by
          have e := congrArg decodeLE (hp1.symm.trans h3)
          simp only [decodeLE_encodeLE] at e; omega
        simp [this]
  -- the file is in the new block `id`
  have halc : ma id = some (List.replicate inp.length 0) ∧ id < 4294967295 ∧ id ≠ allocMetaBlockId ∧ m3 id = none ∧ (∀ x, x ≠ id → x ≠ allocMetaBlockId → ma x = m3 x) ∧ AllocInv ma := by
    rcases allocStep_cases I3 inp.length with ⟨h, _⟩ | ⟨nx, my, h, g1, g2, g3, g4, g5, g6, _⟩
    · rw [h] at hal; cases hal
    · rw [h] at hal; cases hal; exact ⟨g4, g1, g2, g3, g5, g6⟩
  obtain ⟨hma, hid, hidm, hidn, kma, Ia⟩ := halc
  have idN : ∀ {x b}, m3 x = some b → x ≠ id := fun h e => by rw [e, hidn] at h; cases h
  have idL : ∀ {x b}, m x = some b → x ≠ id := fun h => by obtain ⟨_, g⟩ := live3 _ _ h; exact idN g
  have nid : ∀ {x}, (∃ b, m x = some b) → id ≠ x := fun ⟨b, h⟩ => Ne.symm (idL h)
  have idlb := idN hc
  have idext := idN X3
  let o4 := outs c 0 (encodeLE 8 (ptrPack (.ptr id 0))) (encodeLE 8 inp.length)
  let m4 : Mem := ((ma.upd id inp).upd lb o4).upd extBlockId (extMk (id :: os) s')
  change World.Wp _ M m4 _
  have hpp : ptrPack (.ptr id 0) < 18446744073709551616 := by simp only [ptrPack]; omega
  have el8 : ∀ v, (encodeLE 8 v).length = 8 := fun v => encodeLE_length 8 v
  have hcl1 : (splice c 0 (encodeLE 8 (ptrPack (.ptr id 0)))).length = c.length := splice_length _ _ _ (by rw [el8]; omega)
  have hcl2 : o4.length = c.length := (splice_length _ _ _ (by rw [el8]; omega)).trans hcl1
  have f0 : Fld o4 0 (ptrPack (.ptr id 0)) := fld_scratch (Fld.splice_same (by omega) hpp) (by rw [el8]; omega) (Or.inl (by omega))
  have f1 : Fld o4 8 inp.length := Fld.splice_same (by omega) (by omega)
  have M4l : m4 lb = some o4 := by simp [m4, Mem.upd, f8]
  have M4i : m4 id = some inp := by simp [m4, Mem.upd, Ne.symm idext, Ne.symm idlb]
  have M4x : m4 extBlockId = some (extMk (id :: os) s') := by simp [m4, Mem.upd]
  have k4 : ∀ x, x ≠ id → x ≠ lb → x ≠ extBlockId → x ≠ allocMetaBlockId → m4 x = m1 x := fun x h1 h2 h3 h4 => by
    simp only [m4, Mem.upd, if_neg h3, if_neg h2, if_neg h1]; exact (kma x h1 h4).trans (k31 x h2)
  have I4 : AllocInv m4 := psr_allocInv_upd (psr_allocInv_upd (psr_allocInv_upd Ia (by rw [hma]; rfl) hidm) (by simp [Mem.upd, idlb, kma lb idlb f7, hc]) f7)
    (by simp [Mem.upd, Ne.symm f8, idext, kma _ idext (by decide), X3]) (by decide)
  have live4 : ∀ x b, m x = some b → ∃ b, m4 x = some b := fun x b hb => by
    by_cases h1 : x = lb
    · exact ⟨_, h1 ▸ M4l⟩
    by_cases h2 : x = extBlockId
    · exact ⟨_, h2 ▸ M4x⟩
    by_cases h3 : x = allocMetaBlockId
    · obtain ⟨nx, rm, g, _⟩ := I4
      cases h : m4 allocMetaBlockId with
      | some b => exact ⟨b, h3 ▸ h⟩
      | none => simp [readAllocMeta, h] at g
    · obtain ⟨b', g⟩ := w1.live x b hb; exact ⟨b', (k4 x (idL hb) h1 h2 h3).trans g⟩
  have k4m : ∀ {x b}, m x = some b → x ≠ q → x ≠ lb → x ≠ extBlockId → x ≠ allocMetaBlockId → m4 x = m x := fun hb h1 h2 h3 h4 =>
    (k4 _ (idL hb) h2 h3 h4).trans (w1.other _ h1)
  have R4 : Room m4 lb 16 := ⟨_, M4l, by omega⟩
  have eld : EvE Gen.prog ⟨M, m4, false⟩ (.load .ptr (.field (.var 4) 0)) (.ptr id 0) := by
    have := evLoadPtrRaw (fl (k := 0) (u 4 _ (by omega) l4) R4 (by omega)) M4l f0
    rwa [ptrUnpack_pack id 0 (by omega) (by decide)] at this
  refine World.Goal.guardT (TE.lor (Q := False) t11.lnot fun _ => (TE.ptr eld).lnot.congr (by simp)) (fun h => ?_) fun _ => ?_
  · exact absurd h fun h => h.elim (fun h => h hr0) fun h => h
  -- the directory part of the name
  have N4 : m4 nb = some nblk := (k4m hnb hnW.2.2.2.2.2.1 hnW.2.2.2.2.1 hnW.2.2.2.2.2.2.2 hnW.2.2.2.2.2.2.1).trans hnb
  have hpath : (nblk.drop no).take path.length = path := by
    have e := congrArg (List.take path.length) hpz
    rw [List.take_take, Nat.min_eq_left (by omega)] at e
    simpa using e
  obtain ⟨sd, xd, hsd⟩ := dir_len_body (ro := false) (m := m4) (u := path) (p := .ptr nb no) (Or.inr ⟨nb, no, nblk, rfl, N4, by omega, hpath⟩) (by omega)
  have hdl' := dirLen_le path
  generalize hdlE : dirLen path = dl at xd hdl'
  rw [hpl] at xd hdl'
  have xd' := ExS.call_dst (d := 10) (f := 246) (s := ⟨M, m4, false⟩) (fn := Gen.tg3__dir_len) (args := [.var 7, .var 8]) (EvArgs.cons (EvE.var (u 7 _ (by omega) l7)) (EvArgs.cons (EvE.var (u 8 _ (by omega) l8)) EvArgs.nil)) rfl rfl xd
  rw [hsd] at xd'
  refine World.Goal.seq xd' ?_
  generalize hL5 : M.upd 10 (.int IntTy.u32 dl) = N
  have v : ∀ i v, i ≠ 11 → i ≠ 10 → L i = some v → N i = some v := fun i v h h' h'' => by rw [← hL5]; simp [Locals.upd, h', u i v h h'']
  have v10 : N 10 = some (.int IntTy.u32 dl) := by rw [← hL5]; simp [Locals.upd]
  have eld5 : EvE Gen.prog ⟨N, m4, false⟩ (.load .ptr (.field (.var 4) 0)) (.ptr id 0) := by
    have := evLoadPtrRaw (fl (k := 0) (v 4 _ (by omega) (by omega) l4) R4 (by omega)) M4l f0
    rwa [ptrUnpack_pack id 0 (by omega) (by decide)] at this
  have esz5 : EvE Gen.prog ⟨N, m4, false⟩ (.load (.int IntTy.u64) (.field (.var 4) 8)) (.int IntTy.u64 inp.length) :=
    evLoadFld (fl (k := 8) (v 4 _ (by omega) (by omega) l4) R4 (by omega)) M4l f1
  -- the parse
  have ex : ∀ {x n}, Room m x n → ∃ b, m x = some b := fun h => h.ex
  have hq4 : m4 q = m1 q := k4 q (idL hRq.ex.choose_spec) (Ne.symm f6) g8 g7
  have E4 : Env6 m4 cb db wb q qo id inp (.ptr ob oo) P (.ptr nb no) dl (dirOf path) s' := {
    inv := I4
    lit := (k4m hlit a6 a5 a8 a7).trans hlit
    ctx := hRc.same (k4m (ex hRc).choose_spec b6 b5 b8 b7)
    doc := hRd.same (k4m (ex hRd).choose_spec c6 c5 c8 c7)
    work := hRw.same (k4m (ex hRw).choose_spec d6 d5 d8 d7)
    model := (w1.has hRq).same hq4
    input := M4i
    len := hdl
    opts := Or.inr ⟨ob, oo, bs, rfl, hob, oB.same (k4m oB.ex.choose_spec hobW.2.2.2.2.2.1 hobW.2.2.2.2.1 hobW.2.2.2.2.2.2.2 hobW.2.2.2.2.2.2.1), hB, by
      simp; exact ⟨hobW.1, hobW.2.1, hobW.2.2.1, hobW.2.2.2.2.2.1, hobW.2.2.2.2.2.2.1, hobW.2.2.2.2.2.2.2⟩⟩
    budget := hbud
    ext := ⟨_, M4x, by simpa using hol⟩
    base := Or.inr ⟨nb, no, nblk, rfl, by simp; exact ⟨hnW.1, hnW.2.1, hnW.2.2.1, hnW.2.2.2.2.2.1, hnW.2.2.2.2.2.2.1, hnW.2.2.2.2.2.2.2⟩, hno, N4, by omega⟩
    baseLen := by omega
    dirEq := Or.inr ⟨nb, no, nblk, rfl, N4, by
      rw [dirOf, hdlE, ← hpath, List.take_take, Nat.min_eq_left (by omega)]⟩
    stream := by
      rcases hstr with h | ⟨b, o, h, _, h'⟩
      · exact Or.inl h
      · rcases h' with h' | ⟨b', o', blk, h', g1, g2, g3, g4⟩
        · cases h'
        · cases h'
          simp only [fileW, List.mem_cons, List.not_mem_nil, or_false, not_or] at g1
          exact Or.inr ⟨b, o, h, Or.inr ⟨b, o, blk, rfl, by simp; exact ⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2.2.2.1, g1.2.2.2.2.2.2.1, g1.2.2.2.2.2.2.2⟩, g2,
            (k4m g3 g1.2.2.2.2.2.1 g1.2.2.2.2.1 g1.2.2.2.2.2.2.2 g1.2.2.2.2.2.2.1).trans g3, g4⟩⟩
    nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      have i := fun {x} (h : ∃ b, m x = some b) => nid h
      exact ⟨⟨b2, b3, b6, Ne.symm (i hRc.ex), Ne.symm a1, b7, b8⟩, ⟨c3, c6, Ne.symm (i hRd.ex), Ne.symm a2, c7, c8⟩, ⟨d6, Ne.symm (i hRw.ex), Ne.symm a3, d7, d8⟩,
        ⟨Ne.symm (i hRq.ex), Ne.symm a6, g7, g8⟩, ⟨i ⟨_, hlit⟩, hidm, Ne.symm idext⟩, ⟨a7, a8⟩, h8⟩ }
  have FA : FrameArg m4 fb cb db wb q id (.ptr ob oo) (.ptr nb no) P := {
    room := ⟨fblk, (k4m hfb e6 e5 e8 e7).trans hfb, hfl⟩
    fresh := by
      simp; exact ⟨Ne.symm b4, Ne.symm c4, Ne.symm d4, e6, Ne.symm (nid ⟨_, hfb⟩), Ne.symm a4, e7, e8⟩
    opts := fun _ _ h => by cases h; exact hobW.2.2.2.1
    base := fun _ _ h => by cases h; exact hnW.2.2.2.1
    stream := fun b o h ho => by
      rcases hstr with h' | ⟨b', o', h', hb', h''⟩
      · rw [h'] at h; simp only [ptrPack] at h; omega
      · rcases h'' with h'' | ⟨_, _, blk, h'', g1, g2, _⟩
        · cases h''
        · cases h''
          rw [h'] at h; simp only [ptrPack] at h
          obtain rfl : b' = b := by omega
          simp only [fileW, List.mem_cons, List.not_mem_nil, or_false, not_or] at g1
          exact g1.2.2.2.1 }
  obtain ⟨rc, m5, x5, h1, h2, h3, h4, h5⟩ := auto_core_ok (lc := N) (i := 12) (ev := ev) (bv := .ptr nb no) (bl := dl) E4 FA herr
    (EvArgs.cons (EvE.var (v 0 _ (by omega) (by omega) l0)) (EvArgs.cons (EvE.var (v 1 _ (by omega) (by omega) l1)) (EvArgs.cons (EvE.var (v 2 _ (by omega) (by omega) l2))
    (EvArgs.cons (EvE.var (v 3 _ (by omega) (by omega) l3)) (EvArgs.cons (EvE.var (v 5 _ (by omega) (by omega) l5)) (EvArgs.cons (EvE.var (v 6 _ (by omega) (by omega) l6))
    (EvArgs.cons eld5 (EvArgs.cons esz5 (EvArgs.cons (EvE.var (v 7 _ (by omega) (by omega) l7)) (EvArgs.cons (EvE.var v10) (EvArgs.cons (EvE.var (v 9 _ (by omega) (by omega) l9)) EvArgs.nil)))))))))))
  refine World.Goal.seq x5 ?_
  generalize hL6 : N.upd 12 (.int IntTy.u32 rc) = K
  have z : ∀ i v, i ≠ 11 → i ≠ 10 → i ≠ 12 → L i = some v → K i = some v := fun i w h h' h3 h'' => by rw [← hL6]; simp [Locals.upd, h3, v i w h h' h'']
  have z12 : K 12 = some (.int IntTy.u32 rc) := by rw [← hL6]; simp [Locals.upd]
  -- the file is still there
  have M5l : m5 lb = some o4 := h3.keep _ _ M4l (by simp; exact ⟨Ne.symm b5, Ne.symm c5, Ne.symm d5, Ne.symm e5, f7, f8⟩) f6
  have M5i : m5 id = some inp := h3.keep _ _ M4i (by simp; exact ⟨nid hRc.ex, nid hRd.ex, nid hRw.ex, nid ⟨_, hfb⟩, hidm, Ne.symm idext⟩) (nid hRq.ex)
  have oB5 : At m5 ob oo bs := by
    have : m4 ob = m ob := k4m oB.ex.choose_spec hobW.2.2.2.2.2.1 hobW.2.2.2.2.1 hobW.2.2.2.2.2.2.2 hobW.2.2.2.2.2.2.1
    refine oB.same ((h3.eq (x := ob) ⟨_, this.trans oB.ex.choose_spec⟩ (by simp; exact ⟨hobW.1, hobW.2.1, hobW.2.2.1, hobW.2.2.2.1, hobW.2.2.2.2.2.2.1, hobW.2.2.2.2.2.2.2⟩) hobW.2.2.2.2.2.1).trans this)
  -- what is left after the release of the file, or without it
  have fin : ∀ {mz : Mem}, AllocInv mz → (∀ x, x ≠ id → x ≠ extBlockId → mz x = m5 x) → World.ExtTo (P.free ≠ 0) m mz →
      CorePost P S7 m mz q qo rc Q := fun {mz} g1 g2 g3 => by
    refine ⟨h1, g1, ?_, fun h0 => ?_, g3⟩
    · refine F1.trans ⟨fun x b hb hS hq => ?_, ?_⟩
      · have hS' := hS
        simp [S7] at hS'
        have hxi : x ≠ id := by
          rintro rfl
          have : m3 x = some b := (k31 x hS'.2.2.2.2.1).trans hb
          rw [hidn] at this; cases this
        rw [g2 x hxi hS'.2.2.2.2.2.2]
        exact h3.keep x b ((k4 x hxi hS'.2.2.2.2.1 hS'.2.2.2.2.2.2 hS'.2.2.2.2.2.1).trans hb) (by simp; exact ⟨hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2.2⟩) hq
      · obtain ⟨b, b', g4, g5, g6⟩ := h3.model
        exact ⟨b, b', hq4.symm.trans g4, (g2 q (idL hRq.ex.choose_spec) g8).trans g5, g6⟩
    · intro mw hw
      refine ⟨hread, inp, hdat, ?_⟩
      obtain ⟨j, hj⟩ := hsk
      refine ParsedAuto.move (ib := id) (j := j) ?_ hbor
      rw [← hj]
      refine h4 h0 mw fun x => ?_
      by_cases hx1 : x = id
      · subst hx1; exact Or.inr ⟨nid hRq.ex, hidm, nid ⟨_, hlit⟩, ⟨_, M4i⟩, fun h => by rw [M5i] at h; cases h⟩
      by_cases hx2 : x = extBlockId
      · subst hx2; exact Or.inr ⟨Ne.symm g8, by decide, Ne.symm a8, ⟨_, M4x⟩, fun h => by
          obtain ⟨_, _, h', _⟩ := h5.2 _ _ M4x (by simpa using hol)
          rw [h] at h'; cases h'⟩
      rcases hw x with h | ⟨i1, i2, i3, ⟨b, i4⟩, i5⟩
      · exact Or.inl (h.trans (g2 x hx1 hx2))
      · exact Or.inr ⟨i1, i2, i3, live4 x b i4, fun h => i5 ((g2 x hx1 hx2).trans h)⟩
  have efr := ld_raw (ev8 (a := 16) (z 9 _ (by omega) (by omega) (by omega) l9) oB5 (by omega)) (oB5.sub8 hB.free) hB.free.2.2
  have skip : ∀ {l s5}, m5 extBlockId = some (extMk l s5) → l.length < 4294967296 → ∃ k, s5 = scriptAt sc k := fun g1 g2 => by
    obtain ⟨j, hj⟩ := hsk
    obtain ⟨k, e⟩ := h5.1.at M4x (by simpa using hol) g1 g2
    exact ⟨j + k, by rw [e, hj, scriptAt_add]⟩
  by_cases hf : P.free = 0
  · -- no `free_file`: the file stays open
    obtain ⟨l, s5, i1, i2, _⟩ := h5.2 _ _ M4x (by simpa using hol)
    refine ⟨_, _, ExS.seq ((te_ptrRaw efr).ite (st := .ext _ _ _) (fun h => absurd hf h) fun _ => ExS.skip) (ExS.ret (EvE.var z12)), rc, rfl, fin h2 (fun _ _ _ => rfl) ?_⟩
    exact World.ExtTo.mk (l := l ++ [id]) (s' := s5) hext hos (by simpa using i1) (by simpa using i2) (fun h => absurd hf h) (skip i1 i2)
  · have skip5 := @skip
    obtain ⟨l, s5, i1, i2, i3⟩ := h5.2 _ _ M4x (by simpa using hol)
    obtain rfl := i3 hf
    rw [List.nil_append] at i1 i2
    obtain ⟨hb, ho, hfp⟩ := ptrUnpack_ne hf
    rw [hfp] at efr
    have R5 : Room m5 lb 16 := ⟨_, M5l, by omega⟩
    have z4 := z 4 _ (by omega) (by omega) (by omega) l4
    have eld6 : EvE Gen.prog ⟨K, m5, false⟩ (.load .ptr (.field (.var 4) 0)) (.ptr id 0) := by
      have := evLoadPtrRaw (fl (k := 0) z4 R5 (by omega)) M5l f0
      rwa [ptrUnpack_pack id 0 (by omega) (by decide)] at this
    have hx := extStep_free (fb := hb) (fo := ho) (t := IntTy.u64) i1 i2 M5i (by omega) hidm (Ne.symm idext)
    have x := ExS.ext (p := Gen.prog) (s := ⟨K, m5, false⟩) (dst := none) (EvArgs.cons efr (EvArgs.cons eld6 (EvArgs.cons
      (evLoadFld (fl (k := 8) z4 R5 (by omega)) M5l f1) EvArgs.nil))) rfl hx
    refine ⟨_, _, ExS.seq (ExS.ite (bc := true) efr rfl x) (ExS.ret (EvE.var z12)), rc, rfl, fin ?_ (fun y h1 h2 => by simp [Mem.upd, Mem.erase, h1, h2]) ?_⟩
    · exact psr_allocInv_upd (vfree_AllocInv_erase h2 hidm) (by simp [Mem.erase, idext, i1]) (by decide)
    · exact World.ExtTo.mk (l := []) (s' := s5) hext hos (by simp [Mem.upd]) hos (fun _ => rfl) (skip5 i1 i2)

theorem OptB.noBorrow {bs bs' : Bytes} {P : POpts} (h : OptB bs P) (hl : bs'.length = 232) (h0 : Fld32 bs' 208 0)
    (k : ∀ a l, a + l ≤ 208 ∨ 212 ≤ a → (bs'.drop a).take l = (bs.drop a).take l) : OptB bs' { P with borrow := 0 } := by
  have f8 : ∀ {a v}, Fld bs a v → a + 8 ≤ 208 ∨ 212 ≤ a → Fld bs' a v := fun h hd => ⟨by have := h.1; have := ‹OptB bs P›.len; omega, by rw [k _ _ hd]; exact h.2.1, h.2.2⟩
  have f4 : ∀ {a v}, Fld32 bs a v → a + 4 ≤ 208 ∨ 212 ≤ a → Fld32 bs' a v := fun h hd => ⟨by have := h.1; have := ‹OptB bs P›.len; omega, by rw [k _ _ hd]; exact h.2.1, h.2.2⟩
  exact {
    len := hl
    req := f4 h.req (by omega)
    strict := f4 h.strict (by omega)
    budget := f8 h.budget (by omega)
    maxSingle := f8 h.maxSingle (by omega)
    blockSize := f4 h.blockSize (by omega)
    read := f8 h.read (by omega)
    free := f8 h.free (by omega)
    stream := f8 h.stream (by omega)
    maxSize := h.maxSize.imp fun _ h => f8 h (by omega)
    noOrig := f4 h.noOrig (by omega)
    skip := h.skip.imp fun _ h => f4 h (by omega)
    borrow := h0
    f32 := f4 h.f32 (by omega)
    indices := f4 h.indices (by omega)
    ranges := f4 h.ranges (by omega) }

/-- `options->borrow_input_buffers = 0` -/
theorem opts_store {ob oo : Nat} {bs : Bytes} {P : POpts} (oB : At m ob oo bs) (hB : OptB bs P) (h9 : lc 9 = some (.ptr ob oo)) :
    ∃ m1 bs', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i32) (.field (.var 9) 208) (.const (.int IntTy.i32 0))) .normal ⟨lc, m1, false⟩ ∧
      Wr ob (oo + 208) 4 m m1 ∧ At m1 ob oo bs' ∧ OptB bs' { P with borrow := 0 } := by
  have hl := hB.len
  obtain ⟨blk, g1, g2, g3⟩ := oB
  obtain ⟨m1, x, w, a⟩ := raw_i32 (lc := lc) (d := oo + 208) (v := 0) ⟨blk, g1, by omega⟩ (raw_field (a := 208) (EvE.var h9) ⟨blk, g1, by omega⟩) (EvE.const (.int IntTy.i32 0))
  obtain ⟨_, b, b1, e1, e2, l, hk⟩ := id w
  rw [g1] at e1; cases e1
  have hl' : ((b1.drop oo).take 232).length = 232 := by rw [List.length_take, List.length_drop]; omega
  have A' : At m1 ob oo ((b1.drop oo).take 232) := ⟨b1, e2, by omega, by rw [hl']⟩
  refine ⟨m1, _, x, w, A', hB.noBorrow hl' (A'.of4 a (by omega) (by decide)) fun a l hd => ?_⟩
  rw [← g3, hl]
  simp only [List.drop_take, List.take_take, List.drop_drop]
  exact take_drop_congr fun i h1 h2 => hk i (by omega)

/-- **T6 (file).** For any behaviour of `read_file` and `free_file` that keeps
    their contract, the parse ends without undefined behaviour and keeps its
    own side: `free_file` gets each file that was opened exactly once, last
    opened first, with the pointer and size that `read_file` gave. `TG3_OK`
    means that the model comes from the bytes that `read_file` delivered, and
    it stays valid after they are released. This includes the data of the
    buffers: whatever the caller asked for, the core clears
    `borrow_input_buffers` in its copy of the options first. -/
theorem file_core_ok {cb db wb fb lb ob oo n i : Nat} {ev nv : Val} {P : POpts} {os : List Nat} {path sc : Bytes}
    (E : EnvF m cb db wb fb lb q qo (.ptr ob oo) P nv n path os sc) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr lb 0, .ptr q qo, ev, nv, .int IntTy.u32 n, .ptr ob oo]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 247 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ ∧
      CorePost P [cb, db, wb, fb, lb, ob, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedFile m' q qo path sc P) := by
  obtain ⟨hI, hlit, hRc, hRd, hRw, hfb, hRl, hRq, ⟨ob', oo', bs, e, hob, oB, hB, hobW⟩, hbud, hext, hos, hname, hn32, hstr, hnd, hown⟩ := E
  cases e
  obtain ⟨o1, o2, o3⟩ := hown _ _ rfl
  obtain ⟨m1, bs', x1, w1, oB1, hB1⟩ := opts_store
    (lc := frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr lb 0, .ptr q qo, ev, nv, .int IntTy.u32 n, .ptr ob oo]) oB hB rfl
  have hw := hobW
  simp only [fileW, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hw
  have X1 : m1 extBlockId = m extBlockId := w1.other _ (Ne.symm c8)
  have E1 : EnvF m1 cb db wb fb lb q qo (.ptr ob oo) { P with borrow := 0 } nv n path os sc := {
    inv := w1.inv c7 hI
    lit := (w1.other _ (Ne.symm o1)).trans hlit
    ctx := w1.has hRc
    doc := w1.has hRd
    work := w1.has hRw
    frame := by obtain ⟨b, h, h'⟩ := hfb; exact ⟨b, (w1.other _ (Ne.symm c4)).trans h, h'⟩
    file := w1.has hRl
    model := w1.has hRq
    opts := ⟨ob, oo, bs', rfl, hob, oB1, hB1, hobW⟩
    budget := hbud
    ext := X1.trans hext
    open32 := hos
    name := by
      obtain ⟨b, o, blk, rfl, h1, h2, h3, h4⟩ := hname
      exact ⟨b, o, blk, rfl, h1, h2, (w1.other _ (o2 _ _ rfl)).trans h3, h4⟩
    name32 := hn32
    stream := hstr.imp id fun ⟨b, o, h, h1, h2⟩ => by
      rcases h2 with h2 | ⟨b', o', blk, e, g1, g2, g3, g4⟩
      · cases h2
      · cases e; exact ⟨b, o, h, h1, Or.inr ⟨b, o, blk, rfl, g1, g2, (w1.other _ (o3 _ _ h g2)).trans g3, g4⟩⟩
    nodup := hnd
    own := hown }
  have hq7 : q ∉ [cb, db, wb, fb, lb, ob, allocMetaBlockId, extBlockId] := by
    simp only [fileW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd ⊢
    obtain ⟨_, ⟨_, _, _, _, b6, _⟩, ⟨_, _, _, d6, _⟩, ⟨_, _, e6, _⟩, ⟨_, f6, _⟩, ⟨g6, _⟩, ⟨h7, h8⟩, _⟩ := hnd
    exact ⟨Ne.symm b6, Ne.symm d6, Ne.symm e6, Ne.symm f6, Ne.symm g6, Ne.symm c6, h7, h8⟩
  obtain ⟨o, s', x, r, rfl, h1, h2, h3, h4, h5⟩ := file_rest_ok E1 herr rfl
  refine ⟨r, s'.mem, ExS.call_dst (fn := Gen.tg3__parse_file_core) ha rfl rfl
    (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 5) (v := .ptr q qo) rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq x1 x)), h1, h2,
    Fr.trans (Fr.of (fun x b hx hS => (w1.other x fun e => hS (by simp [e])).trans hx) hRq hq7) (h3.mono (by simp)),
    fun h => (h4 h).of w1.live, (World.ExtTo.same X1).trans h5⟩

/-- After `TG3_OK` every buffer of the model is `data.count` bytes at
    `data.data`, or empty, and as part of `Kept` this survives the release of
    the file. -/
theorem ParsedFile.data {path sc : Bytes} {P : POpts} (h : ParsedFile m q qo path sc P) :
    ∃ mo, World.ModelC q qo mo m ∧ ∀ b ∈ mo.buffers, ∃ bs, b.data = .bytes bs ∧ b.dataCount = bs.length.toUInt64 := by
  obtain ⟨_, _, _, h⟩ := h; exact h.data rfl

/-- **`tg3_parse_file`** with real error reporting. -/
theorem file_core_reported {cb db wb fb lb ob oo n i : Nat} {ev nv : Val} {P : POpts} {os : List Nat} {path sc : Bytes} (ω : Nat → Fmt) {G : EMem} {T : ErrStack.ES}
    (H : ErrLink.EOk G T) (E : EnvF m cb db wb fb lb q qo (.ptr ob oo) P nv n path os sc) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr lb 0, .ptr q qo, ev, nv, .int IntTy.u32 n, .ptr ob oo]) :
    ∃ r m' G' T', ErrLink.Runs Gen.prog ω ⟨lc, m, false⟩ G T (.call (some i) 247 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ G' T' ∧
      CorePost P [cb, db, wb, fb, lb, ob, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedFile m' q qo path sc P) := by
  obtain ⟨r, m', hx, h⟩ := file_core_ok (i := i) E herr ha
  obtain ⟨G', T', R⟩ := hx.reported ω H
  exact ⟨r, m', G', T', R, h⟩

/-! ### The assumptions can be met -/

/-- The memory of a caller of `tg3_parse_file`; the file name with its NUL is
    in block 7, the script of the callbacks is `sc`. -/
def callerMemF (ob name tab sc : Bytes) (rm : Nat) : Mem := fun b =>
  if b = 1 then some (List.replicate 4416 0x11)
  else if b = 2 then some (List.replicate 24 0x11)
  else if b = 3 then some (List.replicate 312 0x11)
  else if b = 4 then some (List.replicate 48 0x11)
  else if b = 9 then some (List.replicate 16 0x11)
  else if b = 5 then some (List.replicate 536 0x11)
  else if b = 6 then some ob
  else if b = allocMetaBlockId then some (encodeLE 8 5000 ++ encodeLE 8 rm)
  else if b = 4096 then some Gen.literals
  else if b = 7 then some (name ++ [0])
  else if b = 8 then some tab
  else if b = extBlockId then some (extMk [] sc) else none

theorem callerMemF_env {ob name tab sc : Bytes} {rm : Nat} {P : POpts} (hr : rm < 18446744073709551616) (ho : OptB ob P) (hb : P.budget < 4294967296)
    (hn : name.length < 4294967296) (ht : tab.length = 128) (hs : P.stream = 0 ∨ P.stream = ptrPack (.ptr 8 0)) :
    EnvF (callerMemF ob name tab sc rm) 1 2 3 4 9 5 0 (.ptr 6 0) P (.ptr 7 0) name.length name [] sc := by
  refine ⟨⟨5000, rm, ?_, by omega, fun k h1 h2 => ?_⟩, by simp [callerMemF, allocMetaBlockId], ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩,
    ⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩, ⟨6, 0, ob, rfl, by omega, ⟨ob, rfl, by simp, by simp⟩, ho, by simp [fileW, allocMetaBlockId, extBlockId]⟩, hb,
    by simp [callerMemF, allocMetaBlockId, extBlockId], by simp, ⟨7, 0, _, rfl, by simp [fileW, allocMetaBlockId, extBlockId], by omega, rfl, rfl, by simp, by simp [List.take_of_length_le]⟩, hn, ?_,
    by simp [fileW, allocMetaBlockId, extBlockId], fun b o h => ?_⟩
  rotate_right
  · cases h
    refine ⟨by decide, fun b o h => by cases h; decide, fun b o h ho => ?_⟩
    rcases hs with h' | h' <;> rw [h'] at h <;> simp only [ptrPack] at h <;> omega
  · simp [readAllocMeta, callerMemF, allocMetaBlockId, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, decodeLE_encodeLE, Nat.mod_eq_of_lt hr]
  · unfold callerMemF extBlockId
    repeat rw [if_neg (by omega)]
  · rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr ⟨8, 0, h, by omega, Or.inr ⟨8, 0, tab, rfl, by simp [fileW, allocMetaBlockId, extBlockId], by omega, by simp [callerMemF, allocMetaBlockId], by omega⟩⟩

end GlTF.C.Proofs
