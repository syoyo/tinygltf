/-
  T5: the buffer parser.
-/
import GlTF.C.Proofs.T5File

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem string_some {o : Value} {key : String} {s : Bytes} (h : FromJson.string o key = some s) (hs : s ≠ []) :
    get? o (str key) = some (.string s) := by
  unfold FromJson.string memb field at h
  cases hg : get? o (str key) with
  | none => rw [hg] at h; simp at h; exact absurd h hs
  | some v => rw [hg] at h; cases v <;> simp [toString?] at h; rw [h]

namespace World
variable {w : World} {m m' m0 : Mem} {A A' A0 : Arena} {c c' c0 : Block} {q qo N : Nat} {lc : Locals} {F : List Fd} {Q : Prop}

theorem cutFd_keep {d k : Nat} {f : Fd} : ∀ {F : List Fd}, f ∈ F → (d + k ≤ f.off ∨ f.off + f.wd ≤ d) → f ∈ cutFd d k F
  | g :: F, h, hd => by
    unfold cutFd
    rcases List.mem_cons.1 h with rfl | h
    · have : keepFd d k f = true := by simpa [keepFd, Nat.ble_eq] using hd
      rw [this]; exact List.mem_cons_self ..
    · split
      · exact List.mem_cons_of_mem _ (cutFd_keep h hd)
      · exact cutFd_keep h hd

def BufferC (q qo : Nat) (x : Buffer) (m : Mem) : Prop :=
  U64 q (qo + 16) x.byteLength m ∧ U64 q (qo + 32) x.dataCount m ∧ DataC q (qo + 24) x.data m

/-- What the choice of the payload is about. -/
def paySpec (bin : Bin) (file : Option Bytes) (idx : Nat) (uri : Bytes) (bl : UInt64) : Option Pay :=
  if uri = [] then
    match bin, idx with
    | some chunk, 0 => binSpec chunk bl
    | _, _ => some ⟨0, .bytes []⟩
  else if B64.isDataUri uri = 1 then uriSpec uri bl else if uriSafe (percentDecode uri) then file.map fun f => ⟨f.length.toUInt64, .bytes f⟩ else none

theorem buffer_spec {bin : Bin} {file : Bytes → Option Bytes} {idx : Nat} {ov : Value} {nm uri : Bytes} {bl : UInt64} {n : Pay} (h0 : FromJson.string ov "name" = some nm)
    (h1 : FromJson.string ov "uri" = some uri) (h2 : FromJson.uint64 ov "byteLength" true = some bl) (h3 : paySpec bin (file uri) idx uri bl = some n) :
    FromJson.buffer bin file idx ov = some ⟨bl, n.n, n.d⟩ := by
  unfold paySpec at h3
  by_cases hu : uri = []
  · subst hu
    rw [if_pos rfl] at h3
    simp only [FromJson.buffer, h0, h1, h2, Option.bind_eq_bind, Option.bind_some, if_true]
    split at h3
    · rename_i chunk
      cases chunk with
      | none => simp [binSpec] at h3
      | some k =>
        by_cases hk : k.bytes.length < bl.toNat
        · simp [binSpec, hk] at h3
        · simp only [binSpec, hk, if_false, Option.some.injEq] at h3
          subst h3; simp [hk]
    · rename_i hne
      simp only [Option.some.injEq] at h3; subst h3
      split
      · exact absurd rfl (hne _ rfl)
      · rfl
  · rw [if_neg hu] at h3
    simp only [FromJson.buffer, h0, h1, h2, Option.bind_eq_bind, Option.bind_some, if_neg hu]
    by_cases hd : B64.isDataUri uri = 1
    · rw [if_pos hd] at h3 ⊢
      unfold uriSpec at h3
      split at h3
      · rename_i k hk
        simp only [Option.some.injEq] at h3; subst h3
        simp [hk]
      · rename_i hk
        by_cases hb : 0 < bl.toNat
        · simp [hb] at h3
        · simp only [hb, if_false, Option.some.injEq] at h3
          subst h3; simp [hk, hb]
    · rw [if_neg hd] at h3 ⊢
      by_cases hs : uriSafe (percentDecode uri)
      · rw [if_pos hs] at h3 ⊢
        cases hf : file uri with
        | none => rw [hf] at h3; cases h3
        | some k => rw [hf] at h3; simp only [Option.map_some, Option.some.injEq] at h3; subst h3; rfl
      · rw [if_neg hs] at h3; cases h3

theorem ptr_split {b o b' o' : Nat} (h1 : b < 4294967295) (h2 : b' < 4294967295) (h3 : o < 4294967296) (h4 : o' < 4294967296)
    (e : (1 + b * 4294967296 + o) % 256 ^ 8 = (1 + b' * 4294967296 + o') % 256 ^ 8) : b = b' ∧ o = o' := by
  rw [show (256 : Nat) ^ 8 = 18446744073709551616 by decide] at e; omega

/-- The specification of a buffer, for some answer of the caller's `read_file`. -/
def BufP (w : World) (bin : Bin) (i : Nat) (ov : Value) (x : Buffer) : Prop :=
  ∃ f : Bytes → Option Bytes, (Fld w.c0 88 0 → f = fun _ => none) ∧ (∀ u d, f u = some d → Served w.mj (uriPath w.dir u) d) ∧ FromJson.buffer bin f i ov = some x

theorem is_data_uri_ev {uE lE : Expr} {s : Bytes} {b o : Nat} (S : w.St m A c) (hu : EvE Gen.prog ⟨lc, m, false⟩ uE (.ptr b o))
    (hl : EvE Gen.prog ⟨lc, m, false⟩ lE (.int IntTy.u32 s.length)) (hs : s.length < 4294967296) (h : At m b o (s ++ [0])) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 17 [uE, lE]) (.int IntTy.i32 (B64.isDataUri s)) := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  simp only [List.length_append, List.length_singleton] at h1 h2
  have hx := is_data_uri_ptr_correct (frameLocals Gen.tg3_is_data_uri.params [.ptr b o, .int IntTy.u32 s.length]) m true b o s.length blk
    rfl rfl hm S.lits hs (by omega)
  have : (blk.drop o).take s.length = s := by
    have := congrArg (List.take s.length) h2
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    simpa using this
  rw [this] at hx
  exact EvE.call (fn := Gen.tg3_is_data_uri) (EvArgs.cons hu (EvArgs.cons hl EvArgs.nil)) rfl rfl hx

def BufMid (w : World) (bin : Bin) (i : Nat) (op : Val) (ov : Value) (bl : UInt64) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo : Nat)
    (lc : Locals) (m : Mem) : Prop :=
  lc 0 = some (.ptr w.cb 0) ∧ lc 1 = some op ∧ lc 2 = some (.ptr q qo) ∧ ∃ A' c' n F' Q',
    ⟨16, 8, U64 q (qo + 16) bl⟩ ∈ cutFd 56 72 F' ∧ (∀ m, (∀ f ∈ cutFd 56 72 F', f.P m) → CntC q (qo + 24) n m) ∧
    w.Run m0 A0 c0 q qo 128 F' Q' m A' c' ∧ (Q' → w.BufP bin i ov ⟨bl, n.n, n.d⟩)

def BufR (w : World) (bin : Bin) (i : Nat) (op : Val) (ov : Value) (bl : UInt64) (m0 : Mem) (A0 : Arena) (c0 : Block) (q qo : Nat)
    (o : Outcome) (s : State) : Prop :=
  (o = .normal ∧ s.ro = false ∧ w.BufMid bin i op ov bl m0 A0 c0 q qo s.locals s.mem) ∨
    ((∃ r, o = .ret r) ∧ w.FinP m0 A0 c0 q qo 128 BufferC (w.BufP bin i ov) o s)

/-- A parser of the payload, followed by `if (!ok) return 0;`. -/
theorem pay_step {st : Stmt} {P : Pay → Prop} {bin : Bin} {i : Nat} {op : Val} {ov : Value} {bl : UInt64}
    (r : w.Run m0 A0 c0 q qo 128 F Q m A c) (hF : ⟨16, 8, U64 q (qo + 16) bl⟩ ∈ F) (a : w.Args lc 1 2 op ov q qo)
    (h : w.PayOk m A c lc q qo st P) (hQ : ¬ hasErr c → ∀ n, P n → w.BufP bin i ov ⟨bl, n.n, n.d⟩) :
    Wp (w.BufR bin i op ov bl m0 A0 c0 q qo) lc m
      (.seq st (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)) := by
  obtain ⟨b, m3, A3, c3, x, hx, T3, hC, hs⟩ := h
  have r3 := (r.write (d := 24) (k := 16) (by omega) T3).add (P := CntC q (qo + 24) x) (Q' := b = true ∧ w.BufP bin i ov ⟨bl, x.n, x.d⟩) (by omega)
    (hC.mono fun y i hy _ h => ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩) fun he => ⟨(hs he).1, hQ (T3.err he) _ (hs he).2⟩
  have k1 : (⟨16, 8, U64 q (qo + 16) bl⟩ : Fd) ∈ cutFd 24 16 F := cutFd_keep hF (Or.inr (by simp))
  have hb4 : EvE Gen.prog ⟨lc.upd 4 (boolVal b), m3, false⟩ (.un .lnot IntTy.i32 (.var 4)) (boolVal (!b)) := ev_lnot (EvE.var rfl)
  refine Goal.seq hx (Goal.ite hb4 (truthy_boolVal _) (fun h => ?_) fun h => ?_)
  · exact ⟨_, _, ExS.ret (EvE.const _), Or.inr ⟨⟨_, rfl⟩, Run.finP (s' := ⟨lc.upd 4 (boolVal b), m3, false⟩) r3 ⟨bl, x.n, x.d⟩ (Or.inr ⟨_, rfl⟩)
      (fun m h => ⟨h _ (List.mem_cons_of_mem _ k1), (h _ (List.mem_cons_self ..) : CntC q (qo + 24) x m)⟩) fun _ h' => h'.2.2⟩⟩
  · exact Goal.skip (Or.inl ⟨rfl, rfl, a.h0, a.ho, a.hp, A3, c3, x, _, _, cutFd_keep (List.mem_cons_of_mem _ k1) (Or.inr (by simp)),
      fun m h => h _ (cutFd_keep (List.mem_cons_self ..) (Or.inr (by simp))), r3, fun h => h.2.2⟩)

theorem buffer_ok (hopt : w.Opts) {bin : Bin} (hb : w.BinOk bin) :
    w.ElOkP Gen.fid_tg3__parse_buffer 128 [.cast IntTy.i32 (.var 7)] BufferC (w.BufP bin) := by
  intro m0 A0 c0 q qo i lc op ov pe S O hv h0 h11 h7 hi hpe
  refine Goal.callP (vs := [.ptr w.cb 0, op, .ptr q qo, .int IntTy.i32 i]) (fn := Gen.tg3__parse_buffer)
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h11) (EvArgs.cons hpe (EvArgs.cons (EvE.cast (EvE.var h7)
      (by simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus]; omega)) EvArgs.nil)))) rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, .ptr q qo, .int IntTy.i32 i]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  have a3 : (frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, .ptr q qo, .int IntTy.i32 i]) 3 = some (.int IntTy.i32 i) := rfl
  show Wp _ (frameLocals [0, 1, 2, 3] _) m0 _
  generalize frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, .ptr q qo, .int IntTy.i32 i] = l at a a3 ⊢
  clear h0 h11 h7 hpe
  refine Goal.zero [Sz q qo 0, U q qo 16 0, U q qo 32 0, Sz q qo 40] S O a.hp (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m A c x0 r => ?_
  norm_run r
  obtain ⟨m1, y1, A1, c1, uri, T1, hC, hs1, hu0⟩ := string_call' (key := "uri") (kp := .ptr 4096 4719) (req := false) (par := .ptr 4096 4756)
    (args := [.var 0, .var 1, .const (.ptr 4096 4719), .field (.var 2) 40, .const (.int IntTy.i32 0), .const (.ptr 4096 4756)]) r.T.st
    (r.out.sub (qo' := qo + 40) (n' := 16) (by omega) (by omega)) (r.now (off := 40) (wd := 16) (by fd_mem))
    (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp rfl (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)))))) a.jv (by key_lit r.T.st)
  refine Goal.seq y1 ?_
  replace r := (r.write (d := 40) (k := 16) (by omega) T1).add (by omega)
    (hC.mono fun y i hy _ h => ⟨r.T.step.old r.T.st.env.nodup hy h.1, h.2⟩) hs1
  clear y1 hC hs1 T1
  norm_run r
  refine Goal.uint64 true "byteLength" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m2 A2 c2 bl r => ?_
  norm_run r
  have hux : StrC q (qo + 40) uri m2 := r.now (off := 40) (wd := 16) (by fd_mem)
  have hz : U64 q (qo + 32) 0 m2 := r.now (off := 32) (wd := 8) (by fd_mem)
  have hbl : U64 q (qo + 16) bl m2 := r.now (off := 16) (wd := 8) (by fd_mem)
  obtain ⟨bv, hbv, hbn⟩ := hb.isBin
  have e1 : EvE Gen.prog ⟨l, m2, false⟩ (.load (.int IntTy.i32) (.field (.var 0) 280)) (.int IntTy.i32 bv) := by
    have := r.T.st.env.ctxLen
    have hf := r.T.st.fld32 hbv (by omega)
    exact evLoadIntAt l m2 false _ w.cb 280 c2 IntTy.i32 4 bv (by have := evFieldVar (rr := false) (o := 280) a.h0 r.T.st.env.ctx (by omega); rwa [Nat.zero_add] at this) rfl
      r.T.st.env.ctx hf.1 (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hf.2.2) hf.2.1
  have e2 : EvE Gen.prog ⟨l, m2, false⟩ (.bin .eq (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))) (boolVal (decide (i = 0))) :=
    EvE.bin (EvE.var a3) (EvE.const _) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.modulus, IntTy.toInt, boolVal]
      by_cases h : i = 0 <;> simp [h] <;> split <;> omega)
  have e3 : EvE Gen.prog ⟨l, m2, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 2) 40) 8)) (.int IntTy.u32 uri.length) :=
    ld32 (d := 48) r.out a.hp rfl (by omega) hux.1 hux.2.1 rfl
  have hz0 : EvE Gen.prog ⟨l, m2, false⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) :=
    EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega))
  have e4 : EvE Gen.prog ⟨l, m2, false⟩ (.bin .eq (some IntTy.u32) (.load (.int IntTy.u32) (.field (.field (.var 2) 40) 8))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (boolVal (decide (uri = []))) :=
    EvE.bin e3 hz0 (by cases uri <;> simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have e5 : EvE Gen.prog ⟨l, m2, false⟩ (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.field (.var 2) 40) 8))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (boolVal (decide (uri ≠ []))) :=
    EvE.bin e3 hz0 (by cases uri <;> simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have e12 : EvE Gen.prog ⟨l, m2, false⟩ (.land (.load (.int IntTy.i32) (.field (.var 0) 280)) (.bin .eq (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
      (boolVal (decide (bv ≠ 0) && decide (i = 0))) := by
    by_cases h : bv = 0
    · simpa [h] using EvE.land_false (b := (.bin .eq (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))) e1 (by rw [truthy_i32]; simp [h])
    · simpa [h] using EvE.land_true e1 (by rw [truthy_i32]; simp [h]) e2 (truthy_boolVal _)
  have e := evLandBool l m2 false _ _ _ _ e12 e4
  have hQ : ¬ hasErr c2 → ∀ f (n : Pay), (Fld w.c0 88 0 → f = fun _ => none) → (∀ u d, f u = some d → Served w.mj (uriPath w.dir u) d) → paySpec bin (f uri) i uri bl = some n → w.BufP bin i ov ⟨bl, n.n, n.d⟩ := fun he f n hf hd h => by
    have hq := r.sp he
    exact ⟨f, hf, hd, buffer_spec hq.1.1.2 hq.1.2 hq.2 h⟩
  refine Goal.either (w.BufMid bin i op ov bl m0 A0 c0 q qo) (?_ : Wp (w.BufR bin i op ov bl m0 A0 c0 q qo) l m2 _) ?_
  rotate_left
  · rintro l' m' ⟨h0, h1, h2, A', c', n, F', Q', hm1, hm2, r', hQ⟩
    refine Goal.extras hopt r' (jo := 1) (jp := 2) ⟨h0, h1, h2, hv⟩ rfl (by omega) fun m A c r => ?_
    exact r.doneP ⟨bl, n.n, n.d⟩ (fun m h => ⟨h _ hm1, hm2 m h⟩) fun _ h => hQ h
  refine Goal.ite e (truthy_boolVal _) (fun h => ?_) fun h => ?_
  · -- the BIN chunk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    obtain ⟨chunk, rfl⟩ := Option.ne_none_iff_exists'.1 (hbn.1 h1)
    exact pay_step r (by fd_mem) a (bin_ok hb r.T.st r.out hz hbl (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.hp) EvArgs.nil)))
      fun he n h => hQ he (fun _ => none) n (fun _ => rfl) (fun _ _ h => by cases h) (by simpa [paySpec] using h)
  -- no payload is read: the count stays zero
  have none_ : ∀ {m' c' F' Q'}, w.Run m0 A0 c0 q qo 128 F' Q' m' A2 c' → ⟨16, 8, U64 q (qo + 16) bl⟩ ∈ F' → ⟨32, 8, U64 q (qo + 32) 0⟩ ∈ F' →
      (¬ hasErr c' → w.BufP bin i ov ⟨bl, 0, .bytes []⟩) → w.BufMid bin i op ov bl m0 A0 c0 q qo l m' := fun {m' c' F' Q'} r' h1 h2 h =>
    ⟨a.h0, a.ho, a.hp, A2, c', ⟨0, .bytes []⟩, F', _, cutFd_keep h1 (Or.inr (by simp)), fun m hm => ⟨hm _ (cutFd_keep h2 (Or.inr (by simp))), Or.inl rfl⟩,
      ⟨r'.T, r'.O, r'.fd, h⟩, fun h => h⟩
  refine Goal.ite e5 (truthy_boolVal _) (fun h' => ?_) fun h' => ?_
  · have hne : uri ≠ [] := by simpa using h'
    obtain ⟨b, o, hb32, ho, hp, hd⟩ : ∃ b o, b < 4294967295 ∧ o + (uri.length + 1) < 4294967296 ∧
        At m2 q (qo + 40) (encodeLE 8 (ptrPack (.ptr b o))) ∧ At m2 b o (uri ++ [0]) := by
      rcases hux.2.2 with h | h
      · exact absurd h.1 hne
      · exact h
    obtain ⟨blk, hO⟩ := r.out.ex
    have hOl := hO.len
    have ep : EvE Gen.prog ⟨l, m2, false⟩ (.load .ptr (.field (.field (.var 2) 40) 0)) (.ptr b o) :=
      evLoadFldPtr' (r.out.offE (j := 2) (d := 40) a.hp rfl (by omega)) hO.mem (hp.fld hO.mem (by simp only [ptrPack]; omega)) (by omega) (by omega)
    have eu := is_data_uri_ev r.T.st ep e3 hux.2.1 hd
    refine Goal.ite eu (truthy_i32 _) (fun hu => ?_) fun hu => ?_
    · have hu1 : B64.isDataUri uri = 1 := by
        unfold B64.isDataUri at hu ⊢; split <;> simp_all
      have hg : get? ov (str "uri") = some (.string uri) := by
        rcases hu0 with h | h
        · exact absurd h hne
        · exact string_some h hne
      exact pay_step r (by fd_mem) a (data_uri_ok r.T.st r.out hv hg hne hux hz hbl
        (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.var a.hp) EvArgs.nil))))
        fun he n h => hQ he (fun _ => none) n (fun _ => rfl) (fun _ _ h => by cases h) (by simpa [paySpec, hne, hu1] using h)
    · have hcl := r.T.st.env.ctxLen
      have f1 := evFieldVar (rr := false) (lc := l) (m := m2) (o := 16) a.h0 r.T.st.env.ctx (by omega)
      have f3 : EvE Gen.prog ⟨l, m2, false⟩ (.field (.field (.field (.var 0) 16) 64) 8) (.ptr w.cb 88) :=
        EvE.field (r := .ptr w.cb 88) (EvE.field (r := .ptr w.cb 80) f1 (by simp only [ptrAddN, r.T.st.env.ctx]; rw [if_pos (by omega)]))
          (by simp only [ptrAddN, r.T.st.env.ctx]; rw [if_pos (by omega)])
      obtain ⟨fv, hfv⟩ := hb.read
      have e6 := evLoadPtrRaw f3 r.T.st.env.ctx (hfv.ctxTo r.T.st.ctx (by omega))
      refine Goal.iteT (te_ptrRaw e6).lnot (fun _ => ?_) fun h0 => ?_
      · obtain ⟨m3, c3, hx, T, he⟩ := bufErr_step (lc := l) r.T.st a.h0 (code := 61) (msg := 4775) (by omega)
        exact ⟨_, _, hx, Or.inl ⟨rfl, rfl, none_ (r.nil T) (by fd_mem) (by fd_mem) fun h => absurd he h⟩⟩
      have hread : ¬ Fld w.c0 88 0 := fun h => h0 fun h' => h' (Fld.inj hfv h)
      have hd1 : B64.isDataUri uri ≠ 1 := fun h => by rw [h] at hu; simp at hu
      obtain ⟨b', o', g1, g2, g3, g4, g5⟩ := strC_out (r.fd ⟨40, 16, StrC q (qo + 40) uri⟩ (by fd_mem)).2 r.T.st.env.own r.out.own hne
      have hsrc : ∀ m' A', w.To m2 A2 c2 m' A' c2 Nil → At m' b' o' uri := fun m' A' T => by
        have h1 := (r.fd ⟨40, 16, StrC q (qo + 40) uri⟩ (by fd_mem)).2.step T.step (fun _ _ _ _ h => h.elim) T.st.env.nodup
        obtain ⟨b2, o2, k1, k2, k3, k4, _⟩ := strC_out h1 T.st.env.own r.out.own hne
        have k5 := T.at (r.out.sub (qo' := qo) (n' := 128) (Nat.le_refl _) (Nat.le_refl _)) g3 (by omega) (by simp) (fun _ _ _ h => h.elim)
        obtain ⟨z, z1, z2, z3⟩ := k3
        obtain ⟨z', z1', _, z3'⟩ := k5
        rw [z1] at z1'; cases z1'
        rw [encodeLE_length] at z3 z3'
        have e := congrArg decodeLE (z3.symm.trans z3')
        rw [decodeLE_encodeLE, decodeLE_encodeLE] at e
        simp only [ptrPack] at e
        have : b2 = b' ∧ o2 = o' := ptr_split k1 g1 (by omega) (by omega) e
        rw [← this.1, ← this.2]; exact k4.left
      refine pay_step r (by fd_mem) a (buffer_file_ok hb.base hread r.T.st r.out hz g1 (by omega) hux.2.1 g3 hux.1 hsrc
        (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.hp) EvArgs.nil))) fun he n h => ?_
      obtain ⟨hs, f, hf, rfl⟩ := h
      exact hQ he (fun u' => if u' = uri then some f else none) _ (fun h => absurd h hread) (fun u' d hd => by
        split at hd
        · rename_i e; cases hd; rw [e]; exact hf.back r.T.st.scr
        · cases hd) (by simp [paySpec, hne, hd1, hs])
  · have hu : uri = [] := by simpa using h'
    refine Goal.skip (Or.inl ⟨rfl, rfl, none_ r (by fd_mem) (by fd_mem) fun he => hQ he (fun _ => none) ⟨0, .bytes []⟩ (fun _ => rfl) (fun _ _ h => by cases h) ?_⟩)
    subst hu
    unfold paySpec
    rw [if_pos rfl]
    split
    · have : bv ≠ 0 := hbn.2 (by simp)
      simp [this] at h
    · rfl

end World
end GlTF.C.Proofs
