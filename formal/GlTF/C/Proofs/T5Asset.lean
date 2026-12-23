/-
  T5: the asset object and the version check.
-/
import GlTF.C.Proofs.T5BufferObj

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A character read as `(int)p[i]`. -/
def chE (iE : Expr) : Expr := .cast IntTy.i32 (.load (.int ⟨8, true⟩) (.index (.var 0) iE 1))
def chV (c : UInt8) : Val := .int IntTy.i32 (IntTy.i32.wrap (IntTy.i8.toInt c.toNat))

theorem ch_ev {rr : Bool} {lc : Locals} {m : Mem} {b o i : Nat} {s : Bytes} {c : UInt8} {iE : Expr} {t : IntTy} (h0 : lc 0 = some (.ptr b o)) (h : At m b o (s ++ [0]))
    (hi : EvE Gen.prog ⟨lc, m, rr⟩ iE (.int t i)) (ht : t.toInt i = (i : Int)) (hc : s[i]? = some c) :
    EvE Gen.prog ⟨lc, m, rr⟩ (chE iE) (chV c) := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  have hlt : i < s.length := (List.getElem?_eq_some_iff.1 hc).1
  have h1' : o + (s.length + 1) ≤ blk.length := by simpa using h1
  have hb : blk[o + i]? = some c := by
    have := congrArg (·[i]?) h2
    rw [List.getElem?_take_of_lt (by simp; omega), List.getElem?_drop, List.getElem?_append_left hlt, hc] at this
    exact this
  refine EvE.cast (va := .int IntTy.i8 c.toNat) (EvE.load (v := .int IntTy.i8 c.toNat) (EvE.index (r := .ptr b (o + i)) (EvE.var h0) hi ?_) ?_) rfl
  · cases hsg : t.signed with
    | true =>
      simp only [hsg, if_true, ht, ptrAdd, hm]
      have hc' : (o : Int) + (i : Int) * ((1 : Nat) : Int) = ((o + i : Nat) : Int) := by push_cast; omega
      rw [hc']; simp only [Int.toNat_natCast]
      exact if_pos ⟨by omega, by omega⟩
    | false =>
      simp only [hsg, Bool.false_eq_true, if_false, ptrAddN, hm, Nat.mul_one]
      exact if_pos (by omega)
  · have hr : (blk.drop (o + i)).take 1 = [c] := by
      rw [List.take_one, List.head?_drop, hb]; rfl
    simp only [load, readBytes, hm, Ty.size, show (IntTy.mk 8 true).bytes = 1 from rfl, show o + i + 1 ≤ blk.length by omega, if_true,
      Res.bind_eq, Res.bind_ok, hr]
    simp [decodeLE, IntTy.i8]

theorem chV_eq (c : UInt8) : chV c = .int IntTy.i32 (if c.toNat < 128 then c.toNat else c.toNat + 4294967040) := by
  have := c.toNat_lt
  unfold chV
  congr 1
  by_cases h : c.toNat < 128
  · have e : IntTy.i8.toInt c.toNat = (c.toNat : Int) := by simp [IntTy.toInt, IntTy.i8]; omega
    rw [e, if_pos h]; simp [IntTy.wrap, IntTy.i32, IntTy.modulus]; omega
  · have e : IntTy.i8.toInt c.toNat = (c.toNat : Int) - 256 := by
      simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]; rw [if_pos (by simp; omega)]; rfl
    rw [e, if_neg h]
    show (((c.toNat : Int) - 256) % ((2 ^ 32 : Nat) : Int)).toNat = _
    rw [show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl]; omega

theorem i32_small {n : Nat} (h : n < 2147483648) : IntTy.i32.toInt n = (n : Int) := by simp [IntTy.toInt, IntTy.i32]; omega
theorem i32_big {n : Nat} (h : 2147483648 ≤ n) : IntTy.i32.toInt n = (n : Int) - 4294967296 := by
  have h1 : IntTy.i32.signed = true ∧ n ≥ 2 ^ (IntTy.i32.width - 1) := ⟨rfl, by show (2147483648 : Nat) ≤ n; exact h⟩
  unfold IntTy.toInt; rw [if_pos h1]; rfl

theorem ch_int (c : UInt8) : ∃ n, chV c = .int IntTy.i32 n ∧ n < 4294967296 ∧
    IntTy.i32.toInt n = if c.toNat < 128 then (c.toNat : Int) else (c.toNat : Int) - 256 := by
  have := c.toNat_lt
  refine ⟨_, chV_eq c, by split <;> omega, ?_⟩
  by_cases h : c.toNat < 128
  · rw [if_pos h, if_pos h, i32_small (by omega)]
  · rw [if_neg h, if_neg h, i32_big (by omega)]
    show ((c.toNat + 4294967040 : Nat) : Int) - 4294967296 = _
    omega

theorem i32_cmp {n k : Nat} (hn : n < 4294967296) (hk : k < 2147483648) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 k) = .ok (boolVal (decide (IntTy.i32.toInt n < k))) ∧
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 k) = .ok (boolVal (decide ((k : Int) < IntTy.i32.toInt n))) ∧
    evalBin .ne (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 k) = .ok (boolVal (decide (IntTy.i32.toInt n ≠ k))) := by
  have e := i32_small hk
  have hne : IntTy.i32.toInt n = k ↔ n = k := by
    by_cases h : n < 2147483648
    · rw [i32_small h]; omega
    · rw [i32_big (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, e, show IntTy.i32.signed = true from rfl]
  · simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, e, show IntTy.i32.signed = true from rfl]
  · simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, e, hne]

theorem ch_ne (c : UInt8) (k : Nat) (hk : k < 128) :
    evalBin .ne (some IntTy.i32) (chV c) (.int IntTy.i32 k) = .ok (boolVal (decide (c.toNat ≠ k))) := by
  have := c.toNat_lt
  obtain ⟨n, h1, h2, h3⟩ := ch_int c
  rw [h1, (i32_cmp h2 (by omega)).2.2, h3]
  congr 3
  exact propext (by split <;> omega)

theorem ch_lt (c : UInt8) : evalBin .lt (some IntTy.i32) (chV c) (.int IntTy.i32 48) = .ok (boolVal (decide (c.toNat < 48 ∨ 128 ≤ c.toNat))) := by
  have := c.toNat_lt
  obtain ⟨n, h1, h2, h3⟩ := ch_int c
  rw [h1, (i32_cmp h2 (by omega)).1, h3]
  congr 3
  exact propext (by split <;> omega)

theorem ch_gt (c : UInt8) : evalBin .gt (some IntTy.i32) (chV c) (.int IntTy.i32 57) = .ok (boolVal (decide (57 < c.toNat ∧ c.toNat < 128))) := by
  have := c.toNat_lt
  obtain ⟨n, h1, h2, h3⟩ := ch_int c
  rw [h1, (i32_cmp h2 (by omega)).2.1, h3]
  congr 3
  exact propext (by split <;> omega)

def digit (d : UInt8) : Bool := 0x30 ≤ d && d ≤ 0x39

theorem digit_iff (d : UInt8) : digit d = !(decide (d.toNat < 48 ∨ 128 ≤ d.toNat) || decide (57 < d.toNat ∧ d.toNat < 128)) := by
  have := d.toNat_lt
  simp only [digit, UInt8.le_iff_toNat_le, show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl]
  rw [Bool.eq_iff_iff]; simp; omega

theorem u32_int (n : Nat) : IntTy.u32.toInt n = (n : Int) := by simp [IntTy.toInt, IntTy.u32]

theorem ev_lor' {s : State} {a b : Expr} {x y : Bool} (ha : EvE Gen.prog s a (boolVal x)) (hb : x = false → EvE Gen.prog s b (boolVal y)) :
    EvE Gen.prog s (.lor a b) (boolVal (x || y)) := ev_lor ha hb

theorem version_loop {rr : Bool} {lc : Locals} {m : Mem} {b o : Nat} {s : Bytes} (hs : s.length < 4294967296) (h0 : lc 0 = some (.ptr b o))
    (h1 : lc 1 = some (.int IntTy.u32 s.length)) (h : At m b o (s ++ [0])) : ∀ (n i : Nat), s.length - i = n → i ≤ s.length →
    lc 2 = some (.int IntTy.u32 i) → ∃ r lc', ExS Gen.prog ⟨lc, m, rr⟩ Gen.tg3_gltf_version_supported_loop0 r ⟨lc', m, rr⟩ ∧
      if (s.drop i).all digit then r = .normal else r = .ret (some (.int IntTy.i32 0)) := by
  intro n
  induction n generalizing lc with
  | zero =>
    intro i hn hi h2
    have hc : EvE Gen.prog ⟨lc, m, rr⟩ (.bin .lt (some IntTy.u32) (.var 2) (.var 1)) (boolVal false) :=
      EvE.bin (EvE.var h2) (EvE.var h1) (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]; omega)
    refine ⟨.normal, lc, ExS.loop_brk (ExS.ite (bc := false) hc rfl ExS.brk), ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i hn hi h2
    have hlt : i < s.length := by omega
    have hc : EvE Gen.prog ⟨lc, m, rr⟩ (.bin .lt (some IntTy.u32) (.var 2) (.var 1)) (boolVal true) :=
      EvE.bin (EvE.var h2) (EvE.var h1) (by simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]; omega)
    have hg : s[i]? = some s[i] := List.getElem?_eq_getElem hlt
    have e := ch_ev (rr := rr) (iE := .var 2) h0 h (EvE.var h2) (u32_int i) hg
    have e1 := ev_lor (EvE.bin e (EvE.const _) (ch_lt s[i])) fun _ => EvE.bin e (EvE.const _) (ch_gt s[i])
    rw [List.drop_eq_getElem_cons hlt, List.all_cons, digit_iff s[i]]
    generalize (decide (s[i].toNat < 48 ∨ 128 ≤ s[i].toNat) || decide (57 < s[i].toNat ∧ s[i].toNat < 128)) = x at e1
    cases x with
    | true => exact ⟨_, lc, ExS.loop_ret (ExS.ite (bc := true) hc rfl (ExS.ite (bc := true) e1 rfl (ExS.ret (EvE.const _)))), by simp; rfl⟩
    | false =>
      obtain ⟨r, lc', hx, hr⟩ := ih (lc := lc.upd 2 (.int IntTy.u32 (i + 1))) h0 h1 (i + 1) (by omega) (by omega) rfl
      refine ⟨r, lc', ExS.loop_next (ExS.ite (bc := true) hc rfl (ExS.ite (bc := false) e1 rfl ExS.skip)) (Or.inl rfl)
        (ExS.set (v := .int IntTy.u32 (i + 1)) ?_) hx, by simpa using hr⟩
      refine EvE.cast (va := .int IntTy.u32 (i + 1)) (EvE.bin (va := .int IntTy.u32 i) (EvE.cast (EvE.var (i := 2) (v := .int IntTy.u32 i) h2) ?_) (EvE.const _) ?_) ?_
      · simp [evalCast, IntTy.u32, IntTy.modulus]; omega
      · simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus]; omega
      · simp [evalCast, IntTy.u32, IntTy.modulus]; omega

/-- `tg3_gltf_version_supported(s.data, s.len)` for a non-empty string. -/
theorem version_ev {rr : Bool} {lc : Locals} {m : Mem} {b o : Nat} {s : Bytes} {pE lE : Expr} (hs : s.length < 4294967296)
    (hp : EvE Gen.prog ⟨lc, m, rr⟩ pE (.ptr b o)) (hl : EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 s.length))
    (h : At m b o (s ++ [0])) : EvE Gen.prog ⟨lc, m, rr⟩ (.call 153 [pE, lE]) (boolVal (versionSupported s)) := by
  have hx : ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [.ptr b o, .int IntTy.u32 s.length], m, true⟩ Gen.tg3_gltf_version_supported.body
      (.ret (some (boolVal (versionSupported s)))) s' := by
    generalize hl : frameLocals [0, 1] [.ptr b o, .int IntTy.u32 s.length] = l
    have h0 : l 0 = some (.ptr b o) := by rw [← hl]; rfl
    have h1 : l 1 = some (.int IntTy.u32 s.length) := by rw [← hl]; rfl
    have c1 : EvE Gen.prog ⟨l, m, true⟩ (.bin .lt (some IntTy.u32) (.var 1) (.cast IntTy.u32 (.const (.int IntTy.i32 3))))
        (boolVal (decide (s.length < 3))) := EvE.bin (EvE.var h1) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 3 (by omega))) (by
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
    have c2 := EvE.lor_false (evLnotPtr (EvE.var h0)) rfl c1 (truthy_boolVal _)
    match s, hl, h, h1, c2 with
    | [], _, _, _, c2 => exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) c2 rfl (ExS.ret (EvE.const _)))⟩
    | [x], _, _, _, c2 => exact ⟨_, by
        have : versionSupported [x] = false := by unfold versionSupported; split <;> simp_all
        rw [this]; exact ExS.seq_ret (ExS.ite (bc := true) c2 rfl (ExS.ret (EvE.const _)))⟩
    | [x, y], _, _, _, c2 => exact ⟨_, by
        have : versionSupported [x, y] = false := by unfold versionSupported; split <;> simp_all
        rw [this]; exact ExS.seq_ret (ExS.ite (bc := true) c2 rfl (ExS.ret (EvE.const _)))⟩
    | x :: y :: z :: ds, _, h, h1, c2 =>
      have g2 : ExS Gen.prog ⟨l, m, true⟩ _ .normal ⟨l, m, true⟩ := ExS.ite (bc := false) (a := .ret (some (.const (.int IntTy.i32 0)))) c2
        (by rw [truthy_boolVal]; simp) ExS.skip
      have e0 := ch_ev (rr := true) (iE := .const (.int IntTy.i32 0)) (i := 0) (c := x) h0 h (EvE.const _) rfl rfl
      have e1 := ch_ev (rr := true) (iE := .const (.int IntTy.i32 1)) (i := 1) (c := y) h0 h (EvE.const _) rfl rfl
      have e2 := ev_lor' (EvE.bin e0 (EvE.const _) (ch_ne x 50 (by omega))) fun _ => EvE.bin e1 (EvE.const _) (ch_ne y 46 (by omega))
      have hv : versionSupported (x :: y :: z :: ds) = (!(decide (x.toNat ≠ 50) || decide (y.toNat ≠ 46)) && (z :: ds).all digit) := by
        by_cases hx : x = 0x32
        · by_cases hy : y = 0x2e
          · subst hx; subst hy; simp [versionSupported, show digit = (fun d : UInt8 => decide (48 ≤ d) && decide (d ≤ 57)) from rfl]
          · have : y.toNat ≠ 46 := fun h => hy (UInt8.toNat_inj.1 h)
            unfold versionSupported; split
            · simp_all
            · simp [this]
        · have : x.toNat ≠ 50 := fun h => hx (UInt8.toNat_inj.1 h)
          unfold versionSupported; split
          · simp_all
          · simp [this]
      rw [hv]
      generalize (decide (x.toNat ≠ 50) || decide (y.toNat ≠ 46)) = k at e2
      cases k with
      | true => exact ⟨_, ExS.seq g2 (ExS.seq_ret (ExS.ite (bc := true) e2 rfl (ExS.ret (EvE.const _))))⟩
      | false =>
        obtain ⟨r, lc', hx, hr⟩ := version_loop (rr := true) (lc := l.upd 2 (.int IntTy.u32 2)) hs h0 h1 h _ 2 rfl (by simp) rfl
        have s2 := ExS.set (p := Gen.prog) (s := ⟨l, m, true⟩) (i := 2) (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 2)) (vfree_cast_u32_i32 2 (by omega)))
        have g3 := ExS.ite (p := Gen.prog) (a := .ret (some (.const (.int IntTy.i32 0)))) (bc := false) e2 rfl ExS.skip
        simp only [List.drop_succ_cons, List.drop_zero] at hr
        cases hd : (z :: ds).all digit with
        | true =>
          rw [hd, if_pos rfl] at hr; subst hr
          exact ⟨_, ExS.seq g2 (ExS.seq g3 (ExS.seq (ExS.seq s2 hx) (ExS.ret (EvE.const _))))⟩
        | false =>
          rw [hd, if_neg (by simp)] at hr; subst hr
          exact ⟨_, ExS.seq g2 (ExS.seq g3 (ExS.seq_ret (ExS.seq s2 hx)))⟩
  obtain ⟨s', hx⟩ := hx
  exact EvE.call (fn := Gen.tg3_gltf_version_supported) (EvArgs.cons hp (EvArgs.cons hl EvArgs.nil)) rfl rfl hx

namespace World
variable {w : World}

def AssetC (q qo : Nat) (v : Bytes) (m : Mem) : Prop := StrC q (qo + 0) v m

/-- Reporting an error whose message reads memory outside the context. -/
theorem err_step' {m : Mem} {A : Arena} {c : Block} {lc : Locals} {args : List Expr} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (ha : ∀ m' c', w.To m A c m' A c' Nil → ∀ e ∈ args, ∃ v, EvE Gen.prog ⟨lc, m', false⟩ e v)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (errJ args) .normal ⟨lc, m', false⟩ ∧ w.To m A c m' A c' Nil ∧ hasErr c' := by
  have hl := S.env.ctxLen
  have hE := CtxTo.setErr S.env.ctxLen
  obtain ⟨E, T⟩ := S.env.setCtx hE.1 (fun _ _ => False)
  have T' := S.next E hE.1 (fun _ => hE.2) T fun _ _ _ h => h
  obtain ⟨vs, hvs⟩ := evArgs_ex (ha _ _ T')
  obtain ⟨v0, e1, e2⟩ := T'.st.env.ctxErr.ev (cq := 0) (rr := false) h0 T'.st.env.ctx
  exact ⟨_, _, ExS.seq (ExS.store (evFieldVar h0 S.env.ctx (by omega)) (EvE.const _) rfl
    (by
      have h := store_int m w.cb 284 c S.env.ctx IntTy.i32 1 (show 284 + 4 ≤ _ by omega)
      simpa [show IntTy.i32.bytes = 4 from rfl] using h)) (ExS.sink hvs rfl (hvs.sinkOk hhd e1 e2)), T', hE.2⟩

theorem asset_ok (hopt : w.Opts) : w.ObjOk 154 136 AssetC FromJson.asset := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_asset) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  generalize frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo] = l at a ⊢
  refine Goal.zero [Sz q qo 0, Sz q qo 16, Sz q qo 32, Sz q qo 48] S O a.hp (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "version" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m A c v r => ?_
  norm_run r
  refine Goal.string false "generator" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m A c x1 r => ?_
  norm_run r
  refine Goal.string false "minVersion" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m A c x2 r => ?_
  norm_run r
  refine Goal.string false "copyright" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _) fun m A c x3 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  have hsv : StrC q (qo + 0) v m := r.now (off := 0) (wd := 16) (by fd_mem)
  obtain ⟨blk, hO⟩ := r.out.ex
  have hOl := hO.len
  have e3 : EvE Gen.prog ⟨l, m, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 2) 0) 8)) (.int IntTy.u32 v.length) :=
    ld32 (d := 8) r.out a.hp rfl (by omega) hsv.1 hsv.2.1 rfl
  have done : (¬ hasErr c → v = [] ∨ versionSupported v = true) →
      Wp (w.Fin _ _ _ q qo 136 AssetC (FromJson.asset ov)) l m (.ret (some (.const (.int IntTy.i32 1)))) := fun h => by
    refine Goal.ret (EvE.const _) (Run.fin (s' := ⟨l, m, false⟩) r v (Or.inr ⟨_, rfl⟩) (fun m h => h (⟨0, 16, StrC q (qo + 0) v⟩ : Fd) (by fd_mem)) fun he hq => ?_)
    obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ := hq
    simp [FromJson.asset, h1, h2, h3, h4, h he]
  rcases hsv.2.2 with ⟨hv0, hp⟩ | ⟨b, o, hb, ho, hp, hd⟩
  · have ep : EvE Gen.prog ⟨l, m, false⟩ (.load .ptr (.field (.field (.var 2) 0) 0)) .null :=
      evLoadNullAt (r.out.offE (j := 2) (d := 0) a.hp rfl (by omega)) hO.mem (hp.fld hO.mem (by decide))
    exact Goal.seq (ExS.ite (bc := false) (EvE.land_false ep rfl) rfl ExS.skip) (done fun _ => Or.inl hv0)
  have ep : EvE Gen.prog ⟨l, m, false⟩ (.load .ptr (.field (.field (.var 2) 0) 0)) (.ptr b o) :=
    evLoadFldPtr' (r.out.offE (j := 2) (d := 0) a.hp rfl (by omega)) hO.mem (hp.fld hO.mem (by simp only [ptrPack]; omega)) (by omega) (by omega)
  have eg : EvE Gen.prog ⟨l, m, false⟩ (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.field (.var 2) 0) 8))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (boolVal (decide (v ≠ []))) :=
    EvE.bin e3 (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega))) (by
      cases v <;> simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal])
  have ec := EvE.land_true ep rfl eg (truthy_boolVal _)
  have ev := ev_lnot (version_ev hsv.2.1 ep e3 hd)
  by_cases h0 : v = []
  · exact Goal.seq (ExS.ite (bc := false) ec (by simp [h0, truthy_boolVal]) ExS.skip) (done fun _ => Or.inl h0)
  cases hs : versionSupported v with
  | true =>
    rw [hs] at ev
    exact Goal.seq (ExS.ite (bc := true) ec (by simp [h0, truthy_boolVal]) (ExS.ite (bc := false) ev rfl ExS.skip)) (done fun _ => Or.inr hs)
  | false =>
    rw [hs] at ev
    obtain ⟨m', c', hx, T, he⟩ := err_step' (lc := l) r.T.st a.h0 (args := [.load .ptr (.field (.var 0) 8), .load .ptr (.field (.var 0) 0), .cast IntTy.u32 (.const (.int IntTy.i32 2)),
          .cast IntTy.u32 (.const (.int IntTy.i32 33)), .const (.ptr 4096 4312), .const (.ptr 4096 4350), .cast IntTy.i32 (.load (.int IntTy.u32) (.field (.field (.var 2) 0) 8)),
          .load .ptr (.field (.field (.var 2) 0) 0)]) (fun m1 c1 T1 => by
            have r1 := r.nil T1
            have hsv' : StrC q (qo + 0) v m1 := r1.now (off := 0) (wd := 16) (by fd_mem)
            have e3' : EvE Gen.prog ⟨l, m1, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 2) 0) 8)) (.int IntTy.u32 v.length) :=
              ld32 (d := 8) r1.out a.hp rfl (by omega) hsv'.1 hsv'.2.1 rfl
            have ep' : ∃ v, EvE Gen.prog ⟨l, m1, false⟩ (.load .ptr (.field (.field (.var 2) 0) 0)) v := by
              obtain ⟨blk, hO⟩ := r1.out.ex
              have hOl := hO.len
              rcases hsv'.2.2 with ⟨_, hp⟩ | ⟨b, o, hb, ho, hp, _⟩
              · exact ⟨_, evLoadNullAt (r1.out.offE (j := 2) (d := 0) a.hp rfl (by omega)) hO.mem (hp.fld hO.mem (by decide))⟩
              · exact ⟨_, evLoadFldPtr' (r1.out.offE (j := 2) (d := 0) a.hp rfl (by omega)) hO.mem
                  (hp.fld hO.mem (by simp only [ptrPack]; omega)) (by omega) (by omega)⟩
            have h0 := a.h0
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
            exact ⟨ctxp T1.st h0 (by omega), ctxp T1.st h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩,
              ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast e3' rfl⟩, ep'⟩)
    exact ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) ec (by simp [h0, truthy_boolVal]) (ExS.ite (bc := true) ev rfl (ExS.seq hx (ExS.ret (EvE.const _))))),
      Run.fin (s' := ⟨l, m', false⟩) (r.nil T) v (Or.inr ⟨_, rfl⟩) (fun m h => h (⟨0, 16, StrC q (qo + 0) v⟩ : Fd) (by fd_mem)) fun h => absurd he h⟩

end World
end GlTF.C.Proofs
