/-
  T5: buffers in external files (`tg3__external_path`, `tg3__load_external_file`,
  `tg3__parse_buffer_file`).
-/
import GlTF.C.Proofs.ExtPercent

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m m' m0 m1 m2 : Mem} {A A' A0 A1 : Arena} {c c' c0 c1 : Block} {q qo : Nat} {lc : Locals} {os : List Nat}

theorem copy_ctx (S : w.St m A c) {de se ne : Expr} {d k b o : Nat} {blk : Block} {t : IntTy} (hd : EvE Gen.prog ⟨lc, m, false⟩ de (.ptr w.cb d))
    (hs : EvE Gen.prog ⟨lc, m, false⟩ se (.ptr b o)) (hn : EvE Gen.prog ⟨lc, m, false⟩ ne (.int t k)) (hb : m b = some blk)
    (hbo : o + k ≤ blk.length) (hne : b ≠ w.cb) (h2 : d + k ≤ c.length) :
    ∃ bs : Bytes, bs.length = k ∧ ExS Gen.prog ⟨lc, m, false⟩ (.memcpy de se ne) .normal ⟨lc, m.upd w.cb (splice c d bs), false⟩ ∧ (blk.drop o).take k = bs := by
  have hl : ((blk.drop o).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  refine ⟨_, hl, ExS.memcpy hd hs hn rfl ?_, rfl⟩
  simp only [memcpyMem, hne.symm, false_and, if_false, readBytes, hb, hbo, if_true]
  exact writeBytes_eq m w.cb d c S.env.ctx _ (by omega)

theorem ev_path (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {n : Nat} (h5 : lc 5 = some (.int IntTy.u32 n)) (hn : n ≤ 4096) :
    EvE Gen.prog ⟨lc, m, false⟩ (.index (.field (.var 0) 320) (.var 5) 1) (.ptr w.cb (320 + n)) := by
  have hl := S.env.ctxRoom
  refine EvE.index (evFieldVar (o := 320) h0 S.env.ctx (by omega)) (EvE.var h5) ?_
  simp only [IntTy.u32, ptrAddN, S.env.ctx, Bool.false_eq_true, if_false, Nat.mul_one]
  rw [if_pos (by omega)]

/-- `ctx->path` starts with the bytes `p`. -/
def PathAt (c : Block) (p : Bytes) : Prop := (c.drop 320).take p.length = p

theorem PathAt.append {c : Block} {p bs : Bytes} (h : PathAt c p) (hl : 320 + p.length + bs.length ≤ c.length) :
    PathAt (splice c (320 + p.length) bs) (p ++ bs) := by
  unfold PathAt at h ⊢
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop, splice_getElem? _ _ _ (by omega), List.length_append]
  by_cases h1 : i < p.length
  · have e := congrArg (·[i]?) h
    simp only [List.getElem?_take, List.getElem?_drop, if_pos h1] at e
    rw [List.getElem?_append_left h1, if_pos (by omega), if_pos (by omega), e]
  · rw [List.getElem?_append_right (by omega)]
    by_cases h2 : i < p.length + bs.length
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2, List.getElem?_eq_none (by omega)]

/-- `tg3__external_path(ctx, uri, len)`: 0, or the length of `joinPath dir uri`, which is in `ctx->path` with a NUL. -/
theorem path_call (hbase : w.BaseOk) (S : w.St m A c) {args : List Expr} {ub uo : Nat} {u : Bytes} (hu : At m ub uo u) (hub : ub ≠ w.cb)
    (hul : u.length < 4294967296) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, .ptr ub uo, .int IntTy.u32 u.length]) :
    ∃ m' c' n, ExS Gen.prog ⟨lc, m, false⟩ (.call (some 3) 227 args) .normal ⟨lc.upd 3 (.int IntTy.u32 n), m', false⟩ ∧ w.To m A c m' A c' Nil ∧
      n < 4096 ∧ (n = 0 ∨ (joinPath w.dir u).length = n ∧ PathAt c' (joinPath w.dir u ++ [0])) := by
  have hcl := S.env.ctxRoom
  let Post : Outcome → State → Prop := fun o s => ∃ c' n, o = .ret (some (.int IntTy.u32 n)) ∧ w.To m A c s.mem A c' Nil ∧ n < 4096 ∧
    (n = 0 ∨ (joinPath w.dir u).length = n ∧ PathAt c' (joinPath w.dir u ++ [0]))
  suffices X : Wp Post (frameLocals [0, 1, 2] [.ptr w.cb 0, .ptr ub uo, .int IntTy.u32 u.length]) m Gen.tg3__external_path.body by
    obtain ⟨o, s', hx, c', n, rfl, h⟩ := X
    exact ⟨s'.mem, c', n, ExS.call_dst (fn := Gen.tg3__external_path) ha rfl rfl hx, h⟩
  generalize hl0 : frameLocals [0, 1, 2] [.ptr w.cb 0, .ptr ub uo, .int IntTy.u32 u.length] = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some (.ptr ub uo) := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.int IntTy.u32 u.length) := by rw [← hl0]; rfl
  unfold Gen.tg3__external_path
  obtain ⟨bv, bl, f1, f2, hbv⟩ := hbase
  have e1 : EvE Gen.prog ⟨l0, m, false⟩ (.load .ptr (.field (.var 0) 248)) bv := by
    rcases hbv with ⟨rfl, _⟩ | ⟨b, o, blk, rfl, _, h1, h2, _⟩
    · exact ctx_field_ptr (x := none) S (evFieldVar (j := 0) (o := 248) b0 S.env.ctx (by omega)) (by rw [Nat.zero_add]; exact f1) (by simp) (by omega)
    · exact ctx_ptr_at S b0 f1 h1 h2 (by omega)
  refine Goal.seq (ExS.set (i := 3) e1) ?_
  have hf := S.fld32 f2 (by omega)
  have hbl : bl < 4294967296 := hf.2.2
  have e2 : EvE Gen.prog ⟨l0.upd 3 bv, m, false⟩ (.load (.int IntTy.u32) (.field (.var 0) 256)) (.int IntTy.u32 bl) :=
    evLoadIntAt _ m false _ w.cb 256 c IntTy.u32 4 bl
      (by have := evFieldVar (lc := l0.upd 3 bv) (rr := false) (j := 0) (o := 256) b0 S.env.ctx (by omega); rwa [Nat.zero_add] at this) rfl
      S.env.ctx hf.1 (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hf.2.2) hf.2.1
  refine Goal.seq (ExS.set (i := 4) e2) (Goal.seq (ExS.set (i := 5) (v := .int IntTy.u32 0) ev0u32) ?_)
  generalize hl1 : ((l0.upd 3 bv).upd 4 (.int IntTy.u32 bl)).upd 5 (.int IntTy.u32 0) = l1
  have c0 : l1 0 = some (.ptr w.cb 0) := by rw [← hl1]; exact b0
  have c1 : l1 1 = some (.ptr ub uo) := by rw [← hl1]; exact b1
  have c2 : l1 2 = some (.int IntTy.u32 u.length) := by rw [← hl1]; exact b2
  have c3 : l1 3 = some bv := by rw [← hl1]; rfl
  have c4 : l1 4 = some (.int IntTy.u32 bl) := by rw [← hl1]; rfl
  have c5 : l1 5 = some (.int IntTy.u32 0) := by rw [← hl1]; rfl
  have zero : ∀ {l' : Locals}, Wp Post l' m (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) := fun {l'} =>
    ⟨_, _, ExS.ret ev0u32, c, 0, rfl, S.refl _, by omega, Or.inl rfl⟩
  have guard : ∀ {l' : Locals} {e : Expr} {P : Prop} {rest : Stmt}, TE ⟨l', m, false⟩ e P → (¬ P → Wp Post l' m rest) →
      Wp Post l' m (.seq (.ite e (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) .skip) rest) := fun {l' e P rest} t h => by
    obtain ⟨v, x, t1, t2, t3⟩ := t
    refine Goal.guard t1 t2 (fun hx => ?_) fun hx => h fun hP => by rw [t3.2 hP] at hx; cases hx
    obtain ⟨o, s', hx, h⟩ := zero (l' := l')
    obtain ⟨_, n, rfl, _⟩ := id h
    exact ⟨_, _, hx, ⟨_, rfl⟩, h⟩
  refine guard (te_u32ge (EvE.var c2) (EvE.const _) hul (by omega)) fun hu4 => ?_
  -- from here on: append the URI and the NUL
  have tail : ∀ {l' : Locals} {m1 : Mem} {cc : Block} {n : Nat} {pre : Bytes}, pre.length = n → PathAt cc pre → joinPath w.dir u = pre ++ u → l' 0 = some (.ptr w.cb 0) → l' 1 = some (.ptr ub uo) → l' 2 = some (.int IntTy.u32 u.length) →
      l' 5 = some (.int IntTy.u32 n) → w.To m A c m1 A cc Nil → m1 ub = m ub → n + u.length + 1 ≤ 4096 →
      Wp Post l' m1 (.seq (.memcpy (.index (.field (.var 0) 320) (.var 5) 1) (.var 1) (.cast IntTy.u64 (.var 2)))
        (.seq (.set 5 (.bin .add (some IntTy.u32) (.var 5) (.var 2))) (.seq (.store (.int IntTy.i8) (.index (.field (.var 0) 320) (.var 5) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) (.ret (some (.var 5)))))) := fun {l' m1 cc n pre} hpn hpa hjp d0 d1 d2 d5 T hk hn => by
    obtain ⟨ublk, hum, hul1, hub1⟩ := hu
    have hl := T.st.env.ctxRoom
    obtain ⟨bs, hbs, x1, hbe⟩ := copy_ctx T.st (ev_path T.st d0 d5 (by omega)) (EvE.var d1) (EvE.cast (EvE.var d2) (evalCast_u64_u32 _ hul))
      (hk.trans hum) hul1 hub (by omega)
    rw [hub1] at hbe; subst hbe
    have P1 := hpa.append (bs := u) (by omega)
    rw [hpn] at P1
    have T1 := T.trans (scratch_step T.st (bs := u) (d := 320 + n) (by omega) (by omega)) fun _ _ _ _ h => h
    refine Goal.seq x1 (Goal.seq (ExS.set (i := 5) (EvE.bin (EvE.var d5) (EvE.var d2) (add_u32 (by omega)))) ?_)
    have e5 : (l'.upd 5 (.int IntTy.u32 (n + u.length))) 5 = some (.int IntTy.u32 (n + u.length)) := by simp [Locals.upd]
    have hl1 := T1.st.env.ctxRoom
    have x2 : ExS Gen.prog ⟨l'.upd 5 (.int IntTy.u32 (n + u.length)), _, false⟩ (.store (.int IntTy.i8) (.index (.field (.var 0) 320) (.var 5) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal _ :=
      ExS.store (ev_path T1.st (lc := l'.upd 5 (.int IntTy.u32 (n + u.length))) d0 e5 (by omega)) (EvE.cast (v := .int IntTy.i8 0) (EvE.const _) rfl) rfl
        (store_int _ w.cb (320 + (n + u.length)) _ T1.st.env.ctx IntTy.i8 0 (show 320 + (n + u.length) + 1 ≤ _ by omega))
    have T2 := T1.trans (scratch_step T1.st (bs := encodeLE IntTy.i8.bytes 0) (d := 320 + (n + u.length)) (by omega)
      (show 320 + (n + u.length) + 1 ≤ _ by omega)) fun _ _ _ _ h => h
    exact Goal.seq x2 ⟨_, _, ExS.ret (EvE.var e5), _, _, rfl, T2, by omega, Or.inr ⟨by rw [hjp, List.length_append, hpn], by
      rw [hjp]
      have := P1.append (bs := [0]) (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.length_append, hpn] at this⟩⟩
  have t := TE.land (b := (.bin .gt (some IntTy.u32) (.var 4) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) (Q := 0 < bl)
    (show TE ⟨l1, m, false⟩ (.var 3) (bv ≠ .null) by
      rcases hbv with ⟨rfl, _⟩ | ⟨b, o, _, rfl, _⟩
      · exact (TE.null (EvE.var c3)).congr (by simp)
      · exact (TE.ptr (EvE.var c3)).congr (by simp)) fun _ => te_u32gt (EvE.var c4) ev0u32 hbl (by omega)
  by_cases hc : bv ≠ .null ∧ 0 < bl
  rotate_left
  · exact Goal.seq (t.ite (st := .seq _ _) (fun h => absurd h hc) fun _ => ExS.skip) (tail (n := 0) (pre := []) rfl rfl (by
      have : w.dir = [] := by
        rcases hbv with ⟨_, h⟩ | ⟨b, o, blk, rfl, _, _, _, _, _, h⟩
        · exact h
        · have : bl = 0 := Nat.eq_zero_of_not_pos fun h => hc ⟨by simp, h⟩
          rw [h, this]; rfl
      simp [joinPath, this]) c0 c1 c2 c5 (S.refl _) rfl (by omega))
  obtain ⟨v, x, t1, t2, t3⟩ := t
  obtain rfl : x = true := t3.2 hc
  obtain ⟨b, o, blk, rfl, hJ, hb1, hb2, hbm, hbo, hdir⟩ := hbv.resolve_left fun h => hc.1 h.1
  have hmb := (S.ro b hJ).1.trans hbm
  have hbcb : b ≠ w.cb := fun e => (S.ro b hJ).2.2.1 (Or.inr (Or.inr (Or.inl e)))
  -- the block either returns 0 or ends normally
  refine Goal.either (fun l' m1 => ∃ cc n, l' 0 = some (.ptr w.cb 0) ∧ l' 1 = some (.ptr ub uo) ∧ l' 2 = some (.int IntTy.u32 u.length) ∧
      l' 5 = some (.int IntTy.u32 n) ∧ w.To m A c m1 A cc Nil ∧ m1 ub = m ub ∧ n + u.length + 1 ≤ 4096 ∧ ∃ pre : Bytes, pre.length = n ∧ PathAt cc pre ∧ joinPath w.dir u = pre ++ u) ?_
    (fun l' m1 ⟨cc, n, h0, h1, h2, h3, h4, h5, h6, _, k1, k2, k3⟩ => tail k1 k2 k3 h0 h1 h2 h3 h4 h5 h6)
  suffices Y : ∃ o s', ExS Gen.prog ⟨l1, m, false⟩ (.seq (.ite (.bin .ge (some IntTy.u32) (.var 4) (.bin .sub (some IntTy.u32) (.bin .sub (some IntTy.u32) (.const (.int IntTy.u32 4096)) (.var 2)) (.const (.int IntTy.u32 1)))) (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) .skip) (.seq (.memcpy (.field (.var 0) 320) (.var 3) (.cast IntTy.u64 (.var 4))) (.seq (.set 5 (.var 4)) (.ite (.land (.bin .ne (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 3) (.bin .sub (some IntTy.u32) (.var 4) (.const (.int IntTy.u32 1))) 1))) (.const (.int IntTy.i32 47))) (.bin .ne (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 3) (.bin .sub (some IntTy.u32) (.var 4) (.const (.int IntTy.u32 1))) 1))) (.const (.int IntTy.i32 92)))) (.seq (.store (.int IntTy.i8) (.index (.field (.var 0) 320) (.var 5) 1) (.cast IntTy.i8 (.const (.int IntTy.i32 47)))) (.set 5 (.bin .add (some IntTy.u32) (.var 5) (.const (.int IntTy.u32 1))))) .skip)))) o s' ∧
      ((o = .normal ∧ s'.ro = false ∧ ∃ cc n, s'.locals 0 = some (.ptr w.cb 0) ∧ s'.locals 1 = some (.ptr ub uo) ∧ s'.locals 2 = some (.int IntTy.u32 u.length) ∧
        s'.locals 5 = some (.int IntTy.u32 n) ∧ w.To m A c s'.mem A cc Nil ∧ s'.mem ub = m ub ∧ n + u.length + 1 ≤ 4096 ∧ ∃ pre : Bytes, pre.length = n ∧ PathAt cc pre ∧ joinPath w.dir u = pre ++ u) ∨ ((∃ r, o = .ret r) ∧ Post o s')) by
    obtain ⟨o, s', hx, h⟩ := Y
    exact ⟨o, s', ExS.ite (bc := true) t1 t2 hx, h⟩
  have tg := te_u32ge (EvE.var (p := Gen.prog) (s := ⟨l1, m, false⟩) c4)
    (EvE.bin (EvE.bin (EvE.const (.int IntTy.u32 4096)) (EvE.var c2) (sub_u32 (by omega) (by omega))) (EvE.const (.int IntTy.u32 1)) (sub_u32 (by omega) (by omega)))
    hbl (show 4096 - u.length - 1 < 4294967296 by omega)
  by_cases hg : 4096 - u.length - 1 ≤ bl
  · obtain ⟨o, s', hx, h⟩ := zero (l' := l1)
    obtain ⟨_, n, rfl, _⟩ := id h
    exact ⟨_, _, ExS.seq_ret (tg.ite (fun _ => hx) fun h => absurd hg h), Or.inr ⟨⟨_, rfl⟩, h⟩⟩
  have x0 := tg.ite (st := .ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) (st' := .skip) (fun h => absurd h hg) fun _ => ExS.skip
  obtain ⟨bs, hbs, x1, hbe⟩ := copy_ctx S (by simpa using evFieldVar (o := 320) c0 S.env.ctx (by omega)) (EvE.var c3) (EvE.cast (EvE.var c4) (evalCast_u64_u32 _ hbl)) hmb hbo hbcb
    (show 320 + bl ≤ c.length by omega)
  have T1 := scratch_step S (bs := bs) (d := 320) (by omega) (by omega)
  rw [← hdir] at hbe
  subst hbe
  have P1 : PathAt (splice c 320 w.dir) w.dir := (show PathAt c [] from rfl).append (by simp; omega)
  have x2 : ExS Gen.prog ⟨l1, m.upd w.cb (splice c 320 w.dir), false⟩ (.set 5 (.var 4)) .normal ⟨l1.upd 5 (.int IntTy.u32 bl), _, false⟩ := ExS.set (EvE.var c4)
  have e5 : (l1.upd 5 (.int IntTy.u32 bl)) 5 = some (.int IntTy.u32 bl) := by simp [Locals.upd]
  have hlen : w.dir.length = bl := hbs
  have ec : EvE Gen.prog ⟨l1.upd 5 (.int IntTy.u32 bl), m.upd w.cb (splice c 320 w.dir), false⟩
      (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 3) (.bin .sub (some IntTy.u32) (.var 4) (.const (.int IntTy.u32 1))) 1))) (.int IntTy.i32 (chr _)) :=
    ev_chr (o := o) (u := w.dir) (i := bl - 1) (blk := blk) (EvE.var (i := 3) c3)
    (EvE.bin (EvE.var (i := 4) c4) (EvE.const (.int IntTy.u32 1)) (sub_u32 hbl (by omega))) (by simp [IntTy.toInt, IntTy.u32]) (by simp [Mem.upd, hbcb, hmb])
    (by rw [hlen]; exact ⟨hbo, hdir.symm⟩) (by rw [hlen]; omega)
  have ts := TE.land (te_ne 47 (by decide) ec) fun _ => te_ne 92 (by decide) ec
  have hk1 : (m.upd w.cb (splice c 320 w.dir)) ub = m ub := by simp [Mem.upd, hub]
  have hl1 := T1.st.env.ctxRoom
  by_cases hs : w.dir.getD (bl - 1) 0 ≠ 47 ∧ w.dir.getD (bl - 1) 0 ≠ 92
  · have x3 : ExS Gen.prog ⟨l1.upd 5 (.int IntTy.u32 bl), _, false⟩ (.store (.int IntTy.i8) (.index (.field (.var 0) 320) (.var 5) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 47)))) .normal _ :=
      ExS.store (ev_path T1.st (lc := l1.upd 5 (.int IntTy.u32 bl)) c0 e5 (by omega)) (EvE.cast (v := .int IntTy.i8 47) (EvE.const _) rfl) rfl
        (store_int _ w.cb (320 + bl) _ T1.st.env.ctx IntTy.i8 47 (show 320 + bl + 1 ≤ _ by omega))
    have T2 := T1.trans (scratch_step T1.st (bs := encodeLE IntTy.i8.bytes 47) (d := 320 + bl) (by omega) (show 320 + bl + 1 ≤ _ by omega)) fun _ _ _ _ h => h
    have x4 := fun mm : Mem => ExS.set (i := 5) (EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l1.upd 5 (.int IntTy.u32 bl), mm, false⟩) (i := 5) e5) (EvE.const (.int IntTy.u32 1)) (add_u32 (show bl + 1 < 4294967296 by omega)))
    exact ⟨_, _, ExS.seq x0 (ExS.seq x1 (ExS.seq x2 (ts.ite (fun _ => ExS.seq x3 (x4 _)) fun h => absurd hs h))),
      Or.inl ⟨rfl, rfl, _, bl + 1, c0, c1, c2, by simp [Locals.upd], T2, by simp [Mem.upd, hub], by omega, w.dir ++ [47], by simp [hlen],
        by have := P1.append (bs := [47]) (by rw [hlen]; simp; omega); rwa [hlen] at this, by
          rw [joinPath, if_neg]; rw [hlen]; rintro (h | h | h)
          · rw [h] at hlen; simp at hlen; omega
          · exact hs.1 h
          · exact hs.2 h⟩⟩
  · exact ⟨_, _, ExS.seq x0 (ExS.seq x1 (ExS.seq x2 (ts.ite (fun h => absurd h hs) fun _ => ExS.skip))),
      Or.inl ⟨rfl, rfl, _, bl, c0, c1, c2, e5, T1, hk1, by omega, w.dir, hlen, P1, by
        rw [joinPath, if_pos]; rw [hlen]
        refine Or.inr (Classical.byContradiction fun h => hs ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩)⟩⟩

/-! ### Reading a file -/

theorem Goal.guardT {Post : Outcome → State → Prop} {lc : Locals} {a rest : Stmt} {e : Expr} {P : Prop} (t : TE ⟨lc, m, false⟩ e P)
    (h1 : P → Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc m a) (h2 : ¬ P → Wp Post lc m rest) : Wp Post lc m (.seq (.ite e a .skip) rest) := by
  obtain ⟨v, x, t1, t2, t3⟩ := t
  exact Goal.guard t1 t2 (fun hx => h1 (t3.1 hx)) fun hx => h2 fun hP => by rw [t3.2 hP] at hx; cases hx

theorem te_u64gt {lc : Locals} {ro : Bool} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u64 x)) (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u64 y)) :
    TE ⟨lc, m, ro⟩ (.bin .gt (some IntTy.u64) a b) (y < x) := TE.bool (evGtU64 _ _ _ _ _ _ _ ha hb) (by simp)

theorem ev0u64 {s : State} : EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) := EvE.cast (EvE.const _) vfree_cast_u64_i32_zero

theorem outs_step (S : w.St m A c) {pv nv : Bytes} (h1 : pv.length = 8) (h2 : nv.length = 8) :
    w.To m A c (m.upd w.cb (outs c 304 pv nv)) A (outs c 304 pv nv) Nil ∧ (outs c 304 pv nv).length = c.length := by
  have hl := S.env.ctxRoom
  have T1 := scratch_step S (bs := pv) (d := 304) (by omega) (by omega)
  have hl1 := T1.st.env.ctxRoom
  have T2 := T1.trans (scratch_step T1.st (bs := nv) (d := 312) (by omega) (by omega)) fun _ _ _ _ h => h
  rw [Mem.upd_upd] at T2
  exact ⟨T2, T2.ctx.len⟩

theorem outs_n {c pv nv : Bytes} (hl : 4416 ≤ c.length) (h1 : pv.length = 8) (h2 : nv.length = 8) : ∃ n, nv = encodeLE 8 n ∧ Fld (outs c 304 pv nv) 312 n := by
  obtain ⟨n, e, _, h⟩ := fld_put (c := splice c 304 pv) (d := 312) h2 (by rw [splice_length _ _ _ (by omega)]; omega)
  exact ⟨n, e, h⟩

theorem outs_p {c nv : Bytes} {v : Nat} (hl : 4416 ≤ c.length) (hv : v < 18446744073709551616) (h2 : nv.length = 8) : Fld (outs c 304 (encodeLE 8 v) nv) 304 v :=
  fld_scratch (Fld.splice_same (by omega) hv) (by rw [splice_length _ _ _ (by simp; omega)]; omega) (Or.inl (by omega))

theorem Held.close {path : Bytes} {n : Nat} (H : w.Held m0 A0 c0 os path .null n m A c) : w.To m0 A0 c0 m A c Nil := by
  obtain ⟨⟨s0, hs0⟩, hos⟩ := H.base
  obtain ⟨s, ⟨_, h⟩ | ⟨_, _, h, _⟩⟩ := H.opn
  · exact H.qt.to (ExtTo.mk (l := []) hs0 hos h hos (fun _ => rfl) (H.scr.at hs0 hos h hos))
  · cases h

theorem Held.size {path : Bytes} {p : Val} {n : Nat} (H : w.Held m0 A0 c0 os path p n m A c) (h0 : lc 0 = some (.ptr w.cb 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) 312)) (.int IntTy.u64 n) := by
  have hl := H.qt.st.env.ctxRoom
  exact evLoadFld (rr := false) (evFieldVar (o := 312) h0 H.qt.st.env.ctx (by omega)) H.qt.st.env.ctx (by rw [Nat.zero_add]; exact H.f1)

theorem ctx_u64_any (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {a b : Nat} (h : a + b + 8 ≤ 4416) :
    ∃ v, EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.field (.var 0) a) b)) (.int IntTy.u64 v) := by
  have hl := S.env.ctxRoom
  obtain ⟨v, hv⟩ : ∃ v, Fld c (a + b) v := fld_any (by omega)
  refine ⟨v, evLoadFld (rr := false) (b := w.cb) (o := a + b) (EvE.field (evFieldVar (o := a) h0 S.env.ctx (by omega)) ?_) S.env.ctx hv⟩
  simp only [ptrAddN, S.env.ctx, Nat.zero_add]; rw [if_pos (by omega)]

/-- What `tg3__load_external_file` returns: 0 with an error, or 1 with an open file (or an empty one without data). -/
def LoadR (w : World) (m : Mem) (A : Arena) (c : Block) (u : Bytes) (o : Outcome) (m' : Mem) : Prop :=
  ∃ b A' c', o = .ret (some (boolVal b)) ∧
    ((b = false ∧ w.To m A c m' A' c' Nil ∧ hasErr c') ∨
     (b = true ∧ uriSafe u ∧ ∃ m1 A1 c1 os p n, w.To m A c m1 A1 c1 Nil ∧ w.Held m1 A1 c1 os (joinPath w.dir u) p n m' A' c' ∧ (p = .null → n = 0)))

theorem load_body (hbase : w.BaseOk) (hread : ¬ Fld w.c0 88 0) (S : w.St m A c) {ub uo : Nat} {u : Bytes} (hu : At m ub uo u) (hub : ub ≠ w.cb)
    (hul : u.length < 4294967296) :
    Wp (fun o s => w.LoadR m A c u o s.mem) (frameLocals [0, 1, 2] [.ptr w.cb 0, .ptr ub uo, .int IntTy.u32 u.length]) m Gen.tg3__load_external_file.body := by
  generalize hl0 : frameLocals [0, 1, 2] [.ptr w.cb 0, .ptr ub uo, .int IntTy.u32 u.length] = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some (.ptr ub uo) := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.int IntTy.u32 u.length) := by rw [← hl0]; rfl
  unfold Gen.tg3__load_external_file
  have ret0 : ∀ {l' : Locals} {m' A' c'}, w.To m A c m' A' c' Nil → hasErr c' →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.LoadR m A c u o s.mem) l' m' (.ret (some (.const (.int IntTy.i32 0)))) := fun T he =>
    ⟨_, _, ExS.ret (EvE.const _), ⟨_, rfl⟩, false, _, _, rfl, Or.inl ⟨rfl, T, he⟩⟩
  have fail : ∀ {l' : Locals} {m' A' c'}, l' 0 = some (.ptr w.cb 0) → w.To m A c m' A' c' Nil → ∀ {code msg}, code < 2147483648 →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.LoadR m A c u o s.mem) l' m' (.seq (bufErr code msg) (.ret (some (.const (.int IntTy.i32 0))))) := fun h0 T _ _ hc => by
    obtain ⟨m2, c2, hx, T2, he⟩ := bufErr_step T.st h0 hc
    exact Goal.seq hx (ret0 (T.trans T2 fun _ _ _ _ h => h) he)
  have hin : StrIn m (.ptr ub uo) u := by obtain ⟨blk, h1, h2, h3⟩ := hu; exact Or.inr ⟨ub, uo, blk, rfl, h1, h2, h3⟩
  refine Goal.guardT (TE.lnot (TE.bool (uri_safe_ev (s := ⟨l0, m, false⟩) hin hul (EvArgs.cons (EvE.var b1) (EvArgs.cons (EvE.var b2) EvArgs.nil))) (P := uriSafe u) (by simp)))
    (fun _ => fail b0 (S.refl _) (by omega)) fun hsafe => ?_
  have hsafe : uriSafe u := Decidable.not_not.1 hsafe
  obtain ⟨m1, c1, n, x1, T1, hn, hpath⟩ := path_call (lc := l0) hbase S hu hub hul (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var b1) (EvArgs.cons (EvE.var b2) EvArgs.nil)))
  refine Goal.seq x1 ?_
  generalize hl1 : l0.upd 3 (.int IntTy.u32 n) = l1
  have d0 : l1 0 = some (.ptr w.cb 0) := by rw [← hl1]; exact b0
  have d3 : l1 3 = some (.int IntTy.u32 n) := by rw [← hl1]; rfl
  refine Goal.guardT (te_u32eq (EvE.var d3) ev0u32 (by omega) (by omega)) (fun _ => fail d0 T1 (by omega)) fun hn0 => ?_
  obtain ⟨hpl, hp⟩ := hpath.resolve_left hn0
  generalize hpj : joinPath w.dir u = p at hpl hp
  unfold PathAt at hp
  rw [List.length_append, List.length_singleton, hpl] at hp
  have hcl1 := T1.st.env.ctxRoom
  have T2 := T1.trans (scratch_step T1.st (bs := encodeLE 8 0) (d := 304) (by omega) (by simp; omega)) fun _ _ _ _ h => h
  refine Goal.seq (exs_store_ptr (p := .null) d0 T1.st.env.ctx (by omega) (EvE.const _)) ?_
  have hp2 : ((splice c1 304 (encodeLE 8 0)).drop 320).take (n + 1) = p ++ [0] := by rw [read_suffix _ _ _ (by simp; omega) _ _ (by simp)]; exact hp
  change Wp _ l1 (m1.upd w.cb (splice c1 304 (encodeLE 8 0))) _
  generalize splice c1 304 (encodeLE 8 0) = c2 at T2 hp2 ⊢
  generalize m1.upd w.cb c2 = m2 at T2 ⊢
  have hcl2 := T2.st.env.ctxRoom
  have T3 := T2.trans (scratch_step T2.st (bs := encodeLE 8 0) (d := 312) (by omega) (by simp; omega)) fun _ _ _ _ h => h
  refine Goal.seq (exs_store_u64 d0 T2.st.env.ctx (by omega) ev0u64) ?_
  have hp3 : ((splice c2 312 (encodeLE 8 0)).drop 320).take (n + 1) = p ++ [0] := by rw [read_suffix _ _ _ (by simp; omega) _ _ (by simp)]; exact hp2
  generalize splice c2 312 (encodeLE 8 0) = c3 at T3 hp3 ⊢
  generalize m2.upd w.cb c3 = m3 at T3 ⊢
  clear T1 T2 x1 hp hp2 hcl1 hcl2
  have S3 := T3.st
  have hcl := S3.env.ctxRoom
  obtain ⟨os, s, hx, hos⟩ := S3.ext
  -- the call of the caller's function
  obtain ⟨fv, hfv⟩ : ∃ v, Fld w.c0 88 v := fld_any (by have := S3.ctx.len; omega)
  obtain ⟨fb, fo, hfp⟩ := ptrUnpack_ne (v := fv) fun e => hread (e ▸ hfv)
  have fc := evFieldVar (rr := false) (o := 16) d0 S3.env.ctx (by omega)
  have ef : EvE Gen.prog ⟨l1, m3, false⟩ (.load .ptr (.field (.field (.field (.var 0) 16) 64) 8)) (.ptr fb fo) := by
    rw [← hfp]
    exact evLoadPtrRaw (b := w.cb) (o := 88) (EvE.field (r := .ptr w.cb 88) (EvE.field (r := .ptr w.cb 80) fc (by simp only [ptrAddN, S3.env.ctx]; rw [if_pos (by omega)]))
      (by simp only [ptrAddN, S3.env.ctx]; rw [if_pos (by omega)])) S3.env.ctx (hfv.ctxTo S3.ctx (by omega))
  have ea : ∀ {o : Nat}, o ≤ 4416 → EvE Gen.prog ⟨l1, m3, false⟩ (.field (.var 0) o) (.ptr w.cb o) := fun {o} h => by
    have := evFieldVar (rr := false) (o := o) d0 S3.env.ctx (by omega); rwa [Nat.zero_add] at this
  obtain ⟨r, m4, hstep, hr, hres⟩ := extStep_read (fb := fb) (fo := fo) (q := w.cb) (d := 304) (b := w.cb) (o := 320) (path := p) (t := IntTy.u32) hx hos S3.env.ctx (by omega)
    S3.env.cbMeta S3.env.ctx (by omega) (by rw [hpl]; exact hp3)
  rw [hpl] at hstep
  refine Goal.seq (ExS.ext (dst := some 4) (EvArgs.cons ef (EvArgs.cons (ea (by omega)) (EvArgs.cons (ea (by omega)) (EvArgs.cons (ea (by omega)) (EvArgs.cons (EvE.var d3) EvArgs.nil))))) rfl hstep) ?_
  change Wp _ (l1.upd 4 (.int IntTy.i32 r)) m4 _
  generalize hl4 : l1.upd 4 (.int IntTy.i32 r) = l4
  have g0 : l4 0 = some (.ptr w.cb 0) := by rw [← hl4]; exact d0
  have g4 : l4 4 = some (.int IntTy.i32 r) := by rw [← hl4]; rfl
  have t4 : TE ⟨l4, m4, false⟩ (.var 4) (r ≠ 0) := ⟨_, _, EvE.var g4, truthy_i32 _, by simp⟩
  -- an open file, or none
  have key : (r = 0 ∧ ∃ c4, w.To m3 A c3 m4 A c4 Nil) ∨ (r ≠ 0 ∧ ∃ A4 c4 pp k, w.Held m3 A c3 os p pp k m4 A4 c4) := by
    have scr : ∀ {mm : Mem} {s'}, mm extBlockId = m3 extBlockId → (∃ k, s' = scriptAt s k) → ∀ o1 s1, mm extBlockId = some (extMk o1 s1) → o1.length < 4294967296 → ∃ k, s' = scriptAt s1 k :=
      fun h hk o1 s1 e l => by rw [h, hx] at e; rw [← extMk_inj (Option.some.inj e) hos l]; exact hk
    have hsk : ∃ k, scriptNext s = scriptAt s k := ⟨1, rfl⟩
    generalize hs' : scriptNext s = s' at hsk hres
    rcases hres with ⟨pv, nv, h1, h2, h3, rfl⟩ | ⟨hr0, id, ma, data, hal, hsd, hdl, hol, rfl⟩
    · obtain ⟨T, hlen⟩ := outs_step S3 h1 h2
      have Q := T.qt.trans (ext_step T.st (s1 := s') hos (scr (by simp [Mem.upd, S3.env.cbExt]) hsk))
      have hxe : (((m3.upd w.cb (outs c3 304 pv nv)).upd extBlockId (extMk os s')) extBlockId) = some (extMk os s') := by simp [Mem.upd]
      by_cases hr0 : r = 0
      · exact Or.inl ⟨hr0, _, Q.to (ExtTo.mk (l := []) hx hos hxe hos (fun _ => rfl) hsk)⟩
      · obtain ⟨h3, h3n⟩ := h3.resolve_left hr0
        subst h3
        obtain ⟨k, hkn, hk⟩ := outs_n (c := c3) (pv := encodeLE 8 0) hcl h1 h2
        exact Or.inr ⟨hr0, A, _, .null, k, ⟨⟨s, hx⟩, hos⟩, Q, outs_p hcl (by omega) h2, hk, ⟨s', Or.inl ⟨rfl, hxe⟩⟩, .mk hx hos hxe hos hsk, (fun _ _ e => by cases e), fun _ h0 => .mk hx hos (h3n (by rw [hkn, h0]))⟩
    · obtain ⟨A4, Q1, hn1, hin1, hno, hJ, hlt, hka⟩ := appear_step S3 (data := data) hal
      have hcb : id ≠ w.cb := fun e => hno (Or.inr (Or.inr (Or.inl e)))
      have hext : id ≠ extBlockId := fun e => hno (Or.inr (Or.inr (Or.inr e)))
      have h1 : (encodeLE 8 (ptrPack (.ptr id 0))).length = 8 := by simp
      have h2 : (encodeLE 8 data.length).length = 8 := by simp
      obtain ⟨T, hlen⟩ := outs_step Q1.st h1 h2
      have Q := (Q1.trans T.qt).trans (ext_step T.st (o1 := id :: os) (s1 := s') (by simpa using hol)
        (scr (by have := hka extBlockId (Ne.symm hext) (by decide); simp [Mem.upd, S3.env.cbExt, Ne.symm hext]; exact this) hsk))
      have hf1 : Fld (outs c3 304 (encodeLE 8 (ptrPack (.ptr id 0))) (encodeLE 8 data.length)) 312 data.length :=
        Fld.splice_same (by rw [splice_length _ _ _ (by omega)]; omega) (by omega)
      exact Or.inr ⟨hr0, A4, _, .ptr id 0, data.length, ⟨⟨s, hx⟩, hos⟩, Q, outs_p hcl (by simp only [ptrPack]; omega) h2, hf1, ⟨s',
        Or.inr ⟨id, data, rfl, by simp [Mem.upd], by simpa using hol, by simp [Mem.upd, hcb, hext], rfl, hn1, hin1, hno, hJ, hlt⟩⟩,
        .mk hx hos (by simp [Mem.upd]; rfl) (by simpa using hol) hsk, (fun x f e hf => by
          cases e; simp [Mem.upd, hcb, hext] at hf; rw [← hf]; exact .mk hx hos hsd), fun e => by cases e⟩
  clear hres hstep
  rcases key with ⟨hr0, c4, T4⟩ | ⟨hr0, A4, c4, pp, k, H⟩
  · have T := T3.trans T4 fun _ _ _ _ h => h
    refine Goal.guardT (TE.lor (Q := False) t4.lnot fun h => absurd (by simpa using hr0) h) (fun _ => ?_) fun h => absurd (Or.inl (by simpa using hr0)) h
    obtain ⟨m5, c5, x5, T5, he⟩ := err_step (lc := l4) T.st g0 (args := [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.const .null), (.const (.ptr 4096 6921)), (.field (.var 0) 320)]) (fun m' c' S' => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        have := S'.env.ctxRoom
        exact ⟨ctxp S' g0 (by omega), ctxp S' g0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩,
          ⟨_, evFieldVar g0 S'.env.ctx (by omega)⟩⟩)
    exact Goal.seq x5 (ret0 (T.trans T5 fun _ _ _ _ h => h) he)
  have S4 := H.qt.st
  have hcl4 := S4.env.ctxRoom
  have ed : EvE Gen.prog ⟨l4, m4, false⟩ (.load .ptr (.field (.var 0) 304)) (ptrUnpack (ptrPack pp)) :=
    evLoadPtrRaw (ro := false) (evFieldVar (o := 304) g0 S4.env.ctx (by omega)) S4.env.ctx (by rw [Nat.zero_add]; exact H.f0)
  refine Goal.guardT (TE.lor t4.lnot fun _ => TE.land (te_ptrRaw ed).lnot fun _ => te_u64gt (H.size g0) ev0u64) (fun h => ?_) fun h => ?_
  · obtain ⟨h1, h2⟩ := h.resolve_left (fun h => h hr0)
    obtain rfl : pp = .null := by
      obtain ⟨_, ⟨e, _⟩ | ⟨id, _, e, _⟩⟩ := H.opn
      · exact e
      · rw [e] at h1; exact absurd (show ptrPack (.ptr id 0) ≠ 0 by show 1 + id * 4294967296 + 0 ≠ 0; omega) h1
    have T := T3.trans H.close fun _ _ _ _ h => h
    obtain ⟨m5, c5, x5, T5, he⟩ := err_step (lc := l4) T.st g0 (args := [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.const .null), (.const (.ptr 4096 6921)), (.field (.var 0) 320)]) (fun m' c' S' => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        have := S'.env.ctxRoom
        exact ⟨ctxp S' g0 (by omega), ctxp S' g0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩,
          ⟨_, evFieldVar g0 S'.env.ctx (by omega)⟩⟩)
    exact Goal.seq x5 (ret0 (T.trans T5 fun _ _ _ _ h => h) he)
  have hnull : pp = .null → k = 0 := fun e => by
    subst e
    refine Classical.byContradiction fun hk => h (Or.inr ⟨by simp [ptrPack], by omega⟩)
  obtain ⟨mx, hmx⟩ := ctx_u64_any S4 g0 (a := 16) (b := 224) (by omega)
  refine Goal.guardT (TE.land (te_u64gt hmx ev0u64) fun _ => te_u64gt (H.size g0) hmx) (fun _ => ?_) fun _ => ?_
  · obtain ⟨m5, c5, x5, H5, he⟩ := H.err (lc := l4) g0 (args := [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 4))), (.const .null), (.const (.ptr 4096 6945)), (.field (.var 0) 320),
      (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 312))), (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.field (.var 0) 16) 224)))]) (fun m' c' H' => by
        have S' := H'.qt.st
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        have := S'.env.ctxRoom
        obtain ⟨y, hy⟩ := ctx_u64_any S' g0 (a := 16) (b := 224) (by omega)
        exact ⟨ctxp S' g0 (by omega), ctxp S' g0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩,
          ⟨_, evFieldVar g0 S'.env.ctx (by omega)⟩, ⟨_, EvE.cast (H'.size g0) (evalCast_u64_u64 _)⟩, ⟨_, EvE.cast hy (evalCast_u64_u64 _)⟩⟩)
    obtain ⟨m6, c6, x6, T6, e6, _⟩ := H5.free (lc := l4) (EvArgs.cons (EvE.var g0) EvArgs.nil)
    exact Goal.seq x5 (Goal.seq x6 (ret0 (T3.trans T6 fun _ _ _ _ h => h) (e6.2 he)))
  · exact ⟨_, _, ExS.ret (EvE.const _), true, A4, c4, rfl, Or.inr ⟨rfl, hsafe, m3, A, c3, os, pp, k, T3, hpj ▸ H, hnull⟩⟩

/-- A file without bytes. -/
theorem Held.nil {path : Bytes} {p : Val} (H : w.Held m0 A0 c0 os path p 0 m A c) : Served m0 path [] := by
  obtain ⟨_, ⟨e, _⟩ | ⟨id, f, e, _, _, h, h0, _⟩⟩ := H.opn
  · exact H.nul e rfl
  · have := H.dat id f e h; rwa [List.length_eq_zero_iff.1 h0] at this

/-- The payload `x` is the contents of a file that `read_file` delivered. -/
def FileP (w : World) (m : Mem) (u : Bytes) (x : Pay) : Prop :=
  uriSafe (percentDecode u) ∧ ∃ f, Served m (uriPath w.dir u) f ∧ x = ⟨f.length.toUInt64, .bytes f⟩

/-- `tg3__parse_buffer_file(ctx, buf)`: the payload is a copy of the file, which is closed again. -/
theorem buffer_file_ok (hbase : w.BaseOk) (hread : ¬ Fld w.c0 88 0) (S : w.St m A c) (O : w.Out m A q qo 128) {args : List Expr} {ub uo : Nat} {u : Bytes}
    (hz : U64 q (qo + 32) 0 m) (hub : ub < 4294967295) (huo : uo < 4294967296) (hul : u.length < 4294967296)
    (hp : At m q (qo + 40) (encodeLE 8 (ptrPack (.ptr ub uo)))) (hlen : At m q (qo + 48) (encodeLE 4 u.length)) (hsrc : ∀ m' A', w.To m A c m' A' c Nil → At m' ub uo u)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, .ptr q qo]) : w.PayOk m A c lc q qo (.call (some 4) 230 args) (w.FileP m u) := by
  refine PayOk.of (fn := Gen.tg3__parse_buffer_file) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1] [.ptr w.cb 0, .ptr q qo]) m _
  generalize hl0 : frameLocals [0, 1] [.ptr w.cb 0, .ptr q qo] = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some (.ptr q qo) := by rw [← hl0]; rfl
  unfold Gen.tg3__parse_buffer_file
  obtain ⟨blk, hO⟩ := O.ex
  have hOl := hO.len
  have a1 : EvE Gen.prog ⟨l0, m, false⟩ (.load .ptr (.field (.field (.var 1) 40) 0)) (.ptr ub uo) :=
    evLoadFldPtr' (O.offE (j := 1) (d := 40) b1 rfl (by omega)) hO.mem (hp.fld hO.mem (by simp only [ptrPack]; omega)) (by omega) (by omega)
  have a2 : EvE Gen.prog ⟨l0, m, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 1) 40) 8)) (.int IntTy.u32 u.length) :=
    ld32 (d := 48) O b1 rfl (by omega) hlen hul rfl
  -- room for the decoded URI
  obtain ⟨mα, xα, Tα, _, hrα⟩ := raw_allocX (d := 4) (n := u.length) (lc := l0) S (by omega)
    (EvArgs.cons (S.env.ev_arena b0) (EvArgs.cons (EvE.cast a2 (evalCast_u64_u32 _ hul)) EvArgs.nil))
  refine Goal.seq xα ?_
  generalize hlα : l0.upd 4 (resVal (A.alloc u.length).1) = lα
  have b0α : lα 0 = some (.ptr w.cb 0) := by rw [← hlα]; exact b0
  have b1α : lα 1 = some (.ptr q qo) := by rw [← hlα]; exact b1
  have b4α : lα 4 = some (resVal (A.alloc u.length).1) := by rw [← hlα]; rfl
  have tα : TE ⟨lα, mα, false⟩ (.var 4) ((A.alloc u.length).1 ≠ none) := by
    cases h : (A.alloc u.length).1 with
    | none => rw [h] at b4α; exact (TE.null (EvE.var b4α)).congr (by simp)
    | some x => rw [h] at b4α; exact (TE.ptr (EvE.var b4α)).congr (by simp)
  refine Goal.guardT tα.lnot (fun _ => ?_) fun hsα => ?_
  · obtain ⟨m2, c2, hx, T2, he⟩ := bufErr_step (lc := lα) Tα.st b0α (code := 50) (msg := 7007) (by omega)
    exact Goal.seq hx (pay_fail O hz (Tα.trans T2 fun _ _ _ _ h => h) he)
  obtain ⟨⟨ub', uo'⟩, hbα⟩ := Option.ne_none_iff_exists'.1 (Decidable.not_not.1 hsα)
  obtain ⟨Oα, hub', huo', hnewα⟩ := hrα ub' uo' hbα
  rw [hbα] at b4α
  have back : ∀ {m'}, w.To mα (A.alloc u.length).2 c m' (A.alloc u.length).2 c (Reg ub' uo' u.length) → w.To m A c m' (A.alloc u.length).2 c Nil := fun T =>
    Tα.trans T fun x i hx hold h => by obtain ⟨rfl, h1, h2⟩ := h; exact hnewα i h1 h2 hold
  -- decoding
  have O' := O.next Tα
  obtain ⟨blk', hO'⟩ := O'.ex
  have hp' := Tα.at (O.sub (qo' := qo) (n' := 128) (Nat.le_refl _) (Nat.le_refl _)) hp (by omega) (by simp) (fun _ _ _ h => h.elim)
  have hlen' := Tα.at (O.sub (qo' := qo) (n' := 128) (Nat.le_refl _) (Nat.le_refl _)) hlen (by omega) (by simp) (fun _ _ _ h => h.elim)
  have a1' : EvE Gen.prog ⟨lα, mα, false⟩ (.load .ptr (.field (.field (.var 1) 40) 0)) (.ptr ub uo) :=
    evLoadFldPtr' (O'.offE (j := 1) (d := 40) b1α rfl (by omega)) hO'.mem (hp'.fld hO'.mem (by simp only [ptrPack]; omega)) (by omega) (by omega)
  have a2' : EvE Gen.prog ⟨lα, mα, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 1) 40) 8)) (.int IntTy.u32 u.length) :=
    ld32 (d := 48) O' b1α rfl (by omega) hlen' hul rfl
  obtain ⟨mβ, xβ, Tβ, hdec⟩ := percent_call (lc := lα) Tα.st hul (fun m' T => hsrc m' _ (back T)) Oα
    (EvArgs.cons (EvE.var b4α) (EvArgs.cons a1' (EvArgs.cons a2' EvArgs.nil)))
  refine Goal.seq xβ ?_
  have T0 := back Tβ
  have hdl := percentDecode_length u
  have hncb : ub' ≠ w.cb := fun e => Oα.ex.choose_spec.own (Or.inr (Or.inr (Or.inl e)))
  generalize hd : percentDecode u = d at hdec hdl ⊢
  generalize hlβ : lα.upd 5 (.int IntTy.u32 d.length) = lβ
  have b0β : lβ 0 = some (.ptr w.cb 0) := by rw [← hlβ]; exact b0α
  have b1β : lβ 1 = some (.ptr q qo) := by rw [← hlβ]; exact b1α
  have b4β : lβ 4 = some (.ptr ub' uo') := by rw [← hlβ]; exact b4α
  have b5β : lβ 5 = some (.int IntTy.u32 d.length) := by rw [← hlβ]; rfl
  obtain ⟨o, s', hx, b, A2, c2, rfl, hR⟩ := load_body hbase hread Tβ.st hdec hncb (by omega)
  replace hx := ExS.call_dst (s := ⟨lβ, mβ, false⟩) (d := 3) (f := 229) (fn := Gen.tg3__load_external_file) (EvArgs.cons (EvE.var b0β) (EvArgs.cons (EvE.var b4β) (EvArgs.cons (EvE.var b5β) EvArgs.nil))) rfl rfl hx
  refine Goal.seq hx ?_
  generalize hm4 : s'.mem = m4 at hR ⊢
  generalize hl1 : lβ.upd 3 (boolVal b) = l1
  have d0 : l1 0 = some (.ptr w.cb 0) := by rw [← hl1]; exact b0β
  have d1 : l1 1 = some (.ptr q qo) := by rw [← hl1]; exact b1β
  have t3 := (TE.bool (P := b = true) (EvE.var (p := Gen.prog) (s := ⟨l1, m4, false⟩) (i := 3) (v := boolVal b) (by rw [← hl1]; rfl)) Iff.rfl).lnot
  rcases hR with ⟨rfl, T, he⟩ | ⟨rfl, hsafe, m3, A3, c3, os, p, n, T3, H, hnull⟩
  · exact Goal.guardT t3 (fun _ => pay_fail O hz (T0.trans T fun _ _ _ _ h => h) he) fun h => absurd (by simp) h
  replace T3 := T0.trans T3 fun _ _ _ _ h => h
  refine Goal.guardT t3 (fun h => absurd rfl h) fun _ => ?_
  clear t3 hx
  -- leaving after an error closes the file
  have bail : ∀ {l' : Locals} {m' A' c'} {code msg : Nat}, l' 0 = some (.ptr w.cb 0) → w.Held m3 A3 c3 os (joinPath w.dir d) p n m' A' c' → code < 2147483648 →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.PayR m A c q qo (w.FileP m u) o s) l' m'
        (.seq (bufErr code msg) (.seq (.call none 228 [(.var 0)]) (.ret (some (.const (.int IntTy.i32 0)))))) := fun {l' m' A' c' code msg} h0 H hc => by
    obtain ⟨m5, c5, x5, H5, he⟩ := H.err (lc := l') h0 (args := [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
      (.cast IntTy.u32 (.const (.int IntTy.i32 code))), (.const (.ptr 4096 msg)), (.const .null), (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))])
      fun m' c' H' => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ctxp H'.qt.st h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) (vfree_cast_u32_i32 _ hc)⟩,
          ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩⟩
    obtain ⟨m6, c6, x6, T6, e6, _⟩ := H5.free (lc := l') (EvArgs.cons (EvE.var h0) EvArgs.nil)
    exact Goal.seq x5 (Goal.seq x6 (pay_fail O hz (T3.trans T6 fun _ _ _ _ h => h) (e6.2 he)))
  have hn64 : n < 18446744073709551616 := H.f1.2.2
  have e3 : EvE Gen.prog ⟨l1, m4, false⟩ (.un .lnot IntTy.i32 (.call 162 [(.load (.int IntTy.u64) (.field (.var 0) 312))])) (boolVal false) :=
    ev_lnot (x := true) (EvE.call (fn := Gen.tg3__u64_fits_size) (EvArgs.cons (H.size d0) EvArgs.nil) rfl rfl (ExS.ret (EvE.const _)))
  refine Goal.guard e3 rfl (fun h => by simp at h) fun _ => ?_
  obtain ⟨m5, x5, T5, hxe, hr⟩ := raw_allocX (d := 2) (n := n) (lc := l1) H.qt.st hn64 (EvArgs.cons (H.qt.st.env.ev_arena d0) (EvArgs.cons (H.size d0) EvArgs.nil))
  refine Goal.seq x5 ?_
  have H5 := H.next T5 hxe H.f0 H.f1
  generalize hl2 : l1.upd 2 (resVal (A2.alloc n).1) = l2
  have g0 : l2 0 = some (.ptr w.cb 0) := by rw [← hl2]; exact d0
  have g1 : l2 1 = some (.ptr q qo) := by rw [← hl2]; exact d1
  have g2 : l2 2 = some (resVal (A2.alloc n).1) := by rw [← hl2]; rfl
  have t2 : TE ⟨l2, m5, false⟩ (.var 2) ((A2.alloc n).1 ≠ none) := by
    cases h : (A2.alloc n).1 with
    | none => rw [h] at g2; exact (TE.null (EvE.var g2)).congr (by simp)
    | some x => rw [h] at g2; exact (TE.ptr (EvE.var g2)).congr (by simp)
  refine Goal.guardT (TE.land t2.lnot fun _ => te_u64gt (H5.size g0) ev0u64) (fun _ => bail g0 H5 (by omega)) fun hg => ?_
  -- copy, close, store
  have fin : ∀ {m6 : Mem} {f : Bytes}, Served m3 (joinPath w.dir d) f → f.length = n →
      (∀ m7 c7, w.St m7 (A2.alloc n).2 c7 → (∀ x, x ≠ w.cb → x ≠ extBlockId → p ≠ .ptr x 0 → m7 x = m6 x) →
        Holds w.ap w.cb m7 (A2.alloc n).2 (Old m A) (Points (resVal (A2.alloc n).1) (.bytes f))) → w.Held m3 A3 c3 os (joinPath w.dir d) p n m6 (A2.alloc n).2 c2 → Wp (w.PayR m A c q qo (w.FileP m u)) l2 m6
      (.seq (.call none 228 [(.var 0)]) (.seq (.store .ptr (.field (.field (.var 1) 24) 0) (.var 2)) (.seq (.store (.int IntTy.u64) (.field (.field (.var 1) 24) 8) (.load (.int IntTy.u64) (.field (.var 0) 312)))
        (.ret (some (.const (.int IntTy.i32 1))))))) := fun {m6 f} hS hfl hH H6 => by
    obtain ⟨m7, c7, x7, T7, _, f7, k7⟩ := H6.free (lc := l2) (EvArgs.cons (EvE.var g0) EvArgs.nil)
    refine Goal.seq x7 (pay_store (x := ⟨n.toUInt64, .bytes f⟩) O (T3.trans T7 fun _ _ _ _ h => h) g1 (EvE.var g2) (fun mm Sm => ?_)
      (hH m7 c7 T7.st k7) fun _ => ⟨by rw [hd]; exact hsafe, f, by unfold uriPath; rw [hd]; exact hS.back T3.ext.1, by rw [hfl]⟩)
    have hl := Sm.env.ctxRoom
    rw [show n.toUInt64.toNat = n by simp; omega]
    exact evLoadFld (rr := false) (evFieldVar (o := 312) g0 Sm.env.ctx (by omega)) Sm.env.ctx (by rw [Nat.zero_add]; exact f7)
  have served0 : n = 0 → Served m3 (joinPath w.dir d) [] := fun e => by subst e; exact H.nil
  by_cases h0 : 0 < n
  rotate_left
  · exact Goal.seq ((te_u64gt (H5.size g0) ev0u64).ite (st := .memcpy _ _ _) (fun h => absurd h h0) fun _ => ExS.skip) (fin (served0 (by omega)) (by simp; omega) (fun _ _ _ _ => points_nil) H5)
  have hsome : (A2.alloc n).1 ≠ none := fun h => hg ⟨fun h' => h' h, h0⟩
  obtain ⟨⟨b, o⟩, hbo⟩ := Option.ne_none_iff_exists'.1 hsome
  obtain ⟨OB, hb', ho', hnew⟩ := hr b o hbo
  obtain ⟨_, ⟨rfl, _⟩ | ⟨id, f, rfl, _, _, hid, rfl, _, hin, hno, _, hlt⟩⟩ := H.opn
  · exact absurd (hnull rfl) (by omega)
  have hidb : b ≠ id := fun e => by
    subst e
    refine hnew o (Nat.le_refl _) (by omega) ⟨⟨f, hid⟩, fun B hB e => absurd (List.mem_map_of_mem hB) (e ▸ hin)⟩
  have hid5 : m5 id = some f := by
    obtain ⟨_, ⟨e, _⟩ | ⟨id', f', e, _, _, h, hl, _⟩⟩ := H5.opn
    · cases e
    · have := T5.step.same hno hin (fun _ h => h) hid; exact this
  obtain ⟨blk1, e, hle, T6, a6⟩ := T5.st.write (bs := f) OB (d := o) (Nat.le_refl _) (Nat.le_refl _) (fun h => by rw [h] at h0; simp at h0)
  have T56 : w.To m4 A2 c2 _ (A2.alloc f.length).2 c2 Nil := T5.trans T6 fun x i hx hold h => by
    obtain ⟨rfl, h1, h2⟩ := h; exact hnew i h1 h2 hold
  have hbx : b ≠ extBlockId := fun e => (T5.st.env.nodup |> fun _ => OB.ex.choose_spec.own) (Or.inr (Or.inr (Or.inr e)))
  have H6 := H.next T56 (by simp [Mem.upd, hbx.symm, hxe]) H.f0 H.f1
  have ep : EvE Gen.prog ⟨l2, m5, false⟩ (.load .ptr (.field (.var 0) 304)) (.ptr id 0) := by
    have hl := H5.qt.st.env.ctxRoom
    exact evLoadFldPtr' (rr := false) (evFieldVar (o := 304) g0 H5.qt.st.env.ctx (by omega)) H5.qt.st.env.ctx (by rw [Nat.zero_add]; exact H5.f0) (by omega) (by omega)
  rw [hbo] at g2
  refine Goal.seq ((te_u64gt (H5.size g0) ev0u64).ite (st' := .skip) (fun _ => ExS.memcpy (EvE.var g2) ep (H5.size g0) rfl ?_) fun h => absurd h0 h) (fin (H.dat _ _ rfl hid) rfl (fun m7 c7 S7 k7 => ?_) H6)
  rotate_left
  · have hbcb : b ≠ w.cb := fun e => OB.own (Or.inr (Or.inr (Or.inl e)))
    have O7 := OB.next T6
    rw [hbo]
    exact (Holds.at (by obtain ⟨z, z1, z2⟩ := a6; exact ⟨z, (k7 b hbcb hbx fun e => hidb (by cases e; rfl)).trans z1, z2⟩) OB.own (fun i h1 h2 => (O7.old h1 h2).2) (fun i h1 h2 h =>
      hnew i h1 h2 (H.qt.step.old H.qt.st.env.nodup OB.own (T3.step.old T3.st.env.nodup OB.own h))) h0).imp fun _ h => Or.inr ⟨b, o, rfl, hb', ho', h⟩
  show memcpyMem m5 (.ptr b o) (.ptr id 0) f.length = _
  simp only [memcpyMem, hidb, false_and, if_false, readBytes, hid5, Nat.zero_add, Nat.le_refl, if_true, List.drop_zero, List.take_length]
  exact writeBytes_eq m5 b o blk1 e _ hle

theorem Goal.iteT {Post : Outcome → State → Prop} {lc : Locals} {a b : Stmt} {e : Expr} {P : Prop} (t : TE ⟨lc, m, false⟩ e P)
    (h1 : P → Wp Post lc m a) (h2 : ¬ P → Wp Post lc m b) : Wp Post lc m (.ite e a b) := by
  obtain ⟨v, x, t1, t2, t3⟩ := t
  exact Goal.ite t1 t2 (fun hx => h1 (t3.1 hx)) fun hx => h2 fun hP => by rw [t3.2 hP] at hx; cases hx

theorem Fld.inj {b : Block} {o x y : Nat} (h : Fld b o x) (h' : Fld b o y) : x = y := by
  have e := congrArg decodeLE (h.2.1.symm.trans h'.2.1)
  have h1 := h.2.2; have h2 := h'.2.2
  simp only [decodeLE_encodeLE] at e; omega

/-- A string that later steps cannot change is not stored in the context. -/
theorem strC_out {ap cb : Nat} {W : Nat → Nat → Prop} {s : Bytes} (h : Holds ap cb m A W (StrC q qo s)) (hown : ∀ x ∈ ids A, ¬ Own ap cb x) (hq : ¬ Own ap cb q)
    (hs : s ≠ []) : ∃ b o, b < 4294967295 ∧ o + (s.length + 1) < 4294967296 ∧ At m q qo (encodeLE 8 (ptrPack (.ptr b o))) ∧ At m b o (s ++ [0]) ∧ b ≠ cb := by
  obtain ⟨b, o, h1, h2, h3, h4⟩ := (h.now hown).2.2.resolve_left fun h => hs h.1
  refine ⟨b, o, h1, h2, h3, h4, ?_⟩
  rintro rfl
  have hqb : q ≠ b := fun e => hq (Or.inr (Or.inr (Or.inl e)))
  have hh := h (m.upd b []) A _ ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ⟨blk, by
    have : x ≠ b := fun e => ho (Or.inr (Or.inr (Or.inl e)))
    simp [Mem.upd, this, hm], rfl, fun _ _ _ => rfl⟩⟩ hown Lost.refl
  obtain ⟨b', o', g1, g2, g3, g4⟩ := hh.2.2.resolve_left fun h => hs h.1
  obtain ⟨blk, hm, hl, _⟩ := id h3
  obtain ⟨blk', hm', hl', _⟩ := id g3
  have e : blk' = blk := by simp only [Mem.upd, hqb, if_false] at hm'; rw [hm] at hm'; exact (Option.some.inj hm').symm
  subst e
  have := Fld.inj (h3.fld hm (by simp only [ptrPack]; omega)) (g3.fld hm' (by simp only [ptrPack]; omega))
  simp only [ptrPack] at this
  have : b' = b := by omega
  subst this
  obtain ⟨z, z1, z2, _⟩ := g4
  simp only [Mem.upd, if_true, Option.some.injEq] at z1
  subst z1; simp at z2

end World
end GlTF.C.Proofs
