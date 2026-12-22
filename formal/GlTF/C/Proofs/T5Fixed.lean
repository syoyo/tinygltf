/-
  T5: fixed-size number arrays (`tg3__parse_number_to_fixed`) and comparisons
  of parsed strings with literals.
-/
import GlTF.C.Proofs.T5Tactic

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo : Nat} {lc : Locals}

/-- `n` doubles. -/
def FixC (n : Nat) (q qo : Nat) (xs : List F64) (m : Mem) : Prop := xs.length = n ∧ Elems 8 D64 q qo xs m

def fxLoop : Stmt := forS 6 5 (.seq (.set 7 (.call 123 [.var 4, .var 6]))
  (.seq (.ite (.un .lnot IntTy.i32 (.var 7)) .cont .skip)
    (.store .f64 (.index (.var 2) (.var 6) 8) (.call 119 [.var 7]))))

/-- Element `j` once the first `i` elements have been read. -/
def fxEl (vs : List Value) (ds : List F64) (i j : Nat) : F64 :=
  if j < i then ((vs[j]?).map fun v => f64 (toDouble v)).getD F64.zero else (ds[j]?).getD F64.zero

theorem cast_u64_u64 {n : Nat} (h : n < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 n) = .ok (.int IntTy.u64 n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.u64, IntTy.modulus]; omega
theorem cast_u64_u32 {n : Nat} (h : n < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 n) = .ok (.int IntTy.u64 n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.u32, IntTy.u64, IntTy.modulus]; omega
theorem evalBin_add_u64 (a b : Nat) (h : a + b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b) = .ok (.int IntTy.u64 (a + b)) := by
  rw [evalBin_add_u64' a b (by omega) (by omega), Nat.mod_eq_of_lt h]

theorem fx_loop {it : Val} {vs : List Value} {ds : List F64} {n N : Nat} (hn : n < 1000) (hN : N ≤ n)
    (hNv : N ≤ vs.length) (hv : w.JV it (some (.array vs))) : ∀ k i, i + k = N → ∀ {lc : Locals} {m : Mem} {A c},
    w.St m A c → w.Out m A q qo (n * 8) → lc 2 = some (.ptr q qo) → lc 4 = some it →
    lc 5 = some (.int IntTy.u64 N) → lc 6 = some (.int IntTy.u64 i) →
    (∀ j, j < n → D64 q (qo + j * 8) (fxEl vs ds i j) m) →
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ fxLoop .normal ⟨lc', m', false⟩ ∧
      w.To m A c m' A c (Reg q qo (n * 8)) ∧ ∀ j, j < n → D64 q (qo + j * 8) (fxEl vs ds N j) m' := by
  intro k
  induction k with
  | zero =>
    intro i hi lc m A c S O h2 h4 h5 h6 hd
    obtain rfl : i = N := by omega
    have hc := EvE.bin (op := .lt) (t := some IntTy.u64) (EvE.var (s := ⟨lc, m, false⟩) (p := Gen.prog) h6) (EvE.var h5)
      (evalBin_lt_u64 i i (by omega) (by omega))
    exact ⟨lc, m, ExS.loop_brk (ExS.ite (bc := false) hc (by rw [truthy_boolVal]; simp) ExS.brk),
      (S.refl _), hd⟩
  | succ k ih =>
    intro i hi lc m A c S O h2 h4 h5 h6 hd
    have hc := EvE.bin (op := .lt) (t := some IntTy.u64) (EvE.var (s := ⟨lc, m, false⟩) (p := Gen.prog) h6) (EvE.var h5)
      (evalBin_lt_u64 i N (by omega) (by omega))
    have hg : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨p, hp, hpv⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var h4) (EvE.var h6) (by omega) (hv.at S)
    simp only [Option.map_some, Option.getD_some, arrItems, hg] at hpv
    have hp' : w.JV p (some vs[i]) := JV.of S hpv (fun u hu => by cases hu; exact (hv.fits _ rfl).elem hg)
      (fun u hu => by cases hu; exact (hv.small _ rfl).elem hg)
    have hnn : EvE Gen.prog ⟨lc.upd 7 p, m, false⟩ (.un .lnot IntTy.i32 (.var 7)) (boolVal false) :=
      EvE.un (EvE.var rfl) (by simp only [evalUn, jv_truthy hp']; rfl)
    have hf := number_to_double_ev (s := ⟨lc.upd 7 p, m, false⟩) (a := .var 7) (EvE.var rfl)
      (hp'.at S).at (fun u hu => by cases hu; exact (hp'.fits _ rfl).numFits)
    have Oi : w.Out m A q (qo + i * 8) 8 := O.sub (by omega) (by omega)
    obtain ⟨m1, x1, T, a⟩ := store_f64 S Oi (ev_index (lc := lc.upd 7 p) (vb := 2) (vi := 6) Oi h2 h6) hf
    have T' : w.To m A c m1 A c (Reg q qo (n * 8)) :=
      T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
    obtain ⟨l2, m2, x2, T2, h⟩ := ih (i + 1) (by omega) (lc := (lc.upd 7 p).upd 6 (.int IntTy.u64 (i + 1))) T.st
      (O.next T) h2 h4 h5 rfl (fun j hj => by
        by_cases hji : j = i
        · subst hji
          show At m1 q _ (encodeLE 8 (fxEl vs ds (j + 1) j).bits.toNat)
          rw [show fxEl vs ds (j + 1) j = f64 (toDouble vs[j]) by simp [fxEl, hg],
            f64_toNat (toDouble_fits (hp'.fits _ rfl).numFits)]
          simpa using a
        · have := T.at O (hd j hj) (by omega) (by simp; omega) (fun x h1 h2 h => by
            have h3 := h.2.1; have h4 := h.2.2; simp at h2; omega)
          rwa [show fxEl vs ds i j = fxEl vs ds (i + 1) j by
            unfold fxEl; by_cases h : j < i
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]] at this)
    refine ⟨l2, m2, ExS.loop_next (ExS.ite (bc := true) hc (by rw [truthy_boolVal]; simp; omega)
      (ExS.seq (ExS.set hp) (ExS.seq (ExS.ite (bc := false) hnn rfl ExS.skip) x1))) (Or.inl rfl)
      (ExS.set (i := 6) (v := .int IntTy.u64 (i + 1)) ?_) x2, T'.trans T2 fun _ _ _ _ h => h, h⟩
    exact EvE.cast (EvE.bin (EvE.cast (EvE.var h6) (cast_u64_u64 (by omega))) (EvE.const _)
      (evalBin_add_u64 i 1 (by omega))) (cast_u64_u64 (by omega))

theorem getElem_fixed {o : Value} {key : String} {vs : List Value} {ds : List F64}
    (hg : get? o (str key) = some (.array vs)) (j : Nat) (hj : j < ds.length) :
    (fixed o key ds).length = ds.length ∧
    (fixed o key ds)[j]? = some (fxEl vs ds (min vs.length ds.length) j) := by
  have hf : fixed o key ds = (vs.take ds.length).map (fun v => f64 (toDouble v)) ++ ds.drop (min ds.length vs.length) := by
    simp [fixed, toFixed, hg, List.map_map, Function.comp_def]
  rw [hf]
  refine ⟨by simp; omega, ?_⟩
  unfold fxEl
  by_cases h : j < min vs.length ds.length
  · rw [if_pos h, List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_take_of_lt (show j < ds.length by omega), List.getElem?_eq_getElem (show j < vs.length by omega)]
  · rw [if_neg h, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_take, List.getElem?_drop]
    rw [show min ds.length vs.length + (j - min ds.length vs.length) = j by omega,
      List.getElem?_eq_getElem hj]; rfl

/-- `tg3__parse_number_to_fixed` -/
theorem fixed_call {n : Nat} {ds : List F64} {op kp : Val} {ov : Value} {key : String} {args : List Expr}
    (S : w.St m A c) (O : w.Out m A q qo (n * 8)) (hn : n < 1000) (hd : FixC n q qo ds m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [op, kp, .ptr q qo, .int IntTy.u32 n])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 139 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo (n * 8) (FixC n) (some (fixed ov key ds)) := by
  refine Goal.call (fn := Gen.tg3__parse_number_to_fixed) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1, 2, 3] _) m _
  refine get_var (jo := 0) (jk := 1) S rfl rfl hv hk fun p hp => ?_
  have hE : ∀ {m1 : Mem} {ds' : List F64}, w.To m A c m1 A c (Reg q qo (n * 8)) → FixC n q qo ds' m1 →
      Holds w.ap w.cb m1 A (Rest m A q qo (n * 8)) (FixC n q qo ds') := fun T h => by
    refine (Holds.const h.1).and (Holds.all fun i => Holds.all fun hi => ?_)
    have := h.1
    exact O.holds T (h.2 i hi) (by omega) (by simp; omega)
  have harr := ev_lnot (is_array_ev (s := ⟨(frameLocals [0, 1, 2, 3] [op, kp, .ptr q qo, .int IntTy.u32 n]).upd 4 p, m, false⟩)
    (a := .var 4) (EvE.var rfl) (hp.at S).at)
  refine Goal.guard harr (truthy_boolVal _) (fun h => ?_) fun h => ?_
  · refine ⟨_, _, ExS.ret_none, ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, A, c, ds, S.refl _, hE (S.refl _) hd, fun _ => ?_⟩
    have : toFixed ov (str key) ds.length = [] := by
      unfold toFixed
      split
      · rename_i vs hg; rw [hg] at h; simp [isArrV] at h
      · rfl
    simp [fixed, this]
  obtain ⟨vs, hg⟩ : ∃ vs, get? ov (str key) = some (.array vs) := by
    cases hg : get? ov (str key) with
    | none => rw [hg] at h; simp at h
    | some v => rw [hg] at h; cases v <;> simp [isArrV] at h; exact ⟨_, rfl⟩
  rw [hg] at hp
  have hlen := jv_len hp
  obtain ⟨l1, hsz⟩ := array_size_exs (ro := false) (hp.at S).at
  simp only [Option.map_some, Option.getD_some, arrItems] at hsz
  refine Goal.seq (ExS.call_dst (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var rfl) EvArgs.nil) rfl rfl hsz) ?_
  have h3 : ∀ l : Locals, l 3 = some (.int IntTy.u32 n) →
      EvE Gen.prog ⟨l, m, false⟩ (.cast IntTy.u64 (.var 3)) (.int IntTy.u64 n) :=
    fun l h => EvE.cast (EvE.var h) (cast_u64_u32 (by omega))
  refine Goal.join (fun l m1 => m1 = m ∧ l 2 = some (.ptr q qo) ∧ l 4 = some p ∧
    l 5 = some (.int IntTy.u64 (min vs.length n))) (Goal.ite (aevGtU64 (EvE.var rfl) (h3 _ rfl) hlen (by omega))
      (truthy_boolVal _) (fun h => ?_) fun h => ?_) ?_
  · have : min vs.length n = n := by simp at h; omega
    exact ⟨_, _, ExS.set (h3 _ rfl), rfl, rfl, rfl, rfl, rfl, by rw [this]; rfl⟩
  · have : min vs.length n = vs.length := by simp at h; omega
    exact Goal.skip ⟨rfl, rfl, rfl, rfl, rfl, by rw [this]; rfl⟩
  rintro l _ ⟨rfl, h2, h4, h5⟩
  refine Goal.seq (ExS.set (v := .int IntTy.u64 0) (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)) ?_
  obtain ⟨l', m1, x, T, hD⟩ := fx_loop (vs := vs) (ds := ds) (n := n) (N := min vs.length n) hn (by omega) (by omega)
    hp (min vs.length n) 0 (by omega) (lc := l.upd 6 (.int IntTy.u64 0)) S O h2 h4 h5 rfl (fun j hj => by
      have := hd.2 j (by rw [hd.1]; exact hj)
      simpa [fxEl, List.getElem?_eq_getElem (show j < ds.length by rw [hd.1]; exact hj)] using this)
  refine ⟨_, _, x, Or.inl rfl, A, c, fixed ov key ds, T, hE T ?_, fun _ => rfl⟩
  have hl : (fixed ov key ds).length = ds.length := by
    by_cases h0 : ds.length = 0
    · simp [fixed, toFixed, hg, h0]
    · exact (getElem_fixed hg 0 (by omega)).1
  refine ⟨by rw [hl, hd.1], fun j hj => ?_⟩
  have hj' : j < ds.length := by omega
  have := (getElem_fixed hg j hj').2
  rw [List.getElem?_eq_getElem hj, hd.1] at this
  rw [Option.some.inj this]
  exact hD j (by rw [← hd.1]; exact hj')

/-! ### As steps -/

/-- Any `n * 8` bytes are doubles. -/
theorem fix_any {n : Nat} (O : w.Out m A q qo (n * 8)) : ∃ ds, FixC n q qo ds m := by
  obtain ⟨blk, h⟩ := O.ex
  have hl := h.len
  refine ⟨(List.range n).map fun i => ⟨(decodeLE ((blk.drop (qo + i * 8)).take 8)).toUInt64⟩, by simp, ?_⟩
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  have hb : ((blk.drop (qo + i * 8)).take 8).length = 8 := by simp; omega
  refine ⟨blk, h.mem, by simp; omega, ?_⟩
  simp only [List.getElem_map, List.getElem_range, encodeLE_length]
  have h1 := decodeLE_lt' ((blk.drop (qo + i * 8)).take 8)
  have h2 := encodeLE_decodeLE ((blk.drop (qo + i * 8)).take 8)
  rw [hb] at h1 h2
  show _ = encodeLE 8 (UInt64.ofNat _).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by simpa using h1), h2]

variable {m0 : Mem} {A0 : Arena} {c0 : Block} {N : Nat} {F : List Fd} {Q : Prop}

section
variable {Post : Outcome → State → Prop} {rest : Stmt} {pe : Expr} {j d : Nat} {op kp : Val} {ov : Value}
  {jo jp : Nat}

/-- Collect `n` double members. -/
theorem Run.fix {n : Nat} {ds : List F64} (r : w.Run m0 A0 c0 q qo N F Q m A c) (hl : ds.length = n) (hd : d + n * 8 ≤ N)
    (h : ∀ i (h : i < ds.length), ⟨d + i * 8, 8, D64 q (qo + (d + i * 8)) ds[i]⟩ ∈ F) :
    w.Run m0 A0 c0 q qo N (⟨d, n * 8, FixC n q (qo + d) ds⟩ :: F) Q m A c := by
  refine (r.add hd ?_ (fun _ => trivial)).weak (fun _ h => h) And.left
  refine (Holds.const hl).and (Holds.all fun i => Holds.all fun hi => ?_)
  have := (r.fd _ (h i hi)).2
  rw [← Nat.add_assoc] at this
  exact this.mono fun y i _ _ h => ⟨h.1, fun hr => h.2 ⟨hr.1, by have := hr.2.1; dsimp only at *; omega, by have := hr.2.2; dsimp only at *; omega⟩⟩

theorem Goal.fixed {n : Nat} {ds : List F64} (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + n * 8 ≤ N)
    (hn : n < 1000) (hF : ⟨d, n * 8, FixC n q (qo + d) ds⟩ ∈ F)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, n * 8, FixC n q (qo + d) x⟩ ::
      cutFd d (n * 8) F) (Q ∧ FromJson.fixed ov key ds = x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none 139 [.var jo, .const kp, pe, .cast IntTy.u32 (.const (.int IntTy.i32 n))]) rest) := by
  obtain ⟨m', hx, hr⟩ := fixed_call r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega)) hn (r.now hF)
    (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons (r.out.offE a.hp hd (by omega))
      (EvArgs.cons (EvE.cast (EvE.const _) (vfree_cast_u32_i32 n (by omega))) EvArgs.nil)))) a.jv hk
  obtain ⟨A', c', x, r'⟩ := r.res hN hr
  exact Goal.seq hx (k _ _ _ x (r'.weak (fun _ h => h) fun h => ⟨h.1, by simpa using h.2⟩))

/-- The same for a member the specification does not keep. -/
theorem Goal.fixedU {n : Nat} (key : String) (r : w.Run m0 A0 c0 q qo N F Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d) (hN : d + n * 8 ≤ N)
    (hn : n < 1000)
    (k : ∀ m' A' c', w.Run m0 A0 c0 q qo N (cutFd d (n * 8) F) Q m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none 139 [.var jo, .const kp, pe, .cast IntTy.u32 (.const (.int IntTy.i32 n))]) rest) := by
  have O := r.out.sub (qo' := qo + d) (n' := n * 8) (by omega) (by omega)
  obtain ⟨ds, h⟩ := fix_any O
  obtain ⟨m', hx, A', c', x, T, hC, hs⟩ := fixed_call r.T.st O hn h
    (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons (r.out.offE a.hp hd (by omega))
      (EvArgs.cons (EvE.cast (EvE.const _) (vfree_cast_u32_i32 n (by omega))) EvArgs.nil)))) a.jv hk
  exact Goal.seq hx (k _ _ _ (r.write hN T))

/-- `s.data && tg3__str_eq_cstr(s, "literal")` -/
theorem str_is_ev {s cs : Bytes} {k : Nat} (S : w.St m A c) (O : w.Out m A q qo N) (hj : lc j = some (.ptr q qo))
    (hd : offE j pe = some d) (hN : d + 16 ≤ N) (h : StrC q (qo + d) s m)
    (hl : k + cs.length < Gen.literals.length) (hc : (Gen.literals.drop k).take cs.length = cs)
    (h0 : Gen.literals[k + cs.length]? = some 0) (hnz : ∀ i < cs.length, cs[i]? ≠ some 0) (hne : cs ≠ [])
    (hlen : cs.length < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.land (.load .ptr (.field pe 0)) (.call 26 [pe, .const (.ptr 4096 k)]))
      (boolVal (decide (s = cs))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have he := O.offE hj hd (by omega)
  obtain ⟨blk, hO⟩ := O.ex
  have hb := hO.len
  have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field pe 0) (.ptr q (qo + d)) := by
    have := O.offE hj (e := .field pe 0) (d := d) (by simp [offE, hd]) (by omega); exact this
  rcases h3 with ⟨rfl, h3⟩ | ⟨b, o, hb32, ho, h3, h4⟩
  · have hp : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field pe 0)) .null := by
      have := h3.fld hO.mem (by decide)
      exact evLoadNullAt hf hO.mem this
    have : decide (([] : Bytes) = cs) = false := by simpa using fun h => hne h
    rw [this]
    exact EvE.land_false hp rfl
  · have hpk : ptrPack (.ptr b o) < 18446744073709551616 := by simp only [ptrPack]; omega
    have hp : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field pe 0)) (.ptr b o) :=
      evLoadPtrK hf hO.mem (h3.fld hO.mem hpk) hb32 (by omega)
    obtain ⟨sb, g1, g2, g3⟩ := h4.left
    have g := h1.get hO.mem
    rw [encodeLE_length] at g
    have g' := h3.get hO.mem
    rw [encodeLE_length] at g'
    have hc26 := evStrEqCstr lc m false q (qo + d) 4096 k ⟨b, o⟩ blk Gen.literals sb s cs pe he hO.mem S.lits (by omega)
      g.2 h2 (fun _ => g'.2) ⟨by show b < _; omega, by show o < _; omega⟩ g1 g2 g3 hc h0 hnz hlen
    have hv : (Val.int IntTy.i32 (if s = cs then 1 else 0)) = boolVal (decide (s = cs)) := by
      by_cases h : s = cs <;> simp [h, boolVal]
    rw [hv] at hc26
    exact EvE.land_true hp rfl hc26 (truthy_boolVal _)

end

end World
end GlTF.C.Proofs
