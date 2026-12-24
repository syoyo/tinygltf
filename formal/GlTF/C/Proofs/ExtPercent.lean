/-
  Percent-encoded URIs: `tg3__hex_digit` and `tg3__percent_decode`.
-/
import GlTF.C.Proofs.T5Held
import GlTF.C.Proofs.T4Hex

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.FromJson GlTF.Json
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### The specification -/

theorem percentDecode_nil : percentDecode [] = [] := by rw [percentDecode]

/-- The byte that the C code reads at the front, and how much input it uses. -/
def pctHead (u : Bytes) : UInt8 × Nat :=
  match u with
  | 0x25 :: x :: y :: _ =>
    match hexVal x, hexVal y with
    | some hi, some lo => (UInt8.ofNat (hi * 16 + lo), 3)
    | _, _ => (0x25, 1)
  | c :: _ => (c, 1)
  | [] => (0, 1)

theorem percentDecode_step {u : Bytes} (h : u ≠ []) : percentDecode u = (pctHead u).1 :: percentDecode (u.drop (pctHead u).2) := by
  conv => lhs; rw [percentDecode.eq_def]
  match u, h with
  | [], h => exact absurd rfl h
  | c :: r, _ =>
    by_cases hc : c = 37
    · subst hc
      match r with
      | [] => rfl
      | [x] => rfl
      | x :: y :: r' =>
        simp only [pctHead]
        cases h1 : hexVal x <;> cases h2 : hexVal y <;> rfl
    · have e : pctHead (c :: r) = (c, 1) := by
        unfold pctHead; split
        · rename_i e; cases e; exact absurd rfl hc
        · rename_i e; cases e; rfl
        · rename_i e; cases e
      rw [e]
      dsimp only
      split
      · exact absurd rfl hc
      · rfl

theorem percentDecode_length (u : Bytes) : (percentDecode u).length ≤ u.length := by
  suffices h : ∀ n (u : Bytes), u.length ≤ n → (percentDecode u).length ≤ u.length from h _ u (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro u hu; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hu), percentDecode_nil]; exact Nat.le_refl _
  | succ n ih =>
    intro u hu
    by_cases hne : u = []
    · rw [hne, percentDecode_nil]; exact Nat.le_refl _
    have hp := List.length_pos_iff.2 hne
    have h2 : 1 ≤ (pctHead u).2 := by unfold pctHead; repeat' split <;> simp
    have := ih (u.drop (pctHead u).2) (by rw [List.length_drop]; omega)
    rw [percentDecode_step hne, List.length_cons]
    rw [List.length_drop] at this
    omega

/-- Value of a hexadecimal digit, 16 for other characters. -/
def hexD (c : UInt8) : Nat := (hexVal c).getD 16

theorem hexD_lt (c : UInt8) : hexD c < 16 ↔ ∃ d, hexVal c = some d ∧ hexD c = d := by
  unfold hexD
  cases h : hexVal c with
  | none => simp
  | some d => simp [hexVal_lt h]

theorem hexD_le (c : UInt8) : hexD c ≤ 16 := by
  unfold hexD
  cases h : hexVal c with
  | none => simp
  | some d => have := hexVal_lt h; simp; omega

/-- The two digit variables of the C loop. -/
def digs (u : Bytes) : Nat × Nat :=
  if u.getD 0 0 = 37 ∧ 2 < u.length then (hexD (u.getD 1 0), hexD (u.getD 2 0)) else (16, 16)

theorem pctHead_eq {u : Bytes} (h : u ≠ []) :
    pctHead u = if (digs u).1 < 16 ∧ (digs u).2 < 16 then (UInt8.ofNat ((digs u).1 * 16 + (digs u).2), 3) else (u.getD 0 0, 1) := by
  unfold pctHead
  split
  · rename_i x y r
    have e : digs (37 :: x :: y :: r) = (hexD x, hexD y) := by unfold digs; rw [if_pos (by simp)]; rfl
    rw [e]
    split
    · rename_i hi lo h1 h2
      have := hexVal_lt h1; have := hexVal_lt h2
      simp only [hexD, h1, h2, Option.getD_some]
      rw [if_pos (by omega)]
    · rename_i h1
      rw [if_neg]; rfl
      rintro ⟨a, b⟩
      obtain ⟨d, a, _⟩ := (hexD_lt x).1 a
      obtain ⟨d', b, _⟩ := (hexD_lt y).1 b
      exact h1 _ _ a b
  · rename_i c r h1
    have e : digs (c :: r) = (16, 16) := by
      unfold digs
      rw [if_neg]
      rintro ⟨a, b⟩
      match r, b with
      | x :: y :: r', _ => exact h1 x y r' (show c = 37 from a) rfl
    rw [e]; rfl
  · exact absurd rfl h

/-! ### `tg3__hex_digit` -/

theorem sub_chr {c : UInt8} {k : Nat} (h1 : k ≤ c.toNat) (h2 : c.toNat < 128) :
    evalBin .sub (some IntTy.i32) (.int IntTy.i32 (chr c)) (.int IntTy.i32 k) = .ok (.int IntTy.i32 (c.toNat - k)) := by
  have e : chr c = c.toNat := by
    have hc := c.toNat_lt
    unfold chr; rw [int32_wrap_i8_value _ hc, if_pos h2]
  rw [e]
  have a1 := toInt_small h2
  have a2 := toInt_small (show k < 128 by omega)
  rw [show evalBin .sub (some IntTy.i32) (.int IntTy.i32 c.toNat) (.int IntTy.i32 k) = evalBinInt .sub IntTy.i32 (.int IntTy.i32 c.toNat) (.int IntTy.i32 k) from rfl]
  simp only [evalBinInt, binInt, intOf, arith, Bool.false_or, Bool.false_eq_true, if_false, Res.bind_ok, Res.bind_eq,
    show IntTy.i32.signed = true from rfl, if_true, a1, a2]
  have r : IntTy.i32.wrap ((c.toNat : Int) - k) = c.toNat - k := by
    simp only [IntTy.wrap, IntTy.i32, IntTy.modulus, Int.ofNat_eq_natCast]; omega
  simp only [r]
  rw [if_pos (by simp [IntTy.i32, IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega)]

theorem hex_digit_body (c : UInt8) (m : Mem) (ro : Bool) :
    ∃ l', ExS Gen.prog ⟨frameLocals [0] [.int IntTy.i8 c.toNat], m, ro⟩ Gen.tg3__hex_digit.body (.ret (some (.int IntTy.u32 (hexD c)))) ⟨l', m, ro⟩ := by
  have hc := c.toNat_lt
  generalize hl0 : frameLocals [0] [.int IntTy.i8 c.toNat] = l0
  have b0 : l0 0 = some (.int IntTy.i8 c.toNat) := by rw [← hl0]; rfl
  have e0 : EvE Gen.prog ⟨l0, m, ro⟩ (.cast IntTy.i32 (.var 0)) (.int IntTy.i32 (chr c)) := EvE.cast (EvE.var b0) (evalCast_i32_i8 _ hc)
  have t : ∀ a b : Nat, 0 < a → a < 128 → b < 128 → TE ⟨l0, m, ro⟩ (.land (.bin .ge (some IntTy.i32) (.cast IntTy.i32 (.var 0)) (.const (.int IntTy.i32 a)))
      (.bin .le (some IntTy.i32) (.cast IntTy.i32 (.var 0)) (.const (.int IntTy.i32 b)))) (a ≤ c.toNat ∧ c.toNat ≤ b) := fun a b h1 h2 h3 =>
    (TE.land (te_ge h1 h2 e0) fun _ => te_le h3 e0).congr (by omega)
  have v : ∀ k : Nat, k ≤ c.toNat → c.toNat < 128 → EvE Gen.prog ⟨l0, m, ro⟩ (.cast IntTy.u32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 0)) (.const (.int IntTy.i32 k))))
      (.int IntTy.u32 (c.toNat - k)) := fun k h1 h2 =>
    EvE.cast (EvE.bin e0 (EvE.const _) (sub_chr h1 h2)) (vfree_cast_u32_i32 _ (by omega))
  unfold Gen.tg3__hex_digit
  refine ⟨l0, ?_⟩
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · refine ExS.seq_ret ((t 48 57 (by omega) (by omega) (by omega)).ite (fun _ => ?_) fun h => absurd h1 h)
    rw [show hexD c = c.toNat - 48 by simp [hexD, hexVal, h1]]
    exact ExS.ret (v 48 h1.1 (by omega))
  refine ExS.seq ((t 48 57 (by omega) (by omega) (by omega)).ite (fun h => absurd h h1) fun _ => ExS.skip) ?_
  by_cases h2 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
  · refine ExS.seq_ret ((t 65 70 (by omega) (by omega) (by omega)).ite (fun _ => ?_) fun h => absurd h2 h)
    rw [show hexD c = c.toNat - 65 + 10 by simp only [hexD, hexVal]; rw [if_neg h1, if_neg (by omega), if_pos h2]; simp only [Option.getD_some]; omega]
    exact ExS.ret (EvE.bin (v 65 h2.1 (by omega)) (EvE.const _) (add_u32 (by omega)))
  refine ExS.seq ((t 65 70 (by omega) (by omega) (by omega)).ite (fun h => absurd h h2) fun _ => ExS.skip) ?_
  by_cases h3 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
  · refine ExS.seq_ret ((t 97 102 (by omega) (by omega) (by omega)).ite (fun _ => ?_) fun h => absurd h3 h)
    rw [show hexD c = c.toNat - 97 + 10 by simp only [hexD, hexVal]; rw [if_neg h1, if_pos h3]; simp only [Option.getD_some]; omega]
    exact ExS.ret (EvE.bin (v 97 h3.1 (by omega)) (EvE.const _) (add_u32 (by omega)))
  refine ExS.seq ((t 97 102 (by omega) (by omega) (by omega)).ite (fun h => absurd h h3) fun _ => ExS.skip) ?_
  rw [show hexD c = 16 by simp only [hexD, hexVal]; rw [if_neg h1, if_neg h3, if_neg h2]; rfl]
  exact ExS.ret (EvE.const _)

theorem te_u32lt {lc : Locals} {m : Mem} {ro : Bool} {a b : Expr} {x y : Nat} (ha : EvE Gen.prog ⟨lc, m, ro⟩ a (.int IntTy.u32 x)) (hb : EvE Gen.prog ⟨lc, m, ro⟩ b (.int IntTy.u32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) : TE ⟨lc, m, ro⟩ (.bin .lt (some IntTy.u32) a b) (x < y) :=
  TE.bool (EvE.bin ha hb (evalBin_lt_u32 _ _ hx hy)) (by simp)

/-! ### `tg3__percent_decode` -/

theorem ev_byte {lc : Locals} {m : Mem} {ro : Bool} {pE iE : Expr} {b o i : Nat} {u : Bytes} (hp : EvE Gen.prog ⟨lc, m, ro⟩ pE (.ptr b o))
    (hi : EvE Gen.prog ⟨lc, m, ro⟩ iE (.int IntTy.u32 i)) (h : At m b o u) (hin : i < u.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i8) (.index pE iE 1)) (.int IntTy.i8 (u.getD i 0).toNat) := by
  obtain ⟨blk, hm, hu1, hu2⟩ := h
  have hb : blk[o + i]? = some (u.getD i 0) := by
    have := congrArg (·[i]?) hu2
    simp only [List.getElem?_take, hin, if_true, List.getElem?_drop] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]; rfl
  refine EvE.load (EvE.index (r := .ptr b (o + i)) hp hi ?_) (load_i8_byte m b blk _ _ hm (by omega) hb)
  simp only [IntTy.u32, ptrAddN, hm, Bool.false_eq_true, if_false, Nat.mul_one]
  rw [if_pos (by omega)]

theorem at_snoc {m : Mem} {b o : Nat} {blk p bs : Bytes} (hm : m b = some blk) (h : At m b o p) (hl : o + p.length + bs.length ≤ blk.length) :
    At (m.upd b (splice blk (o + p.length) bs)) b o (p ++ bs) := by
  obtain ⟨_, h2⟩ := h.get hm
  refine ⟨_, by simp only [Mem.upd, if_true]; rfl, by rw [splice_length _ _ _ (by omega), List.length_append]; omega, ?_⟩
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop, splice_getElem? _ _ _ (by omega), List.length_append]
  by_cases h1 : i < p.length
  · have e := congrArg (·[i]?) h2
    simp only [List.getElem?_take, List.getElem?_drop, if_pos h1] at e
    rw [List.getElem?_append_left h1, if_pos (by omega), if_pos (by omega), e]
  · rw [List.getElem?_append_right (by omega)]
    by_cases h3 : i < p.length + bs.length
    · rw [if_pos h3, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg h3, List.getElem?_eq_none (by omega)]

theorem getD_drop0 {u : Bytes} {i k : Nat} : (u.drop i).getD k 0 = u.getD (i + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

namespace World
variable {w : World} {m : Mem} {A : Arena} {c : Block}

theorem percent_loop {b o ub uo : Nat} {u : Bytes} {m0 : Mem} (hul : u.length < 4294967296)
    (hsrc : ∀ m', w.To m0 A c m' A c (Reg b o u.length) → At m' ub uo u) (O : w.Out m0 A b o u.length) :
    ∀ k i n (lc : Locals) (m : Mem) (pre : Bytes), u.length - i ≤ k → i ≤ u.length → pre.length = n → n ≤ i →
      w.To m0 A c m A c (Reg b o u.length) → At m b o pre → percentDecode u = pre ++ percentDecode (u.drop i) →
      lc 0 = some (.ptr b o) → lc 1 = some (.ptr ub uo) → lc 2 = some (.int IntTy.u32 u.length) → lc 3 = some (.int IntTy.u32 i) → lc 4 = some (.int IntTy.u32 n) →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__percent_decode_loop0 .normal ⟨lc', m', false⟩ ∧ w.To m0 A c m' A c (Reg b o u.length) ∧
        At m' b o (percentDecode u) ∧ lc' 4 = some (.int IntTy.u32 (percentDecode u).length) := by
  intro k
  induction k with
  | zero =>
    intro i n lc m pre hk hi hn hni T hA hd h0 h1 h2 h3 h4
    have : i = u.length := by omega
    subst this
    rw [List.drop_length, percentDecode_nil, List.append_nil] at hd
    rw [hd]
    refine ⟨lc, m, ExS.loop_brk (ExS.ite (bc := false) (EvE.bin (EvE.var h3) (EvE.var h2) (evalBin_lt_u32 _ _ hul hul)) (by simp [truthy_boolVal]) ExS.brk), T, hA, ?_⟩
    rw [h4, hn]
  | succ k ih =>
    intro i n lc m pre hk hi hn hni T hA hd h0 h1 h2 h3 h4
    by_cases hlt : i < u.length
    rotate_left
    · exact ih i n lc m pre (by omega) hi hn hni T hA hd h0 h1 h2 h3 h4
    have hne : u.drop i ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    have hU := hsrc m T
    have hstep := percentDecode_step hne
    have hhead := pctHead_eq hne
    have hdig : digs (u.drop i) = if u.getD i 0 = 37 ∧ 2 < u.length - i then (hexD (u.getD (i + 1) 0), hexD (u.getD (i + 2) 0)) else (16, 16) := by
      simp only [digs, getD_drop0, List.length_drop, Nat.add_zero]
    generalize hD : digs (u.drop i) = D at hhead hdig
    obtain ⟨hi', lo⟩ := D
    -- the digits
    let l1 := (lc.upd 5 (.int IntTy.u32 16)).upd 6 (.int IntTy.u32 16)
    have x1 : ExS Gen.prog ⟨lc, m, false⟩ (.set 5 (.const (.int IntTy.u32 16))) .normal ⟨lc.upd 5 (.int IntTy.u32 16), m, false⟩ := ExS.set (EvE.const _)
    have x2 : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.u32 16), m, false⟩ (.set 6 (.const (.int IntTy.u32 16))) .normal ⟨l1, m, false⟩ := ExS.set (EvE.const _)
    have q1 : l1 1 = some (.ptr ub uo) := h1
    have q2 : l1 2 = some (.int IntTy.u32 u.length) := h2
    have q3 : l1 3 = some (.int IntTy.u32 i) := h3
    have ec : ∀ {l' : Locals} {j : Nat} {iE : Expr}, l' 1 = some (.ptr ub uo) → EvE Gen.prog ⟨l', m, false⟩ iE (.int IntTy.u32 j) → j < u.length →
        EvE Gen.prog ⟨l', m, false⟩ (.load (.int IntTy.i8) (.index (.var 1) iE 1)) (.int IntTy.i8 (u.getD j 0).toNat) :=
      fun g1 g hj => ev_byte (EvE.var (i := 1) g1) g hU hj
    have t1 := TE.land (te_eq 37 (by decide) (EvE.cast (ec q1 (EvE.var (i := 3) q3) hlt) (evalCast_i32_i8 _ (UInt8.toNat_lt _)))) fun _ =>
      te_u32gt (EvE.bin (EvE.var (i := 2) q2) (EvE.var (i := 3) q3) (sub_u32 hul hi)) (EvE.const (.int IntTy.u32 2)) (show u.length - i < _ by omega) (show 2 < 4294967296 by omega)
    let l2 := (l1.upd 5 (.int IntTy.u32 hi')).upd 6 (.int IntTy.u32 lo)
    have x3 : ExS Gen.prog ⟨l1, m, false⟩ (.ite (.land (.bin .eq (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 1) (.var 3) 1))) (.const (.int IntTy.i32 37)))
          (.bin .gt (some IntTy.u32) (.bin .sub (some IntTy.u32) (.var 2) (.var 3)) (.const (.int IntTy.u32 2))))
        (.seq (.call (some 5) 248 [(.load (.int IntTy.i8) (.index (.var 1) (.bin .add (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 1))) 1))])
          (.call (some 6) 248 [(.load (.int IntTy.i8) (.index (.var 1) (.bin .add (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 2))) 1))])) .skip)
        .normal ⟨l2, m, false⟩ := by
      refine t1.ite (fun h => ?_) fun h => ?_
      · rw [if_pos h] at hdig
        cases hdig
        obtain ⟨s1, y1⟩ := hex_digit_body (u.getD (i + 1) 0) m false
        obtain ⟨s2, y2⟩ := hex_digit_body (u.getD (i + 2) 0) m false
        have z1 := ExS.call_dst (d := 5) (f := 248) (fn := Gen.tg3__hex_digit) (EvArgs.cons (ec q1 (EvE.bin (EvE.var (i := 3) q3) (EvE.const (.int IntTy.u32 1)) (add_u32 (by omega))) (by omega)) EvArgs.nil) rfl rfl y1
        have z2 := ExS.call_dst (d := 6) (f := 248) (fn := Gen.tg3__hex_digit) (EvArgs.cons (ec (l' := l1.upd 5 (.int IntTy.u32 (hexD (u.getD (i + 1) 0)))) q1
          (EvE.bin (EvE.var (i := 3) q3) (EvE.const (.int IntTy.u32 2)) (add_u32 (by omega))) (by omega)) EvArgs.nil) rfl rfl y2
        exact ExS.seq z1 z2
      · rw [if_neg h] at hdig
        cases hdig
        have : l2 = l1 := by
          funext x; by_cases h5 : x = 5 <;> by_cases h6 : x = 6 <;> simp [l2, l1, Locals.upd, h5, h6]
        rw [this]; exact ExS.skip
    have r0 : l2 0 = some (.ptr b o) := h0
    have r1 : l2 1 = some (.ptr ub uo) := h1
    have r2 : l2 2 = some (.int IntTy.u32 u.length) := h2
    have r3 : l2 3 = some (.int IntTy.u32 i) := h3
    have r4 : l2 4 = some (.int IntTy.u32 n) := h4
    have r5 : l2 5 = some (.int IntTy.u32 hi') := rfl
    have r6 : l2 6 = some (.int IntTy.u32 lo) := rfl
    clear_value l2
    have hdl : hi' ≤ 16 ∧ lo ≤ 16 := by
      split at hdig <;> cases hdig
      · exact ⟨hexD_le _, hexD_le _⟩
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    -- one byte is written
    obtain ⟨blk, hm, hbl, T1, _⟩ := T.st.write (bs := [(pctHead (u.drop i)).1]) (O.next T) (d := o + n) (by omega) (by simp; omega) (by simp)
    simp only [List.length_singleton] at hbl
    have T2 := T.trans T1 fun x j _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; simp only [List.length_singleton] at this; omega⟩
    have A2 := at_snoc (bs := [(pctHead (u.drop i)).1]) hm hA (by simp only [List.length_singleton]; omega)
    rw [hn] at A2
    have eo : EvE Gen.prog ⟨l2, m, false⟩ (.index (.var 0) (.var 4) 1) (.ptr b (o + n)) := by
      refine EvE.index (EvE.var r0) (EvE.var r4) ?_
      simp only [IntTy.u32, ptrAddN, hm, Bool.false_eq_true, if_false, Nat.mul_one]
      rw [if_pos (by omega)]
    have st : ∀ {vE : Expr} {x : UInt8}, EvE Gen.prog ⟨l2, m, false⟩ vE (.int IntTy.i8 x.toNat) →
        ExS Gen.prog ⟨l2, m, false⟩ (.store (.int IntTy.i8) (.index (.var 0) (.var 4) 1) vE) .normal ⟨l2, m.upd b (splice blk (o + n) [x]), false⟩ := fun {vE x} hv => by
      have := ExS.store eo hv rfl (store_int m b (o + n) blk hm IntTy.i8 x.toNat (show o + n + 1 ≤ _ by omega))
      rwa [show encodeLE IntTy.i8.bytes x.toNat = [x] by simp [encodeLE, IntTy.i8, IntTy.bytes]] at this
    have t2 := TE.land (te_u32lt (EvE.var (p := Gen.prog) (s := ⟨l2, m, false⟩) (i := 5) r5) (EvE.const (.int IntTy.u32 16)) (by omega) (by omega)) fun _ =>
      te_u32lt (EvE.var (p := Gen.prog) (s := ⟨l2, m, false⟩) (i := 6) r6) (EvE.const (.int IntTy.u32 16)) (by omega) (by omega)
    have hcnt : (pctHead (u.drop i)).2 ≤ u.length - i := by
      rw [hhead]; split
      · rename_i h
        split at hdig
        · rename_i h'; have := h'.2; show 3 ≤ _; omega
        · cases hdig; exact absurd h.1 (by decide)
      · show 1 ≤ _; omega
    have hc1 : 1 ≤ (pctHead (u.drop i)).2 := by rw [hhead]; split <;> simp
    have x4 : ExS Gen.prog ⟨l2, m, false⟩ (.ite (.land (.bin .lt (some IntTy.u32) (.var 5) (.const (.int IntTy.u32 16))) (.bin .lt (some IntTy.u32) (.var 6) (.const (.int IntTy.u32 16))))
        (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 4) 1) (.cast IntTy.i8 (.bin .add (some IntTy.u32) (.bin .mul (some IntTy.u32) (.var 5) (.const (.int IntTy.u32 16))) (.var 6))))
          (.set 3 (.bin .add (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 3)))))
        (.seq (.store (.int IntTy.i8) (.index (.var 0) (.var 4) 1) (.load (.int IntTy.i8) (.index (.var 1) (.var 3) 1)))
          (.set 3 (.bin .add (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 1))))))
        .normal ⟨l2.upd 3 (.int IntTy.u32 (i + (pctHead (u.drop i)).2)), m.upd b (splice blk (o + n) [(pctHead (u.drop i)).1]), false⟩ := by
      refine t2.ite (fun h => ?_) fun h => ?_
      · rw [if_pos h] at hhead
        rw [hhead] at hcnt ⊢
        dsimp only at hcnt ⊢
        refine ExS.seq (st (EvE.cast (EvE.bin (EvE.bin (EvE.var (i := 5) r5) (EvE.const (.int IntTy.u32 16)) (evalBin_mul_u32 _ _ (by omega) (by omega) (by omega))) (EvE.var (i := 6) r6) (add_u32 (by omega))) ?_))
          (ExS.set (EvE.bin (EvE.var (i := 3) r3) (EvE.const (.int IntTy.u32 3)) (add_u32 (by omega))))
        simp only [evalCast, IntTy.u32, IntTy.i8, IntTy.modulus, Bool.false_eq_true, if_false, UInt8.toNat_ofNat']
      · rw [if_neg h, getD_drop0, Nat.add_zero] at hhead
        rw [hhead] at hcnt ⊢
        exact ExS.seq (st (ec r1 (EvE.var (i := 3) r3) hlt)) (ExS.set (EvE.bin (EvE.var (i := 3) r3) (EvE.const (.int IntTy.u32 1)) (add_u32 (by omega))))
    have x5 : ExS Gen.prog ⟨l2.upd 3 (.int IntTy.u32 (i + (pctHead (u.drop i)).2)), m.upd b (splice blk (o + n) [(pctHead (u.drop i)).1]), false⟩
        (.set 4 (.bin .add (some IntTy.u32) (.var 4) (.const (.int IntTy.u32 1)))) .normal ⟨(l2.upd 3 (.int IntTy.u32 (i + (pctHead (u.drop i)).2))).upd 4 (.int IntTy.u32 (n + 1)), _, false⟩ :=
      ExS.set (EvE.bin (EvE.var (i := 4) r4) (EvE.const (.int IntTy.u32 1)) (add_u32 (by omega)))
    obtain ⟨lc', m', y, z⟩ := ih (i + (pctHead (u.drop i)).2) (n + 1) ((l2.upd 3 (.int IntTy.u32 (i + (pctHead (u.drop i)).2))).upd 4 (.int IntTy.u32 (n + 1))) _ (pre ++ [(pctHead (u.drop i)).1])
      (by omega) (by omega) (by simp [hn]) (by omega) T2 A2 (by rw [hd, hstep, List.drop_drop]; simp) r0 r1 r2 rfl rfl
    exact ⟨lc', m', ExS.loop_next (ExS.ite (bc := true) (EvE.bin (EvE.var h3) (EvE.var h2) (evalBin_lt_u32 _ _ (by omega) hul)) (by simp [truthy_boolVal, hlt])
      (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 x5))))) (Or.inl rfl) ExS.skip y, z⟩

/-- `tg3__percent_decode(out, uri, len)` for a fresh `out`. -/
theorem percent_call {b o ub uo : Nat} {u : Bytes} {lc : Locals} {args : List Expr} (S : w.St m A c) (hul : u.length < 4294967296)
    (hsrc : ∀ m', w.To m A c m' A c (Reg b o u.length) → At m' ub uo u) (O : w.Out m A b o u.length)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr b o, .ptr ub uo, .int IntTy.u32 u.length]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some 5) 249 args) .normal ⟨lc.upd 5 (.int IntTy.u32 (percentDecode u).length), m', false⟩ ∧
      w.To m A c m' A c (Reg b o u.length) ∧ At m' b o (percentDecode u) := by
  generalize hl0 : frameLocals [0, 1, 2] [.ptr b o, .ptr ub uo, .int IntTy.u32 u.length] = l0
  have x1 : ExS Gen.prog ⟨l0, m, false⟩ (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal ⟨l0.upd 3 (.int IntTy.u32 0), m, false⟩ := ExS.set ev0u32
  have x2 : ExS Gen.prog ⟨l0.upd 3 (.int IntTy.u32 0), m, false⟩ (.set 4 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨(l0.upd 3 (.int IntTy.u32 0)).upd 4 (.int IntTy.u32 0), m, false⟩ := ExS.set ev0u32
  obtain ⟨blk, hO⟩ := O.ex
  have hOl := hO.len
  obtain ⟨lc', m', y, T, hA, h4⟩ := percent_loop hul hsrc O u.length 0 0 ((l0.upd 3 (.int IntTy.u32 0)).upd 4 (.int IntTy.u32 0)) m [] (by omega) (by omega) rfl (Nat.le_refl _)
    ((S.refl _)) ⟨blk, hO.mem, by simp; omega, rfl⟩ rfl (by rw [← hl0]; rfl) (by rw [← hl0]; rfl) (by rw [← hl0]; rfl) rfl rfl
  exact ⟨m', ExS.call_dst (fn := Gen.tg3__percent_decode) ha rfl rfl (by rw [show Gen.tg3__percent_decode.params = [0, 1, 2] from rfl, hl0]; exact ExS.seq x1 (ExS.seq x2 (ExS.seq y (ExS.ret (EvE.var h4))))), T, hA⟩

end World

end GlTF.C.Proofs
