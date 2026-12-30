import GlTF.C.Proofs.T7SerBase
import GlTF.C.Proofs.T7Sep
import GlTF.C.Proofs.T7Close

/-!
  # T7 serializer: body-level call contracts for the leaf writers

  Uniform `LeafPost` contracts for `write_open_bracket` (290),
  `write_colon_sep` (288), `indent` (271), `write_sep_indent` (283),
  `close_container` (284), `write_lit_token` (287), `write_int_token` (286),
  `write_real_token` (285), `write_real_token_at` (291),
  `stringify_quoted` (281), `write_string_token` (289), and
  `write_key_colon` (292).
-/

namespace GlTF.C.Proofs

open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000

def indentBytes (ind depth : Nat) : Block :=
  if ind = 0 then [] else [10] ++ List.replicate (ind * depth) 32
set_option maxHeartbeats 16000000

/-! ### Small expression and list helpers -/

theorem exsIteB {p : Prog} {s : State} {c : Expr} {b : Bool} {t f : Stmt}
    {r : Outcome} {s' : State}
    (hc : EvE p s c (boolVal b)) (ht : ExS p s t r s') (hf : ExS p s f r s') :
    ExS p s (.ite c t f) r s' := by
  cases b
  · exact ExS.ite hc (truthy_boolVal false) hf
  · exact ExS.ite hc (truthy_boolVal true) ht

theorem evalBin_eq_i32_small_ser (a c : Nat) (ha : a < 2147483648)
    (hc : c < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c) =
      .ok (boolVal (decide (a = c))) := by
  rw [evalBin_eq_i32_gen a c (by omega) (by omega)]
  congr 2
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus,
    show ¬ (2147483648 ≤ a) by omega, show ¬ (2147483648 ≤ c) by omega]
  omega

theorem evCastU64ofI32Const (n : Nat) (hn : n < 2147483648) {s : State} :
    EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 n))) (.int IntTy.u64 n) := by
  refine EvE.cast (EvE.const _) ?_
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    show ¬ (2147483648 ≤ n) by omega, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]
  omega

theorem evBinAddI32Const1 {s : State} {e : Expr} {n : Nat}
    (he : EvE Gen.prog s e (.int IntTy.i32 n)) (hn : n + 1 < 2147483648) :
    EvE Gen.prog s (.bin .add (some IntTy.i32) e (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (n + 1)) :=
  EvE.bin he (EvE.const _) (evalBin_add_i32_ser n 1 hn)

theorem replicate_app_singleton (x : Nat) (i : Nat) :
    List.replicate i x ++ [x] = List.replicate (i + 1) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hL : List.replicate (i + 1) x ++ [x] = x :: (List.replicate i x ++ [x]) := by
      rw [List.replicate_succ (n := i) (a := x), List.cons_append]
    rw [hL, ih]
    exact (List.replicate_succ (n := i + 1) (a := x)).symm

theorem splice_drop_take_prefix (blk : Block) (o k : Nat) (bs : Block)
    (hk : k ≤ bs.length) (hroom : o + bs.length ≤ blk.length) :
    ((splice blk o bs).drop o).take k = bs.take k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  rw [splice_getElem? blk o bs hroom (o + i)]
  by_cases h1 : i < k <;> by_cases h2 : i < bs.length <;>
    simp [h1, h2, show ¬ (o + i < o) by omega,
      show (o + i < o + bs.length) ↔ (i < bs.length) by omega,
      Nat.add_sub_cancel_left] <;> omega

/-! ### 290 `tg3json__write_open_bracket` -/

/-! ### `GuardOk` chain helpers for right-nested statement ASTs -/

theorem guardOk_guard_then {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {cur sfx : Block}
    {lc : Locals} {m : Mem} {k n : Nat} {rest : Stmt}
    (hk : lc k = some (.int IntTy.i32 n)) (hn : n = 0 ∨ n = 1)
    (hs : BufState m0 m b nn S cur)
    (hrest : n = 1 → GuardOk m0 b nn S cur sfx lc m rest) :
    GuardOk m0 b nn S cur sfx lc m
      (.seq (.ite (.un .lnot IntTy.i32 (.var k)) (.ret (some (.const (.int IntTy.i32 0)))) .skip) rest) := by
  obtain ⟨hN, hZ⟩ := guardNotOk (m := m) hk hn
  rcases hn with rfl | rfl
  · right
    exact ⟨lc, m, ExS.seq_ret (hZ rfl), cur, hs⟩
  · rcases hrest rfl with ⟨lcb, out, hexs, hbuf⟩ | ⟨lcb, out, hexs, outText, hbuf⟩
    · exact Or.inl ⟨lcb, out, ExS.seq (hN rfl) hexs, by simpa using hbuf⟩
    · exact Or.inr ⟨lcb, out, ExS.seq (hN rfl) hexs, outText, hbuf⟩

theorem guardOk_call_then {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text sfx1 sfx2 : Block}
    {lc : Locals} {m : Mem} {d f : Nat} {args : List Expr} {rest : Stmt}
    (hcall : ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f args) .normal ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text sfx1 r)
    (hrest : ∀ (lc1 : Locals) (m1 : Mem),
      lc1 d = some (.int IntTy.i32 1) → BufState m0 m1 b nn S (text ++ sfx1) →
      GuardOk m0 b nn S (text ++ sfx1) sfx2 lc1 m1 rest) :
    GuardOk m0 b nn S text (sfx1 ++ sfx2) lc m
      (.seq (.call (some d) f args)
        (.seq (.ite (.un .lnot IntTy.i32 (.var d)) (.ret (some (.const (.int IntTy.i32 0)))) .skip) rest)) := by
  obtain ⟨r, out, hS, hp⟩ := hcall
  rcases hp with ⟨rfl, hbuf⟩ | ⟨rfl, outText, hbuf⟩
  · have hlc1 : (lc.upd d (.int IntTy.i32 1)) d = some (.int IntTy.i32 1) := by simp
    have hg : ExS Gen.prog ⟨lc.upd d (.int IntTy.i32 1), out, false⟩
        (.ite (.un .lnot IntTy.i32 (.var d)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨lc.upd d (.int IntTy.i32 1), out, false⟩ :=
      (guardNotOk (m := out) hlc1 (Or.inr (by rfl))).1 (by rfl)
    rcases hrest (lc.upd d (.int IntTy.i32 1)) out hlc1 hbuf with
      ⟨lcb, out2, hexs2, hbuf2⟩ | ⟨lcb, out2, hexs2, outText2, hbuf2⟩
    · left
      refine ⟨lcb, out2, ExS.seq hS (ExS.seq hg hexs2), ?_⟩
      rw [← List.append_assoc]; exact hbuf2
    · right
      exact ⟨lcb, out2, ExS.seq hS (ExS.seq hg hexs2), outText2, hbuf2⟩
  · right
    have hlc0 : (lc.upd d (.int IntTy.i32 0)) d = some (.int IntTy.i32 0) := by simp
    have hg : ExS Gen.prog ⟨lc.upd d (.int IntTy.i32 0), out, false⟩
        (.ite (.un .lnot IntTy.i32 (.var d)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd d (.int IntTy.i32 0), out, false⟩ :=
      (guardNotOk (m := out) hlc0 (Or.inl (by rfl))).2 (by rfl)
    exact ⟨lc.upd d (.int IntTy.i32 0), out, ExS.seq hS (ExS.seq_ret hg), outText, hbuf⟩

/-- Package a body ending in `ret const 1` or `seq call (ret var k)`. -/
theorem guardOk_body_result {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text okSfx : Block}
    {lc : Locals} {m : Mem} {stmt : Stmt} {okLocal : Nat}
    (h : GuardOk m0 b nn S text okSfx lc m stmt)
    (hok : ∀ (lcb : Locals) (out : Mem), BufState m0 out b nn S (text ++ okSfx) →
      lcb okLocal = some (.int IntTy.i32 1)) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.seq stmt (.ret (some (.var okLocal))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text okSfx r := by
  rcases h with ⟨lcb, out, hexs, hbuf⟩ | ⟨lcb, out, hexs, outText, hbuf⟩
  · exact ⟨.int IntTy.i32 1, lcb, out,
      ExS.seq hexs (serRetVar (hok lcb out hbuf)), Or.inl ⟨rfl, hbuf⟩⟩
  · exact ⟨.int IntTy.i32 0, lcb, out, ExS.seq_ret hexs, Or.inr ⟨rfl, outText, hbuf⟩⟩

theorem guardOk_seq_ret1 {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text okSfx : Block}
    {lc : Locals} {m : Mem} {stmt : Stmt}
    (h : GuardOk m0 b nn S text okSfx lc m stmt) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.seq stmt (.ret (some (.const (.int IntTy.i32 1)))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text okSfx r :=
  guardOk_finish_const1 h

theorem truthy_i32_ser (v : Nat) :
    truthy (.int IntTy.i32 v) = .ok (decide (v ≠ 0)) := by
  simp only [truthy]
  by_cases h : v = 0 <;> simp [h]

/-! ### 290 `tg3json__write_open_bracket` -/

theorem write_open_bracket_body {lc : Locals} {m m0 : Mem} {b nn ch : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i8 ch))
    (hs : BufState m0 m b nn S text) (hch : ch < 256)
    (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_open_bracket.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text [ch.toUInt8] r := by
  obtain ⟨r, out, hcall, hp⟩ := putc_leaf (d := 2) hf (evVarAt h0) (evVarAt h1) hs hch hn
  exact ⟨r, lc.upd 2 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩

theorem write_open_bracket_call {lc : Locals} {m m0 : Mem} {b nn ch d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i8 ch))
    (hs : BufState m0 m b nn S text) (hch : ch < 256)
    (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 290 [a0, a1]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text [ch.toUInt8] r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1]
      [.ptr b 0, .int IntTy.i8 ch] := EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hfid : Gen.prog 290 = some Gen.tg3json__write_open_bracket := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_open_bracket_body
    (lc := frameLocals [0, 1] [.ptr b 0, .int IntTy.i8 ch]) hf (by rfl) (by rfl) hs hch hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

/-! ### 288 `tg3json__write_colon_sep` -/

theorem write_colon_sep_body {lc : Locals} {m m0 : Mem} {b nn ind : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i32 ind))
    (hs : BufState m0 m b nn S text) (hind : ind < 2147483648)
    (hn : text.length + 8 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_colon_sep.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (colonSepBytes ind) r := by
  obtain ⟨r1, m1, hc1, hp1⟩ := putc_leaf (d := 2) hf (evVarAt h0)
    (evCastI8Const 58 (by decide)) hs (by omega) (by omega)
  have h0' : (lc.upd 2 r1) 0 = some (.ptr b 0) := by simp [Locals.upd, h0]
  have h1' : (lc.upd 2 r1) 1 = some (.int IntTy.i32 ind) := by simp [Locals.upd, h1]
  have hcond : EvE Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), m1, false⟩
      (.bin .gt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
      (boolVal (ind > 0)) := EvE.bin (evVarAt h1') (EvE.const _) (evalBin_gt_i32_ser ind 0 hind (by omega))
  rcases hp1 with ⟨rfl, hs1⟩ | ⟨rfl, outText1, hs1⟩
  · have hg1 : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), m1, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨lc.upd 2 (.int IntTy.i32 1), m1, false⟩ :=
      (guardNotOk (m := m1) (k := 2) (lc := lc.upd 2 (.int IntTy.i32 1)) (n := 1) (by simp) (Or.inr (by rfl))).1 (by rfl)
    by_cases hi : ind > 0
    · have hcondT : truthy (boolVal (ind > 0)) = .ok true := by
        rw [show (ind > 0 : Bool) = true from decide_eq_true hi]
        exact truthy_boolVal true
      have g2 : GuardOk m0 b nn S (text ++ [58]) [(32 : Nat).toUInt8] (lc.upd 2 (.int IntTy.i32 1)) m1
          (.seq (.call (some 2) 257 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 32)))])
            (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)) := by
        obtain ⟨r2, out2, hS2, hp2⟩ := putc_leaf (d := 2) hf (evVarAt h0')
          (evCastI8Const 32 (by decide)) hs1 (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
        exact guardOk_call hS2 hp2
      rcases g2 with ⟨lc2, m2, hg2s, hbuf2⟩ | ⟨lc2, m2, hg2s, outT2, hbuf2⟩
      · refine ⟨.int IntTy.i32 1, lc2, m2, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact ExS.seq hc1 (ExS.seq hg1 (ExS.seq (ExS.ite (bc := true) hcond hcondT hg2s) (serRetI32Const 1)))
        · simpa [colonSepBytes, hi] using hbuf2
      · exact ⟨.int IntTy.i32 0, lc2, m2,
          ExS.seq hc1 (ExS.seq hg1 (ExS.seq_ret (ExS.ite (bc := true) hcond hcondT hg2s))),
          Or.inr ⟨rfl, outT2, hbuf2⟩⟩
    · have hcondF : truthy (boolVal (ind > 0)) = .ok false := by
        rw [show (ind > 0 : Bool) = false from decide_eq_false hi]
        exact truthy_boolVal false
      refine ⟨.int IntTy.i32 1, lc.upd 2 (.int IntTy.i32 1), m1, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · exact ExS.seq hc1 (ExS.seq hg1 (ExS.seq (ExS.ite (bc := false) hcond hcondF ExS.skip) (serRetI32Const 1)))
      · simpa [colonSepBytes, hi] using hs1
  · refine ⟨.int IntTy.i32 0, lc.upd 2 (.int IntTy.i32 0), m1, ?_, Or.inr ⟨rfl, outText1, hs1⟩⟩
    have hg1z : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 0), m1, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 2 (.int IntTy.i32 0), m1, false⟩ :=
      (guardNotOk (m := m1) (k := 2) (n := 0) (lc := lc.upd 2 (.int IntTy.i32 0)) (by simp) (Or.inl (by rfl))).2 (by rfl)
    exact ExS.seq hc1 (ExS.seq_ret hg1z)

theorem write_colon_sep_call {lc : Locals} {m m0 : Mem} {b nn ind d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i32 ind))
    (hs : BufState m0 m b nn S text) (hind : ind < 2147483648)
    (hn : text.length + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 288 [a0, a1]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (colonSepBytes ind) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1]
      [.ptr b 0, .int IntTy.i32 ind] := EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hfid : Gen.prog 288 = some Gen.tg3json__write_colon_sep := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_colon_sep_body
    (lc := frameLocals [0, 1] [.ptr b 0, .int IntTy.i32 ind]) hf (by rfl) (by rfl) hs hind hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩


/-! ### 271 `tg3json__indent` -/

theorem evalBin_lt_i32_small_ser (a c : Nat) (ha : a < 2147483648)
    (hc : c < 2147483648) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c) =
      .ok (boolVal (a < c)) :=
  evalBin_lt_i32_small a c ha hc

theorem indent_loop_aux (k : Nat) {m0 : Mem} {b nn ind depth : Nat} {S : Nat → Prop}
    (hf : SerFrame m0 b nn S) (hind : ind < 2147483648)
    (hdepth : depth < 2147483648) (hprod : ind * depth < 2147483648) :
    ∀ {i : Nat} {lc : Locals} {m : Mem} {cur : Block},
      i + k = ind * depth →
      lc 0 = some (.ptr b 0) → lc 1 = some (.int IntTy.i32 ind) →
      lc 2 = some (.int IntTy.i32 depth) → lc 3 = some (.int IntTy.i32 i) →
      BufState m0 m b nn S cur →
      cur.length + (ind * depth - i) + 4 < 18446744073709551616 →
      GuardOk m0 b nn S cur (List.replicate k 32) lc m Gen.tg3json__indent_loop0 := by
  induction k with
  | zero =>
    intro i lc m cur hik h0 h1 h2 h3 hs hroom
    have hiN : i = ind * depth := by omega
    subst i
    have hmul : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .mul (some IntTy.i32) (.var 1) (.var 2))
        (.int IntTy.i32 (ind * depth)) :=
      EvE.bin (evVarAt h1) (evVarAt h2) (evalBin_mul_i32_ser ind depth hind (by omega) hprod)
    have hlt := EvE.bin (evVarAt h3) hmul
      (evalBin_lt_i32_small_ser (ind * depth) (ind * depth) hprod hprod)
    have hcond : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 3)
          (.bin .mul (some IntTy.i32) (.var 1) (.var 2)))
        (boolVal false) := by simpa using hlt
    left
    refine ⟨lc, m, ExS.loop_brk (ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk), ?_⟩
    simpa using hs
  | succ k ih =>
    intro i lc m cur hik h0 h1 h2 h3 hs hroom
    have hiN : i < ind * depth := by omega
    have hi_lt : i < 2147483648 := by omega
    have hmul : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .mul (some IntTy.i32) (.var 1) (.var 2))
        (.int IntTy.i32 (ind * depth)) :=
      EvE.bin (evVarAt h1) (evVarAt h2) (evalBin_mul_i32_ser ind depth hind (by omega) hprod)
    have hcond : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i32) (.var 3)
          (.bin .mul (some IntTy.i32) (.var 1) (.var 2)))
        (boolVal true) := by
      have h := EvE.bin (evVarAt h3) hmul
        (evalBin_lt_i32_small_ser i (ind * depth) hi_lt hprod)
      have hb : (i < ind * depth : Bool) = true := decide_eq_true hiN
      rw [hb] at h
      exact h
    have hcondT : truthy (boolVal true) = .ok true := truthy_boolVal true
    obtain ⟨r, out1, hcall, hp⟩ := putc_leaf (d := 4) hf (evVarAt h0)
      (evCastI8Const 32 (by decide)) hs (by omega) (by omega)
    rcases hp with ⟨rfl, hs1⟩ | ⟨rfl, outT1, hs1⟩
    · have hlc1_3 : (lc.upd 4 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 i) := by
        simp [Locals.upd, h3]
      have hg4 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩ :=
        (guardNotOk (m := out1) (k := 4) (n := 1) (lc := lc.upd 4 (.int IntTy.i32 1)) (by simp) (Or.inr (by rfl))).1 (by rfl)
      have hstep := stepI32Set (m := out1) (k := 3) hlc1_3 (by omega : i + 1 < 2147483648)
      have h0' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))) 0 =
          some (.ptr b 0) := by simp [Locals.upd, h0]
      have h1' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))) 1 =
          some (.int IntTy.i32 ind) := by simp [Locals.upd, h1]
      have h2' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))) 2 =
          some (.int IntTy.i32 depth) := by simp [Locals.upd, h2]
      have h3' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))) 3 =
          some (.int IntTy.i32 (i + 1)) := by simp
      have hlen1 : (cur ++ [(32 : Nat).toUInt8]).length = cur.length + 1 := by simp
      have hrep : List.replicate (k + 1) 32 = [((32 : Nat).toUInt8)] ++ List.replicate k 32 := by
        rw [List.replicate_succ]; rfl
      have hs1' : BufState m0 out1 b nn S (cur ++ [(32 : Nat).toUInt8]) := hs1
      rcases ih (i := i + 1) (lc := ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 (i + 1))))
          (m := out1) (cur := cur ++ [(32 : Nat).toUInt8])
          (by omega) h0' h1' h2' h3' hs1' (by rw [hlen1]; omega) with
        ⟨lcb, out2, hexs2, hbuf2⟩ | ⟨lcb, out2, hexs2, outText2, hbuf2⟩
      · left
        refine ⟨lcb, out2, ?_, ?_⟩
        · exact ExS.loop_next (ExS.ite (bc := true) hcond hcondT (ExS.seq hcall hg4)) (Or.inl rfl) hstep hexs2
        · rw [hrep, ← List.append_assoc]
          exact hbuf2
      · right
        refine ⟨lcb, out2, ?_, outText2, hbuf2⟩
        exact ExS.loop_next (ExS.ite (bc := true) hcond hcondT (ExS.seq hcall hg4)) (Or.inl rfl) hstep hexs2
    · right
      have hg4z : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩ :=
        (guardNotOk (m := out1) (k := 4) (n := 0) (lc := lc.upd 4 (.int IntTy.i32 0)) (by simp) (Or.inl (by rfl))).2 (by rfl)
      exact ⟨lc.upd 4 (.int IntTy.i32 0), out1,
        ExS.loop_ret (ExS.ite (bc := true) hcond hcondT (ExS.seq hcall hg4z)),
        outT1, hs1⟩

theorem indent_body {lc : Locals} {m m0 : Mem} {b nn ind depth : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i32 ind))
    (h2 : lc 2 = some (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hind : ind < 2147483648)
    (hdepth : depth < 2147483648) (hprod : ind * depth < 2147483648)
    (hn : text.length + (if ind = 0 then 0 else 1 + ind * depth) + 8 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__indent.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (indentBytes ind depth) r := by
  have hle : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
      (boolVal (ind ≤ 0)) :=
    EvE.bin (evVarAt h1) (EvE.const _) (evalBin_le_i32 ind 0 hind (by omega))
  by_cases hi : ind = 0
  · subst ind
    have hleT : truthy (boolVal (0 ≤ 0 : Bool)) = .ok true := truthy_boolVal true
    have hle' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal true) := by
      rw [show ((0 : Nat) ≤ 0 : Bool) = true from decide_eq_true (by omega)] at hle
      exact hle
    refine ⟨.int IntTy.i32 1, lc, m, ExS.seq_ret (ExS.ite (bc := true) hle' hleT (serRetI32Const 1)), ?_⟩
    exact Or.inl ⟨rfl, by simpa [indentBytes] using hs⟩
  · have hi0 : 0 < ind := by omega
    have hle' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (boolVal false) := by
      rw [show (ind ≤ 0 : Bool) = false from decide_eq_false (by omega)] at hle
      exact hle
    have hskip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hle' (truthy_boolVal false) ExS.skip
    have hnlen : text.length + (1 + ind * depth) + 8 < 18446744073709551616 := by
      simpa [hi] using hn
    obtain ⟨r1, out1, hc1, hp1⟩ := putc_leaf (d := 4) hf (evVarAt h0)
      (evCastI8Const 10 (by decide)) hs (by omega) (by omega)
    rcases hp1 with ⟨rfl, hs1⟩ | ⟨rfl, outT1, hs1⟩
    · have hg4 : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩ :=
        (guardNotOk (m := out1) (k := 4) (n := 1) (lc := lc.upd 4 (.int IntTy.i32 1)) (by simp) (Or.inr (by rfl))).1 (by rfl)
      have hset : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 1), out1, false⟩
          (.set 3 (.const (.int IntTy.i32 0))) .normal
          ⟨(lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0), out1, false⟩ :=
        ExS.set (EvE.const _)
      have h3' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0)) 3 =
          some (.int IntTy.i32 0) := by simp
      have h0' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0)) 0 =
          some (.ptr b 0) := by simp [Locals.upd, h0]
      have h1' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0)) 1 =
          some (.int IntTy.i32 ind) := by simp [Locals.upd, h1]
      have h2' : ((lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0)) 2 =
          some (.int IntTy.i32 depth) := by simp [Locals.upd, h2]
      have hs1' : BufState m0 out1 b nn S (text ++ [(10 : Nat).toUInt8]) := hs1
      have hloopG := indent_loop_aux (ind * depth)
        (i := 0) (lc := (lc.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.i32 0))
        (m := out1) (cur := text ++ [(10 : Nat).toUInt8]) hf hind hdepth hprod
        (by omega) h0' h1' h2' h3' hs1' (by simp only [List.length_append, List.length_singleton]; omega)
      have hbodySfx : indentBytes ind depth = [10] ++ List.replicate (ind * depth) 32 := by
        simp [indentBytes, hi]
      rcases hloopG with ⟨lcb, out2, hexs2, hbuf2⟩ | ⟨lcb, out2, hexs2, outT2, hbuf2⟩
      · refine ⟨.int IntTy.i32 1, lcb, out2, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact ExS.seq hskip (ExS.seq hc1 (ExS.seq hg4
            (ExS.seq (ExS.seq hset hexs2) (serRetI32Const 1))))
        · simpa [hbodySfx, List.append_assoc] using hbuf2
      · refine ⟨.int IntTy.i32 0, lcb, out2, ?_, Or.inr ⟨rfl, outT2, hbuf2⟩⟩
        exact ExS.seq hskip (ExS.seq hc1 (ExS.seq hg4 (ExS.seq_ret (ExS.seq hset hexs2))))
    · refine ⟨.int IntTy.i32 0, lc.upd 4 (.int IntTy.i32 0), out1, ?_, Or.inr ⟨rfl, outT1, hs1⟩⟩
      have hg4z : ExS Gen.prog ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 4 (.int IntTy.i32 0), out1, false⟩ :=
        (guardNotOk (m := out1) (k := 4) (n := 0) (lc := lc.upd 4 (.int IntTy.i32 0)) (by simp) (Or.inl (by rfl))).2 (by rfl)
      exact ExS.seq hskip (ExS.seq hc1 (ExS.seq_ret hg4z))

theorem indent_call {lc : Locals} {m m0 : Mem} {b nn ind depth d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 a2 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i32 ind))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hind : ind < 2147483648)
    (hdepth : depth < 2147483648) (hprod : ind * depth < 2147483648)
    (hn : text.length + (if ind = 0 then 0 else 1 + ind * depth) + 8 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 271 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (indentBytes ind depth) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.ptr b 0, .int IntTy.i32 ind, .int IntTy.i32 depth] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hfid : Gen.prog 271 = some Gen.tg3json__indent := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := indent_body
    (lc := frameLocals [0, 1, 2] [.ptr b 0, .int IntTy.i32 ind, .int IntTy.i32 depth])
    hf (by rfl) (by rfl) (by rfl) hs hind hdepth hprod hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩


/-! ### Shared helpers for `call` + guard and `ite` statements -/

theorem exsIte_true {p : Prog} {s : State} {c : Expr} {t f : Stmt} {r : Outcome} {s' : State}
    (hc : EvE p s c (boolVal true)) (ht : ExS p s t r s') : ExS p s (.ite c t f) r s' :=
  ExS.ite hc (truthy_boolVal true) ht

theorem exsIte_false {p : Prog} {s : State} {c : Expr} {t f : Stmt} {r : Outcome} {s' : State}
    (hc : EvE p s c (boolVal false)) (hf : ExS p s f r s') : ExS p s (.ite c t f) r s' :=
  ExS.ite hc (truthy_boolVal false) hf

/-- `seq call guard_d` preserves non-`d` locals; on normal exit `d` holds 1. -/
theorem callGuard_res {lc : Locals} {m m0 out : Mem} {b nn d f : Nat} {S : Nat → Prop}
    {text sfx : Block} {args : List Expr} {r : Val}
    (hcall : ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f args) .normal ⟨lc.upd d r, out, false⟩)
    (hp : LeafPost m0 out b nn S text sfx r) :
    (∃ lcb, ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some d) f args)
          (.ite (.un .lnot IntTy.i32 (.var d)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
        .normal ⟨lcb, out, false⟩ ∧
      (∀ j, j ≠ d → lcb j = lc j) ∧ lcb d = some (.int IntTy.i32 1) ∧
      BufState m0 out b nn S (text ++ sfx)) ∨
    (∃ lcb outT, ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some d) f args)
          (.ite (.un .lnot IntTy.i32 (.var d)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
        (.ret (some (.int IntTy.i32 0))) ⟨lcb, out, false⟩ ∧
      BufState m0 out b nn S outT) := by
  rcases hp with ⟨rfl, hbuf⟩ | ⟨rfl, outText, hbuf⟩
  · left
    refine ⟨lc.upd d (.int IntTy.i32 1), ExS.seq hcall ?_, ?_, by simp, hbuf⟩
    · exact (guardNotOk (m := out) (k := d) (n := 1) (lc := lc.upd d (.int IntTy.i32 1))
        (by simp) (Or.inr (by rfl))).1 (by rfl)
    · intro j hj; simp [Locals.upd, hj]
  · right
    refine ⟨lc.upd d (.int IntTy.i32 0), outText, ExS.seq hcall ?_, ?_⟩
    · exact (guardNotOk (m := out) (k := d) (n := 0) (lc := lc.upd d (.int IntTy.i32 0))
        (by simp) (Or.inl (by rfl))).2 (by rfl)
    · exact hbuf

/-! ### 283 `tg3json__write_sep_indent` -/

theorem write_sep_indent_body {lc : Locals} {m m0 : Mem} {b nn i ind depth : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (h2 : lc 2 = some (.int IntTy.i32 ind)) (h3 : lc 3 = some (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hi : i < 18446744073709551616)
    (hind : ind < 2147483648) (hdepth1 : depth + 1 < 2147483648)
    (hprod : ind * (depth + 1) < 2147483648)
    (hn : text.length + (if i = 0 then 0 else 1) +
      (if ind = 0 then 0 else 1 + ind * (depth + 1)) + 16 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_sep_indent.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (sepSuffix i ind depth) r := by
  have hcast0 := evCastU64ofI32Const 0 (by omega) (s := ⟨lc, m, false⟩)
  have hcond1 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (i > 0)) := EvE.bin (evVarAt h1) hcast0 (evalBin_gt_u64 i 0 hi (by omega))
  by_cases hi0 : i = 0
  · subst i
    have hcondF : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal false) := by
      rw [show (0 > 0 : Bool) = false from decide_eq_false (by omega)] at hcond1
      exact hcond1
    have hs1 : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.seq (.call (some 4) 257 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 44)))])
            (.ite (.un .lnot IntTy.i32 (.var 4)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)) .skip)
        .normal ⟨lc, m, false⟩ := ExS.ite (bc := false) hcondF (truthy_boolVal false) ExS.skip
    -- second ite: indent > 0
    have hcond2 : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal (ind > 0)) := EvE.bin (evVarAt h2) (EvE.const _) (evalBin_gt_i32_ser ind 0 hind (by omega))
    by_cases hind0 : ind = 0
    · subst ind
      have hcond2F : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))) (boolVal false) := by
        rw [show (0 > 0 : Bool) = false from decide_eq_false (by omega)] at hcond2
        exact hcond2
      refine ⟨.int IntTy.i32 1, lc, m, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · exact ExS.seq hs1 (ExS.seq (ExS.ite (bc := false) hcond2F (truthy_boolVal false) ExS.skip) (serRetI32Const 1))
      · simpa [sepSuffix] using hs
    · have hiPos : ind > 0 := by omega
      have hcond2T : truthy (boolVal (ind > 0)) = .ok true := by
        rw [show (ind > 0 : Bool) = true from decide_eq_true hiPos]
        exact truthy_boolVal true
      have hadd : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
          (.int IntTy.i32 (depth + 1)) :=
        EvE.bin (evVarAt h3) (EvE.const _) (evalBin_add_i32_ser depth 1 hdepth1)
      obtain ⟨r, out, hcall, hp⟩ := indent_call (d := 4) hf (evVarAt h0) (evVarAt h2) hadd hs
        hind hdepth1 hprod (by omega)
      rcases callGuard_res hcall hp with ⟨lcb1, hexs1, hpres1, hd1, hbuf1⟩ | ⟨lcb1, outT1, hexs1, hbuf1⟩
      · refine ⟨.int IntTy.i32 1, lcb1, out, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact ExS.seq hs1 (ExS.seq (ExS.ite (bc := true) hcond2 hcond2T hexs1) (serRetI32Const 1))
        · simpa [sepSuffix, hind0, indentBytes] using hbuf1
      · exact ⟨.int IntTy.i32 0, lcb1, out,
          ExS.seq hs1 (ExS.seq_ret (ExS.ite (bc := true) hcond2 hcond2T hexs1)),
          Or.inr ⟨rfl, outT1, hbuf1⟩⟩
  · -- i ≠ 0
    have hiPos : i > 0 := by omega
    have hcond1T : truthy (boolVal (i > 0)) = .ok true := by
      rw [show (i > 0 : Bool) = true from decide_eq_true hiPos]
      exact truthy_boolVal true
    obtain ⟨r, outC, hcallC, hpC⟩ := putc_leaf (d := 4) hf (evVarAt h0)
      (evCastI8Const 44 (by decide)) hs (by omega) (by omega)
    rcases callGuard_res hcallC hpC with ⟨lcb1, hexs1, hpres1, hd1, hbuf1⟩ | ⟨lcb1, outT1, hexs1, hbuf1⟩
    · have h0' : lcb1 0 = some (.ptr b 0) := by rw [hpres1 0 (by omega)]; exact h0
      have h2' : lcb1 2 = some (.int IntTy.i32 ind) := by rw [hpres1 2 (by omega)]; exact h2
      have h3' : lcb1 3 = some (.int IntTy.i32 depth) := by rw [hpres1 3 (by omega)]; exact h3
      have hcur1 : BufState m0 outC b nn S (text ++ [(44 : Nat).toUInt8]) := hbuf1
      -- now second ite on lcb1, outC
      have hcond2 : EvE Gen.prog ⟨lcb1, outC, false⟩
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (boolVal (ind > 0)) := EvE.bin (evVarAt h2') (EvE.const _) (evalBin_gt_i32_ser ind 0 hind (by omega))
      by_cases hind0 : ind = 0
      · subst ind
        have hcond2F : EvE Gen.prog ⟨lcb1, outC, false⟩
            (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))) (boolVal false) := by
          rw [show (0 > 0 : Bool) = false from decide_eq_false (by omega)] at hcond2
          exact hcond2
        refine ⟨.int IntTy.i32 1, lcb1, outC, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact ExS.seq (ExS.ite (bc := true) hcond1 hcond1T hexs1)
            (ExS.seq (ExS.ite (bc := false) hcond2F (truthy_boolVal false) ExS.skip) (serRetI32Const 1))
        · simpa [sepSuffix, hi0] using hcur1
      · have hindP : ind > 0 := by omega
        have hcond2T : truthy (boolVal (ind > 0)) = .ok true := by
          rw [show (ind > 0 : Bool) = true from decide_eq_true hindP]
          exact truthy_boolVal true
        have hadd : EvE Gen.prog ⟨lcb1, outC, false⟩
            (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1)))
            (.int IntTy.i32 (depth + 1)) :=
          EvE.bin (evVarAt h3') (EvE.const _) (evalBin_add_i32_ser depth 1 hdepth1)
        have hlen1 : (text ++ [(44 : Nat).toUInt8]).length = text.length + 1 := by simp
        obtain ⟨r2, out2, hcall2, hp2⟩ := indent_call (d := 4) hf (evVarAt h0') (evVarAt h2') hadd hcur1
          hind hdepth1 hprod (by rw [hlen1]; omega)
        rcases callGuard_res hcall2 hp2 with ⟨lcb2, hexs2, hpres2, hd2, hbuf2⟩ | ⟨lcb2, outT2, hexs2, hbuf2⟩
        · refine ⟨.int IntTy.i32 1, lcb2, out2, ?_, Or.inl ⟨rfl, ?_⟩⟩
          · exact ExS.seq (ExS.ite (bc := true) hcond1 hcond1T hexs1)
              (ExS.seq (ExS.ite (bc := true) hcond2 hcond2T hexs2) (serRetI32Const 1))
          · simpa [sepSuffix, hi0, hind0, indentBytes, List.append_assoc] using hbuf2
        · exact ⟨.int IntTy.i32 0, lcb2, out2,
            ExS.seq (ExS.ite (bc := true) hcond1 hcond1T hexs1)
              (ExS.seq_ret (ExS.ite (bc := true) hcond2 hcond2T hexs2)),
            Or.inr ⟨rfl, outT2, hbuf2⟩⟩
    · exact ⟨.int IntTy.i32 0, lcb1, outC, ExS.seq_ret (ExS.ite (bc := true) hcond1 hcond1T hexs1),
        Or.inr ⟨rfl, outT1, hbuf1⟩⟩


theorem close_container_body {lc : Locals} {m m0 : Mem} {b nn ch ind count depth : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i8 ch))
    (h2 : lc 2 = some (.int IntTy.i32 ind)) (h3 : lc 3 = some (.int IntTy.u64 count))
    (h4 : lc 4 = some (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hch : ch < 256)
    (hcount : count < 18446744073709551616)
    (hind : ind < 2147483648) (hdepth : depth < 2147483648)
    (hprod : ind * depth < 2147483648)
    (hn : text.length + (if ind > 0 ∧ count > 0 then 1 + ind * depth else 0) + 8 <
      18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__close_container.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (closeInner ind count depth ++ [ch.toUInt8]) r := by
  have g1 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))) (boolVal (ind > 0)) :=
    EvE.bin (evVarAt h2) (EvE.const _) (evalBin_gt_i32_ser ind 0 hind (by omega))
  have g2 : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (count > 0)) :=
    EvE.bin (evVarAt h3) (evCastU64ofI32Const 0 (by omega))
      (evalBin_gt_u64 count 0 hcount (by omega))
  by_cases hcase : ind > 0 ∧ count > 0
  · obtain ⟨hiP, hcP⟩ := hcase
    simp only [hiP, hcP, true_and, and_true, if_true] at hn
    have hi0 : ¬ ind = 0 := by omega
    have b1 : (ind > 0 : Bool) = true := decide_eq_true hiP
    have b2 : (count > 0 : Bool) = true := decide_eq_true hcP
    rw [b1] at g1
    rw [b2] at g2
    have hl : EvE Gen.prog ⟨lc, m, false⟩
        (.land (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
        (boolVal true) :=
      EvE.land_true g1 (truthy_boolVal true) g2 (truthy_boolVal true)
    have hcondT : truthy (boolVal true) = .ok true := truthy_boolVal true
    obtain ⟨r, out1, hcall1, hp1⟩ := indent_call (d := 5) hf (evVarAt h0) (evVarAt h2) (evVarAt h4)
      hs hind hdepth hprod (by rw [if_neg hi0]; omega)
    rcases callGuard_res hcall1 hp1 with ⟨lcb1, hexs1, hpres1, hd1, hbuf1⟩ | ⟨lcb1, outT1, hexs1, hbuf1⟩
    · have h1' : lcb1 1 = some (.int IntTy.i8 ch) := by rw [hpres1 1 (by omega)]; exact h1
      have h0' : lcb1 0 = some (.ptr b 0) := by rw [hpres1 0 (by omega)]; exact h0
      have hcur1 : BufState m0 out1 b nn S (text ++ indentBytes ind depth) := hbuf1
      have hite1 : ExS Gen.prog ⟨lc, m, false⟩
          (.ite (.land (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
              (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
            (.seq (.call (some 5) 271 [(.var 0), (.var 2), (.var 4)])
              (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)) .skip)
          .normal ⟨lcb1, out1, false⟩ := ExS.ite (bc := true) hl hcondT hexs1
      obtain ⟨r2, out2, hcall2, hp2⟩ := putc_leaf (d := 5) hf (evVarAt h0') (evVarAt h1')
        hcur1 hch (by
          have hibLen : (indentBytes ind depth).length = 1 + ind * depth := by
            simp [indentBytes, hi0, Nat.add_comm]
          simp only [List.length_append]
          rw [hibLen]
          omega)
      refine ⟨r2, lcb1.upd 5 r2, out2, ExS.seq hite1 (ExS.seq hcall2 (serRetVar (by simp))), ?_⟩
      rcases hp2 with ⟨hr2, hs2⟩ | ⟨hr2, outT2, hs2⟩
      · subst r2
        left
        refine ⟨rfl, ?_⟩
        have hclose : closeInner ind count depth = indentBytes ind depth := by
          simp [closeInner, indentBytes, hiP, hcP, hi0, Nat.add_comm]
        rw [hclose]
        simpa [List.append_assoc] using hs2
      · subst r2
        right
        exact ⟨rfl, outT2, hs2⟩
    · exact ⟨.int IntTy.i32 0, lcb1, out1,
        ExS.seq_ret (ExS.ite (bc := true) hl hcondT hexs1), Or.inr ⟨rfl, outT1, hbuf1⟩⟩
  · rw [if_neg hcase] at hn
    have hlF : EvE Gen.prog ⟨lc, m, false⟩
        (.land (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
        (boolVal false) := by
      by_cases hiP : ind > 0
      · have b1 : (ind > 0 : Bool) = true := decide_eq_true hiP
        have b2 : (count > 0 : Bool) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [b1] at g1
        rw [b2] at g2
        exact EvE.land_true (bb := false) g1 (truthy_boolVal true) g2 (truthy_boolVal false)
      · have b1 : (ind > 0 : Bool) = false := decide_eq_false hiP
        rw [b1] at g1
        exact EvE.land_false g1 (truthy_boolVal false)
    have hskip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite (.land (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .gt (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
          (.seq (.call (some 5) 271 [(.var 0), (.var 2), (.var 4)])
            (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)) .skip)
        .normal ⟨lc, m, false⟩ := ExS.ite (bc := false) hlF (truthy_boolVal false) ExS.skip
    obtain ⟨r2, out2, hcall2, hp2⟩ := putc_leaf (d := 5) hf (evVarAt h0) (evVarAt h1)
      hs hch (by omega)
    refine ⟨r2, lc.upd 5 r2, out2, ExS.seq hskip (ExS.seq hcall2 (serRetVar (by simp))), ?_⟩
    rcases hp2 with ⟨hr2, hs2⟩ | ⟨hr2, outT2, hs2⟩
    · subst r2
      left
      refine ⟨rfl, ?_⟩
      have hclose : closeInner ind count depth = [] := by simp [closeInner, hcase]
      rw [hclose]
      simpa using hs2
    · subst r2
      right
      exact ⟨rfl, outT2, hs2⟩

theorem close_container_call {lc : Locals} {m m0 : Mem} {b nn ch ind count depth d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 a2 a3 a4 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i8 ch))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 ind))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.int IntTy.u64 count))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hch : ch < 256)
    (hcount : count < 18446744073709551616)
    (hind : ind < 2147483648) (hdepth : depth < 2147483648)
    (hprod : ind * depth < 2147483648)
    (hn : text.length + (if ind > 0 ∧ count > 0 then 1 + ind * depth else 0) + 8 <
      18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 284 [a0, a1, a2, a3, a4]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text (closeInner ind count depth ++ [ch.toUInt8]) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3, a4]
      [.ptr b 0, .int IntTy.i8 ch, .int IntTy.i32 ind, .int IntTy.u64 count, .int IntTy.i32 depth] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hfid : Gen.prog 284 = some Gen.tg3json__close_container := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := close_container_body
    (lc := frameLocals [0, 1, 2, 3, 4]
      [.ptr b 0, .int IntTy.i8 ch, .int IntTy.i32 ind, .int IntTy.u64 count, .int IntTy.i32 depth])
    hf (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hs hch hcount hind hdepth hprod hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

-- Appending literals for later functions does not affect these offsets.
private theorem literalRoom : 4096 ≤ Gen.literals.length := by decide

theorem litAppend_leaf {lc : Locals} {m m0 : Mem} {b nn off n d : Nat} {S : Nat → Prop}
    {text xs : Block} (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (hs : BufState m0 m b nn S text)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn31 : n < 2147483648) (hnz : n ≠ 0) (hsize : off + n ≤ Gen.literals.length)
    (hxs : (Gen.literals.drop off).take n = xs)
    (hn : text.length + n + 1 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.call (some d) 256 [(.var 0), (.const (.ptr 4096 off)), (.cast IntTy.u64 (.const (.int IntTy.i32 n)))])
        .normal ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text xs r :=
  append_leaf hf (evVarAt h0) (EvE.const _) (evCastU64ofI32Const n hn31) hs hlitS hnz hlit hsize hxs hn

/-! ### 287 `tg3json__write_lit_token` -/

theorem write_lit_token_body {lc : Locals} {m m0 : Mem} {b nn ty bv : Nat}
    {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i32 ty))
    (h2 : lc 2 = some (.int IntTy.i32 bv))
    (hs : BufState m0 m b nn S text) (hty : ty < 2147483648)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + 16 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_lit_token.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (litTokenBytes ty bv) r := by
  have hcond : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1)))
      (boolVal (decide (ty = 1))) :=
    EvE.bin (evVarAt h1) (EvE.const _) (evalBin_eq_i32_small_ser ty 1 hty (by omega))
  by_cases hty1 : ty = 1
  · subst ty
    have hcT : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .eq (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1))) (boolVal true) := by
      rw [show (decide ((1 : Nat) = 1)) = true from by decide] at hcond
      exact hcond
    by_cases hbv : bv = 0
    · subst bv
      have hbE : EvE Gen.prog ⟨lc, m, false⟩ (.var 2) (.int IntTy.i32 0) := evVarAt h2
      have htF : truthy (.int IntTy.i32 0) = .ok false := by simp [truthy]
      obtain ⟨r, out, hcall, hp⟩ := litAppend_leaf (d := 3) (off := 3869) (n := 5)
        hf h0 hs hlit hlitS (by decide) (by decide) (Nat.le_trans (by decide) literalRoom) rfl (by omega)
      refine ⟨r, lc.upd 3 r, out, ExS.seq (exsIte_true hcT ?_) (serRetVar (by simp)), ?_⟩
      · exact ExS.ite (bc := false) hbE htF hcall
      · have heq : litTokenBytes 1 0 = ([102, 97, 108, 115, 101] : Block) := by decide
        rw [heq]
        exact hp
    · have hbE : EvE Gen.prog ⟨lc, m, false⟩ (.var 2) (.int IntTy.i32 bv) := evVarAt h2
      have htT : truthy (.int IntTy.i32 bv) = .ok true := by
        have h := truthy_i32_ser bv
        rw [show decide (bv ≠ 0) = true from decide_eq_true hbv] at h
        exact h
      obtain ⟨r, out, hcall, hp⟩ := litAppend_leaf (d := 3) (off := 3864) (n := 4)
        hf h0 hs hlit hlitS (by decide) (by decide) (Nat.le_trans (by decide) literalRoom) rfl (by omega)
      refine ⟨r, lc.upd 3 r, out, ExS.seq (exsIte_true hcT ?_) (serRetVar (by simp)), ?_⟩
      · exact ExS.ite (bc := true) hbE htT hcall
      · have heq : litTokenBytes 1 bv = ([116, 114, 117, 101] : Block) := by simp [litTokenBytes, hbv]
        rw [heq]
        exact hp
  · have hcF : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .eq (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 1))) (boolVal false) := by
      rw [show decide (ty = 1) = false from decide_eq_false hty1] at hcond
      exact hcond
    obtain ⟨r, out, hcall, hp⟩ := litAppend_leaf (d := 3) (off := 3859) (n := 4)
      hf h0 hs hlit hlitS (by decide) (by decide) (Nat.le_trans (by decide) literalRoom) rfl (by omega)
    refine ⟨r, lc.upd 3 r, out, ExS.seq (exsIte_false hcF hcall) (serRetVar (by simp)), ?_⟩
    have heq : litTokenBytes ty bv = ([110, 117, 108, 108] : Block) := by simp [litTokenBytes, hty1]
    rw [heq]
    exact hp

theorem write_lit_token_call {lc : Locals} {m m0 : Mem} {b nn ty bv d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 a2 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i32 ty))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 bv))
    (hs : BufState m0 m b nn S text) (hty : ty < 2147483648)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + 16 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 287 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (litTokenBytes ty bv) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.ptr b 0, .int IntTy.i32 ty, .int IntTy.i32 bv] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hfid : Gen.prog 287 = some Gen.tg3json__write_lit_token := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_lit_token_body
    (lc := frameLocals [0, 1, 2] [.ptr b 0, .int IntTy.i32 ty, .int IntTy.i32 bv])
    hf (by rfl) (by rfl) (by rfl) hs hty hlit hlitS hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

/-! ### 286 `tg3json__write_int_token` -/

theorem write_int_token_body {lc : Locals} {m m0 : Mem} {b nn u : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.int IntTy.i64 u))
    (h2 : lc 2 = some (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hu : u < 18446744073709551616)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hn : text.length + 32 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_int_token.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (itoaBytes u) r := by
  obtain ⟨hb1, hb2⟩ := itoaBytes_len_bounds u hu
  have hsp_len : 0 + (itoaBytes u ++ [(0 : UInt8)]).length ≤ nblk.length := by
    simp only [List.length_append, List.length_singleton, Nat.zero_add]
    omega
  obtain ⟨m1, hexs1, hm1⟩ := itoa_call_dst (d := 3) (ob := nn) (oo := 0) (blk := nblk)
    (evVarAt h1) (evVarAt h2) hu (by omega) hnb
  subst m1
  have hbs1 : BufState m0 (m.upd nn (splice nblk 0 (itoaBytes u ++ [(0 : UInt8)]))) b nn S text :=
    hs.upd_nn hf hnb (splice_length nblk 0 _ hsp_len)
  have h0' : (lc.upd 3 (.int IntTy.u64 (itoaBytes u).length)) 0 = some (.ptr b 0) := by simp [Locals.upd, h0]
  have h2' : (lc.upd 3 (.int IntTy.u64 (itoaBytes u).length)) 2 = some (.ptr nn 0) := by simp [Locals.upd, h2]
  have h3' : (lc.upd 3 (.int IntTy.u64 (itoaBytes u).length)) 3 = some (.int IntTy.u64 (itoaBytes u).length) := by simp
  have hsrcBlk : m.upd nn (splice nblk 0 (itoaBytes u ++ [(0 : UInt8)])) nn =
      some (splice nblk 0 (itoaBytes u ++ [(0 : UInt8)])) := by simp [Mem.upd]
  have hslen : (splice nblk 0 (itoaBytes u ++ [(0 : UInt8)])).length = 64 := by
    rw [splice_length nblk 0 _ hsp_len]; exact hn64
  have hxs : ((splice nblk 0 (itoaBytes u ++ [(0 : UInt8)])).drop 0).take (itoaBytes u).length =
      itoaBytes u := by
    rw [splice_drop_take_prefix nblk 0 (itoaBytes u).length _ (by simp) (by omega)]
    exact List.take_left
  obtain ⟨r, out, hcall, hp⟩ := append_leaf (d := 4) (s := nn) (off := 0) (n := (itoaBytes u).length)
    hf (evVarAt h0') (evVarAt h2') (evVarAt h3') hbs1 (Or.inr rfl)
    (by omega) hsrcBlk (by rw [hslen]; omega) hxs (by omega)
  exact ⟨r, lc.upd 3 (.int IntTy.u64 (itoaBytes u).length) |>.upd 4 r, out,
    ExS.seq hexs1 (ExS.seq hcall (serRetVar (by simp))), hp⟩

theorem write_int_token_call {lc : Locals} {m m0 : Mem} {b nn u d : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block} {a0 a1 a2 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.i64 u))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hu : u < 18446744073709551616)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hn : text.length + 32 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 286 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (itoaBytes u) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.ptr b 0, .int IntTy.i64 u, .ptr nn 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hfid : Gen.prog 286 = some Gen.tg3json__write_int_token := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_int_token_body
    (lc := frameLocals [0, 1, 2] [.ptr b 0, .int IntTy.i64 u, .ptr nn 0])
    hf (by rfl) (by rfl) (by rfl) hs hu hnb hn64 hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩


/-! ### 285 `tg3json__write_real_token` -/

theorem write_real_token_body {lc : Locals} {m m0 : Mem} {b nn k : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr nn 0))
    (hs : BufState m0 m b nn S text)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hstr : strlenAt m (.ptr nn 0) = .ok (.int IntTy.u64 k))
    (hkpos : 0 < k) (hklen : k ≤ nblk.length)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + k + 16 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_real_token.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (realTokSuffix nblk 0 k) r := by
  obtain ⟨vret, hCall280, hvret⟩ :=
    real_token_is_nonfinite_call_dst (d := 2) (a := .var 1) (evVarAt h1) hnb (by rw [hn64]; omega)
  let bnf := realTokenNonfiniteByte vret
  let lc2 := lc.upd 2 (boolVal bnf)
  have hbnfEq : bnf = realTokenNonfiniteByte
      (realTokenByte (byteAtNat nblk 0) (byteAtNat nblk (0 + 1))) := by
    simp only [bnf, hvret]
    rw [← byteAtNat_eq nblk 0 (by omega), ← byteAtNat_eq nblk (0 + 1) (by omega)]
  have hcondE : EvE Gen.prog ⟨lc2, m, false⟩ (.var 2) (boolVal bnf) :=
    evVarAt (by simp [lc2])
  have hk0 : lc2 0 = some (.ptr b 0) := by simp [lc2, h0]
  have hk1 : lc2 1 = some (.ptr nn 0) := by simp [lc2, h1]
  by_cases hbn : bnf = true
  · have hbnfF : bnf = true := hbn
    rw [hbn] at hcondE
    have hcondT : truthy (boolVal true) = .ok true := truthy_boolVal true
    obtain ⟨rA, outA, hAppN, hpA⟩ := litAppend_leaf (d := 3) (off := 3859) (n := 4)
      hf hk0 hs hlit hlitS (by decide) (by decide)
      (Nat.le_trans (by decide) literalRoom) rfl (by omega)
    have hThen : ExS Gen.prog ⟨lc2, m, false⟩
        (.seq (.call (some 3) 256 [(.var 0), (.const (.ptr 4096 3859)),
          (.cast IntTy.u64 (.const (.int IntTy.i32 4)))]) (.ret (some (.var 3))))
        (.ret (some rA)) ⟨lc2.upd 3 rA, outA, false⟩ :=
      ExS.seq hAppN (serRetVar (by simp))
    have hIf : ExS Gen.prog ⟨lc2, m, false⟩
        (.ite (.var 2)
          (.seq (.call (some 3) 256 [(.var 0), (.const (.ptr 4096 3859)),
            (.cast IntTy.u64 (.const (.int IntTy.i32 4)))]) (.ret (some (.var 3))))
          .skip)
        (.ret (some rA)) ⟨lc2.upd 3 rA, outA, false⟩ :=
      ExS.ite (bc := true) hcondE hcondT hThen
    refine ⟨rA, lc2.upd 3 rA, outA, ExS.seq hCall280 (ExS.seq_ret hIf), ?_⟩
    have hsuf : realTokSuffix nblk 0 k = [110, 117, 108, 108] := by
      simp [realTokSuffix, ← hbnfEq, hbnfF]
    rw [hsuf]
    exact hpA
  · have hbnfF : bnf = false := Bool.eq_false_iff.mpr hbn
    rw [hbnfF] at hcondE
    have hcondFv : truthy (boolVal false) = .ok false := truthy_boolVal false
    have hSkip : ExS Gen.prog ⟨lc2, m, false⟩
        (.ite (.var 2)
          (.seq (.call (some 3) 256 [(.var 0), (.const (.ptr 4096 3859)),
            (.cast IntTy.u64 (.const (.int IntTy.i32 4)))]) (.ret (some (.var 3))))
          .skip)
        .normal ⟨lc2, m, false⟩ := ExS.ite (bc := false) hcondE hcondFv ExS.skip
    have hstrEv : EvE Gen.prog ⟨lc2, m, false⟩ (.strlen (.var 1)) (.int IntTy.u64 k) :=
      EvE.strlen (evVarAt hk1) (by simpa using hstr)
    obtain ⟨rA, outA, hAppR, hpA⟩ := append_leaf (d := 3) (s := nn) (off := 0) (n := k)
      hf (evVarAt hk0) (evVarAt hk1) hstrEv hs (Or.inr rfl) (by omega) hnb (by omega) rfl (by omega)
    have hElse : ExS Gen.prog ⟨lc2, m, false⟩
        (.seq (.call (some 3) 256 [(.var 0), (.var 1), (.strlen (.var 1))])
          (.ret (some (.var 3))))
        (.ret (some rA)) ⟨lc2.upd 3 rA, outA, false⟩ :=
      ExS.seq hAppR (serRetVar (by simp))
    refine ⟨rA, lc2.upd 3 rA, outA, ExS.seq hCall280 (ExS.seq hSkip hElse), ?_⟩
    have hsuf : realTokSuffix nblk 0 k = (nblk.drop 0).take k := by
      simp [realTokSuffix, ← hbnfEq, hbnfF]
    rw [hsuf]
    exact hpA

theorem write_real_token_call {lc : Locals} {m m0 : Mem} {b nn k d : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block} {a0 a1 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr nn 0))
    (hs : BufState m0 m b nn S text)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hstr : strlenAt m (.ptr nn 0) = .ok (.int IntTy.u64 k))
    (hkpos : 0 < k) (hklen : k ≤ nblk.length)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + k + 16 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 285 [a0, a1]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (realTokSuffix nblk 0 k) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.ptr b 0, .ptr nn 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hfid : Gen.prog 285 = some Gen.tg3json__write_real_token := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_real_token_body
    (lc := frameLocals [0, 1] [.ptr b 0, .ptr nn 0])
    hf (by rfl) (by rfl) hs hnb hn64 hstr hkpos hklen hlit hlitS hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

/-! ### 291 `tg3json__write_real_token_at` -/

theorem write_real_token_at_body {lc : Locals} {m m0 : Mem} {b nn n : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block}
    (hf : SerFrame m0 b nn S)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr nn 0))
    (h2 : lc 2 = some (.int IntTy.u64 n))
    (hs : BufState m0 m b nn S text)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hnpos : 0 < n) (hnroom : n + 1 ≤ nblk.length)
    (hno : ∀ (k : Nat) (hk : k < n), nblk[k]'(by omega) ≠ 0)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + n + 32 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_real_token_at.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (realTokSuffix (splice nblk n [0]) 0 n) r := by
  have hnlt : n < nblk.length := by omega
  have hidx : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 1) (.var 2) 1) (.ptr nn n) := by
    refine EvE.index (evVarAt h1) (evVarAt h2) ?_
    show ptrAddN m (.ptr nn 0) (n * 1) = .ok (.ptr nn n)
    simp only [ptrAddN, hnb, Nat.mul_one, Nat.zero_add, if_pos (by omega : n ≤ nblk.length)]
  have hval : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
    evCastI8Const 0 (by decide)
  have hstEq := store_i8_byte m nn n nblk hnb 0 hnlt (by decide)
  have hst : ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.i8) (.index (.var 1) (.var 2) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
      .normal ⟨lc, m.upd nn (splice nblk n [(0 : UInt8)]), false⟩ := by
    apply ExS.store hidx hval rfl
    simpa using hstEq
  let src' : Block := splice nblk n [(0 : UInt8)]
  have hsplen : src'.length = nblk.length := splice_length nblk n [0] (by simp only [List.length_append, List.length_singleton]; omega)
  have hbs1 : BufState m0 (m.upd nn src') b nn S text :=
    hs.upd_nn hf hnb hsplen
  have hn641 : src'.length = 64 := by rw [hsplen]; exact hn64
  have hsrc'm : (m.upd nn src') nn = some src' := by simp [Mem.upd]
  have hroom' : (0 : Nat) + n < src'.length := by omega
  have hnul' : src'[0 + n]'(by omega) = 0 := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem]
    rw [show 0 + n = n from Nat.zero_add n]
    simp [src', splice_getElem? nblk n [(0 : UInt8)] (by simp only [List.length_append, List.length_singleton]; omega) n]
  have hno' : ∀ (j : Nat) (hj : j < n), src'[0 + j]'(by omega) ≠ 0 := by
    intro j hj
    have hjlt : j < nblk.length := by omega
    have hget : src'[0 + j]'(by omega) = nblk[j]'hjlt := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
      rw [show 0 + j = j from Nat.zero_add j]
      rw [splice_getElem? nblk n [(0 : UInt8)] (by simp only [List.length_append, List.length_singleton]; omega) j]
      simp [show j < n from hj]
    rw [hget]
    exact hno j hj
  have hstr' := strlenAt_of_bytes (m := m.upd nn src') (sb := nn) (so := 0) (n := n)
    (src := src') hsrc'm hroom' hnul' hno'
  have hsfxEq : realTokSuffix src' 0 n =
      realTokSuffix (splice nblk n [(0 : UInt8)]) 0 n := rfl
  have hl0 : lc 0 = some (.ptr b 0) := h0
  have hl1 : lc 1 = some (.ptr nn 0) := h1
  have hnnB : nn ≠ b := hf.nn_ne_b
  have h4ne : (4096 : Nat) ≠ nn := by
    intro heq
    rw [← heq] at hnb
    have hbl : nblk = Gen.literals := Option.some.inj (hnb.symm.trans hlit)
    have hlen := congrArg List.length hbl
    rw [hn64] at hlen
    have := literalRoom
    omega
  have hlit1 : (m.upd nn src') 4096 = some Gen.literals := by
    rw [Mem.upd_ne _ _ h4ne]
    exact hlit
  obtain ⟨r, out, hcall, hp⟩ := write_real_token_call (d := 3) (a0 := .var 0) (a1 := .var 1)
    hf (evVarAt h0) (evVarAt h1) hbs1 hsrc'm hn641 hstr' (by omega) (by omega) hlit1 hlitS (by omega)
  refine ⟨r, lc.upd 3 r, out, ?_, ?_⟩
  · exact ExS.seq hst (ExS.seq hcall (serRetVar (by simp)))
  · exact hp

theorem write_real_token_at_call {lc : Locals} {m m0 : Mem} {b nn n d : Nat}
    {S : Nat → Prop} {text : Block} {nblk : Block} {a0 a1 a2 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr nn 0))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 n))
    (hs : BufState m0 m b nn S text)
    (hnb : m nn = some nblk) (hn64 : nblk.length = 64)
    (hnpos : 0 < n) (hnroom : n + 1 ≤ nblk.length)
    (hno : ∀ (k : Nat) (hk : k < n), nblk[k]'(by omega) ≠ 0)
    (hlit : m 4096 = some Gen.literals) (hlitS : S 4096 ∨ 4096 = nn)
    (hn : text.length + n + 32 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 291 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text (realTokSuffix (splice nblk n [(0 : UInt8)]) 0 n) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.ptr b 0, .ptr nn 0, .int IntTy.u64 n] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hfid : Gen.prog 291 = some Gen.tg3json__write_real_token_at := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_real_token_at_body
    (lc := frameLocals [0, 1, 2] [.ptr b 0, .ptr nn 0, .int IntTy.u64 n])
    hf (by rfl) (by rfl) (by rfl) hs hnb hn64 hnpos hnroom hno hlit hlitS hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

/-! ### 281 `tg3json__stringify_quoted` -/

theorem stringify_quoted_loop_aux (k : Nat) {m0 : Mem} {b nn sb so len : Nat}
    {S : Nat → Prop} {sblk text : Block}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (hlen : len < 18446744073709551616) (hso : so + len ≤ sblk.length)
    (hroomTot : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 16 <
      18446744073709551616) :
    ∀ {i : Nat} {lc : Locals} {m : Mem},
      i + k = len →
      lc 0 = some (.ptr b 0) → (i < len → lc 1 = some (.ptr sb so)) →
      lc 2 = some (.int IntTy.u64 len) → lc 3 = some (.ptr nn 0) →
      lc 4 = some (.int IntTy.u64 i) →
      BufState m0 m b nn S (text ++ [34] ++ quoteBytes ((sblk.drop so).take i)) →
      (∃ (lcb : Locals) (out : Mem),
          ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0 .normal
            ⟨lcb, out, false⟩ ∧
          BufState m0 out b nn S (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)) ∧
          lcb 0 = some (.ptr b 0)) ∨
      (∃ (lcb : Locals) (out : Mem),
          ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0
            (.ret (some (.int IntTy.i32 0))) ⟨lcb, out, false⟩ ∧
          ∃ outText, BufState m0 out b nn S outText) := by
  induction k with
  | zero =>
    intro i lc m hik h0 h1 h2 h3 h4 hs
    have hiN : i = len := by omega
    subst i
    left
    refine ⟨lc, m, ?_, hs, h0⟩
    have hltF : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var 4) (.var 2)) (boolVal false) := by
      have h := EvE.bin (s := ⟨lc, m, false⟩) (evVarAt h4) (evVarAt h2)
        (evalBin_lt_u64 len len (by omega) hlen)
      have hb : (len < len : Bool) = false := decide_eq_false (by omega)
      rw [hb] at h
      exact h
    exact ExS.loop_brk (ExS.ite (bc := false) hltF (truthy_boolVal false) ExS.brk)
  | succ k ih =>
    intro i lc m hik h0 h1 h2 h3 h4 hs
    have hiN : i < len := by omega
    have hltEv : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var 4) (.var 2)) (boolVal true) := by
      have h := EvE.bin (s := ⟨lc, m, false⟩) (evVarAt h4) (evVarAt h2)
        (evalBin_lt_u64 i len (by omega) hlen)
      rw [show (i < len : Bool) = true from decide_eq_true hiN] at h
      exact h
    have hcondT : truthy (boolVal true) = .ok true := truthy_boolVal true
    have hiDrop : i < (sblk.drop so).length := by
      simp only [List.length_drop]
      omega
    have hms : m sb = some sblk := (hs.frame sb (hsbS (by omega))).trans hms0
    have h1v : lc 1 = some (.ptr sb so) := h1 hiN
    let cv : Nat := sblk[so + i].toNat
    have hcv : cv < 256 := UInt8.toNat_lt _
    have hidx : EvE Gen.prog ⟨lc, m, false⟩ (.index (.var 1) (.var 4) 1)
        (.ptr sb (so + i)) :=
      byteIdxU64 h1v hms (by omega) (.var 4) (evVarAt h4) (by omega)
    have hload : EvE Gen.prog ⟨lc, m, false⟩
        (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1)) (.int IntTy.i8 cv) :=
      EvE.load hidx (load_i8_byte m sb sblk (so + i) sblk[so + i] hms (by omega)
        (List.getElem?_eq_getElem (by omega)))
    have hset6 : ExS Gen.prog ⟨lc, m, false⟩
        (.set 6 (.cast IntTy.u8 (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1))))
        .normal ⟨lc.upd 6 (.int IntTy.u8 cv), m, false⟩ :=
      ExS.set (EvE.cast hload (evalCast_u8_of_u64byte cv hcv))
    have lc6_3 : (lc.upd 6 (.int IntTy.u8 cv)) 3 = some (.ptr nn 0) := by simp [h3]
    have lc6_6 : (lc.upd 6 (.int IntTy.u8 cv)) 6 = some (.int IntTy.u8 cv) := by simp
    obtain ⟨nblk, hnb, hn64⟩ := hs.nn_blk
    obtain ⟨mEsc, hEscS, hmEsc⟩ := json_escape_byte_call_dst (d := 5) (c := cv)
      (a0 := .var 3) (a1 := .var 6) (evVarAt lc6_3) (evVarAt lc6_6) hcv hnb
      (by rw [hn64]; omega)
    subst mEsc
    have hlenEsc : (0 : Nat) + (escBytes cv).length ≤ nblk.length := by
      have h6 := escBytes_len_le cv hcv
      omega
    have hbsEsc : BufState m0 (m.upd nn (splice nblk 0 (escBytes cv))) b nn S
        (text ++ [34] ++ quoteBytes ((sblk.drop so).take i)) :=
      hs.upd_nn hf hnb (splice_length nblk 0 _ hlenEsc)
    let lcE : Locals := (lc.upd 6 (.int IntTy.u8 cv)).upd 5
      (.int IntTy.u64 (escBytes cv).length)
    have lcE0 : lcE 0 = some (.ptr b 0) := by simp [lcE, Locals.upd, h0]
    have lcE3 : lcE 3 = some (.ptr nn 0) := by simp [lcE, Locals.upd, h3]
    have lcE5 : lcE 5 = some (.int IntTy.u64 (escBytes cv).length) := by simp [lcE]
    have lcE6 : lcE 6 = some (.int IntTy.u8 cv) := by simp [lcE, Locals.upd, lc6_6]
    have z64 : EvE Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) (by rfl)
    have hneEv := EvE.bin (evVarAt lcE5) z64
      (evalBin_ne_u64 (escBytes cv).length 0 (escBytes_len_lt64 cv hcv) (by decide))
    have hqbStep : (text ++ [34] ++ quoteBytes ((sblk.drop so).take i)) ++ quoteByte cv =
        text ++ [34] ++ quoteBytes ((sblk.drop so).take (i + 1)) := by
      rw [quoteBytes_take_succ (sblk.drop so) i hiDrop]
      have hdropGet : (sblk.drop so)[i]'hiDrop = sblk[so + i] := by
        simp [List.getElem_drop]
      rw [hdropGet, List.append_assoc]
    have finishStep : ∀ (outB : Mem) (r7 : Val),
        ExS Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.ite (.bin .ne (some IntTy.u64) (.var 5)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.call (some 7) 256 [(.var 0), (.var 3), (.var 5)])
            (.call (some 7) 257 [(.var 0), (.cast IntTy.i8 (.var 6))]))
          .normal ⟨lcE.upd 7 r7, outB, false⟩ →
        LeafPost m0 outB b nn S (text ++ [34] ++ quoteBytes ((sblk.drop so).take i))
          (quoteByte cv) r7 →
        (∃ (lcb : Locals) (out : Mem),
            ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0 .normal
              ⟨lcb, out, false⟩ ∧
            BufState m0 out b nn S (text ++ [34] ++ quoteBytes ((sblk.drop so).take len)) ∧
            lcb 0 = some (.ptr b 0)) ∨
        (∃ (lcb : Locals) (out : Mem),
            ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted_loop0
              (.ret (some (.int IntTy.i32 0))) ⟨lcb, out, false⟩ ∧
            ∃ outText, BufState m0 out b nn S outText) := by
      intro outB r7 hIteB hpB
      rcases hpB with ⟨hr, hsB⟩ | ⟨hr, outT, hsB⟩
      · subst r7
        have hg7 : ExS Gen.prog ⟨lcE.upd 7 (.int IntTy.i32 1), outB, false⟩
            (.ite (.un .lnot IntTy.i32 (.var 7))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .normal ⟨lcE.upd 7 (.int IntTy.i32 1), outB, false⟩ :=
          (guardNotOk (m := outB) (k := 7) (n := 1) (by simp) (Or.inr (by rfl))).1 (by rfl)
        have hbodyN := ExS.seq hset6 (ExS.seq hEscS (ExS.seq hIteB hg7))
        have hstep := stepU64Set (m := outB) (lc := lcE.upd 7 (.int IntTy.i32 1)) (k := 4) (i := i)
          (by simp [lcE, Locals.upd, h4]) (by omega)
        let lcf : Locals := (lcE.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 (i + 1))
        have h0' : lcf 0 = some (.ptr b 0) := by simp [lcf, lcE, Locals.upd, h0]
        have h1' : i + 1 < len → lcf 1 = some (.ptr sb so) := by
          intro _; simp [lcf, lcE, Locals.upd, h1v]
        have h2' : lcf 2 = some (.int IntTy.u64 len) := by simp [lcf, lcE, Locals.upd, h2]
        have h3' : lcf 3 = some (.ptr nn 0) := by simp [lcf, lcE, Locals.upd, h3]
        have h4' : lcf 4 = some (.int IntTy.u64 (i + 1)) := by simp [lcf]
        have hsCur : BufState m0 outB b nn S
            (text ++ [34] ++ quoteBytes ((sblk.drop so).take (i + 1))) := by
          rw [← hqbStep]
          exact hsB
        rcases ih (i := i + 1) (lc := lcf) (m := outB) (by omega) h0' h1' h2' h3' h4' hsCur with
          ⟨lcb2, out2, hexs2, hbuf2, h02⟩ | ⟨lcb2, out2, hexs2, outT2, hbuf2⟩
        · left
          refine ⟨lcb2, out2, ?_, hbuf2, h02⟩
          exact ExS.loop_next (ExS.ite (bc := true) hltEv hcondT hbodyN) (Or.inl rfl) hstep hexs2
        · right
          exact ⟨lcb2, out2,
            ExS.loop_next (ExS.ite (bc := true) hltEv hcondT hbodyN) (Or.inl rfl) hstep hexs2,
            outT2, hbuf2⟩
      · subst r7
        have hg7z : ExS Gen.prog ⟨lcE.upd 7 (.int IntTy.i32 0), outB, false⟩
            (.ite (.un .lnot IntTy.i32 (.var 7))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨lcE.upd 7 (.int IntTy.i32 0), outB, false⟩ :=
          (guardNotOk (m := outB) (k := 7) (n := 0) (by simp) (Or.inl (by rfl))).2 (by rfl)
        right
        refine ⟨lcE.upd 7 (.int IntTy.i32 0), outB, ?_, outT, hsB⟩
        exact ExS.loop_ret (ExS.ite (bc := true) hltEv hcondT
          (ExS.seq hset6 (ExS.seq hEscS (ExS.seq hIteB hg7z))))
    by_cases hesc : escBytes cv = []
    · have hen0 : (escBytes cv).length = 0 := by simp [hesc]
      have hneEvF : EvE Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.bin .ne (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) := by
        simpa [hen0] using hneEv
      have hcastI8 : EvE Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.cast IntTy.i8 (.var 6)) (.int IntTy.i8 cv) :=
        EvE.cast (evVarAt lcE6) (evalCast_i8_of_u8byte cv hcv)
      obtain ⟨r, outB, hPutcS, hPostP⟩ := putc_leaf (d := 7) hf (evVarAt lcE0) hcastI8
        hbsEsc hcv (by
          have hle := quoteBytes_take_len_le (sblk.drop so) (show i ≤ len by omega)
          simp only [List.length_append] at hroomTot ⊢
          omega)
      have hIteB : ExS Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.ite (.bin .ne (some IntTy.u64) (.var 5)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.call (some 7) 256 [(.var 0), (.var 3), (.var 5)])
            (.call (some 7) 257 [(.var 0), (.cast IntTy.i8 (.var 6))]))
          .normal ⟨lcE.upd 7 r, outB, false⟩ :=
        ExS.ite (bc := false) hneEvF (truthy_boolVal false) hPutcS
      apply finishStep outB r hIteB
      have hqbeq : quoteByte cv = [cv.toUInt8] := by simp [quoteByte, hesc]
      rw [hqbeq]
      exact hPostP
    · have hpos : (escBytes cv).length ≠ 0 := by
        intro hz
        exact hesc (List.eq_nil_of_length_eq_zero hz)
      have hneEvT : EvE Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.bin .ne (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) := by
        simpa [hpos] using hneEv
      have hsrcBlk : (m.upd nn (splice nblk 0 (escBytes cv))) nn =
          some (splice nblk 0 (escBytes cv)) := by simp [Mem.upd]
      have hslenE : (splice nblk 0 (escBytes cv)).length = 64 :=
        (splice_length nblk 0 _ hlenEsc).trans hn64
      have hxsE : ((splice nblk 0 (escBytes cv)).drop 0).take (escBytes cv).length =
          escBytes cv := by
        rw [splice_drop_take_prefix nblk 0 (escBytes cv).length _ (by simp) hlenEsc]
        exact List.take_length
      obtain ⟨r, outB, hAppS, hPostA⟩ := append_leaf (d := 7) (s := nn) (off := 0)
        (n := (escBytes cv).length) (xs := escBytes cv)
        hf (evVarAt lcE0) (evVarAt lcE3) (evVarAt lcE5) hbsEsc (Or.inr rfl) hpos hsrcBlk
        (by rw [hslenE]; have h6 := escBytes_len_le cv hcv; omega) hxsE (by
          have hle := quoteBytes_take_len_le (sblk.drop so) (show i ≤ len by omega)
          have h6 := escBytes_len_le cv hcv
          simp only [List.length_append] at hroomTot ⊢
          omega)
      have hIteB : ExS Gen.prog ⟨lcE, m.upd nn (splice nblk 0 (escBytes cv)), false⟩
          (.ite (.bin .ne (some IntTy.u64) (.var 5)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.call (some 7) 256 [(.var 0), (.var 3), (.var 5)])
            (.call (some 7) 257 [(.var 0), (.cast IntTy.i8 (.var 6))]))
          .normal ⟨lcE.upd 7 r, outB, false⟩ :=
        ExS.ite (bc := true) hneEvT (truthy_boolVal true) hAppS
      apply finishStep outB r hIteB
      have hqbeq : quoteByte cv = escBytes cv := by simp [quoteByte, hesc]
      rw [hqbeq]
      exact hPostA

theorem stringify_quoted_body {lc : Locals} {m m0 : Mem} {b nn sb so len : Nat} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some v1)
    (hv1 : v1 = .ptr sb so ∨ (len = 0 ∧ v1 = .null))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hso : so + len ≤ sblk.length)
    (hn : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 16 <
      18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_quoted.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) r := by
  simp only [List.length_append, List.length_singleton] at hn
  obtain ⟨r0, out0, hOpenC, hpO⟩ := putc_leaf (d := 7) hf (evVarAt h0)
    (evCastI8Const 34 (by decide)) hs (by decide) (by omega)
  rcases hpO with ⟨hr0, hsO⟩ | ⟨hr0, outT0, hsO⟩
  · subst r0
    have hgO : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 7))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩ :=
      (guardNotOk (m := out0) (k := 7) (n := 1) (by simp) (Or.inr (by rfl))).1 (by rfl)
    have hset4 : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
        ⟨(lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0), out0, false⟩ := by
      apply ExS.set
      exact EvE.cast (EvE.const _) (by simp [evalCast, IntTy.u64, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt])
    have lcS0 : ((lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)) 0 = some (.ptr b 0) := by simp [h0]
    have lcS1 : 0 < len → ((lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)) 1 = some (.ptr sb so) := by
      intro hlt
      rcases hv1 with h | ⟨h0z, _⟩ <;> simp_all
    have lcS2 : ((lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)) 2 = some (.int IntTy.u64 len) := by simp [h2]
    have lcS3 : ((lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)) 3 = some (.ptr nn 0) := by simp [h3]
    have lcS4 : ((lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0)) 4 = some (.int IntTy.u64 0) := by simp
    have hsInit : BufState m0 out0 b nn S (text ++ [34] ++ quoteBytes ((sblk.drop so).take 0)) := by
      simpa [quoteBytes] using hsO
    have hopenSeq : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 7) 257 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 34)))])
          (.ite (.un .lnot IntTy.i32 (.var 7)) (.ret (some (.const (.int IntTy.i32 0)))) .skip))
        .normal ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩ := ExS.seq hOpenC hgO
    rcases stringify_quoted_loop_aux (text := text) len (i := 0)
        (lc := (lc.upd 7 (.int IntTy.i32 1)).upd 4 (.int IntTy.u64 0))
        (m := out0) hf hsbS hms0 hlen hso (by
          simp only [List.length_append, List.length_singleton]
          exact hn) (by omega) lcS0 lcS1 lcS2 lcS3 lcS4 hsInit with
      ⟨lcbL, outL, hexsL, hsL, hl0⟩ | ⟨lcbL, outL, hexsL, outTL, hsL⟩
    · have hsetLoop : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩
          (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            Gen.tg3json__stringify_quoted_loop0) .normal ⟨lcbL, outL, false⟩ :=
        ExS.seq hset4 hexsL
      obtain ⟨r2, out2, hCloseC, hpC⟩ := putc_leaf (d := 7) hf (evVarAt hl0)
        (evCastI8Const 34 (by decide)) hsL (by decide) (by
          simp only [List.length_append, List.length_singleton] at hn ⊢
          omega)
      have hbodyExs : ExS Gen.prog ⟨lc, m, false⟩
          Gen.tg3json__stringify_quoted.body (.ret (some r2))
          ⟨lcbL.upd 7 r2, out2, false⟩ := by
        exact ExS.seq hOpenC (ExS.seq hgO (ExS.seq hsetLoop
          (ExS.seq hCloseC (serRetVar (by simp)))))
      refine ⟨r2, _, out2, hbodyExs, ?_⟩
      rcases hpC with ⟨hr2, hs2⟩ | ⟨hr2, outT2, hs2⟩
      · subst r2
        left
        refine ⟨rfl, ?_⟩
        simpa [List.append_assoc] using hs2
      · subst r2
        right
        exact ⟨rfl, outT2, hs2⟩
    · refine ⟨.int IntTy.i32 0, lcbL, outL, ?_, Or.inr ⟨rfl, outTL, hsL⟩⟩
      have hseq1 : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 1), out0, false⟩
          (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            Gen.tg3json__stringify_quoted_loop0)
          (.ret (some (.int IntTy.i32 0))) _ := ExS.seq hset4 hexsL
      exact ExS.seq hOpenC (ExS.seq hgO (ExS.seq_ret hseq1))
  · subst r0
    have hgOz : ExS Gen.prog ⟨lc.upd 7 (.int IntTy.i32 0), out0, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 7))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 7 (.int IntTy.i32 0), out0, false⟩ :=
      (guardNotOk (m := out0) (k := 7) (n := 0) (by simp) (Or.inl (by rfl))).2 (by rfl)
    exact ⟨.int IntTy.i32 0, lc.upd 7 (.int IntTy.i32 0), out0,
      ExS.seq hOpenC (ExS.seq_ret hgOz), Or.inr ⟨rfl, outT0, hsO⟩⟩

theorem stringify_quoted_call {lc : Locals} {m m0 : Mem} {b nn sb so len d : Nat} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block} {a0 a1 a2 a3 : Expr}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 v1)
    (hv1 : v1 = .ptr sb so ∨ (len = 0 ∧ v1 = .null))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hso : so + len ≤ sblk.length)
    (hn : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 16 <
      18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 281 [a0, a1, a2, a3]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3]
      [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  have hfid : Gen.prog 281 = some Gen.tg3json__stringify_quoted := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := stringify_quoted_body
    (lc := frameLocals [0, 1, 2, 3] [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0])
    hf hsbS hms0 (by rfl) (by rfl) hv1 (by rfl) (by rfl) hs hlen hso hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

/-! ### 289 `tg3json__write_string_token` -/

theorem write_string_token_call {lc : Locals} {m m0 : Mem} {b nn sb so len d : Nat} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block} {a0 a1 a2 a3 : Expr}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 v1)
    (hv1 : v1 = .ptr sb so ∨ (len = 0 ∧ v1 = .null))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hso : so + len ≤ sblk.length)
    (hn : (text ++ [34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]).length + 16 <
      18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 289 [a0, a1, a2, a3]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) r := by
  have hfid : Gen.prog 289 = some Gen.tg3json__write_string_token := rfl
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3]
      [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  let lcF := frameLocals [0, 1, 2, 3]
    [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0]
  have e0 : EvE Gen.prog ⟨lcF, m, false⟩ (.var 0) (.ptr b 0) := evVarAt (by rfl)
  have e1 : EvE Gen.prog ⟨lcF, m, false⟩ (.var 1) v1 := evVarAt (by rfl)
  have e2 : EvE Gen.prog ⟨lcF, m, false⟩ (.var 2) (.int IntTy.u64 len) := evVarAt (by rfl)
  have e3 : EvE Gen.prog ⟨lcF, m, false⟩ (.var 3) (.ptr nn 0) := evVarAt (by rfl)
  obtain ⟨r, out1, hc1, hp1⟩ := stringify_quoted_call (lc := lcF) (d := 4) (a0 := .var 0)
    (a1 := .var 1) (a2 := .var 2) (a3 := .var 3) hf hsbS hms0 e0 e1 hv1 e2 e3 hs hlen hso hn
  have hbody289 : ExS Gen.prog ⟨lcF, m, false⟩ Gen.tg3json__write_string_token.body
      (.ret (some r)) ⟨lcF.upd 4 r, out1, false⟩ :=
    ExS.seq hc1 (serRetVar (by simp [lcF]))
  exact ⟨r, out1, ExS.call_dst hargs hfid rfl hbody289, hp1⟩

/-! ### 292 `tg3json__write_key_colon` -/

theorem write_key_colon_body {lc : Locals} {m m0 : Mem} {b nn sb so len ind : Nat} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some v1)
    (hv1 : v1 = .ptr sb so ∨ (len = 0 ∧ v1 = .null))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (h3 : lc 3 = some (.ptr nn 0))
    (h4 : lc 4 = some (.int IntTy.i32 ind))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hso : so + len ≤ sblk.length) (hind : ind < 2147483648)
    (hn : (text ++ ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) ++
      colonSepBytes ind).length + 32 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_key_colon.body
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (keyColonSuffix sblk so len ind) r := by
  have hcolonLen : (colonSepBytes ind).length ≤ 2 := by
    unfold colonSepBytes
    split <;> decide
  obtain ⟨r1, out1, hc1, hp1⟩ := write_string_token_call (d := 5) (lc := lc) (a0 := .var 0)
    (a1 := .var 1) (a2 := .var 2) (a3 := .var 3) hf hsbS hms0 (evVarAt h0) (evVarAt h1) hv1
    (evVarAt h2) (evVarAt h3) hs hlen hso (by
      simp only [List.length_append] at hn ⊢
      omega)
  rcases hp1 with ⟨hr1, hs1⟩ | ⟨hr1, outT1, hs1⟩
  · subst r1
    have hg5 : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 5))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨lc.upd 5 (.int IntTy.i32 1), out1, false⟩ :=
      (guardNotOk (m := out1) (k := 5) (n := 1) (by simp) (Or.inr (by rfl))).1 (by rfl)
    have hc0' : (lc.upd 5 (.int IntTy.i32 1)) 0 = some (.ptr b 0) := by simp [h0]
    have hc4' : (lc.upd 5 (.int IntTy.i32 1)) 4 = some (.int IntTy.i32 ind) := by simp [h4]
    obtain ⟨r2, out2, hc2, hp2⟩ := write_colon_sep_call (d := 6) (lc := lc.upd 5 (.int IntTy.i32 1))
      (a0 := .var 0) (a1 := .var 4) hf (evVarAt hc0') (evVarAt hc4') hs1 hind (by
        simp only [List.length_append] at hn ⊢
        omega)
    have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__write_key_colon.body
        (.ret (some r2)) _ :=
      ExS.seq hc1 (ExS.seq hg5 (ExS.seq hc2 (serRetVar (by simp))))
    refine ⟨r2, _, out2, hbody, ?_⟩
    rcases hp2 with ⟨hr2, hs2⟩ | ⟨hr2, outT2, hs2⟩
    · subst r2
      left
      refine ⟨rfl, ?_⟩
      simpa [keyColonSuffix, List.append_assoc] using hs2
    · subst r2
      right
      exact ⟨rfl, outT2, hs2⟩
  · subst r1
    have hg5z : ExS Gen.prog ⟨lc.upd 5 (.int IntTy.i32 0), out1, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 5))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 5 (.int IntTy.i32 0), out1, false⟩ :=
      (guardNotOk (m := out1) (k := 5) (n := 0) (by simp) (Or.inl (by rfl))).2 (by rfl)
    exact ⟨.int IntTy.i32 0, lc.upd 5 (.int IntTy.i32 0), out1,
      ExS.seq hc1 (ExS.seq_ret hg5z), Or.inr ⟨rfl, outT1, hs1⟩⟩

theorem write_key_colon_call {lc : Locals} {m m0 : Mem} {b nn sb so len ind d : Nat} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block} {a0 a1 a2 a3 a4 : Expr}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 v1)
    (hv1 : v1 = .ptr sb so ∨ (len = 0 ∧ v1 = .null))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr nn 0))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.int IntTy.i32 ind))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hso : so + len ≤ sblk.length) (hind : ind < 2147483648)
    (hn : (text ++ ([34] ++ quoteBytes ((sblk.drop so).take len) ++ [34]) ++
      colonSepBytes ind).length + 32 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 292 [a0, a1, a2, a3, a4]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text (keyColonSuffix sblk so len ind) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3, a4]
      [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0, .int IntTy.i32 ind] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hfid : Gen.prog 292 = some Gen.tg3json__write_key_colon := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_key_colon_body
    (lc := frameLocals [0, 1, 2, 3, 4]
      [.ptr b 0, v1, .int IntTy.u64 len, .ptr nn 0, .int IntTy.i32 ind])
    hf hsbS hms0 (by rfl) (by rfl) hv1 (by rfl) (by rfl) (by rfl) hs hlen hso hind hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

end GlTF.C.Proofs
