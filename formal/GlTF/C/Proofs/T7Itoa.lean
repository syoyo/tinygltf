import GlTF.C.Proofs.T7Append
import GlTF.C.Proofs.T4Int64
import GlTF.C.Proofs.T2Spec
import GlTF.C.Proofs.T3Glue

/-!
# T7: Integer formatting writer (`tg3json__itoa`)

`tg3json__itoa` (function id 272) formats an `int64_t` as decimal ASCII and
writes a trailing NUL byte. In `tinygltf_json_c.h` it is written with
index-based locals (`i`, `lo`, `hi`, scalar `char t`) rather than a temporary
array and pointer subtraction so MiniC (`c2lean.py`) translates it directly:
negative values write `'-'` at `buf[0]` and take the magnitude in `uint64_t`
(handling `INT64_MIN` via an explicit comparison), nonzero magnitudes are
written least-significant digit first by `tg3json__itoa_loop0` and reversed in
place by `tg3json__itoa_loop1`, and zero writes `'0'`.

`itoa_correct` proves the body theorem: starting from locals 0 and 1 holding
the value and pointer, it returns `(.int u64 (itoaBytes u).length)` with
`itoaBytes u` (an optional `'-'` followed by the decimal digits, or `'0'`) and
a terminating NUL stored at `buf + oo`. `itoa_call_dst` lifts this to a
`.call (some d) 272` statement through `ExS.call_dst`.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem splice_byte_in_seg (orig : Block) (P : Nat) (pre : Block) (x v : UInt8) (suf : Block)
    (hroom : P + pre.length + 1 + suf.length ≤ orig.length) :
    splice (splice orig P (pre ++ x :: suf)) (P + pre.length) [v]
      = splice orig P (pre ++ v :: suf) := by
  have h1 : P + (pre ++ x :: suf).length ≤ orig.length := by simp; omega
  have h2 : (P + pre.length) + [v].length ≤ (splice orig P (pre ++ x :: suf)).length := by
    rw [splice_length _ _ _ h1]; simp; omega
  have h3 : P + (pre ++ v :: suf).length ≤ orig.length := by simp; omega
  have hlen1 : (pre ++ x :: suf).length = pre.length + 1 + suf.length := by simp; omega
  have hlen2 : (pre ++ v :: suf).length = pre.length + 1 + suf.length := by simp; omega
  apply List.ext_getElem?
  intro k
  simp only [splice_getElem? _ _ _ h1, splice_getElem? _ _ _ h2, splice_getElem? _ _ _ h3,
    List.length_singleton, hlen1, hlen2]
  grind

private theorem splice_seg_get (orig : Block) (P : Nat) (pre : Block) (v : UInt8) (suf : Block)
    (hroom : P + (pre ++ v :: suf).length ≤ orig.length) :
    (splice orig P (pre ++ v :: suf))[P + pre.length]? = some v := by
  have hlt1 : ¬ P + pre.length < P := by omega
  have hlt2 : P + pre.length < P + (pre ++ v :: suf).length := by
    simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]
    omega
  have hsub : P + pre.length - P = pre.length := by omega
  rw [splice_getElem? _ _ _ hroom, if_neg hlt1, if_pos hlt2, hsub, List.getElem?_append]
  simp

private theorem list_split_last (tl : List UInt8) (h : 1 ≤ tl.length) :
    ∃ inner y, tl = inner ++ [y] := by
  cases tl with
  | nil => simp at h
  | cons b tl' =>
    by_cases hnil : tl' = []
    · subst hnil; exact ⟨[], b, rfl⟩
    · have hpos : 1 ≤ tl'.length := by
        have hne : 0 ≠ tl'.length := by
          intro e
          exact hnil (List.length_eq_zero_iff.mp e.symm)
        omega
      obtain ⟨inner, y, he⟩ := list_split_last tl' hpos
      exact ⟨b :: inner, y, by simp [he]⟩
termination_by tl.length

private theorem list_split_ends (l : List UInt8) (h : 2 ≤ l.length) :
    ∃ x y inner, l = x :: inner ++ [y] := by
  cases l with
  | nil => simp at h
  | cons a tl =>
    obtain ⟨inner, y, he⟩ := list_split_last tl (by simp only [List.length_cons] at h ⊢; omega)
    exact ⟨a, y, inner, by rw [he]; simp⟩


private theorem mem_upd_self (m : Mem) (b : Nat) (blk : Block) (hm : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases h : b' = b
  · subst h; simp [Mem.upd, hm]
  · simp [Mem.upd, h]

private theorem evalCast_u64_i32_pos (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.u64 (.int IntTy.i32 v) = .ok (.int IntTy.u64 v) :=
  evalCast_u64_i32_small v hv

private theorem evalAddU64 (a b : Nat) (h : a + b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b) =
      .ok (.int IntTy.u64 (a + b)) := by
  rw [evalBin_add_u64_t3 a b (by omega) (by omega), Nat.mod_eq_of_lt h]

private theorem evalSubU64 (a b : Nat) (ha : a < 18446744073709551616) (hb : b ≤ a) :
    evalBin .sub (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b) =
      .ok (.int IntTy.u64 (a - b)) := by
  rw [evalBin_sub_u64 a b ha (by omega)]
  simp [hb]

private theorem toInt_i64_of_lt (v : Nat) (hv : v < 9223372036854775808) :
    IntTy.toInt IntTy.i64 v = (v : Int) := by
  simp [IntTy.toInt, IntTy.i64, IntTy.modulus, show ¬ (9223372036854775808 ≤ v) by omega]

private theorem toInt_i64_of_ge (v : Nat) (hv : 9223372036854775808 ≤ v) :
    IntTy.toInt IntTy.i64 v = (v : Int) - 18446744073709551616 := by
  simp [IntTy.toInt, IntTy.i64, IntTy.modulus, show (9223372036854775808 ≤ v) by omega]

private theorem evalUn_neg_i64_pos (a : Nat) (ha : a < 18446744073709551616)
    (hneg : IntTy.toInt IntTy.i64 a < 0)
    (hnmin : IntTy.toInt IntTy.i64 a ≠ -9223372036854775808) :
    evalUn .neg IntTy.i64 (.int IntTy.i64 a) =
      .ok (.int IntTy.i64 (-(IntTy.toInt IntTy.i64 a)).toNat) := by
  have hto : (-(IntTy.toInt IntTy.i64 a)) < 9223372036854775808 := by
    by_cases h : 9223372036854775808 ≤ a
    · have ht := toInt_i64_of_ge a h
      omega
    · have ht := toInt_i64_of_lt a (by omega)
      omega
  have hin : IntTy.i64.inRange (-(IntTy.toInt IntTy.i64 a)) = true := by
    have hmin : IntTy.i64.minVal = (-9223372036854775808 : Int) := by decide
    have hmax : IntTy.i64.maxVal = (9223372036854775807 : Int) := by decide
    simp only [IntTy.inRange, hmin, hmax, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hw : IntTy.wrap IntTy.i64 (-(IntTy.toInt IntTy.i64 a)) =
      (-(IntTy.toInt IntTy.i64 a)).toNat := by
    unfold IntTy.wrap
    rw [show IntTy.i64.modulus = (18446744073709551616 : Nat) from rfl]
    omega
  have harith : arith IntTy.i64 (-(IntTy.toInt IntTy.i64 a)) =
      .ok (.int IntTy.i64 (-(IntTy.toInt IntTy.i64 a)).toNat) := by
    unfold arith
    rw [if_pos (show IntTy.i64.signed = true from rfl), if_pos hin, hw]
  unfold evalUn
  rw [show intOf IntTy.i64 (Val.int IntTy.i64 a) = Res.ok a from by simp [intOf, IntTy.i64]]
  exact harith

private theorem evalCast_u64_i64_self (v : Nat) (hv : v < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.i64 v) = .ok (.int IntTy.u64 v) := by
  simp only [evalCast, show IntTy.i64.signed = true from rfl, if_true]
  congr 3
  unfold IntTy.wrap
  rw [show IntTy.u64.modulus = (18446744073709551616 : Nat) from rfl]
  by_cases h : 9223372036854775808 ≤ v
  · rw [toInt_i64_of_ge v h]; omega
  · rw [toInt_i64_of_lt v (by omega)]; omega

private theorem evalCast_i8_u64_small (d : Nat) (hd : d < 128) :
    evalCast IntTy.i8 (.int IntTy.u64 d) = .ok (.int IntTy.i8 d) := by
  simp [evalCast, IntTy.u64, IntTy.i8, IntTy.modulus, Nat.mod_eq_of_lt (by omega : d < 256)]

/-- Least-significant-first ASCII digits of `v` produced by the division loop
    (`[]` for `v = 0`). -/
private def lsdDigits (v : Nat) : Block :=
  if v = 0 then [] else (48 + v % 10).toUInt8 :: lsdDigits (v / 10)
termination_by v
decreasing_by omega

/-- Most-significant-first ASCII digits of `v` (`[48]` for `v = 0`). -/
def decDigits (v : Nat) : Block :=
  if v < 10 then [(48 + v).toUInt8]
  else decDigits (v / 10) ++ [(48 + v % 10).toUInt8]
termination_by v
decreasing_by omega

private theorem lsdDigits_zero : lsdDigits 0 = [] := by rw [lsdDigits]; simp

private theorem lsdDigits_cons (v : Nat) (hv : v ≠ 0) :
    lsdDigits v = (48 + v % 10).toUInt8 :: lsdDigits (v / 10) := by
  rw [lsdDigits]
  simp [hv]

private theorem lsdDigits_len_lt_10pow (k v : Nat) (hv : v < 10 ^ k) :
    (lsdDigits v).length ≤ k := by
  induction k generalizing v with
  | zero =>
    have hv0 : v = 0 := by simpa using hv
    subst hv0
    simp [lsdDigits_zero]
  | succ k ih =>
    by_cases hv0 : v = 0
    · subst hv0; simp [lsdDigits_zero]
    · rw [lsdDigits_cons v hv0]
      simp only [List.length_cons]
      have hpow : (10 : Nat) ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
      have hv' : v / 10 < 10 ^ k := by omega
      have := ih (v / 10) hv'
      omega

private theorem lsdDigits_length_le_20 (v : Nat) (hv : v ≤ 9223372036854775808) :
    (lsdDigits v).length ≤ 20 := by
  apply lsdDigits_len_lt_10pow 20 v
  have h10 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide
  omega

private theorem decDigits_zero : decDigits 0 = [(48 : UInt8)] := by rw [decDigits]; simp

private theorem decDigits_small (v : Nat) (hv : v < 10) :
    decDigits v = [(48 + v).toUInt8] := by rw [decDigits]; simp [hv]

private theorem decDigits_append (v : Nat) (hv : 10 ≤ v) :
    decDigits v = decDigits (v / 10) ++ [(48 + v % 10).toUInt8] := by
  rw [decDigits]
  simp [show ¬ v < 10 by omega]

private theorem lsdDigits_reverse_eq (v : Nat) (hv : v > 0) :
    (lsdDigits v).reverse = decDigits v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    by_cases hlt : v < 10
    · have hv0 : v / 10 = 0 := by omega
      have hmod : v % 10 = v := Nat.mod_eq_of_lt hlt
      rw [lsdDigits_cons v (by omega), decDigits_small v hlt, hv0, lsdDigits_zero, hmod]
      rfl
    · have hge : 10 ≤ v := by omega
      have hdiv_lt : v / 10 < v := by omega
      rw [lsdDigits_cons v (by omega), decDigits_append v hge]
      simp [List.reverse_cons, ih (v / 10) hdiv_lt (by omega)]

private theorem splice_self (blk : Block) (p : Nat) (hp : p ≤ blk.length) :
    splice blk p [] = blk := by
  simp [splice, List.take_append_drop]

private theorem evByteIdx {lc : Locals} {m : Mem} {ro : Bool} {ob oo idx : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (idxE : Expr) (hi : EvE Gen.prog ⟨lc, m, ro⟩ idxE (.int IntTy.u64 idx)) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index (.var 1) idxE 1) (.ptr ob (oo + idx)) := by
  refine EvE.index (evVarAt h1) hi ?_
  simp [IntTy.u64, ptrAddN, hm, show oo + idx ≤ blk.length by omega]

private theorem itoaStoreByte {lc : Locals} {m : Mem} {ob oo idx v : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo + idx < blk.length)
    (hv : v < 256) (idxE valE : Expr)
    (hi : EvE Gen.prog ⟨lc, m, false⟩ idxE (.int IntTy.u64 idx))
    (he : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i8) (.index (.var 1) idxE 1) valE)
      .normal ⟨lc, m.upd ob (splice blk (oo + idx) [v.toUInt8]), false⟩ :=
  ExS.store (evByteIdx h1 hm hidx idxE hi) he rfl (store_i8_byte m ob (oo + idx) blk hm v (by omega) hv)

private theorem evCast10_u64 {s : State} :
    EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 10))) (.int IntTy.u64 10) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_pos 10 (by decide))

private theorem evCast1_u64 {s : State} :
    EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_pos 1 (by decide))

private theorem evCast0_u64 {s : State} :
    EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_pos 0 (by decide))

private theorem evCast48_u64 {s : State} :
    EvE Gen.prog s (.cast IntTy.u64 (.const (.int IntTy.i32 48))) (.int IntTy.u64 48) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_pos 48 (by decide))

private theorem evItoaDigit {lc : Locals} {m : Mem} {v : Nat}
    (h2 : lc 2 = some (.int IntTy.u64 v)) (hv : v < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.i8 (.bin .add (some IntTy.u64)
        (.cast IntTy.u64 (.const (.int IntTy.i32 48)))
        (.bin .mod (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 10))))))
      (.int IntTy.i8 (48 + v % 10)) := by
  have hmod : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .mod (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 10))))
      (.int IntTy.u64 (v % 10)) :=
    EvE.bin (evVarAt h2) evCast10_u64 (evalBin_mod_u64 v 10 (by decide))
  have hadd : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.const (.int IntTy.i32 48)))
        (.bin .mod (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 10))))) (.int IntTy.u64 (48 + v % 10)) :=
    EvE.bin evCast48_u64 hmod (evalAddU64 48 (v % 10) (by omega))
  exact EvE.cast hadd (evalCast_i8_u64_small (48 + v % 10) (by omega))

private theorem loop0_lemma (v : Nat) :
    ∀ (hv : v < 18446744073709551616) (ob oo pos : Nat) (blk : Block) (lc : Locals) (m : Mem),
      oo + pos + (lsdDigits v).length + 1 ≤ blk.length →
      pos + (lsdDigits v).length + 2 ≤ 18446744073709551616 →
      lc 1 = some (.ptr ob oo) → lc 2 = some (.int IntTy.u64 v) →
      lc 3 = some (.int IntTy.u64 pos) → m ob = some blk →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop0 .normal ⟨lc', m', false⟩ ∧
        m' = m.upd ob (splice blk (oo + pos) (lsdDigits v)) ∧
        lc' 2 = some (.int IntTy.u64 0) ∧
        lc' 3 = some (.int IntTy.u64 (pos + (lsdDigits v).length)) ∧
        (∀ k, k ≠ 2 → k ≠ 3 → lc' k = lc k) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro hv ob oo pos blk lc m hroom hpos64 h1 h2 h3 hm
    by_cases hv0 : v = 0
    · subst hv0
      have hgt : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) := by
        have he := evalBin_gt_u64 0 0 (by omega) (by omega)
        simpa using EvE.bin (evVarAt h2) evCast0_u64 he
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop0 .normal ⟨lc, m, false⟩ := by
        apply ExS.loop_brk
        exact ExS.ite (bc := false) (b := .brk) hgt (truthy_boolVal false) ExS.brk
      refine ⟨lc, m, hloop, ?_, ?_, ?_, ?_⟩
      · rw [lsdDigits_zero, splice_self blk (oo + pos) (by omega)]
        exact (mem_upd_self m ob blk hm).symm
      · exact h2
      · simpa [lsdDigits_zero] using h3
      · intro k _ _; rfl
    · have hvpos : 0 < v := by omega
      have hlen : (lsdDigits v).length = (lsdDigits (v / 10)).length + 1 := by
        rw [lsdDigits_cons v hv0]; rfl
      have hposIn : oo + pos < blk.length := by omega
      have hgt : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) := by
        have he := evalBin_gt_u64 v 0 hv (by omega)
        simpa [hvpos] using EvE.bin (evVarAt h2) evCast0_u64 he
      have hstore := itoaStoreByte h1 hm hposIn (by omega : 48 + v % 10 < 256)
        (.var 3) _ (evVarAt h3) (evItoaDigit h2 hv)
      have hm1 : (m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8])) ob =
          some (splice blk (oo + pos) [(48 + v % 10).toUInt8]) := Mem.upd_same _ _ _
      have hblk1len : (splice blk (oo + pos) [(48 + v % 10).toUInt8]).length = blk.length :=
        splice_length _ _ _ (by simp only [List.length_singleton]; omega)
      have hset3 : ExS Gen.prog ⟨lc, m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8]), false⟩
          (.set 3 (.bin .add (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          .normal ⟨lc.upd 3 (.int IntTy.u64 (pos + 1)), m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8]), false⟩ :=
        ExS.set (EvE.bin (evVarAt h3) evCast1_u64 (evalAddU64 pos 1 (by omega)))
      let lcA := lc.upd 3 (.int IntTy.u64 (pos + 1))
      have h2A : lcA 2 = some (.int IntTy.u64 v) := by simp [lcA, h2]
      have hset2 : ExS Gen.prog ⟨lcA, m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8]), false⟩
          (.set 2 (.bin .div (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 10)))))
          .normal ⟨(lcA.upd 2 (.int IntTy.u64 (v / 10))), m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8]), false⟩ :=
        ExS.set (EvE.bin (evVarAt h2A) evCast10_u64 (evalBin_div_u64 v 10 (by omega) (by omega) (by decide)))
      let lcB := lcA.upd 2 (.int IntTy.u64 (v / 10))
      have hroom' : oo + (pos + 1) + (lsdDigits (v / 10)).length + 1 ≤
          (splice blk (oo + pos) [(48 + v % 10).toUInt8]).length := by
        rw [hblk1len]
        generalize (lsdDigits v).length = lv at hroom hlen
        generalize (lsdDigits (v / 10)).length = ld at hroom hlen ⊢
        omega
      have hlt : v / 10 < v := by omega
      have hv' : v / 10 < 18446744073709551616 := by omega
      have hpos' : (pos + 1) + (lsdDigits (v / 10)).length + 2 ≤ 18446744073709551616 := by omega
      have hl1B : lcB 1 = some (.ptr ob oo) := by simp [lcB, lcA, h1]
      have hl2B : lcB 2 = some (.int IntTy.u64 (v / 10)) := by simp [lcB]
      have hl3B : lcB 3 = some (.int IntTy.u64 (pos + 1)) := by simp [lcB, lcA]
      obtain ⟨lc', m', hl, hm_eq, hl2, hl3, hframe⟩ :=
        ih (v / 10) hlt hv' ob oo (pos + 1) (splice blk (oo + pos) [(48 + v % 10).toUInt8]) lcB
          (m.upd ob (splice blk (oo + pos) [(48 + v % 10).toUInt8])) hroom' hpos' hl1B hl2B hl3B hm1
      have hbody := ExS.seq hstore (ExS.seq hset3 hset2)
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop0 .normal ⟨lc', m', false⟩ := by
        apply ExS.loop_next (ExS.ite (bc := true) (b := .brk) hgt (truthy_boolVal true) hbody) (Or.inl rfl) ExS.skip
        exact hl
      refine ⟨lc', m', hloop, ?_, hl2, ?_, ?_⟩
      · rw [hm_eq, Mem.upd_upd]
        congr 1
        have hoff0 : oo + (pos + 1) = oo + pos + [(48 + v % 10).toUInt8].length := by
          simp only [List.length_singleton]; omega
        rw [hoff0]
        rw [splice_append blk (oo + pos) [(48 + v % 10).toUInt8] (lsdDigits (v / 10))
          (by simp only [List.length_singleton]; omega)]
        congr 1
        rw [lsdDigits_cons v hv0]
        simp
      · have he : (pos + 1) + (lsdDigits (v / 10)).length = pos + (lsdDigits v).length := by omega
        rw [hl3, he]
      · intro k hk2 hk3
        rw [hframe k hk2 hk3]
        simp [lcB, lcA, Locals.upd, hk2, hk3]

private theorem loop1_lemma (n : Nat) :
    ∀ (lo0 ob oo : Nat) (orig R left cMid rMid right : Block) (lo hi : Nat) (lc : Locals) (m : Mem),
      cMid.length ≤ n →
      R = left ++ rMid ++ right →
      rMid = cMid.reverse →
      lo = lo0 + left.length →
      hi + 1 = lo + cMid.length →
      oo + lo0 + (left.length + cMid.length + right.length) ≤ orig.length →
      hi + 1 < 18446744073709551616 →
      lc 1 = some (.ptr ob oo) →
      lc 4 = some (.int IntTy.u64 lo) →
      lc 5 = some (.int IntTy.u64 hi) →
      m ob = some (splice orig (oo + lo0) (left ++ cMid ++ right)) →
      ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop1 .normal ⟨lc', m', false⟩ ∧
        m' = m.upd ob (splice orig (oo + lo0) R) ∧
        (∀ k, k ≠ 4 → k ≠ 5 → k ≠ 6 → lc' k = lc k) := by
  induction n with
  | zero =>
    intro lo0 ob oo orig R left cMid rMid right lo hi lc m hcn hR hrMid hlo hhi hroom hpos64 h1 h4 h5 hm
    have hc0 : cMid = [] := List.length_eq_zero_iff.mp (by omega)
    subst hc0
    simp only [List.reverse_nil, List.length_nil, List.append_nil] at hrMid hhi
    have hltE : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var 4) (.var 5)) (boolVal false) := by
      have he := evalBin_lt_u64 lo hi (by omega) (by omega)
      simpa [show ¬ (lo < hi) by omega] using EvE.bin (evVarAt h4) (evVarAt h5) he
    have hloop : ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop1 .normal ⟨lc, m, false⟩ := by
      apply ExS.loop_brk
      exact ExS.ite (bc := false) (b := .brk) hltE (truthy_boolVal false) ExS.brk
    refine ⟨lc, m, hloop, ?_, ?_⟩
    · have hseg : left ++ [] ++ right = R := by simp [hR, hrMid]
      rw [← hseg]
      exact (mem_upd_self m ob _ hm).symm
    · intro k _ _ _; rfl
  | succ n ih =>
    intro lo0 ob oo orig R left cMid rMid right lo hi lc m hcn hR hrMid hlo hhi hroom hpos64 h1 h4 h5 hm
    by_cases hlohi : lo < hi
    · have hcl2 : 2 ≤ cMid.length := by omega
      have hn0 : n ≠ 0 := by intro h; subst h; omega
      obtain ⟨x, y, inner, hcEq⟩ := list_split_ends cMid hcl2
      subst hcEq
      have hrEq : rMid = y :: inner.reverse ++ [x] := by
        rw [hrMid]
        simp [List.reverse_append]
      simp only [List.length_append, List.length_cons, List.length_nil] at hcn hhi hroom
      have hm0 : m ob = some (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) := hm
      have hblk0len : (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)).length = orig.length :=
        splice_length _ _ _ (by
          simpa only [List.length_append, List.length_cons, List.length_nil] using hroom)
      have hseg0eq : left ++ (x :: inner ++ [y]) ++ right = left ++ x :: (inner ++ [y] ++ right) := by
        simp [List.append_assoc]
      have hgetx : (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right))[oo + lo]? = some x := by
        have hs := splice_seg_get orig (oo + lo0) left x (inner ++ [y] ++ right) (by
          simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hroom ⊢
          omega)
        have hidx : oo + lo0 + left.length = oo + lo := by omega
        rw [hidx] at hs
        rw [hseg0eq]
        exact hs
      have hgety : (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right))[oo + hi]? = some y := by
        have he : left ++ x :: inner ++ y :: right = left ++ (x :: inner ++ [y]) ++ right := by
          simp [List.append_assoc]
        have hs := splice_seg_get orig (oo + lo0) (left ++ x :: inner) y right (by
          rw [he]
          simp only [List.length_append, List.length_cons, List.length_nil] at hroom ⊢
          omega)
        have hidx : oo + lo0 + (left ++ x :: inner).length = oo + hi := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hhi ⊢
          omega
        rw [hidx] at hs
        rw [he] at hs
        exact hs
      have hloadx : EvE Gen.prog ⟨lc, m, false⟩
          (.load (.int IntTy.i8) (.index (.var 1) (.var 4) 1)) (.int IntTy.i8 x.toNat) :=
        EvE.load (evByteIdx h1 hm0 (by rw [hblk0len]; omega) (.var 4) (evVarAt h4))
          (load_i8_byte m ob _ (oo + lo) x hm0 (by rw [hblk0len]; omega) hgetx)
      have hset6 := ExS.set (i := 6) hloadx
      let lcA := lc.upd 6 (.int IntTy.i8 x.toNat)
      have h1A : lcA 1 = some (.ptr ob oo) := by simp [lcA, h1]
      have h4A : lcA 4 = some (.int IntTy.u64 lo) := by simp [lcA, h4]
      have h5A : lcA 5 = some (.int IntTy.u64 hi) := by simp [lcA, h5]
      have h6A : lcA 6 = some (.int IntTy.i8 x.toNat) := by simp [lcA]
      have hloady : EvE Gen.prog ⟨lcA, m, false⟩
          (.load (.int IntTy.i8) (.index (.var 1) (.var 5) 1)) (.int IntTy.i8 y.toNat) :=
        EvE.load (evByteIdx h1A hm0 (by rw [hblk0len]; omega) (.var 5) (evVarAt h5A))
          (load_i8_byte m ob _ (oo + hi) y hm0 (by rw [hblk0len]; omega) hgety)
      have hstore1 : ExS Gen.prog ⟨lcA, m, false⟩
          (.store (.int IntTy.i8) (.index (.var 1) (.var 4) 1)
            (.load (.int IntTy.i8) (.index (.var 1) (.var 5) 1)))
          .normal ⟨lcA, m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]), false⟩ := by
        have h := ExS.store (evByteIdx h1A hm0 (by rw [hblk0len]; omega) (.var 4) (evVarAt h4A)) hloady rfl
          (store_i8_byte m ob (oo + lo) _ hm0 y.toNat (by rw [hblk0len]; omega) (by have := y.toNat_lt; omega))
        simpa using h
      have hm2 : (m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y])) ob =
          some (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) := Mem.upd_same _ _ _
      have hblkAlen : (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]).length =
          (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)).length :=
        splice_length _ _ _ (by simp only [List.length_singleton]; omega)
      have hstore2 : ExS Gen.prog ⟨lcA, m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]), false⟩
          (.store (.int IntTy.i8) (.index (.var 1) (.var 5) 1) (.var 6))
          .normal ⟨lcA, (m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y])).upd ob
            (splice (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) (oo + hi) [x]), false⟩ := by
        have h := ExS.store (evByteIdx h1A hm2 (by rw [hblkAlen, hblk0len]; omega) (.var 5) (evVarAt h5A)) (evVarAt h6A) rfl
          (store_i8_byte _ ob (oo + hi) _ hm2 x.toNat (by rw [hblkAlen, hblk0len]; omega) (by have := x.toNat_lt; omega))
        simpa using h
      have hset4 : ExS Gen.prog ⟨lcA, (m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y])).upd ob
            (splice (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) (oo + hi) [x]), false⟩
          (.set 4 (.bin .add (some IntTy.u64) (.var 4) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          .normal ⟨lcA.upd 4 (.int IntTy.u64 (lo + 1)), _, false⟩ :=
        ExS.set (EvE.bin (evVarAt h4A) evCast1_u64 (evalAddU64 lo 1 (by omega)))
      let lcC := lcA.upd 4 (.int IntTy.u64 (lo + 1))
      have h5C : lcC 5 = some (.int IntTy.u64 hi) := by simp [lcC, h5A]
      have hblkB : splice (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) (oo + hi) [x] =
          splice orig (oo + lo0) ((left ++ [y]) ++ inner ++ ([x] ++ right)) := by
        have h1s := splice_byte_in_seg orig (oo + lo0) left x y (inner ++ y :: right) (by
          simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hroom ⊢
          omega)
        have hpre : left ++ (x :: inner ++ [y]) ++ right = left ++ x :: (inner ++ y :: right) := by
          simp [List.append_assoc]
        have hoff1 : oo + lo0 + left.length = oo + lo := by omega
        have hblkAeq' : splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y] =
            splice orig (oo + lo0) (left ++ y :: (inner ++ y :: right)) := by
          rw [hpre, ← hoff1]
          exact h1s
        have h2s := splice_byte_in_seg orig (oo + lo0) (left ++ [y] ++ inner) y x right (by
          simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]
          omega)
        have hoff2 : oo + lo0 + (left ++ [y] ++ inner).length = oo + hi := by
          simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]
          omega
        have hpre2 : left ++ [y] ++ inner ++ y :: right = left ++ y :: (inner ++ y :: right) := by
          simp [List.append_assoc]
        have hpre3 : left ++ [y] ++ inner ++ x :: right = (left ++ [y]) ++ inner ++ ([x] ++ right) := by
          simp [List.append_assoc]
        rw [hoff2, hpre2, ← hblkAeq', hpre3] at h2s
        exact h2s
      have hset5 : ExS Gen.prog ⟨lcC, (m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y])).upd ob
            (splice (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) (oo + hi) [x]), false⟩
          (.set 5 (.bin .sub (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
          .normal ⟨lcC.upd 5 (.int IntTy.u64 (hi - 1)), _, false⟩ :=
        ExS.set (EvE.bin (evVarAt h5C) evCast1_u64 (evalSubU64 hi 1 (by omega) (by omega)))
      let lcD := lcC.upd 5 (.int IntTy.u64 (hi - 1))
      have h1D : lcD 1 = some (.ptr ob oo) := by simp [lcD, lcC, lcA, h1]
      have h4D : lcD 4 = some (.int IntTy.u64 (lo + 1)) := by simp [lcD, lcC]
      have h5D : lcD 5 = some (.int IntTy.u64 (hi - 1)) := by simp [lcD]
      have hmD : ((m.upd ob (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y])).upd ob
          (splice (splice (splice orig (oo + lo0) (left ++ (x :: inner ++ [y]) ++ right)) (oo + lo) [y]) (oo + hi) [x])) ob =
          some (splice orig (oo + lo0) ((left ++ [y]) ++ inner ++ ([x] ++ right))) := by
        rw [← hblkB]
        exact Mem.upd_same _ ob _
      have hcn' : inner.length ≤ n := by omega
      have hR' : R = (left ++ [y]) ++ inner.reverse ++ ([x] ++ right) := by
        rw [hR, hrEq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlo' : lo + 1 = lo0 + (left ++ [y]).length := by
        simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]
        omega
      have hhi' : (hi - 1) + 1 = (lo + 1) + inner.length := by omega
      have hroom' : oo + lo0 + ((left ++ [y]).length + inner.length + ([x] ++ right).length) ≤ orig.length := by
        simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]
        omega
      have hpos64' : (hi - 1) + 1 < 18446744073709551616 := by omega
      obtain ⟨lc', m', hl, hm_eq, hframe⟩ := ih
        lo0 ob oo orig R (left ++ [y]) inner inner.reverse ([x] ++ right) (lo + 1) (hi - 1) lcD _ hcn' hR' rfl hlo' hhi' hroom' hpos64' h1D h4D h5D hmD
      have hbody := ExS.seq hset6 (ExS.seq hstore1 (ExS.seq hstore2 (ExS.seq hset4 hset5)))
      have hltE : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some IntTy.u64) (.var 4) (.var 5)) (boolVal true) := by
        have he := evalBin_lt_u64 lo hi (by omega) (by omega)
        simpa [hlohi] using EvE.bin (evVarAt h4) (evVarAt h5) he
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop1 .normal ⟨lc', m', false⟩ := by
        apply ExS.loop_next (ExS.ite (bc := true) (b := .brk) hltE (truthy_boolVal true) hbody) (Or.inl rfl) ExS.skip
        exact hl
      refine ⟨lc', m', hloop, ?_, ?_⟩
      · rw [hm_eq, Mem.upd_upd, Mem.upd_upd]
      · intro k hk4 hk5 hk6
        rw [hframe k hk4 hk5 hk6]
        simp [lcD, lcC, lcA, Locals.upd, hk4, hk5, hk6]
    · have hcl1 : cMid.length ≤ 1 := by omega
      have hrev : cMid.reverse = cMid := by
        match cMid, hcl1 with
        | [], _ => rfl
        | [_], _ => rfl
      have hrMid' : rMid = cMid := by rw [hrMid, hrev]
      have hltE : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some IntTy.u64) (.var 4) (.var 5)) (boolVal false) := by
        have he := evalBin_lt_u64 lo hi (by omega) (by omega)
        simpa [show ¬ (lo < hi) by omega] using EvE.bin (evVarAt h4) (evVarAt h5) he
      have hloop : ExS Gen.prog ⟨lc, m, false⟩ tg3json__itoa_loop1 .normal ⟨lc, m, false⟩ := by
        apply ExS.loop_brk
        exact ExS.ite (bc := false) (b := .brk) hltE (truthy_boolVal false) ExS.brk
      refine ⟨lc, m, hloop, ?_, ?_⟩
      · have hseg : left ++ cMid ++ right = R := by rw [hR, hrMid']
        rw [← hseg]
        exact (mem_upd_self m ob _ hm).symm
      · intro k _ _ _; rfl


private theorem evalCast_i64_self (u : Nat) (hu : u < 18446744073709551616) :
    evalCast IntTy.i64 (.int IntTy.i64 u) = .ok (.int IntTy.i64 u) := by
  simp [evalCast, IntTy.i64, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  by_cases h : 9223372036854775808 ≤ u <;> omega

private theorem evalCast_u64_self (u : Nat) (hu : u < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 u) = .ok (.int IntTy.u64 u) := by
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hu]

private theorem evalBin_lt_i64_t7 (a c : Nat) :
    evalBin .lt (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.toInt IntTy.i64 a < IntTy.toInt IntTy.i64 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, show IntTy.i64.signed = true from rfl]

private theorem evalBin_eq_i64_t7 (a c : Nat) :
    evalBin .eq (some IntTy.i64) (.int IntTy.i64 a) (.int IntTy.i64 c)
      = .ok (boolVal (IntTy.i64.toInt a = IntTy.i64.toInt c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i64, IntTy.toInt, IntTy.modulus,
    boolVal]

private theorem evByteIdxC0 {lc : Locals} {m : Mem} {ro : Bool} {ob oo : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo < blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.index (.var 1) (.const (.int IntTy.i32 0)) 1) (.ptr ob oo) := by
  refine EvE.index (evVarAt h1) (EvE.const _) ?_
  simp [IntTy.toInt, IntTy.i32, ptrAdd, hm]
  omega

private theorem itoaStoreByteC0 {lc : Locals} {m : Mem} {ob oo : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr ob oo)) (hm : m ob = some blk) (hidx : oo < blk.length)
    (v : Nat) (hv : v < 256) (valE : Expr)
    (he : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.i8 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1) valE)
      .normal ⟨lc, m.upd ob (splice blk oo [v.toUInt8]), false⟩ :=
  ExS.store (evByteIdxC0 h1 hm hidx) he rfl
    (store_i8_byte m ob oo blk hm v (by omega) hv)

private def itoaInitStmt : Stmt := (.ite (.bin .lt (some ⟨64, true⟩) (.var 0) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.store (.int ⟨8, true⟩) (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))) (.seq (.set 2 (.cast ⟨64, false⟩ (.cond (.bin .eq (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.var 0)) (.bin .sub (some ⟨64, true⟩) (.un .neg ⟨64, true⟩ (.const (.int ⟨64, true⟩ 9223372036854775807))) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1))))) (.const (.int ⟨64, false⟩ 9223372036854775808)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.un .neg ⟨64, true⟩ (.var 0))))))) (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))) (.seq (.set 2 (.cast ⟨64, false⟩ (.var 0))) (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))))

private def itoaTailStmt : Stmt := (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.store (.int ⟨8, true⟩) (.index (.var 1) (.var 4) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))) (.seq (.store (.int ⟨8, true⟩) (.index (.var 1) (.bin .add (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.bin .add (some ⟨64, false⟩) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))))) .skip) (.seq (.set 3 (.var 4)) (.seq tg3json__itoa_loop0 (.seq (.set 5 (.bin .sub (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) (.seq tg3json__itoa_loop1 (.seq (.store (.int ⟨8, true⟩) (.index (.var 1) (.var 3) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.var 3)))))))))

private theorem itoa_body_split : Gen.tg3json__itoa.body = .seq itoaInitStmt itoaTailStmt := rfl

private theorem evItoaNegVal {lc : Locals} {m : Mem} {u : Nat}
    (hu : u < 18446744073709551616)
    (h0 : lc 0 = some (.int IntTy.i64 u))
    (hneg : IntTy.toInt IntTy.i64 u < 0) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64
        (.cond
          (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
            (.bin .sub (some IntTy.i64)
              (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
              (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
          (.const (.int IntTy.u64 9223372036854775808))
          (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0))))))
      (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat) := by
  have hcast0 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.i64 (.var 0)) (.int IntTy.i64 u) :=
    EvE.cast (evVarAt h0) (evalCast_i64_self u hu)
  have hthr : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .sub (some IntTy.i64)
        (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
        (.cast IntTy.i64 (.const (.int IntTy.i32 1))))
      (.int IntTy.i64 9223372036854775808) :=
    EvE.bin (EvE.un (EvE.const (.int IntTy.i64 9223372036854775807)) (by rfl)) (EvE.cast (t := IntTy.i64) (EvE.const (.int IntTy.i32 1)) (by rfl)) (by rfl)
  have hti : IntTy.i64.toInt 9223372036854775808 = (-9223372036854775808 : Int) := by
    rw [show IntTy.i64.toInt 9223372036854775808 = IntTy.toInt IntTy.i64 9223372036854775808 from rfl,
      toInt_i64_of_ge 9223372036854775808 (by omega)]
    omega
  have heq : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
        (.bin .sub (some IntTy.i64)
          (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
          (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
      (boolVal (decide (IntTy.toInt IntTy.i64 u = (-9223372036854775808 : Int)))) := by
    have h := EvE.bin hcast0 hthr (evalBin_eq_i64_t7 u 9223372036854775808)
    simpa [hti] using h
  by_cases hmin : IntTy.toInt IntTy.i64 u = -9223372036854775808
  · have hmag : (-(IntTy.toInt IntTy.i64 u)).toNat = 9223372036854775808 := by
      rw [hmin]; rfl
    rw [hmag]
    have heqT : EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
          (.bin .sub (some IntTy.i64)
            (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
            (.cast IntTy.i64 (.const (.int IntTy.i32 1))))) (boolVal true) := by
      simpa [hmin] using heq
    have hc : EvE Gen.prog ⟨lc, m, false⟩ (.cond
            (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
              (.bin .sub (some IntTy.i64)
                (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
                (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
            (.const (.int IntTy.u64 9223372036854775808))
            (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0))))) (.int IntTy.u64 9223372036854775808) :=
      EvE.cond (bc := true) heqT (truthy_boolVal true) (EvE.const _)
    exact EvE.cast hc (evalCast_u64_self 9223372036854775808 (by omega))
  · have hvge : (-9223372036854775808 : Int) ≤ IntTy.toInt IntTy.i64 u := by
      by_cases h : 9223372036854775808 ≤ u
      · have ht := toInt_i64_of_ge u h
        omega
      · have ht := toInt_i64_of_lt u (by omega)
        omega
    have hmagLt : (-(IntTy.toInt IntTy.i64 u)).toNat < 18446744073709551616 := by omega
    have hnegUn : EvE Gen.prog ⟨lc, m, false⟩ (.un .neg IntTy.i64 (.var 0))
        (.int IntTy.i64 (-(IntTy.toInt IntTy.i64 u)).toNat) :=
      EvE.un (evVarAt h0) (evalUn_neg_i64_pos u hu hneg hmin)
    have hcastA : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0))))
        (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat) :=
      EvE.cast (EvE.cast hnegUn (evalCast_u64_i64_self _ (by omega)))
        (evalCast_u64_self _ (by omega))
    have heqF : EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
          (.bin .sub (some IntTy.i64)
            (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
            (.cast IntTy.i64 (.const (.int IntTy.i32 1))))) (boolVal false) := by
      simpa [hmin] using heq
    have hc : EvE Gen.prog ⟨lc, m, false⟩ (.cond
            (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
              (.bin .sub (some IntTy.i64)
                (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
                (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
            (.const (.int IntTy.u64 9223372036854775808))
            (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0))))) (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat) :=
      EvE.cond (bc := false) heqF (truthy_boolVal false) hcastA
    exact EvE.cast hc (evalCast_u64_self _ (by omega))


/-- ASCII bytes of the signed decimal representation of the `int64_t` with
    bit pattern `u` (without the terminating NUL). -/
def itoaBytes (u : Nat) : Block :=
  if u < 9223372036854775808 then decDigits u
  else (45 : UInt8) :: decDigits (-(IntTy.toInt IntTy.i64 u)).toNat

private theorem itoa_init_correct {u ob oo : Nat} {blk : Block} {lc : Locals} {m : Mem}
    (hu : u < 18446744073709551616) (hroom : oo + 22 ≤ blk.length)
    (h0 : lc 0 = some (.int IntTy.i64 u)) (h1 : lc 1 = some (.ptr ob oo))
    (hm : m ob = some blk) :
    ∃ (mag lo : Nat) (pre : Block) (lcP : Locals) (mP : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ itoaInitStmt .normal ⟨lcP, mP, false⟩ ∧
      mag ≤ 9223372036854775808 ∧
      (lo = 0 ∨ lo = 1) ∧ pre.length = lo ∧
      itoaBytes u = pre ++ decDigits mag ∧
      mP = m.upd ob (splice blk oo pre) ∧
      lcP 1 = some (.ptr ob oo) ∧
      lcP 2 = some (.int IntTy.u64 mag) ∧
      lcP 4 = some (.int IntTy.u64 lo) := by
  have hti0 : IntTy.toInt IntTy.i64 0 = (0 : Int) := by decide
  by_cases hpos : u < 9223372036854775808
  · have hcond : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i64) (.var 0) (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
        (boolVal false) := by
      have h := EvE.bin (evVarAt (m := m) (ro := false) h0) (EvE.cast (t := IntTy.i64) (EvE.const (.int IntTy.i32 0)) (by rfl)) (evalBin_lt_i64_t7 u 0)
      rw [hti0, toInt_i64_of_lt u hpos] at h
      simpa [show ¬ ((u : Int) < 0) by omega] using h
    have hset2 : ExS Gen.prog ⟨lc, m, false⟩ (.set 2 (.cast IntTy.u64 (.var 0)))
        .normal ⟨lc.upd 2 (.int IntTy.u64 u), m, false⟩ :=
      ExS.set (EvE.cast (evVarAt h0) (evalCast_u64_i64_self u (by omega)))
    have hset4 : ExS Gen.prog ⟨(lc.upd 2 (.int IntTy.u64 u)), m, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        .normal ⟨((lc.upd 2 (.int IntTy.u64 u)).upd 4 (.int IntTy.u64 0)), m, false⟩ :=
      ExS.set evCast0_u64
    have hbranch := ExS.seq hset2 hset4
    have hinit : ExS Gen.prog ⟨lc, m, false⟩ itoaInitStmt .normal
        ⟨((lc.upd 2 (.int IntTy.u64 u)).upd 4 (.int IntTy.u64 0)), m, false⟩ := by
      rw [itoaInitStmt]
      exact ExS.ite (bc := false) hcond (truthy_boolVal false) hbranch
    refine ⟨u, 0, [], _, m, hinit, by omega, Or.inl rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [itoaBytes, hpos]
    · simp only [splice, List.append_nil, List.length_nil, Nat.add_zero,
        List.take_append_drop]
      funext k
      by_cases hk : k = ob
      · subst hk
        simp [Mem.upd, hm]
      · simp [Mem.upd, hk]
    · simp [Locals.upd, h1]
    · simp [Locals.upd]
    · simp [Locals.upd]
  · have hnegO : 9223372036854775808 ≤ u := by omega
    have htval := toInt_i64_of_ge u hnegO
    have hnegT : IntTy.toInt IntTy.i64 u < 0 := by omega
    have hcond : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.i64) (.var 0) (.cast IntTy.i64 (.const (.int IntTy.i32 0))))
        (boolVal true) := by
      have h := EvE.bin (evVarAt (m := m) (ro := false) h0) (EvE.cast (t := IntTy.i64) (EvE.const (.int IntTy.i32 0)) (by rfl)) (evalBin_lt_i64_t7 u 0)
      rw [hti0, toInt_i64_of_ge u hnegO] at h
      simpa [show ((u : Int) - 18446744073709551616 < 0) by omega] using h
    have hm0 : m ob = some blk := hm
    have hpos0 : oo + 0 < blk.length := by omega
    have hstore := itoaStoreByteC0 h1 hm0 hpos0 45 (by omega)
      (.cast IntTy.i8 (.const (.int IntTy.i32 45))) (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 45)) (by rfl))
    let m1 := m.upd ob (splice blk oo [(45 : UInt8)])
    have hm1 : m1 ob = some (splice blk oo [(45 : UInt8)]) := Mem.upd_same _ _ _
    have hm1blk : m1 ob = some (splice blk oo ([(45 : UInt8)] : Block)) := hm1
    have hset2 : ExS Gen.prog ⟨lc, m1, false⟩
        (.set 2 (.cast IntTy.u64
          (.cond
            (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
              (.bin .sub (some IntTy.i64)
                (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
                (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
            (.const (.int IntTy.u64 9223372036854775808))
            (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0)))))))
        .normal ⟨(lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)), m1, false⟩ :=
      ExS.set (evItoaNegVal hu h0 hnegT)
    have hset4 : ExS Gen.prog ⟨(lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)), m1, false⟩
        (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
        .normal ⟨((lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)).upd 4 (.int IntTy.u64 1)), m1, false⟩ :=
      ExS.set evCast1_u64
    have hbranch : ExS Gen.prog ⟨lc, m1, false⟩
        (.seq
          (.set 2 (.cast IntTy.u64
            (.cond
              (.bin .eq (some IntTy.i64) (.cast IntTy.i64 (.var 0))
                (.bin .sub (some IntTy.i64)
                  (.un .neg IntTy.i64 (.const (.int IntTy.i64 9223372036854775807)))
                  (.cast IntTy.i64 (.const (.int IntTy.i32 1)))))
              (.const (.int IntTy.u64 9223372036854775808))
              (.cast IntTy.u64 (.cast IntTy.u64 (.un .neg IntTy.i64 (.var 0)))))))
          (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
        .normal ⟨((lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)).upd 4 (.int IntTy.u64 1)), m1, false⟩ :=
      ExS.seq hset2 hset4
    have hstore' : ExS Gen.prog ⟨lc, m, false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.const (.int IntTy.i32 0)) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 45))))
        .normal ⟨lc, m1, false⟩ := by simpa [m1] using hstore
    have hbranch' : ExS Gen.prog ⟨lc, m1, false⟩ _ .normal _ := hbranch
    have hseq : ExS Gen.prog ⟨lc, m, false⟩ _ .normal
        ⟨((lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)).upd 4 (.int IntTy.u64 1)), m1, false⟩ :=
      ExS.seq hstore' hbranch'
    have hinit : ExS Gen.prog ⟨lc, m, false⟩ itoaInitStmt .normal
        ⟨((lc.upd 2 (.int IntTy.u64 (-(IntTy.toInt IntTy.i64 u)).toNat)).upd 4 (.int IntTy.u64 1)), m1, false⟩ := by
      rw [itoaInitStmt]
      exact ExS.ite (bc := true) hcond (truthy_boolVal true) hseq
    have hmagLe : (-(IntTy.toInt IntTy.i64 u)).toNat ≤ 9223372036854775808 := by omega
    have hbytes : itoaBytes u =
        ([(45 : UInt8)] : Block) ++ decDigits (-(IntTy.toInt IntTy.i64 u)).toNat := by
      rw [itoaBytes]
      simp only [hpos, if_false]
      rfl
    refine ⟨(-(IntTy.toInt IntTy.i64 u)).toNat, 1, [(45 : UInt8)], _, m1, hinit, hmagLe,
      Or.inr rfl, rfl, hbytes, rfl, ?_, ?_, ?_⟩
    · simp [Locals.upd, h1]
    · simp [Locals.upd]
    · simp [Locals.upd]


private theorem merge_seg (blk pre mid : Block) (oo lo : Nat) (b : UInt8)
    (hpre : pre.length = lo) (hroom : oo + pre.length + mid.length + 1 ≤ blk.length) :
    splice (splice (splice blk oo pre) (oo + lo) mid) (oo + (lo + mid.length)) [b] =
      splice blk oo (pre ++ mid ++ [b]) := by
  have e1 : splice (splice blk oo pre) (oo + lo) mid = splice blk oo (pre ++ mid) := by
    rw [← hpre]
    exact splice_append blk oo pre mid (by omega)
  have e2 : oo + (lo + mid.length) = oo + (pre ++ mid).length := by
    rw [← hpre]
    simp only [List.length_append]
  rw [e1, e2]
  apply splice_append
  simp only [List.length_append, List.length_singleton]
  omega

private theorem itoa_tail_correct {u mag lo ob oo : Nat} {pre : Block} {blk : Block}
    {lc : Locals} {m1 : Mem}
    (hmag : mag ≤ 9223372036854775808) (hlo : lo = 0 ∨ lo = 1) (hpreLen : pre.length = lo)
    (hbytes : itoaBytes u = pre ++ decDigits mag)
    (hroom : oo + 22 ≤ blk.length)
    (h1 : lc 1 = some (.ptr ob oo)) (h2 : lc 2 = some (.int IntTy.u64 mag))
    (h4 : lc 4 = some (.int IntTy.u64 lo))
    (hm1 : m1 ob = some (splice blk oo pre)) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m1, false⟩ itoaTailStmt
      (.ret (some (.int IntTy.u64 (itoaBytes u).length))) ⟨lc', m', false⟩ ∧
      m' = m1.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) := by
  have hlen20 : (lsdDigits mag).length ≤ 20 := lsdDigits_length_le_20 mag hmag
  have hblk1len : (splice blk oo pre).length = blk.length :=
    splice_length _ _ _ (by rw [hpreLen]; omega)
  by_cases hmag0 : mag = 0
  · subst mag
    have hcond : EvE Gen.prog ⟨lc, m1, false⟩
        (.bin .eq (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal true) := by
      have h := EvE.bin (evVarAt (m := m1) (ro := false) h2) evCast0_u64
        (evalBin_eq_u64_lit 0 0 (by omega) (by omega))
      simpa using h
    have hpos0 : oo + lo < (splice blk oo pre).length := by
      rw [hblk1len]
      omega
    have hstore1 := itoaStoreByte h1 hm1 hpos0 (by omega : 48 < 256)
      (.var 4) (.cast IntTy.i8 (.const (.int IntTy.i32 48))) (evVarAt h4)
      (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 48)) (by rfl))
    have hstore1' : ExS Gen.prog ⟨lc, m1, false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.var 4) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 48))))
        .normal ⟨lc, m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]), false⟩ := by
      simpa using hstore1
    have hmz1 : (m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8])) ob =
        some (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]) := Mem.upd_same _ _ _
    have hblkz1len : (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]).length = blk.length :=
      (splice_length (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8] (by
        rw [hblk1len]
        simp
        omega)).trans hblk1len
    have hpos1 : oo + (lo + 1) < (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]).length := by
      rw [hblkz1len]
      omega
    have hi2 : EvE Gen.prog ⟨lc, m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]), false⟩
        (.bin .add (some IntTy.u64) (.var 4) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
        (.int IntTy.u64 (lo + 1)) :=
      EvE.bin (evVarAt h4) evCast1_u64 (evalAddU64 lo 1 (by omega))
    have he2 : EvE Gen.prog ⟨lc, m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]), false⟩
        (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
      EvE.cast (EvE.const _) (by rfl)
    have hstore2 := itoaStoreByte h1 hmz1 hpos1 (by omega : 0 < 256) _ _ hi2 he2
    have hstore2' : ExS Gen.prog
        ⟨lc, m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8]), false⟩
        (.store (.int IntTy.i8)
          (.index (.var 1) (.bin .add (some IntTy.u64) (.var 4)
            (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
        .normal ⟨lc, (m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8])).upd ob
          (splice (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8])
            (oo + (lo + 1)) [(0 : UInt8)]), false⟩ := by
      simpa using hstore2
    have hretE : EvE Gen.prog
        ⟨lc, (m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8])).upd ob
          (splice (splice (splice blk oo pre) (oo + lo) [(48 : Nat).toUInt8])
            (oo + (lo + 1)) [(0 : UInt8)]), false⟩
        (.bin .add (some IntTy.u64) (.var 4) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
        (.int IntTy.u64 (lo + 1)) :=
      EvE.bin (evVarAt h4) evCast1_u64 (evalAddU64 lo 1 (by omega))
    have hret := ExS.ret hretE
    have hzb := ExS.seq hstore1' (ExS.seq hstore2' hret)
    have hite := ExS.ite (bc := true) (b := .skip) hcond (truthy_boolVal true) hzb
    have htail : ExS Gen.prog ⟨lc, m1, false⟩ itoaTailStmt
        (.ret (some (.int IntTy.u64 (lo + 1))))
        ⟨lc, (m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])).upd ob
          (splice (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])
            (oo + (lo + 1)) [(0 : UInt8)]), false⟩ := by
      rw [itoaTailStmt]
      exact ExS.seq_ret hite
    have hlenEq : lo + 1 = (itoaBytes u).length := by
      rw [hbytes, decDigits_zero]
      simp only [List.length_append, List.length_singleton]
      omega
    have hstate : ExS Gen.prog ⟨lc, m1, false⟩ itoaTailStmt
        (.ret (some (.int IntTy.u64 (itoaBytes u).length)))
        ⟨lc, (m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])).upd ob
          (splice (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])
            (oo + (lo + 1)) [(0 : UInt8)]), false⟩ := by
      rw [← hlenEq]
      exact htail
    have hmem : ((m1.upd ob (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])).upd ob
          (splice (splice (splice blk oo pre) (oo + lo) [(48 : UInt8)])
            (oo + (lo + 1)) [(0 : UInt8)])) =
        m1.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) := by
      rw [Mem.upd_upd]
      congr 1
      have hm := merge_seg blk pre [(48 : UInt8)] oo lo (0 : UInt8) hpreLen (by
        have hl : ([(48 : UInt8)] : Block).length = 1 := rfl
        omega)
      rw [hbytes]
      simpa [decDigits_zero] using hm
    exact ⟨_, _, hstate, hmem⟩
  · have hlenpos : 1 ≤ (lsdDigits mag).length := by
      rw [lsdDigits_cons mag hmag0]
      simp
    have hcond : EvE Gen.prog ⟨lc, m1, false⟩
        (.bin .eq (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal false) := by
      have h := EvE.bin (evVarAt (m := m1) (ro := false) h2) evCast0_u64
        (evalBin_eq_u64_lit mag 0 (by omega) (by omega))
      simpa [hmag0] using h
    have hite := ExS.ite (bc := false) (a := (.seq
          (.store (.int IntTy.i8) (.index (.var 1) (.var 4) 1)
            (.cast IntTy.i8 (.const (.int IntTy.i32 48))))
          (.seq
            (.store (.int IntTy.i8)
              (.index (.var 1)
                (.bin .add (some IntTy.u64) (.var 4) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) 1)
              (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
            (.ret (some (.bin .add (some IntTy.u64) (.var 4)
              (.cast IntTy.u64 (.const (.int IntTy.i32 1))))))))) hcond (truthy_boolVal false) ExS.skip
    have hset3 := ExS.set (i := 3) (evVarAt (m := m1) (ro := false) h4)
    let lcS := lc.upd 3 (.int IntTy.u64 lo)
    have hset3' : ExS Gen.prog ⟨lc, m1, false⟩ (.set 3 (.var 4)) .normal ⟨lcS, m1, false⟩ := hset3
    have hl1S : lcS 1 = some (.ptr ob oo) := by simp [lcS, h1]
    have hl2S : lcS 2 = some (.int IntTy.u64 mag) := by simp [lcS, h2]
    have hl3S : lcS 3 = some (.int IntTy.u64 lo) := by simp [lcS]
    have hroom0 : oo + lo + (lsdDigits mag).length + 1 ≤ (splice blk oo pre).length := by
      rw [hblk1len]
      omega
    have hposB0 : lo + (lsdDigits mag).length + 2 ≤ 18446744073709551616 := by omega
    obtain ⟨lcA, mA, hl0, hmA_eq, hl2A, hl3A, hframe0⟩ :=
      loop0_lemma mag (by omega) ob oo lo (splice blk oo pre) lcS m1 hroom0 hposB0 hl1S hl2S hl3S hm1
    have h4A : lcA 4 = some (.int IntTy.u64 lo) := by
      rw [hframe0 4 (by omega) (by omega)]
      simp [lcS, h4]
    have h1A : lcA 1 = some (.ptr ob oo) := by
      rw [hframe0 1 (by omega) (by omega)]
      exact hl1S
    have hiE : EvE Gen.prog ⟨lcA, mA, false⟩
        (.bin .sub (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
        (.int IntTy.u64 ((lo + (lsdDigits mag).length) - 1)) :=
      EvE.bin (evVarAt (m := mA) (ro := false) hl3A) evCast1_u64
        (evalSubU64 (lo + (lsdDigits mag).length) 1 (by omega) (by omega))
    have hset5 := ExS.set (i := 5) hiE
    let lcB := lcA.upd 5 (.int IntTy.u64 ((lo + (lsdDigits mag).length) - 1))
    have hset5' : ExS Gen.prog ⟨lcA, mA, false⟩
        (.set 5 (.bin .sub (some IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
        .normal ⟨lcB, mA, false⟩ := hset5
    have h1B : lcB 1 = some (.ptr ob oo) := by simp [lcB, h1A]
    have h4B : lcB 4 = some (.int IntTy.u64 lo) := by simp [lcB, Locals.upd, h4A]
    have h5B : lcB 5 = some (.int IntTy.u64 ((lo + (lsdDigits mag).length) - 1)) := by simp [lcB]
    have hmA_ob : mA ob = some
        (splice (splice blk oo pre) (oo + lo) ([] ++ lsdDigits mag ++ [])) := by
      rw [hmA_eq]
      simp only [List.nil_append, List.append_nil]
      exact Mem.upd_same _ ob _
    have hcn1 : (lsdDigits mag).length ≤ (lsdDigits mag).length := Nat.le_refl _
    have hR1 : (lsdDigits mag).reverse = [] ++ (lsdDigits mag).reverse ++ [] := by simp
    have hlo1 : lo = lo + ([] : Block).length := by simp
    have hhi1 : ((lo + (lsdDigits mag).length) - 1) + 1 = lo + (lsdDigits mag).length := by omega
    have hroom1 : oo + lo + (([] : Block).length + (lsdDigits mag).length + ([] : Block).length) ≤
        (splice blk oo pre).length := by
      rw [hblk1len]
      omega
    have hpos64_1 : ((lo + (lsdDigits mag).length) - 1) + 1 < 18446744073709551616 := by omega
    obtain ⟨lcC, mB, hl1loop, hmB_eq, hframe1⟩ :=
      loop1_lemma (lsdDigits mag).length lo ob oo (splice blk oo pre) (lsdDigits mag).reverse
        [] (lsdDigits mag) (lsdDigits mag).reverse [] lo ((lo + (lsdDigits mag).length) - 1)
        lcB mA hcn1 hR1 rfl hlo1 hhi1 hroom1 hpos64_1 h1B h4B h5B hmA_ob
    have h1C : lcC 1 = some (.ptr ob oo) := by
      rw [hframe1 1 (by omega) (by omega) (by omega)]
      exact h1B
    have h3C : lcC 3 = some (.int IntTy.u64 (lo + (lsdDigits mag).length)) := by
      rw [hframe1 3 (by omega) (by omega) (by omega)]
      exact hl3A
    have hmB_ob : mB ob = some
        (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse) := by
      rw [hmB_eq]
      exact Mem.upd_same _ ob _
    have hblkBlen : (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse).length = blk.length := by
      apply Eq.trans _ hblk1len
      apply splice_length
      rw [hblk1len, List.length_reverse]
      omega
    have hposEnd : oo + (lo + (lsdDigits mag).length) <
        (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse).length := by
      rw [hblkBlen]
      omega
    have hstoreN := itoaStoreByte h1C hmB_ob hposEnd (by omega : 0 < 256)
      (.var 3) (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (evVarAt (m := mB) (ro := false) h3C)
      (EvE.cast (t := IntTy.i8) (EvE.const (.int IntTy.i32 0)) (by rfl))
    have hstoreN' : ExS Gen.prog ⟨lcC, mB, false⟩
        (.store (.int IntTy.i8) (.index (.var 1) (.var 3) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
        .normal ⟨lcC, mB.upd ob
          (splice (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse)
            (oo + (lo + (lsdDigits mag).length)) [(0 : UInt8)]), false⟩ := by
      simpa using hstoreN
    have hretE : EvE Gen.prog ⟨lcC, mB.upd ob
          (splice (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse)
            (oo + (lo + (lsdDigits mag).length)) [(0 : UInt8)]), false⟩
        (.var 3) (.int IntTy.u64 (lo + (lsdDigits mag).length)) :=
      evVarAt h3C
    have hret := ExS.ret hretE
    have hbodyTail : ExS Gen.prog ⟨lc, m1, false⟩ itoaTailStmt
        (.ret (some (.int IntTy.u64 (lo + (lsdDigits mag).length))))
        ⟨lcC, mB.upd ob (splice (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse)
          (oo + (lo + (lsdDigits mag).length)) [(0 : UInt8)]), false⟩ := by
      rw [itoaTailStmt]
      apply ExS.seq hite
      apply ExS.seq hset3'
      apply ExS.seq hl0
      apply ExS.seq hset5'
      apply ExS.seq hl1loop
      exact ExS.seq hstoreN' hret
    have hlenEq : lo + (lsdDigits mag).length = (itoaBytes u).length := by
      rw [hbytes, List.length_append]
      have hrl : (lsdDigits mag).reverse.length = (lsdDigits mag).length := List.length_reverse
      have hdlen : (decDigits mag).length = (lsdDigits mag).length := by
        rw [← lsdDigits_reverse_eq mag (by omega)]
        exact List.length_reverse
      omega
    have hstate : ExS Gen.prog ⟨lc, m1, false⟩ itoaTailStmt
        (.ret (some (.int IntTy.u64 (itoaBytes u).length)))
        ⟨lcC, mB.upd ob (splice (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse)
          (oo + (lo + (lsdDigits mag).length)) [(0 : UInt8)]), false⟩ := by
      rw [← hlenEq]
      exact hbodyTail
    have hmem : mB.upd ob (splice (splice (splice blk oo pre) (oo + lo) (lsdDigits mag).reverse)
          (oo + (lo + (lsdDigits mag).length)) [(0 : UInt8)]) =
        m1.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) := by
      rw [hmB_eq, Mem.upd_upd, hmA_eq, Mem.upd_upd]
      congr 1
      have hm0 := merge_seg blk pre (lsdDigits mag).reverse oo lo (0 : UInt8) hpreLen (by
        simp only [List.length_reverse]
        omega)
      rw [List.length_reverse] at hm0
      calc
        _ = splice blk oo (pre ++ (lsdDigits mag).reverse ++ [(0 : UInt8)]) := hm0
        _ = splice blk oo (itoaBytes u ++ [(0 : UInt8)]) := by
            rw [lsdDigits_reverse_eq mag (by omega), ← hbytes]
    exact ⟨_, _, hstate, hmem⟩


/-- `tg3json__itoa` (function id 272) starting from a caller frame whose
    locals 0 and 1 hold the `int64_t` argument (bit pattern `u`) and output
    pointer `buf + oo`. It writes `itoaBytes u` followed by a NUL byte at
    `oo` and returns `(itoaBytes u).length` (at most 20). `oo + 22` must fit
    in the destination block. -/
theorem itoa_correct {lc : Locals} {m : Mem} {u ob oo : Nat} {blk : Block}
    (h0 : lc 0 = some (.int IntTy.i64 u)) (h1 : lc 1 = some (.ptr ob oo))
    (hm : m ob = some blk) (hu : u < 18446744073709551616) (hroom : oo + 22 ≤ blk.length) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__itoa.body
      (.ret (some (.int IntTy.u64 (itoaBytes u).length))) ⟨lc', m', false⟩ ∧
      m' = m.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) := by
  obtain ⟨mag, lo, pre, lcP, mP, hinit, hmag, hlo, hpreLen, hbytes, hmP_eq, hl1P, hl2P, hl4P⟩ :=
    itoa_init_correct hu hroom h0 h1 hm
  have hmP_ob : mP ob = some (splice blk oo pre) := by
    rw [hmP_eq]
    exact Mem.upd_same _ _ _
  obtain ⟨lc', m', htail, hmem'⟩ :=
    itoa_tail_correct hmag hlo hpreLen hbytes hroom hl1P hl2P hl4P hmP_ob
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__itoa.body
      (.ret (some (.int IntTy.u64 (itoaBytes u).length))) ⟨lc', m', false⟩ := by
    rw [itoa_body_split]
    exact ExS.seq hinit htail
  refine ⟨lc', m', hbody, ?_⟩
  rw [hmem', hmP_eq, Mem.upd_upd]

/-- Call-statement form of `itoa_correct` for function id 272 with
    destination local `d`. -/
theorem itoa_call_dst {lc : Locals} {m : Mem} {u ob oo d : Nat} {blk : Block} {a0 a1 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.int IntTy.i64 u))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr ob oo))
    (hu : u < 18446744073709551616) (hroom : oo + 22 ≤ blk.length)
    (hm : m ob = some blk) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 272 [a0, a1]) .normal
      ⟨lc.upd d (.int IntTy.u64 (itoaBytes u).length), m', false⟩ ∧
      m' = m.upd ob (splice blk oo (itoaBytes u ++ [(0 : UInt8)])) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1] [.int IntTy.i64 u, .ptr ob oo] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 EvArgs.nil)
  have hf : Gen.prog 272 = some Gen.tg3json__itoa := rfl
  have f0 : frameLocals [0, 1] [.int IntTy.i64 u, .ptr ob oo] 0 = some (.int IntTy.i64 u) := rfl
  have f1 : frameLocals [0, 1] [.int IntTy.i64 u, .ptr ob oo] 1 = some (.ptr ob oo) := rfl
  obtain ⟨lc', m', hbody, hmem'⟩ :=
    itoa_correct (lc := frameLocals [0, 1] [.int IntTy.i64 u, .ptr ob oo]) f0 f1 hm hu hroom
  refine ⟨m', ?_, hmem'⟩
  exact ExS.call_dst hargs hf rfl hbody

end GlTF.C.Proofs
