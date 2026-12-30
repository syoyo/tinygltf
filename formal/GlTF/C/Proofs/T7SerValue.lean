/-
  Functional correctness of `tg3json__stringify_value_ex` (296),
  `tg3json_stringify` (297), `tg3json_stringify_pretty` (298) and
  `tg3json__stringify_result` (299) on the MiniC AST of `Gen.lean`.
-/
import GlTF.C.Proofs.T7SerLeaf
import GlTF.C.Proofs.T7Stack
import GlTF.C.Proofs.T7DtoaTotal

namespace GlTF.C.Proofs

open GlTF GlTF.C GlTF.Json GlTF.C.Gen

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Pure byte bridges -/

theorem decDigits_eq_natDigits (v : Nat) : decDigits v = Write.natDigits v := by
  by_cases h : v < 10
  · rw [decDigits, Write.natDigits]; simp [h]
  · rw [decDigits, Write.natDigits]
    simp only [h, dite_false, ↓reduceIte]
    rw [decDigits_eq_natDigits (v / 10)]
termination_by v
decreasing_by omega

theorem i64_toInt_u (u : Nat) :
    IntTy.i64.toInt u =
      if u < 9223372036854775808 then (u : Int)
      else (u : Int) - 18446744073709551616 := by
  unfold IntTy.toInt
  simp [IntTy.i64, IntTy.modulus]
  split <;> omega

theorem i64_wrap_eq (n : Int) (hlo : -9223372036854775808 ≤ n)
    (hhi : n < 9223372036854775808) :
    IntTy.i64.toInt (IntTy.i64.wrap n) = n ∧
      IntTy.i64.wrap n < 18446744073709551616 := by
  unfold IntTy.wrap
  have hmod : (IntTy.i64.modulus : Int) = 18446744073709551616 := rfl
  rw [hmod]
  have h1 : 0 ≤ n % (18446744073709551616 : Int) := Int.emod_nonneg _ (by decide)
  have h2 : n % (18446744073709551616 : Int) < 18446744073709551616 :=
    Int.emod_lt _ (by decide)
  have hu64 : (n % (18446744073709551616 : Int)).toNat < 18446744073709551616 := by omega
  refine ⟨?_, hu64⟩
  rw [i64_toInt_u]
  split <;> omega

theorem itoaBytes_wrap_int (n : Int) (hlo : -9223372036854775808 ≤ n)
    (hhi : n < 9223372036854775808) :
    itoaBytes (IntTy.i64.wrap n) = Write.intText n := by
  obtain ⟨ht, hu64⟩ := i64_wrap_eq n hlo hhi
  unfold itoaBytes
  rw [i64_toInt_u]
  rw [i64_toInt_u] at ht
  split
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at ht
    rw [decDigits_eq_natDigits]
    have hu_eq : IntTy.i64.wrap n = n.toNat := by omega
    rw [hu_eq]
    cases n with
    | ofNat k => rfl
    | negSucc k => exfalso; omega
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at ht
    have harg : (-(((IntTy.i64.wrap n : Nat) : Int) - 18446744073709551616)).toNat =
      (-n).toNat := by omega
    rw [harg, decDigits_eq_natDigits]
    cases n with
    | ofNat k =>
      exfalso
      change ((IntTy.i64.wrap (Int.ofNat k) : Nat) : Int) - 18446744073709551616 = (k : Int) at ht
      omega
    | negSucc k =>
      have hval : (-(Int.negSucc k)).toNat = k + 1 := by omega
      rw [hval]
      rfl

theorem quoteByte_all : ∀ n : Nat, n < 256 → quoteByte n = Write.escByte n.toUInt8 := by decide

theorem quoteByte_eq_escByte (b : UInt8) : quoteByte b.toNat = Write.escByte b := by
  simpa using quoteByte_all b.toNat b.toNat_lt

theorem quoteBytes_eq (xs : List UInt8) : quoteBytes xs = xs.flatMap Write.escByte := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [quoteBytes, List.flatMap_cons] at ih ⊢
    rw [quoteByte_eq_escByte, ih]

theorem strToken_eq_strText (s : Block) :
    ([34] ++ quoteBytes s ++ [34]) = Write.strText s := by
  unfold Write.strText
  rw [quoteBytes_eq]
  simp [List.append_assoc]

theorem colonSep_eq (ind : Nat) : colonSepBytes ind = Write.colon ind := by
  unfold colonSepBytes Write.colon
  by_cases h : ind = 0
  · simp [h]
  · have h0 : ind > 0 := by omega
    simp [h, h0]

theorem keyColonSuffix_eq (sblk : Block) (so len ind : Nat) (s : Block)
    (h : (sblk.drop so).take len = s) :
    keyColonSuffix sblk so len ind = Write.strText s ++ Write.colon ind := by
  rw [keyColonSuffix, h, strToken_eq_strText, colonSep_eq]

theorem indent_eq_nl (ind d : Nat) : indentBytes ind d = Write.nl ind d := by
  unfold indentBytes Write.nl
  by_cases h : ind = 0 <;> simp [h]

theorem sepSuffix_eq (i ind depth : Nat) :
    sepSuffix i ind depth =
      (if i = 0 then [] else [44]) ++ Write.nl ind (depth + 1) := by
  unfold sepSuffix Write.nl
  by_cases h : ind = 0 <;> simp [h]

theorem sepSuffix_zero (ind depth : Nat) :
    sepSuffix 0 ind depth = Write.nl ind (depth + 1) := by
  simp [sepSuffix_eq]

theorem sepSuffix_pos (i ind depth : Nat) (hi : i ≠ 0) :
    sepSuffix i ind depth = [44] ++ Write.nl ind (depth + 1) := by
  simp [sepSuffix_eq, hi]

theorem sepSuffix_len (i ind depth : Nat) :
    (sepSuffix i ind depth).length =
      (if i = 0 then 0 else 1) + (if ind = 0 then 0 else 1 + ind * (depth + 1)) := by
  by_cases h1 : i = 0 <;> by_cases h2 : ind = 0 <;>
    simp [sepSuffix, h1, h2] <;> omega

theorem closeInner_eq (ind count depth : Nat) (hc : count ≠ 0) :
    closeInner ind count depth = Write.nl ind depth := by
  have hc0 : count > 0 := by omega
  unfold closeInner Write.nl
  by_cases h : ind = 0 <;> simp [h, hc0]

theorem take_len_of_take_succ (sblk k : Block)
    (h : sblk.take (k.length + 1) = k ++ [0]) : sblk.take k.length = k := by
  have h2 := congrArg (List.take k.length) h
  rw [List.take_take] at h2
  rw [Nat.min_eq_left (by omega : k.length ≤ k.length + 1)] at h2
  rw [h2]
  exact List.take_left

theorem splice_prefix_bytes (nblk t : Block) (j : Nat)
    (hroom : t.length + 1 ≤ nblk.length) (hj : j < t.length) :
    (splice (splice nblk 0 t) t.length [(0 : UInt8)])[j]? = t[j]? := by
  have h1 : (splice nblk 0 t).length = nblk.length := splice_length nblk 0 t (by omega)
  rw [splice_getElem? _ t.length _ (by rw [h1]; omega) j]
  rw [ite_eq_left hj]
  rw [splice_getElem? _ 0 t (by omega) j]
  simp [hj]

def realOutBytes (t : Block) : Block :=
  if realTokenNonfiniteByte (realTokenByte (byteAtNat t 0) (byteAtNat t 1)) then
    [110, 117, 108, 108] else t

theorem realOutBytes_eq_renderToken (t : Block) : realOutBytes t = Dtoa.renderToken t := rfl

theorem realOut_of_splice (nblk t : Block) (hpos : 0 < t.length)
    (hroom : t.length + 1 ≤ nblk.length) :
    realTokSuffix (splice (splice nblk 0 t) t.length [(0 : UInt8)]) 0 t.length =
      realOutBytes t := by
  unfold realTokSuffix realOutBytes
  have hb0 : byteAtNat (splice (splice nblk 0 t) t.length [(0 : UInt8)]) 0 =
      byteAtNat t 0 := by
    unfold byteAtNat
    rw [splice_prefix_bytes nblk t 0 hroom (by omega)]
  have hb1 : byteAtNat (splice (splice nblk 0 t) t.length [(0 : UInt8)]) 1 =
      byteAtNat t 1 := by
    unfold byteAtNat
    by_cases h1 : 1 < t.length
    · rw [splice_prefix_bytes nblk t 1 hroom h1]
    · have ht1 : t.length = 1 := by omega
      have h1s : (splice nblk 0 t).length = nblk.length :=
        splice_length nblk 0 t (by omega)
      rw [splice_getElem? _ t.length _ (by rw [h1s]; omega) 1]
      simp [h1, ht1]
  rw [hb0, hb1]
  congr 1
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.drop_zero]
  by_cases hj : j < t.length
  · simp only [hj, ↓reduceIte]
    exact splice_prefix_bytes nblk t j hroom hj
  · simp [hj, List.getElem?_eq_none (by omega : t.length ≤ j)]

def realCovered (table : Block) (x : Binary64) : Bool :=
  decide (x.exp < 2048 ∧ x.mant < 2^52) && (dtoaFind table (b64Bits x)).isSome

def RealOracle (oblk : Block) (fmt : Binary64 → Block) : Prop :=
  ∀ x : Binary64, ∃ t : Block,
    dtoaFind oblk (b64Bits x) = some t ∧
    b64Bits x < 18446744073709551616 ∧
    0 < t.length ∧ t.length + 1 ≤ 64 ∧
    (∀ k (hk : k < t.length), t[k]'hk ≠ 0) ∧
    realOutBytes t = fmt x

def RealOracleCovered (oblk : Block) (fmt : Binary64 → Block) : Prop :=
  ∀ x : Binary64, realCovered oblk x → ∃ t : Block,
    dtoaFind oblk (b64Bits x) = some t ∧
    b64Bits x < 18446744073709551616 ∧
    0 < t.length ∧ t.length + 1 ≤ 64 ∧
    (∀ k (hk : k < t.length), t[k]'hk ≠ 0) ∧
    realOutBytes t = fmt x

mutual
def IntFit : Value → Bool
  | .int n => decide (-9223372036854775808 ≤ n ∧ n < 9223372036854775808)
  | .real x => decide (x.exp < 2048 ∧ x.mant < 2 ^ 52)
  | .array vs => IntFitList vs
  | .object es => IntFitEntries es
  | _ => true
def IntFitList : List Value → Bool
  | [] => true
  | v :: vs => IntFit v && IntFitList vs
def IntFitEntries : List (Bytes × Value) → Bool
  | [] => true
  | (_, v) :: es => IntFit v && IntFitEntries es
end

theorem intFit_int {n : Int} (h : IntFit (.int n) = true) :
    -9223372036854775808 ≤ n ∧ n < 9223372036854775808 := by
  simpa [IntFit] using h

theorem intFit_real {x : Binary64} (h : IntFit (.real x) = true) :
    x.exp < 2048 ∧ x.mant < 2 ^ 52 := by
  simpa [IntFit] using h

theorem b64Bits_lt_of_fits {x : Binary64} (h : x.exp < 2048 ∧ x.mant < 2 ^ 52) :
    b64Bits x < 18446744073709551616 := by
  obtain ⟨he, hm⟩ := h
  unfold b64Bits
  cases x.sign <;> simp <;> omega

theorem intFitList_get {vs : List Value} (h : IntFitList vs = true)
    (i : Nat) (hi : i < vs.length) : IntFit vs[i] = true := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [IntFitList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j => exact ih h.2 j (by simpa using hi)

theorem intFitEntries_get {es : List (Bytes × Value)} (h : IntFitEntries es = true)
    (i : Nat) (hi : i < es.length) : IntFit es[i].2 = true := by
  induction es generalizing i with
  | nil => simp at hi
  | cons kv rest ih =>
    simp only [IntFitEntries, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j => exact ih h.2 j (by simpa using hi)

/-! ### Emitted byte totals for loops -/

def arrEmit (fmt : Binary64 → Block) (ind d : Nat) : Nat → List Value → Block
  | _, [] => []
  | i, v :: vs =>
    sepSuffix i ind d ++ Write.dump fmt ind (d + 1) v ++ arrEmit fmt ind d (i + 1) vs

def objEmit (fmt : Binary64 → Block) (ind d : Nat) : Nat → List (Bytes × Value) → Block
  | _, [] => []
  | i, kv :: es =>
    sepSuffix i ind d ++ Write.strText kv.1 ++ Write.colon ind ++
      Write.dump fmt ind (d + 1) kv.2 ++ objEmit fmt ind d (i + 1) es

/-- Loop output from index `i` on the remaining elements `vs`. -/
def arrEmitFrom (fmt : Binary64 → Block) (ind d : Nat) (i : Nat) (vs : List Value) : Block :=
  arrEmit fmt ind d i vs

theorem arrEmit_close (fmt : Binary64 → Block) (ind d count : Nat) (hc : count ≠ 0) :
    ∀ (vs : List Value) (i : Nat), i ≠ 0 →
      arrEmit fmt ind d i vs ++ (closeInner ind count d ++ [93]) =
        Write.dumpItems fmt ind d vs := by
  intro vs
  induction vs with
  | nil =>
    intro i hi
    simp only [arrEmit, List.nil_append, closeInner_eq ind count d hc, Write.dumpItems, List.nil_append]
  | cons v vs ih =>
    intro i hi
    simp only [arrEmit, sepSuffix_eq, hi, ↓reduceIte, Write.dumpItems,
      ih (i + 1) (by omega), List.cons_append, List.nil_append, List.append_assoc]

theorem objEmit_close (fmt : Binary64 → Block) (ind d count : Nat) (hc : count ≠ 0) :
    ∀ (es : List (Bytes × Value)) (i : Nat), i ≠ 0 →
      objEmit fmt ind d i es ++ (closeInner ind count d ++ [125]) =
        Write.dumpMembers fmt ind d es := by
  intro es
  induction es with
  | nil =>
    intro i hi
    simp only [objEmit, List.nil_append, closeInner_eq ind count d hc, Write.dumpMembers, List.nil_append]
  | cons kv es ih =>
    intro i hi
    simp only [objEmit, sepSuffix_eq, hi, ↓reduceIte, Write.dumpMembers,
      ih (i + 1) (by omega), List.cons_append, List.nil_append, List.append_assoc]

theorem array_nil_bytes (fmt : Binary64 → Block) (ind d : Nat) :
    ([91] ++ ([] ++ (closeInner ind 0 d ++ [93]))) = Write.dump fmt ind d (.array []) := by
  simp [closeInner, Write.dump]

theorem object_nil_bytes (fmt : Binary64 → Block) (ind d : Nat) :
    ([123] ++ ([] ++ (closeInner ind 0 d ++ [125]))) = Write.dump fmt ind d (.object []) := by
  simp [closeInner, Write.dump]

theorem array_cons_bytes (fmt : Binary64 → Block) (ind d : Nat) (v : Value)
    (vs : List Value) :
    ([91] ++ (arrEmit fmt ind d 0 (v :: vs) ++
      (closeInner ind (v :: vs).length d ++ [93]))) =
      Write.dump fmt ind d (.array (v :: vs)) := by
  have h := arrEmit_close fmt ind d (v :: vs).length (by simp) vs 1 (by omega)
  have h10 : sepSuffix 0 ind d = Write.nl ind (d + 1) := by simp [sepSuffix_eq]
  have e1 : arrEmit fmt ind d 0 (v :: vs) ++ (closeInner ind (v :: vs).length d ++ [93]) =
      Write.nl ind (d + 1) ++ Write.dump fmt ind (d + 1) v ++ Write.dumpItems fmt ind d vs := by
    show (sepSuffix 0 ind d ++ Write.dump fmt ind (d + 1) v ++ arrEmit fmt ind d (0 + 1) vs) ++
        (closeInner ind (v :: vs).length d ++ [93]) = _
    simp only [h10, Nat.zero_add, List.append_assoc] at h ⊢
    rw [h]
  rw [e1]
  simp only [Write.dump]
  rw [List.cons_append]
  simp [List.append_assoc]

theorem obj_cons_bytes (fmt : Binary64 → Block) (ind d : Nat) (k : Block) (v : Value)
    (es : List (Bytes × Value)) :
    ([123] ++ (objEmit fmt ind d 0 ((k, v) :: es) ++
      (closeInner ind ((k, v) :: es).length d ++ [125]))) =
      Write.dump fmt ind d (.object ((k, v) :: es)) := by
  have h := objEmit_close fmt ind d ((k, v) :: es).length (by simp) es 1 (by omega)
  have h10 : sepSuffix 0 ind d = Write.nl ind (d + 1) := by simp [sepSuffix_eq]
  have e1 : objEmit fmt ind d 0 ((k, v) :: es) ++ (closeInner ind ((k, v) :: es).length d ++ [125]) =
      Write.nl ind (d + 1) ++ Write.strText k ++ Write.colon ind ++ Write.dump fmt ind (d + 1) v ++
        Write.dumpMembers fmt ind d es := by
    show (sepSuffix 0 ind d ++ Write.strText k ++ Write.colon ind ++
        Write.dump fmt ind (d + 1) v ++ objEmit fmt ind d (0 + 1) es) ++
        (closeInner ind ((k, v) :: es).length d ++ [125]) = _
    simp only [h10, Nat.zero_add, List.append_assoc] at h ⊢
    rw [h]
  rw [e1]
  simp only [Write.dump]
  simp [List.cons_append, List.append_assoc]

/-! ### Fixed serializer context -/

structure SerCtx (m0 : Mem) (b nn : Nat) (S : Nat → Prop) : Type where
  fmt : Binary64 → Block
  frame : SerFrame m0 b nn S
  lit0 : m0 4096 = some Gen.literals
  litS : S 4096
  fmt_canon : fmt = Dtoa.canonicalFmt
  depth : Nat
  stack0 : StackPrefix m0 depth
  slot_b : b = stackSlot depth
  slot_nn : nn = stackSlot (depth + 1)
  room : depth + 7 ≤ 65536

theorem SerCtx.stack_prefix {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    (ctx : SerCtx m0 b nn S) (hs : BufState m0 m b nn S text) :
    StackPrefix m (ctx.depth + 2) := by
  refine ⟨by have := ctx.room; omega, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < ctx.depth
    · have hsome := ctx.stack0.used i hlt
      have hsb : stackSlot i ≠ b := by rw [ctx.slot_b]; unfold stackSlot; omega
      have hsn : stackSlot i ≠ nn := by rw [ctx.slot_nn]; unfold stackSlot; omega
      have hb := stackSlot_bounds (i := i) (by have := ctx.room; omega)
      have heq := hs.stack_eq (stackSlot i) hb.1 hb.2.1 hsb hsn
      rw [heq]; exact hsome
    · have hcases : i = ctx.depth ∨ i = ctx.depth + 1 := by omega
      rcases hcases with rfl | rfl
      · obtain ⟨blk, ptr, cap, hw, ht, hxo⟩ := hs.holds
        have hmlive : m (stackSlot ctx.depth) = some blk :=
          (congrArg m ctx.slot_b).symm.trans hw.live
        simp [hmlive]
      · obtain ⟨nb, hnb, hlen⟩ := hs.nn_blk
        have hmn : m (stackSlot (ctx.depth + 1)) = some nb :=
          (congrArg m ctx.slot_nn).symm.trans hnb
        simp [hmn]
  · intro i hi hi65536
    have hsb : stackSlot i ≠ b := by rw [ctx.slot_b]; unfold stackSlot; omega
    have hsn : stackSlot i ≠ nn := by rw [ctx.slot_nn]; unfold stackSlot; omega
    have hb := stackSlot_bounds hi65536
    have heq := hs.stack_eq (stackSlot i) hb.1 hb.2.1 hsb hsn
    rw [heq]
    exact ctx.stack0.free i (by omega) hi65536

theorem SerCtx.lit_at {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    (ctx : SerCtx m0 b nn S) (hs : BufState m0 m b nn S text) :
    m 4096 = some Gen.literals := by
  rw [hs.frame 4096 ctx.litS]; exact ctx.lit0

theorem SerCtx.litS_or_nn {m0 : Mem} {b nn : Nat} {S : Nat → Prop}
    (ctx : SerCtx m0 b nn S) : S 4096 ∨ 4096 = nn := Or.inl ctx.litS

theorem write_sep_indent_call {lc : Locals} {m m0 : Mem} {b nn i ind depth d : Nat}
    {S : Nat → Prop} {text : Block} {a0 a1 a2 a3 : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.int IntTy.u64 i))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 ind))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.int IntTy.i32 depth))
    (hs : BufState m0 m b nn S text) (hi : i < 18446744073709551616)
    (hind : ind < 2147483648) (hdepth1 : depth + 1 < 2147483648)
    (hprod : ind * (depth + 1) < 2147483648)
    (hn : text.length + (if i = 0 then 0 else 1) +
      (if ind = 0 then 0 else 1 + ind * (depth + 1)) + 16 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 283 [a0, a1, a2, a3]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text (sepSuffix i ind depth) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3]
      [.ptr b 0, .int IntTy.u64 i, .int IntTy.i32 ind, .int IntTy.i32 depth] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 EvArgs.nil)))
  have hfid : Gen.prog 283 = some Gen.tg3json__write_sep_indent := rfl
  obtain ⟨r, lcb, out, hb, hp⟩ := write_sep_indent_body
    (lc := frameLocals [0, 1, 2, 3]
      [.ptr b 0, .int IntTy.u64 i, .int IntTy.i32 ind, .int IntTy.i32 depth])
    hf (by rfl) (by rfl) (by rfl) (by rfl) hs hi hind hdepth1 hprod hn
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

theorem evSerLoadCount {lc : Locals} {m : Mem} {vb vo : Nat} {blk : Block} {count : Nat}
    (h1 : lc 1 = some (.ptr vb vo)) (hmb : m vb = some blk) (hlen : vo + 24 ≤ blk.length)
    (hcnt : Fld blk (vo + 16) count) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))
      (.int IntTy.u64 count) := by
  have hf1 := fldPtr (ro := false) (evVarAt h1) hmb (by omega : vo + 8 ≤ blk.length)
  have hf2 := fldPtr (ro := false) hf1 hmb (by omega : vo + 8 + 0 ≤ blk.length)
  have hf3 := fldPtr (ro := false) hf2 hmb (by omega : vo + 8 + 0 + 8 ≤ blk.length)
  have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.field (.var 1) 8) 0) 8)
      (.ptr vb (vo + 16)) := by simpa using hf3
  exact loadU64Fld hf hmb hcnt

theorem evSerLoadItemsPtr {lc : Locals} {m : Mem} {vb vo ab : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr vb vo)) (hmb : m vb = some blk) (hlen : vo + 24 ≤ blk.length)
    (hf8 : Fld blk (vo + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.ptr ab 0) := by
  have hf1 := fldPtr (ro := false) (evVarAt h1) hmb (by omega : vo + 8 ≤ blk.length)
  have hf2 := fldPtr (ro := false) hf1 hmb (by omega : vo + 8 + 0 ≤ blk.length)
  have hf3 := fldPtr (ro := false) hf2 hmb (by omega : vo + 8 + 0 + 0 ≤ blk.length)
  have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.field (.var 1) 8) 0) 0)
      (.ptr vb (vo + 8)) := by simpa using hf3
  have hl := loadPtrFld hf hmb hf8
  rw [ptrUnpack_pack0' hab] at hl
  exact hl

theorem evSerLoopCond {lc : Locals} {m : Mem} {vb vo : Nat} {blk : Block} {count i : Nat}
    (h1 : lc 1 = some (.ptr vb vo)) (h5 : lc 5 = some (.int IntTy.u64 i))
    (hmb : m vb = some blk) (hlen : vo + 24 ≤ blk.length)
    (hcnt : Fld blk (vo + 16) count) (hi64 : i < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .lt (some IntTy.u64) (.var 5)
        (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)))
      (boolVal (decide (i < count))) :=
  EvE.bin (evVarAt h5) (evSerLoadCount h1 hmb hlen hcnt)
    (evalBin_lt_u64 i count hi64 hcnt.2.2)

theorem evSerItemsIdx {lc : Locals} {m : Mem} {vb vo ab i : Nat} {blk ablk : Block}
    (h1 : lc 1 = some (.ptr vb vo)) (h5 : lc 5 = some (.int IntTy.u64 i))
    (hmb : m vb = some blk) (hlen : vo + 24 ≤ blk.length)
    (hf8 : Fld blk (vo + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967296)
    (hmab : m ab = some ablk) (hial : i * 24 ≤ ablk.length) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24)
      (.ptr ab (i * 24)) := by
  have hitems := evSerLoadItemsPtr h1 hmb hlen hf8 hab
  refine EvE.index hitems (EvE.var h5) ?_
  simp only [IntTy.u64, IntTy.signed, Bool.false_eq_true, ite_false]
  simp [ptrAddN, hmab, hial]

theorem evSerLoop1EntryPtr {lc : Locals} {m : Mem} {vb vo ab i off : Nat} {blk ablk : Block}
    (h1 : lc 1 = some (.ptr vb vo)) (h5 : lc 5 = some (.int IntTy.u64 i))
    (hmb : m vb = some blk) (hlen : vo + 24 ≤ blk.length)
    (hf8 : Fld blk (vo + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967296)
    (hmab : m ab = some ablk) (hial : i * 24 + off + 8 ≤ ablk.length) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) off)
      (.ptr ab (i * 24 + off)) := by
  have hidx := evSerItemsIdx h1 h5 hmb hlen hf8 hab hmab (by omega)
  exact fldPtr (ro := false) hidx hmab (by omega)

theorem evDtoaLen {lc : Locals} {m : Mem} {nn tlen : Nat}
    (h7 : lc 7 = some (.ptr nn tlen)) (h4 : lc 4 = some (.ptr nn 0))
    (ht : tlen < 9223372036854775808) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.bin .sub none (.var 7) (.var 4))) (.int IntTy.u64 tlen) := by
  have hsub : evalBin .sub none (.ptr nn tlen) (.ptr nn 0) =
      .ok (.int IntTy.i64 (IntTy.i64.wrap ((tlen : Int) - 0))) := by
    simp [evalBin, isPtr, ptrDiff, IntTy.i64]
  have hb : EvE Gen.prog ⟨lc, m, false⟩ _ _ :=
    EvE.bin (evVarAt (m := m) (ro := false) h7) (evVarAt (m := m) (ro := false) h4) hsub
  have hw : IntTy.i64.wrap ((tlen : Int) - 0) = tlen := by
    unfold IntTy.wrap
    have hm : (IntTy.i64.modulus : Int) = 18446744073709551616 := rfl
    rw [hm, Int.sub_zero, Int.emod_eq_of_lt (by omega : (0:Int) ≤ tlen) (by omega)]
    omega
  refine EvE.cast hb ?_
  rw [hw]
  simp [evalCast, IntTy.u64, IntTy.i64, IntTy.toInt, IntTy.modulus, IntTy.wrap,
    show ¬ (tlen ≥ 2 ^ 63) by omega,
    Int.emod_eq_of_lt (by omega : (0:Int) ≤ tlen) (by omega : (tlen:Int) < 18446744073709551616)]

theorem ptrUnpack_zero : ptrUnpack 0 = .null := rfl

theorem tagEqU32_ser {lc : Locals} {m : Mem} {b o tag t j : Nat} {blk : Block}
    (hj : lc j = some (.ptr b o)) (hm : m b = some blk) (hf : Fld32 blk o tag)
    (ht : t < 4294967296) (bt : Bool) (hdec : (decide (tag = t)) = bt) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.bin .eq (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var j) 0)))
        (.const (.int IntTy.u32 t))) (boolVal bt) := by
  have h := tagEqU32 (j := j) (ro := false) hj hm hf ht
  rw [hdec] at h
  exact h

theorem arrEmit_prefix_step (fmt : Binary64 → Block) (ind d : Nat) :
    ∀ (i : Nat) (vs : List Value) (s : Nat) (hi : i < vs.length),
      arrEmit fmt ind d s (vs.take i) ++
          (sepSuffix (s + i) ind d ++ Write.dump fmt ind (d + 1) (vs[i]'hi)) =
        arrEmit fmt ind d s (vs.take (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro vs s hi
    cases vs with
    | nil => simp at hi
    | cons v vs => simp [arrEmit, sepSuffix, List.append_assoc]
  | succ j ih =>
    intro vs s hi
    cases vs with
    | nil => simp at hi
    | cons v vs =>
      have hj : j < vs.length := by simpa using hi
      have h1 := ih vs (s + 1) hj
      simp only [List.take_succ_cons, arrEmit, List.getElem_cons_succ, List.append_assoc] at h1 ⊢
      rw [show (s + (j + 1)) = (s + 1 + j) by omega] at *
      rw [h1]

theorem objEmit_prefix_step (fmt : Binary64 → Block) (ind d : Nat) :
    ∀ (i : Nat) (es : List (Bytes × Value)) (s : Nat) (hi : i < es.length),
      objEmit fmt ind d s (es.take i) ++
          (sepSuffix (s + i) ind d ++ (Write.strText (es[i]'hi).1 ++ (Write.colon ind ++
            Write.dump fmt ind (d + 1) (es[i]'hi).2))) =
        objEmit fmt ind d s (es.take (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro es s hi
    cases es with
    | nil => simp at hi
    | cons kv es => simp [objEmit, sepSuffix, List.append_assoc]
  | succ j ih =>
    intro es s hi
    cases es with
    | nil => simp at hi
    | cons kv es =>
      have hj : j < es.length := by simpa using hi
      have h1 := ih es (s + 1) hj
      simp only [List.take_succ_cons, objEmit, List.getElem_cons_succ, List.append_assoc] at h1 ⊢
      rw [show (s + (j + 1)) = (s + 1 + j) by omega] at *
      rw [h1]

theorem arrEmit_full_bound (fmt : Binary64 → Block) (ind d : Nat) (vs : List Value) :
    (arrEmit fmt ind d 0 vs).length + 1 ≤ (Write.dump fmt ind d (.array vs)).length := by
  cases vs with
  | nil => simp [arrEmit, Write.dump]
  | cons v vs =>
    have h := congrArg List.length (array_cons_bytes fmt ind d v vs)
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega

theorem objEmit_full_bound (fmt : Binary64 → Block) (ind d : Nat) (es : List (Bytes × Value)) :
    (objEmit fmt ind d 0 es).length + 1 ≤ (Write.dump fmt ind d (.object es)).length := by
  cases es with
  | nil => simp [objEmit, Write.dump]
  | cons kv es =>
    obtain ⟨k, v⟩ := kv
    have h := congrArg List.length (obj_cons_bytes fmt ind d k v es)
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega

theorem arrEmit_take_le (fmt : Binary64 → Block) (ind d : Nat) :
    ∀ (s : Nat) (vs : List Value) (i : Nat), i ≤ vs.length →
      (arrEmit fmt ind d s (vs.take i)).length ≤ (arrEmit fmt ind d s vs).length := by
  intro s vs i
  induction i generalizing vs s with
  | zero => intro hi; simp [arrEmit]
  | succ j ih =>
    intro hi
    cases vs with
    | nil => simp at hi
    | cons v vs =>
      have h := ih (s + 1) vs (by simpa using hi)
      simp only [List.take_succ_cons, arrEmit, List.length_append]
      omega

theorem objEmit_take_le (fmt : Binary64 → Block) (ind d : Nat) :
    ∀ (s : Nat) (es : List (Bytes × Value)) (i : Nat), i ≤ es.length →
      (objEmit fmt ind d s (es.take i)).length ≤ (objEmit fmt ind d s es).length := by
  intro s es i
  induction i generalizing es s with
  | zero => intro hi; simp [objEmit]
  | succ j ih =>
    intro hi
    cases es with
    | nil => simp at hi
    | cons kv es =>
      have h := ih (s + 1) es (by simpa using hi)
      simp only [List.take_succ_cons, objEmit, List.length_append]
      omega

theorem vfValRank_pos (v : Value) : 0 < vfValRank v := by
  cases v <;> simp [vfValRank] <;> omega

theorem vfRank_lt_list (vs : List Value) (i : Nat) (hi : i < vs.length) :
    vfValRank (vs[i]'hi) < vfListRank vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero, vfListRank]; omega
    | succ j =>
      have h := ih j (by simpa using hi)
      simp only [List.getElem_cons_succ, vfListRank]
      omega

theorem vfRank_lt_entries (es : List (Bytes × Value)) (i : Nat) (hi : i < es.length) :
    vfValRank (es[i].2) < vfObjRank es := by
  induction es generalizing i with
  | nil => simp at hi
  | cons kv es ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero, vfObjRank]; omega
    | succ j =>
      have h := ih j (by simpa using hi)
      simp only [List.getElem_cons_succ, vfObjRank]
      omega


theorem lit_null_eq (fmt : Binary64 → Block) (ind d : Nat) :
    litTokenBytes 0 0 = Write.dump fmt ind d .null := by rfl

theorem lit_bool_eq (fmt : Binary64 → Block) (ind d : Nat) (b : Bool) :
    litTokenBytes 1 (if b then 1 else 0) = Write.dump fmt ind d (.bool b) := by
  cases b <;> rfl

theorem evSerU8FieldPtr {lc : Locals} {m : Mem} {vb o : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr vb o)) (hm : m vb = some blk) (hlen : o + 24 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var 1) 8) 0) (.ptr vb (o + 8)) := by
  have hf1 := fldPtr (ro := false) (evVarAt h1) hm (by omega : o + 8 ≤ blk.length)
  have hf2 := fldPtr (ro := false) hf1 hm (by omega : o + 8 + 0 ≤ blk.length)
  simpa using hf2

theorem evSerO8Ptr {lc : Locals} {m : Mem} {vb o p : Nat} {blk : Block}
    (h1 : lc 1 = some (.ptr vb o)) (hm : m vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) p) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (ptrUnpack p) := by
  have hf1 := fldPtr (ro := false) (evVarAt h1) hm (by omega : o + 8 ≤ blk.length)
  have hf2 := fldPtr (ro := false) hf1 hm (by omega : o + 8 + 0 ≤ blk.length)
  have hf3 := fldPtr (ro := false) hf2 hm (by omega : o + 8 + 0 + 0 ≤ blk.length)
  have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.field (.var 1) 8) 0) 0)
      (.ptr vb (o + 8)) := by simpa using hf3
  exact loadPtrFld hf hm hf8

theorem evSerLoop1LoadPtr {lc : Locals} {m : Mem} {vb o ab i off p : Nat} {blk ablk : Block}
    (h1 : lc 1 = some (.ptr vb o)) (h5 : lc 5 = some (.int IntTy.u64 i))
    (hmb : m vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967296)
    (hmab : m ab = some ablk) (hfld : Fld ablk (i * 24 + off) p) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load .ptr (.field
        (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) off))
      (ptrUnpack p) := by
  have he := evSerLoop1EntryPtr h1 h5 hmb hlen hf8 hab hmab hfld.1
  exact loadPtrFld he hmab hfld

theorem evSerLoop1LoadU64 {lc : Locals} {m : Mem} {vb o ab i off cnt : Nat} {blk ablk : Block}
    (h1 : lc 1 = some (.ptr vb o)) (h5 : lc 5 = some (.int IntTy.u64 i))
    (hmb : m vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hab : ab < 4294967296)
    (hmab : m ab = some ablk) (hfld : Fld ablk (i * 24 + off) cnt) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int IntTy.u64) (.field
        (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) off))
      (.int IntTy.u64 cnt) := by
  have he := evSerLoop1EntryPtr h1 h5 hmb hlen hf8 hab hmab hfld.1
  exact loadU64Fld he hmab hfld

theorem prod_small {ind d : Nat} (hind : ind < 32768) (hd : d < 32768) :
    ind * d < 2147483648 := by
  have h : ind * d ≤ 32767 * 32767 := Nat.mul_le_mul (by omega) (by omega)
  omega

def BodyIH296 (m0 : Mem) (b nn : Nat) (S : Nat → Prop) (ctx : SerCtx m0 b nn S) (R : Nat) : Prop :=
  ∀ {lc : Locals} {m : Mem} {vb o v ids ind depth text},
    lc 0 = some (.ptr b 0) → lc 1 = some (.ptr vb o) →
    lc 2 = some (.int IntTy.i32 ind) → lc 3 = some (.int IntTy.i32 depth) →
    lc 4 = some (.ptr nn 0) →
    BufState m0 m b nn S text →
    ValAt m0 vb o v ids → (∀ x ∈ ids, S x) → S vb →
    IntFit v = true →
    ind < 32768 → depth + vfValRank v < 32768 →
    (text ++ Write.dump ctx.fmt ind depth v).length + 1048576 < 18446744073709551616 →
    vfValRank v < R →
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex.body (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth v) r

theorem loopCondBrk {p : Prog} {s : State} {c : Expr} {body : Stmt}
    (hc : EvE p s c (boolVal false)) :
    ExS p s (.ite c body .brk) .brk s := ExS.ite hc (truthy_boolVal false) ExS.brk

def loopBT0 : Stmt :=
  (.seq (.call (some 6) 283 [(.var 0), (.var 5), (.var 2), (.var 3)])
    (.seq (.ite (.un .lnot IntTy.i32 (.var 6))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq (.call (some 6) 296 [(.var 0),
        (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24),
        (.var 2),
        (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))),
        (.var 4)])
        (.ite (.un .lnot IntTy.i32 (.var 6))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip))))

theorem loopBT0_eq : loopBT0 =
    (match Gen.tg3json__stringify_value_ex_loop0 with
     | .loop (.ite _ b _) _ => b
     | _ => .skip) := rfl

theorem serLoop0Spec {m0 : Mem} {b nn ab : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {R vb o : Nat} {blk ablk : Block} {vs : List Value} {vids : List Nat}
    (ih296 : BodyIH296 m0 b nn S ctx R)
    (hab : ab < 4294967296) (habS : vs ≠ [] → S ab)
    (hm0 : m0 vb = some blk) (hSvb : S vb) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hcnt : Fld blk (o + 16) vs.length)
    (hmab0 : vs ≠ [] → m0 ab = some ablk) (halen : 24 * vs.length ≤ ablk.length)
    (hl : ValListAt m0 ab 0 vs vids) (hSids : ∀ x ∈ vids, S x)
    (hfit : IntFitList vs = true)
    {ind depth : Nat} (text : Block) (hind : ind < 32768) (hdepth1 : depth + 1 < 32768)
    (hbudChild : ∀ i (hi : i < vs.length), depth + 1 + vfValRank (vs[i]'hi) < 32768)
    (hrankChild : ∀ i (hi : i < vs.length), vfValRank (vs[i]'hi) < R)
    (hroomFull : (text ++ Write.dump ctx.fmt ind depth (.array vs)).length + 1048576 <
      18446744073709551616) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem), i ≤ vs.length → vs.length - i ≤ fuel →
    lc 0 = some (.ptr b 0) → lc 1 = some (.ptr vb o) →
    lc 2 = some (.int IntTy.i32 ind) → lc 3 = some (.int IntTy.i32 depth) →
    lc 4 = some (.ptr nn 0) → lc 5 = some (.int IntTy.u64 i) →
    BufState m0 m b nn S (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)) →
    ∃ (lcb : Locals) (out : Mem) (r : Outcome),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop0 r ⟨lcb, out, false⟩ ∧
      ((r = .normal ∧ lcb 0 = some (.ptr b 0) ∧ lcb 1 = some (.ptr vb o) ∧
          lcb 2 = some (.int IntTy.i32 ind) ∧ lcb 3 = some (.int IntTy.i32 depth) ∧
          lcb 4 = some (.ptr nn 0) ∧
          BufState m0 out b nn S (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 vs)) ∨
       (r = .ret (some (.int IntTy.i32 0))) ∧ ∃ outText, BufState m0 out b nn S outText) := by
  have hprod1 : ind * (depth + 1) < 2147483648 := prod_small hind hdepth1
  have hdepth0 : depth < 32768 := by omega
  have hcntu64 : vs.length < 18446744073709551616 := hcnt.2.2
  have hfullLen : (Write.dump ctx.fmt ind depth (.array vs)).length =
      (Write.dump ctx.fmt ind depth (.array vs)).length := rfl
  have loop_eq : Gen.tg3json__stringify_value_ex_loop0 =
      .loop (.ite (.bin .lt (some IntTy.u64) (.var 5)
        (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT0 .brk)
        (.set 5 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
          (.const (.int IntTy.u64 1))))) := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m hi hfuel h0 h1 h2 h3 h4 h5 hs
    have hiEq : i = vs.length := by omega
    subst hiEq
    have hcf := evSerLoopCond (m := m) h1 h5 (by rw [hs.frame vb hSvb]; exact hm0) hlen hcnt (by omega)
    rw [decide_eq_false (by omega : ¬ vs.length < vs.length)] at hcf
    rw [loop_eq]
    refine ⟨lc, m, .normal, ExS.loop_brk (loopCondBrk hcf), Or.inl ⟨rfl, h0, h1, h2, h3, h4, ?_⟩⟩
    simpa [List.take_length] using hs
  | succ fuel ihFuel =>
    intro i lc m hi hfuel h0 h1 h2 h3 h4 h5 hs
    by_cases hiEq : i = vs.length
    · subst hiEq
      have hcf := evSerLoopCond (m := m) h1 h5 (by rw [hs.frame vb hSvb]; exact hm0) hlen hcnt (by omega)
      rw [decide_eq_false (by omega : ¬ vs.length < vs.length)] at hcf
      rw [loop_eq]
      refine ⟨lc, m, .normal, ExS.loop_brk (loopCondBrk hcf), Or.inl ⟨rfl, h0, h1, h2, h3, h4, ?_⟩⟩
      simpa [List.take_length] using hs
    · have hiLt : i < vs.length := by omega
      have hne : vs ≠ [] := by intro h; simp [h] at hiLt
      have hi64 : i < 18446744073709551616 := by omega
      have hstepOk := arrEmit_prefix_step ctx.fmt ind depth i vs 0 hiLt
      rw [Nat.zero_add] at hstepOk
      have hLstep := congrArg List.length hstepOk
      simp only [List.length_append] at hLstep
      have hle1 := arrEmit_take_le ctx.fmt ind depth 0 vs (i + 1) (by omega)
      have hle2 := arrEmit_full_bound ctx.fmt ind depth vs
      have hsl := sepSuffix_len i ind depth
      have hcurLen : (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)).length =
          text.length + 1 + (arrEmit ctx.fmt ind depth 0 (vs.take i)).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hmB : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
      have hct : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some IntTy.u64) (.var 5)
            (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)))
          (boolVal true) := by
        have h := evSerLoopCond h1 h5 hmB hlen hcnt hi64
        simpa [hiLt] using h
      have hn283 : (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)).length +
          ((if i = 0 then 0 else 1) + (if ind = 0 then 0 else 1 + ind * (depth + 1))) + 16 <
          18446744073709551616 := by
        rw [← hsl]
        simp only [List.length_append] at hroomFull
        omega
      obtain ⟨r, m1, h283, hp283⟩ := write_sep_indent_call (d := 6) ctx.frame
        (evVarAt h0) (evVarAt h5) (evVarAt h2) (evVarAt h3) hs hi64 (by omega) (by omega) hprod1 (by have h := hn283; omega)
      have hroomC : (((text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)) ++
          sepSuffix i ind depth) ++ Write.dump ctx.fmt ind (depth + 1) (vs[i]'hiLt)).length +
          1048576 < 18446744073709551616 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hroomFull ⊢
        omega
      rcases hp283 with ⟨hrA, hsA⟩ | ⟨hrB, outTextA, hsA⟩
      · subst hrA
        have h1A : (lc.upd 6 (.int IntTy.i32 1)) 1 = some (.ptr vb o) := by simp [Locals.upd, h1]
        have h5A : (lc.upd 6 (.int IntTy.i32 1)) 5 = some (.int IntTy.u64 i) := by simp [Locals.upd, h5]
        have h0A : (lc.upd 6 (.int IntTy.i32 1)) 0 = some (.ptr b 0) := by simp [Locals.upd, h0]
        have h2A : (lc.upd 6 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 ind) := by simp [Locals.upd, h2]
        have h3A : (lc.upd 6 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 depth) := by simp [Locals.upd, h3]
        have h4A : (lc.upd 6 (.int IntTy.i32 1)) 4 = some (.ptr nn 0) := by simp [Locals.upd, h4]
        have h6A : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
        have hgA := (guardNotOk (m := m1) h6A (Or.inr (by rfl))).1 rfl
        have hmA : m1 vb = some blk := by rw [hsA.frame vb hSvb]; exact hm0
        have hmabA : m1 ab = some ablk := by rw [hsA.frame ab (habS hne)]; exact hmab0 hne
        have hidx := evSerItemsIdx h1A h5A hmA hlen hf8 hab hmabA (by omega : i * 24 ≤ ablk.length)
        obtain ⟨cids, hcVal, hcSub⟩ := valListAt_get hl (List.getElem?_eq_getElem hiLt)
        have hcVal' : ValAt m0 ab (i * 24) (vs[i]'hiLt) cids := by
          rw [show 0 + 24 * i = i * 24 by omega] at hcVal
          exact hcVal
        have hfitC : IntFit (vs[i]'hiLt) = true := intFitList_get hfit i hiLt
        let valsC : List Val := [.ptr b 0, .ptr ab (i * 24), .int IntTy.i32 ind,
          .int IntTy.i32 (depth + 1), .ptr nn 0]
        obtain ⟨rc, lcbR, outR, hbR, hpR⟩ := ih296
          (lc := frameLocals [0, 1, 2, 3, 4] valsC) (m := m1) (vb := ab) (o := i * 24)
          (v := vs[i]'hiLt) (ids := cids) (ind := ind) (depth := depth + 1)
          (text := (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)) ++ sepSuffix i ind depth)
          (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hsA hcVal'
          (fun x hx => hSids x (hcSub x hx)) (habS hne) hfitC hind
          (hbudChild i hiLt) hroomC (hrankChild i hiLt)
        have hargs : EvArgs Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
            [(.var 0), (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24),
              (.var 2), (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))), (.var 4)]
            valsC :=
          EvArgs.cons (evVarAt h0A) (EvArgs.cons hidx (EvArgs.cons (evVarAt h2A)
            (EvArgs.cons (evBinAddI32Const1 (evVarAt h3A) (by omega))
              (EvArgs.cons (evVarAt h4A) EvArgs.nil))))
        have h296c : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
            (.call (some 6) 296
              [(.var 0), (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24),
                (.var 2), (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))),
                (.var 4)]) .normal ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 rc, outR, false⟩ :=
          ExS.call_dst (p := Gen.prog) (d := 6) (f := 296) hargs (by rfl) (by rfl) hbR
        rcases hpR with ⟨hrc, hsR⟩ | ⟨hrc, outTextR, hsR⟩
        · subst hrc
          have hgB := (guardNotOk (m := outR) (show ((lc.upd 6 (.int IntTy.i32 1)).upd 6
            (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) by simp [Locals.upd])
            (Or.inr (by rfl))).1 rfl
          have hBTn : ExS Gen.prog ⟨lc, m, false⟩ loopBT0
              .normal ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1), outR, false⟩ :=
            ExS.seq h283 (ExS.seq hgA (ExS.seq h296c hgB))
          have hLBn : ExS Gen.prog ⟨lc, m, false⟩
              (.ite (.bin .lt (some IntTy.u64) (.var 5)
                (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT0 .brk)
              .normal ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1), outR, false⟩ :=
            ExS.ite (bc := true) hct (truthy_boolVal true) hBTn
          have h5B : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 5 =
              some (.int IntTy.u64 i) := by simp [Locals.upd, h5]
          have hstep := stepU64Set (m := outR) h5B (by omega : i + 1 < 18446744073709551616)
          have hsNext : BufState m0 outR b nn S
              (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take (i + 1))) := by
            have hEq : ((text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take i)) ++
                sepSuffix i ind depth) ++ Write.dump ctx.fmt ind (depth + 1) (vs[i]'hiLt) =
                text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (vs.take (i + 1)) := by
              rw [List.append_assoc, List.append_assoc]
              rw [← hstepOk]
            rw [← hEq]
            exact hsR
          obtain ⟨lc2, out2, r2, hloop2, hp2⟩ := ihFuel (i + 1)
            (((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 (i + 1)))
            outR (by omega) (by omega)
            (by simp [Locals.upd, h0]) (by simp [Locals.upd, h1]) (by simp [Locals.upd, h2])
            (by simp [Locals.upd, h3]) (by simp [Locals.upd, h4]) (by simp [Locals.upd])
            hsNext
          rw [loop_eq] at hloop2 ⊢
          exact ⟨lc2, out2, r2, ExS.loop_next hLBn (Or.inl rfl) hstep hloop2, hp2⟩
        · subst hrc
          have hgB0 := (guardNotOk (m := outR) (show ((lc.upd 6 (.int IntTy.i32 1)).upd 6
            (.int IntTy.i32 0)) 6 = some (.int IntTy.i32 0) by simp [Locals.upd])
            (Or.inl (by rfl))).2 rfl
          have hBT0 : ExS Gen.prog ⟨lc, m, false⟩ loopBT0
              (.ret (some (.int IntTy.i32 0)))
              ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0), outR, false⟩ :=
            ExS.seq h283 (ExS.seq hgA (ExS.seq h296c hgB0))
          have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop0
              (.ret (some (.int IntTy.i32 0)))
              ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0), outR, false⟩ := by
            rw [loop_eq]
            exact ExS.loop_ret (ExS.ite (bc := true) hct (truthy_boolVal true) hBT0)
          exact ⟨_, _, _, hloop, Or.inr ⟨rfl, outTextR, hsR⟩⟩

      · subst hrB
        have hgA := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
          some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl (by rfl))).2 rfl
        have hBT : ExS Gen.prog ⟨lc, m, false⟩ loopBT0
            (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
          ExS.seq h283 (ExS.seq_ret hgA)
        have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop0
            (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ := by
          rw [loop_eq]
          exact ExS.loop_ret (ExS.ite (bc := true) hct (truthy_boolVal true) hBT)
        exact ⟨_, _, _, hloop, Or.inr ⟨rfl, outTextA, hsA⟩⟩

def loopBT1 : Stmt :=
  (.seq (.call (some 6) 283 [(.var 0), (.var 5), (.var 2), (.var 3)])
    (.seq (.ite (.un .lnot IntTy.i32 (.var 6))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq (.call (some 6) 292 [(.var 0),
        (.load .ptr (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 0)),
        (.load (.int IntTy.u64) (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 8)),
        (.var 4), (.var 2)])
        (.seq (.ite (.un .lnot IntTy.i32 (.var 6))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.seq (.call (some 6) 296 [(.var 0),
            (.load .ptr (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 16)),
            (.var 2),
            (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))),
            (.var 4)])
            (.ite (.un .lnot IntTy.i32 (.var 6))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip))))))

theorem write_key_colon_292_ser {lc : Locals} {m m0 : Mem} {b nn sb len ind d : Nat} {s : Block} {v1 : Val}
    {S : Nat → Prop} {sblk text : Block} {a0 a1 a2 a3 a4 : Expr}
    (hf : SerFrame m0 b nn S) (hsbS : len ≠ 0 → S sb) (hms0 : m0 sb = some sblk)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 v1)
    (hv1 : v1 = .ptr sb 0 ∨ (len = 0 ∧ v1 = .null))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.u64 len))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.ptr nn 0))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.int IntTy.i32 ind))
    (hs : BufState m0 m b nn S text) (hlen : len < 18446744073709551616)
    (hslen : s.length + 1 ≤ sblk.length) (hdrop : (sblk.drop 0).take len = s)
    (hlenEq : len = s.length) (hind : ind < 2147483648)
    (hn : (text ++ Write.strText s ++ Write.colon ind).length + 32 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 292 [a0, a1, a2, a3, a4]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.strText s ++ Write.colon ind) r := by
  subst hlenEq
  have hso : 0 + s.length ≤ sblk.length := by omega
  have hkc := keyColonSuffix_eq sblk 0 s.length ind s hdrop
  have hn' : (text ++ keyColonSuffix sblk 0 s.length ind).length + 32 < 18446744073709551616 := by
    rw [hkc]
    simpa only [List.append_assoc] using hn
  obtain ⟨r, out, hc, hp⟩ := write_key_colon_call hf hsbS hms0 ha0 ha1 hv1 ha2 ha3 ha4 hs hlen hso hind
    (by simp only [keyColonSuffix, List.length_append] at hn' ⊢; omega)
  rw [hkc] at hp
  exact ⟨r, out, hc, hp⟩

theorem serLoop1Spec {m0 : Mem} {b nn ab : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {R vb o : Nat} {blk ablk : Block} {es : List (Bytes × Value)} {eids : List Nat}
    (ih296 : BodyIH296 m0 b nn S ctx R)
    (hab : ab < 4294967296) (habS : es ≠ [] → S ab)
    (hm0 : m0 vb = some blk) (hSvb : S vb) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hcnt : Fld blk (o + 16) es.length)
    (hmab0 : es ≠ [] → m0 ab = some ablk) (halen : 24 * es.length ≤ ablk.length)
    (hl : ObjListAt m0 ab 0 es eids) (hSids : ∀ x ∈ eids, S x)
    (hfit : IntFitEntries es = true)
    {ind depth : Nat} (text : Block) (hind : ind < 32768) (hdepth1 : depth + 1 < 32768)
    (hbudChild : ∀ i (hi : i < es.length), depth + 1 + vfValRank (es[i]'hi).2 < 32768)
    (hrankChild : ∀ i (hi : i < es.length), vfValRank (es[i]'hi).2 < R)
    (hroomFull : (text ++ Write.dump ctx.fmt ind depth (.object es)).length + 1048576 <
      18446744073709551616) :
    ∀ (fuel i : Nat) (lc : Locals) (m : Mem), i ≤ es.length → es.length - i ≤ fuel →
    lc 0 = some (.ptr b 0) → lc 1 = some (.ptr vb o) →
    lc 2 = some (.int IntTy.i32 ind) → lc 3 = some (.int IntTy.i32 depth) →
    lc 4 = some (.ptr nn 0) → lc 5 = some (.int IntTy.u64 i) →
    BufState m0 m b nn S (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take i)) →
    ∃ (lcb : Locals) (out : Mem) (r : Outcome),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop1 r ⟨lcb, out, false⟩ ∧
      ((r = .normal ∧ lcb 0 = some (.ptr b 0) ∧ lcb 1 = some (.ptr vb o) ∧
          lcb 2 = some (.int IntTy.i32 ind) ∧ lcb 3 = some (.int IntTy.i32 depth) ∧
          lcb 4 = some (.ptr nn 0) ∧
          BufState m0 out b nn S (text ++ [123] ++ objEmit ctx.fmt ind depth 0 es)) ∨
       (r = .ret (some (.int IntTy.i32 0))) ∧ ∃ outText, BufState m0 out b nn S outText) := by
  have hprod1 : ind * (depth + 1) < 2147483648 := prod_small hind hdepth1
  have hdepth0 : depth < 32768 := by omega
  have hcntu64 : es.length < 18446744073709551616 := hcnt.2.2
  have loop_eq : Gen.tg3json__stringify_value_ex_loop1 =
      .loop (.ite (.bin .lt (some IntTy.u64) (.var 5)
        (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT1 .brk)
        (.set 5 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
          (.const (.int IntTy.u64 1))))) := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro i lc m hi hfuel h0 h1 h2 h3 h4 h5 hs
    have hiEq : i = es.length := by omega
    subst hiEq
    have hcf := evSerLoopCond (m := m) h1 h5 (by rw [hs.frame vb hSvb]; exact hm0) hlen hcnt (by omega)
    rw [decide_eq_false (by omega : ¬ es.length < es.length)] at hcf
    rw [loop_eq]
    refine ⟨lc, m, .normal, ExS.loop_brk (loopCondBrk hcf), Or.inl ⟨rfl, h0, h1, h2, h3, h4, ?_⟩⟩
    simpa [List.take_length] using hs
  | succ fuel ihFuel =>
    intro i lc m hi hfuel h0 h1 h2 h3 h4 h5 hs
    by_cases hiEq : i = es.length
    · subst hiEq
      have hcf := evSerLoopCond (m := m) h1 h5 (by rw [hs.frame vb hSvb]; exact hm0) hlen hcnt (by omega)
      rw [decide_eq_false (by omega : ¬ es.length < es.length)] at hcf
      rw [loop_eq]
      refine ⟨lc, m, .normal, ExS.loop_brk (loopCondBrk hcf), Or.inl ⟨rfl, h0, h1, h2, h3, h4, ?_⟩⟩
      simpa [List.take_length] using hs
    · have hiLt : i < es.length := by omega
      have hne : es ≠ [] := by intro h; simp [h] at hiLt
      have hi64 : i < 18446744073709551616 := by omega
      have hstepOk := objEmit_prefix_step ctx.fmt ind depth i es 0 hiLt
      rw [Nat.zero_add] at hstepOk
      have hLstep := congrArg List.length hstepOk
      simp only [List.length_append] at hLstep
      have hle1 := objEmit_take_le ctx.fmt ind depth 0 es (i + 1) (by omega)
      have hle2 := objEmit_full_bound ctx.fmt ind depth es
      have hsl := sepSuffix_len i ind depth
      have hcurLen : (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take i)).length =
          text.length + 1 + (objEmit ctx.fmt ind depth 0 (es.take i)).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hmB : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
      have hct : EvE Gen.prog ⟨lc, m, false⟩
          (.bin .lt (some IntTy.u64) (.var 5)
            (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)))
          (boolVal true) := by
        have h := evSerLoopCond h1 h5 hmB hlen hcnt hi64
        simpa [hiLt] using h
      have hn283 : (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take i)).length +
          ((if i = 0 then 0 else 1) + (if ind = 0 then 0 else 1 + ind * (depth + 1))) + 16 <
          18446744073709551616 := by
        rw [← hsl]
        simp only [List.length_append] at hroomFull
        omega
      obtain ⟨r, m1, h283, hp283⟩ := write_sep_indent_call (d := 6) ctx.frame
        (evVarAt h0) (evVarAt h5) (evVarAt h2) (evVarAt h3) hs hi64 (by omega) (by omega) hprod1
        (by have h := hn283; omega)
      have h1A : (lc.upd 6 (.int IntTy.i32 1)) 1 = some (.ptr vb o) := by simp [Locals.upd, h1]
      have h5A : (lc.upd 6 (.int IntTy.i32 1)) 5 = some (.int IntTy.u64 i) := by simp [Locals.upd, h5]
      have h0A : (lc.upd 6 (.int IntTy.i32 1)) 0 = some (.ptr b 0) := by simp [Locals.upd, h0]
      have h2A : (lc.upd 6 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 ind) := by simp [Locals.upd, h2]
      have h3A : (lc.upd 6 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 depth) := by simp [Locals.upd, h3]
      have h4A : (lc.upd 6 (.int IntTy.i32 1)) 4 = some (.ptr nn 0) := by simp [Locals.upd, h4]
      have h6A : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
      rcases hp283 with ⟨hrA, hsA⟩ | ⟨hrB, outTextA, hsA⟩
      · subst hrA
        have hgA := (guardNotOk (m := m1) h6A (Or.inr (by rfl))).1 rfl
        have hmA : m1 vb = some blk := by rw [hsA.frame vb hSvb]; exact hm0
        have hmabA : m1 ab = some ablk := by rw [hsA.frame ab (habS hne)]; exact hmab0 hne
        let cur1 := (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take i)) ++ sepSuffix i ind depth
        have hcur1Len : cur1.length = text.length + 1 +
            (objEmit ctx.fmt ind depth 0 (es.take i)).length + (sepSuffix i ind depth).length := by
          simp only [cur1, List.length_append, List.length_cons, List.length_nil]
        have keyColCall : ∃ (rk : Val) (mk : Mem),
            ExS Gen.prog ⟨lc.upd 6 (.int IntTy.i32 1), m1, false⟩
              (.call (some 6) 292 [(.var 0),
                (.load .ptr (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 0)),
                (.load (.int IntTy.u64) (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 8)),
                (.var 4), (.var 2)]) .normal ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 rk, mk, false⟩ ∧
            LeafPost m0 mk b nn S cur1 (Write.strText (es[i]'hiLt).1 ++ Write.colon ind) rk := by
          have hgetm : es[i]? = some ((es[i]'hiLt).1, (es[i]'hiLt).2) := List.getElem?_eq_getElem hiLt
          have hkeylen0 := (objListAt_get (hmab0 hne) hl hgetm).2.1
          have hlen8 : Fld ablk (i * 24 + 8) (es[i]'hiLt).1.length := by
            rw [show i * 24 + 8 = 0 + 24 * i + 8 by omega]; exact hkeylen0
          have ha2 := evSerLoop1LoadU64 (off := 8) h1A h5A hmA hlen hf8 hab hmabA
            (by rw [show i * 24 + 8 = 0 + 24 * i + 8 by omega]; exact hkeylen0)
          have hnKey : (cur1 ++ Write.strText (es[i]'hiLt).1 ++ Write.colon ind).length + 32 <
              18446744073709551616 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hroomFull hLstep hcur1Len ⊢
            omega
          have hbase := objListAt_key (hmab0 hne) hl hgetm
          rcases hbase with ⟨hk0, hf0⟩ | ⟨kb, kblk, hkbMax, hmkb0, hklen1, htake, hfldKey, hkbIn⟩
          · have hfld0 : Fld ablk (i * 24 + 0) 0 := by
              rw [show i * 24 + 0 = 0 + 24 * i by omega]; exact hf0
            have ha1 : EvE Gen.prog ⟨lc.upd 6 (.int IntTy.i32 1), m1, false⟩
                (.load .ptr (.field
                  (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 0)) .null := by
              simpa [ptrUnpack] using evSerLoop1LoadPtr (off := 0) (p := 0) h1A h5A hmA hlen hf8 hab hmabA
                (by rw [show i * 24 + 0 = 0 + 24 * i by omega]; exact hf0)
            refine write_key_colon_292_ser (d := 6) (sb := vb) (sblk := blk)
              (len := (es[i]'hiLt).1.length) (s := (es[i]'hiLt).1) (v1 := .null) (ind := ind)
              ctx.frame (fun _ => hSvb) hm0 (evVarAt h0A) ha1 (Or.inr ⟨by rw [hk0]; rfl, rfl⟩)
              ha2 (evVarAt h4A) (evVarAt h2A) hsA (by have := hlen8.2.2; omega)
              (by rw [hk0]; simp only [List.length_nil]; omega)
              (by rw [hk0]; simp) (by rw [hk0]) (by omega) hnKey
          · have hfld0 : Fld ablk (i * 24 + 0) (ptrPack (.ptr kb 0)) := by
              rw [show i * 24 + 0 = 0 + 24 * i by omega]; exact hfldKey
            have ha1 : EvE Gen.prog ⟨lc.upd 6 (.int IntTy.i32 1), m1, false⟩
                (.load .ptr (.field
                  (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 0))
                (.ptr kb 0) := by
              have h := evSerLoop1LoadPtr (off := 0) (p := ptrPack (.ptr kb 0)) h1A h5A hmA hlen hf8 hab hmabA hfld0
              rw [ptrUnpack_pack0' (by omega : kb < 4294967296)] at h
              exact h
            refine write_key_colon_292_ser (d := 6) (sb := kb) (sblk := kblk)
              (len := (es[i]'hiLt).1.length) (s := (es[i]'hiLt).1) (v1 := .ptr kb 0) (ind := ind)
              ctx.frame (fun _ => hSids kb hkbIn) hmkb0 (evVarAt h0A) ha1 (Or.inl rfl)
              ha2 (evVarAt h4A) (evVarAt h2A) hsA (by have := hlen8.2.2; omega) hklen1
              (by rw [List.drop_zero]; exact take_len_of_take_succ kblk _ htake) rfl (by omega) hnKey
        rcases keyColCall with ⟨rk, mk, h292, hpk⟩
        rcases hpk with ⟨hrk, hsK⟩ | ⟨hrk, outTextK, hsK⟩
        · subst hrk
          have h6K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 6 =
              some (.int IntTy.i32 1) := by simp [Locals.upd]
          have hgK := (guardNotOk (m := mk) h6K (Or.inr (by rfl))).1 rfl
          have hmKvb : mk vb = some blk := by rw [hsK.frame vb hSvb]; exact hm0
          have hmKab : mk ab = some ablk := by rw [hsK.frame ab (habS hne)]; exact hmab0 hne
          have hgetm : es[i]? = some ((es[i]'hiLt).1, (es[i]'hiLt).2) := List.getElem?_eq_getElem hiLt
          obtain ⟨halo, hkeylen, hkeyptr, vptr, vids, hvptrMax, hvptrFld, hvVal, hvptrIn, hvidSub⟩ :=
            objListAt_get (hmab0 hne) hl hgetm
          have hv16 : Fld ablk (i * 24 + 16) (ptrPack (.ptr vptr 0)) := by
            rw [show i * 24 + 16 = 0 + 24 * i + 16 by omega]; exact hvptrFld
          have haV : EvE Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1), mk, false⟩
              (.load .ptr (.field
                (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 16))
              (.ptr vptr 0) := by
            have h := evSerLoop1LoadPtr (lc := (lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1))
              (off := 16) (p := ptrPack (.ptr vptr 0))
              (by simp [Locals.upd, h1]) (by simp [Locals.upd, h5]) hmKvb hlen hf8 hab hmKab hv16
            rw [ptrUnpack_pack0' (by omega : vptr < 4294967296)] at h
            exact h
          have hroomV : (((cur1 ++ (Write.strText (es[i]'hiLt).1 ++ Write.colon ind)) ++
              Write.dump ctx.fmt ind (depth + 1) (es[i]'hiLt).2)).length + 1048576 <
              18446744073709551616 := by
            have hkL := congrArg List.length (show cur1 ++ (Write.strText (es[i]'hiLt).1 ++ Write.colon ind) =
              cur1 ++ (Write.strText (es[i]'hiLt).1 ++ Write.colon ind) from rfl)
            simp only [cur1, List.length_append, List.length_cons, List.length_nil] at hroomFull hLstep ⊢ hcur1Len
            omega
          have hvVal' : ValAt m0 vptr 0 (es[i]'hiLt).2 vids := hvVal
          let valsC : List Val := [.ptr b 0, .ptr vptr 0, .int IntTy.i32 ind,
            .int IntTy.i32 (depth + 1), .ptr nn 0]
          obtain ⟨rc, lcbR, outR, hbR, hpR⟩ := ih296
            (lc := frameLocals [0, 1, 2, 3, 4] valsC) (m := mk) (vb := vptr) (o := 0)
            (v := (es[i]'hiLt).2) (ids := vids) (ind := ind) (depth := depth + 1)
            (text := cur1 ++ (Write.strText (es[i]'hiLt).1 ++ Write.colon ind))
            (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hsK hvVal'
            (fun x hx => hSids x (hvidSub x hx)) (hSids vptr hvptrIn)
            (intFitEntries_get hfit i hiLt) hind (hbudChild i hiLt) hroomV (hrankChild i hiLt)
          have h1K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 1 = some (.ptr vb o) := by
            simp [Locals.upd, h1]
          have h2K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 2 = some (.int IntTy.i32 ind) := by
            simp [Locals.upd, h2]
          have h3K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 3 = some (.int IntTy.i32 depth) := by
            simp [Locals.upd, h3]
          have h4K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 4 = some (.ptr nn 0) := by
            simp [Locals.upd, h4]
          have h5K : ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 5 = some (.int IntTy.u64 i) := by
            simp [Locals.upd, h5]
          have hargsV : EvArgs Gen.prog
              ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1), mk, false⟩
              [(.var 0),
                (.load .ptr (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 16)),
                (.var 2), (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))), (.var 4)]
              valsC :=
            EvArgs.cons (evVarAt (show ((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 0 =
              some (.ptr b 0) by simp [Locals.upd, h0])) (EvArgs.cons haV (EvArgs.cons (evVarAt h2K)
              (EvArgs.cons (evBinAddI32Const1 (evVarAt h3K) (by omega))
                (EvArgs.cons (evVarAt h4K) EvArgs.nil))))
          have h296c : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1), mk, false⟩
              (.call (some 6) 296 [(.var 0),
                (.load .ptr (.field (.index (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)) (.var 5) 24) 16)),
                (.var 2), (.bin .add (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 1))), (.var 4)])
              .normal ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 rc, outR, false⟩ :=
            ExS.call_dst (p := Gen.prog) (d := 6) (f := 296) hargsV (by rfl) (by rfl) hbR
          rcases hpR with ⟨hrc, hsR⟩ | ⟨hrc, outTextR, hsR⟩
          · subst hrc
            have hgB := (guardNotOk (m := outR) (show (((lc.upd 6 (.int IntTy.i32 1)).upd 6
              (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) by
              simp [Locals.upd]) (Or.inr (by rfl))).1 rfl
            have hBTn : ExS Gen.prog ⟨lc, m, false⟩ loopBT1 .normal
                ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1),
                  outR, false⟩ :=
              ExS.seq h283 (ExS.seq hgA (ExS.seq h292 (ExS.seq hgK (ExS.seq h296c hgB))))
            have hLBn : ExS Gen.prog ⟨lc, m, false⟩
                (.ite (.bin .lt (some IntTy.u64) (.var 5)
                  (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT1 .brk)
                .normal ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1),
                  outR, false⟩ :=
              ExS.ite (bc := true) hct (truthy_boolVal true) hBTn
            have hstep := stepU64Set (m := outR)
              (show (((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6
                (.int IntTy.i32 1)) 5 = some (.int IntTy.u64 i) by simp [Locals.upd, h5])
              (by omega : i + 1 < 18446744073709551616)
            have hsNext : BufState m0 outR b nn S
                (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take (i + 1))) := by
              have hEq : (cur1 ++ (Write.strText (es[i]'hiLt).1 ++ Write.colon ind)) ++
                  Write.dump ctx.fmt ind (depth + 1) (es[i]'hiLt).2 =
                  text ++ [123] ++ objEmit ctx.fmt ind depth 0 (es.take (i + 1)) := by
                simp only [cur1, List.append_assoc]
                rw [← hstepOk]
              rw [← hEq]
              exact hsR
            obtain ⟨lc2, out2, r2, hloop2, hp2⟩ := ihFuel (i + 1)
              ((((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 5
                (.int IntTy.u64 (i + 1))) outR (by omega) (by omega)
              (by simp [Locals.upd, h0]) (by simp [Locals.upd, h1]) (by simp [Locals.upd, h2])
              (by simp [Locals.upd, h3]) (by simp [Locals.upd, h4]) (by simp [Locals.upd]) hsNext
            rw [loop_eq] at hloop2 ⊢
            exact ⟨lc2, out2, r2, ExS.loop_next hLBn (Or.inl rfl) hstep hloop2, hp2⟩
          · subst hrc
            have hgB0 := (guardNotOk (m := outR) (show (((lc.upd 6 (.int IntTy.i32 1)).upd 6
              (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0)) 6 = some (.int IntTy.i32 0) by
              simp [Locals.upd]) (Or.inl (by rfl))).2 rfl
            have hBT0 : ExS Gen.prog ⟨lc, m, false⟩ loopBT1 (.ret (some (.int IntTy.i32 0)))
                ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0),
                  outR, false⟩ :=
              ExS.seq h283 (ExS.seq hgA (ExS.seq h292 (ExS.seq hgK (ExS.seq h296c hgB0))))
            have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop1
                (.ret (some (.int IntTy.i32 0))) ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0), outR, false⟩ := by
              rw [loop_eq]
              exact ExS.loop_ret (ExS.ite (bc := true) hct (truthy_boolVal true) hBT0)
            exact ⟨_, _, _, hloop, Or.inr ⟨rfl, outTextR, hsR⟩⟩
        · subst hrk
          have hgK0 := (guardNotOk (m := mk) (show ((lc.upd 6 (.int IntTy.i32 1)).upd 6
            (.int IntTy.i32 0)) 6 = some (.int IntTy.i32 0) by simp [Locals.upd])
            (Or.inl (by rfl))).2 rfl
          have hBT0 : ExS Gen.prog ⟨lc, m, false⟩ loopBT1 (.ret (some (.int IntTy.i32 0)))
              ⟨(lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0), mk, false⟩ :=
            ExS.seq h283 (ExS.seq hgA (ExS.seq h292 (ExS.seq_ret hgK0)))
          refine ⟨((lc.upd 6 (.int IntTy.i32 1)).upd 6 (.int IntTy.i32 0)), mk, _, ?_, Or.inr ⟨rfl, outTextK, hsK⟩⟩
          rw [loop_eq]
          exact ExS.loop_ret (ExS.ite (bc := true) hct (truthy_boolVal true) hBT0)

      · subst hrB
        have hgA := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
          some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl (by rfl))).2 rfl
        have hBT : ExS Gen.prog ⟨lc, m, false⟩ loopBT1
            (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
          ExS.seq h283 (ExS.seq_ret hgA)
        have hloop : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex_loop1
            (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ := by
          rw [loop_eq]
          exact ExS.loop_ret (ExS.ite (bc := true) hct (truthy_boolVal true) hBT)
        exact ⟨_, _, _, hloop, Or.inr ⟨rfl, outTextA, hsA⟩⟩

theorem ser296_null_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {lc : Locals} {m : Mem} {blk text : Block}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (hSvb : S vb)
    (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (htag : Fld32 blk o 0)
    (hroom : (text ++ Write.dump ctx.fmt ind depth .null).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 6) 287 [(.var 0), (.const (.int IntTy.i32 0)), (.const (.int IntTy.i32 0))]) (.ret (some (.var 6))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth .null) r := by
  obtain ⟨r, out, hcall, hp⟩ := write_lit_token_call ctx.frame (d := 6) (ty := 0) (bv := 0)
    (evVarAt h0) (EvE.const _) (EvE.const _) hs (by decide)
    (ctx.lit_at hs) (Or.inl ctx.litS) (by
      simp only [List.length_append] at hroom
      try simp only [List.length_append]
      omega)
  rw [lit_null_eq] at hp
  exact ⟨r, lc.upd 6 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩


theorem ser296_bool_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {lc : Locals} {m : Mem} {blk text : Block} {bval : Bool}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o))
    (hSvb : S vb) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld32 blk (o + 8) (if bval then 1 else 0))
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.bool bval)).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 6) 287 [(.var 0), (.const (.int IntTy.i32 1)), (.load (.int IntTy.i32) (.field (.field (.var 1) 8) 0))]) (.ret (some (.var 6))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.bool bval)) r := by
  have hm : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
  obtain ⟨r, out, hcall, hp⟩ := write_lit_token_call ctx.frame (d := 6) (ty := 1)
    (bv := if bval then 1 else 0) (evVarAt h0)
    (EvE.const _) (loadI32Fld (evSerU8FieldPtr h1 hm hlen) hm hf8)
    hs (by decide : (1:Nat) < 2147483648)
    (ctx.lit_at hs) (Or.inl ctx.litS) (by
      simp only [List.length_append] at hroom
      omega)
  rw [lit_bool_eq ctx.fmt ind depth bval] at hp
  exact ⟨r, lc.upd 6 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩


theorem ser296_int_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {lc : Locals} {m : Mem} {blk text : Block} {n : Int}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (IntTy.i64.wrap n)) (hfit : IntFit (.int n) = true)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.int n)).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 6) 286 [(.var 0), (.load (.int IntTy.i64) (.field (.field (.var 1) 8) 0)), (.var 4)]) (.ret (some (.var 6))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.int n)) r := by
  have hm : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
  obtain ⟨nblk, hmnn, hn64⟩ := hs.nn_blk
  have hfit' := intFit_int hfit
  obtain ⟨r, out, hcall, hp⟩ := write_int_token_call ctx.frame (d := 6) (evVarAt h0)
    (loadI64Fld (evSerU8FieldPtr h1 hm hlen) hm hf8) (evVarAt h4) hs hf8.2.2 hmnn hn64 (by
      simp only [List.length_append] at hroom
      omega)
  rw [itoaBytes_wrap_int n hfit'.1 hfit'.2] at hp
  exact ⟨r, lc.upd 6 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩


private theorem splice_extra_prefix (nblk t extra : Block) (j : Nat)
    (hroom : (t ++ extra).length + 1 ≤ nblk.length) (hj : j < t.length) :
    (splice (splice nblk 0 (t ++ extra)) t.length [(0 : UInt8)])[j]? = t[j]? := by
  have hroom' : t.length + extra.length + 1 ≤ nblk.length := by simp at hroom; exact hroom
  have h1 : (splice nblk 0 (t ++ extra)).length = nblk.length :=
    splice_length nblk 0 (t ++ extra) (by omega)
  have hq : 0 + (t ++ extra).length ≤ (splice nblk 0 (t ++ extra)).length := by
    rw [h1]; omega
  have houter : t.length + [(0 : UInt8)].length ≤ (splice nblk 0 (t ++ extra)).length := by
    rw [h1]; simp; omega
  rw [splice_getElem? _ t.length _ houter j]
  rw [ite_eq_left hj]
  rw [splice_getElem? nblk 0 (t ++ extra) (by omega) j]
  have hjq : j < (t ++ extra).length := by simp; omega
  simp only [Nat.not_lt_zero, if_false, Nat.zero_add, hjq, if_true, Nat.sub_zero]
  rw [List.getElem?_append_left hj]

theorem realOut_of_splice_extra (nblk t extra : Block) (hpos : 0 < t.length)
    (hroom : (t ++ extra).length + 1 ≤ nblk.length) :
    realTokSuffix (splice (splice nblk 0 (t ++ extra)) t.length [(0 : UInt8)]) 0 t.length =
      realOutBytes t := by
  unfold realTokSuffix realOutBytes
  have hb0 : byteAtNat (splice (splice nblk 0 (t ++ extra)) t.length [(0 : UInt8)]) 0 =
      byteAtNat t 0 := by
    unfold byteAtNat
    rw [splice_extra_prefix nblk t extra 0 hroom hpos]
  have hb1 : byteAtNat (splice (splice nblk 0 (t ++ extra)) t.length [(0 : UInt8)]) 1 =
      byteAtNat t 1 := by
    unfold byteAtNat
    by_cases h1 : 1 < t.length
    · rw [splice_extra_prefix nblk t extra 1 hroom h1]
    · have ht1 : t.length = 1 := by omega
      have h1s : (splice nblk 0 (t ++ extra)).length = nblk.length := by
        apply splice_length
        have hh := hroom
        simp only [List.length_append] at hh
        omega
      have houter : t.length + [(0 : UInt8)].length ≤ (splice nblk 0 (t ++ extra)).length := by
        rw [h1s]
        have hh := hroom
        simp only [List.length_append] at hh
        simp
        omega
      rw [splice_getElem? _ t.length _ houter 1]
      simp [h1, ht1, byteAtNat]
  rw [hb0, hb1]
  congr 1
  simp only [List.drop_zero]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take]
  by_cases hj : j < t.length
  · simp only [hj, ↓reduceIte]
    rw [splice_extra_prefix nblk t extra j hroom hj]
  · simp [hj]

theorem callFunc_ret_exs {p : Prog} {f : Nat} {fn : Func} {args : List Val}
    {m mem : Mem} {v : Val} {K : Nat}
    (hf : p f = some fn) (hlen : fn.params.length = args.length)
    (call : ∀ n, K ≤ n → callFunc p n f args m = .ok (some v, mem)) :
    ∃ s', ExS p ⟨frameLocals fn.params args, m, false⟩ fn.body (.ret (some v)) s' ∧ s'.mem = mem := by
  let s : State := ⟨frameLocals fn.params args, m, false⟩
  have h := call K (Nat.le_refl K)
  unfold callFunc at h
  simp only [hf, hlen, ite_true] at h
  cases hstep : execStmt p K s fn.body with
  | ub => rw [hstep] at h; cases h
  | timeout => rw [hstep] at h; cases h
  | ok res =>
    rcases res with ⟨out, st⟩
    rw [hstep] at h
    cases out with
    | ret val =>
      cases val with
      | none =>
        simp only [Option.some.injEq] at h
        cases h
      | some w =>
        injection h with hpair
        injection hpair with hopt hmem
        injection hopt with hw
        subst hw
        exact ⟨st, ExS.of_ok hstep, hmem⟩
    | normal => simp only [Option.some.injEq] at h; cases h
    | brk => simp only [Option.some.injEq] at h; cases h
    | cont => simp only [Option.some.injEq] at h; cases h

theorem ser296_real_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {lc : Locals} {m : Mem} {blk text : Block} {x : Binary64}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) (b64Bits x)) (hfit : IntFit (.real x) = true)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.real x)).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.callS (some 7) 372 [(.load .f64 (.field (.field (.var 1) 8) 0)), (.var 4)])
          (.seq (.call (some 6) 291 [(.var 0), (.var 4), (.cast IntTy.u64 (.bin .sub none (.var 7) (.var 4)))]) (.ret (some (.var 6)))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.real x)) r := by
  have hm : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
  have hfitx := intFit_real hfit
  have hbits : b64Bits x < 18446744073709551616 := b64Bits_lt_of_fits hfitx
  obtain ⟨nblk0, hmnn0, hn64_0⟩ := hs.nn_blk
  have hmnn : m nn = some nblk0 := hmnn0
  have st : StackPrefix m (ctx.depth + 2) := ctx.stack_prefix hs
  have slots : ctx.depth + 2 + 5 ≤ 65536 := by have hroomC : ctx.depth + 7 ≤ 65536 := ctx.room; omega
  obtain ⟨mem, extra, K, htok, hsz, hwritten, hrestored, hcall⟩ :=
    Dtoa.call_correct (bits := b64Bits x) (ob := nn) (oo := 0) (m := m)
      (depth := ctx.depth + 2) hbits hmnn (by rw [hn64_0]; omega) st slots
  let tok : Block := Dtoa.bitsToken (b64Bits x)
  have hsz' : tok.length + extra.length ≤ 49 := hsz
  have hfld : EvE Gen.prog ⟨lc, m, false⟩
      (.load .f64 (.field (.field (.var 1) 8) 0)) (.f64 (b64Bits x)) :=
    loadF64Fld (evSerU8FieldPtr h1 hm hlen) hm hf8
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      [(.load .f64 (.field (.field (.var 1) 8) 0)), (.var 4)]
      [.f64 (b64Bits x), .ptr nn 0] :=
    EvArgs.cons hfld (EvArgs.cons (evVarAt h4) EvArgs.nil)
  obtain ⟨s', hbody, hsmem⟩ := callFunc_ret_exs (p := Gen.prog) (f := 372)
      (fn := Gen.tg3json__dtoa_c) (args := [.f64 (b64Bits x), .ptr nn 0])
      (m := m) (v := .ptr nn tok.length) (mem := mem) (K := K) rfl rfl
      (by intro n hn; simpa only [tok, Nat.zero_add] using hcall n hn)
  subst mem
  have hcallS := ExS.callS_dst (p := Gen.prog) (d := 7) (f := 372)
    (fn := Gen.tg3json__dtoa_c) (args := [.load .f64 (.field (.field (.var 1) 8) 0), .var 4])
    hargs rfl rfl hbody
  let lc1 := lc.upd 7 (.ptr nn tok.length)
  let nblk1 := splice nblk0 0 (tok ++ extra)
  let m1 := m.upd nn nblk1
  have hext : ExS Gen.prog ⟨lc, m, false⟩
      (.callS (some 7) 372 [(.load .f64 (.field (.field (.var 1) 8) 0)), (.var 4)]) .normal
      ⟨lc1, m1, false⟩ := by
    have hr : restoreStack m s'.mem = m1 := by
      rw [hrestored]
    rw [hr] at hcallS
    simpa only [lc1] using hcallS
  have hs1 : BufState m0 m1 b nn S text :=
    hs.upd_nn ctx.frame hmnn (by
      show (splice nblk0 0 (tok ++ extra)).length = nblk0.length
      rw [splice_length nblk0 0 (tok ++ extra) (by rw [hn64_0]; simp only [List.length_append]; omega)])
  have hm1nn : m1 nn = some nblk1 := by simp [m1, Mem.upd]
  have hn64 : nblk1.length = 64 := by
    unfold nblk1
    rw [splice_length nblk0 0 (tok ++ extra) (by rw [hn64_0]; simp only [List.length_append]; omega), hn64_0]
  have hno : ∀ k (hk : k < tok.length), nblk1[k]'(by rw [hn64]; omega) ≠ 0 := by
    intro k hk
    have hopt : nblk1[k]? = some (tok[k]'hk) := by
      unfold nblk1
      rw [splice_getElem? nblk0 0 (tok ++ extra) (by rw [hn64_0]; simp only [List.length_append]; omega) k]
      simp only [Nat.not_lt_zero, if_false, Nat.zero_add]
      rw [if_pos (by simp only [List.length_append]; omega)]
      simp only [Nat.sub_zero]
      rw [List.getElem?_append_left hk]
      exact List.getElem?_eq_getElem hk
    obtain ⟨hk', heq⟩ := List.getElem?_eq_some_iff.mp hopt
    rw [heq]
    intro hzero
    have hmem : tok[k]'hk ∈ tok := List.getElem_mem hk
    exact htok.clean (hzero ▸ hmem)
  have hlit1 : m1 4096 = some Gen.literals := ctx.lit_at hs1
  have houtEq : realOutBytes tok = ctx.fmt x := by
    rw [ctx.fmt_canon]
    unfold Dtoa.canonicalFmt Dtoa.canonicalToken
    rw [dif_pos hbits]
    exact realOutBytes_eq_renderToken tok
  have hroom291 : text.length + tok.length + 32 < 18446744073709551616 := by
    have houtLen : (realOutBytes tok).length ≤ 49 := by
      unfold realOutBytes
      split
      · decide
      · omega
    have hr : (text ++ ctx.fmt x).length + 1048576 < 18446744073709551616 := hroom
    rw [← houtEq] at hr
    simp only [List.length_append] at hr
    omega
  have hcall291 := write_real_token_at_call (d := 6) (nblk := nblk1) ctx.frame
    (lc := lc1) (m := m1) (evVarAt (show lc1 0 = some (.ptr b 0) by simp [lc1, h0]))
    (evVarAt (show lc1 4 = some (.ptr nn 0) by simp [lc1, h4]))
    (evDtoaLen (show lc1 7 = some (.ptr nn tok.length) by simp [lc1])
      (show lc1 4 = some (.ptr nn 0) by simp [lc1, h4]) (by omega)) hs1 hm1nn hn64
    htok.pos (by rw [hn64]; omega) hno hlit1 (Or.inl ctx.litS) (by
      exact hroom291)
  obtain ⟨r, out, hcall6, hp⟩ := hcall291
  rw [realOut_of_splice_extra nblk0 tok extra htok.pos (by rw [hn64_0]; simp only [List.length_append]; omega),
    houtEq] at hp
  exact ⟨r, lc1.upd 6 r, out, ExS.seq hext (ExS.seq hcall6 (serRetVar (by simp [lc1]))), hp⟩

theorem ser296_str_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S}
    {lc : Locals} {m : Mem} {blk text : Block} {s : Bytes} {p : Nat} {ids : List Nat}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hSids : ∀ x ∈ ids, S x) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hf8 : Fld blk (o + 8) p) (hf16 : Fld blk (o + 16) s.length)
    (hstr : StrRepAt m0 p s ids)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.string s)).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some 6) 289 [(.var 0), (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)), (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 4)]) (.ret (some (.var 6))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.string s)) r := by
  have hm : m vb = some blk := by rw [hs.frame vb hSvb]; exact hm0
  cases hstr with
  | nil =>
    obtain ⟨r, out, hcall, hp⟩ := write_string_token_call ctx.frame (d := 6)
      (sb := 4096) (so := 0) (len := 0) (v1 := .null) (sblk := Gen.literals)
      (fun h => absurd rfl h) ctx.lit0 (evVarAt h0)
      (by
        simpa [ptrUnpack_zero] using evSerO8Ptr h1 hm hlen hf8)
      (Or.inr ⟨rfl, rfl⟩) (evSerLoadCount h1 hm hlen hf16) (evVarAt h4) hs
      (by omega) (by decide : 0 + 0 ≤ Gen.literals.length) (by
        have hdrop : (Gen.literals.drop 0).take 0 = ([] : Block) := by simp
        rw [hdrop]
        have hL := congrArg List.length (strToken_eq_strText ([] : Block))
        simp only [List.length_append] at hroom hL ⊢
        simp only [Write.dump] at hroom
        omega)
    have hsfx : ([34] ++ quoteBytes ((Gen.literals.drop 0).take 0) ++ [34]) = Write.strText ([] : Block) := by
      rw [show (Gen.literals.drop 0).take 0 = ([] : Block) from by simp]
      exact strToken_eq_strText []
    rw [hsfx] at hp
    exact ⟨r, lc.upd 6 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩
  | @some sb sblk s0 hsb hbmeta hmsb hslen hstake =>
    have hdrop : (sblk.drop 0).take s.length = s := by
      rw [List.drop_zero]
      exact take_len_of_take_succ sblk s hstake
    have hsfx : ([34] ++ quoteBytes ((sblk.drop 0).take s.length) ++ [34]) = Write.strText s := by
      rw [hdrop]
      exact strToken_eq_strText s
    obtain ⟨r, out, hcall, hp⟩ := write_string_token_call ctx.frame (d := 6)
      (sb := sb) (so := 0) (len := s.length) (v1 := .ptr sb 0) (sblk := sblk)
      (fun _ => hSids sb (by simp)) hmsb (evVarAt h0)
      (by
        have hl := evSerO8Ptr h1 hm hlen hf8
        rw [ptrUnpack_pack0' (by omega : sb < 4294967296)] at hl
        exact hl)
      (Or.inl rfl) (evSerLoadCount h1 hm hlen hf16) (evVarAt h4) hs
      (by have := hf16.2.2; omega) (by omega) (by
        rw [hdrop]
        have hL := congrArg List.length (strToken_eq_strText s)
        simp only [List.length_append] at hroom hL ⊢
        simp only [Write.dump] at hroom
        omega)
    rw [hsfx] at hp
    exact ⟨r, lc.upd 6 r, out, ExS.seq hcall (serRetVar (by simp)), hp⟩


theorem loop0_full_eq : tg3json__stringify_value_ex_loop0 =
      .loop (.ite (.bin .lt (some IntTy.u64) (.var 5)
        (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT0 .brk)
        (.set 5 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
          (.const (.int IntTy.u64 1))))) := rfl

  theorem loop1_full_eq : tg3json__stringify_value_ex_loop1 =
      .loop (.ite (.bin .lt (some IntTy.u64) (.var 5)
        (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8))) loopBT1 .brk)
        (.set 5 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
          (.const (.int IntTy.u64 1))))) := rfl

def b296_5 : Stmt :=
  .seq (.call (some 6) 290 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 91)))])
    (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop0)
        (.seq (.call (some 6) 284 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 93))), (.var 2),
          (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 3)])
          (.ret (some (.var 6))))))

def b296_6 : Stmt :=
  .seq (.call (some 6) 290 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 123)))])
    (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.seq (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop1)
        (.seq (.call (some 6) 284 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 125))), (.var 2),
          (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 3)])
          (.ret (some (.var 6))))))

theorem ser296_array_nil_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop}
    {ctx : SerCtx m0 b nn S} {lc : Locals} {m : Mem} {blk text : Block}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.i32 depth)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) 0)
    (hind : ind < 32768) (hdepth : depth < 32768)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.array [])).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.array [])) r := by
  have hprod0 : ind * depth < 2147483648 := prod_small hind hdepth
  have hL := congrArg List.length (array_nil_bytes ctx.fmt ind depth)
  simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append] at hL hroom
  have hEq : (text ++ [91]) ++ (closeInner ind 0 depth ++ [(93 : Nat).toUInt8]) =
      text ++ Write.dump ctx.fmt ind depth (.array []) := by
    rw [List.append_assoc]
    simpa using congrArg (List.append text) (array_nil_bytes ctx.fmt ind depth)
  obtain ⟨rO, m1, hOpen, hpOpen⟩ := write_open_bracket_call (d := 6) ctx.frame
    (evVarAt h0) (evCastI8Const 91 (by decide)) hs (by decide) (by omega)
  rcases hpOpen with ⟨hrO, hs1⟩ | ⟨hrO, outTextO, hsO⟩
  · subst hrO
    have h6 : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
    have hg := (guardNotOk (m := m1) h6 (Or.inr rfl)).1 rfl
    let lcs := (lc.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 0)
    have hset : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcs, m1, false⟩ :=
      ExS.set (EvE.cast (EvE.const _) rfl)
    have h1s : lcs 1 = some (.ptr vb o) := by simp [lcs, Locals.upd, h1]
    have h5s : lcs 5 = some (.int IntTy.u64 0) := by simp [lcs, Locals.upd]
    have hm1vb : m1 vb = some blk := by rw [hs1.frame vb hSvb]; exact hm0
    have hcf := evSerLoopCond (m := m1) (i := 0) h1s h5s hm1vb hlen hcnt (by omega)
    rw [decide_eq_false (by omega : ¬ (0:Nat) < 0)] at hcf
    have hloop : ExS Gen.prog ⟨lcs, m1, false⟩ tg3json__stringify_value_ex_loop0 .normal ⟨lcs, m1, false⟩ := by
      rw [loop0_full_eq]
      exact ExS.loop_brk (loopCondBrk hcf)
    have hloopS : BufState m0 m1 b nn S (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 ([] : List Value)) := by
      simpa [arrEmit] using hs1
    have hseqL : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop0)
        .normal ⟨lcs, m1, false⟩ := ExS.seq hset hloop
    have h2l : lcs 2 = some (.int IntTy.i32 ind) := by simp [lcs, Locals.upd, h2]
    have h3l : lcs 3 = some (.int IntTy.i32 depth) := by simp [lcs, Locals.upd, h3]
    obtain ⟨rC, outC, hClose, hpClose⟩ := close_container_call (d := 6) (ch := 93) ctx.frame
      (evVarAt (show lcs 0 = some (.ptr b 0) by simp [lcs, Locals.upd, h0])) (evCastI8Const 93 (by decide))
      (evVarAt h2l) (evSerLoadCount h1s hm1vb hlen hcnt) (evVarAt h3l) hloopS (by decide) (by omega)
      (by omega) (by omega) hprod0 (by
        simp only [arrEmit, List.length_append, List.length_cons, List.length_nil] at hroom hL ⊢
        split <;> omega)
    rcases hpClose with ⟨hrC, hsC⟩ | ⟨hrC, outTextC, hsC⟩
    · subst hrC
      have hret := ExS.seq hClose (serRetVar (d := 6) (v := .int IntTy.i32 1) (by simp [Locals.upd]))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some (.int IntTy.i32 1)))
          ⟨lcs.upd 6 (.int IntTy.i32 1), outC, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq hseqL hret))
      refine ⟨_, _, _, hfull, Or.inl ⟨rfl, ?_⟩⟩
      simp only [arrEmit, List.append_nil] at hsC
      rw [hEq] at hsC
      exact hsC
    · subst hrC
      have hret := ExS.seq hClose (serRetVar (d := 6) (v := .int IntTy.i32 0) (by simp [Locals.upd]))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some (.int IntTy.i32 0)))
          ⟨lcs.upd 6 (.int IntTy.i32 0), outC, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq hseqL hret))
      exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextC, hsC⟩⟩
  · subst hrO
    have hg0 := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
      some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl rfl)).2 rfl
    have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
      ExS.seq hOpen (ExS.seq_ret hg0)
    exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextO, hsO⟩⟩


theorem ser296_array_cons_branch {m0 : Mem} {b nn vb o ab ind depth : Nat} {S : Nat → Prop}
    {ctx : SerCtx m0 b nn S} {R : Nat} {lc : Locals} {m : Mem} {blk ablk text : Block}
    {v0 : Value} {vs : List Value} {vids : List Nat}
    (ih296 : BodyIH296 m0 b nn S ctx R)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.i32 depth)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hSids : ∀ x ∈ ab :: vids, S x) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hab : ab < 4294967295) (hmab0 : m0 ab = some ablk)
    (halen : 24 * (v0 :: vs).length ≤ ablk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hcnt : Fld blk (o + 16) (v0 :: vs).length)
    (hl : ValListAt m0 ab 0 (v0 :: vs) vids) (hfit : IntFit (.array (v0 :: vs)) = true)
    (hind : ind < 32768) (hdepth : depth + vfValRank (.array (v0 :: vs)) < 32768)
    (hrank : vfValRank (.array (v0 :: vs)) < R + 1)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.array (v0 :: vs))).length + 1048576 <
      18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.array (v0 :: vs))) r := by
  have hvr : vfValRank (.array (v0 :: vs)) = 1 + vfListRank (v0 :: vs) := rfl
  rw [hvr] at hdepth hrank
  have hdepth0 : depth < 32768 := by omega
  have hdepth1 : depth + 1 < 32768 := by omega
  have hprod0 : ind * depth < 2147483648 := prod_small hind hdepth0
  have hL := congrArg List.length (array_cons_bytes ctx.fmt ind depth v0 vs)
  have hroom' := hroom
  simp only [List.length_append, List.length_cons, List.length_nil] at hL hroom
  have hEq : ((text ++ [91] ++ arrEmit ctx.fmt ind depth 0 (v0 :: vs)) ++
      (closeInner ind (v0 :: vs).length depth ++ [(93 : Nat).toUInt8])) =
      text ++ Write.dump ctx.fmt ind depth (.array (v0 :: vs)) := by
    rw [List.append_assoc, List.append_assoc]
    congr 1
    simpa using array_cons_bytes ctx.fmt ind depth v0 vs
  obtain ⟨rO, m1, hOpen, hpOpen⟩ := write_open_bracket_call (d := 6) ctx.frame
    (evVarAt h0) (evCastI8Const 91 (by decide)) hs (by decide) (by omega)
  rcases hpOpen with ⟨hrO, hs1⟩ | ⟨hrO, outTextO, hsO⟩
  · subst hrO
    have h6 : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
    have hg := (guardNotOk (m := m1) h6 (Or.inr rfl)).1 rfl
    let lcs := (lc.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 0)
    have hset : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcs, m1, false⟩ :=
      ExS.set (EvE.cast (EvE.const _) rfl)
    have h1s : lcs 1 = some (.ptr vb o) := by simp [lcs, Locals.upd, h1]
    have h5s : lcs 5 = some (.int IntTy.u64 0) := by simp [lcs, Locals.upd]
    have hsL0 : BufState m0 m1 b nn S (text ++ [91] ++ arrEmit ctx.fmt ind depth 0 ((v0 :: vs).take 0)) := by
      simpa [arrEmit] using hs1
    obtain ⟨lcbL, mL, rL, hloopL, hpL⟩ := serLoop0Spec
      (vb := vb) (o := o) (blk := blk) (ab := ab) (ablk := ablk) (vs := v0 :: vs) (vids := vids)
      (ind := ind) (depth := depth) ih296 (by omega : ab < 4294967296)
      (fun _ => hSids ab (by simp)) hm0 hSvb hlen hf8 hcnt (fun _ => hmab0) halen hl
      (fun x hx => hSids x (by simp [hx])) (by simpa [IntFit] using hfit : IntFitList (v0 :: vs) = true)
      text hind hdepth1
      (fun i hi => by have := vfRank_lt_list (v0 :: vs) i hi; omega)
      (fun i hi => by have := vfRank_lt_list (v0 :: vs) i hi; omega)
      hroom' (v0 :: vs).length 0 lcs m1 (by omega) (by omega)
      (by simp [lcs, Locals.upd, h0]) h1s (by simp [lcs, Locals.upd, h2]) (by simp [lcs, Locals.upd, h3])
      (by simp [lcs, Locals.upd, h4]) h5s hsL0
    have hseqL0 : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop0)
        rL ⟨lcbL, mL, false⟩ := ExS.seq hset hloopL
    rcases hpL with ⟨hrL, h0L, h1L, h2L, h3L, h4L, hsL⟩ | ⟨hrL, outTextL, hsL⟩
    · subst rL
      obtain ⟨rC, outC, hClose, hpClose⟩ := close_container_call (d := 6) (ch := 93) ctx.frame
        (evVarAt h0L) (evCastI8Const 93 (by decide))
        (evVarAt h2L) (evSerLoadCount h1L (by rw [hsL.frame vb hSvb]; exact hm0) hlen hcnt) (evVarAt h3L)
        hsL (by decide) (by have := hcnt.2.2; omega) (by omega) (by omega) hprod0 (by
          by_cases hc : 0 < ind <;>
            simp [closeInner, gt_iff_lt, hc] at hL ⊢ <;> omega)
      have hseqC : ExS Gen.prog ⟨lcbL, mL, false⟩
          (.seq (.call (some 6) 284 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 93))), (.var 2),
            (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 3)])
            (.ret (some (.var 6)))) (.ret (some rC)) ⟨lcbL.upd 6 rC, outC, false⟩ :=
        ExS.seq hClose (serRetVar (by simp [Locals.upd]))
      have hloopAndClose := ExS.seq hseqL0 hseqC
      have hfull := ExS.seq hOpen (ExS.seq hg hloopAndClose)
      rcases hpClose with ⟨hrC, hsC⟩ | ⟨hrC, outTextC, hsC⟩
      · subst hrC
        refine ⟨.int IntTy.i32 1, lcbL.upd 6 (.int IntTy.i32 1), outC, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact hfull
        · rw [hEq] at hsC; exact hsC
      · subst hrC
        exact ⟨.int IntTy.i32 0, _, outC, hfull, Or.inr ⟨rfl, outTextC, hsC⟩⟩
    · subst rL
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some (.int IntTy.i32 0)))
          ⟨lcbL, mL, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq_ret hseqL0))
      exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextL, hsL⟩⟩
  · subst hrO
    have hg0 := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
      some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl rfl)).2 rfl
    have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_5 (.ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
      ExS.seq hOpen (ExS.seq_ret hg0)
    exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextO, hsO⟩⟩

theorem ser296_object_nil_branch {m0 : Mem} {b nn vb o ind depth : Nat} {S : Nat → Prop}
    {ctx : SerCtx m0 b nn S} {lc : Locals} {m : Mem} {blk text : Block}
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.i32 depth)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) 0)
    (hind : ind < 32768) (hdepth : depth < 32768)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.object [])).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.object [])) r := by
  have hprod0 : ind * depth < 2147483648 := prod_small hind hdepth
  have hL := congrArg List.length (object_nil_bytes ctx.fmt ind depth)
  simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append] at hL hroom
  have hEq : (text ++ [123]) ++ (closeInner ind 0 depth ++ [(125 : Nat).toUInt8]) =
      text ++ Write.dump ctx.fmt ind depth (.object []) := by
    rw [List.append_assoc]
    simpa using congrArg (List.append text) (object_nil_bytes ctx.fmt ind depth)
  obtain ⟨rO, m1, hOpen, hpOpen⟩ := write_open_bracket_call (d := 6) ctx.frame
    (evVarAt h0) (evCastI8Const 123 (by decide)) hs (by decide) (by omega)
  rcases hpOpen with ⟨hrO, hs1⟩ | ⟨hrO, outTextO, hsO⟩
  · subst hrO
    have h6 : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
    have hg := (guardNotOk (m := m1) h6 (Or.inr rfl)).1 rfl
    let lcs := (lc.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 0)
    have hset : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcs, m1, false⟩ :=
      ExS.set (EvE.cast (EvE.const _) rfl)
    have h1s : lcs 1 = some (.ptr vb o) := by simp [lcs, Locals.upd, h1]
    have h5s : lcs 5 = some (.int IntTy.u64 0) := by simp [lcs, Locals.upd]
    have hm1vb : m1 vb = some blk := by rw [hs1.frame vb hSvb]; exact hm0
    have hcf := evSerLoopCond (m := m1) (i := 0) h1s h5s hm1vb hlen hcnt (by omega)
    rw [decide_eq_false (by omega : ¬ (0:Nat) < 0)] at hcf
    have hloop : ExS Gen.prog ⟨lcs, m1, false⟩ tg3json__stringify_value_ex_loop1 .normal ⟨lcs, m1, false⟩ := by
      rw [loop1_full_eq]
      exact ExS.loop_brk (loopCondBrk hcf)
    have hloopS : BufState m0 m1 b nn S (text ++ [123] ++ objEmit ctx.fmt ind depth 0 ([] : List (Bytes × Value))) := by
      simpa [objEmit] using hs1
    have hseqL : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop1)
        .normal ⟨lcs, m1, false⟩ := ExS.seq hset hloop
    have h2l : lcs 2 = some (.int IntTy.i32 ind) := by simp [lcs, Locals.upd, h2]
    have h3l : lcs 3 = some (.int IntTy.i32 depth) := by simp [lcs, Locals.upd, h3]
    obtain ⟨rC, outC, hClose, hpClose⟩ := close_container_call (d := 6) (ch := 125) ctx.frame
      (evVarAt (show lcs 0 = some (.ptr b 0) by simp [lcs, Locals.upd, h0])) (evCastI8Const 125 (by decide))
      (evVarAt h2l) (evSerLoadCount h1s hm1vb hlen hcnt) (evVarAt h3l) hloopS (by decide) (by omega)
      (by omega) (by omega) hprod0 (by
        simp only [objEmit, List.length_append, List.length_cons, List.length_nil] at hroom hL ⊢
        split <;> omega)
    rcases hpClose with ⟨hrC, hsC⟩ | ⟨hrC, outTextC, hsC⟩
    · subst hrC
      have hret := ExS.seq hClose (serRetVar (d := 6) (v := .int IntTy.i32 1) (by simp [Locals.upd]))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some (.int IntTy.i32 1)))
          ⟨lcs.upd 6 (.int IntTy.i32 1), outC, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq hseqL hret))
      refine ⟨_, _, _, hfull, Or.inl ⟨rfl, ?_⟩⟩
      simp only [objEmit, List.append_nil] at hsC
      rw [hEq] at hsC
      exact hsC
    · subst hrC
      have hret := ExS.seq hClose (serRetVar (d := 6) (v := .int IntTy.i32 0) (by simp [Locals.upd]))
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some (.int IntTy.i32 0)))
          ⟨lcs.upd 6 (.int IntTy.i32 0), outC, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq hseqL hret))
      exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextC, hsC⟩⟩
  · subst hrO
    have hg0 := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
      some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl rfl)).2 rfl
    have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
      ExS.seq hOpen (ExS.seq_ret hg0)
    exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextO, hsO⟩⟩


theorem ser296_object_cons_branch {m0 : Mem} {b nn vb o ab ind depth : Nat} {S : Nat → Prop}
    {ctx : SerCtx m0 b nn S} {R : Nat} {lc : Locals} {m : Mem} {blk ablk text : Block}
    {k : Bytes} {v0 : Value} {es : List (Bytes × Value)} {eids : List Nat}
    (ih296 : BodyIH296 m0 b nn S ctx R)
    (h0 : lc 0 = some (.ptr b 0)) (h1 : lc 1 = some (.ptr vb o)) (h2 : lc 2 = some (.int IntTy.i32 ind))
    (h3 : lc 3 = some (.int IntTy.i32 depth)) (h4 : lc 4 = some (.ptr nn 0))
    (hSvb : S vb) (hSids : ∀ x ∈ ab :: eids, S x) (hs : BufState m0 m b nn S text)
    (hm0 : m0 vb = some blk) (hlen : o + 24 ≤ blk.length)
    (hab : ab < 4294967295) (hmab0 : m0 ab = some ablk)
    (halen : 24 * ((k, v0) :: es).length ≤ ablk.length)
    (hf8 : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hcnt : Fld blk (o + 16) ((k, v0) :: es).length)
    (hl : ObjListAt m0 ab 0 ((k, v0) :: es) eids) (hfit : IntFit (.object ((k, v0) :: es)) = true)
    (hind : ind < 32768) (hdepth : depth + vfValRank (.object ((k, v0) :: es)) < 32768)
    (hrank : vfValRank (.object ((k, v0) :: es)) < R + 1)
    (hroom : (text ++ Write.dump ctx.fmt ind depth (.object ((k, v0) :: es))).length + 1048576 <
      18446744073709551616) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth (.object ((k, v0) :: es))) r := by
  have hvr : vfValRank (.object ((k, v0) :: es)) = 1 + vfObjRank ((k, v0) :: es) := rfl
  rw [hvr] at hdepth hrank
  have hdepth0 : depth < 32768 := by omega
  have hdepth1 : depth + 1 < 32768 := by omega
  have hprod0 : ind * depth < 2147483648 := prod_small hind hdepth0
  have hL := congrArg List.length (obj_cons_bytes ctx.fmt ind depth k v0 es)
  have hroom' := hroom
  simp only [List.length_append, List.length_cons, List.length_nil] at hL hroom
  have hEq : ((text ++ [123] ++ objEmit ctx.fmt ind depth 0 ((k, v0) :: es)) ++
      (closeInner ind ((k, v0) :: es).length depth ++ [(125 : Nat).toUInt8])) =
      text ++ Write.dump ctx.fmt ind depth (.object ((k, v0) :: es)) := by
    rw [List.append_assoc, List.append_assoc]
    congr 1
    simpa using obj_cons_bytes ctx.fmt ind depth k v0 es
  obtain ⟨rO, m1, hOpen, hpOpen⟩ := write_open_bracket_call (d := 6) ctx.frame
    (evVarAt h0) (evCastI8Const 123 (by decide)) hs (by decide) (by omega)
  rcases hpOpen with ⟨hrO, hs1⟩ | ⟨hrO, outTextO, hsO⟩
  · subst hrO
    have h6 : (lc.upd 6 (.int IntTy.i32 1)) 6 = some (.int IntTy.i32 1) := by simp [Locals.upd]
    have hg := (guardNotOk (m := m1) h6 (Or.inr rfl)).1 rfl
    let lcs := (lc.upd 6 (.int IntTy.i32 1)).upd 5 (.int IntTy.u64 0)
    have hset : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨lcs, m1, false⟩ :=
      ExS.set (EvE.cast (EvE.const _) rfl)
    have h1s : lcs 1 = some (.ptr vb o) := by simp [lcs, Locals.upd, h1]
    have h5s : lcs 5 = some (.int IntTy.u64 0) := by simp [lcs, Locals.upd]
    have hsL0 : BufState m0 m1 b nn S (text ++ [123] ++ objEmit ctx.fmt ind depth 0 (((k, v0) :: es).take 0)) := by
      simpa [objEmit] using hs1
    obtain ⟨lcbL, mL, rL, hloopL, hpL⟩ := serLoop1Spec
      (vb := vb) (o := o) (blk := blk) (ab := ab) (ablk := ablk) (es := (k, v0) :: es) (eids := eids)
      (ind := ind) (depth := depth) ih296 (by omega : ab < 4294967296)
      (fun _ => hSids ab (by simp)) hm0 hSvb hlen hf8 hcnt (fun _ => hmab0) halen hl
      (fun x hx => hSids x (by simp [hx])) (by simpa [IntFit] using hfit : IntFitEntries ((k, v0) :: es) = true)
      text hind hdepth1
      (fun i hi => by have := vfRank_lt_entries ((k, v0) :: es) i hi; omega)
      (fun i hi => by have := vfRank_lt_entries ((k, v0) :: es) i hi; omega)
      hroom' ((k, v0) :: es).length 0 lcs m1 (by omega) (by omega)
      (by simp [lcs, Locals.upd, h0]) h1s (by simp [lcs, Locals.upd, h2]) (by simp [lcs, Locals.upd, h3])
      (by simp [lcs, Locals.upd, h4]) h5s hsL0
    have hseqL0 : ExS Gen.prog ⟨(lc.upd 6 (.int IntTy.i32 1)), m1, false⟩
        (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) tg3json__stringify_value_ex_loop1)
        rL ⟨lcbL, mL, false⟩ := ExS.seq hset hloopL
    rcases hpL with ⟨hrL, h0L, h1L, h2L, h3L, h4L, hsL⟩ | ⟨hrL, outTextL, hsL⟩
    · subst rL
      obtain ⟨rC, outC, hClose, hpClose⟩ := close_container_call (d := 6) (ch := 125) ctx.frame
        (evVarAt h0L) (evCastI8Const 125 (by decide))
        (evVarAt h2L) (evSerLoadCount h1L (by rw [hsL.frame vb hSvb]; exact hm0) hlen hcnt) (evVarAt h3L)
        hsL (by decide) (by have := hcnt.2.2; omega) (by omega) (by omega) hprod0 (by
          by_cases hc : 0 < ind <;>
            simp [closeInner, gt_iff_lt, hc] at hL ⊢ <;> omega)
      have hseqC : ExS Gen.prog ⟨lcbL, mL, false⟩
          (.seq (.call (some 6) 284 [(.var 0), (.cast IntTy.i8 (.const (.int IntTy.i32 125))), (.var 2),
            (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 3)])
            (.ret (some (.var 6)))) (.ret (some rC)) ⟨lcbL.upd 6 rC, outC, false⟩ :=
        ExS.seq hClose (serRetVar (by simp [Locals.upd]))
      have hloopAndClose := ExS.seq hseqL0 hseqC
      have hfull := ExS.seq hOpen (ExS.seq hg hloopAndClose)
      rcases hpClose with ⟨hrC, hsC⟩ | ⟨hrC, outTextC, hsC⟩
      · subst hrC
        refine ⟨.int IntTy.i32 1, lcbL.upd 6 (.int IntTy.i32 1), outC, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · exact hfull
        · rw [hEq] at hsC; exact hsC
      · subst hrC
        exact ⟨.int IntTy.i32 0, _, outC, hfull, Or.inr ⟨rfl, outTextC, hsC⟩⟩
    · subst rL
      have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some (.int IntTy.i32 0)))
          ⟨lcbL, mL, false⟩ :=
        ExS.seq hOpen (ExS.seq hg (ExS.seq_ret hseqL0))
      exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextL, hsL⟩⟩
  · subst hrO
    have hg0 := (guardNotOk (m := m1) (show (lc.upd 6 (.int IntTy.i32 0)) 6 =
      some (.int IntTy.i32 0) by simp [Locals.upd]) (Or.inl rfl)).2 rfl
    have hfull : ExS Gen.prog ⟨lc, m, false⟩ b296_6 (.ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 6 (.int IntTy.i32 0), m1, false⟩ :=
      ExS.seq hOpen (ExS.seq_ret hg0)
    exact ⟨_, _, _, hfull, Or.inr ⟨rfl, outTextO, hsO⟩⟩



def c296 (k : Nat) : Expr :=
  .bin .eq (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 1) 0)))
    (.const (.int IntTy.u32 k))
def b296_0 : Stmt :=
  (.seq (.call (some 6) 287 [(.var 0), (.const (.int IntTy.i32 0)), (.const (.int IntTy.i32 0))]) (.ret (some (.var 6))))
def b296_1 : Stmt :=
  (.seq (.call (some 6) 287 [(.var 0), (.const (.int IntTy.i32 1)), (.load (.int IntTy.i32) (.field (.field (.var 1) 8) 0))]) (.ret (some (.var 6))))
def b296_2 : Stmt :=
  (.seq (.call (some 6) 286 [(.var 0), (.load (.int IntTy.i64) (.field (.field (.var 1) 8) 0)), (.var 4)]) (.ret (some (.var 6))))
def b296_3 : Stmt :=
  (.seq (.callS (some 7) 372 [(.load .f64 (.field (.field (.var 1) 8) 0)), (.var 4)])
    (.seq (.call (some 6) 291 [(.var 0), (.var 4), (.cast IntTy.u64 (.bin .sub none (.var 7) (.var 4)))]) (.ret (some (.var 6)))))
def b296_4 : Stmt :=
  (.seq (.call (some 6) 289 [(.var 0), (.load .ptr (.field (.field (.field (.var 1) 8) 0) 0)), (.load (.int IntTy.u64) (.field (.field (.field (.var 1) 8) 0) 8)), (.var 4)]) (.ret (some (.var 6))))
def chain7 : Stmt :=
  .ite (c296 0) b296_0 (.ite (c296 1) b296_1 (.ite (c296 2) b296_2
    (.ite (c296 3) b296_3 (.ite (c296 4) b296_4 (.ite (c296 5) b296_5
      (.ite (c296 6) b296_6 .skip))))))
theorem body296_eq : Gen.tg3json__stringify_value_ex.body =
    .seq chain7 (.ret (some (.const (.int IntTy.i32 0)))) := by
  rfl

def serChain (l : List (Expr × Stmt)) : Stmt :=
  match l with
  | [] => .skip
  | (c, b) :: t => .ite c b (serChain t)

theorem serChain_nth {l : List (Expr × Stmt)} {k : Nat} {s s' : State} {r : Val}
    (hk : k < l.length)
    (hcond : EvE Gen.prog s (l[k]'hk).1 (boolVal true))
    (hbody : ExS Gen.prog s (l[k]'hk).2 (.ret (some r)) s')
    (hbefore : ∀ j (hj : j < k), EvE Gen.prog s (l[j]'(by omega)).1 (boolVal false)) :
    ExS Gen.prog s (serChain l) (.ret (some r)) s' := by
  induction l generalizing k with
  | nil => simp at hk
  | cons cb t ih =>
    cases k with
    | zero =>
      simp only [serChain, List.getElem_cons_zero] at hcond hbody
      exact ExS.ite hcond (truthy_boolVal true) hbody
    | succ k' =>
      simp only [serChain]
      have htail : ExS Gen.prog s (serChain t) (.ret (some r)) s' := by
        apply ih (k := k') (by simpa using hk)
        · simpa using hcond
        · simpa using hbody
        · intro j hj
          exact hbefore (j + 1) (by omega)
      exact ExS.ite (hbefore 0 (by omega)) (truthy_boolVal false) htail

def chain7List : List (Expr × Stmt) :=
  [(c296 0, b296_0), (c296 1, b296_1), (c296 2, b296_2),
   (c296 3, b296_3), (c296 4, b296_4), (c296 5, b296_5), (c296 6, b296_6)]

theorem chain7_eq_serChain : chain7 = serChain chain7List := rfl

theorem serBody296_of_ih {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {ctx : SerCtx m0 b nn S} {R : Nat}
    (ih : BodyIH296 m0 b nn S ctx R) : BodyIH296 m0 b nn S ctx (R + 1) := by
  intro lc m vb o v ids ind depth text h0 h1 h2 h3 h4 hs hval hSids hSvb hfit hind hbud hroom hrank
  have hwrap : ∀ {r : Val} {lcb : Locals} {out : Mem},
      ExS Gen.prog ⟨lc, m, false⟩ chain7 (.ret (some r)) ⟨lcb, out, false⟩ →
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_value_ex.body (.ret (some r)) ⟨lcb, out, false⟩ := by
    intro r lcb out hc
    rw [body296_eq]
    exact ExS.seq_ret hc
  have hdepth0 : depth < 32768 := by have := vfValRank_pos v; omega
  cases hval with
  | null hm0 _ hlen htag =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_null_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 hSvb hs hm0 htag hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 0) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 0) (by omega) true (by decide)
    · exact hbT
    · intro j hj; omega
  | bool hm0 _ hlen htag hf8 =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_bool_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 hSvb hs hm0 hlen hf8 hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 1) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 1) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ 1 ≤ j := by omega
      rcases this with rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · omega
  | int hm0 _ hlen htag hf8 =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_int_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 h4 hSvb hs hm0 hlen hf8 hfit hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 2) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 2) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
      rcases this with rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · omega
  | real hm0 _ hlen htag hf8 =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_real_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 h4 hSvb hs hm0 hlen hf8 hfit hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 3) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 3) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
      rcases this with rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · omega
  | string hm0 _ hlen htag hf8 hf16 hstr _ _ =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_str_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 h4 hSvb hSids hs hm0 hlen hf8 hf16 hstr hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 4) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 4) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j := by omega
      rcases this with rfl | rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 3) (by omega) false (by decide))
      · omega
  | array_nil hm0 _ hlen htag _ hcnt =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_array_nil_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 h2 h3 h4 hSvb hs hm0 hlen hcnt hind hdepth0 hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 5) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 5) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 3) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 4) (by omega) false (by decide))
      · omega
  | array_cons hm0 _ hlen htag hab _ _ hablk hf8 hcnt hl _ _ =>
    obtain ⟨ablk, hmab0, halen⟩ := hablk
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_array_cons_branch (ctx := ctx) ih
      h0 h1 h2 h3 h4 hSvb hSids hs hm0 hlen hab hmab0 halen hf8 hcnt hl hfit hind hbud hrank hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 5) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 5) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 3) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 4) (by omega) false (by decide))
      · omega
  | object_nil hm0 _ hlen htag _ hcnt =>
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_object_nil_branch (ctx := ctx) (ind := ind) (depth := depth)
      h0 h1 h2 h3 h4 hSvb hs hm0 hlen hcnt hind hdepth0 hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 6) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 6) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 3) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 4) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 5) (by omega) false (by decide))
      · omega
  | object_cons hm0 _ hlen htag hab _ _ hablk hf8 hcnt hl _ _ =>
    obtain ⟨ablk, hmab0, halen⟩ := hablk
    obtain ⟨r, lcb, out, hbT, hp⟩ := ser296_object_cons_branch (ctx := ctx) ih
      h0 h1 h2 h3 h4 hSvb hSids hs hm0 hlen hab hmab0 halen hf8 hcnt hl hfit hind hbud hrank hroom
    refine ⟨r, lcb, out, hwrap ?_, hp⟩
    rw [chain7_eq_serChain]
    apply serChain_nth (k := 6) (by decide)
    · exact tagEqU32_ser (m := m) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (j := 1) (t := 6) (by omega) true (by decide)
    · exact hbT
    · intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 0) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 1) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 2) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 3) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 4) (by omega) false (by decide))
      · exact (tagEqU32_ser (m := m) (j := 1) h1 (by rw [hs.frame vb hSvb]; exact hm0) htag (t := 5) (by omega) false (by decide))
      · omega

theorem BodyIH296_all (m0 : Mem) (b nn : Nat) (S : Nat → Prop) (ctx : SerCtx m0 b nn S) :
    ∀ R, BodyIH296 m0 b nn S ctx R := by
  intro R
  induction R with
  | zero =>
    intro lc m vb o v ids ind depth text h0 h1 h2 h3 h4 hs hval hSids hSvb hfit hind hbud hroom hrank
    have := vfValRank_pos v
    omega
  | succ R ihR => exact serBody296_of_ih ihR


/-- Statement-level call contract for `296` (`tg3json__stringify_value_ex`). -/
theorem stringify_value_ex_call {m0 : Mem} {b nn vb o ind depth d : Nat} {S : Nat → Prop}
    {ctx : SerCtx m0 b nn S} {lc : Locals} {m : Mem} {blk text : Block}
    {v : Value} {ids : List Nat} {a0 a1 a2 a3 a4 : Expr}
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (.ptr vb o))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.int IntTy.i32 ind))
    (ha3 : EvE Gen.prog ⟨lc, m, false⟩ a3 (.int IntTy.i32 depth))
    (ha4 : EvE Gen.prog ⟨lc, m, false⟩ a4 (.ptr nn 0))
    (hs : BufState m0 m b nn S text) (hval : ValAt m0 vb o v ids)
    (hSids : ∀ x ∈ ids, S x) (hSvb : S vb) (hfit : IntFit v = true)
    (hind : ind < 32768) (hbud : depth + vfValRank v < 32768)
    (hroom : (text ++ Write.dump ctx.fmt ind depth v).length + 1048576 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 296 [a0, a1, a2, a3, a4]) .normal
        ⟨lc.upd d r, out, false⟩ ∧ LeafPost m0 out b nn S text (Write.dump ctx.fmt ind depth v) r := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2, a3, a4]
      [.ptr b 0, .ptr vb o, .int IntTy.i32 ind, .int IntTy.i32 depth, .ptr nn 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 (EvArgs.cons ha3 (EvArgs.cons ha4 EvArgs.nil))))
  have hfid : Gen.prog 296 = some Gen.tg3json__stringify_value_ex := rfl
  have hih := BodyIH296_all m0 b nn S ctx (vfValRank v + 1) (lc := frameLocals [0, 1, 2, 3, 4]
      [.ptr b 0, .ptr vb o, .int IntTy.i32 ind, .int IntTy.i32 depth, .ptr nn 0])
    (m := m) (text := text) (v := v) (ids := ids) (ind := ind) (depth := depth)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hs hval hSids hSvb hfit hind hbud hroom (by omega)
  obtain ⟨r, lcb, out, hb, hp⟩ := hih
  exact ⟨r, out, ExS.call_dst hargs hfid rfl hb, hp⟩

end GlTF.C.Proofs
