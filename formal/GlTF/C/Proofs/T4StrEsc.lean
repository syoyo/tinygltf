import GlTF.C.Proofs.T4StrBuf
import GlTF.C.Proofs.T4Hex

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem stringLoop_quote (acc rest : Bytes) : stringLoop acc (0x22 :: rest) = some (acc, rest) := by
  rw [stringLoop.eq_def]; simp

theorem stringLoop_esc (acc rest : Bytes) :
    stringLoop acc (0x5C :: rest) =
      match escDecode rest with
      | none => none
      | some (out, r) => stringLoop (acc ++ out) r := by
  rw [stringLoop.eq_def]
  simp only [show (0x5C : UInt8) ≠ 0x22 by decide, if_false, if_true]
  cases rest with
  | nil => rfl
  | cons e bs' =>
    simp only [escDecode]
    by_cases h1 : e = 0x22; · simp [h1]
    by_cases h2 : e = 0x5C; · simp [h2]
    by_cases h3 : e = 0x2F; · simp [h3]
    by_cases h4 : e = 0x62; · simp [h4]
    by_cases h5 : e = 0x66; · simp [h5]
    by_cases h6 : e = 0x6E; · simp [h6]
    by_cases h7 : e = 0x72; · simp [h7]
    by_cases h8 : e = 0x74; · simp [h8]
    by_cases h9 : e = 0x75
    · simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, if_true, if_false]
      cases hex4 bs' with
      | none => rfl
      | some cp =>
        simp only
        by_cases c1 : 0xD800 ≤ cp ∧ cp ≤ 0xDBFF
        · simp only [c1, if_true, and_self]
          match bs' with
          | _ :: _ :: _ :: _ :: h1 :: h2 :: l1 :: l2 :: l3 :: l4 :: bs'' =>
            simp only
            by_cases c2 : h1 = 0x5C ∧ h2 = 0x75
            · simp only [c2, if_true, and_self]
              cases hex4 [l1, l2, l3, l4] with
              | none => rfl
              | some low =>
                simp only
                by_cases c3 : 0xDC00 ≤ low ∧ low ≤ 0xDFFF
                · simp [c3]
                · simp [c3]
            · simp [c2]
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
          | [_, _, _, _, _, _, _, _, _] => rfl
        · simp only [c1, if_false]
          by_cases c2 : 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF
          · simp [c2]
          · simp [c2]
            by_cases c3 : cp ≤ 0x10FFFF
            · simp [c3]
            · simp [c3]
    · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem stringLoop_ctrl (acc rest : Bytes) (b : UInt8) (hb : b.toNat < 0x20) :
    stringLoop acc (b :: rest) = none := by
  rw [stringLoop.eq_def]
  have h1 : b ≠ 0x22 := by intro h; subst h; simp at hb
  have h2 : b ≠ 0x5C := by intro h; subst h; simp at hb
  simp [h1, h2, hb]

theorem stringLoop_plain (acc rest : Bytes) (b : UInt8) (h1 : b ≠ 0x22) (h2 : b ≠ 0x5C)
    (h3 : 0x20 ≤ b.toNat) : stringLoop acc (b :: rest) = stringLoop (acc ++ [b]) rest := by
  rw [stringLoop.eq_def]
  simp [h1, h2, Nat.not_lt.mpr h3]

theorem stringLoop_nil (acc : Bytes) : stringLoop acc [] = none := by
  rw [stringLoop.eq_def]

/-! ## `tg3json__str_escape` (79): structure of the body -/

def escR0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def escCur : Expr := .load .ptr (.field (.var 0) 0)
def escDiff : Expr :=
  .cast ⟨64, false⟩ (.bin .sub none (.load .ptr (.field (.var 0) 8)) (.load .ptr (.field (.var 0) 0)))
def escG (n : Nat) : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) escDiff (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ n)))) escR0 .skip
def escIdx (j : Nat) : Expr := .index escCur (.const (.int ⟨32, true⟩ j)) 1
def escHex (j : Nat) : Stmt := .call (some 4) 54 [escIdx j, .field (.var 0) 96]
def escN : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 4)) escR0 .skip
def escAdv (j : Nat) : Stmt := .store .ptr (.field (.var 0) 0) (escIdx j)
def escByteNe (j K : Nat) : Expr :=
  .bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (escIdx j)))
    (.const (.int ⟨32, true⟩ K))
def escUcp : Expr := .load (.int ⟨32, false⟩) (.field (.var 0) 96)
def escRng (lo hi : Nat) : Expr :=
  .land (.bin .ge (some ⟨32, false⟩) (.var 3) (.const (.int ⟨32, false⟩ lo)))
    (.bin .le (some ⟨32, false⟩) (.var 3) (.const (.int ⟨32, false⟩ hi)))
def escEq (K : Nat) : Expr :=
  .bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1)) (.const (.int ⟨32, true⟩ K))
def escSet (v : Nat) : Stmt := .set 2 (.const (.int ⟨32, false⟩ v))

def escS0 : Stmt := .set 1 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) escCur))
def escCH : Stmt :=
  .ite (.lor (.lor (escEq 34) (escEq 92)) (escEq 47)) (.set 2 (.cast ⟨32, false⟩ (.var 1)))
  (.ite (escEq 98) (escSet 8) (.ite (escEq 102) (escSet 12) (.ite (escEq 110) (escSet 10)
  (.ite (escEq 114) (escSet 13) (.ite (escEq 116) (escSet 9) (.ite (escEq 117) (escSet 256)
  escR0))))))
def escPutArgs : List Expr :=
  [(.var 0), (.var 2), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
   (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))]
def escP1 : Stmt :=
  .ite (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 256)))
    (.seq (.call (some 4) 77 escPutArgs) (.ret (some (.var 4)))) .skip
def escS3 : Stmt := .set 3 escUcp
def escLO : Stmt := .ite (escRng 56320 57343) escR0 .skip
def escCHK : Stmt := .ite (.lor (escByteNe 5 92) (escByteNe 6 117)) escR0 .skip
def escLR : Stmt :=
  .ite (.lor (.bin .lt (some ⟨32, false⟩) escUcp (.const (.int ⟨32, false⟩ 56320)))
    (.bin .gt (some ⟨32, false⟩) escUcp (.const (.int ⟨32, false⟩ 57343)))) escR0 .skip
def escCombE : Expr :=
  .bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 65536)) (.bin .bor (some ⟨32, false⟩)
    (.bin .shl (some ⟨32, false⟩) (.bin .sub (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ 55296))) (.const (.int ⟨32, true⟩ 10)))
    (.bin .sub (some ⟨32, false⟩) escUcp (.const (.int ⟨32, false⟩ 56320))))
def escHB : Stmt :=
  .seq (escG 11) (.seq escCHK (.seq (escHex 7) (.seq escN (.seq escLR
    (.seq (.set 3 escCombE) (escAdv 6))))))
def escHI : Stmt := .ite (escRng 55296 56319) escHB .skip
def escTail : Stmt := .seq (escAdv 4) (.seq (.call (some 4) 78 [(.var 0), (.var 3)]) (.ret (some (.var 4))))
def escU : Stmt :=
  .seq (escG 5) (.seq (escHex 1) (.seq escN (.seq escS3 (.seq escLO (.seq escHI escTail)))))

theorem esc_body_eq : Gen.tg3json__str_escape.body = .seq escS0 (.seq escCH (.seq escP1 escU)) := rfl

/-! ## Evaluation facts in a frame where local 0 is the parser -/

theorem esc_evCur {l : Locals} {m : Mem} {pp pb k : Nat} {W : PV}
    (h0 : l 0 = some (.ptr pp 0)) (hpp : m pp = some W.enc) (hW : W.WF) (hcur : CurAt W pb k)
    (hpb : pb < 4294967295) (hk : k < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩ escCur (.ptr pb k) := by
  have hf : Fld W.enc 0 (ptrPack (.ptr pb k)) := by rw [← hcur]; exact PV.fld_cur hW
  exact evLoadPtrK (evField0 h0 hpp (by simp)) hpp hf hpb hk

theorem esc_evEnd {l : Locals} {m : Mem} {pp pb e : Nat} {W : PV}
    (h0 : l 0 = some (.ptr pp 0)) (hpp : m pp = some W.enc) (hW : W.WF) (hend : EndAt W pb e)
    (hpb : pb < 4294967295) (he : e < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩ (.load .ptr (.field (.var 0) 8)) (.ptr pb e) := by
  have hf : Fld W.enc 8 (ptrPack (.ptr pb e)) := by rw [← hend]; exact PV.fld_endp hW
  exact evLoadPtrK (evField0 h0 hpp (by simp)) hpp hf hpb he

theorem esc_evIdx {l : Locals} {m : Mem} {pb k j : Nat} {inp : Bytes}
    (hc : EvE Gen.prog ⟨l, m, false⟩ escCur (.ptr pb k)) (hm : m pb = some inp)
    (hj : j < 128) (hkj : k + j ≤ inp.length) :
    EvE Gen.prog ⟨l, m, false⟩ (escIdx j) (.ptr pb (k + j)) := by
  refine EvE.index hc (EvE.const _) ?_
  have hji : IntTy.toInt ⟨32, true⟩ j = j := by
    simp [IntTy.toInt, IntTy.modulus]; omega
  simp [ptrAdd, hm]
  rw [hji, if_pos (by omega)]
  congr 2

theorem esc_evDiff {l : Locals} {m : Mem} {pp pb k e : Nat} {W : PV}
    (h0 : l 0 = some (.ptr pp 0)) (hpp : m pp = some W.enc) (hW : W.WF) (hcur : CurAt W pb k)
    (hend : EndAt W pb e) (hpb : pb < 4294967295) (hke : k ≤ e) (he : e < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩ escDiff (.int IntTy.u64 (e - k)) := by
  refine EvE.cast (EvE.bin (esc_evEnd h0 hpp hW hend hpb he)
    (esc_evCur h0 hpp hW hcur hpb (by omega)) (by simp [evalBin, isPtr, ptrDiff]; rfl)) ?_
  simp only [evalCast, IntTy.i64, IntTy.u64, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  simp
  omega

theorem esc_evG (n : Nat) (hn : n < 128) {l : Locals} {m : Mem} {d : Nat}
    (hd : EvE Gen.prog ⟨l, m, false⟩ escDiff (.int IntTy.u64 d)) (hd' : d < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩
      (.bin .lt (some ⟨64, false⟩) escDiff (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ n))))
      (boolVal (decide (d < n))) := by
  refine EvE.bin hd (EvE.cast (EvE.const _) rfl) ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.wrap, IntTy.toInt,
    IntTy.modulus]
  have h1 : ¬ 2147483648 ≤ n := by omega
  simp only [h1, if_false]
  congr 1
  apply decide_eq_decide.mpr
  omega

theorem esc_evByte {l : Locals} {m : Mem} {pb o : Nat} {inp : Bytes} {c : UInt8} {e : Expr}
    (he : EvE Gen.prog ⟨l, m, false⟩ e (.ptr pb o)) (hm : m pb = some inp)
    (hc : inp[o]? = some c) :
    EvE Gen.prog ⟨l, m, false⟩ (.load (.int ⟨8, true⟩) e) (.int IntTy.i8 c.toNat) := by
  have ho : o < inp.length := by
    rcases Nat.lt_or_ge o inp.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; cases hc
  exact EvE.load he (load_i8_byte m pb inp o c hm ho hc)

theorem esc_i8_eq (n K : Nat) (hn : n < 256) (hK : K < 128) :
    (IntTy.i32.toInt (IntTy.i32.wrap (IntTy.i8.toInt n)) = IntTy.i32.toInt K) ↔ n = K := by
  obtain ⟨r1, r2⟩ := i8_toInt_range n hn
  rw [i32_toInt_wrap _ (by omega) (by omega)]
  have e2 : IntTy.i32.toInt K = K := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]; simp; omega
  rw [e2]
  simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
  constructor
  · intro h; split at h <;> simp_all <;> omega
  · intro h; subst h; simp; omega

theorem esc_evByteNe {l : Locals} {m : Mem} {pb o j K : Nat} {inp : Bytes} {c : UInt8}
    (he : EvE Gen.prog ⟨l, m, false⟩ (escIdx j) (.ptr pb o)) (hm : m pb = some inp)
    (hc : inp[o]? = some c) (hK : K < 128) :
    EvE Gen.prog ⟨l, m, false⟩ (escByteNe j K) (boolVal (decide (c.toNat ≠ K))) := by
  refine EvE.bin (EvE.cast (esc_evByte he hm hc) rfl) (EvE.const _) ?_
  have := esc_i8_eq c.toNat K (UInt8.toNat_lt c) hK
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf]
  simp only [Bool.false_and, Bool.false_eq_true, if_false, if_true, Res.bind_eq, Res.bind_ok]
  simp only [IntTy.i32] at this
  rw [decide_eq_decide.mpr (not_congr this)]
  rfl

theorem esc_S0 {l : Locals} {m : Mem} {pb k : Nat} {inp : Bytes} {c : UInt8}
    (hc : EvE Gen.prog ⟨l, m, false⟩ escCur (.ptr pb k)) (hm : m pb = some inp)
    (hck : inp[k]? = some c) :
    ExS Gen.prog ⟨l, m, false⟩ escS0 .normal ⟨l.upd 1 (.int ⟨8, false⟩ c.toNat), m, false⟩ := by
  refine ExS.set (EvE.cast (esc_evByte hc hm hck) ?_)
  have := UInt8.toNat_lt c
  simp only [evalCast, IntTy.i8, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  simp
  split <;> omega

theorem esc_evEq {l : Locals} {m : Mem} {n : Nat} (K : Nat) (h1 : l 1 = some (.int ⟨8, false⟩ n))
    (hn : n < 256) (hK : K < 256) :
    EvE Gen.prog ⟨l, m, false⟩ (escEq K) (boolVal (decide (n = K))) := by
  refine EvE.bin (EvE.cast (EvE.var h1) rfl) (EvE.const _) ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  rw [Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬ 2147483648 ≤ n := by omega
  have h2 : ¬ 2147483648 ≤ K := by omega
  simp only [h1, h2, if_false]
  congr 1
  apply decide_eq_decide.mpr
  omega

/-- The escape letter code table (`b` in the C source; 256 marks `\u`). -/
def escB (n : Nat) : Nat :=
  if n = 34 ∨ n = 92 ∨ n = 47 then n else if n = 98 then 8 else if n = 102 then 12
  else if n = 110 then 10 else if n = 114 then 13 else if n = 116 then 9 else 256

def IsEsc (n : Nat) : Prop :=
  n = 34 ∨ n = 92 ∨ n = 47 ∨ n = 98 ∨ n = 102 ∨ n = 110 ∨ n = 114 ∨ n = 116 ∨ n = 117

theorem esc_ite {s s' : State} {c : Expr} {P : Prop} [Decidable P] {a b : Stmt} {o : Outcome}
    (hc : EvE Gen.prog s c (boolVal (decide P))) (h : ExS Gen.prog s (if P then a else b) o s') :
    ExS Gen.prog s (.ite c a b) o s' := by
  refine ExS.ite hc (truthy_boolVal _) ?_
  by_cases hP : P <;> simp [hP] at h ⊢ <;> exact h

theorem esc_CH {l : Locals} {m : Mem} {n : Nat} (h1 : l 1 = some (.int ⟨8, false⟩ n))
    (hn : n < 256) :
    (IsEsc n → ExS Gen.prog ⟨l, m, false⟩ escCH .normal
        ⟨l.upd 2 (.int ⟨32, false⟩ (escB n)), m, false⟩) ∧
    (¬ IsEsc n → ExS Gen.prog ⟨l, m, false⟩ escCH (.ret (some (.int IntTy.i32 0)))
        ⟨l, m, false⟩) := by
  have E := fun K hK => esc_evEq (m := m) K h1 hn hK
  have hor : EvE Gen.prog ⟨l, m, false⟩ (.lor (.lor (escEq 34) (escEq 92)) (escEq 47))
      (boolVal (decide (n = 34 ∨ n = 92 ∨ n = 47))) := by
    by_cases a : n = 34
    · have := EvE.lor_true (b := escEq 47)
        (EvE.lor_true (b := escEq 92) (E 34 (by omega)) (by simp [a, truthy_boolVal]))
        (truthy_boolVal true)
      simpa [a] using this
    · by_cases b : n = 92
      · have := EvE.lor_true (b := escEq 47)
          (EvE.lor_false (E 34 (by omega)) (by simp [a, truthy_boolVal]) (E 92 (by omega))
            (truthy_boolVal _)) (by simp [b, truthy_boolVal])
        simpa [b] using this
      · have := EvE.lor_false
          (EvE.lor_false (E 34 (by omega)) (by simp [a, truthy_boolVal]) (E 92 (by omega))
            (truthy_boolVal _)) (by simp [b, truthy_boolVal]) (E 47 (by omega))
            (truthy_boolVal _)
        simpa [a, b] using this
  have hset : ∀ v, ExS Gen.prog ⟨l, m, false⟩ (escSet v) .normal
      ⟨l.upd 2 (.int ⟨32, false⟩ v), m, false⟩ := fun v => ExS.set (EvE.const _)
  unfold escCH
  constructor
  · intro hE
    refine esc_ite hor ?_
    by_cases a : n = 34 ∨ n = 92 ∨ n = 47
    · rw [if_pos a]
      refine ExS.set (EvE.cast (EvE.var h1) ?_)
      simp [evalCast, escB, a, IntTy.modulus]; omega
    rw [if_neg a]
    refine esc_ite (E 98 (by omega)) ?_
    by_cases b : n = 98
    · rw [if_pos b]; have := hset 8; simpa [escB, b] using this
    rw [if_neg b]
    refine esc_ite (E 102 (by omega)) ?_
    by_cases b2 : n = 102
    · rw [if_pos b2]; have := hset 12; simpa [escB, b2] using this
    rw [if_neg b2]
    refine esc_ite (E 110 (by omega)) ?_
    by_cases b3 : n = 110
    · rw [if_pos b3]; have := hset 10; simpa [escB, b3] using this
    rw [if_neg b3]
    refine esc_ite (E 114 (by omega)) ?_
    by_cases b4 : n = 114
    · rw [if_pos b4]; have := hset 13; simpa [escB, b4] using this
    rw [if_neg b4]
    refine esc_ite (E 116 (by omega)) ?_
    by_cases b5 : n = 116
    · rw [if_pos b5]; have := hset 9; simpa [escB, b5] using this
    rw [if_neg b5]
    refine esc_ite (E 117 (by omega)) ?_
    have b6 : n = 117 := by unfold IsEsc at hE; omega
    rw [if_pos b6]; have := hset 256
    simpa [escB, b6] using this
  · intro hE
    unfold IsEsc at hE
    refine esc_ite hor ?_
    rw [if_neg (by omega)]
    refine esc_ite (E 98 (by omega)) ?_; rw [if_neg (by omega)]
    refine esc_ite (E 102 (by omega)) ?_; rw [if_neg (by omega)]
    refine esc_ite (E 110 (by omega)) ?_; rw [if_neg (by omega)]
    refine esc_ite (E 114 (by omega)) ?_; rw [if_neg (by omega)]
    refine esc_ite (E 116 (by omega)) ?_; rw [if_neg (by omega)]
    refine esc_ite (E 117 (by omega)) ?_; rw [if_neg (by omega)]
    exact ExS.ret (EvE.const _)

theorem esc_evUcp {l : Locals} {m : Mem} {pp : Nat} {W : PV}
    (h0 : l 0 = some (.ptr pp 0)) (hpp : m pp = some W.enc) (hW : W.WF) :
    EvE Gen.prog ⟨l, m, false⟩ escUcp (.int IntTy.u32 W.ucp) :=
  evLoadIntAt l m false _ pp 96 W.enc IntTy.u32 4 W.ucp (evField0 h0 hpp (by simp)) rfl hpp
    (by simp) (by have := hW.2.2.2.2.2.2.2.2.2.2.2.2.1; simpa using this) W.slot.2.2.2.2.2.2.2.2.2.2.2.2

theorem evalBin_ge_u32' (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .ge (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a ≥ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_le_u32' (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .le (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a ≤ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem esc_evRng {l : Locals} {m : Mem} {x : Nat} (lo hi : Nat)
    (h3 : l 3 = some (.int IntTy.u32 x)) (hx : x < 4294967296) (hlo : lo < 4294967296)
    (hhi : hi < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩ (escRng lo hi) (boolVal (decide (lo ≤ x ∧ x ≤ hi))) := by
  have A : EvE Gen.prog ⟨l, m, false⟩ (.bin .ge (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ lo))) (boolVal (decide (x ≥ lo))) :=
    EvE.bin (EvE.var h3) (EvE.const _) (evalBin_ge_u32' x lo hx hlo)
  have B : EvE Gen.prog ⟨l, m, false⟩ (.bin .le (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ hi))) (boolVal (decide (x ≤ hi))) :=
    EvE.bin (EvE.var h3) (EvE.const _) (evalBin_le_u32' x hi hx hhi)
  by_cases a : lo ≤ x
  · have := EvE.land_true A (by simp [a, truthy_boolVal]) B (truthy_boolVal _)
    have e : decide (lo ≤ x ∧ x ≤ hi) = decide (x ≤ hi) := by simp [a]
    rw [e]; exact this
  · have := EvE.land_false (b := (.bin .le (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ hi)))) A (by simp [a, truthy_boolVal])
    have e : decide (lo ≤ x ∧ x ≤ hi) = false := by simp [a]
    rw [e]; exact this

theorem esc_evLR {l : Locals} {m : Mem} {x : Nat}
    (hu : EvE Gen.prog ⟨l, m, false⟩ escUcp (.int IntTy.u32 x)) (hx : x < 4294967296) :
    EvE Gen.prog ⟨l, m, false⟩
      (.lor (.bin .lt (some ⟨32, false⟩) escUcp (.const (.int ⟨32, false⟩ 56320)))
        (.bin .gt (some ⟨32, false⟩) escUcp (.const (.int ⟨32, false⟩ 57343))))
      (boolVal (decide (x < 56320 ∨ x > 57343))) := by
  have A := EvE.bin hu (EvE.const _) (evalBin_lt_u32 x 56320 hx (by omega))
  have B := EvE.bin hu (EvE.const _) (evalBin_gt_u32 x 57343 hx (by omega))
  by_cases a : x < 56320
  · have := EvE.lor_true (b := (.bin .gt (some ⟨32, false⟩) escUcp
      (.const (.int ⟨32, false⟩ 57343)))) A (by simp [a, truthy_boolVal])
    have e : decide (x < 56320 ∨ x > 57343) = true := by simp [a]
    rw [e]; exact this
  · have := EvE.lor_false A (by simp [a, truthy_boolVal]) B (truthy_boolVal _)
    have e : decide (x < 56320 ∨ x > 57343) = decide (x > 57343) := by simp [a]
    rw [e]; exact this

theorem esc_N_ok {l : Locals} {m : Mem} (h4 : l 4 = some (.int IntTy.i32 1)) :
    ExS Gen.prog ⟨l, m, false⟩ escN .normal ⟨l, m, false⟩ :=
  ExS.ite (bc := false) (EvE.un (EvE.var h4) (by simp [evalUn, truthy]))
    (truthy_boolVal false) ExS.skip

theorem esc_N_fail {l : Locals} {m : Mem} (h4 : l 4 = some (.int IntTy.i32 0)) :
    ExS Gen.prog ⟨l, m, false⟩ escN (.ret (some (.int IntTy.i32 0))) ⟨l, m, false⟩ :=
  ExS.ite (bc := true) (EvE.un (EvE.var h4) (by simp [evalUn, truthy]))
    (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem esc_G_skip {l : Locals} {m : Mem} {n d : Nat} (hn : n < 128)
    (hd : EvE Gen.prog ⟨l, m, false⟩ escDiff (.int IntTy.u64 d)) (hd' : d < 4294967296)
    (h : n ≤ d) : ExS Gen.prog ⟨l, m, false⟩ (escG n) .normal ⟨l, m, false⟩ :=
  esc_ite (esc_evG n hn hd hd') (by rw [if_neg (by omega)]; exact ExS.skip)

theorem esc_G_ret {l : Locals} {m : Mem} {n d : Nat} (hn : n < 128)
    (hd : EvE Gen.prog ⟨l, m, false⟩ escDiff (.int IntTy.u64 d)) (hd' : d < 4294967296)
    (h : d < n) : ExS Gen.prog ⟨l, m, false⟩ (escG n) (.ret (some (.int IntTy.i32 0))) ⟨l, m, false⟩ :=
  esc_ite (esc_evG n hn hd hd') (by rw [if_pos h]; exact ExS.ret (EvE.const _))

theorem esc_hexCall {l : Locals} {m : Mem} {pp pb o : Nat} {inp blk : Block} {j : Nat}
    (hidx : EvE Gen.prog ⟨l, m, false⟩ (escIdx j) (.ptr pb o)) (h0 : l 0 = some (.ptr pp 0))
    (hm : m pb = some inp) (hpp : m pp = some blk) (hb : o + 4 ≤ inp.length)
    (hblk : 100 ≤ blk.length) :
    (hex4 (List.take 4 (List.drop o inp)) = none →
      ExS Gen.prog ⟨l, m, false⟩ (escHex j) .normal ⟨l.upd 4 (.int IntTy.i32 0), m, false⟩) ∧
    (∀ v, hex4 (List.take 4 (List.drop o inp)) = some v →
      ExS Gen.prog ⟨l, m, false⟩ (escHex j) .normal
        ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp (splice blk 96 (encodeLE 4 v)), false⟩) := by
  have hargs : EvArgs Gen.prog ⟨l, m, false⟩ [escIdx j, .field (.var 0) 96]
      [.ptr pb o, .ptr pp 96] :=
    EvArgs.cons hidx (EvArgs.cons (evField0 h0 hpp (by omega)) EvArgs.nil)
  have H := T4Hex.hex4_correct (frameLocals [0, 1] [.ptr pb o, .ptr pp 96]) m pb pp o 96 inp blk
    rfl rfl hm hpp hb (by omega)
  constructor
  · intro hn
    obtain ⟨s', hs, hmem⟩ := H.1 hn
    have := ExS.call_dst (d := 4) (f := 54) (fn := Gen.tg3json__hex4) hargs rfl rfl hs
    rw [hmem] at this
    exact this
  · intro v hv
    obtain ⟨l', hs⟩ := H.2 v hv
    exact ExS.call_dst (d := 4) (f := 54) (fn := Gen.tg3json__hex4) hargs rfl rfl hs

theorem esc_adv {l : Locals} {m : Mem} {pp pb k j : Nat} {W : PV}
    (h0 : l 0 = some (.ptr pp 0)) (hpp : m pp = some W.enc)
    (hidx : EvE Gen.prog ⟨l, m, false⟩ (escIdx j) (.ptr pb (k + j))) :
    ExS Gen.prog ⟨l, m, false⟩ (escAdv j) .normal
      ⟨l, m.upd pp { W with cur := ptrPack (.ptr pb (k + j)) }.enc, false⟩ := by
  have := exs_store_ptr h0 hpp (o := 0) (by simp) hidx
  rw [PV.splice_cur] at this
  exact this

theorem esc_sub_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) (h : c ≤ a) :
    evalBin .sub (some ⟨32, false⟩) (.int IntTy.u32 a) (.int ⟨32, false⟩ c)
      = .ok (.int IntTy.u32 (a - c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, h]

theorem esc_shl10 (a : Nat) (ha : a < 4294967296) :
    evalBin .shl (some ⟨32, false⟩) (.int IntTy.u32 a) (.int ⟨32, true⟩ 10)
      = .ok (.int IntTy.u32 (a * 1024 % 4294967296)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.toInt,
    IntTy.modulus, IntTy.width, Nat.mod_eq_of_lt ha, C.guard]

theorem esc_or1024 (x d : Nat) (hd : d < 1024) : x * 1024 ||| d = x * 1024 + d := by
  have h : (1024 : Nat) = 2 ^ 10 := by decide
  rw [h, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (by simpa using hd) x).symm

theorem esc_shl10' (a : Nat) (ha : a < 1024) :
    evalBin .shl (some ⟨32, false⟩) (.int IntTy.u32 a) (.int ⟨32, true⟩ 10)
      = .ok (.int IntTy.u32 (a * 1024)) := by
  rw [esc_shl10 a (by omega), Nat.mod_eq_of_lt (by omega)]

theorem esc_bor1024 (a d : Nat) (ha : a < 1024) (hd : d < 1024) :
    evalBin .bor (some ⟨32, false⟩) (.int IntTy.u32 (a * 1024)) (.int IntTy.u32 d)
      = .ok (.int IntTy.u32 (a * 1024 + d)) := by
  rw [← esc_or1024 a d hd]
  exact evalBin_bor_u32 _ _ (by omega) (by omega)

theorem esc_add_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (hab : a + b < 4294967296) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

/-- The combined code point of a surrogate pair. -/
def escPair (hi lo : Nat) : Nat := 0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00))

theorem esc_evComb {l : Locals} {m : Mem} {hi lo : Nat} (h3 : l 3 = some (.int IntTy.u32 hi))
    (hu : EvE Gen.prog ⟨l, m, false⟩ escUcp (.int IntTy.u32 lo))
    (h1 : 0xD800 ≤ hi) (h2 : hi ≤ 0xDBFF) (h3' : 0xDC00 ≤ lo) (h4 : lo ≤ 0xDFFF) :
    EvE Gen.prog ⟨l, m, false⟩ escCombE (.int IntTy.u32 (escPair hi lo)) := by
  have A : EvE Gen.prog ⟨l, m, false⟩ (.bin .sub (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ 55296))) (.int IntTy.u32 (hi - 55296)) :=
    EvE.bin (EvE.var h3) (EvE.const _) (esc_sub_u32 hi 55296 (by omega) (by decide) (by omega))
  have B := EvE.bin A (EvE.const (.int ⟨32, true⟩ 10)) (esc_shl10' (hi - 55296) (by omega))
  have C' : EvE Gen.prog ⟨l, m, false⟩ (.bin .sub (some ⟨32, false⟩) escUcp
      (.const (.int ⟨32, false⟩ 56320))) (.int IntTy.u32 (lo - 56320)) :=
    EvE.bin hu (EvE.const _) (esc_sub_u32 lo 56320 (by omega) (by decide) (by omega))
  have D := EvE.bin (op := .bor) (t := some ⟨32, false⟩) B C'
    (esc_bor1024 (hi - 55296) (lo - 56320) (by omega) (by omega))
  have E : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 65536)
      (.int IntTy.u32 ((hi - 55296) * 1024 + (lo - 56320))) = .ok (.int IntTy.u32 (escPair hi lo)) :=
    esc_add_u32 65536 _ (by decide) (by omega) (by omega)
  unfold escCombE
  exact EvE.bin (EvE.const _) D E

/-! ## Frame reasoning -/

/-- Everything `str_escape_call` promises besides the execution itself. -/
def EscPost (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (k e r : Nat)
    (m' : Mem) : Prop :=
  ∃ V' acc' k', LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ EscOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      CurAt V' pb k' ∧ k ≤ k' ∧ k' < e ∧
      (escDecode (List.drop k (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (escDecode (List.drop k (List.take e inp)) = none ∨ Low m' V' inp.length)) ∨
       (r = 1 ∧ ∃ out, escDecode (List.drop k (List.take e inp)) =
          some (out, List.drop (k' + 1) (List.take e inp)) ∧ acc' = acc ++ out ∧
          out.length ≤ k' + 1 - k))

theorem esc_frame {m : Mem} {pp pb : Nat} {inp : Bytes} {V W : PV} {acc : Bytes} (xs : List Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hW : W.WF)
    (h1 : W.sbuf = V.sbuf) (h2 : W.slen = V.slen) (h3 : W.scap = V.scap)
    (h4 : W.alloc = V.alloc) (h5 : W.tot = V.tot) :
    LexCtx (m.upd pp W.enc) pp pb inp W ∧ BufAt (m.upd pp W.enc) pp pb W acc ∧
      Keep m (m.upd pp W.enc) (pp :: xs) ∧ NoNew m (m.upd pp W.enc) [] := by
  obtain ⟨hpp, hV, hpb, hne, hpm, hbm, hpbl, hil, ⟨nx, rm, hal, hnx, hfr⟩, hAc⟩ := hC
  refine ⟨⟨by simp, hW, by rw [Mem.upd_ne _ _ (Ne.symm hne)]; exact hpb, hne, hpm, hbm, hpbl,
    hil, ⟨nx, rm, by rw [readAllocMeta_upd hpm]; exact hal, hnx, ?_⟩,
    fun a r h => by rw [h4, h5]; exact hAc a r (by rwa [readAllocMeta_upd hpm] at h)⟩, ?_, ?_, ?_⟩
  · intro x hx hxm
    have hxp : x ≠ pp := by intro h; subst h; have := hfr x hx hxm; rw [hpp] at this; cases this
    rw [Mem.upd_ne _ _ hxp]; exact hfr x hx hxm
  · rcases hB with ⟨a, b, c, d⟩ | ⟨sb, sblk, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
    · exact Or.inl ⟨by rw [h1]; exact a, by rw [h2]; exact b, by rw [h3]; exact c, d⟩
    · refine Or.inr ⟨sb, sblk, by rw [h1]; exact s1, s2, by rw [Mem.upd_ne _ _ s4]; exact s3,
        s4, s5, s6, by rw [h3]; exact s7, by rw [h2]; exact s8, s9⟩
  · intro x hx _ _
    have : x ≠ pp := fun h => hx (by simp [h])
    exact Mem.upd_ne _ _ this
  · intro x hx _ _
    have : x ≠ pp := by intro h; subst h; rw [hpp] at hx; cases hx
    rw [Mem.upd_ne _ _ this]; exact hx

theorem esc_sbId_eq {V W : PV} (h : W.sbuf = V.sbuf) : sbId W = sbId V := by
  simp [sbId, h]

theorem esc_fail {m : Mem} {pp pb : Nat} {inp : Bytes} {V W : PV} {acc : Bytes} {k e : Nat}
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hW : W.WF)
    (hEO : EscOnly V W) (h1 : W.sbuf = V.sbuf) (h2 : W.slen = V.slen) (h3 : W.scap = V.scap) (h4 : W.alloc = V.alloc) (h5 : W.tot = V.tot)
    (hcur : CurAt W pb k) (hk : k < e)
    (hbad : escDecode (List.drop k (List.take e inp)) = none) :
    EscPost m pp pb inp V acc k e 0 (m.upd pp W.enc) := by
  obtain ⟨A, B, C, D⟩ := esc_frame (sbId V) hC hB hW h1 h2 h3 h4 h5
  have hsb := esc_sbId_eq h1
  refine ⟨W, acc, k, A, B, hEO, C, ?_, ?_, hcur, Nat.le_refl _, hk, fun _ => rfl, Or.inl ⟨rfl, Or.inl hbad⟩⟩
  · intro x hx hxm _; exact D x hx hxm (by simp)
  · refine ⟨fun x hx hx' => ?_, fun x hx hx' => ?_⟩
    · rw [hsb] at hx; exact absurd hx hx'
    · rw [hsb] at hx'; exact absurd hx hx'

theorem esc_fail0 {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hcur : CurAt V pb k) (hk : k < e)
    (hbad : escDecode (List.drop k (List.take e inp)) = none) :
    EscPost m pp pb inp V acc k e 0 m := by
  have := esc_fail (W := V) hC hB hC.2.1 (by cases V; rfl) rfl rfl rfl rfl rfl hcur hk hbad
  rwa [Mem.upd_same_val _ _ _ hC.1] at this

theorem esc_succ {m m' : Mem} {pp pb : Nat} {inp : Bytes} {V W V' : PV} {acc acc' out : Bytes}
    {k k' e r : Nat}
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hW : W.WF)
    (hEO : EscOnly V W) (h1 : W.sbuf = V.sbuf) (h2 : W.slen = V.slen) (h3 : W.scap = V.scap) (h4 : W.alloc = V.alloc) (h5 : W.tot = V.tot)
    (hcur : CurAt W pb k')
    (hC' : LexCtx m' pp pb inp V') (hB' : BufAt m' pp pb V' acc') (hBO : BufOnly W V')
    (hK : Keep (m.upd pp W.enc) m' (pp :: sbId W)) (hN : NoNew (m.upd pp W.enc) m' (sbId V'))
    (hF : BufFresh (m.upd pp W.enc) m' W V')
    (hr : (r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ out))
    (hdec : escDecode (List.drop k (List.take e inp)) = some (out, List.drop (k' + 1) (List.take e inp)))
    (hlen : out.length ≤ k' + 1 - k) (hkk : k ≤ k') (hke : k' < e) :
    EscPost m pp pb inp V acc k e r m' := by
  obtain ⟨A, B, C, D⟩ := esc_frame (sbId V) hC hB hW h1 h2 h3 h4 h5
  have hsb := esc_sbId_eq h1
  refine ⟨V', acc', k', hC', hB', ?_, ?_, ?_, ?_, ?_, hkk, hke, ?_, ?_⟩
  · unfold EscOnly at hEO ⊢; unfold BufOnly at hBO
    rw [hBO, hEO]
  · intro x hx hxm hs
    have e1 := C x hx hxm hs
    rw [hsb] at hK
    rw [hK x hx hxm (by rw [e1]; exact hs), e1]
  · intro x hx hxm hs
    exact hN x (D x hx hxm (by simp)) hxm hs
  · refine ⟨fun x hx hx' => ?_, fun x hx hx' => ?_⟩
    · rw [← hsb] at hx'
      have h0 := hF.1 x hx hx'
      have hxp : x ≠ pp := by intro h; rw [h, Mem.upd_same] at h0; cases h0
      rwa [Mem.upd_ne _ _ hxp] at h0
    · rw [← hsb] at hx; exact hF.2 x hx hx'
  · unfold CurAt at hcur ⊢; rw [hBO]; exact hcur
  · intro h; rw [hdec] at h; cases h
  · rcases hr with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, Or.inr h'⟩
    · exact Or.inr ⟨h, out, hdec, h', hlen⟩

/-! ## Spec side of one escape -/

theorem esc_u8_eq {c : UInt8} {n : Nat} (h : c.toNat = n) (hn : n < 256) : c = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [h]; simp; omega

theorem esc_dec_simple (c : UInt8) (bs : Bytes) (hE : IsEsc c.toNat) (hu : c.toNat ≠ 117) :
    escDecode (c :: bs) = some ([UInt8.ofNat (escB c.toNat)], bs) := by
  unfold IsEsc at hE
  rcases hE with h | h | h | h | h | h | h | h | h
  all_goals first
    | (exact absurd h hu)
    | (rw [esc_u8_eq h (by omega)]; simp [h, escDecode, escB])

theorem esc_dec_bad (c : UInt8) (bs : Bytes) (hE : ¬ IsEsc c.toNat) : escDecode (c :: bs) = none := by
  unfold IsEsc at hE
  have n1 : c ≠ 34 := by intro h; subst h; exact hE (Or.inl rfl)
  have n2 : c ≠ 92 := by intro h; subst h; exact hE (Or.inr (Or.inl rfl))
  have n3 : c ≠ 47 := by intro h; subst h; exact hE (Or.inr (Or.inr (Or.inl rfl)))
  have n4 : c ≠ 98 := by intro h; subst h; exact hE (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have n5 : c ≠ 102 := by intro h; subst h; simp at hE
  have n6 : c ≠ 110 := by intro h; subst h; simp at hE
  have n7 : c ≠ 114 := by intro h; subst h; simp at hE
  have n8 : c ≠ 116 := by intro h; subst h; simp at hE
  have n9 : c ≠ 117 := by intro h; subst h; simp at hE
  simp [escDecode, n1, n2, n3, n4, n5, n6, n7, n8, n9]

theorem esc_hex4_take (l : Bytes) : hex4 l = hex4 (List.take 4 l) := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | a :: b :: c :: d :: r => rfl

theorem esc_hex4_short (l : Bytes) (h : l.length < 4) : hex4 l = none := by
  match l, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

theorem esc_dec_u (L : Bytes) :
    escDecode (0x75 :: L) =
      match hex4 L with
      | none => none
      | some cp =>
        if 0xD800 ≤ cp ∧ cp ≤ 0xDBFF then
          match L with
          | _ :: _ :: _ :: _ :: h1 :: h2 :: l1 :: l2 :: l3 :: l4 :: bs'' =>
            if h1 = 0x5C ∧ h2 = 0x75 then
              match hex4 [l1, l2, l3, l4] with
              | some low =>
                if 0xDC00 ≤ low ∧ low ≤ 0xDFFF then
                  some (utf8Encode (0x10000 + ((cp - 0xD800) * 1024 + (low - 0xDC00))), bs'')
                else none
              | none => none
            else none
          | _ => none
        else if 0xDC00 ≤ cp ∧ cp ≤ 0xDFFF then none
        else if cp ≤ 0x10FFFF then some (utf8Encode cp, L.drop 4)
        else none := by
  simp only [escDecode]; rfl

theorem esc_dec_u_none (L : Bytes) (h : hex4 L = none) : escDecode (0x75 :: L) = none := by
  rw [esc_dec_u, h]

theorem esc_dec_u_lo (L : Bytes) (cp : Nat) (h : hex4 L = some cp) (h1 : 0xDC00 ≤ cp)
    (h2 : cp ≤ 0xDFFF) : escDecode (0x75 :: L) = none := by
  rw [esc_dec_u, h]; simp only
  rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem esc_dec_u_bmp (L : Bytes) (cp : Nat) (h : hex4 L = some cp)
    (h1 : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDBFF)) (h2 : ¬ (0xDC00 ≤ cp ∧ cp ≤ 0xDFFF)) :
    escDecode (0x75 :: L) = some (utf8Encode cp, L.drop 4) := by
  have := hex4_lt h
  rw [esc_dec_u, h]; simp only
  rw [if_neg h1, if_neg h2, if_pos (by omega)]

/-- The high-surrogate branch, with the second escape located by index. -/
theorem esc_dec_u_hi (L : Bytes) (cp : Nat) (h : hex4 L = some cp)
    (h1 : 0xD800 ≤ cp) (h2 : cp ≤ 0xDBFF) :
    escDecode (0x75 :: L) =
      if L.length < 10 then none
      else if L[4]? = some 0x5C ∧ L[5]? = some 0x75 then
        match hex4 (L.drop 6) with
        | some low =>
          if 0xDC00 ≤ low ∧ low ≤ 0xDFFF then some (utf8Encode (escPair cp low), L.drop 10)
          else none
        | none => none
      else none := by
  rw [esc_dec_u, h]; simp only
  rw [if_pos ⟨h1, h2⟩]
  match L with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] => simp
  | a0 :: a1 :: a2 :: a3 :: x1 :: x2 :: l1 :: l2 :: l3 :: l4 :: bs'' =>
    simp only [List.length_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.drop_succ_cons, List.drop_zero, Option.some.injEq]
    have hl : ¬ (bs''.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 10) := by omega
    rw [if_neg hl, esc_hex4_take (l1 :: l2 :: l3 :: l4 :: bs'')]
    rfl

/-! ### Windows into the input -/

theorem esc_drop_cons {inp : Bytes} {k e : Nat} {c : UInt8} (hk : k < e) (he : e ≤ inp.length)
    (hc : inp[k]? = some c) :
    List.drop k (List.take e inp) = c :: List.drop (k + 1) (List.take e inp) := by
  have hl : k < (List.take e inp).length := by simp; omega
  rw [List.drop_eq_getElem_cons hl]
  congr 1
  have : (List.take e inp)[k]? = some c := by rw [List.getElem?_take]; simp [hk, hc]
  rw [List.getElem?_eq_getElem hl] at this
  exact Option.some.inj this

theorem esc_hex4_at {inp : Bytes} {j e : Nat} (hj : j + 4 ≤ e) (he : e ≤ inp.length) :
    hex4 (List.drop j (List.take e inp)) = hex4 (List.take 4 (List.drop j inp)) := by
  rw [esc_hex4_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem esc_get_at {inp : Bytes} {k e i : Nat} (h : k + 1 + i < e) :
    (List.drop (k + 1) (List.take e inp))[i]? = inp[k + 1 + i]? := by
  rw [List.getElem?_drop, List.getElem?_take]
  simp [h]

/-! ## Execution of the body -/

theorem esc_EO_cur {V W : PV} (h : EscOnly V W) (x : Nat) : EscOnly V { W with cur := x } := by
  unfold EscOnly at h ⊢; rw [h]

theorem esc_EO_ucp {V W : PV} (h : EscOnly V W) (x : Nat) : EscOnly V { W with ucp := x } := by
  unfold EscOnly at h ⊢; rw [h]

theorem esc_WF_cur {W : PV} (h : W.WF) {x : Nat} (hx : x < 18446744073709551616) :
    ({ W with cur := x } : PV).WF := by
  obtain ⟨_, h2⟩ := h; exact ⟨hx, h2⟩

theorem esc_WF_ucp {W : PV} (h : W.WF) {x : Nat} (hx : x < 4294967296) :
    ({ W with ucp := x } : PV).WF := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, a14⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hx, a14⟩

/-- Context of one `str_escape` run, fixed throughout. -/
structure EscCtx (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (k e : Nat) : Prop where
  hC : LexCtx m pp pb inp V
  hB : BufAt m pp pb V acc
  hcur : CurAt V pb k
  hend : EndAt V pb e
  hk : k < e
  he : e ≤ inp.length
  hov : acc.length ≤ inp.length

/-- An intermediate parser value: only `cur`/`ucp` changed. -/
structure EscW (V W : PV) : Prop where
  wf : W.WF
  eo : EscOnly V W
  sb : W.sbuf = V.sbuf
  sl : W.slen = V.slen
  sc : W.scap = V.scap
  en : W.endp = V.endp
  al : W.alloc = V.alloc
  tt : W.tot = V.tot

theorem EscW.refl {V : PV} (h : V.WF) : EscW V V :=
  ⟨h, by cases V; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EscW.cur {V W : PV} (h : EscW V W) {x : Nat} (hx : x < 18446744073709551616) :
    EscW V { W with cur := x } :=
  ⟨esc_WF_cur h.wf hx, esc_EO_cur h.eo x, h.sb, h.sl, h.sc, h.en, h.al, h.tt⟩

theorem EscW.ucp {V W : PV} (h : EscW V W) {x : Nat} (hx : x < 4294967296) :
    EscW V { W with ucp := x } :=
  ⟨esc_WF_ucp h.wf hx, esc_EO_ucp h.eo x, h.sb, h.sl, h.sc, h.en, h.al, h.tt⟩

theorem EscCtx.pbm {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) (W : PV) : (m.upd pp W.enc) pb = some inp := by
  rw [Mem.upd_ne _ _ (Ne.symm X.hC.2.2.2.1)]; exact X.hC.2.2.1

theorem EscCtx.fail {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) {W : PV} (hW : EscW V W) (hc : CurAt W pb k)
    (hbad : escDecode (List.drop k (List.take e inp)) = none) :
    EscPost m pp pb inp V acc k e 0 (m.upd pp W.enc) :=
  esc_fail X.hC X.hB hW.wf hW.eo hW.sb hW.sl hW.sc hW.al hW.tt hc X.hk hbad

theorem esc_tail {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) {l : Locals} (h0 : l 0 = some (.ptr pp 0))
    {W : PV} (hW : EscW V W) {j cp : Nat} (hc : CurAt W pb j) (h3 : l 3 = some (.int IntTy.u32 cp))
    (hcp : cp ≤ 0x10FFFF) (hj : j + 4 < e) (hkj : k ≤ j)
    (hdec : escDecode (List.drop k (List.take e inp)) =
      some (utf8Encode cp, List.drop (j + 4 + 1) (List.take e inp)))
    (hlen : (utf8Encode cp).length ≤ j + 4 + 1 - k) :
    ∃ r m' l', ExS Gen.prog ⟨l, m.upd pp W.enc, false⟩ escTail (.ret (some (.int IntTy.i32 r)))
      ⟨l', m', false⟩ ∧ EscPost m pp pb inp V acc k e r m' := by
  have hpb := X.hC.2.2.2.2.2.2.1
  have hil := X.hC.2.2.2.2.2.2.2.1
  have he := X.he
  have hcE := esc_evCur (l := l) h0 (Mem.upd_same m _ _) hW.wf hc hpb (by omega)
  have hidx := esc_evIdx (j := 4) hcE (X.pbm W) (by omega) (by omega)
  have hadv := esc_adv (k := j) h0 (Mem.upd_same m _ _) hidx
  rw [Mem.upd_upd] at hadv
  have hW2 := hW.cur (x := ptrPack (.ptr pb (j + 4))) (ptrPack_lt2 hpb (by omega))
  obtain ⟨LC, BA, _, _⟩ := esc_frame [] X.hC X.hB hW2.wf hW2.sb hW2.sl hW2.sc hW2.al hW2.tt
  have hargs : EvArgs Gen.prog ⟨l, m.upd pp { W with cur := ptrPack (.ptr pb (j + 4)) }.enc, false⟩
      [.var 0, .var 3] [.ptr pp 0, .int IntTy.u32 cp] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h3) EvArgs.nil)
  obtain ⟨r, m', V', acc', hx, hC', hB', hBO, hK, hN, hF, hr⟩ :=
    sbuf_utf8_call l _ 4 _ pp pb inp _ acc cp LC BA hcp X.hov hargs
  refine ⟨r, m', l.upd 4 (.int IntTy.i32 r), ?_, ?_⟩
  · exact ExS.seq hadv (ExS.seq hx (ExS.ret (EvE.var (by simp))))
  · refine esc_succ X.hC X.hB hW2.wf hW2.eo hW2.sb hW2.sl hW2.sc hW2.al hW2.tt rfl hC' hB' hBO hK hN hF
      (out := utf8Encode cp) ?_ hdec hlen (by omega) hj
    exact hr

theorem esc_evCHK {l : Locals} {m : Mem} {pb k : Nat} {inp : Bytes} {c5 c6 : UInt8}
    (hc : EvE Gen.prog ⟨l, m, false⟩ escCur (.ptr pb k)) (hm : m pb = some inp)
    (hk : k + 7 ≤ inp.length) (h5 : inp[k + 5]? = some c5) (h6 : inp[k + 6]? = some c6) :
    EvE Gen.prog ⟨l, m, false⟩ (.lor (escByteNe 5 92) (escByteNe 6 117))
      (boolVal (decide (c5.toNat ≠ 92 ∨ c6.toNat ≠ 117))) := by
  have A := esc_evByteNe (K := 92) (esc_evIdx (j := 5) hc hm (by omega) (by omega)) hm h5 (by omega)
  have B := esc_evByteNe (K := 117) (esc_evIdx (j := 6) hc hm (by omega) (by omega)) hm h6 (by omega)
  by_cases a : c5.toNat ≠ 92
  · have := EvE.lor_true (b := escByteNe 6 117) A (by simp [a, truthy_boolVal])
    have e : decide (c5.toNat ≠ 92 ∨ c6.toNat ≠ 117) = true := by simp [a]
    rw [e]; exact this
  · have := EvE.lor_false A (by simp [a, truthy_boolVal]) B (truthy_boolVal _)
    have e : decide (c5.toNat ≠ 92 ∨ c6.toNat ≠ 117) = decide (c6.toNat ≠ 117) := by simp [a]
    rw [e]; exact this

theorem esc_get_some {inp : Bytes} {i : Nat} (h : i < inp.length) : ∃ c, inp[i]? = some c :=
  ⟨inp[i], List.getElem?_eq_getElem h⟩

theorem esc_ret0 {s : State} : ExS Gen.prog s escR0 (.ret (some (.int IntTy.i32 0))) s :=
  ExS.ret (EvE.const _)

/-- The high-surrogate path: `HI` taken, then the tail. -/
theorem esc_hiPath {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) {l : Locals} (h0 : l 0 = some (.ptr pp 0))
    {W : PV} (hW : EscW V W) {cp : Nat} (hc : CurAt W pb k) (hu : W.ucp = cp)
    (h3 : l 3 = some (.int IntTy.u32 cp)) (hhi1 : 0xD800 ≤ cp) (hhi2 : cp ≤ 0xDBFF)
    (hk5 : k + 5 ≤ e)
    (hD : List.drop k (List.take e inp) = 0x75 :: List.drop (k + 1) (List.take e inp))
    (hH : hex4 (List.drop (k + 1) (List.take e inp)) = some cp) :
    ∃ r m' l', ExS Gen.prog ⟨l, m.upd pp W.enc, false⟩ (.seq escHI escTail)
      (.ret (some (.int IntTy.i32 r))) ⟨l', m', false⟩ ∧ EscPost m pp pb inp V acc k e r m' := by
  have hpb := X.hC.2.2.2.2.2.2.1
  have hil := X.hC.2.2.2.2.2.2.2.1
  have he := X.he
  have hpbm := X.pbm W
  have hend : EndAt W pb e := by unfold EndAt; rw [hW.en]; exact X.hend
  have hcE := esc_evCur (l := l) h0 (Mem.upd_same m _ _) hW.wf hc hpb (by omega)
  have hRng := esc_evRng (m := m.upd pp W.enc) 55296 56319 h3 (by omega) (by omega) (by omega)
  have hdiff := esc_evDiff (l := l) h0 (Mem.upd_same m _ _) hW.wf hc hend hpb (by omega) (by omega)
  have hspec := esc_dec_u_hi _ cp hH hhi1 hhi2
  rw [← hD] at hspec
  have hLlen : (List.drop (k + 1) (List.take e inp)).length = e - (k + 1) := by
    simp; omega
  -- G11 fails
  by_cases g11 : e - k < 11
  · refine ⟨0, _, l, ExS.seq_ret (esc_ite hRng ?_), X.fail hW hc (by rw [hspec, if_pos (by omega)])⟩
    rw [if_pos ⟨hhi1, hhi2⟩]
    exact ExS.seq_ret (esc_G_ret (by omega) hdiff (by omega) g11)
  have hG11 := esc_G_skip (n := 11) (by omega) hdiff (by omega) (by omega)
  have hspec2 := hspec
  rw [if_neg (by omega)] at hspec2
  obtain ⟨c5, h5⟩ := esc_get_some (inp := inp) (i := k + 5) (by omega)
  obtain ⟨c6, h6⟩ := esc_get_some (inp := inp) (i := k + 6) (by omega)
  have hL4 : (List.drop (k + 1) (List.take e inp))[4]? = some c5 := by
    rw [esc_get_at (by omega)]; exact h5
  have hL5 : (List.drop (k + 1) (List.take e inp))[5]? = some c6 := by
    rw [esc_get_at (by omega)]; exact h6
  rw [hL4, hL5] at hspec2
  have hCHK := esc_evCHK hcE hpbm (by omega) h5 h6
  by_cases bad : c5.toNat ≠ 92 ∨ c6.toNat ≠ 117
  · refine ⟨0, _, l, ExS.seq_ret (esc_ite hRng ?_), X.fail hW hc (by
      rw [hspec2, if_neg]
      rintro ⟨a, b⟩
      rcases bad with h | h
      · exact h (by rw [Option.some.inj a]; rfl)
      · exact h (by rw [Option.some.inj b]; rfl))⟩
    rw [if_pos ⟨hhi1, hhi2⟩]
    exact ExS.seq hG11 (ExS.seq_ret (esc_ite hCHK (by rw [if_pos bad]; exact esc_ret0)))
  have hCHKs : ExS Gen.prog ⟨l, m.upd pp W.enc, false⟩ escCHK .normal ⟨l, m.upd pp W.enc, false⟩ :=
    esc_ite hCHK (by rw [if_neg bad]; exact ExS.skip)
  have c5n : c5.toNat = 92 := by omega
  have c6n : c6.toNat = 117 := by omega
  have c5e : c5 = 0x5C := UInt8.toNat_inj.mp (by rw [c5n]; rfl)
  have c6e : c6 = 0x75 := UInt8.toNat_inj.mp (by rw [c6n]; rfl)
  rw [if_pos ⟨by rw [c5e], by rw [c6e]⟩] at hspec2
  have hL6 : List.drop 6 (List.drop (k + 1) (List.take e inp)) = List.drop (k + 7) (List.take e inp) := by
    rw [List.drop_drop]
  rw [hL6, esc_hex4_at (by omega) he] at hspec2
  have HX := esc_hexCall (j := 7) (esc_evIdx hcE hpbm (by omega) (by omega)) h0 hpbm
    (Mem.upd_same m pp W.enc) (by omega) (by simp)
  cases hlo : hex4 (List.take 4 (List.drop (k + 7) inp)) with
  | none =>
    refine ⟨0, _, l.upd 4 (.int IntTy.i32 0), ExS.seq_ret (esc_ite hRng ?_), X.fail hW hc (by rw [hspec2, hlo])⟩
    rw [if_pos ⟨hhi1, hhi2⟩]
    exact ExS.seq hG11 (ExS.seq hCHKs (ExS.seq (HX.1 hlo) (ExS.seq_ret (esc_N_fail (by simp)))))
  | some lo =>
    rw [hlo] at hspec2
    simp only at hspec2
    have hx := HX.2 lo hlo
    rw [PV.splice_ucp, Mem.upd_upd] at hx
    have hlo4 := hex4_lt hlo
    have hW2 := hW.ucp (x := lo) (by omega)
    have hN := esc_N_ok (m := m.upd pp { W with ucp := lo }.enc) (l := l.upd 4 (.int IntTy.i32 1))
      (by simp)
    have hU : EvE Gen.prog ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { W with ucp := lo }.enc, false⟩
        escUcp (.int IntTy.u32 lo) := esc_evUcp (l := l.upd 4 (.int IntTy.i32 1)) (pp := pp) (W := { W with ucp := lo }) (by simp [h0]) (Mem.upd_same m _ _) hW2.wf
    have hLR := esc_evLR hU (by omega)
    by_cases bad2 : lo < 56320 ∨ lo > 57343
    · rw [if_neg (by omega)] at hspec2
      refine ⟨0, _, l.upd 4 (.int IntTy.i32 1), ExS.seq_ret (esc_ite hRng ?_), X.fail hW2 hc hspec2⟩
      rw [if_pos ⟨hhi1, hhi2⟩]
      exact ExS.seq hG11 (ExS.seq hCHKs (ExS.seq hx (ExS.seq hN
        (ExS.seq_ret (esc_ite hLR (by rw [if_pos bad2]; exact esc_ret0))))))
    rw [if_pos (by omega)] at hspec2
    have hLRs : ExS Gen.prog ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { W with ucp := lo }.enc, false⟩
        escLR .normal ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { W with ucp := lo }.enc, false⟩ :=
      esc_ite hLR (by rw [if_neg bad2]; exact ExS.skip)
    have hSC : ExS Gen.prog ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { W with ucp := lo }.enc, false⟩
        (.set 3 escCombE) .normal
        ⟨(l.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.u32 (escPair cp lo)),
          m.upd pp { W with ucp := lo }.enc, false⟩ :=
      ExS.set (esc_evComb (by simp [h3]) hU hhi1 hhi2 (by omega) (by omega))
    have hcE2 := esc_evCur (l := (l.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.u32 (escPair cp lo)))
      (pp := pp) (by simp [h0]) (Mem.upd_same m _ _) hW2.wf (W := { W with ucp := lo }) hc hpb (by omega)
    have hST := esc_adv (k := k) (pp := pp) (by simp [h0]) (Mem.upd_same m _ _)
      (esc_evIdx (j := 6) hcE2 (X.pbm _) (by omega) (by omega))
    rw [Mem.upd_upd] at hST
    have hW3 := hW2.cur (x := ptrPack (.ptr pb (k + 6))) (ptrPack_lt2 hpb (by omega))
    have hpair : escPair cp lo ≤ 0x10FFFF := by unfold escPair; omega
    have hL10 : List.drop 10 (List.drop (k + 1) (List.take e inp)) =
        List.drop (k + 6 + 4 + 1) (List.take e inp) := by
      rw [List.drop_drop]
    rw [hL10] at hspec2
    obtain ⟨r, m', l', hT, hP⟩ := esc_tail X (l := (l.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.u32 (escPair cp lo)))
      (by simp [h0]) hW3 rfl (by simp) hpair (by omega)
      (by omega) hspec2 (by have := utf8Encode_length_le (escPair cp lo); omega)
    refine ⟨r, m', l', ExS.seq (esc_ite hRng ?_) hT, hP⟩
    rw [if_pos ⟨hhi1, hhi2⟩]
    exact ExS.seq hG11 (ExS.seq hCHKs (ExS.seq hx (ExS.seq hN (ExS.seq hLRs (ExS.seq hSC hST)))))

/-- The `\u` path, from the length guard on. -/
theorem esc_uPath {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) {l : Locals} (h0 : l 0 = some (.ptr pp 0))
    (hD : List.drop k (List.take e inp) = 0x75 :: List.drop (k + 1) (List.take e inp)) :
    ∃ r m' l', ExS Gen.prog ⟨l, m, false⟩ escU (.ret (some (.int IntTy.i32 r))) ⟨l', m', false⟩ ∧
      EscPost m pp pb inp V acc k e r m' := by
  have hpb := X.hC.2.2.2.2.2.2.1
  have hil := X.hC.2.2.2.2.2.2.2.1
  have he := X.he
  have hk := X.hk
  have hpp := X.hC.1
  have hpbm := X.hC.2.2.1
  have hV := X.hC.2.1
  have hcE := esc_evCur (l := l) h0 hpp hV X.hcur hpb (by omega)
  have hdiff := esc_evDiff (l := l) h0 hpp hV X.hcur X.hend hpb (by omega) (by omega)
  by_cases g5 : e - k < 5
  · exact ⟨0, m, l, ExS.seq_ret (esc_G_ret (by omega) hdiff (by omega) g5), esc_fail0 X.hC X.hB X.hcur hk
      (by rw [hD]; exact esc_dec_u_none _ (esc_hex4_short _ (by simp; omega)))⟩
  have hG5 := esc_G_skip (n := 5) (by omega) hdiff (by omega) (by omega)
  have HX := esc_hexCall (j := 1) (esc_evIdx hcE hpbm (by omega) (by omega)) h0 hpbm hpp
    (by omega) (by simp)
  have hHat := esc_hex4_at (inp := inp) (j := k + 1) (e := e) (by omega) he
  cases hcp : hex4 (List.take 4 (List.drop (k + 1) inp)) with
  | none =>
    exact ⟨0, m, l.upd 4 (.int IntTy.i32 0), ExS.seq hG5 (ExS.seq (HX.1 hcp)
      (ExS.seq_ret (esc_N_fail (by simp)))), esc_fail0 X.hC X.hB X.hcur hk
        (by rw [hD]; exact esc_dec_u_none _ (hHat.trans hcp))⟩
  | some cp =>
    have hx := HX.2 cp hcp
    rw [PV.splice_ucp] at hx
    have hcp4 := hex4_lt hcp
    have hW1 := (EscW.refl hV).ucp (x := cp) (by omega)
    have hc1 : CurAt { V with ucp := cp } pb k := X.hcur
    have hN := esc_N_ok (m := m.upd pp { V with ucp := cp }.enc) (l := l.upd 4 (.int IntTy.i32 1))
      (by simp)
    have hU : EvE Gen.prog ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { V with ucp := cp }.enc, false⟩
        escUcp (.int IntTy.u32 cp) :=
      esc_evUcp (pp := pp) (W := { V with ucp := cp }) (by simp [h0]) (Mem.upd_same m _ _) hW1.wf
    let l4 := (l.upd 4 (.int IntTy.i32 1)).upd 3 (.int IntTy.u32 cp)
    have hS3 : ExS Gen.prog ⟨l.upd 4 (.int IntTy.i32 1), m.upd pp { V with ucp := cp }.enc, false⟩
        escS3 .normal ⟨l4, m.upd pp { V with ucp := cp }.enc, false⟩ := ExS.set hU
    have h43 : l4 3 = some (.int IntTy.u32 cp) := by simp [l4]
    have h40 : l4 0 = some (.ptr pp 0) := by simp [l4, h0]
    have hLO := esc_evRng (m := m.upd pp { V with ucp := cp }.enc) 56320 57343 h43 (by omega)
      (by omega) (by omega)
    by_cases lo : 56320 ≤ cp ∧ cp ≤ 57343
    · exact ⟨0, _, l4, ExS.seq hG5 (ExS.seq hx (ExS.seq hN (ExS.seq hS3
        (ExS.seq_ret (esc_ite hLO (by rw [if_pos lo]; exact esc_ret0)))))), X.fail hW1 hc1
        (by rw [hD]; exact esc_dec_u_lo _ cp (hHat.trans hcp) lo.1 lo.2)⟩
    have hLOs : ExS Gen.prog ⟨l4, m.upd pp { V with ucp := cp }.enc, false⟩ escLO .normal
        ⟨l4, m.upd pp { V with ucp := cp }.enc, false⟩ :=
      esc_ite hLO (by rw [if_neg lo]; exact ExS.skip)
    have hH : hex4 (List.drop (k + 1) (List.take e inp)) = some cp := by rw [hHat]; exact hcp
    by_cases hi : 0xD800 ≤ cp ∧ cp ≤ 0xDBFF
    · obtain ⟨r, m', l', hT, hP⟩ := esc_hiPath X h40 hW1 hc1 rfl h43 hi.1 hi.2 (by omega) hD hH
      exact ⟨r, m', l', ExS.seq hG5 (ExS.seq hx (ExS.seq hN (ExS.seq hS3 (ExS.seq hLOs hT)))), hP⟩
    · have hHI := esc_evRng (m := m.upd pp { V with ucp := cp }.enc) 55296 56319 h43 (by omega)
        (by omega) (by omega)
      have hHIs : ExS Gen.prog ⟨l4, m.upd pp { V with ucp := cp }.enc, false⟩ escHI .normal
          ⟨l4, m.upd pp { V with ucp := cp }.enc, false⟩ :=
        esc_ite hHI (by rw [if_neg hi]; exact ExS.skip)
      have hdec := esc_dec_u_bmp _ cp hH hi lo
      rw [← hD, List.drop_drop] at hdec
      obtain ⟨r, m', l', hT, hP⟩ := esc_tail X h40 hW1 (j := k) hc1 h43 (by omega) (by omega)
        (Nat.le_refl _) (by rw [hdec])
        (by have := utf8Encode_length_le cp; omega)
      exact ⟨r, m', l', ExS.seq hG5 (ExS.seq hx (ExS.seq hN (ExS.seq hS3 (ExS.seq hLOs
        (ExS.seq hHIs hT))))), hP⟩

theorem esc_escB_lt (n : Nat) (h : n < 256) : escB n ≤ 256 := by
  unfold escB; (repeat' split) <;> omega

theorem esc_escB_ne (n : Nat) (hE : IsEsc n) (hu : n ≠ 117) : escB n ≠ 256 := by
  unfold IsEsc at hE; unfold escB; (repeat' split) <;> omega

theorem esc_body {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes} {k e : Nat}
    (X : EscCtx m pp pb inp V acc k e) {l : Locals} (h0 : l 0 = some (.ptr pp 0)) :
    ∃ r m' l', ExS Gen.prog ⟨l, m, false⟩ Gen.tg3json__str_escape.body
      (.ret (some (.int IntTy.i32 r))) ⟨l', m', false⟩ ∧ EscPost m pp pb inp V acc k e r m' := by
  have hpb := X.hC.2.2.2.2.2.2.1
  have hil := X.hC.2.2.2.2.2.2.2.1
  have he := X.he
  have hk := X.hk
  have hpp := X.hC.1
  have hpbm := X.hC.2.2.1
  have hV := X.hC.2.1
  have hcE := esc_evCur (l := l) h0 hpp hV X.hcur hpb (by omega)
  obtain ⟨c, hc⟩ := esc_get_some (inp := inp) (i := k) (by omega)
  have hS0 := esc_S0 hcE hpbm hc
  have hcl := UInt8.toNat_lt c
  have hCH := esc_CH (m := m) (l := l.upd 1 (.int ⟨8, false⟩ c.toNat)) (by simp) hcl
  have hD := esc_drop_cons hk he hc
  rw [esc_body_eq]
  by_cases hE : IsEsc c.toNat
  case neg =>
    exact ⟨0, m, _, ExS.seq hS0 (ExS.seq_ret (hCH.2 hE)), esc_fail0 X.hC X.hB X.hcur hk
      (by rw [hD]; exact esc_dec_bad c _ hE)⟩
  have hCHx := hCH.1 hE
  let l2 := (l.upd 1 (.int ⟨8, false⟩ c.toNat)).upd 2 (.int ⟨32, false⟩ (escB c.toNat))
  have hb := esc_escB_lt c.toNat hcl
  have hP1c : EvE Gen.prog ⟨l2, m, false⟩
      (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 256)))
      (boolVal (decide (escB c.toNat ≠ 256))) :=
    EvE.bin (EvE.var (by simp [l2, IntTy.u32])) (EvE.const _) (evalBin_ne_u32 _ _ (by omega) (by omega))
  have h20 : l2 0 = some (.ptr pp 0) := by simp [l2, h0]
  by_cases hu : c.toNat = 117
  · have hb256 : escB c.toNat = 256 := by rw [hu]; rfl
    have hP1 : ExS Gen.prog ⟨l2, m, false⟩ escP1 .normal ⟨l2, m, false⟩ :=
      esc_ite hP1c (by rw [if_neg (by omega)]; exact ExS.skip)
    have c75 : c = 0x75 := UInt8.toNat_inj.mp (by rw [hu]; rfl)
    rw [c75] at hD
    obtain ⟨r, m', l', hT, hP⟩ := esc_uPath X h20 hD
    exact ⟨r, m', l', ExS.seq hS0 (ExS.seq hCHx (ExS.seq hP1 hT)), hP⟩
  · have hargs : EvArgs Gen.prog ⟨l2, m, false⟩ escPutArgs
        [.ptr pp 0, .int IntTy.u32 (escB c.toNat), .int IntTy.u32 0, .int IntTy.u32 0,
         .int IntTy.u32 0, .int IntTy.u64 1] :=
      EvArgs.cons (EvE.var h20) (EvArgs.cons (EvE.var (by simp [l2, IntTy.u32]))
        (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
        (EvArgs.cons (EvE.cast (EvE.const _) rfl) (EvArgs.cons (EvE.cast (EvE.const _) rfl)
        EvArgs.nil)))))
    obtain ⟨r, m', V', acc', hx, hC', hB', hBO, hK, hN, hF, hr⟩ :=
      sbuf_put_call l2 m 4 escPutArgs pp pb inp V acc (escB c.toNat) 0 0 0 1 X.hC X.hB
        (Nat.le_refl _) (by omega) X.hov (by omega) (by omega) (by omega) (by omega) hargs
    have hP1 : ExS Gen.prog ⟨l2, m, false⟩ escP1 (.ret (some (.int IntTy.i32 r)))
        ⟨l2.upd 4 (.int IntTy.i32 r), m', false⟩ :=
      esc_ite hP1c (by
        rw [if_pos (esc_escB_ne _ hE hu)]
        exact ExS.seq hx (ExS.ret (EvE.var (by simp))))
    refine ⟨r, m', _, ExS.seq hS0 (ExS.seq hCHx (ExS.seq_ret hP1)), ?_⟩
    have hupd := Mem.upd_same_val m pp V.enc hpp
    refine esc_succ (W := V) (k' := k) (out := [UInt8.ofNat (escB c.toNat)]) X.hC X.hB hV
      (by cases V; rfl) rfl rfl rfl rfl rfl X.hcur hC' hB' hBO (by rw [hupd]; exact hK)
      (by rw [hupd]; exact hN) (by rw [hupd]; exact hF) ?_ ?_ (by simp) (Nat.le_refl _) hk
    · rcases hr with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by rw [h']; rfl⟩
    · rw [hD]; exact esc_dec_simple c _ hE hu

/-- **`tg3json__str_escape` refines `Json.escDecode`.** -/
theorem str_escape_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (k e : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hcur : CurAt V pb k) (hend : EndAt V pb e) (hk : k < e) (he : e ≤ inp.length)
    (hov : acc.length ≤ inp.length)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0]) :
    ∃ r m' V' acc' k', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 79 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ EscOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      CurAt V' pb k' ∧ k ≤ k' ∧ k' < e ∧
      (escDecode (List.drop k (List.take e inp)) = none → r = 0) ∧
      ((r = 0 ∧ (escDecode (List.drop k (List.take e inp)) = none ∨ Low m' V' inp.length)) ∨
       (r = 1 ∧ ∃ out, escDecode (List.drop k (List.take e inp)) =
          some (out, List.drop (k' + 1) (List.take e inp)) ∧ acc' = acc ++ out ∧
          out.length ≤ k' + 1 - k)) := by
  obtain ⟨r, m', l', hx, V', acc', k', P⟩ :=
    esc_body ⟨hC, hB, hcur, hend, hk, he, hov⟩ (l := frameLocals [0] [.ptr pp 0]) rfl
  exact ⟨r, m', V', acc', k',
    ExS.call_dst (f := 79) (fn := Gen.tg3json__str_escape) hargs rfl rfl hx, P⟩

end GlTF.C.Proofs
