/-
  T5: model strings. `tg3__ctx_out_of_memory`, `tg3__ctx_str` and
  `tg3__parse_string` against `FromJson.field toString?`.
-/
import GlTF.C.Proofs.T5Step

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### `tg3__ctx_out_of_memory` -/

private theorem ev_flag {lc : Locals} {m : Mem} {ro : Bool} {j cb o : Nat} {c : Block}
    (h : lc j = some (.ptr cb 0)) (hc : m cb = some c) (ho : o + 4 ≤ c.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) (.field (.var j) o))
      (.int IntTy.i32 (flagAt c o)) := by
  refine EvE.load (by simpa using evFieldVar (o := o) h hc (by omega)) ?_
  simp only [load, readBytes, hc, Ty.size, show IntTy.i32.bytes = 4 from rfl, ho, if_true,
    Res.bind_eq, Res.bind_ok]
  rfl

private theorem store_flag {lc : Locals} {m : Mem} {j cb o : Nat} {c : Block}
    (h : lc j = some (.ptr cb 0)) (hc : m cb = some c) (ho : o + 4 ≤ c.length) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i32) (.field (.var j) o)
      (.const (.int IntTy.i32 1))) .normal ⟨lc, m.upd cb (splice c o (encodeLE 4 1)), false⟩ :=
  ExS.store (by simpa using evFieldVar (o := o) h hc (by omega)) (EvE.const _) rfl
    (store_int m cb o c hc IntTy.i32 1 ho)

private theorem load_ptr_any {lc : Locals} {m : Mem} {ro : Bool} {j cb o : Nat} {c : Block}
    (h : lc j = some (.ptr cb 0)) (hc : m cb = some c) (ho : o + 8 ≤ c.length) :
    ∃ v, EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr (.field (.var j) o)) v :=
  ⟨_, EvE.load (by simpa using evFieldVar (o := o) h hc (by omega)) (by
    simp only [load, readBytes, hc, Ty.size, ho, if_true, Res.bind_eq, Res.bind_ok]; rfl)⟩

/-- **`tg3__ctx_out_of_memory`** sets both flags and changes nothing else. -/
theorem ctx_oom_call {s : State} {args : List Expr} {cb : Nat} {c : Block} {path : Val}
    (hro : s.ro = false) (ha : EvArgs Gen.prog s args [.ptr cb 0, path]) (hc : s.mem cb = some c)
    (hl : 304 ≤ c.length) (hinv : oomErr c → hasErr c) (her : ErrAt c 8) :
    ∃ c', ExS Gen.prog s (.call none 132 args) .normal { s with mem := s.mem.upd cb c' } ∧
      CtxTo c c' ∧ oomErr c' ∧ hasErr c' := by
  obtain ⟨lc0, m, ro⟩ := s
  simp only at hro hc; subst hro
  generalize hlc : frameLocals [0, 1] [.ptr cb 0, path] = lc
  have h0 : lc 0 = some (.ptr cb 0) := by rw [← hlc]; rfl
  have h1 : lc 1 = some path := by rw [← hlc]; rfl
  have hf := ev_flag (ro := false) (o := 288) h0 hc (by omega)
  by_cases ho : oomErr c
  · refine ⟨c, ?_, CtxTo.refl c, ho, hinv ho⟩
    have hb : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__ctx_out_of_memory.body (.ret none) ⟨lc, m, false⟩ :=
      ExS.seq_ret (ExS.ite (bc := true) hf (by have : flagAt c 288 ≠ 0 := ho; simp [truthy, this]) ExS.ret_none)
    subst hlc
    rw [mem_upd_of_eq m cb c hc]
    exact ExS.call (fn := Gen.tg3__ctx_out_of_memory) ha rfl rfl hb (Or.inr rfl)
  · have e1 := CtxTo.setOom hl
    have e2 := CtxTo.setErr (c := splice c 288 (encodeLE 4 1)) (by rw [e1.1.len]; exact hl)
    refine ⟨_, ?_, e1.1.trans e2.1, e2.1.oom e1.2, e2.2⟩
    have hz : flagAt c 288 = 0 := by simpa [oomErr] using ho
    have hc1 : (m.upd cb (splice c 288 (encodeLE 4 1))) cb = some (splice c 288 (encodeLE 4 1)) := by
      simp [Mem.upd]
    have s1 := store_flag (j := 0) (o := 288) h0 hc (by omega)
    have s2 := store_flag (j := 0) (o := 284) h0 hc1 (by rw [e1.1.len]; omega)
    rw [Mem.upd_upd] at s2
    have hc2 : (m.upd cb (splice (splice c 288 (encodeLE 4 1)) 284 (encodeLE 4 1))) cb =
        some (splice (splice c 288 (encodeLE 4 1)) 284 (encodeLE 4 1)) := by simp [Mem.upd]
    obtain ⟨v1, l1⟩ := load_ptr_any (ro := false) (j := 0) (o := 8) h0 hc2 (by
      rw [e2.1.len, e1.1.len]; omega)
    obtain ⟨v3, l3, l4⟩ := (her.ctxTo (e1.1.trans e2.1)).ev (cq := 0) (rr := false) h0 hc2
    obtain rfl := l1.det l3
    have hb := ExS.seq (ExS.ite (p := Gen.prog) (a := .ret none) (b := .skip) (bc := false) hf
      (by simp [truthy, hz]) ExS.skip) (ExS.seq s1 (ExS.seq s2
        (ExS.sink (EvArgs.cons l1 (EvArgs.cons (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 2)) rfl)
          (EvArgs.cons (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 50)) rfl)
          (EvArgs.cons (EvE.const (.ptr 4096 4057)) (EvArgs.cons (EvE.var h1)
          (EvArgs.cons (EvE.cast (t := IntTy.i64) (EvE.un (op := .neg) (t := IntTy.i32) (v := .int IntTy.i32 4294967295)
            (EvE.const (.int IntTy.i32 1)) rfl) rfl)
            EvArgs.nil)))))) rfl (by simp only [sinkOk, l4, u32Arg]; rfl))))
    subst hlc
    exact ExS.call (fn := Gen.tg3__ctx_out_of_memory) ha rfl rfl hb (Or.inl rfl)

/-! ### `tg3__ctx_alloc` -/

/-- **`tg3__ctx_alloc`** is `Arena.alloc`; a failure (other than a request of
    0 bytes) sets both error flags. -/
theorem ctx_alloc_exs {ap cb n : Nat} {m : Mem} {A : Arena} {c : Block} {path : Val}
    (E : Env ap cb m A c) (hn : n < 18446744073709551616) (hinv : oomErr c → hasErr c)
    (R : Nat → Nat → Prop) :
    ∃ s' c', ExS Gen.prog ⟨frameLocals [0, 1, 2] [.ptr cb 0, .int IntTy.u64 n, path], m, false⟩
        Gen.tg3__ctx_alloc.body (.ret (some (resVal (A.alloc n).1))) s' ∧
      Env ap cb s'.mem (A.alloc n).2 c' ∧ CtxTo c c' ∧ StepTo ap cb m s'.mem A (A.alloc n).2 R ∧
      (∀ b o, (A.alloc n).1 = some (b, o) → c' = c ∧ FreshAt m A (A.alloc n).2 b o n ∧
        ∃ blk, s'.mem b = some blk ∧ o + n ≤ blk.length) ∧
      ((A.alloc n).1 = none → n ≠ 0 → oomErr c' ∧ hasErr c') := by
  generalize hlc : frameLocals [0, 1, 2] [.ptr cb 0, .int IntTy.u64 n, path] = lc
  have h0 : lc 0 = some (.ptr cb 0) := by rw [← hlc]; rfl
  have h1 : lc 1 = some (.int IntTy.u64 n) := by rw [← hlc]; rfl
  have h2 : lc 2 = some path := by rw [← hlc]; rfl
  have hz := evEqU64 (s := ⟨lc, m, false⟩) (EvE.var h1)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hn (by decide)
  by_cases h : n = 0
  · subst h
    have ha : A.alloc 0 = (none, A) := by simp [Arena.alloc]
    rw [ha]
    exact ⟨_, c, ExS.seq_ret (ExS.ite (bc := true) hz rfl (ExS.ret (EvE.const _))), E, CtxTo.refl c,
      StepTo.refl ap cb m A R, fun _ _ h => (by cases h), fun _ h => absurd rfl h⟩
  · obtain ⟨m1, hx, hA1, hF1⟩ := arena_alloc_call lc m 3
      [(.load .ptr (.field (.var 0) 0)), (.var 1)] ap n A E.arena
      (EvArgs.cons (E.ev_arena h0) (EvArgs.cons (EvE.var h1) EvArgs.nil)) hn
    obtain ⟨E1, S1⟩ := E.alloc hA1 hF1.keep hF1.1 R
    have g0 := ExS.ite (p := Gen.prog) (a := .ret (some (.const .null))) (b := .skip) (bc := false)
      (by simpa [h] using hz) rfl ExS.skip
    cases hr : (A.alloc n).1 with
    | none =>
      rw [hr] at hx
      have h3 : (lc.upd 3 (resVal none)) 3 = some .null := by simp [Locals.upd, resVal]
      obtain ⟨c', hoom, hct, ho, he⟩ := ctx_oom_call (s := ⟨lc.upd 3 (resVal none), m1, false⟩)
        (args := [(.var 0), (.var 2)]) rfl
        (EvArgs.cons (EvE.var (by simpa [Locals.upd] using h0))
          (EvArgs.cons (EvE.var (by simpa [Locals.upd] using h2)) EvArgs.nil)) E1.ctx E1.ctxLen hinv E1.ctxErr
      obtain ⟨E2, S2⟩ := E1.setCtx hct R
      exact ⟨_, c', ExS.seq g0 (ExS.seq hx (ExS.seq (ExS.ite (bc := true)
        (evLnotNull (EvE.var h3)) rfl hoom) (ExS.ret (EvE.var h3)))), E2, hct,
        S1.trans S2 E1.nodup E2.own, fun _ _ h => (by cases h), fun _ _ => ⟨ho, he⟩⟩
    | some bo =>
      obtain ⟨b, o⟩ := bo
      rw [hr] at hx
      have h3 : (lc.upd 3 (resVal (some (b, o)))) 3 = some (.ptr b o) := by simp [Locals.upd, resVal]
      obtain ⟨blk, hm, _, hl, _⟩ := alloc_region hA1 hr
      refine ⟨_, c, ExS.seq g0 (ExS.seq hx (ExS.seq (ExS.ite (a := .call none 132 [(.var 0), (.var 2)])
        (b := .skip) (bc := false) (evLnotPtr (EvE.var h3)) rfl ExS.skip) (ExS.ret (EvE.var h3)))),
        E1, CtxTo.refl c, S1, fun b' o' h => ?_, fun h => (by cases h)⟩
      cases h
      exact ⟨rfl, E.fresh E1 hr, blk, hm, hl⟩

/-! ### `tg3__ctx_str` -/

/-- The argument `s` of `tg3__ctx_str`: null for an empty string, or the bytes
    in a block that the call does not write. -/
def SrcAt (ap cb : Nat) (m : Mem) (A : Arena) (q : Nat) (p : Val) (str : Bytes) : Prop :=
  (p = .null ∧ str = []) ∨ ∃ sb so sblk, p = .ptr sb so ∧ m sb = some sblk ∧
    so + str.length ≤ sblk.length ∧ (sblk.drop so).take str.length = str ∧
    ¬ Own ap cb sb ∧ sb ≠ q ∧ sb ∉ ids A

/-- A `tg3_str` at `q + qo` with contents `str`: null and 0 when empty, or a
    NUL-terminated copy allocated by this step. -/
def StrNew (m m' : Mem) (A A' : Arena) (q qo : Nat) (str : Bytes) : Prop :=
  ∃ blk, m' q = some blk ∧ Fld32 blk (qo + 8) str.length ∧
    ((str = [] ∧ Fld blk qo 0) ∨
     ∃ b o ob, Fld blk qo (ptrPack (.ptr b o)) ∧ FreshAt m A A' b o (str.length + 1) ∧
       m' b = some ob ∧ o + (str.length + 1) ≤ ob.length ∧
       (ob.drop o).take (str.length + 1) = str ++ [0])

/-- An empty `tg3_str` (null, 0). -/
def StrZero (m' : Mem) (q qo : Nat) : Prop :=
  ∃ blk, m' q = some blk ∧ Fld32 blk (qo + 8) 0 ∧ Fld blk qo 0

private theorem encodeLE_ne (k v : Nat) (h : 0 < k) : encodeLE k v ≠ [] := by
  intro e; have := encodeLE_length k v; rw [e] at this; simp at this; omega

/-- Storing a pointer and a length into a `tg3_str` output. -/
private theorem store_str {ap cb q qo len j : Nat} {m : Mem} {A : Arena} {c qblk : Block}
    {lc : Locals} {pE lE : Expr} {p : Val} (E : Env ap cb m A c)
    (O : OutAt ap cb m A q qo 16 qblk) (hj : lc j = some (.ptr q qo))
    (hp : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ pE p) (hpl : ptrPack p < 18446744073709551616)
    (hle : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ lE (.int IntTy.u32 len)) (hlen : len < 4294967296) :
    ∃ m1 qb, ExS Gen.prog ⟨lc, m, false⟩ (.store .ptr (.field (.var j) 0) pE) .normal
        ⟨lc, m1, false⟩ ∧
      ExS Gen.prog ⟨lc, m1, false⟩ (.store (.int IntTy.u32) (.field (.var j) 8) lE) .normal
        ⟨lc, m.upd q qb, false⟩ ∧
      Env ap cb (m.upd q qb) A c ∧ OutAt ap cb (m.upd q qb) A q qo 16 qb ∧
      StepTo ap cb m (m.upd q qb) A A (Reg q qo 16) ∧
      Fld qb qo (ptrPack p) ∧ Fld32 qb (qo + 8) len ∧ qb.length = qblk.length ∧
      ∀ i, ¬ Reg q qo 16 q i → qb[i]? = qblk[i]? := by
  have hO := O.len
  obtain ⟨E1, O1, S1⟩ := E.write (d := qo) (bs := encodeLE 8 (ptrPack p)) O (Nat.le_refl _)
    (by simp) (encodeLE_ne _ _ (by omega))
  obtain ⟨E2, O2, S2⟩ := E1.write (d := qo + 8) (bs := encodeLE 4 len) O1 (by omega)
    (by simp) (encodeLE_ne _ _ (by omega))
  rw [Mem.upd_upd] at E2 O2 S2
  have l1 : (splice qblk qo (encodeLE 8 (ptrPack p))).length = qblk.length := splice8_length (by omega)
  have s1 := ExS.store (p := Gen.prog) (evFieldVar (rr := false) (o := 0) hj O.mem (by omega)) (hp m) rfl
    (store_ptr_fld O.mem (by omega) p)
  have s2 := ExS.store (p := Gen.prog) (evFieldVar (rr := false) (o := 8) hj O1.mem (by omega))
    (hle _) rfl (store_int _ q (qo + 8) _ O1.mem IntTy.u32 len (by
      rw [l1, show IntTy.u32.bytes = 4 from rfl]; omega))
  simp only [Nat.add_zero, show IntTy.u32.bytes = 4 from rfl] at s1 s2
  rw [Mem.upd_upd] at s2
  have hT := S1.trans S2 E1.nodup E2.own
  refine ⟨_, _, s1, s2, E2, O2, hT, ?_, ?_, ?_, ?_⟩
  · exact (Fld.splice_same (by omega) hpl).splice_other (by rw [encodeLE_length, l1]; omega)
      (Or.inl (Nat.le_refl _))
  · exact Fld32.splice_same (by rw [l1]; omega) hlen
  · rw [splice_length _ _ _ (by rw [encodeLE_length, l1]; omega), l1]
  · intro i hi
    have : ¬ (qo ≤ i ∧ i < qo + 16) := fun h => hi ⟨rfl, h.1, h.2⟩
    rw [splice_getElem? _ _ _ (by rw [encodeLE_length, l1]; omega), encodeLE_length]
    have e1 : (splice qblk qo (encodeLE 8 (ptrPack p)))[i]? = qblk[i]? := by
      rw [splice_getElem? _ _ _ (by rw [encodeLE_length]; omega), encodeLE_length]
      split
      · rfl
      · rw [if_neg (by omega)]
    split
    · exact e1
    · rw [if_neg (by omega)]; exact e1

private theorem fld_zero_ptr {b : Block} {o : Nat} (h : Fld b o (ptrPack .null)) : Fld b o 0 := h

/-- **`tg3__ctx_str`** stores a copy of `str` in the output, or records that
    memory ran out and stores the empty string. -/
theorem ctx_str_exs {ap cb q qo : Nat} {m : Mem} {A : Arena} {c qblk : Block} {p : Val} {str : Bytes}
    (E : Env ap cb m A c) (O : OutAt ap cb m A q qo 16 qblk) (hs : SrcAt ap cb m A q p str)
    (hlen : str.length < 4294967296) (hinv : oomErr c → hasErr c) :
    ∃ o s' c' A', ExS Gen.prog ⟨frameLocals [0, 1, 2, 3]
        [.ptr cb 0, p, .int IntTy.u32 str.length, .ptr q qo], m, false⟩ Gen.tg3__ctx_str.body o s' ∧
      (o = .normal ∨ o = .ret none) ∧
      Env ap cb s'.mem A' c' ∧ CtxTo c c' ∧ StepTo ap cb m s'.mem A A' (Reg q qo 16) ∧
      ((c' = c ∧ StrNew m s'.mem A A' q qo str) ∨
       (oomErr c' ∧ hasErr c' ∧ StrZero s'.mem q qo)) := by
  generalize hlc : frameLocals [0, 1, 2, 3]
    [.ptr cb 0, p, .int IntTy.u32 str.length, .ptr q qo] = lc
  have h0 : lc 0 = some (.ptr cb 0) := by rw [← hlc]; rfl
  have h1 : lc 1 = some p := by rw [← hlc]; rfl
  have h2 : lc 2 = some (.int IntTy.u32 str.length) := by rw [← hlc]; rfl
  have h3 : lc 3 = some (.ptr q qo) := by rw [← hlc]; rfl
  obtain ⟨m0, qb, s1, s2, E1, O1, S1, F0, F8, hql, hqs⟩ := store_str (pE := .const .null)
    (lE := .cast IntTy.u32 (.const (.int IntTy.i32 0))) (p := .null) (len := 0) E O h3
    (fun m => EvE.const _) (by decide) (fun m => EvE.cast (EvE.const _) rfl) (by decide)
  rcases hs with ⟨rfl, rfl⟩ | ⟨sb, so, sblk, rfl, hsm, hsl, hst, hso, hsq, hsi⟩
  · have hb : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__ctx_str.body (.ret none) _ := ExS.seq s1 (ExS.seq s2 (ExS.seq_ret (ExS.ite (bc := true)
      (evLnotNull (EvE.var h1)) rfl ExS.ret_none)))
    exact ⟨_, _, c, A, hb, Or.inr rfl, E1, CtxTo.refl c, S1,
      Or.inl ⟨rfl, qb, by simp [Mem.upd], F8, Or.inl ⟨rfl, F0⟩⟩⟩
  · have g1 := ExS.ite (p := Gen.prog) (a := .ret none) (b := .skip) (bc := false)
      (evLnotPtr (EvE.var (i := 1) (s := ⟨lc, m.upd q qb, false⟩) h1)) rfl ExS.skip
    have hsm1 : (m.upd q qb) sb = some sblk := by simp [Mem.upd, hsq, hsm]
    obtain ⟨lc', m2, hx, hA2, hk2, hf2, hr2⟩ := strdup_body (m.upd q qb) ap A
      (frameLocals [0, 1, 2] [.ptr ap 0, .ptr sb so, .int IntTy.u64 str.length]) sb so str.length sblk
      E1.arena rfl rfl rfl hsm1 hsl (by omega)
      ⟨fun e => hso (Or.inl e), fun e => hso (Or.inr (Or.inl e)), hsi⟩
    have hcall := ExS.call_dst (fn := Gen.tg3__arena_strdup) (d := 4) (f := 71)
      (s := ⟨lc, m.upd q qb, false⟩)
      (args := [(.load .ptr (.field (.var 0) 0)), (.var 1), (.cast IntTy.u64 (.var 2))])
      (EvArgs.cons (E1.ev_arena h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons
        (EvE.cast (t := IntTy.u64) (EvE.var h2) (evalCast_u64_u32 _ hlen))
        EvArgs.nil))) rfl rfl hx
    obtain ⟨E2, S2⟩ := E1.alloc hA2 hk2 hf2 (Reg q qo 16)
    obtain ⟨_, S2'⟩ := E1.alloc hA2 hk2 hf2 (fun _ _ => False)
    obtain ⟨qb2, O2, hq2l, hq2⟩ := O1.step S2'.toStepW E2.nodup
    have S12 := S1.trans S2 E1.nodup E2.own
    cases hr : (A.alloc (str.length + 1)).1 with
    | none =>
      rw [hr] at hcall
      have hn : (lc.upd 4 (resVal none)) 4 = some .null := by simp [Locals.upd, resVal]
      obtain ⟨c', hoom, hct, ho, he⟩ := ctx_oom_call
        (s := ⟨lc.upd 4 (resVal none), m2, false⟩) (args := [(.var 0), (.const .null)]) rfl
        (EvArgs.cons (EvE.var (by simpa [Locals.upd] using h0)) (EvArgs.cons (EvE.const _) EvArgs.nil))
        E2.ctx E2.ctxLen hinv E2.ctxErr
      obtain ⟨E3, S3⟩ := E2.setCtx hct (Reg q qo 16)
      have hb : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__ctx_str.body (.ret none) _ :=
        ExS.seq s1 (ExS.seq s2 (ExS.seq g1 (ExS.seq hcall (ExS.seq_ret (ExS.ite (bc := true)
        (evLnotNull (EvE.var hn)) rfl (ExS.seq hoom ExS.ret_none))))))
      have hqc : q ≠ cb := fun e => O.own (Or.inr (Or.inr (Or.inl e)))
      have hO := O1.len
      refine ⟨_, _, c', _, hb, Or.inr rfl, E3, hct, S12.trans S3 E2.nodup E3.own,
        Or.inr ⟨ho, he, qb2, by simp [Mem.upd, hqc, O2.mem], ?_, ?_⟩⟩
      · exact F8.congr hq2l fun i a b => hq2 i (O1.vis i (by omega) (by omega)) (by simp)
      · exact (fld_zero_ptr F0).congr hq2l fun i a b =>
          hq2 i (O1.vis i (by omega) (by omega)) (by simp)
    | some bo =>
      obtain ⟨b, o⟩ := bo
      rw [hr] at hcall
      have hn : (lc.upd 4 (resVal (some (b, o)))) 4 = some (.ptr b o) := by simp [Locals.upd, resVal]
      have hFr1 := E1.fresh E2 hr
      have hbo := E2.own b hFr1.mem
      have hFr := hFr1.pull S1.toStepW hbo
      obtain ⟨ob, hob, hol, hot⟩ := hr2 b o hr
      have hsmall := hFr.small
      obtain ⟨m3, qb3, t1, t2, E3, O3, S3, G0, G8, hq3l, hq3⟩ := store_str (j := 3)
        (lc := lc.upd 4 (resVal (some (b, o)))) (pE := .var 4) (lE := .var 2) (p := .ptr b o)
        (len := str.length) E2 O2 (by simpa [Locals.upd] using h3) (fun m => EvE.var hn)
        (by simp only [ptrPack]; omega)
        (fun m => EvE.var (by simpa [Locals.upd] using h2)) hlen
      have hb : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__ctx_str.body .normal _ :=
        ExS.seq s1 (ExS.seq s2 (ExS.seq g1 (ExS.seq hcall (ExS.seq
        (ExS.ite (a := .seq (.call none 132 [(.var 0), (.const .null)]) (.ret none)) (b := .skip)
          (bc := false) (evLnotPtr (EvE.var hn)) rfl ExS.skip) (ExS.seq t1 t2)))))
      have hrest : ∃ ob3, (m2.upd q qb3) b = some ob3 ∧ ob3.length = ob.length ∧
          ∀ i, o ≤ i → i < o + (str.length + 1) → ob3[i]? = ob[i]? := by
        by_cases hbq : b = q
        · subst hbq
          rw [O2.mem] at hob; cases hob
          refine ⟨qb3, by simp [Mem.upd], hq3l, fun i a b' => hq3 i fun hreg => ?_⟩
          exact hFr.before i a b' _ O.mem (O.vis i hreg.2.1 hreg.2.2)
        · exact ⟨ob, by simp [Mem.upd, hbq, hob], rfl, fun _ _ _ => rfl⟩
      obtain ⟨ob3, hm3, hl3, he3⟩ := hrest
      refine ⟨_, _, c, _, hb, Or.inl rfl, E3, CtxTo.refl c, S12.trans S3 E2.nodup E3.own,
        Or.inl ⟨rfl, qb3, by simp [Mem.upd], G8, Or.inr ⟨b, o, ob3, G0, hFr, hm3, by omega, ?_⟩⟩⟩
      rw [take_drop_congr he3, hot, hst]

/-! ### `tg3__parse_string` -/

/-- Blocks a parser of an output in block `q` leaves alone: the JSON tree has
    to live in such blocks. -/
def Foreign (ap cb q : Nat) (A : Arena) (x : Nat) : Prop := ¬ Own ap cb x ∧ x ∉ ids A ∧ x ≠ q

/-- What `tg3__parse_string` does, by the specified result of the member.
    A member that is missing gives the empty string. When memory runs out the
    output is empty and the context records it. -/
def StrFieldPost (m m' : Mem) (A A' : Arena) (c c' : Block) (cb q qo : Nat) (r : Val) :
    FieldRes Bytes → Prop
  | .error => r = boolVal false ∧ hasErr c' ∧ A' = A ∧ m' = m.upd cb c'
  | .absent => r = boolVal true ∧ c' = c ∧ StrNew m m' A A' q qo []
  | .value str => (r = boolVal true ∧ c' = c ∧ StrNew m m' A A' q qo str) ∨
      (r = boolVal (decide (str = [])) ∧ oomErr c' ∧ hasErr c' ∧ StrZero m' q qo)

private def strFld (k : Nat) : Expr := .field (.field (.field (.var 6) 8) 0) k
private def strRetE : Expr :=
  .lor (.bin .ne none (.load .ptr (.field (.var 3) 0)) (.const .null))
    (.bin .eq (some IntTy.u64) (.load (.int IntTy.u64) (strFld 8)) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
private def strTail : Stmt :=
  .seq (.ite (.bin .ne (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 6) 0)))
      (.cast IntTy.u32 (.const (.int IntTy.i32 4)))) (errS 11 4096) .skip)
    (.seq (.call none 134 [(.var 0), (.load .ptr (strFld 0)),
        (.cast IntTy.u32 (.load (.int IntTy.u64) (strFld 8))), (.var 3)])
      (.ret (some strRetE)))

private theorem parse_string_body_eq : Gen.tg3__parse_string.body =
    .seq (.set 6 (.call 126 [(.var 1), (.var 2)]))
      (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) (.seq (.ite (.var 4) (errS 12 3875) .skip)
          (.seq (.store .ptr (.field (.var 3) 0) (.const .null))
            (.seq (.store (.int IntTy.u32) (.field (.var 3) 8) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              fRet1))) .skip) strTail) := rfl

private theorem strFld_ev {lc : Locals} {m : Mem} {ro : Bool} {b o k : Nat} {blk : Block}
    (h6 : lc 6 = some (.ptr b o)) (hm : m b = some blk) (hl : o + 8 + k ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (strFld k) (.ptr b (o + 8 + k)) := by
  refine EvE.field (EvE.field (r := .ptr b (o + 8)) (evFieldVar (o := 8) h6 hm (by omega)) ?_) ?_
  · simp only [ptrAddN, hm, Nat.add_zero]; rw [if_pos (by omega)]
  · simp only [ptrAddN, hm]; rw [if_pos (by omega)]

private theorem strRet_ev {lc : Locals} {m : Mem} {ro : Bool} {b o q qo n : Nat} {blk qb : Block}
    {p : Val} (h6 : lc 6 = some (.ptr b o)) (h3 : lc 3 = some (.ptr q qo)) (hm : m b = some blk)
    (hl : o + 24 ≤ blk.length) (h16 : Fld blk (o + 16) n) (hq : m q = some qb) {isnull : Bool}
    (hp : ∃ p, EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr (.field (.var 3) 0)) p ∧
      isPtr p = true ∧ ptrEq p .null = isnull) :
    EvE Gen.prog ⟨lc, m, ro⟩ strRetE (boolVal (!isnull || decide (n = 0))) := by
  obtain ⟨p, hp, hpp, hpe⟩ := hp
  have e1 : EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .ne none (.load .ptr (.field (.var 3) 0)) (.const .null)) (boolVal (!isnull)) :=
    EvE.bin hp (EvE.const _) (by
      subst hpe; cases p <;> first | rfl | simp [isPtr] at hpp)
  have e2 := evEqU64 (evLoadFld (strFld_ev (ro := ro) (k := 8) h6 hm (by omega)) hm
    (by rw [show o + 8 + 8 = o + 16 by omega]; exact h16))
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) h16.2.2 (by decide)
  exact ev_lor e1 fun _ => e2

/-- **`tg3__parse_string` refines the specification**, up to running out of
    memory. -/
theorem parse_string_exs {ap cb q qo : Nat} {m : Mem} {A : Arena} {c qblk : Block}
    {op kp par : Val} {ov : Value} {key : Bytes} {req : Bool}
    (E : Env ap cb m A c) (O : OutAt ap cb m A q qo 16 qblk)
    (hv : OptValIn (Foreign ap cb q A) m op (some ov)) (hk : KeyAt m kp key) (hne : key ≠ [])
    (hkl : key.length < 18446744073709551616)
    (hlen : ∀ str, get? ov key = some (.string str) → str.length < 4294967296)
    (hinv : oomErr c → hasErr c) :
    ∃ r s' c' A', ExS Gen.prog ⟨frameLocals Gen.tg3__parse_string.params
        [.ptr cb 0, op, kp, .ptr q qo, boolVal req, par], m, false⟩ Gen.tg3__parse_string.body
        (.ret (some r)) s' ∧
      Env ap cb s'.mem A' c' ∧ CtxTo c c' ∧ StepTo ap cb m s'.mem A A' (Reg q qo 16) ∧
      StrFieldPost m s'.mem A A' c c' cb q qo r (field toString? ov key req) := by
  generalize hlc : frameLocals Gen.tg3__parse_string.params
    [.ptr cb 0, op, kp, .ptr q qo, boolVal req, par] = lc
  rw [parse_string_body_eq]
  have h1 : lc 1 = some op := by rw [← hlc]; rfl
  have h2 : lc 2 = some kp := by rw [← hlc]; rfl
  obtain ⟨p, hp, hpv⟩ := json_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var h1) (EvE.var h2) hv hk hne hkl
  have hloc : FLoc (lc.upd 6 p) cb 0 q qo kp par := by subst hlc; exact ⟨rfl, rfl, rfl, rfl⟩
  have h4 : (lc.upd 6 p) 4 = some (boolVal req) := by subst hlc; rfl
  have h6 : (lc.upd 6 p) 6 = some p := by simp [Locals.upd]
  have g1 := ExS.set (i := 6) hp
  have hE := CtxTo.setErr E.ctxLen
  obtain ⟨EE, SE⟩ := E.setCtx hE.1 (Reg q qo 16)
  have herr := fun code fmt => errS_exs hloc E.ctx (by have := E.ctxLen; omega) E.ctxErr code fmt
  simp only [withError, Nat.zero_add] at herr
  simp only [Option.bind_some] at hpv
  unfold field
  cases hg : get? ov key with
  | none =>
    rw [hg] at hpv
    obtain rfl : p = .null := hpv
    have hn := evLnotNull (EvE.var (p := Gen.prog) (i := 6) (s := ⟨lc.upd 6 .null, m, false⟩) h6)
    cases req with
    | true =>
      exact ⟨_, _, _, A, ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq_ret
        (ExS.ite (bc := true) (EvE.var h4) rfl (herr 12 3875))))), EE, hE.1, SE, rfl, hE.2, rfl, rfl⟩
    | false =>
      obtain ⟨m1, qb, s1, s2, E1, O1, S1, F0, F8, _, _⟩ := store_str (pE := .const .null)
        (lE := .cast IntTy.u32 (.const (.int IntTy.i32 0))) (p := .null) (len := 0) E O hloc.h3
        (fun m => EvE.const _) (by decide) (fun m => EvE.cast (EvE.const _) rfl) (by decide)
      exact ⟨_, _, c, A, ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq
        (ExS.ite (bc := false) (EvE.var h4) rfl ExS.skip) (ExS.seq s1 (ExS.seq s2
          (ExS.ret (EvE.const _))))))), E1, CtxTo.refl c, S1, rfl, rfl, qb, by simp [Mem.upd], F8,
          Or.inl ⟨rfl, F0⟩⟩
  | some v =>
    rw [hg] at hpv
    obtain ⟨b, o, ids', rfl, hval, hFb, hFi⟩ := hpv
    have hn : EvE Gen.prog ⟨lc.upd 6 (.ptr b o), m, false⟩ (.un .lnot IntTy.i32 (.var 6))
        (boolVal false) := evLnotPtr (EvE.var h6)
    have g2 := ExS.ite (p := Gen.prog) (a := .seq (.ite (.var 4) (errS 12 3875) .skip)
          (.seq (.store .ptr (.field (.var 3) 0) (.const .null))
            (.seq (.store (.int IntTy.u32) (.field (.var 3) 8) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              fRet1))) (b := .skip) (bc := false) hn rfl ExS.skip
    obtain ⟨blk, hm, hbl, hf⟩ := valAt_type hval
    have ht := EvE.bin (EvE.cast (evLoadU32Fld (ro := false) (evFieldVar (o := 0) h6 hm (by omega)) hm hf)
      (vfree_cast_u32_self _ hf.2.2)) (EvE.cast (EvE.const (.int IntTy.i32 4))
        (vfree_cast_u32_i32 4 (by omega))) (evalBin_ne_u32 _ 4 hf.2.2 (by omega))
    by_cases hty : valTypeCode v = 4
    · cases v with
      | string str =>
        cases hval with
        | string hm' _ _ _ h8 h16 hrep _ _ =>
          rw [hm] at hm'; cases hm'
          have hstr := hlen str hg
          have g3 := ExS.ite (p := Gen.prog) (a := errS 11 4096) (b := .skip) (bc := false)
            (by simpa [valTypeCode] using ht) rfl ExS.skip
          have hsrc : ∃ sp, EvE Gen.prog ⟨lc.upd 6 (.ptr b o), m, false⟩ (.load .ptr (strFld 0)) sp ∧
              SrcAt ap cb m A q sp str := by
            have ha := strFld_ev (ro := false) (k := 0) h6 hm (by omega)
            cases hrep with
            | nil =>
              exact ⟨.null, by simpa [optPtr] using evLoadFldPtr (x := none) ha hm h8 (by simp),
                Or.inl ⟨rfl, rfl⟩⟩
            | @some sb sblk _ hsb _ hsm hsl hst =>
              have hF := hFi sb (List.mem_singleton_self _)
              refine ⟨.ptr sb 0, vfree_evLoadPtrAt ha hm h8 hsb, Or.inr ⟨sb, 0, sblk, rfl, hsm,
                by omega, ?_, hF.1, hF.2.2, hF.2.1⟩⟩
              have := congrArg (List.take str.length) hst
              rw [List.take_take, Nat.min_eq_left (by omega)] at this
              simpa using this
          obtain ⟨sp, hsp, hsrc⟩ := hsrc
          obtain ⟨out, s', c', A', hx, hout, E', hct, hS, hr⟩ := ctx_str_exs E O hsrc hstr hinv
          have hlenE : EvE Gen.prog ⟨lc.upd 6 (.ptr b o), m, false⟩
              (.cast IntTy.u32 (.load (.int IntTy.u64) (strFld 8))) (.int IntTy.u32 str.length) := by
            refine EvE.cast (evLoadFld (strFld_ev (k := 8) h6 hm (by omega)) hm
              (by rw [show o + 8 + 8 = o + 16 by omega]; exact h16)) ?_
            simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.u32, IntTy.u64, IntTy.modulus]; omega
          have hcall := ExS.call (fn := Gen.tg3__ctx_str) (f := 134)
            (s := ⟨lc.upd 6 (.ptr b o), m, false⟩) (EvArgs.cons (EvE.var (i := 0) hloc.h0)
              (EvArgs.cons hsp (EvArgs.cons hlenE (EvArgs.cons (EvE.var (i := 3) hloc.h3) EvArgs.nil))))
            rfl rfl hx hout
          have hm2 := hS.same hFb.1 hFb.2.1 (fun i h => hFb.2.2 h.1) hm
          have hfin : ∀ {isn : Bool} {qb : Block}, s'.mem q = some qb →
              (∃ p, EvE Gen.prog ⟨lc.upd 6 (.ptr b o), s'.mem, false⟩
                (.load .ptr (.field (.var 3) 0)) p ∧ isPtr p = true ∧ ptrEq p .null = isn) →
              ExS Gen.prog ⟨lc, m, false⟩ (.seq (.set 6 (.call 126 [(.var 1), (.var 2)]))
                (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) (.seq (.ite (.var 4) (errS 12 3875) .skip)
                  (.seq (.store .ptr (.field (.var 3) 0) (.const .null))
                  (.seq (.store (.int IntTy.u32) (.field (.var 3) 8)
                    (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) fRet1))) .skip) strTail))
                (.ret (some (boolVal (!isn || decide (str.length = 0)))))
                ⟨lc.upd 6 (.ptr b o), s'.mem, false⟩ := fun hq hp =>
            ExS.seq g1 (ExS.seq g2 (ExS.seq g3 (ExS.seq hcall
              (ExS.ret (strRet_ev (p := .null) h6 hloc.h3 hm2 hbl h16 hq hp)))))
          have hnull : ∀ {qb : Block}, s'.mem q = some qb → Fld qb qo 0 →
              ∃ p, EvE Gen.prog ⟨lc.upd 6 (.ptr b o), s'.mem, false⟩
                (.load .ptr (.field (.var 3) 0)) p ∧ isPtr p = true ∧ ptrEq p .null = true :=
            fun hq h0 => ⟨.null, evLoadFldPtr (x := none)
              (evFieldVar (o := 0) hloc.h3 hq (by have := h0.1; omega)) hq h0 (by simp), rfl, rfl⟩
          have hdl : decide (str.length = 0) = decide (str = []) := by
            simp [List.length_eq_zero_iff]
          simp only [toString?]
          rcases hr with ⟨rfl, hnew⟩ | ⟨ho, he, qb, hq, h8', h0'⟩
          · obtain ⟨qb, hq, hq8, hcase⟩ := hnew
            rcases hcase with ⟨rfl, h0'⟩ | ⟨b', o', ob, h0', hfr, hrest⟩
            · exact ⟨_, _, c', A', hfin hq (hnull hq h0'), E', hct, hS,
                Or.inl ⟨rfl, rfl, qb, hq, hq8, Or.inl ⟨rfl, h0'⟩⟩⟩
            · have hsm := hfr.small
              refine ⟨_, _, c', A', hfin (isn := false) hq ⟨.ptr b' o', ?_, rfl, rfl⟩, E', hct, hS,
                Or.inl ⟨by simp, rfl, qb, hq, hq8, Or.inr ⟨b', o', ob, h0', hfr, hrest⟩⟩⟩
              refine EvE.load (by simpa using evFieldVar (o := 0) hloc.h3 hq (by have := h0'.1; omega)) ?_
              have hl0 := h0'.1
              simp only [load, readBytes, hq, Ty.size, hl0, if_true, Res.bind_eq, Res.bind_ok]
              rw [h0'.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt (by simpa using h0'.2.2),
                ptrUnpack_pack _ _ (by omega) (by omega)]
              rfl
          · exact ⟨_, _, c', A', hfin hq (hnull hq h0'), E', hct, hS,
              Or.inr ⟨by simp [hdl], ho, he, qb, hq, h8', h0'⟩⟩
      | _ => simp [valTypeCode] at hty
    · have hc : toString? v = none := by cases v <;> first | rfl | simp [valTypeCode] at hty
      simp only [hc]
      exact ⟨_, _, _, A, ExS.seq g1 (ExS.seq g2 (ExS.seq_ret (ExS.ite (bc := true)
        (by simpa [hty] using ht) rfl (herr 11 4096)))), EE, hE.1, SE, rfl, hE.2, rfl, rfl⟩

end GlTF.C.Proofs
