/-
  T2 reporting: the spec-rule reporting pass.

  `tg3__spec_rule_msg` (message lookup), `tg3__spec_report` (one object's
  diagnostics, pushed through the MiniC `.sink`) and `tg3__validate_spec`
  (all objects).  Proven: no UB, termination, the push counter equals
  `Report.specReport`, and memory is unchanged (the pass only reads the
  model; the sink's real effect is outside the modelled memory).
-/
import GlTF.C.Proofs.ErrAt
import GlTF.C.Proofs.T2ModelLayout
import GlTF.Report

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## `tg3__spec_rule_msg`: a switch over literal pointers -/

def ruleSel : Expr :=
  .bin .add (some IntTy.u32) (.bin .mul (some IntTy.u32) (.var 0) (.const (.int IntTy.u32 16)))
    (.var 1)

/-- `switch` chain: case constants and the literal offsets they return. -/
def ruleChain : List (Nat × Nat) → Stmt
  | [] => .ret (some (.const .null))
  | (c, o) :: t =>
    .ite (.bin .eq (some IntTy.u32) ruleSel (.const (.int IntTy.u32 c)))
      (.ret (some (.const (.ptr 4096 o)))) (ruleChain t)

def ruleTable : List (Nat × Nat) :=
  [(0, 147), (16, 204), (32, 204), (33, 228), (34, 274), (48, 304), (49, 323), (50, 365),
   (51, 417), (52, 469), (64, 495), (65, 524), (80, 556), (81, 596), (82, 621), (83, 680),
   (96, 702), (97, 743), (112, 778), (113, 809), (114, 855), (128, 897), (144, 922),
   (145, 962), (160, 981), (161, 1008), (162, 1035), (163, 1066)]

theorem rule_msg_body : Gen.tg3__spec_rule_msg.body = ruleChain ruleTable := rfl

def ruleLookup (n : Nat) : List (Nat × Nat) → Val
  | [] => .null
  | (c, o) :: t => if n = c then .ptr 4096 o else ruleLookup n t

theorem ruleChain_exs (st : State) (n : Nat) (hn : n < 4294967296)
    (hsel : EvE Gen.prog st ruleSel (.int IntTy.u32 n)) :
    ∀ t : List (Nat × Nat), (∀ x ∈ t, x.1 < 4294967296) →
      ExS Gen.prog st (ruleChain t) (.ret (some (ruleLookup n t))) st := by
  intro t
  induction t with
  | nil => intro _; exact ExS.ret (EvE.const _)
  | cons x t ih =>
    intro hb
    obtain ⟨c, o⟩ := x
    have hc : c < 4294967296 := hb (c, o) (by simp)
    have he := EvE.bin hsel (EvE.const (.int IntTy.u32 c)) (evalBin_eq_u32 n c hn hc)
    by_cases h : n = c
    · have := ExS.ite (b := ruleChain t) (bc := true) he (by simp [h, truthy_boolVal])
        (ExS.ret (EvE.const (.ptr 4096 o)) (s := st) (p := Gen.prog))
      simpa [ruleChain, ruleLookup, h] using this
    · have := ExS.ite (a := .ret (some (.const (.ptr 4096 o)))) (bc := false) he (by simp [h, truthy_boolVal])
        (ih (fun y hy => hb y (by simp [hy])))
      simpa [ruleChain, ruleLookup, h] using this

/-- The message pointer for `(kind, k)` with `kind, k < 16`. -/
def ruleMsg (kind k : Nat) : Val := ruleLookup (kind * 16 + k) ruleTable

theorem ruleMsg_null_iff : ∀ kind, kind < 16 → ∀ k, k < 16 →
    (ruleMsg kind k = .null ↔ Report.specRuleCount kind ≤ k) := by decide

theorem ruleMsg_cases (kind k : Nat) :
    ruleMsg kind k = .null ∨ ∃ o, ruleMsg kind k = .ptr 4096 o := by
  unfold ruleMsg
  generalize ruleTable = t
  induction t with
  | nil => exact Or.inl rfl
  | cons x t ih =>
    obtain ⟨c, o⟩ := x
    by_cases h : kind * 16 + k = c
    · exact Or.inr ⟨o, by simp [ruleLookup, h]⟩
    · simpa [ruleLookup, h] using ih

theorem specRuleCount_le (kind : Nat) : Report.specRuleCount kind ≤ 5 := by
  unfold Report.specRuleCount
  rcases kind with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | kind <;> simp

theorem evalBin_mul_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296)
    (h : a * b < 4294967296) :
    evalBin .mul (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a * b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt h]

/-- Expression-level call `tg3__spec_rule_msg(kind, k)` (locals `jk`, `jj`). -/
theorem rule_msg_call (lc : Locals) (m : Mem) (rr : Bool) (jk jj kind k : Nat)
    (hkind : kind < 16) (hk : k < 16)
    (h0 : lc jk = some (.int IntTy.u32 kind)) (h1 : lc jj = some (.int IntTy.u32 k)) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.call 56 [.var jk, .var jj]) (ruleMsg kind k) := by
  let fl := frameLocals [0, 1] [.int IntTy.u32 kind, .int IntTy.u32 k]
  have f0 : fl 0 = some (.int IntTy.u32 kind) := rfl
  have f1 : fl 1 = some (.int IntTy.u32 k) := rfl
  have hsel : EvE Gen.prog ⟨fl, m, true⟩ ruleSel (.int IntTy.u32 (kind * 16 + k)) := by
    have hmul := EvE.bin (EvE.var (i := 0) f0 (p := Gen.prog) (s := ⟨fl, m, true⟩))
      (EvE.const (.int IntTy.u32 16)) (evalBin_mul_u32 kind 16 (by omega) (by decide) (by omega))
    exact EvE.bin hmul (EvE.var (i := 1) f1)
      (evalBin_add_u32 (kind * 16) k (by omega) (by omega) (by omega))
  have hb := ruleChain_exs ⟨fl, m, true⟩ (kind * 16 + k) (by omega) hsel ruleTable
    (by decide)
  rw [← rule_msg_body] at hb
  exact EvE.call (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) EvArgs.nil))
    (fn := Gen.tg3__spec_rule_msg) rfl rfl hb

/-! ## `tg3__spec_report` -/

theorem and_two_pow_eq_zero (x k : Nat) : (x &&& 2 ^ k = 0) ↔ x / 2 ^ k % 2 ≠ 1 := by
  constructor
  · intro h hb
    have ht : x.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hb]
    have := congrArg (fun y => y.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow, ht, Nat.zero_testBit] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hi]

def accR (mask r : Nat) : Nat → Nat := Report.specReportUpTo mask r

theorem accR_le (mask r : Nat) : ∀ k, accR mask r k ≤ max r 64 := by
  intro k
  induction k with
  | zero => exact Nat.le_max_left _ _
  | succ k ih =>
    simp only [accR, Report.specReportUpTo, Report.specStep] at ih ⊢
    by_cases hc : (mask / 2 ^ k % 2 = 1 ∧ Report.specReportUpTo mask r k < Report.specCap)
    · rw [if_pos hc]; simp [Report.specCap] at hc; omega
    · rw [if_neg hc]; omega

/-- Loop body/step pieces of `tg3__spec_report_loop0`. -/
def srBitTest : Expr :=
  .un .lnot IntTy.i32 (.bin .band (some IntTy.u32) (.var 3)
    (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.var 8)))

def srSinkArgs : List Expr :=
  [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
   (.cast IntTy.u32 (.var 1)), (.cast IntTy.u32 (.const (.int IntTy.i32 33))), (.var 5),
   (.const (.ptr 4096 1124)), (.var 6), (.var 7), (.var 9)]

def srPush : Stmt :=
  .ite (.bin .lt (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 64)))
    (.seq (.set 2 (.bin .add (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 1))))
      (.sink srSinkArgs)) .skip

def srBody : Stmt :=
  .seq (.set 9 (.call 56 [.var 4, .var 8]))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 9)) .brk .skip)
      (.seq (.ite srBitTest .cont .skip) srPush))

def srStep : Stmt :=
  .set 8 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 8))
    (.const (.int IntTy.u32 1))))

def srCond : Expr := .bin .lt (some IntTy.u32) (.var 8) (.const (.int IntTy.u32 16))

theorem spec_report_loop0_eq : Gen.tg3__spec_report_loop0 = .loop (.ite srCond srBody .brk) srStep :=
  rfl

theorem spec_report_body_eq : Gen.tg3__spec_report.body =
    .seq (.ite (.un .lnot IntTy.i32 (.var 3)) (.ret (some (.var 2))) .skip)
      (.seq (.seq (.set 8 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        Gen.tg3__spec_report_loop0) (.ret (some (.var 2)))) := rfl

/-- Caller-side facts the reporting pass needs: a readable `ctx` header
    (the `arena`/`errors` pointers are loaded as sink arguments). -/
structure CtxAt (m : Mem) (cb cq : Nat) : Prop where
  ex : ∃ cblk, m cb = some cblk ∧ cq + 24 ≤ cblk.length
  err : ∀ cblk, m cb = some cblk → ErrAt cblk (cq + 8)

/-- `ctx->errors` is the caller's error stack or null. -/
theorem CtxAt.errE {lc : Locals} {m : Mem} {rr : Bool} {cb cq : Nat} (hc : CtxAt m cb cq) (h0 : lc 0 = some (.ptr cb cq)) :
    ∃ v, EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr (.field (.var 0) 8)) v ∧ errArg v = true := by
  obtain ⟨cblk, hm, _⟩ := hc.ex
  exact (hc.err cblk hm).ev h0 hm

theorem evLoadPtrAny (lc : Locals) (m : Mem) (rr : Bool) (j cb cq off : Nat)
    (hj : lc j = some (.ptr cb cq)) (hc : CtxAt m cb cq) (hoff : off + 8 ≤ 24) :
    ∃ v, EvE Gen.prog ⟨lc, m, rr⟩ (.load .ptr (.field (.var j) off)) v := by
  obtain ⟨cblk, hm, hl⟩ := hc.ex
  have hf : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.var j) off) (.ptr cb (cq + off)) :=
    EvE.field (EvE.var hj) (by simp [ptrAddN, hm]; omega)
  refine ⟨_, EvE.load hf (v := ptrUnpack (decodeLE ((cblk.drop (cq + off)).take 8))) ?_⟩
  have h8 : cq + off + 8 ≤ cblk.length := by omega
  simp [load, readBytes, hm, Ty.size, h8]

/-- Locals the loop never assigns (the parameters other than `reported`). -/
def SRFix (loc lc : Locals) : Prop := ∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → lc j = loc j

theorem SRFix.upd {loc lc : Locals} (h : SRFix loc lc) (i : Nat) (v : Val)
    (hi : i = 2 ∨ i = 8 ∨ i = 9) : SRFix loc (lc.upd i v) := by
  intro j a b c
  have : j ≠ i := by rcases hi with rfl | rfl | rfl <;> assumption
  simp [Locals.upd, this, h j a b c]

theorem spec_report_loop (loc : Locals) (m : Mem) (cb cq sev mask kind : Nat)
    (v5 v6 v7 : Val) (r : Nat) (hr : r < 4294967296)
    (hmask : mask < 4294967296) (hkind : kind < 16)
    (h0 : loc 0 = some (.ptr cb cq)) (hc : CtxAt m cb cq)
    (h1 : loc 1 = some (.int IntTy.i32 sev))
    (h3 : loc 3 = some (.int IntTy.u32 mask)) (h4 : loc 4 = some (.int IntTy.u32 kind))
    (h5 : loc 5 = some v5) (h6 : loc 6 = some v6) (h7 : loc 7 = some v7) :
    ∀ d k (lc : Locals), Report.specRuleCount kind - k = d → k ≤ Report.specRuleCount kind →
      SRFix loc lc → lc 8 = some (.int IntTy.u32 k) →
      lc 2 = some (.int IntTy.u32 (accR mask r k)) →
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ (.loop (.ite srCond srBody .brk) srStep) .normal
        ⟨lc', m, false⟩ ∧ SRFix loc lc' ∧
        lc' 2 = some (.int IntTy.u32 (accR mask r (Report.specRuleCount kind))) := by
  have hrc := specRuleCount_le kind
  intro d
  induction d with
  | zero =>
    intro k lc hd hk hF h8 h2
    have hkeq : k = Report.specRuleCount kind := by omega
    subst hkeq
    have hcond : EvE Gen.prog ⟨lc, m, false⟩ srCond (boolVal true) := by
      have := EvE.bin (EvE.var h8 (p := Gen.prog) (s := ⟨lc, m, false⟩)) (EvE.const _)
        (evalBin_lt_u32 _ 16 (by omega) (by decide))
      simpa [srCond, show Report.specRuleCount kind < 16 by omega] using this
    have hmsg := rule_msg_call lc m false 4 8 kind _ hkind (by omega)
      (by rw [hF 4 (by decide) (by decide) (by decide)]; exact h4) h8
    have hnull := (ruleMsg_null_iff kind hkind _ (by omega)).mpr (Nat.le_refl _)
    rw [hnull] at hmsg
    let lc1 := lc.upd 9 .null
    have hset := ExS.set (i := 9) hmsg
    have hbrk : ExS Gen.prog ⟨lc1, m, false⟩ (.ite (.un .lnot IntTy.i32 (.var 9)) .brk .skip)
        .brk ⟨lc1, m, false⟩ := by
      have hv : EvE Gen.prog ⟨lc1, m, false⟩ (.un .lnot IntTy.i32 (.var 9)) (boolVal true) :=
        EvE.un (EvE.var (i := 9) (v := .null) (by simp [lc1, Locals.upd])) rfl
      exact ExS.ite (bc := true) hv (truthy_boolVal true) ExS.brk
    have hbody : ExS Gen.prog ⟨lc, m, false⟩ srBody .brk ⟨lc1, m, false⟩ :=
      ExS.seq hset (ExS.seq_brk hbrk)
    refine ⟨lc1, ExS.loop_brk (ExS.ite (bc := true) hcond (truthy_boolVal true) hbody),
      hF.upd 9 _ (by simp), ?_⟩
    simp [lc1, Locals.upd, h2]
  | succ d ih =>
    intro k lc hd hk hF h8 h2
    have hklt : k < Report.specRuleCount kind := by omega
    have hk16 : k < 16 := by omega
    have hcond : EvE Gen.prog ⟨lc, m, false⟩ srCond (boolVal true) := by
      have := EvE.bin (EvE.var h8 (p := Gen.prog) (s := ⟨lc, m, false⟩)) (EvE.const _)
        (evalBin_lt_u32 _ 16 (by omega) (by decide))
      simpa [srCond, hk16] using this
    have hmsg := rule_msg_call lc m false 4 8 kind k hkind hk16
      (by rw [hF 4 (by decide) (by decide) (by decide)]; exact h4) h8
    have hnn : ruleMsg kind k ≠ .null := fun h =>
      absurd ((ruleMsg_null_iff kind hkind k hk16).mp h) (by omega)
    obtain ⟨o, ho⟩ : ∃ o, ruleMsg kind k = .ptr 4096 o := by
      rcases ruleMsg_cases kind k with h | h
      · exact absurd h hnn
      · exact h
    rw [ho] at hmsg
    let lc1 := lc.upd 9 (.ptr 4096 o)
    have hF1 : SRFix loc lc1 := hF.upd 9 _ (by simp)
    have h81 : lc1 8 = some (.int IntTy.u32 k) := by simp [lc1, Locals.upd, h8]
    have h21 : lc1 2 = some (.int IntTy.u32 (accR mask r k)) := by
      simp [lc1, Locals.upd, h2]
    have hset := ExS.set (i := 9) hmsg
    have hskip : ExS Gen.prog ⟨lc1, m, false⟩ (.ite (.un .lnot IntTy.i32 (.var 9)) .brk .skip)
        .normal ⟨lc1, m, false⟩ := by
      have hv : EvE Gen.prog ⟨lc1, m, false⟩ (.un .lnot IntTy.i32 (.var 9)) (boolVal false) :=
        EvE.un (EvE.var (i := 9) (v := .ptr 4096 o) (by simp [lc1, Locals.upd])) rfl
      exact ExS.ite (bc := false) hv (truthy_boolVal false) ExS.skip
    -- bit test
    let bit : Bool := decide (mask / 2 ^ k % 2 = 1)
    have hbitv : EvE Gen.prog ⟨lc1, m, false⟩ srBitTest (boolVal (!bit)) := by
      have h3' : lc1 3 = some (.int IntTy.u32 mask) := by
        simp [lc1, Locals.upd]; rw [hF 3 (by decide) (by decide) (by decide)]; exact h3
      have hshl : EvE Gen.prog ⟨lc1, m, false⟩
          (.bin .shl (some IntTy.u32) (.const (.int IntTy.u32 1)) (.var 8))
          (.int IntTy.u32 (2 ^ k)) := by
        refine EvE.bin (EvE.const _) (EvE.var h81) ?_
        have hp : 2 ^ k < 4294967296 :=
          Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hk16) (by decide)
        have : (k : Int) < 32 := by omega
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, GlTF.C.guard, IntTy.toInt, IntTy.u32,
          IntTy.modulus, this, Nat.mod_eq_of_lt hp]
      have hand := EvE.bin (EvE.var (i := 3) h3') hshl (evalBin_band_u32 mask (2 ^ k))
      refine EvE.un hand ?_
      have := and_two_pow_eq_zero mask k
      by_cases hb : mask / 2 ^ k % 2 = 1
      · have hne : mask &&& 2 ^ k ≠ 0 := fun h => (this.mp h) hb
        simp [evalUn, truthy, bit, hb, hne, boolVal]
      · have heq : mask &&& 2 ^ k = 0 := this.mpr hb
        simp [evalUn, truthy, bit, hb, heq, boolVal]
    have hacc : accR mask r k < 4294967296 := by have := accR_le mask r k; omega
    -- after the body (normal or continue), locals 2 holds accR (k+1)
    have hafter : ∃ lc2, (ExS Gen.prog ⟨lc, m, false⟩ srBody .normal ⟨lc2, m, false⟩ ∨
        ExS Gen.prog ⟨lc, m, false⟩ srBody .cont ⟨lc2, m, false⟩) ∧ SRFix loc lc2 ∧
        lc2 8 = some (.int IntTy.u32 k) ∧
        lc2 2 = some (.int IntTy.u32 (accR mask r (k + 1))) := by
      by_cases hb : bit = true
      · have hbitS : ExS Gen.prog ⟨lc1, m, false⟩ (.ite srBitTest .cont .skip) .normal
            ⟨lc1, m, false⟩ := ExS.ite (bc := false) hbitv (by simp [hb, truthy_boolVal]) ExS.skip
        have hbt : mask / 2 ^ k % 2 = 1 := by simpa [bit] using hb
        have hlt := EvE.bin (EvE.var (i := 2) h21 (p := Gen.prog) (s := ⟨lc1, m, false⟩)) (EvE.const _)
          (evalBin_lt_u32 _ 64 hacc (by decide))
        by_cases hcap : accR mask r k < 64
        · let lc2 := lc1.upd 2 (.int IntTy.u32 (accR mask r k + 1))
          have hadd := EvE.bin (EvE.var (i := 2) h21 (p := Gen.prog) (s := ⟨lc1, m, false⟩))
            (EvE.const (.int IntTy.u32 1)) (evalBin_add_u32 _ 1 hacc (by decide) (by omega))
          have hs2 := ExS.set (i := 2) hadd
          -- sink arguments
          have hF2 : SRFix loc lc2 := hF1.upd 2 _ (by simp)
          have g (j : Nat) (a : j ≠ 2) (b : j ≠ 8) (c : j ≠ 9) : lc2 j = loc j := hF2 j a b c
          obtain ⟨va, ha, hae⟩ := hc.errE (rr := false) (lc := lc2)
            ((g 0 (by decide) (by decide) (by decide)).trans h0)
          obtain ⟨vb, hb'⟩ := evLoadPtrAny lc2 m false 0 cb cq 0
            ((g 0 (by decide) (by decide) (by decide)).trans h0) hc (by decide)
          have hsev : EvE Gen.prog ⟨lc2, m, false⟩ (.cast IntTy.u32 (.var 1))
              (.int IntTy.u32 (IntTy.u32.wrap (IntTy.i32.toInt sev))) :=
            EvE.cast (EvE.var (i := 1) ((g 1 (by decide) (by decide) (by decide)).trans h1))
              rfl
          have hcode : EvE Gen.prog ⟨lc2, m, false⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 33)))
              (.int IntTy.u32 33) :=
            EvE.cast (EvE.const _) (by simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt,
              IntTy.wrap, IntTy.modulus])
          have hargs : EvArgs Gen.prog ⟨lc2, m, false⟩ srSinkArgs
              [va, vb, _, _, v5, .ptr 4096 1124, v6, v7, .ptr 4096 o] :=
            EvArgs.cons ha (EvArgs.cons hb' (EvArgs.cons hsev (EvArgs.cons hcode
              (EvArgs.cons (EvE.var (i := 5) ((g 5 (by decide) (by decide) (by decide)).trans h5))
              (EvArgs.cons (EvE.const _)
              (EvArgs.cons (EvE.var (i := 6) ((g 6 (by decide) (by decide) (by decide)).trans h6))
              (EvArgs.cons (EvE.var (i := 7) ((g 7 (by decide) (by decide) (by decide)).trans h7))
              (EvArgs.cons (EvE.var (i := 9) (v := .ptr 4096 o) (by simp [lc2, lc1, Locals.upd])) EvArgs.nil))))))))
          have hpush : ExS Gen.prog ⟨lc1, m, false⟩ srPush .normal ⟨lc2, m, false⟩ :=
            ExS.ite (bc := true) hlt (by simp [hcap, truthy_boolVal])
              (ExS.seq hs2 (ExS.sink hargs rfl (hargs.sinkOk ⟨rfl, rfl⟩ ha hae)))
          refine ⟨lc2, Or.inl (ExS.seq hset (ExS.seq hskip (ExS.seq hbitS hpush))), hF2,
            by simp [lc2, Locals.upd, h81], ?_⟩
          have e : accR mask r (k + 1) = accR mask r k + 1 := by
            show Report.specStep mask k (accR mask r k) = _
            unfold Report.specStep
            rw [if_pos ⟨hbt, by simpa [Report.specCap] using hcap⟩]
          simp [lc2, Locals.upd, e]
        · have hpush : ExS Gen.prog ⟨lc1, m, false⟩ srPush .normal ⟨lc1, m, false⟩ :=
            ExS.ite (bc := false) hlt (by simp [hcap, truthy_boolVal]) ExS.skip
          refine ⟨lc1, Or.inl (ExS.seq hset (ExS.seq hskip (ExS.seq hbitS hpush))), hF1, h81, ?_⟩
          have e : accR mask r (k + 1) = accR mask r k := by
            show Report.specStep mask k (accR mask r k) = _
            unfold Report.specStep
            rw [if_neg (fun h => hcap (by simpa [Report.specCap] using h.2))]
          rw [h21, e]
      · have hbf : bit = false := by simpa using hb
        have hbitS : ExS Gen.prog ⟨lc1, m, false⟩ (.ite srBitTest .cont .skip) .cont
            ⟨lc1, m, false⟩ := ExS.ite (bc := true) hbitv (by simp [hbf, truthy_boolVal]) ExS.cont
        have hbt : ¬ mask / 2 ^ k % 2 = 1 := by simpa [bit] using hbf
        refine ⟨lc1, Or.inr (ExS.seq hset (ExS.seq hskip (ExS.seq_cont hbitS))), hF1, h81, ?_⟩
        have e : accR mask r (k + 1) = accR mask r k := by
          show Report.specStep mask k (accR mask r k) = _
          unfold Report.specStep
          rw [if_neg (fun h => hbt h.1)]
        rw [h21, e]
    obtain ⟨lc2, hB, hF2, h82, h22⟩ := hafter
    -- step
    have hstep : ExS Gen.prog ⟨lc2, m, false⟩ srStep .normal
        ⟨lc2.upd 8 (.int IntTy.u32 (k + 1)), m, false⟩ := by
      have hc1 : EvE Gen.prog ⟨lc2, m, false⟩ (.cast IntTy.u32 (.var 8)) (.int IntTy.u32 k) :=
        EvE.cast (EvE.var h82) (evalCast_u32_u32_of_lt k (by omega))
      have hadd := EvE.bin hc1 (EvE.const (.int IntTy.u32 1))
        (evalBin_add_u32 k 1 (by omega) (by decide) (by omega))
      exact ExS.set (EvE.cast hadd (evalCast_u32_u32_of_lt (k + 1) (by omega)))
    obtain ⟨lc', hrec, hF', h2'⟩ := ih (k + 1) (lc2.upd 8 (.int IntTy.u32 (k + 1)))
      (by omega) (by omega) (hF2.upd 8 _ (by simp)) (by simp [Locals.upd])
      (by simp [Locals.upd, h22])
    refine ⟨lc', ?_, hF', h2'⟩
    rcases hB with hB | hB
    · exact ExS.loop_next (ExS.ite (bc := true) hcond (truthy_boolVal true) hB) (Or.inl rfl)
        hstep hrec
    · exact ExS.loop_next (ExS.ite (bc := true) hcond (truthy_boolVal true) hB) (Or.inr rfl)
        hstep hrec

theorem specReport_le (r mask kind : Nat) : Report.specReport r mask kind ≤ max r 64 := by
  unfold Report.specReport
  split
  · exact Nat.le_max_left _ _
  · exact accR_le mask r _

theorem spec_report_body (loc : Locals) (m : Mem) (cb cq sev r mask kind : Nat)
    (v5 v6 v7 : Val) (hr : r < 4294967296) (hmask : mask < 4294967296) (hkind : kind < 16)
    (h0 : loc 0 = some (.ptr cb cq)) (hc : CtxAt m cb cq)
    (h1 : loc 1 = some (.int IntTy.i32 sev)) (h2 : loc 2 = some (.int IntTy.u32 r))
    (h3 : loc 3 = some (.int IntTy.u32 mask)) (h4 : loc 4 = some (.int IntTy.u32 kind))
    (h5 : loc 5 = some v5) (h6 : loc 6 = some v6) (h7 : loc 7 = some v7) :
    ∃ lc', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__spec_report.body
      (.ret (some (.int IntTy.u32 (Report.specReport r mask kind)))) ⟨lc', m, false⟩ := by
  rw [spec_report_body_eq]
  by_cases hm0 : mask = 0
  · subst hm0
    have hv : EvE Gen.prog ⟨loc, m, false⟩ (.un .lnot IntTy.i32 (.var 3)) (boolVal true) :=
      EvE.un (EvE.var (i := 3) h3) rfl
    refine ⟨loc, ExS.seq_ret (ExS.ite (bc := true) hv (truthy_boolVal true) ?_)⟩
    simpa [Report.specReport] using ExS.ret (EvE.var (i := 2) h2) (p := Gen.prog) (s := ⟨loc, m, false⟩)
  · have hv : EvE Gen.prog ⟨loc, m, false⟩ (.un .lnot IntTy.i32 (.var 3)) (boolVal false) :=
      EvE.un (EvE.var (i := 3) h3) (by simp [evalUn, truthy, hm0, boolVal])
    have hpre : ExS Gen.prog ⟨loc, m, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 3)) (.ret (some (.var 2))) .skip) .normal
        ⟨loc, m, false⟩ := ExS.ite (bc := false) hv (truthy_boolVal false) ExS.skip
    let lc1 := loc.upd 8 (.int IntTy.u32 0)
    have hz : ExS Gen.prog ⟨loc, m, false⟩ (.set 8 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        .normal ⟨lc1, m, false⟩ := ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
    have hF1 : SRFix loc lc1 := by
      intro j a b c; simp [lc1, Locals.upd, b]
    obtain ⟨lc', hL, hF', h2'⟩ := spec_report_loop loc m cb cq sev mask kind v5 v6 v7 r hr hmask
      hkind h0 hc h1 h3 h4 h5 h6 h7 _ 0 lc1 rfl (Nat.zero_le _) hF1
      (by simp [lc1, Locals.upd]) (by simp [lc1, Locals.upd, h2]; rfl)
    rw [← spec_report_loop0_eq] at hL
    have hret : ExS Gen.prog ⟨lc', m, false⟩ (.ret (some (.var 2)))
        (.ret (some (.int IntTy.u32 (Report.specReport r mask kind)))) ⟨lc', m, false⟩ := by
      have := ExS.ret (EvE.var (i := 2) h2') (p := Gen.prog) (s := ⟨lc', m, false⟩)
      simpa [Report.specReport, hm0, accR] using this
    exact ⟨lc', ExS.seq hpre (ExS.seq (ExS.seq hz hL) hret)⟩

/-- Statement-level call `dst = tg3__spec_report(...)`. -/
theorem spec_report_call (lc : Locals) (m : Mem) (dst : Nat) (args : List Expr)
    (cb cq sev r mask kind : Nat) (v5 v6 v7 : Val)
    (hr : r < 4294967296) (hmask : mask < 4294967296) (hkind : kind < 16)
    (hc : CtxAt m cb cq)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr cb cq, .int IntTy.i32 sev, .int IntTy.u32 r, .int IntTy.u32 mask,
       .int IntTy.u32 kind, v5, v6, v7]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some dst) 57 args) .normal
      ⟨lc.upd dst (.int IntTy.u32 (Report.specReport r mask kind)), m, false⟩ := by
  obtain ⟨lc', hb⟩ := spec_report_body
    (frameLocals [0, 1, 2, 3, 4, 5, 6, 7] [.ptr cb cq, .int IntTy.i32 sev, .int IntTy.u32 r,
      .int IntTy.u32 mask, .int IntTy.u32 kind, v5, v6, v7]) m cb cq sev r mask kind v5 v6 v7
    hr hmask hkind rfl hc rfl rfl rfl rfl rfl rfl rfl
  exact ExS.call_dst (fn := Gen.tg3__spec_report) hargs rfl rfl hb

/-! ## Moving an expression-level call between caller frames -/

theorem EvE.call1_congr {s s' : State} {f : Nat} {e e' : Expr} {v : Val}
    (h : EvE Gen.prog s (.call f [e]) v)
    (he : ∀ n, evalExpr Gen.prog n s e = evalExpr Gen.prog n s' e')
    (hmem : s.mem = s'.mem) : EvE Gen.prog s' (.call f [e']) v := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun n hn => ?_⟩
  have := hK n hn
  have eq : evalExpr Gen.prog n s' (.call f [e']) = evalExpr Gen.prog n s (.call f [e]) := by
    rcases n with _ | _ | n
    · rfl
    · rfl
    · simp only [evalExpr, evalArgs]
      rw [he n, hmem]
      rcases n with _ | n <;> rfl
  rw [eq]; exact this

def elemArg (a b po sz : Nat) : Expr := .index (.load .ptr (.field (.var a) po)) (.var b) sz

theorem elemArg_congr (s s' : State) (a b a' b' po sz : Nat)
    (hmem : s.mem = s'.mem) (ha : s.locals a = s'.locals a') (hb : s.locals b = s'.locals b') :
    ∀ n, evalExpr Gen.prog n s (elemArg a b po sz) = evalExpr Gen.prog n s' (elemArg a' b' po sz) := by
  intro n
  rcases n with _ | _ | _ | _ | n
  all_goals simp only [elemArg, evalExpr, ha, hb, hmem]

theorem var_congr (s s' : State) (a a' : Nat) (ha : s.locals a = s'.locals a') :
    ∀ n, evalExpr Gen.prog n s (.var a) = evalExpr Gen.prog n s' (.var a') := by
  intro n
  rcases n with _ | n
  all_goals simp only [evalExpr, ha]

/-! ## `tg3__validate_spec` -/

def vsLoopStmt (co po sz f kind l1 l2 : Nat) : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u32) (.var 2) (.load (.int IntTy.u32) (.field (.var 1) co)))
      (.call (some 3) 57 [.var 0, .var 4, .var 3, .call f [elemArg 1 2 po sz],
        .const (.int IntTy.u32 kind), .const (.ptr 4096 l1), .const (.ptr 4096 l2), .var 2])
      .brk)
    (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
      (.const (.int IntTy.u32 1)))))

/-- Loop state: `ctx`, model and severity fixed; counter in local 3. -/
structure VSInv (cb cq mp mq sev : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr cb cq)
  h1 : lc 1 = some (.ptr mp mq)
  h4 : lc 4 = some (.int IntTy.i32 sev)
  cnt : ∃ r, r < 4294967296 ∧ lc 3 = some (.int IntTy.u32 r)

theorem vsLoop_exs (m : Mem) (cb cq mp mq sev : Nat) (mblk : Block) (hm : m mp = some mblk)
    (hc : CtxAt m cb cq) (co po sz f kind l1 l2 : Nat) (hkind : kind < 16)
    {α : Type} (vals : List α) (mk : α → UInt32)
    (hA : MaskArr m mp mq mblk co po sz f vals mk) :
    ∀ d i (lc : Locals), vals.length - i = d → i ≤ vals.length → VSInv cb cq mp mq sev lc →
      lc 2 = some (.int IntTy.u32 i) →
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ (vsLoopStmt co po sz f kind l1 l2) .normal
        ⟨lc', m, false⟩ ∧ VSInv cb cq mp mq sev lc' := by
  have hlen := hA.len
  intro d
  induction d with
  | zero =>
    intro i lc hd hi hI h2
    have hcount := evFieldU32 lc m false 1 mp mq mblk hI.h1 hm co vals.length hA.bound hlen
      hA.count
    have hcond := EvE.bin (EvE.var (i := 2) h2 (p := Gen.prog) (s := ⟨lc, m, false⟩)) hcount
      (evalBin_lt_u32 i vals.length (by omega) hlen)
    have hfalse : decide (i < vals.length) = false := by simp; omega
    rw [hfalse] at hcond
    exact ⟨lc, ExS.loop_brk (ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk), hI⟩
  | succ d ih =>
    intro i lc hd hi hI h2
    have hilt : i < vals.length := by omega
    have hcount := evFieldU32 lc m false 1 mp mq mblk hI.h1 hm co vals.length hA.bound hlen
      hA.count
    have hcond := EvE.bin (EvE.var (i := 2) h2 (p := Gen.prog) (s := ⟨lc, m, false⟩)) hcount
      (evalBin_lt_u32 i vals.length (by omega) hlen)
    have htrue : decide (i < vals.length) = true := by simp; omega
    rw [htrue] at hcond
    obtain ⟨r, hr, h3⟩ := hI.cnt
    -- mask value, moved from the canonical (0 = model, 1 = index) frame
    let lc0 : Locals := fun j => if j = 0 then some (.ptr mp mq)
      else if j = 1 then some (.int IntTy.u32 i) else none
    have hmk0 := hA.calls i hilt lc0 false (by simp [lc0]) (by simp [lc0])
    have hmk : EvE Gen.prog ⟨lc, m, false⟩ (.call f [elemArg 1 2 po sz])
        (.int IntTy.u32 (mk vals[i]).toNat) :=
      EvE.call1_congr hmk0 (elemArg_congr _ _ 0 1 1 2 po sz rfl
        (by simp [lc0, hI.h1]) (by simp [lc0, h2])) rfl
    have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
        [.var 0, .var 4, .var 3, .call f [elemArg 1 2 po sz],
          .const (.int IntTy.u32 kind), .const (.ptr 4096 l1), .const (.ptr 4096 l2), .var 2]
        [.ptr cb cq, .int IntTy.i32 sev, .int IntTy.u32 r, .int IntTy.u32 (mk vals[i]).toNat,
          .int IntTy.u32 kind, .ptr 4096 l1, .ptr 4096 l2, .int IntTy.u32 i] :=
      EvArgs.cons (EvE.var hI.h0) (EvArgs.cons (EvE.var hI.h4) (EvArgs.cons (EvE.var h3)
        (EvArgs.cons hmk (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
        (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var h2) EvArgs.nil)))))))
    have hcall := spec_report_call lc m 3 _ cb cq sev r (mk vals[i]).toNat kind
      (.ptr 4096 l1) (.ptr 4096 l2) (.int IntTy.u32 i) hr (UInt32.toNat_lt _) hkind hc hargs
    let r' := Report.specReport r (mk vals[i]).toNat kind
    let lc1 := lc.upd 3 (.int IntTy.u32 r')
    have hr' : r' < 4294967296 := by have := specReport_le r (mk vals[i]).toNat kind; omega
    have h21 : lc1 2 = some (.int IntTy.u32 i) := by simp [lc1, Locals.upd, h2]
    have hstep : ExS Gen.prog ⟨lc1, m, false⟩
        (.set 2 (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 2))
          (.const (.int IntTy.u32 1))))) .normal
        ⟨lc1.upd 2 (.int IntTy.u32 (i + 1)), m, false⟩ := by
      have hc1 : EvE Gen.prog ⟨lc1, m, false⟩ (.cast IntTy.u32 (.var 2)) (.int IntTy.u32 i) :=
        EvE.cast (EvE.var h21) (evalCast_u32_u32_of_lt i (by omega))
      have hadd := EvE.bin hc1 (EvE.const (.int IntTy.u32 1))
        (evalBin_add_u32 i 1 (by omega) (by decide) (by omega))
      exact ExS.set (EvE.cast hadd (evalCast_u32_u32_of_lt (i + 1) (by omega)))
    have hI2 : VSInv cb cq mp mq sev (lc1.upd 2 (.int IntTy.u32 (i + 1))) :=
      { h0 := by simp [lc1, Locals.upd, hI.h0]
        h1 := by simp [lc1, Locals.upd, hI.h1]
        h4 := by simp [lc1, Locals.upd, hI.h4]
        cnt := ⟨r', hr', by simp [lc1, Locals.upd]⟩ }
    obtain ⟨lc', hrec, hI'⟩ := ih (i + 1) _ (by omega) (by omega) hI2 (by simp [Locals.upd])
    exact ⟨lc', ExS.loop_next (ExS.ite (bc := true) hcond (truthy_boolVal true) hcall)
      (Or.inl rfl) hstep hrec, hI'⟩

theorem vs_loop0_eq : Gen.tg3__validate_spec_loop0 = vsLoopStmt 48 40 128 28 1 1143 1152 := rfl
theorem vs_loop1_eq : Gen.tg3__validate_spec_loop1 = vsLoopStmt 64 56 128 29 2 1160 1173 := rfl
theorem vs_loop2_eq : Gen.tg3__validate_spec_loop2 = vsLoopStmt 16 8 416 30 3 1185 1196 := rfl
theorem vs_loop3_eq : Gen.tg3__validate_spec_loop3 = vsLoopStmt 96 88 120 31 4 1206 1214 := rfl
theorem vs_loop4_eq : Gen.tg3__validate_spec_loop4 = vsLoopStmt 80 72 696 32 5 1221 1232 := rfl
theorem vs_loop5_eq : Gen.tg3__validate_spec_loop5 = vsLoopStmt 192 184 312 33 6 1242 1251 := rfl
theorem vs_loop6_eq : Gen.tg3__validate_spec_loop6 = vsLoopStmt 176 168 104 34 7 1259 1269 := rfl
theorem vs_loop7_eq : Gen.tg3__validate_spec_loop7 = vsLoopStmt 160 152 112 35 8 1278 1285 := rfl
theorem vs_loop8_eq : Gen.tg3__validate_spec_loop8 = vsLoopStmt 224 216 232 36 9 1291 1330 := rfl
theorem vs_loop9_eq : Gen.tg3__validate_spec_loop9 = vsLoopStmt 32 24 120 37 10 1337 1349 := rfl

def vsSevExpr : Expr :=
  .cond (.bin .eq (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 4)))
      (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
    (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))

theorem validate_spec_body_eq : Gen.tg3__validate_spec.body =
    .seq (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
    (.seq (.set 4 vsSevExpr)
    (.seq (.call (some 3) 57 [.var 0, .var 4, .var 3, .call 38 [.var 1],
      .const (.int IntTy.u32 0), .const (.ptr 4096 1135), .const (.ptr 4096 1137),
      .const (.int IntTy.u32 0)])
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop0)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop1)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop2)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop3)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop4)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop5)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop6)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop7)
      (.seq (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop8)
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) Gen.tg3__validate_spec_loop9)))))))))))) := rfl

theorem evSev (lc : Locals) (m : Mem) (cb cq : Nat) (h0 : lc 0 = some (.ptr cb cq))
    (hc : CtxAt m cb cq) : ∃ sev, EvE Gen.prog ⟨lc, m, false⟩ vsSevExpr (.int IntTy.i32 sev) := by
  obtain ⟨cblk, hm, hl⟩ := hc.ex
  have hf1 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 16) (.ptr cb (cq + 16)) :=
    EvE.field (EvE.var h0) (by simp [ptrAddN, hm]; omega)
  have hf2 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var 0) 16) 4) (.ptr cb (cq + 16 + 4)) :=
    EvE.field hf1 (by simp [ptrAddN, hm]; omega)
  let x := decodeLE ((cblk.drop (cq + 16 + 4)).take 4)
  have hld : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 4))
      (.int IntTy.u32 x) := by
    refine EvE.load hf2 ?_
    have h4 : cq + 16 + 4 + 4 ≤ cblk.length := by omega
    simp [load, readBytes, hm, Ty.size, IntTy.bytes, IntTy.u32, h4, x]
  have hcx : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.load (.int IntTy.u32)
      (.field (.field (.var 0) 16) 4))) (.int IntTy.u32 (x % 4294967296)) :=
    EvE.cast hld (by simp [evalCast, IntTy.u32, IntTy.modulus])
  have hc1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.const (.int IntTy.i32 1)))
      (.int IntTy.u32 1) :=
    EvE.cast (EvE.const _) (by simp [evalCast, IntTy.i32, IntTy.u32, IntTy.toInt, IntTy.wrap,
      IntTy.modulus])
  have heq := EvE.bin hcx hc1 (evalBin_eq_u32 _ 1 (Nat.mod_lt _ (by decide)) (by decide))
  by_cases hb : x % 4294967296 = 1
  · exact ⟨2, EvE.cond (bc := true) heq (by simp [hb, truthy_boolVal]) (EvE.const _)⟩
  · exact ⟨1, EvE.cond (bc := false) heq (by simp [hb, truthy_boolVal]) (EvE.const _)⟩

theorem vs_chain (m : Mem) (cb cq mp mq sev : Nat) (mblk : Block) (hm : m mp = some mblk)
    (hc : CtxAt m cb cq) (co po sz f kind l1 l2 : Nat) (hkind : kind < 16)
    {α : Type} (vals : List α) (mk : α → UInt32)
    (hA : MaskArr m mp mq mblk co po sz f vals mk) (lc : Locals)
    (hI : VSInv cb cq mp mq sev lc) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) (vsLoopStmt co po sz f kind l1 l2))
      .normal ⟨lc', m, false⟩ ∧ VSInv cb cq mp mq sev lc' := by
  have hz : ExS Gen.prog ⟨lc, m, false⟩ (.set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨lc.upd 2 (.int IntTy.u32 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  have hI0 : VSInv cb cq mp mq sev (lc.upd 2 (.int IntTy.u32 0)) :=
    { h0 := by simp [Locals.upd, hI.h0], h1 := by simp [Locals.upd, hI.h1]
      h4 := by simp [Locals.upd, hI.h4]
      cnt := by obtain ⟨r, hr, h3⟩ := hI.cnt; exact ⟨r, hr, by simp [Locals.upd, h3]⟩ }
  obtain ⟨lc', hL, hI'⟩ := vsLoop_exs m cb cq mp mq sev mblk hm hc co po sz f kind l1 l2 hkind
    vals mk hA _ 0 _ rfl (Nat.zero_le _) hI0 (by simp [Locals.upd])
  exact ⟨lc', ExS.seq hz hL, hI'⟩

/-- **`tg3__validate_spec` is safe**: for a model with the spec layout and a
    readable parse context, the reporting pass terminates without UB, and
    leaves memory unchanged (its diagnostics go to the sink). -/
theorem validate_spec_correct (loc : Locals) (m : Mem) (cb cq mp mq : Nat) (mblk : Block)
    (mo : Model) (h0 : loc 0 = some (.ptr cb cq)) (h1 : loc 1 = some (.ptr mp mq))
    (hc : CtxAt m cb cq) (hL : SpecModelLayout m mp mq mblk mo) :
    ∃ lc', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__validate_spec.body .normal ⟨lc', m, false⟩ := by
  have hBuf : MaskArr m mp mq mblk 48 40 128 28 mo.buffers Validate.bufferMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hbufcount, len := hL.hbuflen,
      calls := buffer_mask_calls m mp mq hL.bufbase mblk hL.bufblk mo.buffers hL.hm
        (by have := hL.hmb; omega) hL.hbufptr hL.hbufbase hL.hbufarr }
  have hBV : MaskArr m mp mq mblk 64 56 128 29 mo.bufferViews Validate.bufferViewMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hbvcount, len := hL.hbvlen,
      calls := buffer_view_mask_calls m mp mq hL.bvbase mblk hL.bvblk mo.bufferViews hL.hm
        (by have := hL.hmb; omega) hL.hbvptr hL.hbvbase hL.hbvarr }
  have hAcc : MaskArr m mp mq mblk 16 8 416 30 mo.accessors Validate.accessorMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hacccount, len := hL.hacclen,
      calls := accessor_mask_calls m mp mq hL.accbase mblk hL.accblk mo.accessors hL.hm
        (by have := hL.hmb; omega) hL.haccptr hL.haccbase hL.haccarr }
  have hMesh : MaskArr m mp mq mblk 96 88 120 31 mo.meshes Validate.meshMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hmeshcount, len := hL.hmeshlen,
      calls := mesh_mask_calls m mp mq hL.meshbase mblk hL.meshblk mo.meshes hL.pbase hL.pblk
        hL.hm (by have := hL.hmb; omega) hL.hmeshptr hL.hmeshbase hL.hmeshes }
  have hMat : MaskArr m mp mq mblk 80 72 696 32 mo.materials Validate.materialMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hmatcount, len := hL.hmatlen,
      calls := material_mask_calls m mp mq hL.matbase mblk hL.matblk mo.materials hL.hm
        (by have := hL.hmb; omega) hL.hmatptr hL.hmatbase hL.hmats hL.hlit }
  have hCam : MaskArr m mp mq mblk 192 184 312 33 mo.cameras Validate.cameraMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hcamcount, len := hL.hcamlen,
      calls := camera_mask_calls m mp mq hL.cambase mblk hL.camblk mo.cameras hL.hm
        (by have := hL.hmb; omega) hL.hcamptr hL.hcambase hL.hcams hL.hlit }
  have hSmp : MaskArr m mp mq mblk 176 168 104 34 mo.samplers Validate.samplerMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hsmpcount, len := hL.hsmplen,
      calls := sampler_mask_calls m mp mq hL.smpbase mblk hL.smpblk mo.samplers hL.hm
        (by have := hL.hmb; omega) hL.hsmpptr hL.hsmpbase hL.hsamps }
  have hSkin : MaskArr m mp mq mblk 160 152 112 35 mo.skins Validate.skinMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hskcount, len := hL.hsklen,
      calls := skin_mask_calls m mp mq hL.skbase mblk hL.skblk mo.skins hL.hm
        (by have := hL.hmb; omega) hL.hskptr hL.hskbase hL.hskins }
  have hLight : MaskArr m mp mq mblk 224 216 232 36 mo.lights Validate.lightMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hlgtcount, len := hL.hlgtlen,
      calls := light_mask_calls m mp mq hL.lgtbase mblk hL.lgtblk mo.lights hL.hm
        (by have := hL.hmb; omega) hL.hlgtptr hL.hlgtbase hL.hlgts hL.hlit }
  have hAnim : MaskArr m mp mq mblk 32 24 120 37 mo.animations Validate.animationMask :=
    { bound := by have := hL.hmb; omega
      count := hL.hancount, len := hL.hanlen,
      calls := animation_mask_calls m mp mq hL.anbase mblk hL.anblk mo.animations
        hL.cbase hL.cblk hL.sbase hL.sblk hL.hm (by have := hL.hmb; omega)
        hL.hanptr hL.hanbase hL.hanims hL.hlit }
  have hA0 := hBuf
  have hA1 := hBV
  have hA2 := hAcc
  have hA3 := hMesh
  have hA4 := hMat
  have hA5 := hCam
  have hA6 := hSmp
  have hA7 := hSkin
  have hA8 := hLight
  have hA9 := hAnim
  rw [validate_spec_body_eq]
  -- prefix: counter, severity, model-mask report
  let lc1 := loc.upd 3 (.int IntTy.u32 0)
  have hz : ExS Gen.prog ⟨loc, m, false⟩ (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨lc1, m, false⟩ := ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  obtain ⟨sev, hsev⟩ := evSev lc1 m cb cq (by simp [lc1, Locals.upd, h0]) hc
  let lc2 := lc1.upd 4 (.int IntTy.i32 sev)
  have hs4 : ExS Gen.prog ⟨lc1, m, false⟩ (.set 4 vsSevExpr) .normal ⟨lc2, m, false⟩ :=
    ExS.set hsev
  have h20 : lc2 0 = some (.ptr cb cq) := by simp [lc2, lc1, Locals.upd, h0]
  have h21 : lc2 1 = some (.ptr mp mq) := by simp [lc2, lc1, Locals.upd, h1]
  have hmm0 := model_mask_call (fun j => if j = 0 then some (.ptr mp mq) else none) m false
    mp mq mblk hL.reqblk hL.usedblk mo hL.reqb hL.usedb (by simp) hL.hmodel
  have hmm : EvE Gen.prog ⟨lc2, m, false⟩ (.call 38 [.var 1])
      (.int IntTy.u32 (Validate.modelMask mo).toNat) :=
    EvE.call1_congr hmm0 (var_congr _ _ 0 1 (by simp [h21])) rfl
  have hargs : EvArgs Gen.prog ⟨lc2, m, false⟩
      [.var 0, .var 4, .var 3, .call 38 [.var 1], .const (.int IntTy.u32 0),
        .const (.ptr 4096 1135), .const (.ptr 4096 1137), .const (.int IntTy.u32 0)]
      [.ptr cb cq, .int IntTy.i32 sev, .int IntTy.u32 0,
        .int IntTy.u32 (Validate.modelMask mo).toNat, .int IntTy.u32 0, .ptr 4096 1135,
        .ptr 4096 1137, .int IntTy.u32 0] :=
    EvArgs.cons (EvE.var h20) (EvArgs.cons (EvE.var (i := 4) (by simp [lc2, Locals.upd]))
      (EvArgs.cons (EvE.var (i := 3) (by simp [lc2, lc1, Locals.upd]))
      (EvArgs.cons hmm (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)))))))
  have hcall := spec_report_call lc2 m 3 _ cb cq sev 0 (Validate.modelMask mo).toNat 0
    (.ptr 4096 1135) (.ptr 4096 1137) (.int IntTy.u32 0) (by decide) (UInt32.toNat_lt _)
    (by decide) hc hargs
  let lc3 := lc2.upd 3 (.int IntTy.u32 (Report.specReport 0 (Validate.modelMask mo).toNat 0))
  have hI3 : VSInv cb cq mp mq sev lc3 :=
    { h0 := by simp [lc3, Locals.upd, h20], h1 := by simp [lc3, Locals.upd, h21]
      h4 := by simp [lc3, lc2, Locals.upd]
      cnt := ⟨Report.specReport 0 (Validate.modelMask mo).toNat 0, by have := specReport_le 0 (Validate.modelMask mo).toNat 0; omega,
        by simp [lc3, Locals.upd]⟩ }
  have hm := hL.hm
  have R0 := vs_chain m cb cq mp mq sev mblk hm hc 48 40 128 28 1 1143 1152 (by decide) _ _ hA0
  have R1 := vs_chain m cb cq mp mq sev mblk hm hc 64 56 128 29 2 1160 1173 (by decide) _ _ hA1
  have R2 := vs_chain m cb cq mp mq sev mblk hm hc 16 8 416 30 3 1185 1196 (by decide) _ _ hA2
  have R3 := vs_chain m cb cq mp mq sev mblk hm hc 96 88 120 31 4 1206 1214 (by decide) _ _ hA3
  have R4 := vs_chain m cb cq mp mq sev mblk hm hc 80 72 696 32 5 1221 1232 (by decide) _ _ hA4
  have R5 := vs_chain m cb cq mp mq sev mblk hm hc 192 184 312 33 6 1242 1251 (by decide) _ _ hA5
  have R6 := vs_chain m cb cq mp mq sev mblk hm hc 176 168 104 34 7 1259 1269 (by decide) _ _ hA6
  have R7 := vs_chain m cb cq mp mq sev mblk hm hc 160 152 112 35 8 1278 1285 (by decide) _ _ hA7
  have R8 := vs_chain m cb cq mp mq sev mblk hm hc 224 216 232 36 9 1291 1330 (by decide) _ _ hA8
  have R9 := vs_chain m cb cq mp mq sev mblk hm hc 32 24 120 37 10 1337 1349 (by decide) _ _ hA9
  obtain ⟨l0, e0, i0⟩ := R0 lc3 hI3
  obtain ⟨l1, e1, i1⟩ := R1 l0 i0
  obtain ⟨l2, e2, i2⟩ := R2 l1 i1
  obtain ⟨l3, e3, i3⟩ := R3 l2 i2
  obtain ⟨l4, e4, i4⟩ := R4 l3 i3
  obtain ⟨l5, e5, i5⟩ := R5 l4 i4
  obtain ⟨l6, e6, i6⟩ := R6 l5 i5
  obtain ⟨l7, e7, i7⟩ := R7 l6 i6
  obtain ⟨l8, e8, i8⟩ := R8 l7 i7
  obtain ⟨l9, e9, i9⟩ := R9 l8 i8
  rw [← vs_loop0_eq] at e0
  rw [← vs_loop1_eq] at e1
  rw [← vs_loop2_eq] at e2
  rw [← vs_loop3_eq] at e3
  rw [← vs_loop4_eq] at e4
  rw [← vs_loop5_eq] at e5
  rw [← vs_loop6_eq] at e6
  rw [← vs_loop7_eq] at e7
  rw [← vs_loop8_eq] at e8
  rw [← vs_loop9_eq] at e9
  exact ⟨l9, ExS.seq hz (ExS.seq hs4 (ExS.seq hcall (ExS.seq e0 (ExS.seq e1 (ExS.seq e2
    (ExS.seq e3 (ExS.seq e4 (ExS.seq e5 (ExS.seq e6 (ExS.seq e7 (ExS.seq e8 e9)))))))))))⟩

/-- Statement-level call `tg3__validate_spec(ctx, m)` from a writable frame:
    terminates, no UB, caller locals and memory unchanged. -/
theorem validate_spec_call (lc : Locals) (m : Mem) (args : List Expr) (cb cq mp mq : Nat)
    (mblk : Block) (mo : Model)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb cq, .ptr mp mq])
    (hc : CtxAt m cb cq) (hL : SpecModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 58 args) .normal ⟨lc, m, false⟩ := by
  obtain ⟨lc', hb⟩ := validate_spec_correct (frameLocals [0, 1] [.ptr cb cq, .ptr mp mq]) m
    cb cq mp mq mblk mo rfl rfl hc hL
  exact ExS.call (fn := Gen.tg3__validate_spec) hargs rfl rfl hb (Or.inl rfl)

end GlTF.C.Proofs
