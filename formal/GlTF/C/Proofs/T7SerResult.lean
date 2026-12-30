import GlTF.C.Proofs.T7SerValue
/-
  Proof of `tg3json__stringify_result` (function 299) and its call wrapper.
-/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def olPtrS (ol : Option (Nat × Nat)) : Val :=
  match ol with
  | none => .null
  | some (lb, lo) => .ptr lb lo

def OLenVal (m : Mem) (ol : Option (Nat × Nat)) (n : Nat) : Prop :=
  match ol with
  | none => True
  | some (lb, lo) => ∃ blk, m lb = some blk ∧ Fld blk lo n

def outLenZeroStmt : Stmt :=
  .ite (.var 1) (.store (.int IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .skip

def outLenValStmt (valE : Expr) : Stmt :=
  .ite (.var 1) (.store (.int IntTy.u64) (.var 1) valE) .skip

theorem outLenZero_ex {lc : Locals} {m : Mem} {ol : Option (Nat × Nat)}
    (h1 : lc 1 = some (olPtrS ol))
    (hmol : ∀ lb lo, ol = some (lb, lo) → ∃ olblk, m lb = some olblk ∧ lo + 8 ≤ olblk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ outLenZeroStmt .normal ⟨lc, m', false⟩ ∧
      OLenVal m' ol 0 ∧
      (∀ x, (∀ lb lo, ol = some (lb, lo) → x ≠ lb) → m' x = m x) := by
  cases ol with
  | none =>
    exact ⟨m, ExS.ite (bc := false) (EvE.var h1) rfl ExS.skip, trivial, fun _ _ => rfl⟩
  | some p =>
    obtain ⟨lb, lo⟩ := p
    obtain ⟨olblk, hmlb, hlen⟩ := hmol lb lo rfl
    have hev : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) := EvE.cast (EvE.const _) rfl
    have hst := store_int m lb lo olblk hmlb IntTy.u64 0 hlen
    have hex : ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
        ⟨lc, m.upd lb (splice olblk lo (encodeLE 8 0)), false⟩ := ExS.store (EvE.var h1) hev rfl hst
    refine ⟨m.upd lb (splice olblk lo (encodeLE 8 0)),
      ExS.ite (bc := true) (EvE.var h1) rfl hex, ?_, ?_⟩
    · exact ⟨_, by simp [Mem.upd], Fld.splice_same hlen (by omega)⟩
    · intro x hx
      have hxl : x ≠ lb := hx lb lo rfl
      simp [Mem.upd, hxl]

theorem outLenVal_ex {lc : Locals} {m : Mem} {ol : Option (Nat × Nat)} {valE : Expr} {n : Nat}
    (h1 : lc 1 = some (olPtrS ol)) (he : EvE Gen.prog ⟨lc, m, false⟩ valE (.int IntTy.u64 n))
    (hn : n < 18446744073709551616)
    (hmol : ∀ lb lo, ol = some (lb, lo) → ∃ olblk, m lb = some olblk ∧ lo + 8 ≤ olblk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (outLenValStmt valE) .normal ⟨lc, m', false⟩ ∧
      OLenVal m' ol n ∧
      (∀ x, (∀ lb lo, ol = some (lb, lo) → x ≠ lb) → m' x = m x) := by
  cases ol with
  | none =>
    exact ⟨m, ExS.ite (bc := false) (EvE.var h1) rfl ExS.skip, trivial, fun _ _ => rfl⟩
  | some p =>
    obtain ⟨lb, lo⟩ := p
    obtain ⟨olblk, hmlb, hlen⟩ := hmol lb lo rfl
    have hst := store_int m lb lo olblk hmlb IntTy.u64 n hlen
    have hex : ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) (.var 1) valE) .normal
        ⟨lc, m.upd lb (splice olblk lo (encodeLE 8 n)), false⟩ := ExS.store (EvE.var h1) he rfl hst
    refine ⟨m.upd lb (splice olblk lo (encodeLE 8 n)),
      ExS.ite (bc := true) (EvE.var h1) rfl hex, ?_, ?_⟩
    · exact ⟨_, by simp [Mem.upd], Fld.splice_same hlen hn⟩
    · intro x hx
      have hxl : x ≠ lb := hx lb lo rfl
      simp [Mem.upd, hxl]


def s299_guardFail : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 0))
    (.seq (.freeAny (.load .ptr (.field (.var 2) 8)))
      (.seq outLenZeroStmt (.ret (some (.const .null))))) .skip

def s299_byte0Store : Stmt :=
  .store (.int IntTy.i8) (.index (.var 3) (.const (.int IntTy.i32 0)) 1)
    (.cast IntTy.i8 (.const (.int IntTy.i32 0)))

def s299_setData : Stmt := .store .ptr (.field (.var 2) 8) (.var 3)

def s299_allocInner : Stmt := .seq s299_byte0Store s299_setData

def s299_allocBranch : Stmt :=
  .seq (.alloc (some 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 3))
        (.seq outLenZeroStmt (.ret (some (.const .null)))) .skip)
      s299_allocInner)

def s299_guardData : Stmt :=
  .ite (.un .lnot IntTy.i32 (.load .ptr (.field (.var 2) 8))) s299_allocBranch .skip

def s299_finalLenExpr : Expr := .load (.int IntTy.u64) (.field (.var 2) 16)
def s299_finalPtrExpr : Expr := .load .ptr (.field (.var 2) 8)

theorem body299_eq : Gen.tg3json__stringify_result.body =
    .seq s299_guardFail
      (.seq s299_guardData
        (.seq (outLenValStmt s299_finalLenExpr) (.ret (some s299_finalPtrExpr)))) := by
  rfl

theorem evalCast_u64_one : evalCast IntTy.u64 (.int IntTy.i32 1) = .ok (.int IntTy.u64 1) := by
  rfl

theorem evalCast_i8_zero : evalCast IntTy.i8 (.int IntTy.i32 0) = .ok (.int IntTy.i8 0) := by
  rfl

theorem ptrLow {x : Nat} (h : x < stackBlockBase) : x < 4294967296 := by
  unfold stackBlockBase at h
  omega

theorem alloc1_ex {lc : Locals} {m : Mem} :
    ∃ (oid : Option Nat) (m1 : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.alloc (some 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) .normal
        ⟨lc.upd 3 (match oid with | some id => .ptr id 0 | none => .null), m1, false⟩ ∧
      allocStep m 1 = .ok (oid, m1) := by
  obtain ⟨p, hal⟩ : ∃ p, allocStep m 1 = .ok p := by
    unfold allocStep
    cases hm : readAllocMeta m with
    | none => exact ⟨(none, m), by simp⟩
    | some q =>
      simp only
      by_cases hcond : 1 > q.2 ∨ 4294967296 ≤ q.1 ∨
          q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m q.1).isSome = true
      · exact ⟨(none, m), by rw [ite_eq_left hcond]⟩
      · exact ⟨_, by rw [ite_eq_right hcond]⟩
  obtain ⟨oid, m1⟩ := p
  have hev : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) evalCast_u64_one
  refine ⟨oid, m1, ?_, hal⟩
  have h := exs_alloc_dst (d := 3) (oid := oid) hev hal
  cases oid <;> exact h

theorem ser299_fail_body {b : Nat} {S : Nat → Prop} {ol : Option (Nat × Nat)}
    {lc : Locals} {m : Mem} {blk text : Block} {ptr : Val} {cap : Nat}
    (h0 : lc 0 = some (.int IntTy.i32 0))
    (h1 : lc 1 = some (olPtrS ol)) (h2 : lc 2 = some (.ptr b 0))
    (hw : WriterBuffer m b 0 blk ptr text.length cap)
    (hmol : ∀ l o, ol = some (l, o) → ∃ olblk, m l = some olblk ∧ o + 8 ≤ olblk.length ∧
      l ≠ allocMetaBlockId ∧ l ≠ b ∧ (∀ d, ptr = .ptr d 0 → l ≠ d))
    (hS : ∀ x, S x → x ≠ b ∧ x ≠ allocMetaBlockId ∧
      (∀ l o, ol = some (l, o) → x ≠ l) ∧ (∀ d, ptr = .ptr d 0 → x ≠ d) ∧ (∃ xb, m x = some xb)) :
    ∃ (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_result.body (.ret (some .null)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → out x = m x) ∧ OLenVal out ol 0 := by
  have hmol_s : ∀ l o, ol = some (l, o) → ∃ olblk, m l = some olblk ∧ o + 8 ≤ olblk.length :=
    fun l o hlo => by
      obtain ⟨olblk, hml, hlen, _⟩ := hmol l o hlo
      exact ⟨olblk, hml, hlen⟩
  have hmemb : m b = some blk := hw.live
  have h8 : (8 : Nat) ≤ blk.length := by have := hw.size; omega
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
    evField0 h2 hmemb h8
  have ldData := loadPtrFld haddr hmemb hw.data
  have hc0 : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal true) :=
    EvE.un (EvE.var h0) (by simp [evalUn, truthy, boolVal])
  rcases hw.storage with ⟨hpnull, _⟩ | ⟨db, bytes, hp_eq, hdb_lt, hmdb, _, _, hd_meta⟩
  · subst hpnull
    have hpu : ptrUnpack (ptrPack (.null : Val)) = .null := by simp [ptrPack, ptrUnpack]
    rw [hpu] at ldData
    have hfre : ExS Gen.prog ⟨lc, m, false⟩ (.freeAny (.load .ptr (.field (.var 2) 8))) .normal
        ⟨lc, m, false⟩ := ExS.freeAny_null ldData rfl
    obtain ⟨m2, hoz, hoat, hoframe⟩ := outLenZero_ex (lc := lc) (m := m) h1 hmol_s
    have hret : ExS Gen.prog ⟨lc, m2, false⟩ (.ret (some (.const .null))) (.ret (some .null))
        ⟨lc, m2, false⟩ := ExS.ret (EvE.const .null)
    have hinner : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.freeAny (.load .ptr (.field (.var 2) 8)))
          (.seq outLenZeroStmt (.ret (some (.const .null))))) (.ret (some .null)) ⟨lc, m2, false⟩ :=
      ExS.seq hfre (ExS.seq hoz hret)
    have hg : ExS Gen.prog ⟨lc, m, false⟩ s299_guardFail (.ret (some .null)) ⟨lc, m2, false⟩ :=
      ExS.ite (bc := true) hc0 (truthy_boolVal true) hinner
    refine ⟨lc, m2, ?_, fun x hx => hoframe x (fun l o heq => (hS x hx).2.2.1 l o heq), hoat⟩
    rw [body299_eq]
    exact ExS.seq_ret hg
  · subst hp_eq
    have hpu : ptrUnpack (ptrPack (Val.ptr db 0)) = .ptr db 0 := ptrUnpack_pack0' (ptrLow hdb_lt)
    rw [hpu] at ldData
    have hfre : ExS Gen.prog ⟨lc, m, false⟩ (.freeAny (.load .ptr (.field (.var 2) 8))) .normal
        ⟨lc, m.erase db, false⟩ := ExS.freeAny ldData rfl hd_meta hmdb
    have hmol2 : ∀ l o, ol = some (l, o) → ∃ olblk, (m.erase db) l = some olblk ∧ o + 8 ≤ olblk.length := by
      intro l o hlo
      obtain ⟨olblk, hml, hlen, _, _, hldb⟩ := hmol l o hlo
      have hne : l ≠ db := hldb db rfl
      exact ⟨olblk, by simpa [Mem.erase, hne] using hml, hlen⟩
    obtain ⟨m2, hoz, hoat, hoframe⟩ := outLenZero_ex (lc := lc) (m := m.erase db) h1 hmol2
    have hret : ExS Gen.prog ⟨lc, m2, false⟩ (.ret (some (.const .null))) (.ret (some .null))
        ⟨lc, m2, false⟩ := ExS.ret (EvE.const .null)
    have hinner : ExS Gen.prog ⟨lc, m.erase db, false⟩
        (.seq outLenZeroStmt (.ret (some (.const .null)))) (.ret (some .null)) ⟨lc, m2, false⟩ :=
      ExS.seq hoz hret
    have hfreeSeq : ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.freeAny (.load .ptr (.field (.var 2) 8)))
          (.seq outLenZeroStmt (.ret (some (.const .null))))) (.ret (some .null)) ⟨lc, m2, false⟩ :=
      ExS.seq hfre hinner
    have hg : ExS Gen.prog ⟨lc, m, false⟩ s299_guardFail (.ret (some .null)) ⟨lc, m2, false⟩ :=
      ExS.ite (bc := true) hc0 (truthy_boolVal true) hfreeSeq
    refine ⟨lc, m2, ?_, ?_, hoat⟩
    · rw [body299_eq]
      exact ExS.seq_ret hg
    · intro x hx
      have h1e := hoframe x (fun l o heq => (hS x hx).2.2.1 l o heq)
      have h2e : (m.erase db) x = m x := by
        have hxd : x ≠ db := (hS x hx).2.2.2.1 db rfl
        simp [Mem.erase, hxd]
      exact h1e.trans h2e

theorem ser299_ok_body {b : Nat} {S : Nat → Prop} {ol : Option (Nat × Nat)}
    {lc : Locals} {m : Mem} {blk text : Block} {ptr : Val} {cap : Nat}
    (h0 : lc 0 = some (.int IntTy.i32 1))
    (h1 : lc 1 = some (olPtrS ol)) (h2 : lc 2 = some (.ptr b 0))
    (hw : WriterBuffer m b 0 blk ptr text.length cap) (ht : BufferText m ptr text)
    (hmol : ∀ l o, ol = some (l, o) → ∃ olblk, m l = some olblk ∧ o + 8 ≤ olblk.length ∧
      l ≠ allocMetaBlockId ∧ l ≠ b ∧ (∀ d, ptr = .ptr d 0 → l ≠ d))
    (hS : ∀ x, S x → x ≠ b ∧ x ≠ allocMetaBlockId ∧
      (∀ l o, ol = some (l, o) → x ≠ l) ∧ (∀ d, ptr = .ptr d 0 → x ≠ d) ∧ (∃ xb, m x = some xb)) :
    ∃ (r : Val) (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__stringify_result.body (.ret (some r)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → out x = m x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (∃ d dblk, r = .ptr d 0 ∧ out d = some dblk ∧ dblk.take text.length = text ∧
          d < stackBlockBase ∧ ¬ S d) ∧
        OLenVal out ol text.length) := by
  have hmol_s : ∀ l o, ol = some (l, o) → ∃ olblk, m l = some olblk ∧ o + 8 ≤ olblk.length :=
    fun l o hlo => by
      obtain ⟨olblk, hml, hlen, _⟩ := hmol l o hlo
      exact ⟨olblk, hml, hlen⟩
  have hb_ne_l : ∀ l o, ol = some (l, o) → b ≠ l := by
    intro l o hlo
    obtain ⟨olblk, hml, hlen, hmeta, hlb, hld⟩ := hmol l o hlo
    exact hlb.symm
  have hmemb : m b = some blk := hw.live
  have hsize : 0 + 32 ≤ blk.length := hw.size
  have h16 : (16 : Nat) ≤ blk.length := by omega
  have hc0 : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal false) :=
    EvE.un (EvE.var h0) (by simp [evalUn, truthy, boolVal])
  have hg0 : ExS Gen.prog ⟨lc, m, false⟩ s299_guardFail .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) hc0 (truthy_boolVal false) ExS.skip
  have haddr16 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 16) (.ptr b 16) :=
    evField0 h2 hmemb h16
  have ldLen : EvE Gen.prog ⟨lc, m, false⟩ s299_finalLenExpr (.int IntTy.u64 text.length) :=
    loadU64Fld haddr16 hmemb hw.length
  rcases hw.storage with ⟨hpnull, hcap0⟩ | ⟨db0, bytes0, hp_eq, hdb_lt, hmdb0, hcap_eq, hbd_ne, hd_meta⟩
  · subst hpnull
    have htext0 : text = [] := by
      rcases ht with ⟨_, h⟩ | ⟨d, bys, hp, _, _⟩
      · exact h
      · simp at hp
    have hlen0 : text.length = 0 := by simp [htext0]
    have hpu : ptrUnpack (ptrPack (.null : Val)) = .null := by simp [ptrPack, ptrUnpack]
    have haddr8 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
      evField0 h2 hmemb (by have := hw.size; omega)
    have ldData : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 2) 8)) .null := by
      have hl := loadPtrFld haddr8 hmemb hw.data
      rw [hpu] at hl
      exact hl
    have hnot : EvE Gen.prog ⟨lc, m, false⟩
        (.un .lnot IntTy.i32 (.load .ptr (.field (.var 2) 8))) (boolVal true) := evLnotNull ldData
    obtain ⟨oid, m1, halloc, hal⟩ := alloc1_ex (lc := lc) (m := m)
    cases oid with
    | none =>
      have hm1 : m1 = m := GlTF.C.Alloc.allocStep_failure hal
      subst m1
      have l3 : (lc.upd 3 .null) 3 = some .null := by simp [Locals.upd]
      have hnot3 : EvE Gen.prog ⟨lc.upd 3 .null, m, false⟩
          (.un .lnot IntTy.i32 (.var 3)) (boolVal true) := evLnotNull (EvE.var l3)
      have h1u : (lc.upd 3 .null) 1 = some (olPtrS ol) := by simp [Locals.upd, h1]
      obtain ⟨m2, hoz, hoat, hoframe⟩ := outLenZero_ex (lc := lc.upd 3 .null) (m := m) h1u hmol_s
      have hret : ExS Gen.prog ⟨lc.upd 3 .null, m2, false⟩ (.ret (some (.const .null)))
          (.ret (some .null)) ⟨lc.upd 3 .null, m2, false⟩ := ExS.ret (EvE.const .null)
      have hIf : ExS Gen.prog ⟨lc.upd 3 .null, m, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 3))
            (.seq outLenZeroStmt (.ret (some (.const .null)))) .skip) (.ret (some .null))
          ⟨lc.upd 3 .null, m2, false⟩ :=
        ExS.ite (bc := true) hnot3 (truthy_boolVal true) (ExS.seq hoz hret)
      have ha : ExS Gen.prog ⟨lc, m, false⟩
          (.alloc (some 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) .normal
          ⟨lc.upd 3 (match (none : Option Nat) with | some id => .ptr id 0 | none => .null), m, false⟩ := halloc
      have hAB : ExS Gen.prog ⟨lc, m, false⟩ s299_allocBranch (.ret (some .null))
          ⟨lc.upd 3 .null, m2, false⟩ := ExS.seq ha (ExS.seq_ret hIf)
      have hgD : ExS Gen.prog ⟨lc, m, false⟩ s299_guardData (.ret (some .null))
          ⟨lc.upd 3 .null, m2, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) hAB
      refine ⟨.null, lc.upd 3 .null, m2, ?_, ?_, Or.inl ⟨rfl, hoat⟩⟩
      · rw [body299_eq]
        exact ExS.seq hg0 (ExS.seq_ret hgD)
      · intro x hx
        exact hoframe x (fun l o hlo => (hS x hx).2.2.1 l o hlo)
    | some nd =>
      obtain ⟨hfresh, hnd_lt, hm1_nd0⟩ := allocStep_success_block hal
      have hnd_low : nd < stackBlockBase := (GlTF.C.Alloc.allocStep_success hal).2.1
      have hnotS_nd : ¬ S nd := by
        intro hs
        obtain ⟨xb, hxb⟩ := (hS nd hs).2.2.2.2
        rw [hfresh] at hxb
        cases hxb
      have hne_bn : b ≠ nd := by
        intro hEq; subst nd; rw [hfresh] at hmemb; cases hmemb
      have hm1b : m1 b = some blk := by
        rw [GlTF.C.Alloc.allocStep_success_other hal hw.nonmeta hne_bn]
        exact hmemb
      let lcs := lc.upd 3 (.ptr nd 0)
      have l3 : lcs 3 = some (.ptr nd 0) := by simp [lcs, Locals.upd]
      have hnot3 : EvE Gen.prog ⟨lcs, m1, false⟩ (.un .lnot IntTy.i32 (.var 3)) (boolVal false) :=
        evLnotPtr (EvE.var l3)
      have hIfSkip : ExS Gen.prog ⟨lcs, m1, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 3))
            (.seq outLenZeroStmt (.ret (some (.const .null)))) .skip) .normal ⟨lcs, m1, false⟩ :=
        ExS.ite (bc := false) hnot3 (truthy_boolVal false) ExS.skip
      have hi : EvE Gen.prog ⟨lcs, m1, false⟩
          (.index (.var 3) (.const (.int IntTy.i32 0)) 1) (.ptr nd 0) := by
        refine EvE.index (EvE.var l3) (EvE.const _) ?_
        change ptrAdd m1 (.ptr nd 0) 0 = .ok (.ptr nd 0)
        simp [ptrAdd, hm1_nd0]
      have evByte0 : EvE Gen.prog ⟨lcs, m1, false⟩
          (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
        EvE.cast (EvE.const _) evalCast_i8_zero
      have hstb := store_i8_byte m1 nd 0 (List.replicate 1 0) hm1_nd0 0 (by decide) (by omega)
      have hbyte : ExS Gen.prog ⟨lcs, m1, false⟩ s299_byte0Store .normal
          ⟨lcs, m1.upd nd (splice (List.replicate 1 0) 0 [0]), false⟩ :=
        ExS.store hi evByte0 rfl hstb
      let m2 := m1.upd nd (splice (List.replicate 1 0) 0 [0])
      have hm2b : m2 b = some blk := by
        simp only [m2, Mem.upd]
        split
        · rename_i h; exact absurd h hne_bn
        · exact hm1b
      have lcs2 : lcs 2 = some (.ptr b 0) := by simp [lcs, Locals.upd, h2]
      have haddr2 : EvE Gen.prog ⟨lcs, m2, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
        evField0 lcs2 hm2b (by omega)
      have hstP := store_ptr_fld (o := 8) hm2b (by have := hw.size; omega) (.ptr nd 0)
      let m3 := m2.upd b (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0))))
      have hsetD : ExS Gen.prog ⟨lcs, m2, false⟩ s299_setData .normal ⟨lcs, m3, false⟩ :=
        ExS.store haddr2 (EvE.var l3) rfl hstP
      have hInnerN : ExS Gen.prog ⟨lcs, m1, false⟩ s299_allocInner .normal ⟨lcs, m3, false⟩ :=
        ExS.seq hbyte hsetD
      have ha : ExS Gen.prog ⟨lc, m, false⟩
          (.alloc (some 3) (.cast IntTy.u64 (.const (.int IntTy.i32 1)))) .normal
          ⟨lcs, m1, false⟩ := by exact halloc
      have hABN : ExS Gen.prog ⟨lc, m, false⟩ s299_allocBranch .normal ⟨lcs, m3, false⟩ :=
        ExS.seq ha (ExS.seq hIfSkip hInnerN)
      have hgDN : ExS Gen.prog ⟨lc, m, false⟩ s299_guardData .normal ⟨lcs, m3, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) hABN
      have hl_not_nd : ∀ l, (∃ olblk, m l = some olblk) → l ≠ nd := by
        intro l ⟨olblk, hml⟩ hEq
        subst l
        rw [hfresh] at hml
        cases hml
      have hm3_at_l : ∀ l, l ≠ b → l ≠ nd → l ≠ allocMetaBlockId → m3 l = m l := by
        intro l hlB hlnd hlmeta
        have e1 : m3 l = m2 l := by simp [m3, Mem.upd, hlB]
        have e2 : m2 l = m1 l := by simp [m2, Mem.upd, hlnd]
        rw [e1, e2, GlTF.C.Alloc.allocStep_success_other hal hlmeta hlnd]
      have hl_ne_nd : ∀ l o, ol = some (l, o) → l ≠ nd := by
        intro l o hlo
        obtain ⟨olblk, hml, _⟩ := hmol l o hlo
        exact hl_not_nd l ⟨olblk, hml⟩
      have hmol3 : ∀ l o, ol = some (l, o) → ∃ olblk, m3 l = some olblk ∧ o + 8 ≤ olblk.length := by
        intro l o hlo
        obtain ⟨olblk, hml, hlen, hmeta, hlb, _⟩ := hmol l o hlo
        have hlnd := hl_ne_nd l o hlo
        refine ⟨olblk, ?_, hlen⟩
        rw [hm3_at_l l hlb hlnd hmeta]
        exact hml
      have hm3b : m3 b = some (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0)))) := by
        simp [m3, Mem.upd]
      have hsplice_len : (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0)))).length = blk.length := by
        apply splice_length
        rw [encodeLE_length]
        omega
      have hfData3 : Fld (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0)))) 8 (ptrPack (.ptr nd 0)) :=
        Fld.splice_same (by omega) (by dsimp only [ptrPack]; omega)
      have hfLen3 : Fld (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0)))) 16 text.length :=
        Fld.splice_other hw.length (by rw [encodeLE_length]; omega)
          (Or.inr (by rw [encodeLE_length]; omega))
      have hfield16_3 : EvE Gen.prog ⟨lcs, m3, false⟩ (.field (.var 2) 16) (.ptr b 16) :=
        evField0 lcs2 hm3b (by omega)
      have ldLen3 : EvE Gen.prog ⟨lcs, m3, false⟩ s299_finalLenExpr (.int IntTy.u64 text.length) :=
        loadU64Fld hfield16_3 hm3b hfLen3
      have h1s : lcs 1 = some (olPtrS ol) := by simp [lcs, Locals.upd, h1]
      obtain ⟨m4, hValEx, holen4, hoframe4⟩ := outLenVal_ex (lc := lcs) (m := m3) h1s ldLen3
        hw.length.2.2 hmol3
      have hSframe : ∀ x, S x → m4 x = m x := by
        intro x hx
        obtain ⟨hxb, hxmeta, hxl, _, hxlive⟩ := hS x hx
        have e1 : m4 x = m3 x := hoframe4 x (fun l o hlo => hxl l o hlo)
        exact e1.trans (hm3_at_l x hxb (hl_not_nd x hxlive) hxmeta)
      have hm4b : m4 b = some (splice blk 8 (encodeLE 8 (ptrPack (.ptr nd 0)))) := by
        rw [hoframe4 b (fun l o hlo => hb_ne_l l o hlo)]
        exact hm3b
      have hfield8_4 : EvE Gen.prog ⟨lcs, m4, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
        evField0 lcs2 hm4b (by omega)
      have ldPtr4 : EvE Gen.prog ⟨lcs, m4, false⟩ s299_finalPtrExpr (.ptr nd 0) := by
        have hl := loadPtrFld hfield8_4 hm4b hfData3
        rw [ptrUnpack_pack0' (by omega : nd < 4294967296)] at hl
        exact hl
      have hret4 : ExS Gen.prog ⟨lcs, m4, false⟩ (.ret (some s299_finalPtrExpr))
          (.ret (some (.ptr nd 0))) ⟨lcs, m4, false⟩ := ExS.ret ldPtr4
      refine ⟨.ptr nd 0, lcs, m4, ?_, hSframe, Or.inr ⟨⟨nd, [0], rfl, ?_, ?_, hnd_low, hnotS_nd⟩, by simpa using holen4⟩⟩
      · rw [body299_eq]
        exact ExS.seq hg0 (ExS.seq hgDN (ExS.seq hValEx hret4))
      · rw [hoframe4 nd (fun l o hlo => (hl_ne_nd l o hlo).symm)]
        have hsp0 : splice (List.replicate 1 0) 0 [0] = [0] := by decide
        have hsp1 : splice ([0] : Block) 0 [0] = [0] := by decide
        simp [m3, m2, Mem.upd, hne_bn, Ne.symm hne_bn, hsp0, hsp1]
      · simp [htext0]
  · subst hp_eq
    have hpu : ptrUnpack (ptrPack (Val.ptr db0 0)) = .ptr db0 0 := ptrUnpack_pack0' (ptrLow hdb_lt)
    have haddr8 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
      evField0 h2 hmemb (by omega)
    have ldData : EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 2) 8)) (.ptr db0 0) := by
      have hl := loadPtrFld haddr8 hmemb hw.data
      rw [hpu] at hl
      exact hl
    have hnotD : EvE Gen.prog ⟨lc, m, false⟩
        (.un .lnot IntTy.i32 (.load .ptr (.field (.var 2) 8))) (boolVal false) := evLnotPtr ldData
    have hgDN : ExS Gen.prog ⟨lc, m, false⟩ s299_guardData .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) hnotD (truthy_boolVal false) ExS.skip
    obtain ⟨m2, hValEx, holen2, hoframe2⟩ := outLenVal_ex (lc := lc) (m := m) h1 ldLen
      hw.length.2.2 hmol_s
    have hm2b : m2 b = m b := hoframe2 b (fun l o hlo => hb_ne_l l o hlo)
    have hm2b' : m2 b = some blk := by rw [hm2b]; exact hmemb
    have hwd : Fld blk 8 (ptrPack (Val.ptr db0 0)) := hw.data
    have hfield8_2 : EvE Gen.prog ⟨lc, m2, false⟩ (.field (.var 2) 8) (.ptr b 8) :=
      evField0 (m := m2) h2 hm2b' (by omega)
    have ldPtr2 : EvE Gen.prog ⟨lc, m2, false⟩ s299_finalPtrExpr (.ptr db0 0) := by
      have hl := loadPtrFld hfield8_2 hm2b' hwd
      rw [hpu] at hl
      exact hl
    have hret2 : ExS Gen.prog ⟨lc, m2, false⟩ (.ret (some s299_finalPtrExpr))
        (.ret (some (.ptr db0 0))) ⟨lc, m2, false⟩ := ExS.ret ldPtr2
    have hm2db0 : m2 db0 = m db0 := by
      apply hoframe2
      intro l o hlo
      obtain ⟨olblk, hml, hlen, hmeta, hlb, hld⟩ := hmol l o hlo
      exact (hld db0 rfl).symm
    rcases ht with ⟨hpn, _⟩ | ⟨d', bytes', hptr', hmd', htk'⟩
    · simp at hpn
    · have hdb_eq : d' = db0 := by cases hptr'; rfl
      subst d'
      have hnotS_db0 : ¬ S db0 := by
        intro hs
        obtain ⟨_, _, _, hne, _⟩ := hS db0 hs
        exact hne db0 hptr' rfl
      refine ⟨.ptr db0 0, lc, m2, ?_, ?_, Or.inr ⟨⟨db0, bytes', rfl, ?_, htk', hdb_lt, hnotS_db0⟩, holen2⟩⟩
      · rw [body299_eq]
        exact ExS.seq hg0 (ExS.seq hgDN (ExS.seq hValEx hret2))
      · intro x hx
        exact hoframe2 x (fun l o hlo => (hS x hx).2.2.1 l o hlo)
      · rw [hm2db0]; exact hmd'


/-- Call wrapper for `299` (`tg3json__stringify_result`). -/
theorem stringify_result_call {b d : Nat} {S : Nat → Prop} {ol : Option (Nat × Nat)}
    {lc : Locals} {m : Mem} {blk text : Block} {ptr : Val} {cap : Nat} {okv : Nat}
    {a0 a1 a2 : Expr}
    (hok : okv = 0 ∨ okv = 1)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ a0 (.int IntTy.i32 okv))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ a1 (olPtrS ol))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ a2 (.ptr b 0))
    (hw : WriterBuffer m b 0 blk ptr text.length cap) (ht : BufferText m ptr text)
    (hmol : ∀ l o, ol = some (l, o) → ∃ olblk, m l = some olblk ∧ o + 8 ≤ olblk.length ∧
      l ≠ allocMetaBlockId ∧ l ≠ b ∧ (∀ db, ptr = .ptr db 0 → l ≠ db))
    (hS : ∀ x, S x → x ≠ b ∧ x ≠ allocMetaBlockId ∧
      (∀ l o, ol = some (l, o) → x ≠ l) ∧ (∀ db, ptr = .ptr db 0 → x ≠ db) ∧ (∃ xb, m x = some xb)) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 299 [a0, a1, a2]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      (∀ x, S x → out x = m x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (okv = 1 ∧ ∃ d' dblk, r = .ptr d' 0 ∧ out d' = some dblk ∧ dblk.take text.length = text ∧
          d' < stackBlockBase ∧ ¬ S d') ∧
        OLenVal out ol text.length) := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a0, a1, a2]
      [.int IntTy.i32 okv, olPtrS ol, .ptr b 0] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  have hfid : Gen.prog 299 = some Gen.tg3json__stringify_result := rfl
  have h0 : (frameLocals [0, 1, 2] [.int IntTy.i32 okv, olPtrS ol, .ptr b 0]) 0 =
      some (.int IntTy.i32 okv) := by rfl
  have h1 : (frameLocals [0, 1, 2] [.int IntTy.i32 okv, olPtrS ol, .ptr b 0]) 1 =
      some (olPtrS ol) := by rfl
  have h2 : (frameLocals [0, 1, 2] [.int IntTy.i32 okv, olPtrS ol, .ptr b 0]) 2 =
      some (.ptr b 0) := by rfl
  have hlen : Gen.tg3json__stringify_result.params.length = 3 := rfl
  rcases hok with rfl | rfl
  · obtain ⟨lcf, out, hb, hfr, hol⟩ := ser299_fail_body h0 h1 h2 hw hmol hS
    exact ⟨.null, out, ExS.call_dst hargs hfid (by exact hlen) hb, hfr, Or.inl ⟨rfl, hol⟩⟩
  · obtain ⟨r, lcf, out, hb, hfr, hp⟩ := ser299_ok_body h0 h1 h2 hw ht hmol hS
    refine ⟨r, out, ExS.call_dst hargs hfid (by exact hlen) hb, hfr, ?_⟩
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨rfl, h.1⟩, h.2⟩

end GlTF.C.Proofs
