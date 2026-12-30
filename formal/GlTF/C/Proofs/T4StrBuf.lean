/-
  T4 string lexer: the scratch buffer helpers `tg3json__sbuf_reserve` (75),
  `tg3json__sbuf_append` (76), `tg3json__sbuf_put` (77), `tg3json__sbuf_utf8` (78).
-/
import GlTF.C.Proofs.T4StrBase

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Small evaluation helpers -/

theorem sbA_ld {lc : Locals} {m : Mem} {rr : Bool} {pp : Nat} {V : PV} {o v : Nat}
    (h0 : lc 0 = some (.ptr pp 0)) (hm : m pp = some V.enc) (hf : Fld V.enc o v) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) o)) (.int IntTy.u64 v) :=
  evLoadFld (evField0 h0 hm (by have := hf.1; omega)) hm hf

def sbA_div : Expr := (.bin .div (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.un .neg ⟨32, true⟩
  (.const (.int ⟨32, true⟩ 1)))) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))

theorem sbA_evdiv (s : State) : EvE Gen.prog s sbA_div (.int IntTy.u64 9223372036854775807) :=
  EvE.bin (EvE.cast (EvE.un (EvE.const _) evalUn_neg_i32_one) (by rfl))
    (EvE.cast (EvE.const _) (by rfl)) (by rfl)

theorem sbA_c64 (s : State) (k : Nat) (hk : k < 2147483648) :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ k))) (.int IntTy.u64 k) :=
  EvE.cast (EvE.const _) (evalCast_u64_i32_small k hk)

def sbA_lbody : Stmt := (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
  (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var 3) sbA_div) (.seq (.set 3 (.var 1)) .brk) .skip)
    (.set 3 (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3))
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2)))))))) .brk)

theorem sbA_loop_eq : Gen.tg3json__sbuf_reserve_loop0 = .loop sbA_lbody .skip := rfl

theorem sbA_upd_self (l : Locals) (i : Nat) (v : Val) (h : l i = some v) : l.upd i v = l := by
  funext j; simp only [Locals.upd]; split <;> simp_all

theorem sbA_loop (m : Mem) (needed : Nat) (hn : needed < 18446744073709551616) :
    ∀ k nc (lc : Locals), needed - nc ≤ k → 0 < nc → nc < 18446744073709551616 →
      lc 1 = some (.int IntTy.u64 needed) → lc 3 = some (.int IntTy.u64 nc) →
      ∃ nc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__sbuf_reserve_loop0 .normal
          ⟨lc.upd 3 (.int IntTy.u64 nc'), m, false⟩ ∧ needed ≤ nc' ∧ nc ≤ nc' ∧
          nc' < 18446744073709551616 ∧ nc' ≤ max nc (2 * needed) := by
  intro k
  induction k with
  | zero =>
    intro nc lc hk h0 hnc h1 h3
    refine ⟨nc, ?_, by omega, Nat.le_refl _, hnc, by omega⟩
    rw [sbA_upd_self lc 3 _ h3, sbA_loop_eq]
    refine ExS.loop_brk (ExS.ite (bc := false) ?_ (truthy_boolVal false) ExS.brk)
    exact gcond' (aevLtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3)
      (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hnc hn) (by omega)
  | succ k ih =>
    intro nc lc hk h0 hnc h1 h3
    have hlt := aevLtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3)
      (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1) hnc hn
    by_cases hge : needed ≤ nc
    · refine ⟨nc, ?_, hge, Nat.le_refl _, hnc, by omega⟩
      rw [sbA_upd_self lc 3 _ h3, sbA_loop_eq]
      exact ExS.loop_brk (ExS.ite (bc := false) (gcond' hlt (by omega)) (truthy_boolVal false)
        ExS.brk)
    · have hgt := aevGtU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3) (sbA_evdiv _) hnc
        (by decide)
      by_cases hbig : nc > 9223372036854775807
      · refine ⟨needed, ?_, Nat.le_refl _, by omega, hn, by omega⟩
        rw [sbA_loop_eq]
        refine ExS.loop_brk (ExS.ite (bc := true) (gcond hlt (by omega)) (truthy_boolVal true) ?_)
        refine ExS.seq_brk (ExS.ite (bc := true) (gcond hgt hbig) (truthy_boolVal true) ?_)
        exact ExS.seq (ExS.set (EvE.var h1)) ExS.brk
      · have hmul : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 3))
            (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))))
            (.int IntTy.u64 (nc * 2)) := by
          have e2 : EvE Gen.prog ⟨lc, m, false⟩
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))
              (.int IntTy.u64 2) := aevCastU64 (sbA_c64 _ 2 (by decide)) (by decide)
          have := EvE.bin (aevCastU64 (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3) hnc) e2
            (evalBin_mul_u64 nc 2 hnc (by decide)) (op := .mul)
          rw [Nat.mod_eq_of_lt (by omega)] at this
          exact aevCastU64 this (by omega)
        have hbody : ExS Gen.prog ⟨lc, m, false⟩ sbA_lbody .normal
            ⟨lc.upd 3 (.int IntTy.u64 (nc * 2)), m, false⟩ :=
          ExS.ite (bc := true) (gcond hlt (by omega)) (truthy_boolVal true)
            (ExS.seq (ExS.ite (bc := false) (gcond' hgt hbig) (truthy_boolVal false) ExS.skip)
              (ExS.set hmul))
        obtain ⟨nc', hx, h1', h2', h3'⟩ := ih (nc * 2) (lc.upd 3 (.int IntTy.u64 (nc * 2)))
          (by omega) (by omega) (by omega) (by simp [Locals.upd, h1]) (by simp [Locals.upd])
        refine ⟨nc', ?_, h1', by omega, h3'.1, by have := h3'.2; omega⟩
        rw [sbA_loop_eq]
        refine ExS.loop_next hbody (Or.inl rfl) ExS.skip ?_
        rw [← sbA_loop_eq]
        simpa using hx


/-! ### `tg3json__sbuf_reserve` (75) -/

def sbA_ld64 (o : Nat) : Expr := .load (.int ⟨64, false⟩) (.field (.var 0) o)
def sbA_R0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def sbA_R1 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 1)))
def sbA_G1 : Stmt := .ite (.land (sbA_ld64 40) (.bin .gt (some ⟨64, false⟩) (.var 3) (sbA_ld64 40)))
  sbA_R0 .skip
def sbA_G2 : Stmt := .ite (.land (sbA_ld64 32) (.lor (.bin .gt (some ⟨64, false⟩) (.var 4) (sbA_ld64 32))
  (.bin .gt (some ⟨64, false⟩) (sbA_ld64 56) (.bin .sub (some ⟨64, false⟩) (sbA_ld64 32) (.var 4)))))
  sbA_R0 .skip
def sbA_MC : Stmt := .ite (.bin .gt (some ⟨64, false⟩) (sbA_ld64 80)
  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.memcpy (.var 2) (.load .ptr (.field (.var 0) 72)) (sbA_ld64 80)) .skip
def sbA_FR : Stmt := .ite (.load .ptr (.field (.var 0) 72))
  (.free (.load .ptr (.field (.var 0) 72)) (sbA_ld64 88)) .skip
def sbA_ST : Stmt := .seq (.store (.int ⟨64, false⟩) (.field (.var 0) 56) (.cast ⟨64, false⟩
  (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (sbA_ld64 56)) (.cast ⟨64, false⟩ (.var 4)))))
  (.seq (.store .ptr (.field (.var 0) 72) (.var 2))
  (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 88) (.var 3)) sbA_R1))
def sbA_rtail : Stmt := .seq (.alloc (some 2) (.var 3))
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 2)) sbA_R0 .skip) (.seq sbA_MC (.seq sbA_FR sbA_ST)))

theorem sbA_res_eq : Gen.tg3json__sbuf_reserve.body =
    .seq (.ite (.bin .le (some ⟨64, false⟩) (.var 1) (sbA_ld64 88)) sbA_R1 .skip)
    (.seq (.set 3 (.cond (.bin .gt (some ⟨64, false⟩) (sbA_ld64 88)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (sbA_ld64 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 8)))))
    (.seq Gen.tg3json__sbuf_reserve_loop0
    (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (sbA_ld64 88)))
    (.seq sbA_G1 (.seq sbA_G2 sbA_rtail))))) := by
  simp only [Gen.tg3json__sbuf_reserve, sbA_rtail, sbA_G1, sbA_G2, sbA_MC, sbA_FR, sbA_ST, sbA_ld64,
    sbA_R0, sbA_R1]

theorem sbA_gret {s : State} {c : Expr} {r : Stmt} (hc : EvE Gen.prog s c (boolVal true)) :
    ExS Gen.prog s (.seq (.ite c sbA_R0 .skip) r) (.ret (some (.int IntTy.i32 0))) s :=
  ExS.seq_ret (ExS.ite (bc := true) hc (truthy_boolVal true) (ExS.ret (EvE.const _)))

theorem sbA_gskip {s s' : State} {c : Expr} {r : Stmt} {o : Outcome}
    (hc : EvE Gen.prog s c (boolVal false)) (hr : ExS Gen.prog s r o s') :
    ExS Gen.prog s (.seq (.ite c sbA_R0 .skip) r) o s' :=
  ExS.seq (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip) hr

theorem sbA_lor {s : State} {a b : Expr} {x y : Bool} (ha : EvE Gen.prog s a (boolVal x))
    (hb : EvE Gen.prog s b (boolVal y)) : EvE Gen.prog s (.lor a b) (boolVal (x || y)) := by
  cases x
  · simpa using EvE.lor_false ha (truthy_boolVal false) hb (truthy_boolVal y)
  · simpa using EvE.lor_true (b := b) ha (truthy_boolVal true)

theorem sbA_pk (b : Nat) : pkBlock (ptrPack (.ptr b 0)) = b := by
  show (1 + b * 4294967296 + 0 - 1) / 4294967296 = b
  rw [show 1 + b * 4294967296 + 0 - 1 = b * 4294967296 by omega]
  exact Nat.mul_div_cancel b (by decide)

theorem sbA_sbId_nx (nx : Nat) (V : PV) :
    sbId { V with sbuf := ptrPack (.ptr nx 0) } = [nx] := by
  simp [sbId, ptrPack_ne_zero, sbA_pk]

/-- Facts about the scratch block, if any. -/
theorem sbA_live {m : Mem} {pp pb : Nat} {V : PV} {acc : Bytes} (hB : BufAt m pp pb V acc) :
    ∀ x ∈ sbId V, (m x).isSome ∧ x ≠ pp ∧ x ≠ pb ∧ x ≠ allocMetaBlockId := by
  intro x hx
  rcases hB with ⟨h0, -, -, -⟩ | ⟨sb, sblk, hs, -, hm, h1, h2, h3, -⟩
  · simp [sbId, h0] at hx
  · simp [sbId, hs, ptrPack_ne_zero, sbA_pk] at hx
    subst hx
    exact ⟨by simp [hm], h1, h2, h3⟩

theorem sbA_slen {m : Mem} {pp pb : Nat} {V : PV} {acc : Bytes} (hB : BufAt m pp pb V acc) :
    V.slen = acc.length := by
  rcases hB with ⟨-, h, -, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, h, -⟩
  · simpa using h
  · exact h

/-- Postcondition of the reserve body (with the extra fact that a new scratch
    block is either the old one or was dead). -/
def sbA_RPost (m m' : Mem) (pp pb : Nat) (inp : Bytes) (V V' : PV) (acc : Bytes)
    (needed r : Nat) : Prop :=
  LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc ∧ BufOnly V V' ∧ V'.slen = V.slen ∧
  Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧
  ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ needed ≤ V'.scap)) ∧ BufFresh m m' V V'

theorem sbA_RPost_refl {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes}
    {needed r : Nat} (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hr : (r = 0 ∧ Low m V inp.length) ∨ (r = 1 ∧ needed ≤ V.scap)) : sbA_RPost m m pp pb inp V V acc needed r :=
  ⟨hC, hB, rfl, rfl, fun _ _ _ _ => rfl, fun _ h _ _ => h, hr, fun x hx h => absurd hx h, fun x hx h => absurd hx h⟩

def sbA_Vn (V : PV) (a nx nc : Nat) : PV :=
  { V with alloc := a, sbuf := ptrPack (.ptr nx 0), scap := nc }

theorem sbA_st (lc : Locals) (m : Mem) (pp nx nc dl : Nat) (V : PV) (hW : V.WF)
    (hm : m pp = some V.enc) (h0 : lc 0 = some (.ptr pp 0)) (h2 : lc 2 = some (.ptr nx 0))
    (h3 : lc 3 = some (.int IntTy.u64 nc)) (h4 : lc 4 = some (.int IntTy.u64 dl))
    (hnc : nc < 18446744073709551616) (hdl : dl < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ sbA_ST (.ret (some (.int IntTy.i32 1)))
      ⟨lc, m.upd pp (sbA_Vn V ((V.alloc + dl) % 18446744073709551616) nx nc).enc, false⟩ := by
  have ha := hW.2.2.2.2.2.2.2.1
  have e1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (sbA_ld64 56)) (.cast ⟨64, false⟩ (.var 4))))
      (.int IntTy.u64 ((V.alloc + dl) % 18446744073709551616)) :=
    aevCastU64 (EvE.bin (aevCastU64 (sbA_ld h0 hm (PV.fld_alloc hW)) ha)
      (aevCastU64 (EvE.var h4) hdl) (evalBin_add_u64' _ _ ha hdl)) (Nat.mod_lt _ (by decide))
  have s1 := exs_store_u64 h0 hm (o := 56) (by simp) e1
  rw [PV.splice_alloc] at s1
  generalize (V.alloc + dl) % 18446744073709551616 = a at s1 ⊢
  have hm1 : (m.upd pp { V with alloc := a }.enc) pp = some { V with alloc := a }.enc := by
    simp [Mem.upd]
  have s2 := exs_store_ptr h0 hm1 (o := 72) (by simp) (EvE.var h2)
  rw [PV.splice_sbuf, Mem.upd_upd] at s2
  have hm2 : (m.upd pp { { V with alloc := a } with sbuf := ptrPack (.ptr nx 0) }.enc) pp =
      some { { V with alloc := a } with sbuf := ptrPack (.ptr nx 0) }.enc := by simp [Mem.upd]
  have s3 := exs_store_u64 h0 hm2 (o := 88) (by simp) (EvE.var h3)
  rw [PV.splice_scap, Mem.upd_upd] at s3
  exact ExS.seq s1 (ExS.seq s2 (ExS.seq s3 (ExS.ret (EvE.const _))))


theorem sbA_meta_erase {m : Mem} {b : Nat} (hb : b ≠ allocMetaBlockId) :
    readAllocMeta (m.erase b) = readAllocMeta m := by
  simp [readAllocMeta, Mem.erase, Ne.symm hb]

theorem sbA_nbt (acc : Bytes) (nc : Nat) (h : acc.length < nc) :
    List.take (acc.length + 1) (acc ++ List.replicate (nc - acc.length) 0) = acc ++ [0] := by
  obtain ⟨j, hj⟩ : ∃ j, nc - acc.length = j + 1 := ⟨nc - acc.length - 1, by omega⟩
  rw [hj, List.replicate_succ, List.take_append]
  simp [List.take_of_length_le (by omega : acc.length ≤ acc.length + 1)]

theorem sbA_rpost_succ {m m3 : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {acc : Bytes}
    {needed nx rm nc a : Nat} {nb : Block}
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hfr : ∀ k, nx ≤ k → k ≠ allocMetaBlockId → m k = none)
    (hnx : nx < 4294967295) (hnc : nc < 18446744073709551616) (ha : a < 18446744073709551616)
    (hneed : needed ≤ nc) (h3nx : m3 nx = some nb) (hnbl : nb.length = nc)
    (hnbt : List.take (acc.length + 1) nb = acc ++ [0])
    (h3al : readAllocMeta m3 = some (nx + 1, rm))
    (h3o : ∀ x, x ≠ nx → x ≠ allocMetaBlockId → x ∉ sbId V → m3 x = m x)
    (h3old : ∀ x ∈ sbId V, x ≠ nx → m3 x = none)
    (hacc : a + rm ≤ V.tot ∧ V.tot < 18446744073709551616) :
    sbA_RPost m (m3.upd pp (sbA_Vn V a nx nc).enc) pp pb inp V (sbA_Vn V a nx nc) acc
      needed 1 := by
  obtain ⟨hpp, hW, hpbm, hppb, hppM, hpbM, hpbl, hinl, hAI⟩ := hC
  have hlive := sbA_live hB
  have hsl := sbA_slen hB
  have hnxM : nx ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
  have hmnx : m nx = none := hfr nx (Nat.le_refl _) hnxM
  have hlt : ∀ x, (m x).isSome → x ≠ allocMetaBlockId → x < nx := by
    intro x hx hxM; apply Nat.lt_of_not_le; intro h; rw [hfr x h hxM] at hx; simp at hx
  have hppnx : pp < nx := hlt pp (by simp [hpp]) hppM
  have hpbnx : pb < nx := hlt pb (by simp [hpbm]) hpbM
  have hppS : pp ∉ sbId V := fun h => (hlive pp h).2.1 rfl
  have hpbS : pb ∉ sbId V := fun h => (hlive pb h).2.2.1 rfl
  have hid : sbId (sbA_Vn V a nx nc) = [nx] := by
    simp [sbId, sbA_Vn, ptrPack_ne_zero, sbA_pk]
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := hW
  refine ⟨⟨by simp [Mem.upd], ?_, ?_, hppb, hppM, hpbM, hpbl, hinl, ?_⟩, ?_, rfl, rfl, ?_, ?_,
    Or.inr ⟨rfl, hneed⟩, ?_⟩
  · exact ⟨w1, w2, w3, w4, w5, w6, w7, ha, w9, ptrPack_lt2 hnx (by decide), w11, hnc, w13, w14⟩
  · simp only [Mem.upd, if_neg (fun h : pb = pp => hppb h.symm)]
    rw [h3o pb (by omega) hpbM hpbS]; exact hpbm
  · refine ⟨⟨nx + 1, rm, by rw [readAllocMeta_upd hppM]; exact h3al, by omega, fun k hk hkM => ?_⟩,
      fun a1 r1 h1 => by rw [readAllocMeta_upd hppM, h3al] at h1; cases h1; exact hacc⟩
    simp only [Mem.upd, if_neg (show k ≠ pp by omega)]
    by_cases hkS : k ∈ sbId V
    · exfalso; have h1 := hlive k hkS; have := hlt k h1.1 hkM; omega
    · rw [h3o k (by omega) hkM hkS]; exact hfr k (by omega) hkM
  · refine Or.inr ⟨nx, nb, rfl, hnx, ?_, by omega, by omega, hnxM, hnbl, hsl, hnbt⟩
    simp only [Mem.upd, if_neg (show nx ≠ pp by omega)]; exact h3nx
  · intro x hx hxM hxs
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxnx : x ≠ nx := by intro e; subst e; rw [hmnx] at hxs; simp at hxs
    simp only [Mem.upd, if_neg hx1]
    exact h3o x hxnx hxM hx2
  · intro x hx hxM hxs
    rw [hid] at hxs
    have hxnx : x ≠ nx := by simpa using hxs
    have hxpp : x ≠ pp := by intro e; subst e; rw [hpp] at hx; simp at hx
    have hxS : x ∉ sbId V := by
      intro h; have := (hlive x h).1; rw [hx] at this; simp at this
    simp only [Mem.upd, if_neg hxpp]
    rw [h3o x hxnx hxM hxS]; exact hx
  · refine ⟨fun x hx _ => ?_, fun x hx hx' => ?_⟩
    · rw [hid] at hx; simp at hx; subst hx; exact hmnx
    · rw [hid] at hx'
      have hxnx : x ≠ nx := by simpa using hx'
      simp only [Mem.upd, if_neg (fun e : x = pp => hppS (e ▸ hx))]
      exact h3old x hx hxnx

theorem sbA_tail (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes)
    (needed nc : Nat) (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (h0 : lc 0 = some (.ptr pp 0)) (h3 : lc 3 = some (.int IntTy.u64 nc))
    (h4 : lc 4 = some (.int IntTy.u64 (nc - V.scap)))
    (hnc : nc < 18446744073709551616) (hsc : V.scap < nc) (hneed : needed ≤ nc)
    (hrq : nc ≤ reqMax inp.length) :
    ∃ r lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ sbA_rtail (.ret (some (.int IntTy.i32 r)))
      ⟨lc', m', false⟩ ∧ sbA_RPost m m' pp pb inp V V' acc needed r := by
  have hC' := hC
  obtain ⟨hpp, hW, hpbm, hppb, hppM, hpbM, hpbl, hinl, ⟨nx, rm, hal, hnxle, hfr⟩, hAc⟩ := hC'
  obtain ⟨hAc1, hAc2⟩ := hAc nx rm hal
  have hstep := allocStep_meta (size := nc) hal hfr
  by_cases hf : nc > rm ∨ stackBlockBase ≤ nx
  · rw [if_pos hf] at hstep
    have ha := exs_alloc_dst (d := 2) (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3) hstep
    refine ⟨0, lc.upd 2 .null, m, V, ?_, sbA_RPost_refl hC hB (Or.inl ⟨rfl, Low.of_alloc hal hrq hf⟩)⟩
    unfold sbA_rtail
    exact ExS.seq ha (sbA_gret (evLnotNull (EvE.var (by simp [Locals.upd]))))
  · rw [if_neg hf] at hstep
    have hnx : nx < 4294967295 := by unfold stackBlockBase at hf; omega
    have hnxM : nx ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
    have hmnx : m nx = none := hfr nx (Nat.le_refl _) hnxM
    have hppnx : pp ≠ nx := by intro e; rw [e, hmnx] at hpp; cases hpp
    have hal' := readAllocMeta_lt hal
    have hhh : ExS Gen.prog ⟨lc, m, false⟩ (.alloc (some 2) (.var 3)) .normal
        ⟨lc.upd 2 (.ptr nx 0), (writeAllocMeta m (nx + 1) (rm - nc)).upd nx (List.replicate nc 0),
          false⟩ := exs_alloc_dst (d := 2) (EvE.var (s := ⟨lc, m, false⟩) (i := 3) h3) hstep
    generalize hm1 : (writeAllocMeta m (nx + 1) (rm - nc)).upd nx (List.replicate nc 0) = m1 at hhh
    have hm1o : ∀ x, x ≠ nx → x ≠ allocMetaBlockId → m1 x = m x := by
      intro x h1 h2; subst hm1; simp [Mem.upd, writeAllocMeta, h1, h2]
    have hm1nx : m1 nx = some (List.replicate nc 0) := by subst hm1; simp [Mem.upd]
    have hm1al : readAllocMeta m1 = some (nx + 1, rm - nc) := by
      subst hm1; rw [readAllocMeta_upd hnxM, readAllocMeta_write (by omega) (by omega)]
    have hm1pp : m1 pp = some V.enc := by rw [hm1o pp hppnx hppM]; exact hpp
    generalize hl2 : lc.upd 2 (.ptr nx 0) = l2 at hhh
    have k0 : l2 0 = some (.ptr pp 0) := by subst hl2; simp [Locals.upd, h0]
    have k2 : l2 2 = some (.ptr nx 0) := by subst hl2; simp [Locals.upd]
    have k3 : l2 3 = some (.int IntTy.u64 nc) := by subst hl2; simp [Locals.upd, h3]
    have k4 : l2 4 = some (.int IntTy.u64 (nc - V.scap)) := by subst hl2; simp [Locals.upd, h4]
    have hG3 : ExS Gen.prog ⟨l2, m1, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 2)) sbA_R0 .skip)
        .normal ⟨l2, m1, false⟩ :=
      ExS.ite (bc := false) (evLnotPtr (EvE.var k2)) (truthy_boolVal false) ExS.skip
    have hgt := aevGtU64 (sbA_ld (rr := false) k0 hm1pp (PV.fld_slen hW)) (sbA_c64 _ 0 (by decide))
      hW.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    have hsl := sbA_slen hB
    rcases hB with ⟨hsb0, hsl0, hsc0, rfl⟩ | ⟨sb, sblk, hsbuf, hsblt, hmsb, hsbpp, hsbpb, hsbM,
      hsbl, hsll, htk⟩
    · have hMC : ExS Gen.prog ⟨l2, m1, false⟩ sbA_MC .normal ⟨l2, m1, false⟩ :=
        ExS.ite (bc := false) (gcond' hgt (by omega)) (truthy_boolVal false) ExS.skip
      have hFR : ExS Gen.prog ⟨l2, m1, false⟩ sbA_FR .normal ⟨l2, m1, false⟩ := by
        have hf := PV.fld_sbuf hW
        rw [hsb0] at hf
        exact ExS.ite (bc := false) (evLoadNullAt (evField0 k0 hm1pp (by simp)) hm1pp hf) rfl
          ExS.skip
      have hST := sbA_st l2 m1 pp nx nc (nc - V.scap) V hW hm1pp k0 k2 k3 k4 hnc (by omega)
      refine ⟨1, l2, _, sbA_Vn V ((V.alloc + (nc - V.scap)) % 18446744073709551616) nx nc, ExS.seq hhh (ExS.seq hG3 (ExS.seq hMC (ExS.seq hFR hST))), ?_⟩
      refine sbA_rpost_succ hC (Or.inl ⟨hsb0, hsl0, hsc0, rfl⟩) hfr hnx hnc (Nat.mod_lt _ (by decide))
        hneed (nb := [] ++ List.replicate (nc - 0) 0) (by simpa using hm1nx) (by simp)
        (sbA_nbt [] nc (by simp; omega)) hm1al (fun x hx hxM _ => hm1o x hx hxM)
        (fun x hx => by simp [sbId, hsb0] at hx)
        ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, hAc2⟩
    · have hmsb' := hmsb
      have hsbnx : sb ≠ nx := by intro e; rw [e, hmnx] at hmsb'; cases hmsb'
      have hm1sb : m1 sb = some sblk := by rw [hm1o sb hsbnx hsbM]; exact hmsb
      have hlen := congrArg List.length htk
      simp only [List.length_take, List.length_append, List.length_singleton] at hlen
      have hacc : List.take acc.length sblk = acc := by
        have := congrArg (List.take acc.length) htk
        rw [List.take_take] at this
        simpa using this
      have hsid : sbId V = [sb] := by simp [sbId, hsbuf, ptrPack_ne_zero, sbA_pk]
      have hfs : Fld V.enc 72 (ptrPack (.ptr sb 0)) := by
        have hf := PV.fld_sbuf hW; rw [hsbuf] at hf; exact hf
      generalize hnb : acc ++ List.replicate (nc - acc.length) 0 = nb
      have hnbl : nb.length = nc := by subst hnb; simp; omega
      have hMC : ExS Gen.prog ⟨l2, m1, false⟩ sbA_MC .normal ⟨l2, m1.upd nx nb, false⟩ := by
        by_cases hpos : V.slen > 0
        · have hrd : readBytes m1 sb 0 V.slen = .ok acc := by
            simp only [readBytes, hm1sb]; rw [if_pos (by omega)]; simp [hsll, hacc]
          have hsp : splice (List.replicate nc 0) 0 acc = nb := by
            subst hnb; simp [splice, List.drop_replicate]
          refine ExS.ite (bc := true) (gcond hgt hpos) (truthy_boolVal true) ?_
          refine ExS.memcpy (EvE.var k2) (evLoadPtrK (evField0 k0 hm1pp (by simp)) hm1pp hfs hsblt
            (by decide)) (sbA_ld k0 hm1pp (PV.fld_slen hW)) rfl ?_
          simp only [memcpyMem, hsbnx.symm, false_and, if_false, hrd]
          rw [writeBytes_eq m1 nx 0 _ hm1nx acc (by simp; omega), hsp]
        · have hacc0 : acc = [] := by apply List.eq_nil_of_length_eq_zero; omega
          have : m1.upd nx nb = m1 := by
            apply Mem.upd_same_val; rw [hm1nx, ← hnb, hacc0]; simp
          rw [this]
          exact ExS.ite (bc := false) (gcond' hgt hpos) (truthy_boolVal false) ExS.skip
      have hm2pp : (m1.upd nx nb) pp = some V.enc := by simp [Mem.upd, hppnx, hm1pp]
      have hm2sb : (m1.upd nx nb) sb = some sblk := by simp [Mem.upd, hsbnx, hm1sb]
      have hFR : ExS Gen.prog ⟨l2, m1.upd nx nb, false⟩ sbA_FR .normal
          ⟨l2, (m1.upd nx nb).erase sb, false⟩ := by
        have hp := evLoadPtrK (rr := false) (evField0 k0 hm2pp (by simp)) hm2pp hfs hsblt (by decide)
        exact ExS.ite (bc := true) hp rfl (ExS.free hp (sbA_ld k0 hm2pp (PV.fld_scap hW)) rfl hsbM
          hm2sb hsbl)
      have hm3pp : ((m1.upd nx nb).erase sb) pp = some V.enc := by
        simp [Mem.erase, Ne.symm hsbpp, hm2pp]
      have hST := sbA_st l2 _ pp nx nc (nc - V.scap) V hW hm3pp k0 k2 k3 k4 hnc (by omega)
      refine ⟨1, l2, _, sbA_Vn V ((V.alloc + (nc - V.scap)) % 18446744073709551616) nx nc, ExS.seq hhh (ExS.seq hG3 (ExS.seq hMC (ExS.seq hFR hST))), ?_⟩
      refine sbA_rpost_succ hC (Or.inr ⟨sb, sblk, hsbuf, hsblt, hmsb, hsbpp, hsbpb, hsbM, hsbl, hsll,
        htk⟩) hfr hnx hnc (Nat.mod_lt _ (by decide)) hneed (rm := rm - nc) ?_ hnbl ?_ ?_ ?_ ?_
        ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, hAc2⟩
      · simp [Mem.erase, Mem.upd, hsbnx.symm]
      · rw [← hnb]; exact sbA_nbt acc nc (by omega)
      · rw [sbA_meta_erase hsbM, readAllocMeta_upd hnxM, hm1al]
      · intro x hx hxM hxS
        rw [hsid] at hxS
        have hxsb : x ≠ sb := by simpa using hxS
        simp only [Mem.erase, Mem.upd, if_neg hxsb, if_neg hx]
        exact hm1o x hx hxM
      · intro x hx _
        rw [hsid] at hx
        simp at hx; subst hx; simp [Mem.erase]


theorem sbA_reserve_body (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV)
    (acc : Bytes) (needed : Nat) (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hnN : needed ≤ inp.length + 5) (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.int IntTy.u64 needed)) :
    ∃ r lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__sbuf_reserve.body
      (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧ sbA_RPost m m' pp pb inp V V' acc needed r := by
  have hW := hC.2.1
  have hpp := hC.1
  have hAV := hC.2.2.2.2.2.2.2.2
  have hn : needed < 18446744073709551616 := by have := hC.2.2.2.2.2.2.2.1; omega
  have wsc : V.scap < 18446744073709551616 := hW.2.2.2.2.2.2.2.2.2.2.2.1
  have wmx : V.maxs < 18446744073709551616 := hW.2.2.2.2.2.1
  have wbd : V.bud < 18446744073709551616 := hW.2.2.2.2.1
  have wal : V.alloc < 18446744073709551616 := hW.2.2.2.2.2.2.2.1
  rw [sbA_res_eq]
  have hle := EvE.bin (op := .le) (t := some ⟨64, false⟩) (EvE.var (s := ⟨lc, m, false⟩) (i := 1) h1)
    (sbA_ld h0 hpp (PV.fld_scap hW)) (evalBin_le_u64 needed V.scap hn wsc)
  by_cases hns : needed ≤ V.scap
  · exact ⟨1, lc, m, V, ExS.seq_ret (ExS.ite (bc := true) (gcond hle hns) (truthy_boolVal true)
      (ExS.ret (EvE.const _))), sbA_RPost_refl hC hB (Or.inr ⟨rfl, hns⟩)⟩
  have g0 : ExS Gen.prog ⟨lc, m, false⟩ (.ite (.bin .le (some ⟨64, false⟩) (.var 1) (sbA_ld64 88))
      sbA_R1 .skip) .normal ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) (gcond' hle hns) (truthy_boolVal false) ExS.skip
  have hcond : EvE Gen.prog ⟨lc, m, false⟩ (.cond (.bin .gt (some ⟨64, false⟩) (sbA_ld64 88)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (sbA_ld64 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 8))))
      (.int IntTy.u64 (if V.scap > 0 then V.scap else 8)) := by
    have hg := aevGtU64 (sbA_ld (rr := false) h0 hpp (PV.fld_scap hW)) (sbA_c64 _ 0 (by decide)) wsc (by decide)
    refine EvE.cond hg (truthy_boolVal _) ?_
    by_cases h : V.scap > 0
    · simp only [h, decide_true, if_true]; exact sbA_ld h0 hpp (PV.fld_scap hW)
    · simp only [h, decide_false, if_false]; exact sbA_c64 _ 8 (by decide)
  generalize hnc0 : (if V.scap > 0 then V.scap else 8) = nc0 at hcond
  have hnc0p : 0 < nc0 := by subst hnc0; split <;> omega
  have hnc0l : nc0 < 18446744073709551616 := by subst hnc0; split <;> omega
  have hnc0s : V.scap ≤ nc0 := by subst hnc0; split <;> omega
  have hs3 := ExS.set (i := 3) hcond
  obtain ⟨nc, hlp, hneed, hle0, hnc, hncq⟩ := sbA_loop m needed hn (needed - nc0) nc0
    (lc.upd 3 (.int IntTy.u64 nc0)) (Nat.le_refl _) hnc0p hnc0l (by simp [Locals.upd, h1])
    (by simp [Locals.upd])
  rw [Locals.upd_upd_same] at hlp
  have hsc : V.scap < nc := by omega
  have hrq : nc ≤ reqMax inp.length := by
    have : nc0 ≤ needed + 8 := by rw [← hnc0]; split <;> omega
    unfold reqMax; omega
  have k0 : (lc.upd 3 (.int IntTy.u64 nc)) 0 = some (.ptr pp 0) := by simp [Locals.upd, h0]
  have hs4 := ExS.set (i := 4) (aevSubU64 (EvE.var (s := ⟨lc.upd 3 (.int IntTy.u64 nc), m, false⟩)
    (i := 3) (by simp [Locals.upd])) (sbA_ld k0 hpp (PV.fld_scap hW)) hnc wsc (by omega))
  generalize hl5 : (lc.upd 3 (.int IntTy.u64 nc)).upd 4 (.int IntTy.u64 (nc - V.scap)) = l5 at hs4
  have j0 : l5 0 = some (.ptr pp 0) := by subst hl5; simp [Locals.upd, h0]
  have j3 : l5 3 = some (.int IntTy.u64 nc) := by subst hl5; simp [Locals.upd]
  have j4 : l5 4 = some (.int IntTy.u64 (nc - V.scap)) := by subst hl5; simp [Locals.upd]
  have pre : ∀ st o s', ExS Gen.prog ⟨l5, m, false⟩ st o s' → ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.ite (.bin .le (some ⟨64, false⟩) (.var 1) (sbA_ld64 88)) sbA_R1 .skip)
      (.seq (.set 3 (.cond (.bin .gt (some ⟨64, false⟩) (sbA_ld64 88)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (sbA_ld64 88) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 8)))))
      (.seq Gen.tg3json__sbuf_reserve_loop0
      (.seq (.set 4 (.bin .sub (some ⟨64, false⟩) (.var 3) (sbA_ld64 88))) st)))) o s' :=
    fun st o s' h => ExS.seq g0 (ExS.seq hs3 (ExS.seq hlp (ExS.seq hs4 h)))
  have hg1 := evLandU64 (sbA_ld (rr := false) j0 hpp (PV.fld_maxs hW))
    (aevGtU64 (EvE.var (s := ⟨l5, m, false⟩) (i := 3) j3) (sbA_ld j0 hpp (PV.fld_maxs hW)) hnc wmx)
  cases hb1 : (decide (V.maxs ≠ 0) && decide (nc > V.maxs))
  · rw [hb1] at hg1
    have hdl : nc - V.scap < 18446744073709551616 := by omega
    have hsub := EvE.bin (op := .sub) (t := some ⟨64, false⟩) (sbA_ld (rr := false) j0 hpp
      (PV.fld_bud hW)) (EvE.var (s := ⟨l5, m, false⟩) (i := 4) j4) (evalBin_sub_u64 _ _ wbd hdl)
    have hw : (if nc - V.scap ≤ V.bud then V.bud - (nc - V.scap) else
        V.bud + 18446744073709551616 - (nc - V.scap)) < 18446744073709551616 := by split <;> omega
    have hg2 := evLandU64 (sbA_ld (rr := false) j0 hpp (PV.fld_bud hW)) (sbA_lor
      (aevGtU64 (EvE.var (s := ⟨l5, m, false⟩) (i := 4) j4) (sbA_ld j0 hpp (PV.fld_bud hW)) hdl wbd)
      (aevGtU64 (sbA_ld j0 hpp (PV.fld_alloc hW)) hsub wal hw))
    generalize hb2 : (decide (V.bud ≠ 0) && (decide (nc - V.scap > V.bud) || decide (V.alloc > _))) = b2
      at hg2
    cases b2
    · obtain ⟨r, lc', m', V', hx, hpost⟩ := sbA_tail l5 m pp pb inp V acc needed nc hC hB j0 j3 j4
        hnc hsc hneed hrq
      exact ⟨r, lc', m', V', pre _ _ _ (sbA_gskip hg1 (sbA_gskip hg2 hx)), hpost⟩
    · exact ⟨0, l5, m, V, pre _ _ _ (sbA_gskip hg1 (sbA_gret hg2)),
        sbA_RPost_refl hC hB (Or.inl ⟨rfl, by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb2
          refine Low.of_bud hAV (sz := nc - V.scap) (by omega) hb2.1 ?_
          rcases hb2.2 with h | h
          · exact Or.inl h
          · by_cases hc : nc - V.scap ≤ V.bud
            · rw [if_pos hc] at h; exact Or.inr h
            · exact Or.inl (by omega)⟩)⟩
  · rw [hb1] at hg1
    exact ⟨0, l5, m, V, pre _ _ _ (sbA_gret hg1), sbA_RPost_refl hC hB (Or.inl ⟨rfl, by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
      exact Low.of_max hAV hrq hb1.1 hb1.2⟩)⟩

theorem sbA_reserve_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (needed : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hn : needed ≤ inp.length + 5)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .int IntTy.u64 needed]) :
    ∃ r m' V', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 75 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧ sbA_RPost m m' pp pb inp V V' acc needed r := by
  obtain ⟨r, lc', m', V', hx, hp⟩ := sbA_reserve_body
    (frameLocals [0, 1] [.ptr pp 0, .int IntTy.u64 needed]) m pp pb inp V acc needed hC hB hn
    rfl rfl
  exact ⟨r, m', V', ExS.call_dst (fn := Gen.tg3json__sbuf_reserve) hargs rfl rfl hx, hp⟩

theorem sbuf_reserve_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (needed : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hn : needed ≤ inp.length + 5)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .int IntTy.u64 needed]) :
    ∃ r m' V', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 75 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc ∧ BufOnly V V' ∧ V'.slen = V.slen ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ needed ≤ V'.scap)) := by
  obtain ⟨r, m', V', hx, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    sbA_reserve_call lc m d args pp pb inp V acc needed hC hB hn hargs
  exact ⟨r, m', V', hx, h1, h2, h3, h4, h5, h6, h8, h7⟩


/-! ### Writing into the scratch buffer -/

def sbA_at (idx : Expr) : Expr := .index (.load .ptr (.field (.var 0) 72)) idx 1
def sbA_need (j : Nat) : Expr := .bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
  (sbA_ld64 80) (.var j)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
def sbA_slenUp (j : Nat) : Stmt := .store (.int ⟨64, false⟩) (.field (.var 0) 80) (.cast ⟨64, false⟩
  (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (sbA_ld64 80)) (.cast ⟨64, false⟩ (.var j))))
def sbA_nul : Stmt := .store (.int ⟨8, true⟩) (sbA_at (sbA_ld64 80))
  (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))

theorem sbA_WF_slen {V : PV} (hW : V.WF) {x : Nat} (h : x < 18446744073709551616) :
    ({ V with slen := x } : PV).WF := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ := hW
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, h, w12, w13, w14⟩

theorem sbA_at_ev {lc : Locals} {m : Mem} {pp sb i : Nat} {V : PV} {blk : Block} {e : Expr}
    (hW : V.WF) (hm : m pp = some V.enc) (h0 : lc 0 = some (.ptr pp 0))
    (hsbuf : V.sbuf = ptrPack (.ptr sb 0)) (hsblt : sb < 4294967295) (hmsb : m sb = some blk)
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 i)) (hi : i ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (sbA_at e) (.ptr sb i) := by
  have hf := PV.fld_sbuf hW
  rw [hsbuf] at hf
  refine EvE.index (evLoadPtrK (evField0 h0 hm (by simp)) hm hf hsblt (by decide)) he ?_
  simp [IntTy.u64, ptrAddN, hmsb]; omega

theorem sbA_mem_eq (m : Mem) {sb pp : Nat} (B X Y : Block) (h : sb ≠ pp) :
    ((m.upd sb B).upd pp X).upd sb Y = (m.upd pp X).upd sb Y := by
  funext x; simp only [Mem.upd]
  by_cases h1 : x = sb
  · simp [h1]
  · simp [h1]

theorem sbA_fin (lc : Locals) (m : Mem) (pp sb j k : Nat) (V : PV) (blk : Block) (hW : V.WF)
    (hm : m pp = some V.enc) (h0 : lc 0 = some (.ptr pp 0)) (hj : lc j = some (.int IntTy.u64 k))
    (hsbuf : V.sbuf = ptrPack (.ptr sb 0)) (hsblt : sb < 4294967295) (hmsb : m sb = some blk)
    (hsbpp : sb ≠ pp) (hfit : V.slen + k < blk.length)
    (hfit2 : V.slen + k < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩ (.seq (sbA_slenUp j) (.seq sbA_nul sbA_R1))
      (.ret (some (.int IntTy.i32 1)))
      ⟨lc, (m.upd pp { V with slen := V.slen + k }.enc).upd sb (splice blk (V.slen + k) [0]),
        false⟩ := by
  have ws : V.slen < 18446744073709551616 := hW.2.2.2.2.2.2.2.2.2.2.1
  have hk : k < 18446744073709551616 := by omega
  have e1 : EvE Gen.prog ⟨lc, m, false⟩ (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (sbA_ld64 80)) (.cast ⟨64, false⟩ (.var j))))
      (.int IntTy.u64 (V.slen + k)) :=
    aevCastU64 (aevAddU64 (aevCastU64 (sbA_ld h0 hm (PV.fld_slen hW)) ws)
      (aevCastU64 (EvE.var hj) hk) ws hk hfit2) hfit2
  have s1 := exs_store_u64 h0 hm (o := 80) (by simp) e1
  rw [PV.splice_slen] at s1
  have hW2 := sbA_WF_slen hW hfit2
  have hm2 : (m.upd pp { V with slen := V.slen + k }.enc) pp =
      some { V with slen := V.slen + k }.enc := by simp [Mem.upd]
  have hm2sb : (m.upd pp { V with slen := V.slen + k }.enc) sb = some blk := by
    simp [Mem.upd, hsbpp, hmsb]
  have hidx := sbA_at_ev (lc := lc) (i := V.slen + k) hW2 hm2 h0 hsbuf hsblt hm2sb
    (sbA_ld h0 hm2 (PV.fld_slen hW2)) (by omega)
  have s2 := ExS.store (ty := .int ⟨8, true⟩) hidx (EvE.cast (EvE.const _) evalCast_i8_i32_zero) rfl
    (store_i8_byte _ sb (V.slen + k) blk hm2sb 0 hfit (by decide))
  exact ExS.seq s1 (ExS.seq s2 (ExS.ret (EvE.const _)))

theorem sbA_AI_upd {m : Mem} {b : Nat} {blk : Block} (h : AllocInv m) (hb : (m b).isSome)
    (hbM : b ≠ allocMetaBlockId) : AllocInv (m.upd b blk) := by
  obtain ⟨nx, rm, hal, hle, hfr⟩ := h
  refine ⟨nx, rm, by rw [readAllocMeta_upd hbM]; exact hal, hle, fun k hk hkM => ?_⟩
  have hkb : k ≠ b := by intro e; subst e; rw [hfr k hk hkM] at hb; simp at hb
  simp only [Mem.upd, if_neg hkb]; exact hfr k hk hkM

theorem sbA_AV_upd {m : Mem} {b : Nat} {blk : Block} {V V' : PV} (h : AllocV m V)
    (hb : (m b).isSome) (hbM : b ≠ allocMetaBlockId) (ha : V'.alloc = V.alloc := by rfl)
    (ht : V'.tot = V.tot := by rfl) : AllocV (m.upd b blk) V' :=
  h.congr (sbA_AI_upd h.1 hb hbM) (readAllocMeta_upd hbM) ha ht

theorem sbA_BufOnly_slen {V V1 : PV} (h : BufOnly V V1) (x : Nat) :
    BufOnly V { V1 with slen := x } := by
  cases V; cases V1
  simp only [BufOnly, PV.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h9 h13 h14 h15
  simp

theorem sbA_take_splice (acc bs : Bytes) (blk : Block) (htk : List.take (acc.length + 1) blk = acc ++ [0])
    (hfit : acc.length + bs.length + 1 ≤ blk.length) :
    List.take ((acc ++ bs).length + 1) (splice blk acc.length (bs ++ [0])) = acc ++ bs ++ [0] := by
  have hacc : List.take acc.length blk = acc := by
    have := congrArg (List.take acc.length) htk
    rw [List.take_take] at this
    simpa using this
  simp only [splice, hacc]
  have : (acc ++ bs).length + 1 = (acc ++ (bs ++ [0])).length := by simp; omega
  rw [this, List.take_left]
  simp

/-- Success postcondition shared by `append` and `put`. -/
theorem sbA_wpost {m m1 : Mem} {pp pb : Nat} {inp : Bytes} {V V1 : PV} {acc bs : Bytes}
    {needed sb : Nat} {blk : Block}
    (hR : sbA_RPost m m1 pp pb inp V V1 acc needed 1)
    (hsbuf : V1.sbuf = ptrPack (.ptr sb 0)) (hm1sb : m1 sb = some blk) (hsbpp : sb ≠ pp)
    (hsbpb : sb ≠ pb) (hsbM : sb ≠ allocMetaBlockId) (hsblt : sb < 4294967295)
    (hbl : blk.length = V1.scap) (hsl : V1.slen = acc.length)
    (htk : List.take (acc.length + 1) blk = acc ++ [0])
    (hfit : acc.length + bs.length + 1 ≤ V1.scap) (hmpp : (m pp).isSome) :
    LexCtx ((m1.upd pp { V1 with slen := acc.length + bs.length }.enc).upd sb
        (splice blk acc.length (bs ++ [0]))) pp pb inp { V1 with slen := acc.length + bs.length } ∧
      BufAt ((m1.upd pp { V1 with slen := acc.length + bs.length }.enc).upd sb
        (splice blk acc.length (bs ++ [0]))) pp pb { V1 with slen := acc.length + bs.length }
        (acc ++ bs) ∧
      BufOnly V { V1 with slen := acc.length + bs.length } ∧
      Keep m ((m1.upd pp { V1 with slen := acc.length + bs.length }.enc).upd sb
        (splice blk acc.length (bs ++ [0]))) (pp :: sbId V) ∧
      NoNew m ((m1.upd pp { V1 with slen := acc.length + bs.length }.enc).upd sb
        (splice blk acc.length (bs ++ [0]))) (sbId { V1 with slen := acc.length + bs.length }) ∧
      BufFresh m ((m1.upd pp { V1 with slen := acc.length + bs.length }.enc).upd sb
        (splice blk acc.length (bs ++ [0]))) V { V1 with slen := acc.length + bs.length } := by
  obtain ⟨⟨hpp, hW, hpbm, hppb, hppM, hpbM, hpbl, hinl, hAI⟩, hB1, hBO, hsl1, hK, hNN, -, hX1, hX2⟩ := hR
  have hX : ∀ x ∈ sbId V1, x ∈ sbId V ∨ m x = none := fun x hx => by
    by_cases h : x ∈ sbId V
    · exact Or.inl h
    · exact Or.inr (hX1 x hx h)
  have wsc : V1.scap < 18446744073709551616 := hW.2.2.2.2.2.2.2.2.2.2.2.1
  have hsid : sbId V1 = [sb] := by simp [sbId, hsbuf, ptrPack_ne_zero, sbA_pk]
  have hl3 : acc.length + (bs ++ [0]).length ≤ blk.length := by simp; omega
  have hW' := sbA_WF_slen hW (x := acc.length + bs.length) (by omega)
  refine ⟨⟨by simp [Mem.upd, hsbpp.symm], hW', ?_, hppb, hppM, hpbM, hpbl, hinl, ?_⟩, ?_,
    sbA_BufOnly_slen hBO _, ?_, ?_, ?_, ?_⟩
  · simp [Mem.upd, hsbpb.symm, hppb.symm, hpbm]
  · exact sbA_AV_upd (V := V1) (sbA_AV_upd hAI (by simp [hpp]) hppM) (by simp [Mem.upd, hsbpp, hm1sb]) hsbM
  · refine Or.inr ⟨sb, splice blk acc.length (bs ++ [0]), hsbuf, hsblt, by simp [Mem.upd], hsbpp,
      hsbpb, hsbM, by rw [splice_length _ _ _ hl3, hbl], by simp, sbA_take_splice acc bs blk htk
      (by omega)⟩
  · intro x hx hxM hxs
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxsb : x ≠ sb := by
      intro e; subst e
      rcases hX x (by simp [hsid]) with h | h
      · exact hx2 h
      · rw [h] at hxs; simp at hxs
    simp only [Mem.upd, if_neg hxsb, if_neg hx1]
    exact hK x (by simp [hx1, hx2]) hxM hxs
  · intro x hx hxM hxs
    have hxs' : x ∉ sbId V1 := by simpa [sbId] using hxs
    have hxsb : x ≠ sb := by intro e; subst e; exact hxs' (by simp [hsid])
    have hxpp : x ≠ pp := by
      intro e; subst e; rw [hx] at hmpp; simp at hmpp
    simp only [Mem.upd, if_neg hxsb, if_neg hxpp]
    exact hNN x hx hxM hxs'
  · intro x hx hx'
    exact hX1 x (by simpa [sbId] using hx) hx'
  · intro x hx hx'
    have hx1 : x ∉ sbId V1 := by simpa [sbId] using hx'
    have h1 := hX2 x hx hx1
    have hxsb : x ≠ sb := by intro e; subst e; exact hx1 (by simp [hsid])
    have hxpp : x ≠ pp := by intro e; subst e; rw [hpp] at h1; cases h1
    simp only [Mem.upd, if_neg hxsb, if_neg hxpp]; exact h1


/-! ### `tg3json__sbuf_append` (76) -/

theorem sbA_app_eq : Gen.tg3json__sbuf_append.body =
    .seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      sbA_R1 .skip)
    (.seq (.call (some 3) 75 [.var 0, sbA_need 2])
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 3)) sbA_R0 .skip)
    (.seq (.memcpy (sbA_at (sbA_ld64 80)) (.var 1) (.var 2))
    (.seq (sbA_slenUp 2) (.seq sbA_nul sbA_R1))))) := by
  simp only [Gen.tg3json__sbuf_append, sbA_need, sbA_at, sbA_slenUp, sbA_nul, sbA_ld64, sbA_R0, sbA_R1]

theorem sbA_needArgs {lc : Locals} {m : Mem} {pp j k : Nat} {V : PV} (hW : V.WF)
    (hm : m pp = some V.enc) (h0 : lc 0 = some (.ptr pp 0)) (hj : lc j = some (.int IntTy.u64 k))
    (hov : V.slen + k + 1 < 18446744073709551616) :
    EvArgs Gen.prog ⟨lc, m, false⟩ [.var 0, sbA_need j] [.ptr pp 0, .int IntTy.u64 (V.slen + k + 1)] :=
  EvArgs.cons (EvE.var h0) (EvArgs.cons (aevAddU64 (aevAddU64 (sbA_ld h0 hm (PV.fld_slen hW))
    (EvE.var hj) (by omega) (by omega) (by omega)) (sbA_c64 _ 1 (by decide)) (by omega) (by decide)
    hov) EvArgs.nil)

theorem sbA_append_body (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes)
    (s len : Nat) (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hs : s + len ≤ inp.length) (hov : acc.length + len ≤ inp.length)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.ptr pb s))
    (h2 : lc 2 = some (.int IntTy.u64 len)) :
    ∃ r lc' m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__sbuf_append.body
        (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ List.take len (List.drop s inp))) := by
  have hpp := hC.1
  have hW := hC.2.1
  have hsl := sbA_slen hB
  have hinl := hC.2.2.2.2.2.2.2.1
  rw [sbA_app_eq]
  have heq := EvE.bin (op := .eq) (t := some ⟨64, false⟩) (EvE.var (s := ⟨lc, m, false⟩) (i := 2) h2)
    (sbA_c64 _ 0 (by decide)) (evalBin_eq_u64_lit len 0 (by omega) (by decide))
  by_cases hl0 : len = 0
  · refine ⟨1, lc, m, V, acc, ExS.seq_ret (ExS.ite (bc := true) (gcond heq hl0) (truthy_boolVal true)
      (ExS.ret (EvE.const _))), hC, hB, rfl, fun _ _ _ _ => rfl, fun _ h _ _ => h,
      ⟨fun x hx h => absurd hx h, fun x hx h => absurd hx h⟩, Or.inr ⟨rfl, by simp [hl0]⟩⟩
  have g0 := ExS.ite (bc := false) (gcond' heq hl0) (truthy_boolVal false) (ExS.skip (s := ⟨lc, m, false⟩))
    (a := sbA_R1) (p := Gen.prog)
  have hargs := sbA_needArgs hW hpp h0 h2 (by omega)
  rw [hsl] at hargs
  obtain ⟨r1, m1, V1, hx, hR⟩ := sbA_reserve_call lc m 3 _ pp pb inp V acc (acc.length + len + 1)
    hC hB (by omega) hargs
  have hR' := hR
  obtain ⟨hC1, hB1, hBO1, hsl1, hK1, hNN1, hr1, hX1⟩ := hR'
  have k0 : (lc.upd 3 (.int IntTy.i32 r1)) 0 = some (.ptr pp 0) := by simp [Locals.upd, h0]
  have k1 : (lc.upd 3 (.int IntTy.i32 r1)) 1 = some (.ptr pb s) := by simp [Locals.upd, h1]
  have k2 : (lc.upd 3 (.int IntTy.i32 r1)) 2 = some (.int IntTy.u64 len) := by simp [Locals.upd, h2]
  have k3 : (lc.upd 3 (.int IntTy.i32 r1)) 3 = some (.int IntTy.i32 r1) := by simp [Locals.upd]
  rcases hr1 with ⟨rfl, hlow⟩ | ⟨rfl, hneed⟩
  · exact ⟨0, _, m1, V1, acc, ExS.seq g0 (ExS.seq hx (sbA_gret (EvE.un (EvE.var k3) rfl))),
      hC1, hB1, hBO1, hK1, hNN1, hX1, Or.inl ⟨rfl, hlow⟩⟩
  rcases hB1 with ⟨-, -, hsc0, -⟩ | ⟨sb, blk, hsbuf, hsblt, hm1sb, hsbpp, hsbpb, hsbM, hbl, hsl1',
    htk⟩
  · exfalso; omega
  have hm1pp := hC1.1
  have hW1 := hC1.2.1
  have hm1pb := hC1.2.2.1
  have hsl0 := sbA_ld (rr := false) k0 hm1pp (PV.fld_slen hW1)
  rw [hsl1'] at hsl0
  have hdst := sbA_at_ev hW1 hm1pp k0 hsbuf hsblt hm1sb hsl0 (by omega)
  generalize hbs : List.take len (List.drop s inp) = bytes
  have hbsl : bytes.length = len := by subst hbs; simp; omega
  have hrd : readBytes m1 pb s len = .ok bytes := by
    simp only [readBytes, hm1pb]; rw [if_pos hs, hbs]
  have hmc : memcpyMem m1 (.ptr sb acc.length) (.ptr pb s) len =
      .ok (m1.upd sb (splice blk acc.length bytes)) := by
    simp only [memcpyMem, hsbpb, false_and, if_false, hrd]
    exact writeBytes_eq m1 sb acc.length blk hm1sb bytes (by omega)
  have hmcS := ExS.memcpy hdst (EvE.var (s := ⟨lc.upd 3 (.int IntTy.i32 1), m1, false⟩) (i := 1) k1)
    (EvE.var (s := ⟨lc.upd 3 (.int IntTy.i32 1), m1, false⟩) (i := 2) k2) rfl hmc
  have hl3 : acc.length + bytes.length ≤ blk.length := by omega
  have hBl : (splice blk acc.length bytes).length = blk.length := splice_length _ _ _ hl3
  have hm2pp : (m1.upd sb (splice blk acc.length bytes)) pp = some V1.enc := by
    simp [Mem.upd, hsbpp.symm, hm1pp]
  have hm2sb : (m1.upd sb (splice blk acc.length bytes)) sb = some (splice blk acc.length bytes) := by
    simp [Mem.upd]
  have fin := sbA_fin _ _ pp sb 2 len V1 _ hW1 hm2pp k0 k2 hsbuf hsblt hm2sb hsbpp
    (by rw [hBl]; omega) (by omega)
  rw [show V1.slen + len = acc.length + bytes.length by omega,
    splice_append blk acc.length bytes [0] (by simp; omega), sbA_mem_eq _ _ _ _ hsbpp] at fin
  have wp := sbA_wpost (bs := bytes) hR hsbuf hm1sb hsbpp hsbpb hsbM hsblt hbl hsl1' htk
    (by omega) (by simp [hpp])
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := wp
  exact ⟨1, _, _, _, acc ++ bytes, ExS.seq g0 (ExS.seq hx (ExS.seq (ExS.ite (bc := false)
    (EvE.un (EvE.var k3) rfl) (truthy_boolVal false) ExS.skip) (ExS.seq hmcS fin))),
    w1, w2, w3, w4, w5, w6, Or.inr ⟨rfl, rfl⟩⟩

theorem sbuf_append_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (s len : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hs : s + len ≤ inp.length) (hov : acc.length + len ≤ inp.length)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .ptr pb s, .int IntTy.u64 len]) :
    ∃ r m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 76 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ List.take len (List.drop s inp))) := by
  obtain ⟨r, lc', m', V', acc', hx, hp⟩ := sbA_append_body
    (frameLocals [0, 1, 2] [.ptr pp 0, .ptr pb s, .int IntTy.u64 len]) m pp pb inp V acc s len
    hC hB hs hov rfl rfl rfl
  exact ⟨r, m', V', acc', ExS.call_dst (fn := Gen.tg3json__sbuf_append) hargs rfl rfl hx, hp⟩


/-! ### `tg3json__sbuf_put` (77) -/

def sbA_byte (i : Nat) : Expr := .cast ⟨8, true⟩ (.cast ⟨8, false⟩ (.var i))
def sbA_opt (j i : Nat) : Stmt :=
  .ite (.bin .gt (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ j))))
    (.store (.int ⟨8, true⟩) (sbA_at (.bin .add (some ⟨64, false⟩) (sbA_ld64 80)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ j))))) (sbA_byte i)) .skip

theorem sbA_put_eq : Gen.tg3json__sbuf_put.body =
    .seq (.call (some 6) 75 [.var 0, sbA_need 5])
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) sbA_R0 .skip)
    (.seq (.store (.int ⟨8, true⟩) (sbA_at (sbA_ld64 80)) (sbA_byte 1))
    (.seq (sbA_opt 1 2) (.seq (sbA_opt 2 3) (.seq (sbA_opt 3 4)
    (.seq (sbA_slenUp 5) (.seq sbA_nul sbA_R1))))))) := by
  simp only [Gen.tg3json__sbuf_put, sbA_need, sbA_at, sbA_slenUp, sbA_nul, sbA_ld64, sbA_R0, sbA_R1,
    sbA_byte, sbA_opt]

theorem sbA_byte_ev {lc : Locals} {m : Mem} {i b : Nat} (h : lc i = some (.int IntTy.u32 b)) :
    EvE Gen.prog ⟨lc, m, false⟩ (sbA_byte i) (.int IntTy.i8 (b % 256)) :=
  EvE.cast (EvE.cast (EvE.var h) (evalCast_u8_u32 b))
    (by simp [evalCast, IntTy.u8, IntTy.i8, IntTy.modulus])

theorem sbA_toU8 (b : Nat) : (b % 256).toUInt8 = UInt8.ofNat b := by
  apply UInt8.toNat.inj; simp [Nat.toUInt8]

/-- Store byte `b` (local `i`) at `sbuf[slen + j]`, given the address. -/
theorem sbA_store_byte {lc : Locals} {m : Mem} {sb o i b : Nat} {blk : Block} {a : Expr}
    (ha : EvE Gen.prog ⟨lc, m, false⟩ (sbA_at a) (.ptr sb o)) (hi : lc i = some (.int IntTy.u32 b))
    (hmsb : m sb = some blk) (ho : o < blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int ⟨8, true⟩) (sbA_at a) (sbA_byte i)) .normal
      ⟨lc, m.upd sb (splice blk o [UInt8.ofNat b]), false⟩ := by
  have := ExS.store (ty := .int ⟨8, true⟩) ha (sbA_byte_ev (m := m) hi) rfl
    (store_i8_byte m sb o blk hmsb (b % 256) ho (Nat.mod_lt _ (by decide)))
  rwa [sbA_toU8] at this

theorem sbA_opt_ev (lc : Locals) (m1 : Mem) (pp sb : Nat) (V : PV) (blk : Block) (L : List UInt8)
    (n j i b : Nat) (hW : V.WF) (hm : m1 pp = some V.enc) (h0 : lc 0 = some (.ptr pp 0))
    (h5 : lc 5 = some (.int IntTy.u64 n)) (hi : lc i = some (.int IntTy.u32 b))
    (hsbuf : V.sbuf = ptrPack (.ptr sb 0)) (hsblt : sb < 4294967295) (hmsb : m1 sb = some blk)
    (hsbpp : sb ≠ pp) (hL : L.length = 4) (hLj : L[j]? = some (UInt8.ofNat b)) (hj : j < 4)
    (hn : n < 18446744073709551616) (hfit : V.slen + n + 1 ≤ blk.length)
    (hfit2 : V.slen + 4 < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m1.upd sb (splice blk V.slen (L.take (min n j))), false⟩ (sbA_opt j i) .normal
      ⟨lc, m1.upd sb (splice blk V.slen (L.take (min n (j + 1)))), false⟩ := by
  generalize hmc : m1.upd sb (splice blk V.slen (L.take (min n j))) = mc
  have hmcpp : mc pp = some V.enc := by subst hmc; simp [Mem.upd, hsbpp.symm, hm]
  have hgt := aevGtU64 (EvE.var (s := ⟨lc, mc, false⟩) (i := 5) h5) (sbA_c64 _ j (by omega)) hn
    (by omega)
  by_cases hnj : n > j
  · have hmin1 : min n j = j := by omega
    have hmin2 : min n (j + 1) = j + 1 := by omega
    rw [hmin1] at hmc; rw [hmin2]
    have htl : (L.take j).length = j := by simp; omega
    have hl3 : V.slen + (L.take j).length ≤ blk.length := by omega
    have hmcsb : mc sb = some (splice blk V.slen (L.take j)) := by subst hmc; simp [Mem.upd]
    have hBl : (splice blk V.slen (L.take j)).length = blk.length := splice_length _ _ _ hl3
    have hadd := aevAddU64 (sbA_ld (rr := false) (m := mc) h0 hmcpp (PV.fld_slen hW))
      (sbA_c64 ⟨lc, mc, false⟩ j (by omega)) (by omega) (by omega) (by omega)
    have hat := sbA_at_ev hW hmcpp h0 hsbuf hsblt hmcsb hadd (by omega)
    have hst := sbA_store_byte hat hi hmcsb (by omega)
    subst hmc
    rw [Mem.upd_upd] at hst
    have hsp : splice (splice blk V.slen (L.take j)) (V.slen + j) [UInt8.ofNat b] =
        splice blk V.slen (L.take (j + 1)) := by
      have := splice_append blk V.slen (L.take j) [UInt8.ofNat b] (by simp; omega)
      rw [htl] at this
      rw [this, List.take_add_one, hLj]; rfl
    rw [hsp] at hst
    exact ExS.ite (bc := true) (gcond hgt hnj) (truthy_boolVal true) hst
  · rw [show min n (j + 1) = min n j by omega, hmc]
    exact ExS.ite (bc := false) (gcond' hgt hnj) (truthy_boolVal false) ExS.skip

theorem sbA_put_body (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes)
    (b0 b1 b2 b3 n : Nat) (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hov : acc.length ≤ inp.length)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.int IntTy.u32 b0))
    (h2 : lc 2 = some (.int IntTy.u32 b1)) (h3 : lc 3 = some (.int IntTy.u32 b2))
    (h4 : lc 4 = some (.int IntTy.u32 b3)) (h5 : lc 5 = some (.int IntTy.u64 n)) :
    ∃ r lc' m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__sbuf_put.body
        (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ List.take n
        [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3])) := by
  have hpp := hC.1
  have hW := hC.2.1
  have hsl := sbA_slen hB
  have hinl := hC.2.2.2.2.2.2.2.1
  rw [sbA_put_eq]
  have hargs := sbA_needArgs hW hpp h0 h5 (by omega)
  rw [hsl] at hargs
  obtain ⟨r1, m1, V1, hx, hR⟩ := sbA_reserve_call lc m 6 _ pp pb inp V acc (acc.length + n + 1)
    hC hB (by omega) hargs
  have hR' := hR
  obtain ⟨hC1, hB1, hBO1, hsl1, hK1, hNN1, hr1, hX1⟩ := hR'
  generalize hl6 : lc.upd 6 (.int IntTy.i32 r1) = l6 at hx
  have k0 : l6 0 = some (.ptr pp 0) := by subst hl6; simp [Locals.upd, h0]
  have k1 : l6 1 = some (.int IntTy.u32 b0) := by subst hl6; simp [Locals.upd, h1]
  have k2 : l6 2 = some (.int IntTy.u32 b1) := by subst hl6; simp [Locals.upd, h2]
  have k3 : l6 3 = some (.int IntTy.u32 b2) := by subst hl6; simp [Locals.upd, h3]
  have k4 : l6 4 = some (.int IntTy.u32 b3) := by subst hl6; simp [Locals.upd, h4]
  have k5 : l6 5 = some (.int IntTy.u64 n) := by subst hl6; simp [Locals.upd, h5]
  have k6 : l6 6 = some (.int IntTy.i32 r1) := by subst hl6; simp [Locals.upd]
  rcases hr1 with ⟨rfl, hlow⟩ | ⟨rfl, hneed⟩
  · exact ⟨0, _, m1, V1, acc, ExS.seq hx (sbA_gret (EvE.un (EvE.var k6) rfl)),
      hC1, hB1, hBO1, hK1, hNN1, hX1, Or.inl ⟨rfl, hlow⟩⟩
  rcases hB1 with ⟨-, -, hsc0, -⟩ | ⟨sb, blk, hsbuf, hsblt, hm1sb, hsbpp, hsbpb, hsbM, hbl, hsl1',
    htk⟩
  · exfalso; omega
  have hm1pp := hC1.1
  have hW1 := hC1.2.1
  generalize hL : [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] = L
  have hLl : L.length = 4 := by subst hL; rfl
  have hfit : V1.slen + n + 1 ≤ blk.length := by omega
  -- first byte
  have hsl0 := sbA_ld (rr := false) k0 hm1pp (PV.fld_slen hW1)
  have hat0 := sbA_at_ev hW1 hm1pp k0 hsbuf hsblt hm1sb hsl0 (by omega)
  have hs0 := sbA_store_byte hat0 k1 hm1sb (by omega)
  have e0 : splice blk V1.slen [UInt8.ofNat b0] = splice blk V1.slen (L.take (min n 1)) := by
    rw [show min n 1 = 1 by omega]; subst hL; rfl
  rw [e0] at hs0
  have o1 := sbA_opt_ev l6 m1 pp sb V1 blk L n 1 2 b1 hW1 hm1pp k0 k5 k2 hsbuf hsblt hm1sb hsbpp
    hLl (by subst hL; rfl) (by decide) (by omega) hfit (by omega)
  have o2 := sbA_opt_ev l6 m1 pp sb V1 blk L n 2 3 b2 hW1 hm1pp k0 k5 k3 hsbuf hsblt hm1sb hsbpp
    hLl (by subst hL; rfl) (by decide) (by omega) hfit (by omega)
  have o3 := sbA_opt_ev l6 m1 pp sb V1 blk L n 3 4 b3 hW1 hm1pp k0 k5 k4 hsbuf hsblt hm1sb hsbpp
    hLl (by subst hL; rfl) (by decide) (by omega) hfit (by omega)
  rw [show min n (3 + 1) = n by omega] at o3
  have htn : (L.take n).length = n := by simp; omega
  have hl3 : V1.slen + (L.take n).length ≤ blk.length := by omega
  have hBl : (splice blk V1.slen (L.take n)).length = blk.length := splice_length _ _ _ hl3
  have hm2pp : (m1.upd sb (splice blk V1.slen (L.take n))) pp = some V1.enc := by
    simp [Mem.upd, hsbpp.symm, hm1pp]
  have hm2sb : (m1.upd sb (splice blk V1.slen (L.take n))) sb =
      some (splice blk V1.slen (L.take n)) := by simp [Mem.upd]
  have fin := sbA_fin _ _ pp sb 5 n V1 _ hW1 hm2pp k0 k5 hsbuf hsblt hm2sb hsbpp
    (by rw [hBl]; omega) (by omega)
  rw [show V1.slen + n = V1.slen + (L.take n).length by omega,
    splice_append blk V1.slen (L.take n) [0] (by simp; omega), sbA_mem_eq _ _ _ _ hsbpp,
    hsl1'] at fin
  rw [hsl1'] at hs0 o1 o2 o3
  have wp := sbA_wpost (bs := L.take n) hR hsbuf hm1sb hsbpp hsbpb hsbM hsblt hbl hsl1' htk
    (by omega) (by simp [hpp])
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := wp
  exact ⟨1, _, _, _, acc ++ L.take n, ExS.seq hx (ExS.seq (ExS.ite (bc := false)
    (EvE.un (EvE.var k6) rfl) (truthy_boolVal false) ExS.skip) (ExS.seq hs0 (ExS.seq o1
    (ExS.seq o2 (ExS.seq o3 fin))))), w1, w2, w3, w4, w5, w6, Or.inr ⟨rfl, rfl⟩⟩

theorem sbuf_put_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (b0 b1 b2 b3 n : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hov : acc.length ≤ inp.length)
    (h0 : b0 < 4294967296) (h1 : b1 < 4294967296) (h2 : b2 < 4294967296) (h3 : b3 < 4294967296)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args
      [.ptr pp 0, .int IntTy.u32 b0, .int IntTy.u32 b1, .int IntTy.u32 b2, .int IntTy.u32 b3,
       .int IntTy.u64 n]) :
    ∃ r m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 77 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ List.take n
        [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3])) := by
  obtain ⟨r, lc', m', V', acc', hx, hp⟩ := sbA_put_body
    (frameLocals [0, 1, 2, 3, 4, 5] [.ptr pp 0, .int IntTy.u32 b0, .int IntTy.u32 b1,
      .int IntTy.u32 b2, .int IntTy.u32 b3, .int IntTy.u64 n]) m pp pb inp V acc b0 b1 b2 b3 n
    hC hB hn1 hn4 hov rfl rfl rfl rfl rfl rfl
  exact ⟨r, m', V', acc', ExS.call_dst (fn := Gen.tg3json__sbuf_put) hargs rfl rfl hx, hp⟩

/-! ### `tg3json__sbuf_utf8` (78) -/

def sbA_u0 : Expr := .cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))
def sbA_le (k : Nat) : Expr := .bin .le (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ k))
def sbA_sh (C k M : Nat) : Expr := .bin .bor (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ C))
  (.bin .band (some ⟨32, false⟩) (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ k)))
    (.const (.int ⟨32, false⟩ M)))
def sbA_lo (C M : Nat) : Expr := .bin .bor (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ C))
  (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ M)))
def sbA_n (k : Nat) : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ k))

theorem sbA_utf8_eq : Gen.tg3json__sbuf_utf8.body =
    .seq (.ite (sbA_le 127) (.call (some 2) 77 [.var 0, .var 1, sbA_u0, sbA_u0, sbA_u0, sbA_n 1])
      (.ite (sbA_le 2047) (.call (some 2) 77 [.var 0, sbA_sh 192 6 31, sbA_lo 128 63, sbA_u0, sbA_u0,
          sbA_n 2])
      (.ite (sbA_le 65535) (.call (some 2) 77 [.var 0, sbA_sh 224 12 15, sbA_sh 128 6 63,
          sbA_lo 128 63, sbA_u0, sbA_n 3])
      (.ite (sbA_le 1114111) (.call (some 2) 77 [.var 0, sbA_sh 240 18 7, sbA_sh 128 12 63,
          sbA_sh 128 6 63, sbA_lo 128 63, sbA_n 4])
      (.set 2 (.const (.int ⟨32, true⟩ 0)))))))
    (.ret (some (.var 2))) := by
  simp only [Gen.tg3json__sbuf_utf8, sbA_u0, sbA_le, sbA_sh, sbA_lo, sbA_n]

theorem sbA_byteEq (C x n M : Nat) (hM : M + 1 = 2 ^ n) (hC : C % 2 ^ n = 0) :
    C ||| (x &&& M) = C + x % 2 ^ n := by
  have hM' : M = 2 ^ n - 1 := by omega
  subst hM'
  rw [Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨a, ha⟩ : ∃ a, C = 2 ^ n * a :=
    ⟨C / 2 ^ n, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hC)).symm⟩
  rw [ha, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))]

theorem sbA_le_ev {lc : Locals} {m : Mem} {cp : Nat} (h : lc 1 = some (.int IntTy.u32 cp))
    (hcp : cp < 4294967296) (k : Nat) (hk : k < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (sbA_le k) (boolVal (decide (cp ≤ k))) :=
  EvE.bin (EvE.var h) (EvE.const _) (by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
      Nat.mod_eq_of_lt hcp, Nat.mod_eq_of_lt hk, boolVal])

theorem sbA_sh_ev {lc : Locals} {m : Mem} {cp : Nat} (h : lc 1 = some (.int IntTy.u32 cp))
    (hcp : cp < 4294967296) (C k M : Nat) (hk : k < 32) (hC : C < 4294967296)
    (hM : M < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (sbA_sh C k M) (.int IntTy.u32 (C ||| (cp / 2 ^ k &&& M))) :=
  EvE.bin (EvE.const _) (EvE.bin (EvE.bin (EvE.var h) (EvE.const _)
    (evalBin_shr_u32_i32 cp k hcp hk)) (EvE.const _) (evalBin_band_u32 _ _))
    (evalBin_bor_u32 C _ hC (Nat.lt_of_le_of_lt Nat.and_le_right hM))

theorem sbA_lo_ev {lc : Locals} {m : Mem} {cp : Nat} (h : lc 1 = some (.int IntTy.u32 cp))
    (C M : Nat) (hC : C < 4294967296) (hM : M < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (sbA_lo C M) (.int IntTy.u32 (C ||| (cp &&& M))) :=
  EvE.bin (EvE.const _) (EvE.bin (EvE.var h) (EvE.const _) (evalBin_band_u32 _ _))
    (evalBin_bor_u32 C _ hC (Nat.lt_of_le_of_lt Nat.and_le_right hM))

theorem sbA_u0_ev {s : State} : EvE Gen.prog s sbA_u0 (.int IntTy.u32 0) :=
  EvE.cast (EvE.const _) (evalCast_u32_i32_lt 0 (by decide))

theorem sbA_utf8_body (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes)
    (cp : Nat) (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hcp : cp ≤ 0x10FFFF) (hov : acc.length ≤ inp.length)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.int IntTy.u32 cp)) :
    ∃ r lc' m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__sbuf_utf8.body
        (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ utf8Encode cp)) := by
  rw [sbA_utf8_eq]
  have hcp' : cp < 4294967296 := by omega
  have fin : ∀ (c : Stmt) (bs : List UInt8), bs = utf8Encode cp →
      (∃ r m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ c .normal ⟨lc.upd 2 (.int IntTy.i32 r), m', false⟩ ∧
        LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
        Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
        ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ bs))) →
      ∃ r lc' m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ (.seq c (.ret (some (.var 2))))
        (.ret (some (.int IntTy.i32 r))) ⟨lc', m', false⟩ ∧
        LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
        Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
        ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ utf8Encode cp)) := by
    intro c bs hbs ⟨r, m', V', acc', hx, a1, a2, a3, a4, a5, a7, a6⟩
    exact ⟨r, _, m', V', acc', ExS.seq hx (ExS.ret (EvE.var (by simp [Locals.upd]))),
      a1, a2, a3, a4, a5, a7, hbs ▸ a6⟩
  have l1 := sbA_le_ev (m := m) h1 hcp' 127 (by decide)
  have l2 := sbA_le_ev (m := m) h1 hcp' 2047 (by decide)
  have l3 := sbA_le_ev (m := m) h1 hcp' 65535 (by decide)
  have l4 := sbA_le_ev (m := m) h1 hcp' 1114111 (by decide)
  have lo := sbA_lo_ev (m := m) h1 128 63 (by decide) (by decide)
  have elo : 128 ||| (cp &&& 63) = 0x80 + cp % 64 := by
    rw [sbA_byteEq 128 cp 6 63 rfl rfl]
  rw [elo] at lo
  by_cases c1 : cp ≤ 127
  · refine fin _ (List.take 1 [UInt8.ofNat cp, UInt8.ofNat 0, UInt8.ofNat 0, UInt8.ofNat 0])
      (by simp [utf8Encode, c1]) ?_
    obtain ⟨r, m', V', acc', hx, hp⟩ := sbuf_put_call lc m 2 _ pp pb inp V acc cp 0 0 0 1 hC hB
      (by decide) (by decide) hov hcp' (by decide) (by decide) (by decide)
      (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons sbA_u0_ev (EvArgs.cons
        sbA_u0_ev (EvArgs.cons sbA_u0_ev (EvArgs.cons (sbA_c64 _ 1 (by decide)) EvArgs.nil))))))
    exact ⟨r, m', V', acc', ExS.ite (bc := true) (gcond l1 c1) (truthy_boolVal true) hx, hp⟩
  by_cases c2 : cp ≤ 2047
  · have s0 := sbA_sh_ev (m := m) h1 hcp' 192 6 31 (by decide) (by decide) (by decide)
    have e0 : 192 ||| (cp / 2 ^ 6 &&& 31) = 0xC0 + cp / 64 := by
      rw [sbA_byteEq 192 _ 5 31 rfl rfl]; simp only [Nat.reducePow]; omega
    rw [e0] at s0
    refine fin _ (List.take 2 [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64),
      UInt8.ofNat 0, UInt8.ofNat 0]) (by simp [utf8Encode, c1, c2]) ?_
    obtain ⟨r, m', V', acc', hx, hp⟩ := sbuf_put_call lc m 2 _ pp pb inp V acc _ _ 0 0 2 hC hB
      (by decide) (by decide) hov (by omega) (by omega) (by decide) (by decide)
      (EvArgs.cons (EvE.var h0) (EvArgs.cons s0 (EvArgs.cons lo (EvArgs.cons
        sbA_u0_ev (EvArgs.cons sbA_u0_ev (EvArgs.cons (sbA_c64 _ 2 (by decide)) EvArgs.nil))))))
    exact ⟨r, m', V', acc', ExS.ite (bc := false) (gcond' l1 c1) (truthy_boolVal false)
      (ExS.ite (bc := true) (gcond l2 c2) (truthy_boolVal true) hx), hp⟩
  have s6 := sbA_sh_ev (m := m) h1 hcp' 128 6 63 (by decide) (by decide) (by decide)
  have e6 : 128 ||| (cp / 2 ^ 6 &&& 63) = 0x80 + cp / 64 % 64 := by
    rw [sbA_byteEq 128 _ 6 63 rfl rfl]
  rw [e6] at s6
  by_cases c3 : cp ≤ 65535
  · have s0 := sbA_sh_ev (m := m) h1 hcp' 224 12 15 (by decide) (by decide) (by decide)
    have e0 : 224 ||| (cp / 2 ^ 12 &&& 15) = 0xE0 + cp / 4096 := by
      rw [sbA_byteEq 224 _ 4 15 rfl rfl]; simp only [Nat.reducePow]; omega
    rw [e0] at s0
    refine fin _ (List.take 3 [UInt8.ofNat (0xE0 + cp / 4096), UInt8.ofNat (0x80 + cp / 64 % 64),
      UInt8.ofNat (0x80 + cp % 64), UInt8.ofNat 0]) (by simp [utf8Encode, c1, c2, c3]) ?_
    obtain ⟨r, m', V', acc', hx, hp⟩ := sbuf_put_call lc m 2 _ pp pb inp V acc _ _ _ 0 3 hC hB
      (by decide) (by decide) hov (by omega) (by omega) (by omega) (by decide)
      (EvArgs.cons (EvE.var h0) (EvArgs.cons s0 (EvArgs.cons s6 (EvArgs.cons
        lo (EvArgs.cons sbA_u0_ev (EvArgs.cons (sbA_c64 _ 3 (by decide)) EvArgs.nil))))))
    exact ⟨r, m', V', acc', ExS.ite (bc := false) (gcond' l1 c1) (truthy_boolVal false)
      (ExS.ite (bc := false) (gcond' l2 c2) (truthy_boolVal false)
      (ExS.ite (bc := true) (gcond l3 c3) (truthy_boolVal true) hx)), hp⟩
  have c4 : cp ≤ 1114111 := hcp
  have s0 := sbA_sh_ev (m := m) h1 hcp' 240 18 7 (by decide) (by decide) (by decide)
  have e0 : 240 ||| (cp / 2 ^ 18 &&& 7) = 0xF0 + cp / 262144 := by
    rw [sbA_byteEq 240 _ 3 7 rfl rfl]; simp only [Nat.reducePow]; omega
  rw [e0] at s0
  have s12 := sbA_sh_ev (m := m) h1 hcp' 128 12 63 (by decide) (by decide) (by decide)
  have e12 : 128 ||| (cp / 2 ^ 12 &&& 63) = 0x80 + cp / 4096 % 64 := by
    rw [sbA_byteEq 128 _ 6 63 rfl rfl]
  rw [e12] at s12
  refine fin _ (List.take 4 [UInt8.ofNat (0xF0 + cp / 262144), UInt8.ofNat (0x80 + cp / 4096 % 64),
    UInt8.ofNat (0x80 + cp / 64 % 64), UInt8.ofNat (0x80 + cp % 64)])
    (by simp [utf8Encode, c1, c2, c3, c4]) ?_
  obtain ⟨r, m', V', acc', hx, hp⟩ := sbuf_put_call lc m 2 _ pp pb inp V acc _ _ _ _ 4 hC hB
    (by decide) (by decide) hov (by omega) (by omega) (by omega) (by omega)
    (EvArgs.cons (EvE.var h0) (EvArgs.cons s0 (EvArgs.cons s12 (EvArgs.cons
      s6 (EvArgs.cons lo (EvArgs.cons (sbA_c64 _ 4 (by decide)) EvArgs.nil))))))
  exact ⟨r, m', V', acc', ExS.ite (bc := false) (gcond' l1 c1) (truthy_boolVal false)
    (ExS.ite (bc := false) (gcond' l2 c2) (truthy_boolVal false)
    (ExS.ite (bc := false) (gcond' l3 c3) (truthy_boolVal false)
    (ExS.ite (bc := true) (gcond l4 c4) (truthy_boolVal true) hx))), hp⟩

theorem sbuf_utf8_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (pp pb : Nat) (inp : Bytes) (V : PV) (acc : Bytes) (cp : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc)
    (hcp : cp ≤ 0x10FFFF) (hov : acc.length ≤ inp.length)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .int IntTy.u32 cp]) :
    ∃ r m' V' acc', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 78 args) .normal
        ⟨lc.upd d (.int IntTy.i32 r), m', false⟩ ∧
      LexCtx m' pp pb inp V' ∧ BufAt m' pp pb V' acc' ∧ BufOnly V V' ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' (sbId V') ∧ BufFresh m m' V V' ∧
      ((r = 0 ∧ Low m' V' inp.length) ∨ (r = 1 ∧ acc' = acc ++ utf8Encode cp)) := by
  obtain ⟨r, lc', m', V', acc', hx, hp⟩ := sbA_utf8_body
    (frameLocals [0, 1] [.ptr pp 0, .int IntTy.u32 cp]) m pp pb inp V acc cp hC hB hcp hov rfl rfl
  exact ⟨r, m', V', acc', ExS.call_dst (fn := Gen.tg3json__sbuf_utf8) hargs rfl rfl hx, hp⟩

end GlTF.C.Proofs
