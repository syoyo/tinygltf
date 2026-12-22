/-
  T4 JSON tree parser: the code shared by `tg3json__parse_array` and
  `tg3json__parse_object` (prologue, growth of the item block, success and
  failure exits), parameterised by the two loops.
-/
import GlTF.C.Proofs.T4TreeStep

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ### Statement templates

Locals: 4 = items, 5 = new_items, `j` = count, `j+1` = cap, `j+2` = new_cap,
`j+3` = old_bytes, `j+4` = new_bytes, `j+5` = p, `j+6` = ok, `j+7` = success. -/

def tcZ64 : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))
def tcOne64 : Expr := .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))
def tcRet1 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 1)))
def tcRet0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def tcF (k : Nat) : Expr := .field (.field (.field (.var 2) 8) 0) k
def tcNeed (j : Nat) : Expr := .bin .add (some ⟨64, false⟩) (.var j) tcOne64

/-- `out->type = tc; out->items = ie; out->count = ce; return 1;` -/
def tcStores (tc : Nat) (ie ce : Expr) : Stmt :=
  .seq (.store (.int ⟨32, false⟩) (.field (.var 2) 0) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ tc))))
  (.seq (.store .ptr (tcF 0) ie) (.seq (.store (.int ⟨64, false⟩) (tcF 8) ce) tcRet1))

def tcMaxE : Expr := .bin .div (some ⟨64, false⟩)
  (.cast ⟨64, false⟩ (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.const (.int ⟨64, false⟩ 24))

def tcGrow (j : Nat) : Stmt :=
  .ite (.bin .gt (some ⟨64, false⟩) (tcNeed j) (.var (j+1)))
    (.seq (.call (some (j+2)) 104 [.var (j+1), tcNeed j])
    (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.var (j+2)) tcMaxE) .brk .skip)
    (.seq (.set (j+3) (.bin .mul (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24)) (.var (j+1))))
    (.seq (.set (j+4) (.bin .mul (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24)) (.var (j+2))))
    (.seq (.call (some 5) 105 [.var 0, .var 4, .var (j+3), .var (j+4)])
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 5)) .brk .skip)
    (.seq (.set 4 (.var 5)) (.set (j+1) (.var (j+2)))))))))) .skip

def tcBody (j K tc : Nat) (L0 L1 : Stmt) : Stmt :=
  .seq (.set 4 (.const .null)) (.seq (.set j tcZ64) (.seq (.set (j+1) tcZ64)
  (.seq (.set (j+7) (.const (.int ⟨32, true⟩ 0))) (.seq tsAdv (.seq (tsSkip (j+5))
  (.seq (tsStoreCur (j+5))
  (.seq (.ite (.land (.bin .lt none psCUR psEND)
      (.bin .eq (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ K))))
    (.seq tsAdv (tcStores tc (.const .null) tcZ64)) .skip)
  (.seq L0 (.seq (.ite (.var (j+7)) (tcStores tc (.var 4) (.var j)) .skip)
  (.seq L1 (.seq (.ite (.var 4) (.freeAny (.var 4)) .skip) (.seq tsErr tcRet0))))))))))))

theorem tc_array_eq : Gen.tg3json__parse_array.body =
    tcBody 6 93 5 Gen.tg3json__parse_array_loop0 Gen.tg3json__parse_array_loop1 := rfl
theorem tc_object_eq : Gen.tg3json__parse_object.body =
    tcBody 7 125 6 Gen.tg3json__parse_object_loop0 Gen.tg3json__parse_object_loop1 := rfl

/-! ### The item block -/

/-- The item list representation survives a move of its block. -/
def LMove (L : Mem → Nat → List Nat → Prop) (n : Nat) : Prop :=
  (n = 0 → ∀ m b, L m b []) ∧
  ∀ (m m' : Mem) (b b' : Nat) (blk blk' : Block) (N : Nat) (ids : List Nat),
    m b = some blk → m' b' = some blk' → blk'.take N = blk.take N → N ≤ blk'.length →
    b' ≠ allocMetaBlockId → 24 * n ≤ N → b' ∉ ids → (∀ x ∈ ids, m' x = m x) → L m b ids → L m' b' ids

/-- `items`/`cap`/`count` against the owned blocks. -/
def Items (L : Mem → Nat → List Nat → Prop) (m : Mem) (iv : Val) (cap n : Nat) (own : List Nat) :
    Prop :=
  (iv = .null ∧ cap = 0 ∧ n = 0 ∧ own = []) ∨
  ∃ ab blk ids, iv = .ptr ab 0 ∧ ab < 4294967295 ∧ m ab = some blk ∧ blk.length = 24 * cap ∧
    24 * cap < 18446744073709551616 ∧ n ≤ cap ∧ own = ab :: ids ∧ own.Nodup ∧ L m ab ids

structure LoopSt {α : Type} (L : List α → Mem → Nat → List Nat → Prop) (j depth : Nat)
    (m0 : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V0 : PV) (oo : Nat)
    (lc : Locals) (m : Mem) (V : PV) (k : Nat) (own : List Nat) (xs : List α) (iv : Val)
    (cap : Nat) : Prop where
  l0 : lc 0 = some (.ptr pp 0)
  l1 : lc 1 = some (.int IntTy.u64 depth)
  l2 : lc 2 = some (.ptr ob oo)
  l3 : lc 3 = some (.ptr sp 0)
  l4 : lc 4 = some iv
  lj : lc j = some (.int IntTy.u64 xs.length)
  lcap : lc (j+1) = some (.int IntTy.u64 cap)
  run : RunAt m0 m pp pb sp ob inp V0 V k own
  items : Items (L xs) m iv cap xs.length own
  hn : xs.length ≤ inp.length

section
variable {α : Type} {L : List α → Mem → Nat → List Nat → Prop} {j depth : Nat}
  {m0 m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V0 V V1 : PV} {k0 e oo k k1 : Nat}
  {f32 : Bool} {own own1 : List Nat} {lc : Locals} {xs : List α} {iv : Val} {cap : Nat}

theorem Items.cap_lt {L : Mem → Nat → List Nat → Prop} {n : Nat} (h : Items L m iv cap n own) :
    24 * cap < 18446744073709551616 := by
  rcases h with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ <;> omega

theorem evMul24 {s : State} {a : Expr} {x : Nat} (ha : EvE Gen.prog s a (.int IntTy.u64 x))
    (hx : 24 * x < 18446744073709551616) :
    EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24)) a)
      (.int IntTy.u64 (24 * x)) := by
  have := EvE.bin (op := .mul) (EvE.const (s := s) (p := Gen.prog) (.int IntTy.u64 24)) ha
    (evalBin_mul_u64 24 x (by decide) (by omega))
  rwa [Nat.mod_eq_of_lt hx] at this

/-- `if (count + 1 > cap) { grow }`: either breaks out with the same items, or
    continues with room for one more item. -/
theorem grow_step (hj : 6 ≤ j) (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (hx1 : xs.length + 1 ≤ inp.length)
    (hL : LMove (L xs) xs.length)
    (H : LoopSt L j depth m0 pp pb sp ob inp V0 oo lc m V k own xs iv cap) :
    ∃ o lc' m' V' own' iv' cap', ExS Gen.prog ⟨lc, m, false⟩ (tcGrow j) o ⟨lc', m', false⟩ ∧
      LoopSt L j depth m0 pp pb sp ob inp V0 oo lc' m' V' k own' xs iv' cap' ∧
      V'.err = V.err ∧ lc' (j+7) = lc (j+7) ∧
      ((o = .brk ∧ Low m' V0 inp.length) ∨ (o = .normal ∧ xs.length < cap')) := by
  have hn32 : xs.length < 4294967296 := Nat.lt_of_le_of_lt H.hn S.hil
  have hc64 := H.items.cap_lt
  have hneed : EvE Gen.prog ⟨lc, m, false⟩ (tcNeed j) (.int IntTy.u64 (xs.length + 1)) :=
    aevAddU64 (EvE.var H.lj) (sbA_c64 _ 1 (by decide)) (by omega) (by decide) (by omega)
  have hgt := aevGtU64 hneed (EvE.var (s := ⟨lc, m, false⟩) H.lcap) (by omega) (by omega)
  by_cases hroom : xs.length + 1 > cap
  rotate_left
  · exact ⟨_, lc, m, V, own, iv, cap, ExS.ite (bc := false) (gcond' hgt hroom) (truthy_boolVal false)
      ExS.skip, H, rfl, rfl, Or.inr ⟨rfl, by omega⟩⟩
  -- new_cap
  obtain ⟨nc, lg, hgx, -, hnc1, hnc2, hnc3, -, -, hub⟩ := grow_cap_correct
    (frameLocals [0, 1] [.int IntTy.u64 cap, .int IntTy.u64 (xs.length + 1)]) m cap (xs.length + 1)
    (by omega) (by omega) rfl rfl
  have hc1 := ExS.call_dst (d := j+2) (f := 104) (fn := Gen.tg3json__grow_cap)
    (EvArgs.cons (EvE.var (s := ⟨lc, m, false⟩) H.lcap) (EvArgs.cons hneed EvArgs.nil)) rfl rfl hgx
  let l1 := lc.upd (j+2) (.int IntTy.u64 nc)
  have hmax : EvE Gen.prog ⟨l1, m, false⟩ tcMaxE (.int IntTy.u64 768614336404564650) :=
    EvE.bin (EvE.cast (EvE.un (EvE.const _) evalUn_neg_i32_one) (by rfl)) (EvE.const _) (by rfl)
  have hgt2 := aevGtU64 (EvE.var (s := ⟨l1, m, false⟩) (i := j+2) (by simp [l1])) hmax hnc2 (by decide)
  have u1 : ∀ i, i ≠ j+2 → l1 i = lc i := fun i hi => by simp [l1, Locals.upd, hi]
  have T0 := gcond hgt hroom
  by_cases hbig : nc > 768614336404564650
  · exact absurd hbig (by omega)
  have hsk : ExS Gen.prog ⟨l1, m, false⟩ (.ite (.bin .gt (some ⟨64, false⟩) (.var (j+2)) tcMaxE) .brk .skip)
      .normal ⟨l1, m, false⟩ :=
    ExS.ite (bc := false) (gcond' hgt2 hbig) (truthy_boolVal false) ExS.skip
  let l2 := l1.upd (j+3) (.int IntTy.u64 (24 * cap))
  have hs2 : ExS Gen.prog ⟨l1, m, false⟩ (.set (j+3) _) .normal ⟨l2, m, false⟩ :=
    ExS.set (evMul24 (EvE.var (s := ⟨l1, m, false⟩) (i := j+1) ((u1 _ (by omega)).trans H.lcap)) hc64)
  let l3 := l2.upd (j+4) (.int IntTy.u64 (24 * nc))
  have hs3 : ExS Gen.prog ⟨l2, m, false⟩ (.set (j+4) _) .normal ⟨l3, m, false⟩ :=
    ExS.set (evMul24 (EvE.var (s := ⟨l2, m, false⟩) (i := j+2) (by simp [l2, l1, Locals.upd]))
      (by omega))
  have u3 : ∀ i, i ≠ j+2 → i ≠ j+3 → i ≠ j+4 → l3 i = lc i := fun i h1 h2 h3 => by
    simp [l3, l2, l1, Locals.upd, h1, h2, h3]
  have v3 : l3 (j+3) = some (.int IntTy.u64 (24 * cap)) := by simp [l3, l2, Locals.upd]
  have v4 : l3 (j+4) = some (.int IntTy.u64 (24 * nc)) := by simp [l3, Locals.upd]
  have v2 : l3 (j+2) = some (.int IntTy.u64 nc) := by simp [l3, l2, l1, Locals.upd]
  have hargs : EvArgs Gen.prog ⟨l3, m, false⟩ [.var 0, .var 4, .var (j+3), .var (j+4)]
      [.ptr pp 0, iv, .int IntTy.u64 (24 * cap), .int IntTy.u64 (24 * nc)] :=
    EvArgs.cons (EvE.var ((u3 0 (by omega) (by omega) (by omega)).trans H.l0))
      (EvArgs.cons (EvE.var ((u3 4 (by omega) (by omega) (by omega)).trans H.l4))
        (EvArgs.cons (EvE.var v3) (EvArgs.cons (EvE.var v4) EvArgs.nil)))
  have hold : (iv = .null ∧ 24 * cap = 0) ∨ ∃ ob oblk, iv = .ptr ob 0 ∧ m ob = some oblk ∧
      oblk.length = 24 * cap ∧ ob ≠ pp ∧ ob ≠ allocMetaBlockId := by
    rcases H.items with ⟨h1, h2, _⟩ | ⟨ab, blk, ids, h1, h2, h3, h4, _, _, h5, _⟩
    · exact Or.inl ⟨h1, by omega⟩
    · have hf := H.run.fresh ab (by simp [h5])
      exact Or.inr ⟨ab, blk, h1, h3, h4, (S.dead_ne hf.2).1, hf.1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H.run.lex
  obtain ⟨lg2, m2, V2, res, hgp, hpost⟩ := grow_parser_correct
    (frameLocals [0, 1, 2, 3] [.ptr pp 0, iv, .int IntTy.u64 (24 * cap), .int IntTy.u64 (24 * nc)])
    m pp V iv (24 * cap) (24 * nc) rfl rfl rfl rfl (by omega) (by omega) hold a1 a5 a9 a2
  have hc2 := ExS.call_dst (d := 5) (f := 105) (fn := Gen.tg3json__grow_parser) hargs rfl rfl hgp
  let l4 := l3.upd 5 res
  have u4 : ∀ i, i ≠ 5 → i ≠ j+2 → i ≠ j+3 → i ≠ j+4 → l4 i = lc i := fun i h0 h1 h2 h3 => by
    simp only [l4, Locals.upd, if_neg h0]; exact u3 i h1 h2 h3
  have w5 : l4 5 = some res := by simp [l4]
  have w2 : l4 (j+2) = some (.int IntTy.u64 nc) := by
    simp only [l4, Locals.upd, if_neg (show j+2 ≠ 5 by omega)]; exact v2
  rcases hpost with ⟨rfl, rfl, rfl, _, hlow⟩ | ⟨nb, newblk, rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  · refine ⟨_, l4, m2, V2, own, iv, cap, ExS.ite (bc := true) T0 (truthy_boolVal true)
      (ExS.seq hc1 (ExS.seq hsk (ExS.seq hs2 (ExS.seq hs3 (ExS.seq hc2 (ExS.seq_brk
        (ExS.ite (bc := true) (evLnotNull (EvE.var w5)) (truthy_boolVal true) ExS.brk))))))),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H.run, H.items, H.hn⟩, rfl,
      u4 _ (by omega) (by omega) (by omega) (by omega),
      Or.inl ⟨rfl, (hlow inp.length (by unfold reqMax; omega)).of_fixed H.run.fixed⟩⟩
    all_goals rw [u4 _ (by omega) (by omega) (by omega) (by omega)]
    all_goals first | exact H.l0 | exact H.l1 | exact H.l2 | exact H.l3 | exact H.l4 | exact H.lj | exact H.lcap
  let l5 := l4.upd 4 (.ptr nb 0)
  let l6 := l5.upd (j+1) (.int IntTy.u64 nc)
  have hs5 : ExS Gen.prog ⟨l4, m2, false⟩ (.set 4 (.var 5)) .normal ⟨l5, m2, false⟩ :=
    ExS.set (EvE.var w5)
  have hs6 : ExS Gen.prog ⟨l5, m2, false⟩ (.set (j+1) (.var (j+2))) .normal ⟨l6, m2, false⟩ :=
    ExS.set (EvE.var (by simp only [l5, Locals.upd, if_neg (show j+2 ≠ 4 by omega)]; exact w2))
  have u6 : ∀ i, i ≠ 4 → i ≠ j+1 → i ≠ 5 → i ≠ j+2 → i ≠ j+3 → i ≠ j+4 → l6 i = lc i := by
    intro i h1 h2 h3 h4 h5 h6
    simp only [l6, l5, Locals.upd, if_neg h1, if_neg h2]; exact u4 i h3 h4 h5 h6
  have hd0 : m0 nb = none := H.run.live0 g3 g4
  obtain ⟨d1, d2, d3, d4, d5⟩ := S.dead_ne hd0
  -- the owned blocks other than the item block
  obtain ⟨ids, hids, hnd, hidsl, hLn, hoth, hdead⟩ : ∃ ids, (∀ x ∈ ids, x ∈ own) ∧ (nb :: ids).Nodup ∧
      (∀ x ∈ ids, m2 x = m x) ∧ L xs m2 nb ids ∧
      (∀ x, x ≠ pp → x ≠ allocMetaBlockId → (m0 x).isSome → m2 x = m x) ∧
      (∀ x, m0 x = none → x ≠ allocMetaBlockId → x ∉ nb :: ids → m2 x = none) := by
    rcases H.items with ⟨h1, h2, h3, h4⟩ | ⟨ab, blk, ids, h1, h2, h3, h4, h4', h4'', h5, h6, h7⟩
    · refine ⟨[], by simp, by simp, by simp, hL.1 h3 _ _, ?_, ?_⟩
      · intro x hx hM hs
        exact g12 x hx (by rintro rfl; simp [hd0] at hs) (by rw [h1]; simp [gpOldIds]) hM
      · intro x hx hM hxn
        rw [g12 x (S.dead_ne hx).1 (by simpa using hxn) (by rw [h1]; simp [gpOldIds]) hM]
        exact H.run.nn x hx hM (by simp [h4])
    · subst h1
      obtain ⟨hab, hnew⟩ := g8 ab blk rfl h3 h4
      rw [h5] at h6
      obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp h6
      have hold' : gpOldIds (.ptr ab 0) = [ab] := rfl
      have hnbids : nb ∉ ids := fun h => by
        have := H.run.olive nb (by simp [h5, h]); rw [g4] at this; simp at this
      have hsame : ∀ x ∈ ids, m2 x = m x := by
        intro x hx
        have hf := H.run.fresh x (by simp [h5, hx])
        exact g12 x (S.dead_ne hf.2).1 (by rintro rfl; exact hnbids hx)
          (by rw [hold']; simp; rintro rfl; exact hn1 hx) hf.1
      refine ⟨ids, fun x hx => by simp [h5, hx], List.nodup_cons.mpr ⟨hnbids, hn2⟩, hsame, ?_, ?_, ?_⟩
      · exact hL.2 m m2 ab nb blk newblk (24 * cap) ids h3 g5
          (by rw [hnew, ← h4, List.take_left, List.take_length]) (by omega) g3 (by omega) hnbids hsame h7
      · intro x hx hM hs
        have hf := H.run.fresh ab (by simp [h5])
        exact g12 x hx (by rintro rfl; simp [hd0] at hs)
          (by rw [hold']; simp; rintro rfl; simp [hf.2] at hs) hM
      · intro x hx hM hxn
        simp only [List.mem_cons, not_or] at hxn
        by_cases hxa : x = ab
        · subst hxa; exact hab
        · rw [g12 x (S.dead_ne hx).1 hxn.1 (by rw [hold']; simp [hxa]) hM]
          exact H.run.nn x hx hM (by simp [h5, hxa, hxn.2])
  have hW2 : V2.WF := by
    rw [g10]
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := a2
    exact ⟨w1, w2, w3, w4, w5, w6, w7, Nat.mod_lt _ (by decide), w9⟩
  have hR : RunAt m0 m2 pp pb sp ob inp V0 V2 k (nb :: ids) := by
    refine H.run.step ⟨g9, hW2, ?_, a4, a5, a6, a7, a8, g11⟩ ?_ ?_ ?_ ?_ ?_ H.run.hk ?_ ?_ ?_ hdead ?_
    · rw [hoth pb S.pp_pb.symm S.pbM S.live.2.1]; exact a3
    · rw [g10]; exact H.run.eok
    · rw [g10]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [g10]; exact H.run.bz
    · intro _; rw [g10]
    · rw [g10]; exact H.run.cur
    · rw [hoth sp S.pp_sp.symm S.spM S.live.2.2.1]; exact H.run.spx
    · intro x hx _ hM hs; exact hoth x hx hM hs
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨g3, hd0⟩
      · exact H.run.fresh x (hids x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [g5]
      · rw [hidsl x hx]; exact H.run.olive x (hids x hx)
  refine ⟨_, l6, m2, V2, nb :: ids, .ptr nb 0, nc, ExS.ite (bc := true) T0 (truthy_boolVal true)
      (ExS.seq hc1 (ExS.seq hsk (ExS.seq hs2 (ExS.seq hs3 (ExS.seq hc2 (ExS.seq
        (ExS.ite (bc := false) (evLnotPtr (EvE.var w5)) (truthy_boolVal false) ExS.skip)
        (ExS.seq hs5 hs6))))))),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [l6], hR, ?_, H.hn⟩, by rw [g10],
      u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), Or.inr ⟨rfl, by omega⟩⟩
  · rw [u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact H.l0
  · rw [u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact H.l1
  · rw [u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact H.l2
  · rw [u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact H.l3
  · simp only [l6, l5, Locals.upd, if_neg (show 4 ≠ j+1 by omega)]; simp
  · rw [u6 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact H.lj
  · exact Or.inr ⟨nb, newblk, ids, rfl, g1, g5, g6, by omega, by omega, rfl, hnd, hLn⟩

/-! ### Exits -/

/-- Freeing one owned block. -/
theorem RunAt.erase (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32)
    (R : RunAt m0 m pp pb sp ob inp V0 V k own) {b : Nat} (hb : b ∈ own)
    (h1 : ∀ x ∈ own1, x ∈ own ∧ x ≠ b) (h2 : ∀ x ∈ own, x ≠ b → x ∈ own1) :
    RunAt m0 (m.erase b) pp pb sp ob inp V0 V k own1 := by
  obtain ⟨hM, hd⟩ := R.fresh b hb
  obtain ⟨n1, n2, n3, n4, n5⟩ := S.dead_ne hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.lex
  refine R.step ⟨by simp [Mem.erase, n1.symm, a1], a2, by simp [Mem.erase, n2.symm, a3], a4, a5, a6, a7,
    a8, a9.congr (vfree_AllocInv_erase a9.1 hM) (sbA_meta_erase hM)⟩ R.eok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ R.bz (fun _ => rfl) R.cur R.hk
    (by simpa [Mem.erase, n3.symm] using R.spx) ?_ (fun x hx => R.fresh x (h1 x hx).1) ?_ ?_
  · intro x _ _ _ hs
    have : x ≠ b := by rintro rfl; simp [hd] at hs
    simp [Mem.erase, this]
  · intro x hx hxM hxo
    by_cases hxb : x = b
    · simp [Mem.erase, hxb]
    · simp only [Mem.erase, if_neg hxb]
      exact R.nn x hx hxM fun h => hxo (h2 x h hxb)
  · intro x hx
    simp only [Mem.erase, if_neg (h1 x hx).2]; exact R.olive x (h1 x hx).1

/-- The three output stores. -/
theorem stores_step {tc : Nat} (htc : tc < 256) {ie ce : Expr} {p : Val} {n : Nat} {oblk : Block}
    (l2 : lc 2 = some (.ptr ob oo)) (ho : m ob = some oblk) (hl : oo + 24 ≤ oblk.length)
    (hie : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ ie p)
    (hce : ∀ m, EvE Gen.prog ⟨lc, m, false⟩ ce (.int IntTy.u64 n))
    (hp : ptrPack p < 18446744073709551616) (hn : n < 18446744073709551616) :
    ∃ B : Block, ExS Gen.prog ⟨lc, m, false⟩ (tcStores tc ie ce) (.ret (some (.int IntTy.i32 1)))
        ⟨lc, m.upd ob B, false⟩ ∧ B.length = oblk.length ∧ B.take oo = oblk.take oo ∧
      Fld32 B oo tc ∧ Fld B (oo + 8) (ptrPack p) ∧ Fld B (oo + 16) n := by
  let B1 := splice oblk oo (encodeLE 4 tc)
  let B2 := splice B1 (oo + 8) (encodeLE 8 (ptrPack p))
  let B3 := splice B2 (oo + 16) (encodeLE 8 n)
  have e1 : B1.length = oblk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have e2 : B2.length = oblk.length := by
    rw [← e1]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have e3 : B3.length = oblk.length := by
    rw [← e2]; exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have fv : ∀ {m : Mem} {b : Block} {k}, m ob = some b → b.length = oblk.length → 8 + k ≤ 24 →
      EvE Gen.prog ⟨lc, m, false⟩ (tcF k) (.ptr ob (oo + 8 + k)) := by
    intro m b k hm hb hk
    have h1 := evFieldShift (off := 8) (evVarL (lc := lc) (m := m) (rr := false) l2) hm (by omega)
    have h2 := evFieldShift (off := 0) h1 hm (by omega)
    exact evFieldShift (off := k) h2 hm (by omega)
  have s1 : ExS Gen.prog ⟨lc, m, false⟩ (.store (.int ⟨32, false⟩) (.field (.var 2) 0)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ tc)))) .normal ⟨lc, m.upd ob B1, false⟩ :=
    exsStoreU32At (evFieldShift (off := 0) (evVarL l2) ho (by omega))
      (EvE.cast (EvE.const _) (evalCast_u32_i32_small tc htc)) rfl ho (by omega)
  have s2 := exsStorePtrAt (fv (m := m.upd ob B1) (b := B1) (k := 0) (Mem.upd_same _ _ _) e1 (by omega))
    (hie _) rfl (Mem.upd_same _ _ _) (by omega)
  rw [Mem.upd_upd] at s2
  have s3 := exsStoreU64At (fv (m := m.upd ob B2) (b := B2) (k := 8) (Mem.upd_same _ _ _) e2 (by omega))
    (hce _) rfl (Mem.upd_same _ _ _) (by omega)
  rw [Mem.upd_upd] at s3
  have f1 : Fld32 B1 oo tc := Fld32.splice_same (by omega) (by omega)
  have f2 : Fld B2 (oo + 8) (ptrPack p) := Fld.splice_same (by omega) hp
  refine ⟨B3, ExS.seq s1 (ExS.seq s2 (ExS.seq s3 (ExS.ret (EvE.const _)))), e3, ?_, ?_, ?_, ?_⟩
  · show (splice B2 _ _).take oo = _
    rw [take_splice (by omega) (by omega)]
    show (splice B1 _ _).take oo = _
    rw [take_splice (by omega) (by omega)]
    exact take_splice (by omega) (by omega)
  · have f3 : Fld32 B2 oo tc := f1.splice_other (by rw [encodeLE_length]; omega) (by omega)
    exact f3.splice_other (by rw [encodeLE_length]; omega) (by omega)
  · exact f2.splice_other (by rw [encodeLE_length]; omega) (by omega)
  · exact Fld.splice_same (by omega) hn

/-- Why a container loop whose specification is `r` may stop without success. -/
def LoopWhy (ht : α → Nat) (m' : Mem) (V : PV) (N depth : Nat) (r : Option (List α × Bytes)) : Prop :=
  r = none ∨ Low m' V N ∨
    ∃ ws rest, r = some (ws, rest) ∧ ∃ w ∈ ws, V.dl ≠ 0 ∧ V.dl < depth + 1 + ht w

/-- What the main loop must establish (`tail f s` is the specification of the
    rest of the container starting at an element). -/
def Loop0OK (ht : α → Nat) (L : List α → Mem → Nat → List Nat → Prop) (j : Nat) (L0 : Stmt)
    (tail : Nat → Bytes → Option (List α × Bytes)) (depth : Nat) (m0 : Mem) (pp pb sp ob : Nat)
    (inp : Bytes) (V0 : PV) (k0 e oo : Nat) : Prop :=
  ∀ (f : Nat) (lc : Locals) (m : Mem) (V : PV) (k : Nat) (own : List Nat) (xs : List α) (iv : Val)
    (cap : Nat), LoopSt L j depth m0 pp pb sp ob inp V0 oo lc m V k own xs iv cap →
    k0 < k → k ≤ e → xs.length ≤ k → V.err = V0.err → lc (j+7) = some (.int IntTy.i32 0) →
    3 * (valueSlice inp k e).length + 2 ≤ f →
    ∃ lc' m' V' k' own' xs' iv' cap', ExS Gen.prog ⟨lc, m, false⟩ L0 .normal ⟨lc', m', false⟩ ∧
      LoopSt L j depth m0 pp pb sp ob inp V0 oo lc' m' V' k' own' xs' iv' cap' ∧
      ((lc' (j+7) = some (.int IntTy.i32 0) ∧
          LoopWhy ht m' V0 inp.length depth (tail f (valueSlice inp k e))) ∨
        (lc' (j+7) = some (.int IntTy.i32 1) ∧ V'.err = V0.err ∧ xs' ≠ [] ∧
          ∃ ws rest, tail f (valueSlice inp k e) = some (ws, rest) ∧ xs' = xs ++ ws ∧
            k' = e - rest.length))

/-- What the clean-up loop must establish: all items released, item block left. -/
def Loop1OK (L : List α → Mem → Nat → List Nat → Prop) (j : Nat) (L1 : Stmt) (depth : Nat)
    (m0 : Mem) (pp pb sp ob : Nat) (inp : Bytes) (V0 : PV) (oo : Nat) : Prop :=
  ∀ (lc : Locals) (m : Mem) (V : PV) (k : Nat) (own : List Nat) (xs : List α) (iv : Val) (cap : Nat),
    LoopSt L j depth m0 pp pb sp ob inp V0 oo lc m V k own xs iv cap →
    ∃ lc' m' own', ExS Gen.prog ⟨lc, m, false⟩ L1 .normal ⟨lc', m', false⟩ ∧
      lc' 0 = lc 0 ∧ lc' 4 = lc 4 ∧ readAllocMeta m' = readAllocMeta m ∧
      RunAt m0 m' pp pb sp ob inp V0 V k own' ∧
      ((iv = .null ∧ own' = []) ∨ ∃ ab, iv = .ptr ab 0 ∧ own' = [ab])

theorem container_correct (hj : 6 ≤ j) {K tc : Nat} (hK : K < 128) (htc : tc < 256) {L0 L1 : Stmt}
    (mk : List α → Value) {ht : α → Nat} (hht : ∀ xs x, x ∈ xs → ht x + 1 ≤ (mk xs).height)
    (S : Stat m0 pp pb sp ob inp V0 k0 e oo f32) (hk0e : k0 < e)
    {tail : Nat → Bytes → Option (List α × Bytes)} {f : Nat} {full : Option (List α × Bytes)}
    (hfull : ∀ c r, skipWs (valueSlice inp (k0+1) e) = c :: r →
      full = if c.toNat = K then some ([], r) else tail f (c :: r))
    (hfull0 : skipWs (valueSlice inp (k0+1) e) = [] → full = none)
    (hf : 3 * (valueSlice inp (k0+1) e).length + 2 ≤ f)
    (htail0 : tail f [] = none)
    (hmk0 : ∀ (m : Mem) (blk : Block), m ob = some blk → oo + 24 ≤ blk.length → Fld32 blk oo tc →
      Fld blk (oo + 8) 0 → Fld blk (oo + 16) 0 → ValAt m ob oo (mk []) [])
    (hmk : ∀ (xs : List α) (m m' : Mem) (blk ablk : Block) (ab : Nat) (ids : List Nat), xs ≠ [] →
      m' ob = some blk → oo + 24 ≤ blk.length → Fld32 blk oo tc → ab < 4294967295 → ab ≠ ob →
      ab ≠ allocMetaBlockId → m ab = some ablk → 24 * xs.length ≤ ablk.length →
      Fld blk (oo + 8) (ptrPack (.ptr ab 0)) → Fld blk (oo + 16) xs.length → L xs m ab ids →
      (ab :: ids).Nodup → ob ∉ ab :: ids → (∀ x ∈ ab :: ids, m' x = m x) →
      ValAt m' ob oo (mk xs) (ab :: ids))
    (H0 : Loop0OK ht L j L0 tail depth m0 pp pb sp ob inp V0 k0 e oo)
    (H1 : Loop1OK L j L1 depth m0 pp pb sp ob inp V0 oo)
    (l0 : lc 0 = some (.ptr pp 0)) (l1 : lc 1 = some (.int IntTy.u64 depth))
    (l2 : lc 2 = some (.ptr ob oo)) (l3 : lc 3 = some (.ptr sp 0)) :
    TreePost depth (tcBody j K tc L0 L1) lc m0 pp pb sp ob inp V0 e oo
      (full.map fun r => (mk r.1, r.2)) := by
  obtain ⟨oblk, hob, hobl⟩ := S.obx
  let c1 := lc.upd 4 .null
  let c2 := c1.upd j (.int IntTy.u64 0)
  let c3 := c2.upd (j+1) (.int IntTy.u64 0)
  let c4 := c3.upd (j+7) (.int IntTy.i32 0)
  have u4 : ∀ i, i < 4 → c4 i = lc i := fun i hi => by
    simp [c4, c3, c2, c1, Locals.upd, show i ≠ 4 by omega, show i ≠ j by omega,
      show i ≠ j+1 by omega, show i ≠ j+7 by omega]
  have pre : ∀ {st o s'}, ExS Gen.prog ⟨c4, m0, false⟩ st o s' → ExS Gen.prog ⟨lc, m0, false⟩
      (.seq (.set 4 (.const .null)) (.seq (.set j tcZ64) (.seq (.set (j+1) tcZ64)
        (.seq (.set (j+7) (.const (.int ⟨32, true⟩ 0))) st)))) o s' := fun h =>
    ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (sbA_c64 _ 0 (by decide)))
      (ExS.seq (ExS.set (sbA_c64 _ 0 (by decide))) (ExS.seq (ExS.set (EvE.const _)) h)))
  have R0 := S.run
  obtain ⟨m1, V1, x1, R1, e1, o1⟩ := R0.adv S hk0e (lc := c4) ((u4 0 (by omega)).trans l0)
  obtain ⟨v, m2, V2, x2, x3, R2, e2, o2⟩ := R1.skip (d := j+5) (by omega) S hk0e
    (lc := c4) ((u4 0 (by omega)).trans l0)
  obtain ⟨hw1, hw2, hw3⟩ := wsPos_spec (inp := inp) (k := k0+1) S.he hk0e
  generalize wsPos inp (k0+1) e = k at R2 hw1 hw2 hw3
  let c5 := c4.upd (j+5) v
  have u5 : ∀ i, i ≠ j+5 → c5 i = c4 i := fun i hi => by simp [c5, Locals.upd, hi]
  have w0 : c5 0 = some (.ptr pp 0) := by rw [u5 0 (by omega), u4 0 (by omega)]; exact l0
  have w1 : c5 1 = some (.int IntTy.u64 depth) := by rw [u5 1 (by omega), u4 1 (by omega)]; exact l1
  have w2 : c5 2 = some (.ptr ob oo) := by rw [u5 2 (by omega), u4 2 (by omega)]; exact l2
  have w3 : c5 3 = some (.ptr sp 0) := by rw [u5 3 (by omega), u4 3 (by omega)]; exact l3
  have w4 : c5 4 = some .null := by
    rw [u5 4 (by omega)]
    simp [c4, c3, c2, c1, Locals.upd, show 4 ≠ j by omega, show 4 ≠ j+1 by omega, show 4 ≠ j+7 by omega]
  have wj : c5 j = some (.int IntTy.u64 0) := by
    rw [u5 j (by omega)]; simp [c4, c3, c2, Locals.upd]
  have wc : c5 (j+1) = some (.int IntTy.u64 0) := by
    rw [u5 (j+1) (by omega)]; simp [c4, c3, Locals.upd]
  have ws : c5 (j+7) = some (.int IntTy.i32 0) := by
    rw [u5 (j+7) (by omega)]; simp [c4, Locals.upd]
  have pre2 : ∀ {st o s'}, ExS Gen.prog ⟨c5, m2, false⟩ st o s' → ExS Gen.prog ⟨lc, m0, false⟩
      (.seq (.set 4 (.const .null)) (.seq (.set j tcZ64) (.seq (.set (j+1) tcZ64)
        (.seq (.set (j+7) (.const (.int ⟨32, true⟩ 0))) (.seq tsAdv (.seq (tsSkip (j+5))
          (.seq (tsStoreCur (j+5)) st))))))) o s' := fun h =>
    pre (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 h)))
  have hlt := evPtrLt (R2.evCur (rr := false) w0) (R2.evEnd (rr := false) S w0)
  have hlen : (valueSlice inp k e).length ≤ (valueSlice inp (k0+1) e).length := by
    rw [slice_len S.he, slice_len S.he]; omega
  -- everything after the empty-container test
  have main : (∀ {st s' o}, ExS Gen.prog ⟨c5, m2, false⟩ st o s' → ExS Gen.prog ⟨c5, m2, false⟩
        (.seq (.ite (.land (.bin .lt none psCUR psEND)
          (.bin .eq (some ⟨32, true⟩) tsByte (.const (.int ⟨32, true⟩ K))))
          (.seq tsAdv (tcStores tc (.const .null) tcZ64)) .skip) st) o s') →
      full = tail f (valueSlice inp k e) →
      TreePost depth (tcBody j K tc L0 L1) lc m0 pp pb sp ob inp V0 e oo
        (full.map fun r => (mk r.1, r.2)) := by
    intro hsk hres
    obtain ⟨l', m3, V3, k3, own3, xs3, iv3, cap3, y1, H3, hout⟩ := H0 f c5 m2 V2 k [] [] .null 0
      ⟨w0, w1, w2, w3, w4, wj, wc, R2, Or.inl ⟨rfl, rfl, rfl, rfl⟩, Nat.zero_le _⟩ (by omega) hw3
      (Nat.zero_le _) (e2.trans e1) ws (by omega)
    rcases hout with ⟨hs0, hwhy⟩ | ⟨hs1, herr, hne, ws', rest, hsp, hxs, hk3⟩
    · left
      obtain ⟨l'', m4, own4, y2, z0, z4, hmt4, R4, hown⟩ := H1 l' m3 V3 k3 own3 xs3 iv3 cap3 H3
      have hg : ExS Gen.prog ⟨l', m3, false⟩ (.ite (.var (j+7)) (tcStores tc (.var 4) (.var j)) .skip)
          .normal ⟨l', m3, false⟩ := ExS.ite (bc := false) (EvE.var hs0) (by rfl) ExS.skip
      have hfree : ∃ m5, ExS Gen.prog ⟨l'', m4, false⟩ (.ite (.var 4) (.freeAny (.var 4)) .skip) .normal
          ⟨l'', m5, false⟩ ∧ RunAt m0 m5 pp pb sp ob inp V0 V3 k3 [] ∧ readAllocMeta m5 = readAllocMeta m4 := by
        rcases hown with ⟨rfl, rfl⟩ | ⟨ab, rfl, rfl⟩
        · exact ⟨m4, ExS.ite (bc := false) (EvE.var (z4.trans H3.l4)) (by rfl) ExS.skip, R4, rfl⟩
        · have hlv := R4.olive ab (by simp)
          obtain ⟨ablk, hab⟩ := Option.isSome_iff_exists.mp hlv
          have hv := EvE.var (p := Gen.prog) (s := ⟨l'', m4, false⟩) (z4.trans H3.l4)
          exact ⟨m4.erase ab, ExS.ite (bc := true) hv (by rfl)
            (ExS.freeAny hv rfl (R4.fresh ab (by simp)).1 hab),
            R4.erase S (by simp) (by simp) (by simp), sbA_meta_erase (R4.fresh ab (by simp)).1⟩
      obtain ⟨m5, y3, R5, hmt5⟩ := hfree
      obtain ⟨m6, V6, y4, hF, hmt6⟩ := R5.set_error S (lc := l'') (z0.trans H3.l0)
      refine ⟨l'', m6, V6, pre2 (hsk (ExS.seq y1 (ExS.seq hg (ExS.seq y2 (ExS.seq y3
        (ExS.seq y4 (ExS.ret (EvE.const _)))))))), hF, ?_⟩
      rcases hwhy with h | h | ⟨ws, rest, h, w, hw, h1, h2⟩
      · exact Or.inl (by rw [hres, h]; rfl)
      · exact Or.inr (Or.inl (h.congr (hmt6.trans (hmt5.trans hmt4))))
      · have := hht ws w hw
        exact Or.inr (Or.inr ⟨mk ws, rest, by rw [hres, h]; rfl, h1, by omega⟩)
    · right
      rw [List.nil_append] at hxs; subst hxs
      rcases H3.items with ⟨_, _, h, _⟩ | ⟨ab, ablk, ids, rfl, h2, h3, h4, h5, h6, rfl, h8, h9⟩
      · exact absurd (List.eq_nil_of_length_eq_zero h) hne
      have hob3 : m3 ob = some oblk := (H3.run.ob_eq S).trans hob
      have hn32 : xs3.length < 4294967296 := Nat.lt_of_le_of_lt H3.hn S.hil
      obtain ⟨B, y2, b1, b2, b3, b4, b5⟩ := stores_step (tc := tc) htc (ie := .var 4) (ce := .var j)
        H3.l2 hob3 hobl (fun _ => EvE.var H3.l4) (fun _ => EvE.var H3.lj) (ptrPack_lt2 h2 (by decide))
        (by omega)
      have hnob : ob ∉ ab :: ids := fun h => (S.dead_ne (H3.run.fresh ob h).2).2.2.2.1 rfl
      have hV := hmk xs3 m3 (m3.upd ob B) B ablk ab ids hne (by simp) (by omega) b3 h2
        (fun h => hnob (by simp [h])) (H3.run.fresh ab (by simp)).1 h3 (by omega) b4 b5 h9 h8 hnob
        (fun x hx => Mem.upd_ne _ _ (by rintro rfl; exact hnob hx))
      refine ⟨l', _, V3, mk xs3, rest, ab :: ids, by rw [hres, hsp]; rfl, pre2 (hsk (ExS.seq y1
        (ExS.seq_ret (ExS.ite (bc := true) (EvE.var hs1) (by rfl) y2)))),
        H3.run.finish S herr hob b1 b2 hV, ?_⟩
      rw [← hk3]; exact H3.run.cur
  by_cases hke : k < e
  · obtain ⟨c, hc, hsl⟩ := slice_cons (inp := inp) hke S.he
    have hfe := hfull c _ (hw1.symm.trans hsl)
    have heq := (R2.evEq (K := K) hK hc w0).1
    by_cases hcK : c.toNat = K
    · right
      rw [if_pos hcK] at hfe
      obtain ⟨m3, V3, y1, R3, e3, o3⟩ := R2.adv S hke w0
      have hob3 : m3 ob = some oblk := (R3.ob_eq S).trans hob
      obtain ⟨B, y2, b1, b2, b3, b4, b5⟩ := stores_step (tc := tc) htc (ie := .const .null)
        (ce := tcZ64) (p := .null) (n := 0) w2 hob3 hobl (fun _ => EvE.const _)
        (fun _ => sbA_c64 _ 0 (by decide)) (by decide) (by decide)
      refine ⟨c5, _, V3, mk [], _, [], by rw [hfe]; rfl, pre2 (ExS.seq_ret (ExS.ite (bc := true)
        (EvE.land_true (gcond hlt hke) (truthy_boolVal true) (gcond heq hcK) (truthy_boolVal true))
        (truthy_boolVal true) (ExS.seq y1 y2))),
        R3.finish S (e3.trans (e2.trans e1)) hob b1 b2 (hmk0 _ B (by simp) (by omega) b3 b4 b5), ?_⟩
      show CurAt V3 pb _
      rw [slice_len S.he, show e - (e - (k+1)) = k + 1 by omega]; exact R3.cur
    · rw [if_neg hcK, ← hsl] at hfe
      refine main (fun h => ExS.seq (ExS.ite (bc := false) (EvE.land_true (gcond hlt hke)
        (truthy_boolVal true) (gcond' heq hcK) (truthy_boolVal false)) (truthy_boolVal false) ExS.skip) h)
        hfe
  · have hnil := slice_nil (inp := inp) (k := k) (e := e) (by omega)
    refine main (fun h => ExS.seq (ExS.ite (bc := false) (EvE.land_false (gcond' hlt hke)
      (truthy_boolVal false)) (truthy_boolVal false) ExS.skip) h) ?_
    rw [hnil, htail0]; exact hfull0 (hw1.symm.trans hnil)

end

end GlTF.C.Proofs
