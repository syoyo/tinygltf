import GlTF.C.Proofs.T7Stack
import GlTF.C.Proofs.T7SerResult

/-!
  Top-level proofs for `tg3json_stringify` (297) and `tg3json_stringify_pretty` (298),
  plus shared scratch/init helpers.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem evalCast_u64_zero' : evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by rfl

def outLenZeroVarStmt (olVar : Nat) : Stmt :=
  .ite (.var olVar) (.store (.int IntTy.u64) (.var olVar) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .skip

theorem outLenZeroVar_ex {olVar : Nat} {lc : Locals} {m : Mem} {ol : Option (Nat × Nat)}
    (h1 : lc olVar = some (olPtrS ol))
    (hmol : ∀ lb lo, ol = some (lb, lo) → ∃ olblk, m lb = some olblk ∧ lo + 8 ≤ olblk.length) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (outLenZeroVarStmt olVar) .normal ⟨lc, m', false⟩ ∧
      OLenVal m' ol 0 ∧
      (∀ x, (∀ lb lo, ol = some (lb, lo) → x ≠ lb) → m' x = m x) := by
  cases ol with
  | none =>
    exact ⟨m, ExS.ite (bc := false) (EvE.var h1) rfl ExS.skip, trivial, fun _ _ => rfl⟩
  | some p =>
    obtain ⟨lb, lo⟩ := p
    obtain ⟨olblk, hmlb, hlen⟩ := hmol lb lo rfl
    have hev : EvE Gen.prog ⟨lc, m, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) evalCast_u64_zero'
    have hst := store_int m lb lo olblk hmlb IntTy.u64 0 hlen
    have hex : ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) (.var olVar)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
        ⟨lc, m.upd lb (splice olblk lo (encodeLE 8 0)), false⟩ := ExS.store (EvE.var h1) hev rfl hst
    refine ⟨m.upd lb (splice olblk lo (encodeLE 8 0)),
      ExS.ite (bc := true) (EvE.var h1) rfl hex, ?_, ?_⟩
    · exact ⟨_, by simp [Mem.upd], Fld.splice_same hlen (by omega)⟩
    · intro x hx
      have hxl : x ≠ lb := hx lb lo rfl
      simp [Mem.upd, hxl]

/-- Call `299` on a `BufState` buffer and return its result through `retVar`. -/
theorem ser299_ret_seq {m0 : Mem} {sb nn retVar olVar bVar : Nat} {S : Nat → Prop}
    {ol : Option (Nat × Nat)} {lc : Locals} {m : Mem} {txt : Block} {okv : Nat}
    (hf : SerFrame m0 sb nn S) (hs : BufState m0 m sb nn S txt)
    (hokv : okv = 0 ∨ okv = 1)
    (hoklc : lc okVar = some (.int IntTy.i32 okv))
    (hol : lc olVar = some (olPtrS ol)) (hb : lc bVar = some (.ptr sb 0))
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ (r : Val) (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some retVar) 299 [.var okVar, .var olVar, .var bVar])
          (.ret (some (.var retVar)))) (.ret (some r)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → out x = m0 x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (okv = 1 ∧ ∃ dd dblk, r = .ptr dd 0 ∧ out dd = some dblk ∧ dblk.take txt.length = txt ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal out ol txt.length) := by
  obtain ⟨blk, ptr, cap, hw, ht, hxo⟩ := hs.holds
  have ha0 : EvE Gen.prog ⟨lc, m, false⟩ (.var okVar) (.int IntTy.i32 okv) := EvE.var hoklc
  have ha1 : EvE Gen.prog ⟨lc, m, false⟩ (.var olVar) (olPtrS ol) := EvE.var hol
  have ha2 : EvE Gen.prog ⟨lc, m, false⟩ (.var bVar) (.ptr sb 0) := EvE.var hb
  let S' : Nat → Prop := fun x => S x ∧ (∀ l q, ol = some (l, q) → x ≠ l)
  have hmol : ∀ l q, ol = some (l, q) → ∃ olblk, m l = some olblk ∧ q + 8 ≤ olblk.length ∧
      l ≠ allocMetaBlockId ∧ l ≠ sb ∧ (∀ db, ptr = .ptr db 0 → l ≠ db) := by
    intro l q hlo
    have hSl := hSlb l q hlo
    obtain ⟨olblk0, hm0l, hlenq⟩ := hmol0 l q hlo
    refine ⟨olblk0, by rw [hs.frame l hSl]; exact hm0l, hlenq, hf.S_ne_meta l hSl,
      BufState.ne_b hf hs hSl, ?_⟩
    intro db hpeq
    have hxo' := hxo l (Or.inl hSl)
    rw [hpeq] at hxo'
    simp [reserveOldIds] at hxo'
    exact hxo'
  have hS' : ∀ x, S' x → x ≠ sb ∧ x ≠ allocMetaBlockId ∧
      (∀ l q, ol = some (l, q) → x ≠ l) ∧ (∀ db, ptr = .ptr db 0 → x ≠ db) ∧
      (∃ xb, m x = some xb) := by
    intro x hxS
    have hx : S x := hxS.1
    refine ⟨BufState.ne_b hf hs hx, hf.S_ne_meta x hx, hxS.2, ?_, BufState.mem_some hf hs hx⟩
    intro db hpeq
    have hxo' := hxo x (Or.inl hx)
    rw [hpeq] at hxo'
    simp [reserveOldIds] at hxo'
    exact hxo'
  obtain ⟨r, out, hCall299, hfr, hp⟩ := stringify_result_call (d := retVar) hokv ha0 ha1 ha2 hw ht hmol hS'
  have hretEv : EvE Gen.prog ⟨lc.upd retVar r, out, false⟩ (.var retVar) r :=
    EvE.var (by simp [Locals.upd])
  refine ⟨r, lc.upd retVar r, out, ExS.seq hCall299 (ExS.ret hretEv), ?_, ?_⟩
  · intro x hx hox
    exact (hfr x ⟨hx, hox⟩).trans (hs.frame x hx)
  · rcases hp with ⟨hrn, hol0⟩ | ⟨⟨hok1, dd, dblk, hrp, houtd, htk, hlow, hnotS⟩, holen⟩
    · exact Or.inl ⟨hrn, hol0⟩
    · exact Or.inr ⟨⟨hok1, dd, dblk, hrp, houtd, htk, hlow, hnotS⟩, holen⟩

/-- Shared `296` → `299` → `return` sequence once the scratch writer buffer holds `[]`
    and `value` is non-null (`lc 0 = .ptr vb o`). -/
theorem serCore_seq {m0 : Mem} {sb nn olVar bVar nVar okVar retVar : Nat} {S : Nat → Prop}
    {vb o : Nat} {v : Value} {ids : List Nat}
    {ctx : SerCtx m0 sb nn S} {lc : Locals} {m : Mem} {ol : Option (Nat × Nat)}
    {ind : Nat} {indE : Expr}
    (hOl_ok : olVar ≠ okVar) (hB_ok : bVar ≠ okVar)
    (h0 : lc 0 = some (.ptr vb o))
    (hol : lc olVar = some (olPtrS ol))
    (hb : lc bVar = some (.ptr sb 0))
    (hn : lc nVar = some (.ptr nn 0))
    (hindE : EvE Gen.prog ⟨lc, m, false⟩ indE (.int IntTy.i32 ind))
    (hs : BufState m0 m sb nn S []) (hval : ValAt m0 vb o v ids)
    (hSids : ∀ x ∈ ids, S x) (hSvb : S vb) (hfit : IntFit v = true)
    (hind : ind < 32768) (hbud : vfValRank v < 32768)
    (hroom : (Write.dump ctx.fmt ind 0 v).length + 1048576 < 18446744073709551616)
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ (r : Val) (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.call (some okVar) 296 [.var bVar, .var 0, indE, .const (.int IntTy.i32 0), .var nVar])
          (.seq (.call (some retVar) 299 [.var okVar, .var olVar, .var bVar])
            (.ret (some (.var retVar))))) (.ret (some r)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → out x = m0 x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (∃ dd dblk, r = .ptr dd 0 ∧ out dd = some dblk ∧
          dblk.take (Write.dump ctx.fmt ind 0 v).length = Write.dump ctx.fmt ind 0 v ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal out ol (Write.dump ctx.fmt ind 0 v).length) := by
  have haB : EvE Gen.prog ⟨lc, m, false⟩ (.var bVar) (.ptr sb 0) := EvE.var hb
  have ha0v : EvE Gen.prog ⟨lc, m, false⟩ (.var 0) (.ptr vb o) := EvE.var h0
  have ha0d : EvE Gen.prog ⟨lc, m, false⟩ (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
  have han : EvE Gen.prog ⟨lc, m, false⟩ (.var nVar) (.ptr nn 0) := EvE.var hn
  obtain ⟨r296, m296, hCall296, hp296⟩ := stringify_value_ex_call
    (d := okVar) (blk := []) (text := []) haB ha0v hindE ha0d han hs hval hSids hSvb hfit hind (by omega) (by simpa using hroom)
  let lc1 := lc.upd okVar r296
  have hol1 : lc1 olVar = some (olPtrS ol) := by simp [lc1, Locals.upd, hol, hOl_ok]
  have hb1 : lc1 bVar = some (.ptr sb 0) := by simp [lc1, Locals.upd, hb, hB_ok]
  rcases hp296 with ⟨hr1, hs296⟩ | ⟨hr0, txt, hs296⟩
  · subst hr1
    have hOk1 : lc1 okVar = some (.int IntTy.i32 1) := by simp [lc1, Locals.upd]
    obtain ⟨r, lcf, out, hSeq, hfr, hp⟩ := ser299_ret_seq (retVar := retVar) (okv := 1)
      ctx.frame hs296 (Or.inr rfl) hOk1 hol1 hb1 hmol0 hSlb
    refine ⟨r, lcf, out, ExS.seq hCall296 hSeq, hfr, ?_⟩
    rcases hp with ⟨hrn, hol0⟩ | ⟨⟨_, dd, dblk, hrp, houtd, htk, hlow, hnotS⟩, holen⟩
    · exact Or.inl ⟨hrn, hol0⟩
    · exact Or.inr ⟨⟨dd, dblk, hrp, houtd, htk, hlow, hnotS⟩, holen⟩
  · subst hr0
    have hOk0 : lc1 okVar = some (.int IntTy.i32 0) := by simp [lc1, Locals.upd]
    obtain ⟨r, lcf, out, hSeq, hfr, hp⟩ := ser299_ret_seq (retVar := retVar) (okv := 0)
      ctx.frame hs296 (Or.inl rfl) hOk0 hol1 hb1 hmol0 hSlb
    refine ⟨r, lcf, out, ExS.seq hCall296 hSeq, hfr, ?_⟩
    rcases hp with ⟨hrn, hol0⟩ | ⟨⟨hok1, _⟩, _⟩
    · exact Or.inl ⟨hrn, hol0⟩
    · exact absurd hok1 (by decide)


theorem splice_zeros32 (blk : Block) (hblk : blk = List.replicate 32 0) (o : Nat) (ho : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24) :
    splice blk o (encodeLE 8 0) = List.replicate 32 0 := by
  subst hblk
  rcases ho with rfl | rfl | rfl | rfl <;> decide

def sInitP0 (bVar : Nat) : Stmt := .store .ptr (.field (.var bVar) 0) (.const .null)
def sInitP8 (bVar : Nat) : Stmt := .store .ptr (.field (.var bVar) 8) (.const .null)
def sInitU16 (bVar : Nat) : Stmt :=
  .store (.int IntTy.u64) (.field (.var bVar) 16) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def sInitU24 (bVar : Nat) : Stmt :=
  .store (.int IntTy.u64) (.field (.var bVar) 24) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))

def serInitCont (bVar : Nat) (rest : Stmt) : Stmt :=
  .seq (sInitP0 bVar) (.seq (sInitP8 bVar) (.seq (sInitU16 bVar) (.seq (sInitU24 bVar) rest)))

theorem serInitCont_ex {lc : Locals} {m : Mem} {bVar sb : Nat} {rest : Stmt} {r : Outcome} {s' : State}
    (hb : lc bVar = some (.ptr sb 0)) (hm : m sb = some (List.replicate 32 0))
    (hrest : ExS Gen.prog ⟨lc, m, false⟩ rest r s') :
    ExS Gen.prog ⟨lc, m, false⟩ (serInitCont bVar rest) r s' := by
  have ha0 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var bVar) 0) (.ptr sb 0) := evField0 hb hm (by simp)
  have hs0 := store_ptr_fld (o := 0) hm (by simp) .null
  have e0 : m.upd sb (splice (List.replicate 32 0) 0 (encodeLE 8 (ptrPack .null))) = m := by
    have hz : splice (List.replicate 32 0) 0 (encodeLE 8 (ptrPack (.null : Val))) = List.replicate 32 0 :=
      splice_zeros32 _ rfl 0 (Or.inl rfl)
    rw [hz]
    funext x
    simp only [Mem.upd]
    by_cases hx : x = sb <;> simp [hx, hm]
  have st1 : ExS Gen.prog ⟨lc, m, false⟩ (sInitP0 bVar) .normal ⟨lc, m, false⟩ :=
    ExS.store ha0 (EvE.const .null) rfl (by rw [hs0, e0])
  have ha8 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var bVar) 8) (.ptr sb 8) := evField0 hb hm (by simp)
  have hs8 := store_ptr_fld (o := 8) hm (by simp) .null
  have e8 : m.upd sb (splice (List.replicate 32 0) 8 (encodeLE 8 (ptrPack .null))) = m := by
    have hz : splice (List.replicate 32 0) 8 (encodeLE 8 (ptrPack (.null : Val))) = List.replicate 32 0 :=
      splice_zeros32 _ rfl 8 (Or.inr (Or.inl rfl))
    rw [hz]
    funext x
    simp only [Mem.upd]
    by_cases hx : x = sb <;> simp [hx, hm]
  have st2 : ExS Gen.prog ⟨lc, m, false⟩ (sInitP8 bVar) .normal ⟨lc, m, false⟩ :=
    ExS.store ha8 (EvE.const .null) rfl (by rw [hs8, e8])
  have ha16 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var bVar) 16) (.ptr sb 16) := evField0 hb hm (by simp)
  have evC : EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_zero'
  have hs16 := store_u64_fld (o := 16) hm (by simp) 0
  have e16 : m.upd sb (splice (List.replicate 32 0) 16 (encodeLE 8 0)) = m := by
    have hz := splice_zeros32 (List.replicate 32 0) rfl 16 (Or.inr (Or.inr (Or.inl rfl)))
    rw [hz]
    funext x
    simp only [Mem.upd]
    by_cases hx : x = sb <;> simp [hx, hm]
  have st3 : ExS Gen.prog ⟨lc, m, false⟩ (sInitU16 bVar) .normal ⟨lc, m, false⟩ :=
    ExS.store ha16 evC rfl (by rw [hs16, e16])
  have ha24 : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var bVar) 24) (.ptr sb 24) := evField0 hb hm (by simp)
  have hs24 := store_u64_fld (o := 24) hm (by simp) 0
  have e24 : m.upd sb (splice (List.replicate 32 0) 24 (encodeLE 8 0)) = m := by
    have hz := splice_zeros32 (List.replicate 32 0) rfl 24 (Or.inr (Or.inr (Or.inr rfl)))
    rw [hz]
    funext x
    simp only [Mem.upd]
    by_cases hx : x = sb <;> simp [hx, hm]
  have st4 : ExS Gen.prog ⟨lc, m, false⟩ (sInitU24 bVar) .normal ⟨lc, m, false⟩ :=
    ExS.store ha24 evC rfl (by rw [hs24, e24])
  exact ExS.seq st1 (ExS.seq st2 (ExS.seq st3 (ExS.seq st4 hrest)))

theorem serScratch2_ex {m0 : Mem} {lc : Locals} {bVar nVar : Nat}
    (hbn : bVar ≠ nVar)
    (hm_sb : m0 stackBlockBase = none) (hm_nn : m0 (stackBlockBase + 1) = none) :
    ExS Gen.prog ⟨lc, m0, false⟩
      (.seq (.ext (.stack 32) (some bVar) []) (.ext (.stack 64) (some nVar) [])) .normal
      ⟨((lc.upd bVar (.ptr stackBlockBase 0)).upd nVar (.ptr (stackBlockBase + 1) 0)),
        (m0.upd stackBlockBase (List.replicate 32 0)).upd (stackBlockBase + 1) (List.replicate 64 0), false⟩ := by
  let m0s := m0.upd stackBlockBase (List.replicate 32 0)
  have hm0s_sb : m0s stackBlockBase = some (List.replicate 32 0) := by simp [m0s, Mem.upd]
  have hm0s_nn : m0s (stackBlockBase + 1) = none := by
    have hne : stackBlockBase + 1 ≠ stackBlockBase := by omega
    simp only [m0s, Mem.upd]
    rw [ite_eq_right hne, hm_nn]
  have hff1 : findFreeBlock m0 stackBlockBase 65536 = some stackBlockBase := by
    rw [findFreeBlock]
    simp [hm_sb]
  have hext1 : extStep (.stack 32) m0 [] = .ok (.ptr stackBlockBase 0, m0s) := by
    simp [extStep, hff1, m0s]
  have hEx1 : ExS Gen.prog ⟨lc, m0, false⟩ (.ext (.stack 32) (some bVar) []) .normal
      ⟨lc.upd bVar (.ptr stackBlockBase 0), m0s, false⟩ :=
    ExS.ext EvArgs.nil rfl hext1
  have hff2 : findFreeBlock m0s stackBlockBase 65536 = some (stackBlockBase + 1) := by
    rw [findFreeBlock]
    have hc1 : (m0s stackBlockBase).isSome = true := by rw [hm0s_sb]; rfl
    rw [ite_eq_left hc1]
    rw [findFreeBlock]
    have hc2 : (m0s (stackBlockBase + 1)).isSome = false := by rw [hm0s_nn]; rfl
    simp [hc2]
  have hext2 : extStep (.stack 64) m0s [] =
      .ok (.ptr (stackBlockBase + 1) 0, m0s.upd (stackBlockBase + 1) (List.replicate 64 0)) := by
    simp [extStep, hff2]
  exact ExS.seq hEx1 (by exact ExS.ext EvArgs.nil rfl hext2)

def serMPre (m0 : Mem) : Mem :=
  (m0.upd stackBlockBase (List.replicate 32 0)).upd (stackBlockBase + 1) (List.replicate 64 0)

theorem serMPre_facts {m0 : Mem}
    (hm_sb : m0 stackBlockBase = none) (hm_nn : m0 (stackBlockBase + 1) = none) :
    serMPre m0 stackBlockBase = some (List.replicate 32 0) ∧
    serMPre m0 (stackBlockBase + 1) = some (List.replicate 64 0) ∧
    (∀ x, x ≠ stackBlockBase → x ≠ stackBlockBase + 1 → serMPre m0 x = m0 x) := by
  have hne1 : stackBlockBase ≠ stackBlockBase + 1 := by omega
  refine ⟨by simp [serMPre, Mem.upd, hne1, Ne.symm hne1],
    by simp [serMPre, Mem.upd, hne1, Ne.symm hne1], ?_⟩
  intro x hxb hxn
  simp [serMPre, Mem.upd, hxb, hxn]

/-- The next two scratch blocks, including when a caller owns stack slots. -/
structure SerScratch (m : Mem) (base : Nat) where
  depth : Nat
  base_eq : base = stackSlot depth
  stack : StackPrefix m depth
  room : depth + 7 ≤ 65536
  bound : base + 1 < allocMetaBlockId
  first : m base = none
  second : m (base+1) = none
  find1 : findFreeBlock m stackBlockBase 65536 = some base
  find2 : findFreeBlock (m.upd base (List.replicate 32 0)) stackBlockBase 65536 = some (base+1)

def SerScratch.top {m : Mem} (st : StackPrefix m 0) : SerScratch m stackBlockBase := by
  have h1 : stackBlockBase = stackSlot 0 := by unfold stackSlot; omega
  have h2 : stackBlockBase + 1 = stackSlot 1 := by unfold stackSlot; omega
  refine ⟨0, h1, st, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact (stackSlot_bounds (by decide : 1 < 65536)).2.2
  · rw [h1]; exact st.free 0 (by decide) (by decide)
  · rw [h2]; exact st.free 1 (by decide) (by decide)
  · rw [h1]; exact st.find (by decide)
  · rw [h2]
    have hpush := (st.push (by decide) (List.replicate 32 0)).find (by decide)
    rw [← h1] at hpush
    simpa using hpush

def SerScratch.nested {m : Mem} {depth : Nat} (st : StackPrefix m depth)
    (room : depth+7 ≤ 65536) : SerScratch m (stackSlot depth) := by
  have eq : stackSlot depth + 1 = stackSlot (depth+1) := by unfold stackSlot; omega
  refine ⟨depth, rfl, st, room, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact (stackSlot_bounds (by omega : depth+1 < 65536)).2.2
  · exact st.free depth (by omega) (by omega)
  · rw [eq]; exact st.free (depth+1) (by omega) (by omega)
  · exact st.find (by omega)
  · rw [eq]; exact (st.push (by omega) (List.replicate 32 0)).find (by omega)

def serMkCtx {depth : Nat} {m0 : Mem} {b nn : Nat} {S : Nat → Prop}
    {fmt : Binary64 → Block}
    (hb : b = stackSlot depth) (hnn : nn = stackSlot (depth + 1))
    (stack0 : StackPrefix m0 depth) (room : depth + 7 ≤ 65536)
    (hSlive : ∀ x, S x → ∃ blk, m0 x = some blk)
    (hSmeta : ∀ x, S x → x ≠ allocMetaBlockId)
    (lit0 : m0 4096 = some Gen.literals) (litS : S 4096)
    (hfmt : fmt = Dtoa.canonicalFmt) :
    SerCtx m0 b nn S := by
  have hb_free : m0 b = none := by
    rw [hb]
    exact stack0.free depth (Nat.le_refl _) (by omega)
  have hnn_free : m0 nn = none := by
    rw [hnn]
    exact stack0.free (depth + 1) (by omega) (by omega)
  have hxb : ∀ x, S x → x ≠ b := by
    intro x hx heq
    obtain ⟨blk, hblk⟩ := hSlive _ hx
    rw [heq, hb_free] at hblk
    cases hblk
  have hxn : ∀ x, S x → x ≠ nn := by
    intro x hx heq
    obtain ⟨blk, hblk⟩ := hSlive _ hx
    rw [heq, hnn_free] at hblk
    cases hblk
  refine {
    fmt := fmt
    frame := {
      nn_ne_b := by rw [hnn, hb]; unfold stackSlot; omega
      nn_ne_meta := by
        rw [hnn]; exact Nat.ne_of_lt (stackSlot_bounds (by omega : depth + 1 < 65536)).2.2
      not_S_b := fun h => hxb _ h rfl
      not_S_nn := fun h => hxn _ h rfl
      S_ne_meta := hSmeta
      S_live0 := hSlive
    }
    lit0 := lit0
    litS := litS
    fmt_canon := hfmt
    depth := depth
    stack0 := stack0
    slot_b := hb
    slot_nn := hnn
    room := room
  }

theorem serMkBufState {base : Nat} {m0 m : Mem} {b nn : Nat} {S : Nat → Prop}
    (ctx : SerCtx m0 b nn S)
    (hmb : m b = some (List.replicate 32 0)) (hmn : m nn = some (List.replicate 64 0))
    (hbm0 : b = base) (hnm0 : nn = base + 1)
    (bound : base+1 < allocMetaBlockId) (hm_sb : m0 base = none) (hm_nn : m0 (base + 1) = none)
    (hfr : ∀ x, x ≠ base → x ≠ base + 1 → m x = m0 x) :
    BufState m0 m b nn S [] := by
  have hbnon : b ≠ allocMetaBlockId := by omega
  obtain ⟨hw, ht⟩ := WriterBuffer.initial hmb hbnon
  have hxb : ∀ x, S x → x ≠ base := by
    intro x hx heq
    obtain ⟨blk, hblk⟩ := ctx.frame.S_live0 _ hx
    rw [heq, hm_sb] at hblk
    cases hblk
  have hxn : ∀ x, S x → x ≠ base + 1 := by
    intro x hx heq
    obtain ⟨blk, hblk⟩ := ctx.frame.S_live0 _ hx
    rw [heq, hm_nn] at hblk
    cases hblk
  refine {
    holds := ⟨List.replicate 32 0, .null, 0, hw, ht, fun x _ => by simp [reserveOldIds]⟩
    frame := fun x hx => hfr x (hxb x hx) (hxn x hx)
    nn_blk := ⟨List.replicate 64 0, hmn, by simp⟩
    stack_eq := fun x _ _ hxb' hxn' => hfr x
      (fun h => hxb' (by rw [h, hbm0]))
      (fun h => hxn' (by rw [h, hnm0]))
  }


/-! ## 297 `tg3json_stringify` -/

def s297_nullGuard (olVar : Nat) : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 0))
    (.seq (outLenZeroVarStmt olVar) (.ret (some (.const .null)))) .skip

def s297_core (bVar nVar okVar retVar olVar : Nat) : Stmt :=
  .seq (.call (some okVar) 296 [(.var bVar), (.var 0), (.const (.int IntTy.i32 0)), (.const (.int IntTy.i32 0)), (.var nVar)])
    (.seq (.call (some retVar) 299 [(.var okVar), (.var olVar), (.var bVar)])
      (.ret (some (.var retVar))))

def s297_body : Stmt :=
  .seq (.ext (.stack 32) (some 2) [])
    (.seq (.ext (.stack 64) (some 3) [])
      (serInitCont 2
        (.seq (s297_nullGuard 1)
          (s297_core 2 3 4 5 1))))

theorem body297_eq : Gen.tg3json_stringify.body = s297_body := by rfl

theorem stringify_body_ex {base : Nat} {m0 : Mem} {S : Nat → Prop}
    {vb o : Nat} {v : Value} {ids : List Nat}
    {fmt : Binary64 → Block}
    {lc : Locals} {ol : Option (Nat × Nat)}
    (h0 : lc 0 = some (.ptr vb o)) (h1 : lc 1 = some (olPtrS ol))
    (scratch : SerScratch m0 base)
    (hSlive : ∀ x, S x → ∃ blk, m0 x = some blk)
    (hSmeta : ∀ x, S x → x ≠ allocMetaBlockId)
    (lit0 : m0 4096 = some Gen.literals) (litS : S 4096)
    (hfmt : fmt = Dtoa.canonicalFmt)
    (hval : ValAt m0 vb o v ids) (hSids : ∀ x ∈ ids, S x) (hSvb : S vb)
    (hfit : IntFit v = true) (hbud : vfValRank v < 32768)
    (hroom : (Write.dump fmt 0 0 v).length + 1048576 < 18446744073709551616)
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ (r : Val) (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m0, false⟩ Gen.tg3json_stringify.body (.ret (some r)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → out x = m0 x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (∃ dd dblk, r = .ptr dd 0 ∧ out dd = some dblk ∧
          dblk.take (Write.dump fmt 0 0 v).length = Write.dump fmt 0 0 v ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal out ol (Write.dump fmt 0 0 v).length) := by
  obtain ⟨depth,base_eq,stack0,room2,bound,hm_sb,hm_nn,hff1,hff2⟩ := scratch
  have slot_nn : base + 1 = stackSlot (depth + 1) := by rw [base_eq]; unfold stackSlot; omega
  let ctx := serMkCtx (m0 := m0) (b := base) (nn := base + 1) (S := S)
    base_eq slot_nn stack0 room2 hSlive hSmeta lit0 litS hfmt
  let m0s := m0.upd base (List.replicate 32 0)
  have hm0s_sb : m0s base = some (List.replicate 32 0) := by simp [m0s, Mem.upd]
  have hm0s_nn : m0s (base + 1) = none := by
    have hne : base + 1 ≠ base := by omega
    simp only [m0s, Mem.upd]
    rw [ite_eq_right hne, hm_nn]
  have hext1 : extStep (.stack 32) m0 [] = .ok (.ptr base 0, m0s) := by
    simp [extStep, hff1, m0s]
  have hEx1 : ExS Gen.prog ⟨lc, m0, false⟩ (.ext (.stack 32) (some 2) []) .normal
      ⟨lc.upd 2 (.ptr base 0), m0s, false⟩ := ExS.ext EvArgs.nil rfl hext1
  have hext2 : extStep (.stack 64) m0s [] =
      .ok (.ptr (base + 1) 0, m0s.upd (base + 1) (List.replicate 64 0)) := by
    change findFreeBlock m0s stackBlockBase 65536 = some (base+1) at hff2
    simp [extStep, hff2]
  let lc1 := (lc.upd 2 (.ptr base 0)).upd 3 (.ptr (base + 1) 0)
  let m_pre := m0s.upd (base + 1) (List.replicate 64 0)
  have hEx2 : ExS Gen.prog ⟨lc.upd 2 (.ptr base 0), m0s, false⟩
      (.ext (.stack 64) (some 3) []) .normal ⟨lc1, m_pre, false⟩ :=
    ExS.ext EvArgs.nil rfl hext2
  have hm_pre_sb : m_pre base = some (List.replicate 32 0) := by
    have hne : base ≠ base + 1 := by omega
    simp [m_pre, Mem.upd, hne, Ne.symm hne, hm0s_sb]
  have hm_pre_nn : m_pre (base + 1) = some (List.replicate 64 0) := by
    simp [m_pre, Mem.upd]
  have hfr_pre : ∀ x, x ≠ base → x ≠ base + 1 → m_pre x = m0 x := by
    intro x hxb hxn
    simp [m_pre, m0s, Mem.upd, hxb, hxn]
  have hsbuf : BufState m0 m_pre base (base + 1) S [] :=
    serMkBufState ctx hm_pre_sb hm_pre_nn rfl rfl bound hm_sb hm_nn hfr_pre
  have l1_0 : lc1 0 = some (.ptr vb o) := by simp [lc1, Locals.upd, h0]
  have l1_1 : lc1 1 = some (olPtrS ol) := by simp [lc1, Locals.upd, h1]
  have l1_2 : lc1 2 = some (.ptr base 0) := by simp [lc1, Locals.upd]
  have l1_3 : lc1 3 = some (.ptr (base + 1) 0) := by simp [lc1, Locals.upd]
  have hindE : EvE Gen.prog ⟨lc1, m_pre, false⟩ (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
  obtain ⟨r, lcf, out, hCoreEx, hfr, hp⟩ := serCore_seq (m0 := m0) (sb := base) (nn := base + 1)
      (olVar := 1) (bVar := 2) (nVar := 3) (okVar := 4) (retVar := 5)
      (S := S) (vb := vb) (o := o) (v := v) (ids := ids) (ctx := ctx) (lc := lc1) (m := m_pre) (ol := ol)
      (ind := 0) (indE := (.const (.int IntTy.i32 0)))
      (by decide) (by decide) l1_0 l1_1 l1_2 l1_3 hindE hsbuf hval hSids hSvb hfit (by omega) hbud hroom hmol0 hSlb
  have hNotNull : EvE Gen.prog ⟨lc1, m_pre, false⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal false) :=
    evLnotPtr (EvE.var l1_0)
  have hGuard : ExS Gen.prog ⟨lc1, m_pre, false⟩ (s297_nullGuard 1) .normal ⟨lc1, m_pre, false⟩ :=
    ExS.ite (bc := false) hNotNull (truthy_boolVal false) ExS.skip
  have hRest : ExS Gen.prog ⟨lc1, m_pre, false⟩ (.seq (s297_nullGuard 1) (s297_core 2 3 4 5 1))
      (.ret (some r)) ⟨lcf, out, false⟩ := ExS.seq hGuard hCoreEx
  have hInit : ExS Gen.prog ⟨lc1, m_pre, false⟩ (serInitCont 2 (.seq (s297_nullGuard 1) (s297_core 2 3 4 5 1)))
      (.ret (some r)) ⟨lcf, out, false⟩ := serInitCont_ex l1_2 hm_pre_sb hRest
  refine ⟨r, lcf, out, ?_, hfr, hp⟩
  rw [body297_eq]
  exact ExS.seq hEx1 (ExS.seq hEx2 hInit)

/-- Top-level correctness for `tg3json_stringify` (297) as `callFunc`. -/
theorem stringify_callFunc_ok {m0 : Mem} {S : Nat → Prop}
    {vb o : Nat} {v : Value} {ids : List Nat}
    {fmt : Binary64 → Block}
    {ol : Option (Nat × Nat)}
    (stack0 : StackPrefix m0 0)
    (hSlive : ∀ x, S x → ∃ blk, m0 x = some blk)
    (hSmeta : ∀ x, S x → x ≠ allocMetaBlockId)
    (lit0 : m0 4096 = some Gen.literals) (litS : S 4096)
    (hfmt : fmt = Dtoa.canonicalFmt)
    (hval : ValAt m0 vb o v ids) (hSids : ∀ x ∈ ids, S x) (hSvb : S vb)
    (hfit : IntFit v = true) (hbud : vfValRank v < 32768)
    (hroom : (Write.dump fmt 0 0 v).length + 1048576 < 18446744073709551616)
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ K r outMem, ∀ n, K ≤ n →
      callFunc Gen.prog n 297 [(.ptr vb o), olPtrS ol] m0 = .ok (some r, outMem) ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → outMem x = m0 x) ∧
      ((r = .null ∧ OLenVal outMem ol 0) ∨
        (∃ dd dblk, r = .ptr dd 0 ∧ outMem dd = some dblk ∧
          dblk.take (Write.dump fmt 0 0 v).length = Write.dump fmt 0 0 v ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal outMem ol (Write.dump fmt 0 0 v).length) := by
  let lc0 := frameLocals [0, 1] [(.ptr vb o), olPtrS ol]
  have h0 : lc0 0 = some (.ptr vb o) := by simp only [lc0, frameLocals, List.idxOf?]; rfl
  have h1 : lc0 1 = some (olPtrS ol) := by simp only [lc0, frameLocals, List.idxOf?]; rfl
  obtain ⟨r, lcf, out, hex, hfr, hp⟩ := stringify_body_ex (m0 := m0) (S := S)
      (vb := vb) (o := o) (v := v) (ids := ids) (fmt := fmt)
      (lc := lc0) (ol := ol)
      h0 h1 (SerScratch.top stack0) hSlive hSmeta lit0 litS hfmt
      hval hSids hSvb hfit hbud hroom hmol0 hSlb
  obtain ⟨K, hK⟩ := callFunc_of_ExS (f := 297) (fn := Gen.tg3json_stringify)
      (args := [(.ptr vb o), olPtrS ol]) (m := m0) (v := some r) (s' := ⟨lcf, out, false⟩)
      rfl rfl hex
  exact ⟨K, r, out, fun n hn => ⟨hK n hn, hfr, hp⟩⟩

/-! ## 298 `tg3json_stringify_pretty` -/

def s298_nullGuard (olVar : Nat) : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 0))
    (.seq (outLenZeroVarStmt olVar) (.ret (some (.const .null)))) .skip

def s298_indExpr : Expr :=
  .cond (.bin .gt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0))) (.var 1) (.const (.int IntTy.i32 0))

def s298_core (bVar nVar okVar retVar olVar : Nat) : Stmt :=
  .seq (.call (some okVar) 296 [(.var bVar), (.var 0), s298_indExpr, (.const (.int IntTy.i32 0)), (.var nVar)])
    (.seq (.call (some retVar) 299 [(.var okVar), (.var olVar), (.var bVar)])
      (.ret (some (.var retVar))))

def s298_body : Stmt :=
  .seq (.ext (.stack 32) (some 3) [])
    (.seq (.ext (.stack 64) (some 4) [])
      (serInitCont 3
        (.seq (s298_nullGuard 2)
          (s298_core 3 4 5 6 2))))

theorem body298_eq : Gen.tg3json_stringify_pretty.body = s298_body := by rfl

private theorem evalBin_gt_i32 (a : Nat) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0) =
      .ok (boolVal (decide (IntTy.i32.toInt a > (0 : Int)))) := by
  simp only [evalBin, evalBinInt, binInt, intOf, isPtr, Bool.false_and, ite_false, IntTy.i32]
  have h0 : ({ width := 32, signed := true } : IntTy).toInt 0 = (0 : Int) := by rfl
  simp [boolVal, h0, gt_iff_lt]

theorem indExpr_ev {lc : Locals} {m : Mem} {indRaw : Nat}
    (h1 : lc 1 = some (.int IntTy.i32 indRaw)) :
    EvE Gen.prog ⟨lc, m, false⟩ s298_indExpr
      (.int IntTy.i32 (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0)) := by
  have hvar : EvE Gen.prog ⟨lc, m, false⟩ (.var 1) (.int IntTy.i32 indRaw) := EvE.var h1
  have hzero : EvE Gen.prog ⟨lc, m, false⟩ (.const (.int IntTy.i32 0)) (.int IntTy.i32 0) := EvE.const _
  have hgt : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .gt (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
      (boolVal (decide (IntTy.i32.toInt indRaw > (0 : Int)))) :=
    EvE.bin hvar hzero (evalBin_gt_i32 indRaw)
  by_cases hcond : decide (IntTy.i32.toInt indRaw > (0 : Int)) = true
  · have hbc : truthy (boolVal (decide (IntTy.i32.toInt indRaw > (0 : Int)))) = .ok true := by
      simp [boolVal, hcond, truthy]
    have hv : EvE Gen.prog ⟨lc, m, false⟩ (if true then (.var 1 : Expr) else .const (.int IntTy.i32 0))
        (.int IntTy.i32 indRaw) := by simpa using hvar
    have hcondv : EvE Gen.prog ⟨lc, m, false⟩ s298_indExpr (.int IntTy.i32 indRaw) := by
      simpa [s298_indExpr] using (EvE.cond hgt hbc hv)
    simpa [hcond] using hcondv
  · have hfalse : decide (IntTy.i32.toInt indRaw > (0 : Int)) = false := by
      cases h : decide (IntTy.i32.toInt indRaw > (0 : Int)) <;> simp_all
    have hbc : truthy (boolVal (decide (IntTy.i32.toInt indRaw > (0 : Int)))) = .ok false := by
      simp [boolVal, hfalse, truthy]
    have hv : EvE Gen.prog ⟨lc, m, false⟩ (if false then (.var 1 : Expr) else .const (.int IntTy.i32 0))
        (.int IntTy.i32 0) := by simpa using hzero
    have hcondv : EvE Gen.prog ⟨lc, m, false⟩ s298_indExpr (.int IntTy.i32 0) := by
      simpa [s298_indExpr] using (EvE.cond hgt hbc hv)
    simpa [hfalse] using hcondv

theorem stringify_pretty_body_ex {base : Nat} {m0 : Mem} {S : Nat → Prop}
    {vb o : Nat} {v : Value} {ids : List Nat}
    {fmt : Binary64 → Block}
    {lc : Locals} {ol : Option (Nat × Nat)} {indRaw : Nat}
    (h0 : lc 0 = some (.ptr vb o)) (h1 : lc 1 = some (.int IntTy.i32 indRaw)) (h2 : lc 2 = some (olPtrS ol))
    (scratch : SerScratch m0 base)
    (hSlive : ∀ x, S x → ∃ blk, m0 x = some blk)
    (hSmeta : ∀ x, S x → x ≠ allocMetaBlockId)
    (lit0 : m0 4096 = some Gen.literals) (litS : S 4096)
    (hfmt : fmt = Dtoa.canonicalFmt)
    (hval : ValAt m0 vb o v ids) (hSids : ∀ x ∈ ids, S x) (hSvb : S vb)
    (hfit : IntFit v = true) (hbud : vfValRank v < 32768)
    (hindRaw : indRaw < 32768)
    (hroom : (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length + 1048576 < 18446744073709551616)
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ (r : Val) (lcf : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m0, false⟩ Gen.tg3json_stringify_pretty.body (.ret (some r)) ⟨lcf, out, false⟩ ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → out x = m0 x) ∧
      ((r = .null ∧ OLenVal out ol 0) ∨
        (∃ dd dblk, r = .ptr dd 0 ∧ out dd = some dblk ∧
          dblk.take (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length =
            Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal out ol (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length) := by
  obtain ⟨depth,base_eq,stack0,room2,bound,hm_sb,hm_nn,hff1,hff2⟩ := scratch
  have slot_nn : base + 1 = stackSlot (depth + 1) := by rw [base_eq]; unfold stackSlot; omega
  let ctx := serMkCtx (m0 := m0) (b := base) (nn := base + 1) (S := S)
    base_eq slot_nn stack0 room2 hSlive hSmeta lit0 litS hfmt
  let m0s := m0.upd base (List.replicate 32 0)
  have hm0s_sb : m0s base = some (List.replicate 32 0) := by simp [m0s, Mem.upd]
  have hm0s_nn : m0s (base + 1) = none := by
    have hne : base + 1 ≠ base := by omega
    simp only [m0s, Mem.upd]
    rw [ite_eq_right hne, hm_nn]
  have hext1 : extStep (.stack 32) m0 [] = .ok (.ptr base 0, m0s) := by
    simp [extStep, hff1, m0s]
  have hEx1 : ExS Gen.prog ⟨lc, m0, false⟩ (.ext (.stack 32) (some 3) []) .normal
      ⟨lc.upd 3 (.ptr base 0), m0s, false⟩ := ExS.ext EvArgs.nil rfl hext1
  have hext2 : extStep (.stack 64) m0s [] =
      .ok (.ptr (base + 1) 0, m0s.upd (base + 1) (List.replicate 64 0)) := by
    change findFreeBlock m0s stackBlockBase 65536 = some (base+1) at hff2
    simp [extStep, hff2]
  let lc1 := (lc.upd 3 (.ptr base 0)).upd 4 (.ptr (base + 1) 0)
  let m_pre := m0s.upd (base + 1) (List.replicate 64 0)
  have hEx2 : ExS Gen.prog ⟨lc.upd 3 (.ptr base 0), m0s, false⟩
      (.ext (.stack 64) (some 4) []) .normal ⟨lc1, m_pre, false⟩ :=
    ExS.ext EvArgs.nil rfl hext2
  have hm_pre_sb : m_pre base = some (List.replicate 32 0) := by
    have hne : base ≠ base + 1 := by omega
    simp [m_pre, Mem.upd, hne, Ne.symm hne, hm0s_sb]
  have hm_pre_nn : m_pre (base + 1) = some (List.replicate 64 0) := by
    simp [m_pre, Mem.upd]
  have hfr_pre : ∀ x, x ≠ base → x ≠ base + 1 → m_pre x = m0 x := by
    intro x hxb hxn
    simp [m_pre, m0s, Mem.upd, hxb, hxn]
  have hsbuf : BufState m0 m_pre base (base + 1) S [] :=
    serMkBufState ctx hm_pre_sb hm_pre_nn rfl rfl bound hm_sb hm_nn hfr_pre
  have l1_0 : lc1 0 = some (.ptr vb o) := by simp [lc1, Locals.upd, h0]
  have l1_1 : lc1 1 = some (.int IntTy.i32 indRaw) := by simp [lc1, Locals.upd, h1]
  have l1_2 : lc1 2 = some (olPtrS ol) := by simp [lc1, Locals.upd, h2]
  have l1_3 : lc1 3 = some (.ptr base 0) := by simp [lc1, Locals.upd]
  have l1_4 : lc1 4 = some (.ptr (base + 1) 0) := by simp [lc1, Locals.upd]
  have hindE := indExpr_ev (lc := lc1) (m := m_pre) l1_1
  let indNat := if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0
  have hindLt : indNat < 32768 := by
    simp only [indNat]
    by_cases h : decide (IntTy.i32.toInt indRaw > (0 : Int)) = true <;> simp [h]
    exact hindRaw
  obtain ⟨r, lcf, out, hCoreEx, hfr, hp⟩ := serCore_seq (m0 := m0) (sb := base) (nn := base + 1)
      (olVar := 2) (bVar := 3) (nVar := 4) (okVar := 5) (retVar := 6)
      (S := S) (vb := vb) (o := o) (v := v) (ids := ids) (ctx := ctx) (lc := lc1) (m := m_pre) (ol := ol)
      (ind := indNat) (indE := s298_indExpr)
      (by decide) (by decide) l1_0 l1_2 l1_3 l1_4 hindE hsbuf hval hSids hSvb hfit hindLt hbud hroom hmol0 hSlb
  have hNotNull : EvE Gen.prog ⟨lc1, m_pre, false⟩ (.un .lnot IntTy.i32 (.var 0)) (boolVal false) :=
    evLnotPtr (EvE.var l1_0)
  have hGuard : ExS Gen.prog ⟨lc1, m_pre, false⟩ (s298_nullGuard 2) .normal ⟨lc1, m_pre, false⟩ :=
    ExS.ite (bc := false) hNotNull (truthy_boolVal false) ExS.skip
  have hRest : ExS Gen.prog ⟨lc1, m_pre, false⟩ (.seq (s298_nullGuard 2) (s298_core 3 4 5 6 2))
      (.ret (some r)) ⟨lcf, out, false⟩ := ExS.seq hGuard hCoreEx
  have hInit : ExS Gen.prog ⟨lc1, m_pre, false⟩ (serInitCont 3 (.seq (s298_nullGuard 2) (s298_core 3 4 5 6 2)))
      (.ret (some r)) ⟨lcf, out, false⟩ := serInitCont_ex l1_3 hm_pre_sb hRest
  refine ⟨r, lcf, out, ?_, hfr, hp⟩
  rw [body298_eq]
  exact ExS.seq hEx1 (ExS.seq hEx2 hInit)

/-- Top-level correctness for `tg3json_stringify_pretty` (298) as `callFunc`. -/
theorem stringify_pretty_callFunc_ok {m0 : Mem} {S : Nat → Prop}
    {vb o : Nat} {v : Value} {ids : List Nat}
    {fmt : Binary64 → Block}
    {ol : Option (Nat × Nat)} {indRaw : Nat}
    (stack0 : StackPrefix m0 0)
    (hSlive : ∀ x, S x → ∃ blk, m0 x = some blk)
    (hSmeta : ∀ x, S x → x ≠ allocMetaBlockId)
    (lit0 : m0 4096 = some Gen.literals) (litS : S 4096)
    (hfmt : fmt = Dtoa.canonicalFmt)
    (hval : ValAt m0 vb o v ids) (hSids : ∀ x ∈ ids, S x) (hSvb : S vb)
    (hfit : IntFit v = true) (hbud : vfValRank v < 32768)
    (hindRaw : indRaw < 32768)
    (hroom : (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length + 1048576 < 18446744073709551616)
    (hmol0 : ∀ l q, ol = some (l, q) → ∃ olblk, m0 l = some olblk ∧ q + 8 ≤ olblk.length)
    (hSlb : ∀ l q, ol = some (l, q) → S l) :
    ∃ K r outMem, ∀ n, K ≤ n →
      callFunc Gen.prog n 298 [(.ptr vb o), (.int IntTy.i32 indRaw), olPtrS ol] m0 = .ok (some r, outMem) ∧
      (∀ x, S x → (∀ l q, ol = some (l, q) → x ≠ l) → outMem x = m0 x) ∧
      ((r = .null ∧ OLenVal outMem ol 0) ∨
        (∃ dd dblk, r = .ptr dd 0 ∧ outMem dd = some dblk ∧
          dblk.take (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length =
            Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v ∧ dd < stackBlockBase ∧ ¬ (S dd ∧ (∀ l q, ol = some (l,q) → dd ≠ l))) ∧
        OLenVal outMem ol (Write.dump fmt (if decide (IntTy.i32.toInt indRaw > (0 : Int)) then indRaw else 0) 0 v).length) := by
  let lc0 := frameLocals [0, 1, 2] [(.ptr vb o), (.int IntTy.i32 indRaw), olPtrS ol]
  have h0 : lc0 0 = some (.ptr vb o) := by simp only [lc0, frameLocals, List.idxOf?]; rfl
  have h1 : lc0 1 = some (.int IntTy.i32 indRaw) := by simp only [lc0, frameLocals, List.idxOf?]; rfl
  have h2 : lc0 2 = some (olPtrS ol) := by simp only [lc0, frameLocals, List.idxOf?]; rfl
  obtain ⟨r, lcf, out, hex, hfr, hp⟩ := stringify_pretty_body_ex (m0 := m0) (S := S)
      (vb := vb) (o := o) (v := v) (ids := ids) (fmt := fmt)
      (lc := lc0) (ol := ol) (indRaw := indRaw)
      h0 h1 h2 (SerScratch.top stack0) hSlive hSmeta lit0 litS hfmt
      hval hSids hSvb hfit hbud hindRaw hroom hmol0 hSlb
  obtain ⟨K, hK⟩ := callFunc_of_ExS (f := 298) (fn := Gen.tg3json_stringify_pretty)
      (args := [(.ptr vb o), (.int IntTy.i32 indRaw), olPtrS ol]) (m := m0) (v := some r) (s' := ⟨lcf, out, false⟩)
      rfl rfl hex
  exact ⟨K, r, out, fun n hn => ⟨hK n hn, hfr, hp⟩⟩

end GlTF.C.Proofs
