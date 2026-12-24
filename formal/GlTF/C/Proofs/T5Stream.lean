/-
  T5: the stream callbacks. Each call gets a readable element of the model; the
  callback may answer with any value.
-/
import GlTF.C.Proofs.T5File
import GlTF.C.Proofs.T5Items

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The memory without the blocks that the parser itself works with. -/
def clean (ap cb : Nat) (m : Mem) : Mem :=
  fun x => if x = ap ∨ x = allocMetaBlockId ∨ x = cb ∨ x = extBlockId then none else m x

theorem clean_some {ap cb x : Nat} {m : Mem} {b : Block} (h : clean ap cb m x = some b) : m x = some b ∧ ¬ Own ap cb x := by
  unfold clean at h
  split at h
  · cases h
  · exact ⟨h, by assumption⟩

theorem Holds.clean {ap cb : Nat} {m : Mem} {A : Arena} {W : Nat → Nat → Prop} {P : Mem → Prop} (h : Holds ap cb m A W P)
    (hown : ∀ x ∈ ids A, ¬ Own ap cb x) : P (clean ap cb m) :=
  h (Proofs.clean ap cb m) A _ ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ⟨blk, by
    have ho' : ¬ (x = ap ∨ x = allocMetaBlockId ∨ x = cb ∨ x = extBlockId) := ho
    simp only [Proofs.clean, ho', if_false, hm], rfl, fun _ _ _ => rfl⟩⟩ hown Lost.refl

theorem At.unclean {ap cb q d : Nat} {m : Mem} {bs : Bytes} (h : At (clean ap cb m) q d bs) : At m q d bs := by
  obtain ⟨b, h1, h2⟩ := h; exact ⟨b, (clean_some h1).1, h2⟩

namespace World
variable {w : World} {m m' m0 : Mem} {A A' A0 : Arena} {c c' c0 : Block} {q qo : Nat} {lc : Locals}

/-- `opts.stream`: null, or a readable table of callbacks with any entries. -/
def StreamOk (w : World) : Prop := Fld w.c0 184 0 ∨
  ∃ b o blk, Fld w.c0 184 (ptrPack (.ptr b o)) ∧ w.J b ∧ b < 4294967295 ∧ o < 4294967296 ∧ w.mj b = some blk ∧ o + 128 ≤ blk.length

/-- A step of a stream function: only the callbacks' own state changes. -/
structure Strm (w : World) (m : Mem) (A : Arena) (c : Block) (m' : Mem) : Prop where
  to : w.To m A c m' A c Nil
  same : ∀ x, x ≠ extBlockId → m' x = m x

theorem Strm.refl (S : w.St m A c) : w.Strm m A c m := ⟨S.refl _, fun _ _ => rfl⟩

theorem Strm.stream {ma : Mem} (Q : w.Strm m A c ma) {fE pE : Expr} {d fb fo b o n : Nat} {blk : Block} (hf : EvE Gen.prog ⟨lc, ma, false⟩ fE (.ptr fb fo))
    (hp : EvE Gen.prog ⟨lc, ma, false⟩ pE (.ptr b o)) (hb : ma b = some blk) (hn : o + n ≤ blk.length) :
    ∃ v m', v < 4294967296 ∧ ExS Gen.prog ⟨lc, ma, false⟩ (.ext (.stream n) (some d) [fE, pE]) .normal ⟨lc.upd d (.int IntTy.u32 v), m', false⟩ ∧ w.Strm m A c m' := by
  obtain ⟨os, s, hx, hl⟩ := Q.to.st.ext
  obtain ⟨v, hv, h⟩ := extStep_stream (fb := fb) (fo := fo) (n := n) hx hl hb hn
  have Q1 := ext_step Q.to.st (o1 := os) (s1 := scriptNext s) hl fun o1 s1 e l => by rw [hx] at e; rw [← extMk_inj (Option.some.inj e) hl l]; exact ⟨1, rfl⟩
  have T := Q1.to (ExtTo.mk (l := []) hx hl (by simp [Mem.upd]) hl (fun _ => rfl) (s' := scriptNext s) ⟨1, rfl⟩)
  exact ⟨v, _, hv, ExS.ext (dst := some d) (EvArgs.cons hf (EvArgs.cons hp EvArgs.nil)) rfl h,
    Q.to.trans T fun _ _ _ _ h => h, fun x hx => by simp [Mem.upd, hx, Q.same x hx]⟩

def ret0 : Stmt := .ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
def streamIf (j : Nat) : Stmt := .ite (.bin .eq (some IntTy.u32) (.cast IntTy.u32 (.var j)) (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
  (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 70))))) .skip

/-- The template of `TG3__STREAM_FN`; `k` is the offset of the callback. -/
def streamF (k sz : Nat) : Func where
  params := [0, 1, 2]
  body := .seq (.ite (.un .lnot IntTy.i32 (.load .ptr (.field (.var 0) k))) ret0 .skip)
    (.seq (.seq (.set 4 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (forU 4 (.var 2) (.seq (.ext (.stream sz) (some 3) [.load .ptr (.field (.var 0) k), .index (.var 1) (.var 4) sz]) (streamIf 3)))) ret0)

theorem ev70 {s : State} : EvE Gen.prog s (.cast IntTy.u32 (.const (.int IntTy.i32 70))) (.int IntTy.u32 70) := EvE.cast (EvE.const _) rfl

theorem abort_te {j v : Nat} (h : lc j = some (.int IntTy.u32 v)) (hv : v < 4294967296) :
    TE ⟨lc, m, false⟩ (.bin .eq (some IntTy.u32) (.cast IntTy.u32 (.var j)) (.cast IntTy.u32 (.const (.int IntTy.i32 1)))) (v = 1) :=
  te_u32eq (EvE.cast (EvE.var h) (cast_u32 hv)) (EvE.cast (EvE.const _) rfl) hv (by omega)

/-- Outcome of a stream function: 0 or `TG3_ERR_STREAM_ABORTED`. -/
def StreamR (w : World) (m : Mem) (A : Arena) (c : Block) (o : Outcome) (s : State) : Prop :=
  ∃ v, (v = 0 ∨ v = 70) ∧ o = .ret (some (.int IntTy.u32 v)) ∧ w.Strm m A c s.mem

/-- The table entry at `k`. -/
theorem table_ev (S : w.St m A c) {ma : Mem} (hs : ∀ x, x ≠ extBlockId → ma x = m x) {b o k : Nat} {blk : Block} (hJ : w.J b) (hm : w.mj b = some blk)
    (hl : o + 128 ≤ blk.length) (hk : k + 8 ≤ 128) {fv : Nat} (hf : Fld blk (o + k) fv) (h0 : lc 0 = some (.ptr b o)) :
    EvE Gen.prog ⟨lc, ma, false⟩ (.load .ptr (.field (.var 0) k)) (ptrUnpack fv) := by
  have hb : ma b = some blk := (hs b fun e => (S.ro b hJ).2.2.1 (Or.inr (Or.inr (Or.inr e)))).trans ((S.ro b hJ).1.trans hm)
  exact evLoadPtrRaw (evFieldVar h0 hb (by omega)) hb hf

theorem stream_body {k sz n b o : Nat} {blk : Block} {pv : Val} (S : w.St m A c) (hJ : w.J b) (hm : w.mj b = some blk)
    (hl : o + 128 ≤ blk.length) (hk : k + 8 ≤ 128) (hn : n < 4294967296)
    (hel : ∀ i, i < n → ∃ ib io eb, pv = .ptr ib io ∧ m ib = some eb ∧ ib ≠ extBlockId ∧ io + i * sz + sz ≤ eb.length) :
    Wp (w.StreamR m A c) (frameLocals [0, 1, 2] [.ptr b o, pv, .int IntTy.u32 n]) m (streamF k sz).body := by
  generalize hl0 : frameLocals [0, 1, 2] [.ptr b o, pv, .int IntTy.u32 n] = l0
  have b0 : l0 0 = some (.ptr b o) := by rw [← hl0]; rfl
  have b1 : l0 1 = some pv := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.int IntTy.u32 n) := by rw [← hl0]; rfl
  obtain ⟨fv, hf⟩ : ∃ v, Fld blk (o + k) v := fld_any (by omega)
  have r0 : ∀ {l' : Locals} {m'}, w.Strm m A c m' → Wp (w.StreamR m A c) l' m' ret0 := fun Q => ⟨_, _, ExS.ret ev0u32, 0, Or.inl rfl, rfl, Q⟩
  refine Goal.guardT (te_ptrRaw (table_ev S (fun _ _ => rfl) hJ hm hl hk hf b0)).lnot (fun _ => ?_) fun h => ?_
  · obtain ⟨o', s', hx, h⟩ := r0 (l' := l0) (Strm.refl S)
    obtain ⟨_, _, rfl, _⟩ := id h
    exact ⟨_, _, hx, ⟨_, rfl⟩, h⟩
  obtain ⟨fb, fo, hfp⟩ := ptrUnpack_ne (v := fv) (Decidable.not_not.1 h)
  have L := for_u32 (vi := 4) (n := n) (nE := .var 2) (body := .seq (.ext (.stream sz) (some 3) [.load .ptr (.field (.var 0) k), .index (.var 1) (.var 4) sz]) (streamIf 3))
    (I := fun i s => s.locals 0 = some (.ptr b o) ∧ s.locals 1 = some pv ∧ s.locals 2 = some (.int IntTy.u32 n) ∧ s.locals 4 = some (.int IntTy.u32 i) ∧
      s.ro = false ∧ w.Strm m A c s.mem) (R := fun v s => v = .int IntTy.u32 70 ∧ w.Strm m A c s.mem) hn
    (fun i s h => ⟨h.2.2.2.1, EvE.var h.2.2.1⟩) (fun i s hi h => by
      obtain ⟨l1, m1, ro⟩ := s
      obtain ⟨h0, h1, h2, h4, hro, Q⟩ := h
      obtain rfl : ro = false := hro
      dsimp only at h0 h1 h2 h4 Q
      obtain ⟨ib, io, eb, rfl, he, hne, hlen⟩ := hel i hi
      have he1 := (Q.same ib hne).trans he
      have ef := table_ev S Q.same hJ hm hl hk hf h0
      rw [hfp] at ef
      obtain ⟨v, m2, hv, x, Q2⟩ := Q.stream (d := 3) (n := sz) ef (EvE.index (r := .ptr ib (io + i * sz)) (EvE.var h1) (EvE.var h4) (by
        simp only [IntTy.u32, ptrAddN, he1, Bool.false_eq_true, if_false]; exact if_pos (Nat.le_trans (Nat.le_add_right _ sz) hlen))) he1 hlen
      have t := abort_te (lc := l1.upd 3 (.int IntTy.u32 v)) (m := m2) (j := 3) (by simp [Locals.upd]) hv
      by_cases h : v = 1
      · exact Or.inr ⟨_, _, ExS.seq x (t.ite (fun _ => ExS.ret ev70) fun h' => absurd h h'), rfl, Q2⟩
      · exact Or.inl ⟨_, ExS.seq x (t.ite (fun h' => absurd h' h) fun _ => ExS.skip), h4, h0, h1, h2, by simp [Locals.upd], rfl, Q2⟩)
    n 0 ⟨l0.upd 4 (.int IntTy.u32 0), m, false⟩ (by omega) ⟨b0, b1, b2, by simp [Locals.upd], rfl, Strm.refl S⟩
  rcases L with ⟨⟨l2, m2, ro⟩, x, _, _, _, _, hro, Q⟩ | ⟨v, s2, x, rfl, Q⟩
  · obtain rfl : ro = false := hro
    exact Goal.seq (ExS.seq (ExS.set ev0u32) x) (r0 Q)
  · exact ⟨_, _, ExS.seq_ret (ExS.seq (ExS.set ev0u32) x), 70, Or.inr rfl, rfl, Q⟩

theorem stream_asset_body {b o ib io : Nat} {blk eb : Block} (S : w.St m A c) (hJ : w.J b) (hm : w.mj b = some blk)
    (hl : o + 128 ≤ blk.length) (he : m ib = some eb) (hlen : io + 136 ≤ eb.length) :
    Wp (w.StreamR m A c) (frameLocals [0, 1] [.ptr b o, .ptr ib io]) m Gen.tg3__stream_asset.body := by
  generalize hl0 : frameLocals [0, 1] [.ptr b o, .ptr ib io] = l0
  have b0 : l0 0 = some (.ptr b o) := by rw [← hl0]; rfl
  have b1 : l0 1 = some (.ptr ib io) := by rw [← hl0]; rfl
  obtain ⟨fv, hf⟩ : ∃ v, Fld blk (o + 0) v := fld_any (by omega)
  have ef := table_ev S (fun _ _ => rfl) hJ hm hl (by omega) hf b0
  have r0 : ∀ {l' : Locals} {m'}, w.Strm m A c m' → Wp (w.StreamR m A c) l' m' ret0 := fun Q => ⟨_, _, ExS.ret ev0u32, 0, Or.inl rfl, rfl, Q⟩
  refine Goal.guardT (te_ptrRaw ef).lnot (fun _ => ?_) fun h => ?_
  · obtain ⟨o', s', hx, h⟩ := r0 (l' := l0) (Strm.refl S)
    obtain ⟨_, _, rfl, _⟩ := id h
    exact ⟨_, _, hx, ⟨_, rfl⟩, h⟩
  obtain ⟨fb, fo, hfp⟩ := ptrUnpack_ne (v := fv) (Decidable.not_not.1 h)
  rw [hfp] at ef
  obtain ⟨v, m2, hv, x, Q2⟩ := (Strm.refl S).stream (d := 2) (n := 136) ef (EvE.var b1) he hlen
  refine Goal.seq x (Goal.guardT (abort_te (lc := l0.upd 2 (.int IntTy.u32 v)) (j := 2) (by simp [Locals.upd]) hv) (fun _ => ?_) fun _ => r0 Q2)
  exact ⟨_, _, ExS.ret ev70, ⟨_, rfl⟩, 70, Or.inr rfl, rfl, Q2⟩

/-- Elements of an array that a stream function may visit. -/
theorem elems_readable {α : Type} {sz : Nat} {C : Nat → Nat → α → Mem → Prop} {xs : List α} (h : ArrC sz (Full sz C) q qo xs (clean w.ap w.cb m)) :
    ∃ pv, (∀ {lc : Locals} {e : Expr}, EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q qo) → EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr e) pv) ∧
      (∀ {lc : Locals} {e : Expr}, EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q (qo + 8)) → EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 xs.length)) ∧
      xs.length < 4294967296 ∧ ∀ i, i < xs.length → ∃ ib io eb, pv = .ptr ib io ∧ m ib = some eb ∧ ib ≠ extBlockId ∧ io + i * sz + sz ≤ eb.length := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : ∀ {lc : Locals} {e : Expr}, EvE Gen.prog ⟨lc, m, false⟩ e (.ptr q (qo + 8)) → EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 xs.length) :=
    fun {lc e} he => by
      obtain ⟨blk, hm, _⟩ := id h1.unclean
      have hf := h1.unclean.fld32 hm h2
      exact evLoadIntAt lc m false e q (qo + 8) blk IntTy.u32 4 _ he rfl hm hf.1 (by rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact h2) hf.2.1
  rcases h3 with ⟨rfl, h⟩ | ⟨b, o, hb, ho, hp, hel⟩
  · refine ⟨.null, fun {lc e} he => ?_, hc, h2, fun i hi => by simp at hi⟩
    obtain ⟨blk, hm, _⟩ := id h.unclean
    exact evLoadFldPtr (x := none) he hm (h.unclean.fld hm (by decide)) (by simp)
  · by_cases hx : xs = []
    · subst hx
      by_cases ho : o < 4294967296
      · refine ⟨.ptr b o, fun {lc e} he => ?_, hc, h2, fun i hi => by simp at hi⟩
        obtain ⟨blk, hm, _⟩ := id hp.unclean
        exact evLoadFldPtr' he hm (hp.unclean.fld hm (by simp only [ptrPack]; omega)) (by omega) ho
      · omega
    · refine ⟨.ptr b o, fun {lc e} he => ?_, hc, h2, fun i hi => ?_⟩
      · obtain ⟨blk, hm, _⟩ := id hp.unclean
        exact evLoadFldPtr' he hm (hp.unclean.fld hm (by simp only [ptrPack]; omega)) (by omega) (by omega)
      · obtain ⟨_, eb, g1, g2⟩ := hel i hi
        obtain ⟨g3, g4⟩ := clean_some g1
        exact ⟨b, o, eb, rfl, g3, fun e => g4 (Or.inr (Or.inr (Or.inr e))), g2⟩

end World
end GlTF.C.Proofs
