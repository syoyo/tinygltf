/-
  T5: buffers. The payload comes from the BIN chunk of the container or from a
  base64 data URI; files need callbacks, which are assumed absent.
-/
import GlTF.C.Proofs.T5Items
import GlTF.C.Proofs.T5Fixed
import GlTF.C.Proofs.T3DataUriGlue

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Bytes 296 .. 304 (`decoded_len`) are scratch space. -/
theorem CtxTo.setLen {c : Block} (h : 304 ≤ c.length) (v : Nat) :
    CtxTo c (splice c 296 (encodeLE 8 v)) ∧ (hasErr (splice c 296 (encodeLE 8 v)) ↔ hasErr c) ∧
      (oomErr (splice c 296 (encodeLE 8 v)) ↔ oomErr c) := by
  have hl : 296 + (encodeLE 8 v).length ≤ c.length := by rw [encodeLE_length]; omega
  have h1 : flagAt (splice c 296 (encodeLE 8 v)) 284 = flagAt c 284 := by
    unfold flagAt; rw [read_prefix c 296 _ hl 284 4 (by omega)]
  have h2 : flagAt (splice c 296 (encodeLE 8 v)) 288 = flagAt c 288 := by
    unfold flagAt; rw [read_prefix c 296 _ hl 288 4 (by omega)]
  have e1 : hasErr (splice c 296 (encodeLE 8 v)) ↔ hasErr c := by unfold hasErr; rw [h1]
  have e2 : oomErr (splice c 296 (encodeLE 8 v)) ↔ oomErr c := by unfold oomErr; rw [h2]
  refine ⟨⟨splice_length _ _ _ hl, fun i hi => ?_, e1.2, e2.2⟩, e1, e2⟩
  rw [splice_getElem? _ _ _ hl, encodeLE_length]
  split
  · rfl
  · rw [if_neg (by omega)]

namespace World
variable {w : World} {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo N : Nat} {lc : Locals}

/-- An operation that extends the arena, keeps its data and changes only the context. -/
theorem To.grow (S : w.St m A c) (hA : ArenaAt m' w.ap A') (hk : ArenaKeep m m' A)
    (hsub : ∀ B ∈ A.blocks, ∃ C ∈ A'.blocks, C.id = B.id ∧ B.used ≤ C.used) (hbud : A'.budget = A.budget)
    (hc : m' w.cb = some c') (hct : CtxTo c c') (hinv : oomErr c' → hasErr c')
    (hfor : ∀ x blk, m x = some blk → x ∉ ids A → ¬ Own w.ap w.cb x ∨ x = w.cb ∨ x = extBlockId → x ∉ ids A')
    (hext : m' extBlockId = m extBlockId) (hf : ∀ x, ¬ Own w.ap w.cb x → x ∉ ids A' → m' x = m x) : w.To m A c m' A' c' Nil := by
  have E := S.env
  have hcb := hfor _ _ E.ctx E.cbIds (Or.inr (Or.inl rfl))
  obtain ⟨xb, hxb⟩ := E.extMem
  have hxi := hfor _ _ hxb E.extIds (Or.inr (Or.inr rfl))
  have hne : ∀ x ∈ ids A', x ≠ w.ap ∧ x ≠ allocMetaBlockId := by
    intro x hx
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hids, _, _, hnx, _⟩ := hA
    exact ⟨(hids B hB).2, by have := (hids B hB).1; simp [allocMetaBlockId]; omega⟩
  refine S.next ⟨hA, hc, by rw [hct.len]; exact E.ctxRoom, E.ctxArena.ctxTo hct (by omega), E.ctxErr.ctxTo hct, E.cbAp, E.cbMeta, hcb,
    ⟨xb, hext.trans hxb⟩, E.apExt, E.cbExt, hxi, by rw [hbud]; exact E.budget⟩ hct hinv ⟨⟨hsub, fun x hx => ?_, fun x blk ho hm => ?_⟩, hext⟩ fun _ _ _ h => h
  · by_cases hin : x ∈ ids A
    · exact Or.inl hin
    · right
      cases hm : m x with
      | none => rfl
      | some blk =>
        have := hne x hx
        have hcx : x ≠ w.cb := fun e => hcb (e ▸ hx)
        exact absurd hx (hfor x blk hm hin (Or.inl (by rintro (h | h | h | h) <;> simp_all)))
  · by_cases hx : x ∈ ids A
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
      obtain ⟨blk', g1, g2, g3⟩ := hk B hB blk hm
      exact ⟨blk', g1, g2, fun i hv _ => g3 i (hv B hB rfl).1 (hv B hB rfl).2⟩
    · exact ⟨blk, by rw [hf x ho (hfor x blk hm hx (Or.inl ho))]; exact hm, rfl, fun _ _ _ => rfl⟩

theorem ctx_field_u64 {o v : Nat} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) (h : Fld w.c0 o v) (ho : o + 8 ≤ 284) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var 0) o)) (.int IntTy.u64 v) := by
  have hl := S.env.ctxLen
  exact evLoadFld (evFieldVar (o := o) h0 S.env.ctx (by omega)) S.env.ctx (by
    rw [Nat.zero_add]; exact h.ctxTo S.ctx ho)

/-- Pointer in a field of the context, possibly nested. -/
theorem ctx_field_ptr {o : Nat} {e : Expr} {x : Option Nat} (S : w.St m A c) (he : EvE Gen.prog ⟨lc, m, false⟩ e (.ptr w.cb o))
    (h : Fld w.c0 o (ptrPack (optPtr x))) (hx : ∀ b, x = some b → b < 4294967295) (ho : o + 8 ≤ 284) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr e) (optPtr x) :=
  evLoadFldPtr he S.env.ctx (h.ctxTo S.ctx ho) hx

theorem setLen_step (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {e : Expr} {v : Nat}
    (he : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.u64 v)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) (.field (.var 0) 296) e) .normal
        ⟨lc, m.upd w.cb (splice c 296 (encodeLE 8 v)), false⟩ ∧
      w.To m A c (m.upd w.cb (splice c 296 (encodeLE 8 v))) A (splice c 296 (encodeLE 8 v)) Nil := by
  have hl := S.env.ctxLen
  have h := CtxTo.setLen hl v
  obtain ⟨E, T⟩ := S.env.setCtx h.1 (fun _ _ => False)
  exact ⟨exs_store_u64 h0 S.env.ctx (by omega) he, S.next E h.1 (fun ho => h.2.1.2 (S.inv (h.2.2.1 ho))) T fun _ _ _ h => h⟩

/-! ### Error reports of the buffer parsers -/

def bufErr (code msg : Nat) : Stmt := errJ [(.load .ptr (.field (.var 0) 8)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))),
  (.cast IntTy.u32 (.const (.int IntTy.i32 code))), (.const (.ptr 4096 msg)), (.const .null),
  (.cast ⟨64, true⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))]

theorem bufErr_step (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {code msg : Nat} (hc : code < 2147483648) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (bufErr code msg) .normal ⟨lc, m', false⟩ ∧ w.To m A c m' A c' Nil ∧ hasErr c' := by
  refine err_step S h0 fun m' c' S' => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ctxp S' h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) (vfree_cast_u32_i32 _ hc)⟩,
    ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ⟨_, EvE.cast (EvE.un (EvE.const _) rfl) rfl⟩⟩

/-- `tg3__arena_alloc(ctx->arena, n)`: no error is recorded here. -/
theorem raw_allocX {n d : Nat} {args : List Expr} (S : w.St m A c) (hn : n < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.ap 0, .int IntTy.u64 n]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 70 args) .normal ⟨lc.upd d (resVal (A.alloc n).1), m', false⟩ ∧
      w.To m A c m' (A.alloc n).2 c Nil ∧ m' extBlockId = m extBlockId ∧
      ∀ b o, (A.alloc n).1 = some (b, o) → w.Out m' (A.alloc n).2 b o n ∧ b < 4294967295 ∧ o + n < 4294967296 ∧
        ∀ i, o ≤ i → i < o + n → ¬ Old m A b i := by
  obtain ⟨m1, hx, hA1, hF1⟩ := arena_alloc_call lc m d args w.ap n A S.env.arena ha hn
  obtain ⟨E1, S1⟩ := S.env.alloc hA1 hF1.keep hF1.1 (fun _ _ => False)
  have T := S.next E1 (CtxTo.refl c) S.inv S1 (fun _ _ _ h => h)
  refine ⟨m1, hx, T, S1.ext, fun b o h => ?_⟩
  have hf := S.env.fresh E1 h
  obtain ⟨blk, hb, _, hl, _⟩ := alloc_region hA1 h
  exact ⟨⟨⟨blk, hb, hl, E1.own b hf.mem, hf.now⟩, fun hJ => (T.st.ro b hJ).2.2.2 hf.mem⟩, hf.small.1, hf.small.2,
    fun i h1 h2 ⟨⟨blk', hb⟩, hv⟩ => hf.before i h1 h2 blk' hb hv⟩

/-- `tg3__arena_alloc(ctx->arena, n)`: no error is recorded here. -/
theorem raw_alloc {n d : Nat} {args : List Expr} (S : w.St m A c) (hn : n < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.ap 0, .int IntTy.u64 n]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 70 args) .normal ⟨lc.upd d (resVal (A.alloc n).1), m', false⟩ ∧
      w.To m A c m' (A.alloc n).2 c Nil ∧
      ∀ b o, (A.alloc n).1 = some (b, o) → w.Out m' (A.alloc n).2 b o n ∧ b < 4294967295 ∧ o + n < 4294967296 ∧
        ∀ i, o ≤ i → i < o + n → ¬ Old m A b i := by
  obtain ⟨m1, h1, h2, _, h3⟩ := raw_allocX S hn ha
  exact ⟨m1, h1, h2, h3⟩

/-- A part that either ends normally with `Mid` or finishes the function. -/
theorem Goal.either {Post : Outcome → State → Prop} (Mid : Locals → Mem → Prop) {lc : Locals} {a rest : Stmt}
    (h1 : Wp (fun o s => (o = .normal ∧ s.ro = false ∧ Mid s.locals s.mem) ∨ ((∃ r, o = .ret r) ∧ Post o s)) lc m a)
    (h2 : ∀ lc' m', Mid lc' m' → Wp Post lc' m' rest) : Wp Post lc m (.seq a rest) := by
  obtain ⟨o, ⟨lc', m', ro⟩, hx, ⟨rfl, hro, h⟩ | ⟨⟨r, rfl⟩, h⟩⟩ := h1
  · obtain rfl : ro = false := hro
    exact Goal.seq hx (h2 _ _ h)
  · exact ⟨_, _, ExS.seq_ret hx, h⟩

/-! ### Data URIs -/

theorem data_uri_bytes {s bs : Bytes} : dataUriBytes s = some bs ↔
    ∃ mime ds dl, B64.parseDataUri s s.length = .ok mime ds dl ∧ 0 < dl ∧
      bs = B64.decode (B64.trimPad ((s.drop ds).take dl)) := by
  unfold dataUriBytes
  cases h : B64.parseDataUri s s.length with
  | ok mime ds dl =>
    have hp := parseDataUri_ok_props h
    have hl : ((s.drop ds).take dl).length = dl := by rw [List.length_take, List.length_drop]; omega
    simp only
    constructor
    · intro hh
      split at hh
      · cases hh
      · rename_i hne
        refine ⟨mime, ds, dl, rfl, ?_, by simpa using hh.symm⟩
        rw [← hl]; exact List.length_pos_iff.2 hne
    · rintro ⟨_, _, _, e, h0, rfl⟩
      cases e
      rw [if_neg]
      intro he; rw [he] at hl; simp at hl; omega
  | _ => simp

theorem dec_foreign {d : Bytes} {len x : Nat} {blk : Block} (hA : ArenaAt m w.ap A) (hm : m x = some blk) (hx : x ∉ ids A)
    (hxa : x ≠ w.ap) (hxm : x ≠ allocMetaBlockId) : x ∉ ids (DataUri.decode A d len).2.2 := by
  obtain ⟨m1, _, hA1, hF1⟩ := arena_alloc_call (fun _ => none) m 0 [.const (.ptr w.ap 0), .const (.int IntTy.u64 80)] w.ap 80 A hA
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) (by decide)
  have h1 := alloc_foreign (n := 80) hA hm hx hxm
  have h2 : m1 x = some blk := by rw [hF1.1 x hxa hxm h1]; exact hm
  unfold DataUri.decode
  repeat' (first | split | dsimp only)
  all_goals first
    | exact hx
    | exact h1
    | exact alloc_foreign hA1 h2 h1 hxm

theorem dec_sub (A : Arena) (d : Bytes) (len : Nat) :
    (∀ B ∈ A.blocks, ∃ C ∈ (DataUri.decode A d len).2.2.blocks, C.id = B.id ∧ B.used ≤ C.used) ∧
      (DataUri.decode A d len).2.2.budget = A.budget := by
  have h2 : ∀ n, (∀ B ∈ A.blocks, ∃ C ∈ ((A.alloc 80).2.alloc n).2.blocks, C.id = B.id ∧ B.used ≤ C.used) ∧
      ((A.alloc 80).2.alloc n).2.budget = A.budget := fun n => ⟨fun B hB => by
    obtain ⟨C, hC, e, u⟩ := alloc_sub A 80 B hB
    obtain ⟨D, hD, e', u'⟩ := alloc_sub (A.alloc 80).2 n C hC
    exact ⟨D, hD, e'.trans e, by omega⟩, by rw [alloc_budget, alloc_budget]⟩
  unfold DataUri.decode
  repeat' (first | split | dsimp only)
  all_goals first
    | exact ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, rfl⟩
    | exact ⟨alloc_sub A 80, alloc_budget A 80⟩
    | exact h2 _

theorem dec_result (A : Arena) (d : Bytes) :
    ((DataUri.decode A d d.length).1 = none ∧ (DataUri.decode A d d.length).2.1 = []) ∨
      ∃ p, (DataUri.decode A d d.length).1 = some p ∧ dataUriBytes d = some (DataUri.decode A d d.length).2.1 := by
  unfold DataUri.decode
  split
  · exact Or.inl ⟨rfl, rfl⟩
  dsimp only
  split
  · rename_i mime ds dl hp
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · rename_i hne
      split
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨_, rfl, data_uri_bytes.2 ⟨mime, ds, dl, hp, ?_, rfl⟩⟩
        have hpr := parseDataUri_ok_props hp
        have hl : (DataUri.payload d ds dl).length = dl := by
          unfold DataUri.payload; rw [List.length_take, List.length_drop]; omega
        omega
  · exact Or.inl ⟨rfl, rfl⟩

theorem trimPad_len (cs : Bytes) : (B64.trimPad cs).length = B64.trimLenFrom cs cs.length := by
  have := trimLenFrom_le cs cs.length
  unfold B64.trimPad; rw [List.length_take]; omega

/-- The decoded bytes are in memory that nothing else uses. -/
theorem dec_fresh {d : Bytes} {len b o : Nat} (S : w.St m A c) (E' : Env w.ap w.cb m' (DataUri.decode A d len).2.2 c') (hd : d.length < 4294967296)
    (h : (DataUri.decode A d len).1 = some (b, o)) : FreshAt m A (DataUri.decode A d len).2.2 b o (DataUri.decode A d len).2.1.length := by
  have hA := S.env.arena
  obtain ⟨m1, _, hA1, hF1⟩ := arena_alloc_call (fun _ => none) m 0 [.const (.ptr w.ap 0), .const (.int IntTy.u64 80)] w.ap 80 A hA
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) (by decide)
  suffices X : ∃ n, (DataUri.decode A d len).2.1.length ≤ n ∧ ((A.alloc 80).2.alloc n).1 = some (b, o) ∧ (DataUri.decode A d len).2.2 = ((A.alloc 80).2.alloc n).2 by
    obtain ⟨n, hl, g1, g2⟩ := X
    rw [g2] at E' ⊢
    obtain ⟨f1, f2, f3, f4⟩ := Env.fresh' hA1 E' g1
    refine ⟨f1, fun i h1 h2 => f2 i h1 (by omega), fun i h1 h2 blk hm hv => ?_, f4.1, by have := f4.2; omega⟩
    by_cases hin : b ∈ ids A
    · obtain ⟨B, hB, e⟩ := List.mem_map.mp hin
      obtain ⟨C, hC, e', u⟩ := alloc_sub A 80 B hB
      have := alloc_fresh_slice hA1 g1 C hC (e'.trans e)
      have := hv B hB e
      omega
    · have hxm : b ≠ allocMetaBlockId := fun e => E'.own b f1 (Or.inr (Or.inl e))
      have hxa : b ≠ w.ap := fun e => E'.own b f1 (Or.inl e)
      have h1 := alloc_foreign (n := 80) hA hm hin hxm
      have h2 : m1 b = some blk := by rw [hF1.1 b hxa hxm h1]; exact hm
      exact alloc_foreign hA1 h2 h1 hxm f1
  unfold DataUri.decode at h ⊢
  split at h
  · cases h
  dsimp only at h ⊢
  split at h
  · rename_i mime ds dl hp
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · rename_i p hal
        cases h
        refine ⟨_, ?_, hal, ?_⟩
        · simp only [hne, if_false, hal]
          have h1 := decode_fits (DataUri.payload d ds dl) (by unfold DataUri.payload; simp only [List.length_take, List.length_drop]; omega)
          rw [trimPad_len] at h1
          omega
        · simp only [hne, if_false, hal]
  · cases h

/-- What a stored pointer `p` means for the data `d` of a buffer. -/
def Points (p : Val) (d : BufData) (m : Mem) : Prop :=
  match d with
  | .bytes bs => bs = [] ∨ ∃ b o, p = .ptr b o ∧ b < 4294967295 ∧ o + bs.length < 4294967296 ∧ At m b o bs
  | .borrowed b o => p = .ptr b o

theorem points_nil {W : Nat → Nat → Prop} {p : Val} : Holds w.ap w.cb m A W (Points p (.bytes [])) :=
  fun _ _ _ _ _ _ => Or.inl rfl

theorem fresh_holds {b o : Nat} {bs : Bytes} (S : w.St m' A' c') (hb : ∀ blk, m b = some blk → ∀ i, o ≤ i → i < o + bs.length → ¬ Vis A b i) (hin : b ∈ ids A')
    (hnow : ∀ i, o ≤ i → i < o + bs.length → Vis A' b i) (h : At m' b o bs) (hb32 : b < 4294967295) (ho : o + bs.length < 4294967296) :
    Holds w.ap w.cb m' A' (Old m A) (Points (.ptr b o) (.bytes bs)) := by
  by_cases h0 : bs = []
  · subst h0; exact points_nil
  · exact (Holds.at h (S.env.own b hin) hnow (fun i h1 h2 ⟨⟨blk, hm⟩, hv⟩ => hb blk hm i h1 h2 hv) (List.length_pos_iff.2 h0)).imp
      fun _ h => Or.inr ⟨b, o, rfl, hb32, ho, h⟩

/-- The characters of a non-empty JSON string. -/
theorem uri_payload {p : Val} {s : Bytes} (hp : w.JV p (some (.string s))) (hs : s ≠ []) :
    ∃ vb sb sblk vblk, sb < 4294967295 ∧ vb ≠ sb ∧ w.J vb ∧ w.J sb ∧ w.mj vb = some vblk ∧ w.mj sb = some sblk ∧ s.length ≤ sblk.length ∧
      sblk.take s.length = s ∧ ∀ {m A c lc j}, w.St m A c → lc j = some p →
        EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.field (.field (.var j) 8) 0) 0)) (.ptr sb 0) := by
  obtain ⟨b, o, ids, rfl, hval, hb, hF⟩ := hp.val
  cases hval with
  | string hm _ hlen _ h8 h16 hrep _ hnot =>
    cases hrep with
    | nil => exact absurd rfl hs
    | @some sb sblk _ hsb _ hsm hsl hst =>
      have hJ := hF sb (List.mem_singleton_self _)
      refine ⟨b, sb, sblk, _, hsb, fun e => hnot (by simp [e]), hb, hJ, hm, hsm, by omega, ?_, fun S hj => ?_⟩
      · have := congrArg (List.take s.length) hst
        rw [List.take_take, Nat.min_eq_left (by omega)] at this
        simpa using this
      · rename_i m A c lc j
        have hma := (S.ro b hb).1.trans hm
        refine vfree_evLoadPtrAt (b := b) (q := o + 8) (EvE.field (r := .ptr b (o + 8)) (EvE.field (r := .ptr b (o + 8))
          (evFieldVar (o := 8) hj hma (by omega)) ?_) ?_) hma h8 hsb
        · simp only [ptrAddN, hma, Nat.add_zero]; rw [if_pos (by omega)]
        · simp only [ptrAddN, hma, Nat.add_zero]; rw [if_pos (by omega)]

theorem decode_call {d sb vb : Nat} {args : List Expr} {s : Bytes} {sblk vblk : Block} (S : w.St m A c)
    (hsb : sb < 4294967295) (hvs : vb ≠ sb) (hvJ : w.J vb) (hsJ : w.J sb) (hvm : w.mj vb = some vblk) (hsm : w.mj sb = some sblk)
    (hsl : s.length ≤ sblk.length) (hst : sblk.take s.length = s) (hlen : s.length < 4294967295)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.ap 0, .ptr sb 0, .int IntTy.u32 s.length, .ptr w.cb 296, .null, .int IntTy.u64 0]) :
    ∃ r m' A' c' bs, ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 53 args) .normal ⟨lc.upd d r, m', false⟩ ∧
      w.To m A c m' A' c' Nil ∧ (hasErr c' ↔ hasErr c) ∧ Fld c' 296 bs.length ∧
      ((r = .null ∧ bs = []) ∨ ∃ b o, r = .ptr b o ∧ dataUriBytes s = some bs ∧ Holds w.ap w.cb m' A' (Old m A) (Points r (.bytes bs))) := by
  have hl := S.env.ctxLen
  obtain ⟨s1, _, s3, s4⟩ := S.ro sb hsJ
  obtain ⟨v1, _, v3, v4⟩ := S.ro vb hvJ
  obtain ⟨l1, _, l3, l4⟩ := S.ro 4096 S.litJ
  have own : ∀ {x}, ¬ Own w.ap w.cb x → x ≠ w.ap ∧ x ≠ allocMetaBlockId ∧ x ≠ w.cb :=
    fun h => ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e)))⟩
  have hs := own s3; have hv := own v3; have hL := own l3
  have hd0 : List.take s.length (List.drop 0 sblk) = s := by simpa using hst
  obtain ⟨lc', m', hx, hA', hK, hFr, hOb, hMb, hData⟩ := decode_data_uri_arena
    (frameLocals Gen.tg3__decode_data_uri.params [.ptr w.ap 0, .ptr sb 0, .int IntTy.u32 s.length, .ptr w.cb 296, .null, .int IntTy.u64 0])
    m w.ap sb 0 s.length w.cb 296 vb 0 0 A sblk c vblk rfl rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) rfl S.env.arena
    (s1.trans hsm) S.env.ctx (v1.trans hvm) (l1.trans S.lit) ⟨hs.1, hs.2.1, s4⟩ ⟨S.env.cbAp, S.env.cbMeta, S.env.cbIds⟩
    ⟨hv.1, hv.2.1, v4⟩ ⟨hL.1, l4⟩ hvs hv.2.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  rw [hd0] at hx hA' hFr hOb hMb hData
  generalize hR : DataUri.decode A s s.length = R at hx hA' hFr hOb hData
  have hct := CtxTo.setLen hl R.2.1.length
  have hsub := dec_sub A s s.length
  have hres := dec_result A s
  have hfr := fun {b o m' c'} E' h => dec_fresh (b := b) (o := o) (len := s.length) (m' := m') (c' := c') S E' (show s.length < 4294967296 by omega) h
  rw [hR] at hsub hres hfr
  have hMb' : m' vb = m vb := by
    rw [hMb, v1.trans hvm]
    have : DataUri.mimeOut A s s.length 0 = none := by
      unfold DataUri.mimeOut
      split
      · rfl
      · split <;> simp
    rw [this]
  have T := To.grow S hA' hK hsub.1 hsub.2 hOb hct.1 (fun ho => hct.2.1.2 (S.inv (hct.2.2.1 ho)))
    (fun x blk hm hx ho => by
      rw [← hR]
      rcases ho with ho | rfl | rfl
      · exact dec_foreign S.env.arena hm hx (own ho).1 (own ho).2.1
      · exact dec_foreign S.env.arena hm hx S.env.cbAp S.env.cbMeta
      · exact dec_foreign S.env.arena hm hx S.env.apExt (by decide))
    (by
      obtain ⟨xb, hxb⟩ := S.env.extMem
      refine hFr _ S.env.apExt (by decide) ?_ S.env.cbExt fun e => v3 (Or.inr (Or.inr (Or.inr e.symm)))
      rw [← hR]; exact dec_foreign S.env.arena hxb S.env.extIds S.env.apExt (by decide))
    (fun x ho hx => by
      by_cases e : x = vb
      · rw [e]; exact hMb'
      · exact hFr x (own ho).1 (own ho).2.1 hx (own ho).2.2 e)
  have hx' := ExS.call_dst (d := d) (f := 53) (fn := Gen.tg3__decode_data_uri) ha rfl rfl hx
  have hn : R.2.1.length < 18446744073709551616 := by
    rcases hres with ⟨_, h⟩ | ⟨p, _, h⟩
    · rw [h]; simp
    · obtain ⟨mime, ds, dl, hp, _, e⟩ := data_uri_bytes.1 h
      rw [e]
      have h1 := decode_length_le (B64.trimPad ((s.drop ds).take dl))
      have h2 : (B64.trimPad ((s.drop ds).take dl)).length ≤ s.length := by
        simp only [B64.trimPad, List.length_take, List.length_drop]; omega
      omega
  refine ⟨_, m', _, _, R.2.1, hx', T, hct.2.1, ?_, ?_⟩
  · have hi : 296 + (encodeLE 8 R.2.1.length).length ≤ c.length := by rw [encodeLE_length]; omega
    refine ⟨by rw [splice_length _ _ _ hi]; omega, ?_, hn⟩
    have := splice_inside c 296 _ hi
    rwa [encodeLE_length] at this
  · rcases hres with ⟨h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨by rw [h1]; rfl, h2⟩
    · obtain ⟨b, o⟩ := p
      have F := hfr T.st.env h1
      obtain ⟨ob, k1, k2, k3⟩ := hData b o h1
      rw [h1]
      exact Or.inr ⟨b, o, rfl, h2, fresh_holds T.st (fun blk hm i h1 h2 => F.before i h1 h2 blk hm) F.mem F.now ⟨ob, k1, k2, k3⟩ F.small.1 F.small.2⟩

/-- `tg3__parse_data_uri(uri, len, parts)`; only `data_len` matters here. -/
theorem probe_call {d sb rb ro : Nat} {args : List Expr} {s : Bytes} {sblk : Block} (S : w.St m A c) (O : w.Out m A rb ro 80)
    (hsJ : w.J sb) (hsm : w.mj sb = some sblk) (hsl : s.length ≤ sblk.length) (hst : sblk.take s.length = s) (hlen : s.length < 4294967295)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr sb 0, .int IntTy.u32 s.length, .ptr rb ro]) :
    ∃ k m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 39 args) .normal ⟨lc.upd d (.int IntTy.i32 k), m', false⟩ ∧
      w.To m A c m' A c (Reg rb ro 80) ∧ ((k = 0 ∧ dataUriBytes s = none) ∨
        (k = 1 ∧ ∃ dl, dl < 18446744073709551616 ∧ At m' rb (ro + 8) (encodeLE 8 dl) ∧ (dl = 0 → dataUriBytes s = none))) := by
  obtain ⟨blk, hO⟩ := O.ex
  have hne : sb ≠ rb := fun e => O.notJ (e ▸ hsJ)
  have hne' : rb ≠ 4096 := fun e => O.notJ (e ▸ S.litJ)
  have hd0 : List.take s.length (List.drop 0 sblk) = s := by simpa using hst
  obtain ⟨locF, hx⟩ := parse_data_uri_ptr_correct (frameLocals Gen.tg3__parse_data_uri.params [.ptr sb 0, .int IntTy.u32 s.length, .ptr rb ro])
    m sb 0 s.length rb ro sblk blk rfl rfl rfl ((S.ro sb hsJ).1.trans hsm) hO.mem S.lits hne hne' (by omega) (by omega) hO.len
  rw [hd0] at hx
  refine ⟨_, _, ExS.call_dst (d := d) (f := 39) (fn := Gen.tg3__parse_data_uri) ha rfl rfl hx, ?_⟩
  have hnone : ∀ {o}, B64.parseDataUri s s.length = o → (∀ a b c, o ≠ .ok a b c) → dataUriBytes s = none := fun {o} h h' => by
    cases hc : dataUriBytes s with
    | none => rfl
    | some n => obtain ⟨_, _, _, h1, _⟩ := data_uri_bytes.1 hc; exact absurd (h.symm.trans h1) (h' _ _ _)
  have mime : ∀ mi : Bytes, mi.length ≤ 63 → w.To m A c (m.upd rb (splice blk (ro + 16) (mi ++ [0]))) A c (Reg rb ro 80) := fun mi hm => by
    obtain ⟨blk', e, _, T, _⟩ := S.write (bs := mi ++ [0]) O (d := ro + 16) (by omega) (by simp; omega) (by simp)
    rw [hO.mem] at e; cases e
    exact T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; simp at this; omega⟩
  cases hp : B64.parseDataUri s s.length with
  | failStart =>
    have : parseResultBlock blk ro sb 0 .failStart = blk := rfl
    rw [this, mem_upd_of_eq m rb blk hO.mem]
    exact ⟨S.refl _, Or.inl ⟨rfl, hnone hp (by simp)⟩⟩
  | failNoSemi =>
    have : parseResultBlock blk ro sb 0 .failNoSemi = blk := rfl
    rw [this, mem_upd_of_eq m rb blk hO.mem]
    exact ⟨S.refl _, Or.inl ⟨rfl, hnone hp (by simp)⟩⟩
  | failBase64 mi => exact ⟨mime mi (parseDataUri_mime_len (Or.inl hp)), Or.inl ⟨rfl, hnone hp (by simp)⟩⟩
  | ok mi ds dl =>
    have hpr := parseDataUri_ok_props hp
    have T1 := mime mi hpr.1
    have O1 := O.next T1
    obtain ⟨b2, e2, _, T2, _⟩ := T1.st.write (bs := encodeLE 8 (ptrPack (.ptr sb (0 + ds)))) O1 (d := ro) (by omega) (by simp) (enc_ne (by omega))
    have O2 := O1.next T2
    obtain ⟨b3, e3, _, T3, a3⟩ := T2.st.write (bs := encodeLE 8 dl) O2 (d := ro + 8) (by omega) (by simp) (enc_ne (by omega))
    simp only [Mem.upd, if_true, Option.some.injEq] at e2 e3
    subst e2; subst e3
    simp only [Mem.upd_upd] at T2 T3 a3
    refine ⟨(T1.trans T2 fun x i _ _ h => ?_).trans T3 fun x i _ _ h => ?_, Or.inr ⟨rfl, dl, by omega, a3, fun h0 => ?_⟩⟩
    · exact ⟨h.1, h.2.1, by have := h.2.2; simp at this; omega⟩
    · exact ⟨h.1, by have := h.2.1; omega, by have := h.2.2; simp at this; omega⟩
    · cases hc : dataUriBytes s with
      | none => rfl
      | some n =>
        obtain ⟨_, _, _, h1, h2, _⟩ := data_uri_bytes.1 hc
        rw [hp] at h1; cases h1; omega

/-! ### The payload -/

/-- What a buffer gets: the length and the data. -/
structure Pay where
  n : UInt64
  d : BufData

/-- The pointer at `(q, qo)` leads to the data `d`. -/
def DataC (q qo : Nat) (d : BufData) (m : Mem) : Prop :=
  match d with
  | .bytes bs => bs = [] ∨ ∃ b o, b < 4294967295 ∧ o + bs.length < 4294967296 ∧ At m q qo (encodeLE 8 (ptrPack (.ptr b o))) ∧ At m b o bs
  | .borrowed b o => At m q qo (encodeLE 8 (ptrPack (.ptr b o)))

theorem Points.data {p : Val} {d : BufData} (h : Points p d m) (hp : At m q qo (encodeLE 8 (ptrPack p))) : DataC q qo d m := by
  cases d with
  | bytes bs => exact h.imp id fun ⟨b, o, e, h1, h2, h3⟩ => ⟨b, o, h1, h2, e ▸ hp, h3⟩
  | borrowed b o => have e : p = .ptr b o := h; subst e; exact hp

/-- `tg3_span` of the payload. -/
def CntC (q qo : Nat) (x : Pay) (m : Mem) : Prop := U64 q (qo + 8) x.n m ∧ DataC q qo x.d m

/-- A parser of the payload: returns 0 only after an error. -/
def PayOk (w : World) (m : Mem) (A : Arena) (c : Block) (lc : Locals) (q qo : Nat) (st : Stmt) (P : Pay → Prop) : Prop :=
  ∃ b m' A' c' x, ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc.upd 4 (boolVal b), m', false⟩ ∧
    w.To m A c m' A' c' (Reg q (qo + 24) 16) ∧ Holds w.ap w.cb m' A' (Rest m A q (qo + 24) 16) (CntC q (qo + 24) x) ∧
    (¬ hasErr c' → b = true ∧ P x)

def PayR (w : World) (m : Mem) (A : Arena) (c : Block) (q qo : Nat) (P : Pay → Prop) (o : Outcome) (s : State) : Prop :=
  ∃ b A' c' x, o = .ret (some (boolVal b)) ∧
    w.To m A c s.mem A' c' (Reg q (qo + 24) 16) ∧ Holds w.ap w.cb s.mem A' (Rest m A q (qo + 24) 16) (CntC q (qo + 24) x) ∧
    (¬ hasErr c' → b = true ∧ P x)

theorem PayOk.of {f : Nat} {fn : Func} {args : List Expr} {vs : List Val} {P : Pay → Prop} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs)
    (hf : Gen.prog f = some fn) (hl : fn.params.length = vs.length)
    (h : Wp (w.PayR m A c q qo P) (frameLocals fn.params vs) m fn.body) : w.PayOk m A c lc q qo (.call (some 4) f args) P := by
  obtain ⟨o, s', hx, b, A', c', x, rfl, h⟩ := h
  exact ⟨b, s'.mem, A', c', x, ExS.call_dst ha hf hl hx, h⟩

theorem pay_fail {P : Pay → Prop} (O : w.Out m A q qo 128) (hz : U64 q (qo + 32) 0 m) (T : w.To m A c m' A' c' Nil)
    (he : hasErr c') : Wp (fun o s => (∃ r, o = .ret r) ∧ w.PayR m A c q qo P o s) lc m' (.ret (some (.const (.int IntTy.i32 0)))) :=
  ⟨_, _, ExS.ret (EvE.const _), ⟨_, rfl⟩, false, A', c', ⟨0, .bytes []⟩, rfl, T.any,
    ((O.sub (qo' := qo + 24) (n' := 16) (by omega) (by omega)).holds T (T.at O hz (by omega) (by simp) fun _ _ _ h => h) (by omega) (by simp)).imp fun _ h => ⟨h, Or.inl rfl⟩,
    fun h => absurd he h⟩

theorem pay_store {P : Pay → Prop} {j : Nat} {pE nE : Expr} {p : Val} {x : Pay} (O : w.Out m A q qo 128) (T : w.To m A c m' A' c' Nil)
    (hj : lc j = some (.ptr q qo)) (hp : EvE Gen.prog ⟨lc, m', false⟩ pE p)
    (hn : ∀ m1, w.St m1 A' c' → EvE Gen.prog ⟨lc, m1, false⟩ nE (.int IntTy.u64 x.n.toNat)) (hd : Holds w.ap w.cb m' A' (Old m A) (Points p x.d)) (hs : ¬ hasErr c' → P x) :
    Wp (w.PayR m A c q qo P) lc m' (.seq (.store .ptr (.field (.field (.var j) 24) 0) pE)
      (.seq (.store (.int IntTy.u64) (.field (.field (.var j) 24) 8) nE) (.ret (some (.const (.int IntTy.i32 1)))))) := by
  have O' := O.next T
  have ef : ∀ {m A} k, k ≤ 16 → w.Out m A q qo 128 → EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var j) 24) k) (.ptr q (qo + 24 + k)) :=
    fun k hk O => (O.sub (qo' := qo + 24) (n' := 16) (by omega) (by omega)).ev_field (O.ev_field (EvE.var hj) (by omega)) hk
  obtain ⟨m1, y1, U1, a1⟩ := store_p T.st (O'.sub (qo' := qo + 24 + 0) (by omega) (by omega)) (ef 0 (by omega) O') hp
  have O1 := O'.next U1
  obtain ⟨m2, y2, U2, a2⟩ := store_u64 U1.st (O1.sub (qo' := qo + 24 + 8) (by omega) (by omega)) (ef 8 (by omega) O1) (hn _ U1.st)
  have U : w.To m' A' c' m2 A' c' (Reg q (qo + 24) 16) :=
    (U1.mono fun x i _ _ h => (⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩ : Reg q (qo + 24) 16 x i)).trans U2
      fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
  have TT := (T.any (R := Reg q (qo + 24) 16)).trans U fun _ _ _ _ h => h
  have OO := O.sub (qo' := qo + 24) (n' := 16) (by omega) (by omega)
  have a1' := U2.at (O1.sub (qo' := qo + 24) (n' := 16) (by omega) (by omega)) a1 (by omega) (by simp) fun i h1 h2 h => by
    have := h.2.1; simp at h2; omega
  have g := (hd.step U.step (fun x i hx _ h => by
    obtain ⟨rfl, h1, h2⟩ := h; exact O.old (by omega) (by omega)) U.st.env.nodup).mono (W' := Rest m A q (qo + 24) 16) fun x i _ _ h => h.1
  exact Goal.seq y1 (Goal.seq y2 ⟨_, _, ExS.ret (EvE.const _), true, A', c', x, rfl, TT,
    ((OO.holds TT a2 (by omega) (by simp)).and ((OO.holds TT a1' (by omega) (by simp)).and g)).imp fun _ h => ⟨h.1, h.2.2.data h.2.1⟩, fun he => ⟨rfl, hs he⟩⟩)

/-- `opts.base_dir` with its length: null or a readable string, the directory `dir`. -/
def BaseOk (w : World) : Prop := ∃ bv bl, Fld w.c0 248 (ptrPack bv) ∧ Fld32 w.c0 256 bl ∧ (bv = .null ∧ w.dir = [] ∨
    ∃ b o blk, bv = .ptr b o ∧ w.J b ∧ b < 4294967295 ∧ o < 4294967296 ∧ w.mj b = some blk ∧ o + bl ≤ blk.length ∧ w.dir = (blk.drop o).take bl)

/-- The options and the container as seen by the buffer parser. -/
structure BinOk (w : World) (bin : Bin) : Prop where
  base : w.BaseOk
  read : ∃ v, Fld w.c0 88 v
  free : ∃ v, Fld w.c0 96 v
  maxSize : ∃ v, Fld w.c0 240 v
  isBin : ∃ v, Fld32 w.c0 280 v ∧ (v ≠ 0 ↔ bin ≠ none)
  chunk : ∀ ck, bin = some (some ck) → ∃ b blk, w.J b ∧ b < 4294967295 ∧ w.mj b = some blk ∧
    ∃ o, o + ck.bytes.length ≤ blk.length ∧ o < 4294967296 ∧ Fld w.c0 264 (ptrPack (.ptr b o)) ∧ Fld w.c0 272 ck.bytes.length ∧
      (blk.drop o).take ck.bytes.length = ck.bytes ∧ ck.bytes.length < 4294967296 ∧
      ∃ zv, Fld32 w.c0 224 zv ∧ ck.loan = if zv = 0 then none else some (b, o)
  noChunk : bin = some none → Fld w.c0 264 0

def binSpec (chunk : Option Chunk) (bl : UInt64) : Option Pay :=
  match chunk with
  | some ck => if ck.bytes.length < bl.toNat then none else some ⟨bl, ck.data bl.toNat⟩
  | none => none

theorem ctx_ptr_at {o b k : Nat} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) (h : Fld w.c0 o (ptrPack (.ptr b k)))
    (hb : b < 4294967295) (hk : k < 4294967296) (ho : o + 8 ≤ 284) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var 0) o)) (.ptr b k) := by
  have hl := S.env.ctxLen
  exact evLoadFldPtr' (evFieldVar (o := o) h0 S.env.ctx (by omega)) S.env.ctx (by
    rw [Nat.zero_add]; exact h.ctxTo S.ctx ho) (by omega) hk

theorem truthy_ptr (b o : Nat) : truthy (.ptr b o) = .ok true := rfl

theorem bin_ok {chunk : Option Chunk} (hb : w.BinOk (some chunk)) {args : List Expr} {bl : UInt64} (S : w.St m A c) (O : w.Out m A q qo 128)
    (hz : U64 q (qo + 32) 0 m) (hbl : U64 q (qo + 16) bl m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, .ptr q qo]) :
    w.PayOk m A c lc q qo (.call (some 4) 163 args) (binSpec chunk bl = some ·) := by
  refine PayOk.of (fn := Gen.tg3__parse_buffer_bin) ha rfl rfl ?_
  have hlt : bl.toNat < 18446744073709551616 := bl.toNat_lt
  obtain ⟨blk, hO⟩ := O.ex
  have hOl := hO.len
  refine Goal.seq (ExS.set (i := 2) (v := .int IntTy.u64 bl.toNat) (evLoadFld (evFieldVar (j := 1) (o := 16) rfl hO.mem (by omega)) hO.mem
    (hbl.fld hO.mem hlt))) ?_
  generalize hl0 : (frameLocals Gen.tg3__parse_buffer_bin.params [.ptr w.cb 0, .ptr q qo]).upd 2 (.int IntTy.u64 bl.toNat) = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some (.ptr q qo) := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.int IntTy.u64 bl.toNat) := by rw [← hl0]; rfl
  have fail : ∀ {l' : Locals} {m' A' c'}, l' 0 = some (.ptr w.cb 0) → w.To m A c m' A' c' Nil → ∀ {code msg}, code < 2147483648 →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.PayR m A c q qo (binSpec chunk bl = some ·) o s) l' m'
        (.seq (bufErr code msg) (.ret (some (.const (.int IntTy.i32 0))))) := fun h0 T _ _ hc => by
    obtain ⟨m2, c2, hx, T2, he⟩ := bufErr_step T.st h0 hc
    exact Goal.seq hx (pay_fail O hz (T.trans T2 fun _ _ _ _ h => h) he)
  have hl := S.env.ctxLen
  cases chunk with
  | none =>
    have e := ctx_field_ptr (x := none) S (evFieldVar (j := 0) (o := 264) b0 S.env.ctx (by omega)) (by rw [Nat.zero_add]; exact hb.noChunk rfl) (by simp) (by omega)
    exact Goal.guard (EvE.lor_true (evLnotNull e) rfl) rfl (fun _ => fail b0 (S.refl _) (by omega)) fun h => by simp at h
  | some ck =>
    obtain ⟨bb, bblk, hJ, hb32, hbm, bo, hbl', hbo, f1, f2, hbytes, hck32, zv, hzv, hloan⟩ := hb.chunk ck rfl
    generalize hnn : ck.bytes.length = n at hbl' f2 hbytes hck32
    have e1 : ∀ {l' : Locals} {m' A' c'}, l' 0 = some (.ptr w.cb 0) → w.St m' A' c' →
        EvE Gen.prog ⟨l', m', false⟩ (.load .ptr (.field (.var 0) 264)) (.ptr bb bo) := fun h S => ctx_ptr_at S h f1 hb32 hbo (by omega)
    have e2 := evLtU64 l0 m false n bl.toNat _ _ (ctx_field_u64 S b0 f2 (by omega)) (EvE.var (i := 2) b2)
    refine Goal.guard (EvE.lor_false (evLnotPtr (e1 b0 S)) rfl e2 (truthy_boolVal _)) (truthy_boolVal _)
      (fun _ => fail b0 (S.refl _) (by omega)) fun h => ?_
    have hn : bl.toNat ≤ n := by simpa using h
    have hspec : binSpec (some ck) bl = some ⟨bl, ck.data bl.toNat⟩ := by simp [binSpec]; omega
    refine Goal.guard (opt_ev (a := 16) (b := 208) S b0 hzv (by omega)) (truthy_i32 _) (fun hz1 => ?_) fun hz0 => ?_
    · have hd : ck.data bl.toNat = .borrowed bb bo := by
        have : zv ≠ 0 := by simpa using hz1
        simp [Chunk.data, hloan, this]
      obtain ⟨o, s', hx, h⟩ := pay_store (P := (binSpec (some ck) bl = some ·)) (x := ⟨bl, ck.data bl.toNat⟩) O (S.refl _) b1 (e1 b0 S) (fun _ _ => EvE.var b2)
        (Holds.const (p := Points (.ptr bb bo) (ck.data bl.toNat) m) (by rw [hd]; rfl) |>.imp fun _ _ => by rw [hd]; rfl) fun _ => hspec
      obtain ⟨_, _, _, _, rfl, _⟩ := id h
      exact ⟨_, _, hx, ⟨_, rfl⟩, h⟩
    have hd : ck.data bl.toNat = .bytes ((bblk.drop bo).take bl.toNat) := by
      have : zv = 0 := by simpa using hz0
      simp only [Chunk.data, hloan, this, if_true]
      rw [← hbytes, List.take_take, Nat.min_eq_left hn]
    have hlb : ((bblk.drop bo).take bl.toNat).length = bl.toNat := by rw [List.length_take, List.length_drop]; omega
    have e3 : EvE Gen.prog ⟨l0, m, false⟩ (.un .lnot IntTy.i32 (.call 162 [(.var 2)])) (boolVal false) :=
      ev_lnot (x := true) (EvE.call (fn := Gen.tg3__u64_fits_size) (EvArgs.cons (EvE.var b2) EvArgs.nil) rfl rfl (ExS.ret (EvE.const _)))
    refine Goal.guard e3 rfl (fun h => by simp at h) fun _ => ?_
    obtain ⟨m1, x1, T1, hr⟩ := raw_alloc (d := 3) (n := bl.toNat) S hlt (EvArgs.cons (S.env.ev_arena b0) (EvArgs.cons (EvE.var b2) EvArgs.nil))
    refine Goal.seq x1 ?_
    have hgt : ∀ {l' : Locals} {m'}, l' 2 = some (.int IntTy.u64 bl.toNat) → EvE Gen.prog ⟨l', m', false⟩
        (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal (decide (bl.toNat > 0))) := fun h =>
      evGtU64 _ _ _ _ _ _ _ (EvE.var h) (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)
    cases ho : (A.alloc bl.toNat).1 with
    | none =>
      refine Goal.guard (EvE.land_true (evLnotNull (EvE.var (i := 3) rfl)) rfl (hgt b2) (truthy_boolVal _)) (truthy_boolVal _)
        (fun _ => fail (l' := l0.upd 3 (resVal none)) (code := 50) (msg := 4699) b0 T1 (by omega)) fun h => ?_
      refine Goal.seq (ExS.ite (bc := false) (hgt b2) (by rw [h]; rfl) ExS.skip) ?_
      have h0 : bl.toNat = 0 := by simpa using h
      exact pay_store (x := ⟨bl, ck.data bl.toNat⟩) O T1 b1 (EvE.var (i := 3) rfl) (fun _ _ => EvE.var (i := 2) b2)
        (Holds.const (p := True) trivial |>.imp fun _ _ => by rw [hd, h0]; exact Or.inl rfl) fun _ => hspec
    | some p =>
      obtain ⟨b, o⟩ := p
      obtain ⟨OB, hb', ho', hnew⟩ := hr b o ho
      refine Goal.guard (EvE.land_false (evLnotPtr (EvE.var (i := 3) (v := .ptr b o) rfl)) rfl) rfl (fun h => by simp at h) fun _ => ?_
      have : ∃ m2, ExS Gen.prog ⟨l0.upd 3 (.ptr b o), m1, false⟩ (.ite (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.memcpy (.var 3) (.load .ptr (.field (.var 0) 264)) (.var 2)) .skip) .normal ⟨l0.upd 3 (.ptr b o), m2, false⟩ ∧
          w.To m A c m2 (A.alloc bl.toNat).2 c Nil ∧ Holds w.ap w.cb m2 (A.alloc bl.toNat).2 (Old m A) (Points (.ptr b o) (ck.data bl.toNat)) := by
        by_cases h0 : bl.toNat > 0
        · have hsrc := (T1.st.ro bb hJ).1.trans hbm
          obtain ⟨blk1, e, hle, T2, a2⟩ := T1.st.write (bs := (bblk.drop bo).take bl.toNat) OB (d := o) (by omega) (by omega)
            (fun h => by rw [h] at hlb; simp at hlb; omega)
          have hne : b ≠ bb := fun e => OB.notJ (e ▸ hJ)
          refine ⟨_, ExS.ite (bc := true) (hgt b2) (by simp [h0, truthy_boolVal]) (ExS.memcpy (EvE.var (i := 3) (v := .ptr b o) rfl) (e1 b0 T1.st) (EvE.var b2) rfl ?_),
            T1.trans T2 fun x i hx hold h => ?_, ?_⟩
          · simp only [memcpyMem, hne, false_and, if_false, readBytes, hsrc, show bo + bl.toNat ≤ bblk.length by omega, if_true]
            exact writeBytes_eq m1 b o blk1 e _ hle
          · obtain ⟨rfl, h1, h2⟩ := h; rw [hlb] at h2; exact hnew i h1 h2 hold
          · rw [hd]
            exact (Holds.at a2 OB.own (fun i h1 h2 => ((OB.next T2).old h1 (by omega)).2) (fun i h1 h2 h => hnew i h1 (by omega) h) (by omega)).imp
              fun _ h => Or.inr ⟨b, o, rfl, hb', by omega, h⟩
        · exact ⟨m1, ExS.ite (bc := false) (hgt b2) (by simp [h0, truthy_boolVal]) ExS.skip, T1,
            Holds.const (p := True) trivial |>.imp fun _ _ => by rw [hd]; exact Or.inl (List.length_eq_zero_iff.1 (by omega))⟩
      obtain ⟨m2, x2, T2, H2⟩ := this
      refine Goal.seq x2 ?_
      exact pay_store (x := ⟨bl, ck.data bl.toNat⟩) O T2 b1 (EvE.var (i := 3) (v := .ptr b o) rfl) (fun _ _ => EvE.var (i := 2) b2) H2 fun _ => hspec

def uriSpec (uri : Bytes) (bl : UInt64) : Option Pay :=
  match dataUriBytes uri with
  | some bs => some ⟨bs.length.toUInt64, .bytes bs⟩
  | none => if 0 < bl.toNat then none else some ⟨0, .bytes []⟩

theorem data_uri_ok {args : List Expr} {op : Val} {ov : Value} {s : Bytes} {bl : UInt64} (S : w.St m A c) (O : w.Out m A q qo 128)
    (hv : w.JV op (some ov)) (hg : get? ov (str "uri") = some (.string s)) (hs : s ≠ []) (hsx : StrC q (qo + 40) s m)
    (hz : U64 q (qo + 32) 0 m) (hbl : U64 q (qo + 16) bl m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo]) :
    w.PayOk m A c lc q qo (.call (some 4) 164 args) (uriSpec s bl = some ·) := by
  refine PayOk.of (fn := Gen.tg3__parse_buffer_data_uri) ha rfl rfl ?_
  have hlt : bl.toNat < 18446744073709551616 := bl.toNat_lt
  have hslen : s.length < 4294967295 := by
    obtain ⟨_, _, h | ⟨b, o, _, h, _⟩⟩ := hsx
    · exact absurd h.1 hs
    · omega
  refine Goal.get "uri" S (jo := 1) rfl hv (by key_lit S) fun p hp => ?_
  rw [hg] at hp
  obtain ⟨vb, sb, sblk, vblk, hsb, hvs, hvJ, hsJ, hvm, hsm, hsl, hst, hpay⟩ := uri_payload hp hs
  generalize hl0 : (frameLocals Gen.tg3__parse_buffer_data_uri.params [.ptr w.cb 0, op, .ptr q qo]).upd 3 p = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.ptr q qo) := by rw [← hl0]; rfl
  have b3 : l0 3 = some p := by rw [← hl0]; rfl
  obtain ⟨x1, T1⟩ := setLen_step (lc := l0) S b0 (v := 0) (e := (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)
  refine Goal.seq x1 ?_
  generalize m.upd w.cb (splice c 296 (encodeLE 8 0)) = m1 at T1 ⊢
  generalize splice c 296 (encodeLE 8 0) = c1 at T1
  -- fields of the buffer in later states
  have elen : ∀ {l' : Locals} {m' A' c'}, l' 2 = some (.ptr q qo) → w.To m A c m' A' c' Nil →
      EvE Gen.prog ⟨l', m', false⟩ (.load (.int IntTy.u32) (.field (.field (.var 2) 40) 8)) (.int IntTy.u32 s.length) := fun h T =>
    ld32 (j := 2) (d := 48) (N := 128) (t := IntTy.u32) (O.next T) h rfl (by omega) (T.at O hsx.1 (by omega) (by simp) fun _ _ _ h => h) (by omega) rfl
  have ebl : ∀ {l' : Locals} {m' A' c'}, l' 2 = some (.ptr q qo) → w.To m A c m' A' c' Nil →
      EvE Gen.prog ⟨l', m', false⟩ (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 2) 16)) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal (decide (bl.toNat > 0))) := fun h T => by
    obtain ⟨blk, hO⟩ := (O.next T).ex
    have hOl := hO.len
    exact evGtU64 _ _ _ _ _ _ _ (evLoadFld (evFieldVar (o := 16) h hO.mem (by omega)) hO.mem
      ((T.at O hbl (by omega) (by simp) fun _ _ _ h => h).fld hO.mem hlt)) (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)
  have hl1 := T1.st.env.ctxLen
  obtain ⟨r, m2, A2, c2, bs, x2, T2, _, hf, hr⟩ := decode_call (d := 4) (lc := l0) T1.st hsb hvs hvJ hsJ hvm hsm hsl hst hslen
    (EvArgs.cons (T1.st.env.ev_arena b0) (EvArgs.cons (hpay T1.st b3) (EvArgs.cons (elen b2 T1) (EvArgs.cons
      (by simpa using evFieldVar (o := 296) b0 T1.st.env.ctx (by omega)) (EvArgs.cons (EvE.const _) (EvArgs.cons
        (EvE.cast (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) EvArgs.nil))))))
  have T12 := T1.trans T2 fun _ _ _ _ h => h
  refine Goal.seq x2 ?_
  generalize hnl : bs.length = n at hf
  have en : ∀ {l' : Locals}, l' 0 = some (.ptr w.cb 0) → ∀ m1 A1, w.St m1 A1 c2 →
      EvE Gen.prog ⟨l', m1, false⟩ (.load (.int IntTy.u64) (.field (.var 0) 296)) (.int IntTy.u64 n) := fun h m1 A1 S => by
    have := S.env.ctxLen
    exact evLoadFld (evFieldVar (o := 296) h S.env.ctx (by omega)) S.env.ctx (by rw [Nat.zero_add]; exact hf)
  have hn64 : n < 18446744073709551616 := hf.2.2
  have hnn : n.toUInt64.toNat = n := by simp; omega
  have x2' : (l0.upd 4 r) 4 = some r := by simp [Locals.upd]
  rcases hr with ⟨rfl, rfl⟩ | ⟨b, o, rfl, hc, hH⟩
  rotate_left
  · refine Goal.guard (EvE.land_false (evLnotPtr (EvE.var (i := 4) (v := .ptr b o) rfl)) rfl) rfl (fun h => by simp at h) fun _ => ?_
    refine Goal.guard (evLnotPtr (EvE.var (i := 4) (v := .ptr b o) rfl)) rfl (fun h => by simp at h) fun _ => ?_
    exact pay_store (x := ⟨n.toUInt64, .bytes bs⟩) O T12 b2 (EvE.var (i := 4) (v := .ptr b o) rfl)
      (fun m1 S => by rw [hnn]; exact en (l' := l0.upd 4 (.ptr b o)) b0 _ _ S)
      (hH.mono fun x i hx ho h => T1.step.old T1.st.env.nodup hx h) fun _ => by simp [uriSpec, hc, hnl]
  obtain rfl : n = 0 := by rw [← hnl]; rfl
  refine Goal.guard (EvE.land_true (evLnotNull (EvE.var (i := 4) rfl)) rfl (ebl b2 T12) (truthy_boolVal _)) (truthy_boolVal _) (fun _ => ?_) fun h0 => ?_
  · obtain ⟨m3, c3, x3, T3, he⟩ := bufErr_step (lc := l0.upd 4 .null) T12.st b0 (code := 51) (msg := 4723) (by omega)
    exact Goal.seq x3 (pay_fail O hz (T12.trans T3 fun _ _ _ _ h => h) he)
  have hspec : dataUriBytes s = none → uriSpec s bl = some ⟨0, .bytes []⟩ := fun h => by
    have : ¬ 0 < bl.toNat := by simpa using h0
    simp [uriSpec, h, this]
  -- no bytes are declared: look again whether there is a payload
  have finish : ∀ {l' : Locals} {m3 A3 c3}, l' 0 = some (.ptr w.cb 0) → l' 2 = some (.ptr q qo) → l' 4 = some .null →
      w.To m2 A2 c2 m3 A3 c2 Nil → c3 = c2 → dataUriBytes s = none →
      Wp (w.PayR m A c q qo (uriSpec s bl = some ·)) l' m3 (.seq (.store .ptr (.field (.field (.var 2) 24) 0) (.var 4))
        (.seq (.store (.int IntTy.u64) (.field (.field (.var 2) 24) 8) (.load (.int IntTy.u64) (.field (.var 0) 296))) (.ret (some (.const (.int IntTy.i32 1)))))) :=
    fun h0 h2 h4 T _ hc => pay_store (x := ⟨0, .bytes []⟩) O (T12.trans T fun _ _ _ _ h => h) h2 (EvE.var h4) (fun m1 S => en h0 _ _ S)
      points_nil fun _ => hspec hc
  obtain ⟨r5, m3, A3, c3, x3, T3, hr⟩ := alloc_call (d := 5) (path := .null) (n := 80) (lc := l0.upd 4 .null)
    (args := [(.var 0), (.const (.int IntTy.u64 80)), (.const .null)]) T12.st (by decide) (by decide)
    (EvArgs.cons (EvE.var (i := 0) b0) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)))
  have T13 := T12.trans T3 fun _ _ _ _ h => h
  have hneg : EvE Gen.prog ⟨l0.upd 4 .null, m2, false⟩ (.un .lnot IntTy.i32 (.var 4)) (boolVal true) := evLnotNull (EvE.var (i := 4) rfl)
  -- the nested block either returns 0 after an error or falls through
  have branch : ∀ {o s'} {rest : Stmt}, ExS Gen.prog ⟨(l0.upd 4 .null).upd 5 (resVal r5), m3, false⟩ rest o s' → o ≠ .normal → w.PayR m A c q qo (uriSpec s bl = some ·) o s' →
      ∀ rest', Wp (w.PayR m A c q qo (uriSpec s bl = some ·)) (l0.upd 4 .null) m2 (.seq (.ite (.un .lnot IntTy.i32 (.var 4))
        (.seq (.call (some 5) 133 [(.var 0), (.const (.int IntTy.u64 80)), (.const .null)]) rest) .skip) rest') := fun hx ho hp rest' => by
    obtain ⟨b, A', c', x, rfl, _⟩ := id hp
    exact ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) hneg rfl (ExS.seq x3 hx)), hp⟩
  rcases hr with ⟨rfl, he, _⟩ | ⟨rb, ro, rfl, rfl, OB, hb32, ho32, hnew⟩
  · obtain ⟨o, s', hx, ⟨r, rfl⟩, hp⟩ := pay_fail (lc := (l0.upd 4 .null).upd 5 .null) (P := (uriSpec s bl = some ·)) O hz T13 he
    exact branch (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 5) rfl)) rfl hx)) (by simp) hp _
  obtain ⟨k, m4, x4, T4, hk⟩ := probe_call (d := 6) (lc := (l0.upd 4 .null).upd 5 (.ptr rb ro)) T13.st OB hsJ hsm hsl hst hslen
    (EvArgs.cons (hpay T13.st (j := 3) b3) (EvArgs.cons (elen (l' := (l0.upd 4 .null).upd 5 (.ptr rb ro)) b2 T13) (EvArgs.cons (EvE.var (i := 5) rfl) EvArgs.nil)))
  have T34 : w.To m2 A2 c3 m4 A3 c3 Nil := T3.trans T4 fun x i hx ho ⟨e, h1, h2⟩ => hnew i h1 h2 (e ▸ ho)
  have T14 := T12.trans T34 fun _ _ _ _ h => h
  have g5 : EvE Gen.prog ⟨(l0.upd 4 .null).upd 5 (.ptr rb ro), m3, false⟩ (.un .lnot IntTy.i32 (.var 5)) (boolVal false) :=
    evLnotPtr (EvE.var (i := 5) (v := .ptr rb ro) rfl)
  have through : ∀ {cnd a}, EvE Gen.prog ⟨((l0.upd 4 .null).upd 5 (.ptr rb ro)).upd 6 (.int IntTy.i32 k), m4, false⟩ cnd (boolVal false) →
      dataUriBytes s = none → Wp (w.PayR m A c q qo (uriSpec s bl = some ·)) (l0.upd 4 .null) m2 (.seq (.ite (.un .lnot IntTy.i32 (.var 4))
        (.seq (.call (some 5) 133 [(.var 0), (.const (.int IntTy.u64 80)), (.const .null)])
          (.seq (.ite (.un .lnot IntTy.i32 (.var 5)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.seq (.call (some 6) 39 [(.load .ptr (.field (.field (.field (.var 3) 8) 0) 0)), (.load (.int IntTy.u32) (.field (.field (.var 2) 40) 8)), (.var 5)])
              (.ite cnd a .skip)))) .skip)
        (.seq (.store .ptr (.field (.field (.var 2) 24) 0) (.var 4))
          (.seq (.store (.int IntTy.u64) (.field (.field (.var 2) 24) 8) (.load (.int IntTy.u64) (.field (.var 0) 296))) (.ret (some (.const (.int IntTy.i32 1))))))) :=
    fun h hc => Goal.seq (ExS.ite (bc := true) hneg rfl (ExS.seq x3 (ExS.seq (ExS.ite (bc := false) g5 rfl ExS.skip) (ExS.seq x4 (ExS.ite (bc := false) h rfl ExS.skip)))))
      (finish (c3 := c3) b0 b2 rfl T34 rfl hc)
  rcases hk with ⟨rfl, hc⟩ | ⟨rfl, dl, hdl, a4, hc⟩
  · exact through (EvE.land_false (EvE.var (i := 6) rfl) rfl) hc
  · obtain ⟨blk, hO⟩ := (OB.next T4).ex
    have hOl := hO.len
    have e6 : EvE Gen.prog ⟨((l0.upd 4 .null).upd 5 (.ptr rb ro)).upd 6 (.int IntTy.i32 1), m4, false⟩
        (.bin .gt (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 5) 8)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal (decide (dl > 0))) :=
      evGtU64 _ _ _ _ _ _ _ (evLoadFld (evFieldVar (j := 5) (b := rb) (q := ro) (o := 8) rfl hO.mem (by omega)) hO.mem (a4.fld hO.mem hdl))
        (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)
    have e7 := EvE.land_true (EvE.var (p := Gen.prog) (s := ⟨((l0.upd 4 .null).upd 5 (.ptr rb ro)).upd 6 (.int IntTy.i32 1), m4, false⟩) (i := 6) (v := .int IntTy.i32 1) rfl) rfl e6 (truthy_boolVal _)
    by_cases h : dl > 0
    · obtain ⟨c5, x5, hct, ho5, he5⟩ := ctx_oom_call (s := ⟨((l0.upd 4 .null).upd 5 (.ptr rb ro)).upd 6 (.int IntTy.i32 1), m4, false⟩) (path := .null)
        (args := [(.var 0), (.const .null)]) rfl (EvArgs.cons (EvE.var (i := 0) b0) (EvArgs.cons (EvE.const _) EvArgs.nil)) T14.st.env.ctx T14.st.env.ctxLen T14.st.inv T14.st.env.ctxErr
      obtain ⟨E5, S5⟩ := T14.st.env.setCtx hct (fun _ _ => False)
      have T5 := T14.trans (T14.st.next E5 hct (fun _ => he5) S5 fun _ _ _ h => h) fun _ _ _ _ h => h
      obtain ⟨o, s', hx, ⟨r, rfl⟩, hp⟩ := pay_fail (lc := ((l0.upd 4 .null).upd 5 (.ptr rb ro)).upd 6 (.int IntTy.i32 1)) (P := (uriSpec s bl = some ·)) O hz T5 he5
      exact branch (ExS.seq (ExS.ite (bc := false) g5 rfl ExS.skip) (ExS.seq x4 (ExS.ite (bc := true) e7 (by simp [h, truthy_boolVal]) (ExS.seq x5 hx)))) (by simp) hp _
    · exact through (by rw [decide_eq_false h] at e7; exact e7) (hc (by omega))

end World
end GlTF.C.Proofs
