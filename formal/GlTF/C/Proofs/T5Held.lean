/-
  T5: files of the caller. `Held` is the state between `read_file` and
  `free_file`.
-/
import GlTF.C.Proofs.T5Buffer
import GlTF.C.Proofs.ExtStep
import GlTF.C.Proofs.ExtUri

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- An arena next to other users of the allocator. -/
theorem ArenaAt.other {m m' : Mem} {ap nx rm : Nat} {A : Arena} (h : ArenaAt m ap A) (hk : ∀ x, x = ap ∨ x ∈ ids A → m' x = m x)
    (hal' : readAllocMeta m' = some (nx, rm)) (h1 : A.next ≤ nx) (h2 : nx ≤ 4294967295)
    (hn : ∀ x, nx ≤ x → x ≠ allocMetaBlockId → m' x = none) : ArenaAt m' ap { A with next := nx, rem := rm } := by
  obtain ⟨ab, hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch, hnd, hids, hal, hfr, hnx, htot, hle⟩ := h
  exact ⟨ab, (hk _ (Or.inl rfl)).trans hab, hlen, hmeta, Fh, Fc, Ft, Fb, Fx, Fs, hch.frame_ids fun b hb => hk _ (Or.inr (List.mem_map_of_mem hb)),
    hnd, fun b hb => ⟨Nat.lt_of_lt_of_le (hids b hb).1 h1, (hids b hb).2⟩, hal', hn, h2, htot, hle⟩

/-- Writes to the scratch objects of the context. -/
theorem CtxTo.scratch {c bs : Block} {d : Nat} (hd : 296 ≤ d) (hl : d + bs.length ≤ c.length) :
    CtxTo c (splice c d bs) ∧ (hasErr (splice c d bs) ↔ hasErr c) ∧ (oomErr (splice c d bs) ↔ oomErr c) := by
  have h1 : flagAt (splice c d bs) 284 = flagAt c 284 := by unfold flagAt; rw [read_prefix c d _ hl 284 4 (by omega)]
  have h2 : flagAt (splice c d bs) 288 = flagAt c 288 := by unfold flagAt; rw [read_prefix c d _ hl 288 4 (by omega)]
  have e1 : hasErr (splice c d bs) ↔ hasErr c := by unfold hasErr; rw [h1]
  have e2 : oomErr (splice c d bs) ↔ oomErr c := by unfold oomErr; rw [h2]
  refine ⟨⟨splice_length _ _ _ hl, fun i hi => ?_, e1.2, e2.2⟩, e1, e2⟩
  rw [splice_getElem? _ _ _ hl, if_pos (by omega)]

theorem evLoadPtrRaw {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b o v : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b o)) (hm : m b = some blk) (hf : Fld blk o v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr e) (ptrUnpack v) := by
  refine EvE.load he ?_
  have h8 : o + 8 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt (by simpa using hf.2.2)]; rfl

theorem ptrUnpack_ne {v : Nat} (h : v ≠ 0) : ∃ b o, ptrUnpack v = .ptr b o := ⟨_, _, by unfold ptrUnpack; rw [if_neg h]⟩

theorem te_ptrRaw {s : State} {e : Expr} {v : Nat} (h : EvE Gen.prog s e (ptrUnpack v)) : TE s e (v ≠ 0) := by
  by_cases hv : v = 0
  · subst hv; exact (TE.null h).congr (by simp)
  · obtain ⟨b, o, e'⟩ := ptrUnpack_ne hv
    rw [e'] at h; exact (TE.ptr h).congr (by simp [hv])

theorem encodeLE_decodeLE' : ∀ l : List UInt8, encodeLE l.length (decodeLE l) = l
  | [] => rfl
  | b :: l => by
    have hb := b.toNat_lt
    have h1 : (b.toNat + 256 * decodeLE l) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decodeLE l) / 256 = decodeLE l := by omega
    simp only [List.length_cons, encodeLE, decodeLE, h1, h2, encodeLE_decodeLE' l]
    simp

theorem fld_any {blk : Block} {o : Nat} (h : o + 8 ≤ blk.length) : ∃ v, Fld blk o v := by
  have hl : ((blk.drop o).take 8).length = 8 := by rw [List.length_take, List.length_drop]; omega
  refine ⟨decodeLE ((blk.drop o).take 8), h, ?_, ?_⟩
  · have := encodeLE_decodeLE' ((blk.drop o).take 8); rw [hl] at this; exact this.symm
  · have := decodeLE_lt' ((blk.drop o).take 8); rwa [hl] at this

theorem fld_put {c pv : Block} {d : Nat} (hp : pv.length = 8) (hd : d + 8 ≤ c.length) : ∃ v, pv = encodeLE 8 v ∧ v < 18446744073709551616 ∧ Fld (splice c d pv) d v := by
  have e := encodeLE_decodeLE' pv
  have hl := decodeLE_lt' pv
  rw [hp] at e hl
  exact ⟨decodeLE pv, e.symm, hl, by have h := Fld.splice_same hd hl; rwa [e] at h⟩

theorem fld_scratch {c bs : Block} {o d v : Nat} (hf : Fld c o v) (hl : d + bs.length ≤ c.length) (h : o + 8 ≤ d ∨ d + bs.length ≤ o) :
    Fld (splice c d bs) o v := by
  refine ⟨by rw [splice_length _ _ _ hl]; exact hf.1, ?_, hf.2.2⟩
  rcases h with h | h
  · rw [read_prefix c d _ hl o 8 h]; exact hf.2.1
  · rw [read_suffix c d _ hl o 8 h]; exact hf.2.1

theorem extMk_rep {o1 o2 : List Nat} {s1 s2 : List UInt8} (h : extMk o1 s1 = extMk o2 s2) (h1 : o1.length < 4294967296)
    (h2 : o2.length < 4294967296) : o1.length = o2.length ∧ ∀ l s, extMk (l ++ o1) s = extMk (l ++ o2) s := by
  have hl : o1.length = o2.length := by
    have := extMk_count (s := s1) h1; rw [h, extMk_count h2] at this; exact this.symm
  have hf : o1.flatMap (encodeLE 8) = o2.flatMap (encodeLE 8) := by
    have a := extMk_take (s := s1) h1
    rw [h, extMk_take h2, hl] at a
    exact (List.append_cancel_left a).symm
  exact ⟨hl, fun l s => by simp [extMk, hl, hf]⟩

theorem extMk_inj {o1 o2 : List Nat} {s1 s2 : List UInt8} (h : extMk o1 s1 = extMk o2 s2) (h1 : o1.length < 4294967296)
    (h2 : o2.length < 4294967296) : s1 = s2 := by
  have := extMk_drop (s := s1) h1; rw [h, extMk_drop h2] at this; exact this.symm

namespace World
variable {w : World} {m m' m0 m1 m2 : Mem} {A A' A0 A1 : Arena} {c c' c0 c1 : Block} {q qo : Nat} {lc : Locals} {os : List Nat}

theorem Keeps.mk {o1 o2 : List Nat} {s s' : List UInt8} (h : m extBlockId = some (extMk o1 s)) (hl : o1.length < 4294967296)
    (h' : m' extBlockId = some (extMk o2 s')) (hl' : o2.length < 4294967296) (hk : ∃ k, s' = scriptAt s k) : Keeps m m' := by
  rintro sc ⟨o3, k, e, l⟩
  obtain ⟨j, rfl⟩ := hk
  rw [h] at e
  obtain rfl := extMk_inj (Option.some.inj e) hl l
  exact ⟨o2, k + j, by rw [h', scriptAt_add], hl'⟩

/-- Where the callbacks are after some steps. -/
theorem Keeps.at {o1 o2 : List Nat} {s s' : List UInt8} (h : Keeps m m') (h1 : m extBlockId = some (extMk o1 s)) (hl : o1.length < 4294967296)
    (h2 : m' extBlockId = some (extMk o2 s')) (hl' : o2.length < 4294967296) : ∃ k, s' = scriptAt s k := by
  obtain ⟨o3, k, e, l⟩ := h s ⟨o1, 0, h1, hl⟩
  rw [h2] at e
  exact ⟨k, extMk_inj (Option.some.inj e) hl' l⟩

theorem Served.mk {s : List UInt8} {p d : Bytes} (h : m extBlockId = some (extMk os s)) (hl : os.length < 4294967296) (hd : fileOf s p = some d) :
    Served m p d := by
  rintro sc ⟨o3, k, e, l⟩
  rw [h] at e
  exact ⟨k, by rw [← extMk_inj (Option.some.inj e) hl l]; exact hd⟩

theorem ExtTo.mk {fre : Prop} {l : List Nat} {s s' : List UInt8} (h : m extBlockId = some (extMk os s)) (hl : os.length < 4294967296)
    (h' : m' extBlockId = some (extMk (l ++ os) s')) (hl' : (l ++ os).length < 4294967296) (hf : fre → l = []) (hk : ∃ k, s' = scriptAt s k) : ExtTo fre m m' := by
  refine ⟨Keeps.mk h hl h' hl' hk, fun o1 s1 e1 l1 => ?_⟩
  rw [h] at e1
  obtain ⟨g1, g2⟩ := extMk_rep (Option.some.inj e1) hl l1
  exact ⟨l, s', by rw [h', g2], by simp only [List.length_append] at hl' ⊢; omega, hf⟩

/-- A step that writes no old data, without a claim about the callbacks. -/
structure Qt (w : World) (m : Mem) (A : Arena) (c : Block) (m' : Mem) (A' : Arena) (c' : Block) : Prop where
  st : w.St m' A' c'
  step : StepW w.ap w.cb m m' A A' Nil
  ctx : CtxTo c c'

theorem To.qt (T : w.To m A c m' A' c' Nil) : w.Qt m A c m' A' c' := ⟨T.st, T.step, T.ctx⟩
theorem Qt.trans (h1 : w.Qt m A c m1 A1 c1) (h2 : w.Qt m1 A1 c1 m' A' c') : w.Qt m A c m' A' c' :=
  ⟨h2.st, h1.step.trans' h2.step (fun _ _ _ _ h => h) h1.st.env.nodup h2.st.env.own, h1.ctx.trans h2.ctx⟩
theorem Qt.to (h : w.Qt m A c m' A' c') (hx : ExtTo w.freeSet m m') : w.To m A c m' A' c' Nil := ⟨h.st, h.step, h.ctx, hx⟩

theorem St.qt (S : w.St m A c) (E : Env w.ap w.cb m' A' c') (hc : CtxTo c c') (hi : oomErr c' → hasErr c')
    (h : StepW w.ap w.cb m m' A A' Nil) (hx : ∃ os s, m' extBlockId = some (extMk os s) ∧ os.length < 4294967296) (hk : Keeps m m') : w.Qt m A c m' A' c' := by
  refine ⟨⟨E, hi, S.ctx.trans hc, fun x hx => ?_, hx, S.scr.trans hk, S.litJ, S.lit⟩, h, hc⟩
  obtain ⟨h1, ⟨b, h2⟩, h3, h4⟩ := S.ro x hx
  have hm : m x = some b := h1.trans h2
  refine ⟨by rw [h.same h3 h4 (fun _ h => h) hm, h2], ⟨b, h2⟩, h3, fun hin => ?_⟩
  rcases h.fresh x hin with h' | h'
  · exact h4 h'
  · rw [hm] at h'; cases h'

theorem scratch_step (S : w.St m A c) {bs : Bytes} {d : Nat} (hd : 296 ≤ d) (hl : d + bs.length ≤ c.length) :
    w.To m A c (m.upd w.cb (splice c d bs)) A (splice c d bs) Nil := by
  have h := CtxTo.scratch hd hl
  obtain ⟨E, T⟩ := S.env.setCtx h.1 (fun _ _ => False)
  exact S.next E h.1 (fun ho => h.2.1.2 (S.inv (h.2.2.1 ho))) T fun _ _ _ h => h

theorem ext_step (S : w.St m A c) {o1 : List Nat} {s1 : List UInt8} (hl : o1.length < 4294967296)
    (hk : ∀ os s, m extBlockId = some (extMk os s) → os.length < 4294967296 → ∃ k, s1 = scriptAt s k) :
    w.Qt m A c (m.upd extBlockId (extMk o1 s1)) A c := by
  have E := S.env
  obtain ⟨xb, hxb⟩ := E.extMem
  refine S.qt ⟨E.arena.upd_foreign hxb E.apExt (by decide) E.extIds, by simp [Mem.upd, E.cbExt.symm, E.ctx], E.ctxRoom, E.ctxArena, E.ctxErr, E.cbAp,
    E.cbMeta, E.cbIds, ⟨_, by simp [Mem.upd]; rfl⟩, E.apExt, E.cbExt, E.extIds, E.budget⟩ (.refl _) S.inv
    ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ?_⟩ ⟨o1, s1, by simp [Mem.upd], hl⟩
    (by obtain ⟨os, s, e, l⟩ := S.ext; exact .mk e l (by simp [Mem.upd]) hl (hk os s e l))
  have : x ≠ extBlockId := fun e => ho (Or.inr (Or.inr (Or.inr e)))
  exact ⟨blk, by simp [Mem.upd, this, hm], rfl, fun _ _ _ => rfl⟩

/-- A block of the caller appears. -/
theorem appear_step (S : w.St m A c) {id n : Nat} {data : Block} (h : allocStep m n = .ok (some id, m1)) :
    ∃ A', w.Qt m A c (m1.upd id data) A' c ∧ m id = none ∧ id ∉ ids A' ∧ ¬ Own w.ap w.cb id ∧ ¬ w.J id ∧ id < 4294967295 ∧
      ∀ x, x ≠ id → x ≠ allocMetaBlockId → m1 x = m x := by
  obtain ⟨rm, hal, hn, hlt, _, hal1, hk⟩ := allocStep_some_spec h
  have E := S.env
  have hnx : id = A.next := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := E.arena
    rw [hal] at h'; exact congrArg Prod.fst (Option.some.inj h')
  obtain ⟨xb, hxb⟩ := E.extMem
  have ne : ∀ {x b}, m x = some b → x ≠ id := fun hm e => by rw [e, hn] at hm; cases hm
  have hap : w.ap ≠ id := by obtain ⟨ab, hab, _⟩ := E.arena; exact ne hab
  have hidm : id ≠ allocMetaBlockId := by simp [allocMetaBlockId]; omega
  have hin : id ∉ ids A := fun h => by
    obtain ⟨B, hB, e⟩ := List.mem_map.mp h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hids, _⟩ := E.arena
    have := (hids B hB).1; omega
  have kk : ∀ x, x ≠ id → x ≠ allocMetaBlockId → (m1.upd id data) x = m x := fun x h1 h2 => by simp [Mem.upd, h1, hk x h1 h2]
  have hA : ArenaAt (m1.upd id data) w.ap { A with next := id + 1, rem := rm - n } := by
    refine E.arena.other (fun x hx => ?_) (by rw [readAllocMeta_upd hidm]; exact hal1) (by omega) (by omega) fun x h1 h2 => ?_
    · rcases hx with rfl | hx
      · exact kk _ hap (by obtain ⟨_, _, _, h, _⟩ := E.arena; exact h)
      · refine kk _ (fun e => hin (e ▸ hx)) fun e => E.own _ hx (Or.inr (Or.inl e))
    · rw [kk x (by omega) h2]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr, _⟩ := E.arena
      exact hfr x (by omega) h2
  have hno : ¬ Own w.ap w.cb id := by
    rintro (h | h | h | h)
    · exact hap h.symm
    · exact hidm h
    · exact ne E.ctx h.symm
    · exact ne hxb h.symm
  refine ⟨_, S.qt ⟨hA, by rw [kk _ (ne E.ctx) E.cbMeta]; exact E.ctx, E.ctxRoom, E.ctxArena, E.ctxErr, E.cbAp, E.cbMeta, E.cbIds,
    ⟨xb, by rw [kk _ (ne hxb) (by decide)]; exact hxb⟩, E.apExt, E.cbExt, E.extIds, E.budget⟩ (.refl _) S.inv
    ⟨fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩, fun x hx => Or.inl hx, fun x blk ho hm => ?_⟩ ?_ (.same (kk _ (ne hxb) (by decide))), hn, hin, hno, fun hJ => ?_, hlt, hk⟩
  · exact ⟨blk, by rw [kk x (ne hm) fun e => ho (Or.inr (Or.inl e))]; exact hm, rfl, fun _ _ _ => rfl⟩
  · rw [kk _ (ne hxb) (by decide)]; exact S.ext
  · obtain ⟨h1, ⟨b, h2⟩, _⟩ := S.ro id hJ
    rw [h1, h2] at hn; cases hn

/-- A block of the caller disappears. -/
theorem vanish_step (S : w.St m A c) {id : Nat} (h0 : m0 id = none) (hs : StepW w.ap w.cb m0 m A0 A Nil) (hin : id ∉ ids A) (hno : ¬ Own w.ap w.cb id)
    (hJ : ¬ w.J id) (hlt : id < 4294967295) : w.St (m.erase id) A c ∧ StepW w.ap w.cb m0 (m.erase id) A0 A Nil := by
  have E := S.env
  have kk : ∀ x, x ≠ id → (m.erase id) x = m x := fun x h => by simp [Mem.erase, h]
  have ne : ∀ {x}, Own w.ap w.cb x → x ≠ id := fun h e => hno (e ▸ h)
  have hA : ArenaAt (m.erase id) w.ap A := by
    have hal : readAllocMeta m = some (A.next, A.rem) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := E.arena; exact h'
    have hnx : A.next ≤ 4294967295 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', _⟩ := E.arena; exact h'
    refine E.arena.other (nx := A.next) (rm := A.rem) (fun x hx => ?_) (by rw [meta_of_eq (kk _ (ne (Or.inr (Or.inl rfl))))]; exact hal) (Nat.le_refl _) hnx fun x h1 h2 => ?_
    · rcases hx with rfl | hx
      · exact kk _ (ne (Or.inl rfl))
      · exact kk _ fun e => hin (e ▸ hx)
    · by_cases e : x = id
      · simp [Mem.erase, e]
      · rw [kk x e]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr, _⟩ := E.arena
        exact hfr x h1 h2
  have ex := kk extBlockId (ne (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨⟨⟨hA, by rw [kk _ (ne (Or.inr (Or.inr (Or.inl rfl))))]; exact E.ctx, E.ctxRoom, E.ctxArena, E.ctxErr, E.cbAp, E.cbMeta, E.cbIds,
    by rw [ex]; exact E.extMem, E.apExt, E.cbExt, E.extIds, E.budget⟩, S.inv, S.ctx, fun x hx => ?_, by rw [ex]; exact S.ext, S.scr.trans (.same ex), S.litJ, S.lit⟩,
    ⟨hs.sub, hs.fresh, fun x blk ho hm => ?_⟩⟩
  · rw [kk x fun e => hJ (e ▸ hx)]; exact S.ro x hx
  · have : x ≠ id := fun e => by rw [e, h0] at hm; cases hm
    rw [kk x this]; exact hs.keep x blk ho hm

/-! ### An open file -/

/-- `ctx->file_data` is null, or the last file that `read_file` returned, for `path`; since
    `(m0, A0, c0)` nothing else happened to the open files. -/
structure Held (w : World) (m0 : Mem) (A0 : Arena) (c0 : Block) (os : List Nat) (path : Bytes) (p : Val) (n : Nat) (m : Mem) (A : Arena) (c : Block) : Prop where
  base : (∃ s, m0 extBlockId = some (extMk os s)) ∧ os.length < 4294967296
  qt : w.Qt m0 A0 c0 m A c
  f0 : Fld c 304 (ptrPack p)
  f1 : Fld c 312 n
  opn : ∃ s, (p = .null ∧ m extBlockId = some (extMk os s)) ∨
    ∃ id f, p = .ptr id 0 ∧ m extBlockId = some (extMk (id :: os) s) ∧ (id :: os).length < 4294967296 ∧ m id = some f ∧ f.length = n ∧
      m0 id = none ∧ id ∉ ids A ∧ ¬ Own w.ap w.cb id ∧ ¬ w.J id ∧ id < 4294967295
  scr : Keeps m0 m
  dat : ∀ id f, p = .ptr id 0 → m id = some f → Served m0 path f
  nul : p = .null → n = 0 → Served m0 path []

theorem Held.next {path : Bytes} {p : Val} {n : Nat} (H : w.Held m0 A0 c0 os path p n m A c) (T : w.To m A c m' A' c' Nil) (hx : m' extBlockId = m extBlockId)
    (h0 : Fld c' 304 (ptrPack p)) (h1 : Fld c' 312 n) : w.Held m0 A0 c0 os path p n m' A' c' := by
  refine ⟨H.base, H.qt.trans T.qt, h0, h1, ?_, H.scr.trans (.same hx), fun x g e hg => ?_, H.nul⟩
  rotate_left
  · obtain ⟨_, ⟨e', _⟩ | ⟨id, f, e', _, _, hm, _, _, hin, hno, _⟩⟩ := H.opn
    · rw [e'] at e; cases e
    · obtain rfl : id = x := by rw [e'] at e; cases e; rfl
      have := T.step.same hno hin (fun _ h => h) hm
      rw [this] at hg; cases hg; exact H.dat _ _ e' hm
  obtain ⟨s, ⟨e, h⟩ | ⟨id, f, e, h, hl, hm, hf, hn, hin, hno, hJ, hlt⟩⟩ := H.opn
  · exact ⟨s, Or.inl ⟨e, hx.trans h⟩⟩
  · refine ⟨s, Or.inr ⟨id, f, e, hx.trans h, hl, T.step.same hno hin (fun _ h => h) hm, hf, hn, fun h => ?_, hno, hJ, hlt⟩⟩
    rcases T.step.fresh id h with h | h
    · exact hin h
    · rw [hm] at h; cases h

theorem err_stepX {args : List Expr} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (ha : ∀ c', c' = splice c 284 (encodeLE 4 1) → w.To m A c (m.upd w.cb c') A c' Nil → ∀ e ∈ args, ∃ v, EvE Gen.prog ⟨lc, m.upd w.cb c', false⟩ e v)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    ∃ c', c' = splice c 284 (encodeLE 4 1) ∧ ExS Gen.prog ⟨lc, m, false⟩ (errJ args) .normal ⟨lc, m.upd w.cb c', false⟩ ∧
      w.To m A c (m.upd w.cb c') A c' Nil ∧ hasErr c' := by
  have hl := S.env.ctxLen
  have hE := CtxTo.setErr S.env.ctxLen
  obtain ⟨E', S'⟩ := S.env.setCtx hE.1 Nil
  have T := S.next E' hE.1 (fun _ => hE.2) S' (fun _ _ _ h => h)
  obtain ⟨vs, hv⟩ := evArgs_ex (ha _ rfl T)
  obtain ⟨v0, e1, e2⟩ := T.st.env.ctxErr.ev (cq := 0) (rr := false) h0 T.st.env.ctx
  exact ⟨_, rfl, ExS.seq (ExS.store (evFieldVar h0 S.env.ctx (by omega)) (EvE.const _) rfl
    (by
      have h := store_int m w.cb 284 c S.env.ctx IntTy.i32 1 (show 284 + 4 ≤ _ by omega)
      simpa [show IntTy.i32.bytes = 4 from rfl] using h))
    (ExS.sink hv rfl (hv.sinkOk hhd e1 e2)), T, hE.2⟩

theorem Held.err {path : Bytes} {p : Val} {n : Nat} {args : List Expr} (H : w.Held m0 A0 c0 os path p n m A c) (h0 : lc 0 = some (.ptr w.cb 0))
    (ha : ∀ m' c', w.Held m0 A0 c0 os path p n m' A c' → ∀ e ∈ args, ∃ v, EvE Gen.prog ⟨lc, m', false⟩ e v)
    (hhd : args.head? = some (.load .ptr (.field (.var 0) 8)) ∧ sinkShape args = true := by exact ⟨rfl, rfl⟩) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (errJ args) .normal ⟨lc, m', false⟩ ∧ w.Held m0 A0 c0 os path p n m' A c' ∧ hasErr c' := by
  have S := H.qt.st
  have hl := S.env.ctxLen
  have hn : ∀ c', c' = splice c 284 (encodeLE 4 1) → w.To m A c (m.upd w.cb c') A c' Nil → w.Held m0 A0 c0 os path p n (m.upd w.cb c') A c' := by
    rintro c' rfl T
    exact H.next T (by simp [Mem.upd, S.env.cbExt]) (fld_scratch H.f0 (by simp; omega) (Or.inr (by simp))) (fld_scratch H.f1 (by simp; omega) (Or.inr (by simp)))
  obtain ⟨c', e, hx, T, he⟩ := err_stepX S h0 (fun c' e T => ha _ _ (hn c' e T)) hhd
  exact ⟨_, c', hx, hn c' e T, he⟩

/-- `tg3__free_external_file(ctx)`: the file is given back, exactly once. -/
theorem Held.free {path : Bytes} {p : Val} {n : Nat} {args : List Expr} (H : w.Held m0 A0 c0 os path p n m A c) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0]) :
    ∃ m' c', ExS Gen.prog ⟨lc, m, false⟩ (.call none 228 args) .normal ⟨lc, m', false⟩ ∧ w.To m0 A0 c0 m' A c' Nil ∧ (hasErr c' ↔ hasErr c) ∧ Fld c' 312 n ∧
      ∀ x, x ≠ w.cb → x ≠ extBlockId → p ≠ .ptr x 0 → m' x = m x := by
  have S := H.qt.st
  have hl := S.env.ctxRoom
  suffices X : Wp (fun o s => o = .normal ∧ ∃ c', w.To m0 A0 c0 s.mem A c' Nil ∧ (hasErr c' ↔ hasErr c) ∧ Fld c' 312 n ∧
      ∀ x, x ≠ w.cb → x ≠ extBlockId → p ≠ .ptr x 0 → s.mem x = m x)
      (frameLocals [0] [.ptr w.cb 0]) m Gen.tg3__free_external_file.body by
    obtain ⟨o, s', hx, rfl, c', h⟩ := X
    exact ⟨s'.mem, c', ExS.call_any (fn := Gen.tg3__free_external_file) ha rfl rfl hx (Or.inl rfl), h⟩
  generalize hl0 : frameLocals [0] [.ptr w.cb 0] = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  unfold Gen.tg3__free_external_file
  have fin : ∀ {m1}, w.St m1 A c → StepW w.ap w.cb m0 m1 A0 A Nil → ExtTo w.freeSet m0 m1 → (∀ x, x ≠ extBlockId → p ≠ .ptr x 0 → m1 x = m x) →
      Wp (fun o s => o = .normal ∧ ∃ c', w.To m0 A0 c0 s.mem A c' Nil ∧ (hasErr c' ↔ hasErr c) ∧ Fld c' 312 n ∧
        ∀ x, x ≠ w.cb → x ≠ extBlockId → p ≠ .ptr x 0 → s.mem x = m x) l0 m1
        (.store .ptr (.field (.var 0) 304) (.const .null)) := fun {m1} S1 h1 h2 h3 => by
    have T := scratch_step S1 (bs := encodeLE 8 0) (d := 304) (by omega) (by simp; omega)
    have hs := CtxTo.scratch (c := c) (bs := encodeLE 8 0) (d := 304) (by omega) (by simp; omega)
    exact ⟨_, _, exs_store_ptr (p := .null) b0 S1.env.ctx (by omega) (EvE.const _), rfl, _,
      (⟨S1, h1, H.qt.ctx⟩ : w.Qt m0 A0 c0 m1 A c).trans T.qt |>.to (h2.trans T.ext), hs.2.1, fld_scratch H.f1 (by simp; omega) (Or.inr (by simp)),
      fun x g1 g2 g3 => by simp only [Mem.upd, if_neg g1]; exact h3 x g2 g3⟩
  obtain ⟨fv, hfv⟩ : ∃ v, Fld w.c0 96 v := fld_any (by have := S.ctx.len; omega)
  have fc := evFieldVar (rr := false) (o := 16) b0 S.env.ctx (by omega)
  have ef : EvE Gen.prog ⟨l0, m, false⟩ (.load .ptr (.field (.field (.field (.var 0) 16) 64) 16)) (ptrUnpack fv) :=
    evLoadPtrRaw (b := w.cb) (o := 96) (EvE.field (r := .ptr w.cb 96) (EvE.field (r := .ptr w.cb 80) fc (by simp only [ptrAddN, S.env.ctx]; rw [if_pos (by omega)]))
      (by simp only [ptrAddN, S.env.ctx]; rw [if_pos (by omega)])) S.env.ctx (hfv.ctxTo S.ctx (by omega))
  have ep := evLoadPtrRaw (ro := false) (evFieldVar (o := 304) b0 S.env.ctx (by omega)) S.env.ctx (by rw [Nat.zero_add]; exact H.f0)
  have t := TE.land (te_ptrRaw ef) fun _ => te_ptrRaw ep
  obtain ⟨⟨s0, hs0⟩, hos⟩ := H.base
  by_cases hc : fv ≠ 0 ∧ ptrPack p ≠ 0
  · obtain ⟨s, ⟨rfl, _⟩ | ⟨id, f, rfl, h, hlx, hm, rfl, hn, hin, hno, hJ, hlt⟩⟩ := H.opn
    · exact absurd rfl hc.2
    obtain ⟨b, o, efb⟩ := ptrUnpack_ne hc.1
    rw [efb] at ef
    have ep' := evLoadFldPtr' (rr := false) (evFieldVar (o := 304) b0 S.env.ctx (by omega)) S.env.ctx (by rw [Nat.zero_add]; exact H.f0) (by omega) (by omega)
    have en := evLoadFld (rr := false) (evFieldVar (o := 312) b0 S.env.ctx (by omega)) S.env.ctx (by rw [Nat.zero_add]; exact H.f1)
    have hx := extStep_free (fb := b) (fo := o) (t := IntTy.u64) h hlx hm (by omega) (fun e => hno (Or.inr (Or.inl e))) (fun e => hno (Or.inr (Or.inr (Or.inr e))))
    obtain ⟨S1, h1⟩ := vanish_step S hn H.qt.step hin hno hJ hlt
    have ex : (m.erase id) extBlockId = m extBlockId := by
      have : extBlockId ≠ id := fun e => hno (Or.inr (Or.inr (Or.inr e.symm)))
      simp [Mem.erase, this]
    have Q := ext_step S1 (o1 := os) (s1 := s) hos fun o1 s1 e l => by
      rw [ex, h] at e; exact ⟨0, by rw [extMk_inj (Option.some.inj e) hlx l]; rfl⟩
    have x := ExS.ext (p := Gen.prog) (s := ⟨l0, m, false⟩) (dst := none) (EvArgs.cons ef (EvArgs.cons ep' (EvArgs.cons en EvArgs.nil))) rfl hx
    exact Goal.seq (t.ite (st' := .skip) (fun _ => x) fun h => absurd hc h) (fin Q.st (h1.trans Q.step S1.env.nodup Q.st.env.own)
      (ExtTo.mk (l := []) hs0 hos (by simp [Mem.upd]) hos (fun _ => rfl) (H.scr.at hs0 hos h hlx)) fun x h1 h2 => by
        have : x ≠ id := fun e => h2 (by rw [e])
        simp [Mem.upd, Mem.erase, h1, this])
  · refine Goal.seq (t.ite (st := .ext _ _ _) (fun h => absurd h hc) fun _ => ExS.skip) (fin S H.qt.step ?_ fun _ _ _ => rfl)
    obtain ⟨s, ⟨rfl, h⟩ | ⟨id, f, rfl, h, hlx, _⟩⟩ := H.opn
    · exact ExtTo.mk (l := []) hs0 hos h hos (fun _ => rfl) (H.scr.at hs0 hos h hos)
    · refine ExtTo.mk (l := [id]) hs0 hos h hlx (fun hf => absurd ?_ hc) (H.scr.at hs0 hos h hlx)
      refine ⟨fun e => hf (e ▸ hfv), by show 1 + id * 4294967296 + 0 ≠ 0; omega⟩

end World
end GlTF.C.Proofs
