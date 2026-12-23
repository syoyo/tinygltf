/-
  The error stack: recording an entry (`tg3__error_reserve`,
  `tg3__error_record`, `tg3__error_record_text`).
-/
import GlTF.C.Proofs.ErrPool

namespace GlTF.C.Proofs.ErrStack
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Proofs
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q d n k v b o : Nat} {lc : Locals} {args : List Expr}

theorem ltU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .lt (some IntTy.u32) x y) (boolVal (a < c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]
theorem geU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ge (some IntTy.u32) x y) (boolVal (a ≥ c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]
theorem gtU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .gt (some IntTy.u32) x y) (boolVal (a > c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]
theorem geU64 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u64 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u64 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .ge (some IntTy.u64) x y) (boolVal (a ≥ c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, boolVal]
theorem eqU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .eq (some IntTy.u32) x y) (boolVal (a = c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, boolVal]
theorem mulU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c))
    (h : a * c < 4294967296) : EvE Gen.prog ⟨lc, m, false⟩ (.bin .mul (some IntTy.u32) x y) (.int IntTy.u32 (a * c)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt h]
theorem addU32 {a c : Nat} {x y : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (hb : EvE Gen.prog ⟨lc, m, false⟩ y (.int IntTy.u32 c)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .add (some IntTy.u32) x y) (.int IntTy.u32 ((a + c) % 4294967296)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus]
theorem castU32 {a : Nat} {x : Expr} (ha : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.u32 a)) (h : a < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 x) (.int IntTy.u32 a) :=
  EvE.cast ha (by simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt h])

/-- `if` on a decided condition. -/
theorem iteD {p : Prop} [Decidable p] {c : Expr} {x y : Stmt} {r : Outcome} {s s' : State} (hc : EvE Gen.prog s c (boolVal (decide p)))
    (ht : p → ExS Gen.prog s x r s') (hf : ¬ p → ExS Gen.prog s y r s') : ExS Gen.prog s (.ite c x y) r s' := by
  refine ExS.ite hc (truthy_boolVal _) ?_
  by_cases h : p
  · rw [if_pos (by simpa using h)]; exact ht h
  · rw [if_neg (by simpa using h)]; exact hf h

/-- Every block the stack owns, and the struct's block, is live. -/
theorem StackAt.live {S : ES} (H : StackAt m q d S) : ∀ x ∈ q :: S.ids, ∃ blk, m x = some blk := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · obtain ⟨b, h, _⟩ := H.hd.room; exact ⟨b, h⟩
  · rcases List.mem_append.1 hx with hx | hx
    · unfold ES.eids at hx; split at hx
      · cases hx
      · rename_i h0; simp at hx; subst hx; obtain ⟨b, h, _⟩ := (H.ent h0).blk; exact ⟨b, h⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have : ∀ l, Chain m l → y ∈ l → ∃ blk, m y.b = some blk := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons z l ih =>
          intro hc h
          rcases List.mem_cons.1 h with rfl | h
          · obtain ⟨b, h, _⟩ := hc.1.blk; exact ⟨b, h⟩
          · exact ih hc.2 h
      exact this _ H.chain hy

/-- Growing the entry array. 0: nothing changed, because the limit is reached
    or the allocator refused. 1: there is room for one more entry. -/
theorem reserve_ok {S : ES} {i : Nat} (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ∃ r m', ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 218 args) .normal ⟨lc.upd i (.int IntTy.i32 r), m', false⟩ ∧
      ((r = 0 ∧ m' = m ∧ S.log.length = S.cap ∧ (67108864 ≤ S.cap ∨ allocStep m ((if S.cap = 0 then 16 else S.cap * 2) * 32) = .ok (none, m))) ∨
       (r = 1 ∧ ∃ e c, StackAt m' q d { S with ent := e, cap := c } ∧ S.log.length < c ∧ Mv q d m S m' { S with ent := e, cap := c })) := by
  let fl := frameLocals [0] [.ptr q d]
  have hroom := H.hd.room
  have hle := H.le
  have hc32 := H.cap32
  have f : ∀ {lc : Locals} {m1 : Mem} (k : Nat), lc 0 = some (.ptr q d) → Room m1 q (d + 32) → k ≤ 32 → EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 0) k) (.ptr q (d + k)) :=
    fun k h g hk => raw_field (EvE.var h) (g.le (by omega))
  have lcnt : ∀ {lc : Locals} {m1 : Mem}, lc 0 = some (.ptr q d) → m1 q = m q → EvE Gen.prog ⟨lc, m1, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.int IntTy.u32 S.log.length) :=
    fun h g => ld_int IntTy.u32 rfl (f 8 h (H.hd.eqm g).room (by omega)) (H.hd.h8.eqm g) (by omega)
  have lcap : ∀ {lc : Locals} {m1 : Mem}, lc 0 = some (.ptr q d) → m1 q = m q → EvE Gen.prog ⟨lc, m1, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 12)) (.int IntTy.u32 S.cap) :=
    fun h g => ld_int IntTy.u32 rfl (f 12 h (H.hd.eqm g).room (by omega)) (H.hd.h12.eqm g) (by omega)
  have c1 := ltU32 (lcnt (lc := fl) rfl rfl) (lcap (lc := fl) rfl rfl)
  by_cases h1 : S.log.length < S.cap
  · exact ⟨1, m, ExS.call_dst (fn := Gen.tg3__error_reserve) ha rfl rfl (ExS.seq_ret (iteD c1 (fun _ => ExS.ret (EvE.const _)) (fun h => absurd h1 h))),
      Or.inr ⟨rfl, S.ent, S.cap, H, h1, Mv.refl⟩⟩
  have y1 : ExS Gen.prog ⟨fl, m, false⟩ _ .normal ⟨fl, m, false⟩ := iteD (x := .ret (some (.const (.int ⟨32, true⟩ 1)))) c1 (fun h => absurd h h1) (fun _ => ExS.skip)
  have c2 := geU32 (lcap (lc := fl) rfl rfl) (EvE.const (.int IntTy.u32 67108864))
  by_cases h2 : S.cap ≥ 67108864
  · exact ⟨0, m, ExS.call_dst (fn := Gen.tg3__error_reserve) ha rfl rfl (ExS.seq y1 (ExS.seq_ret (iteD c2 (fun _ => ExS.ret (EvE.const _)) (fun h => absurd h2 h)))),
      Or.inl ⟨rfl, rfl, by omega, Or.inl h2⟩⟩
  have y2 : ExS Gen.prog ⟨fl, m, false⟩ _ .normal ⟨fl, m, false⟩ := iteD (x := .ret (some (.const (.int ⟨32, true⟩ 0)))) c2 (fun h => absurd h h2) (fun _ => ExS.skip)
  let c := if S.cap = 0 then 16 else S.cap * 2
  have hc : S.log.length < c ∧ c < 134217728 ∧ c ≠ 0 := by simp only [c]; split <;> omega
  let l1 := fl.upd 1 (.int IntTy.u32 c)
  have y3 : ExS Gen.prog ⟨fl, m, false⟩ (.set 1 (.cond (.load (.int ⟨32, false⟩) (.field (.var 0) 12)) (.bin .mul (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 12)) (.const (.int ⟨32, false⟩ 2))) (.const (.int ⟨32, false⟩ 16)))) .normal ⟨l1, m, false⟩ := by
    refine ExS.set (EvE.cond (bc := decide (S.cap ≠ 0)) (lcap rfl rfl) (by by_cases h : S.cap = 0 <;> simp [truthy, h]) ?_)
    by_cases h0 : S.cap = 0
    · simp only [c, h0, if_true, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]; exact EvE.const _
    · simp only [c, h0, if_false, ne_eq, not_false_iff, decide_true, if_true]
      exact mulU32 (lcap rfl rfl) (EvE.const (.int IntTy.u32 2)) (by omega)
  have hsz : EvE Gen.prog ⟨l1, m, false⟩ (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨64, false⟩ 32))) (.int IntTy.u64 (c * 32)) :=
    evMulU64 l1 m false c 32 _ _ (EvE.cast (EvE.var (i := 1) (v := .int IntTy.u32 c) rfl) (evalCast_u64_u32_lt c (by omega))) (EvE.const _) (by omega)
  rcases allocStep_cases H.inv (c * 32) with ⟨hal, _⟩ | ⟨nb, m1, hal, hlt, hnm, hnone, hblk, hk, hI1, _⟩
  · have y4 := exs_alloc_dst (d := 2) hsz hal
    exact ⟨0, m, ExS.call_dst (fn := Gen.tg3__error_reserve) ha rfl rfl (ExS.seq y1 (ExS.seq y2 (ExS.seq y3 (ExS.seq y4 (ExS.seq_ret
        (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) (truthy_boolVal true) (ExS.ret (EvE.const _)))))))),
      Or.inl ⟨rfl, rfl, by omega, Or.inr hal⟩⟩
  have y4 := exs_alloc_dst (d := 2) hsz hal
  let l2 := l1.upd 2 (.ptr nb 0)
  have hnn : ∀ x ∈ q :: S.ids, x ≠ nb := fun x hx e => by obtain ⟨b, h⟩ := H.live x hx; rw [e, hnone] at h; cases h
  have hqn : q ≠ nb := hnn q (by simp)
  have e1 : m1 q = m q := hk q hqn H.qm
  have hh1 : Room m1 nb (0 + c * 32) := ⟨_, hblk, by simp⟩
  have p2 : ∀ m, EvE Gen.prog ⟨l2, m, false⟩ (.var 2) (.ptr nb 0) := fun _ => EvE.var rfl
  -- the copy of the old entries
  obtain ⟨m2, y6, w6, a6⟩ : ∃ m2, ExS Gen.prog ⟨l2, m1, false⟩ (.ite (.bin .gt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.memcpy (.var 2) (.load .ptr (.field (.var 0) 0)) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 8))) (.const (.int ⟨64, false⟩ 32)))) .skip)
      .normal ⟨l2, m2, false⟩ ∧ Wr nb 0 (S.log.length * 32) m1 m2 ∧ At m2 nb 0 (logB S.log) := by
    have hc := gtU32 (lcnt (lc := l2) rfl e1) (EvE.cast (EvE.const (.int IntTy.i32 0)) rfl)
    by_cases h0 : S.log.length > 0
    · have hE := H.ent (by omega)
      have hen : S.cap ≠ 0 := by omega
      have hee : S.ent ∈ S.ids := by simp [ES.ids, ES.eids, hen]
      have hse : EvE Gen.prog ⟨l2, m1, false⟩ (.load .ptr (.field (.var 0) 0)) (.ptr S.ent 0) := by
        have := H.hd.h0; rw [ES.entp, if_neg hen] at this
        exact ld_ptr (f 0 rfl (H.hd.eqm e1).room (by omega)) (this.eqm e1) hE.id32 (by omega)
      have hne := evMulU64 l2 m1 false S.log.length 32 _ _ (EvE.cast (lcnt (lc := l2) rfl e1) (evalCast_u64_u32_lt _ (by omega))) (EvE.const _) (by omega)
      rw [← logB_len] at hne
      obtain ⟨m2, x, w, a⟩ := raw_copy (p2 m1) hse hne (hE.log.eqm (hk _ (hnn _ (by simp [hee])) (fun e => H.im (e ▸ hee)))) (fun e => hnn _ (by simp [hee]) e.symm)
        (hh1.le (by rw [logB_len]; omega))
      rw [logB_len] at w
      exact ⟨m2, iteD hc (fun _ => x) (fun h => absurd h0 h), w, a⟩
    · have hz : S.log = [] := List.length_eq_zero_iff.1 (by omega)
      refine ⟨m1, iteD hc (fun h => absurd h h0) (fun _ => ExS.skip), Wr.refl hblk, ?_⟩
      rw [hz]; exact At.nil' (hh1.le (by omega))
  have k2 : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → m2 x = m x := fun x h g => (w6.other x h).trans (hk x h g)
  have I2 := w6.inv hnm hI1
  have q2 := k2 q hqn H.qm
  -- the old array is released
  obtain ⟨m3, y7, I3, k3, z3⟩ : ∃ m3, ExS Gen.prog ⟨l2, m2, false⟩ (.freeAny (.load .ptr (.field (.var 0) 0))) .normal ⟨l2, m3, false⟩ ∧ AllocInv m3 ∧
      (∀ x, x ∉ S.eids → m3 x = m2 x) ∧ ∀ x ∈ S.eids, m3 x = none := by
    have h0 := H.hd.h0
    by_cases hen : S.cap = 0
    · rw [ES.entp, if_pos hen] at h0
      exact ⟨m2, ExS.freeAny_null (ld_null (f 0 rfl (H.hd.eqm q2).room (by omega)) (h0.eqm q2)) rfl, I2, fun _ _ => rfl, fun x h => by simp [ES.eids, hen] at h⟩
    · have hE := H.ent hen
      have hee : S.ent ∈ S.ids := by simp [ES.ids, ES.eids, hen]
      have hem : S.ent ≠ allocMetaBlockId := fun e => H.im (e ▸ hee)
      obtain ⟨blk, g, _⟩ := hE.blk
      rw [ES.entp, if_neg hen] at h0
      exact ⟨m2.erase S.ent, ExS.freeAny (ld_ptr (f 0 rfl (H.hd.eqm q2).room (by omega)) (h0.eqm q2) hE.id32 (by omega)) rfl hem ((k2 _ (hnn _ (by simp [hee])) hem).trans g),
        vfree_AllocInv_erase I2 hem, fun x h => by simp [ES.eids, hen] at h; simp [Mem.erase, h], fun x h => by simp [ES.eids, hen] at h; simp [Mem.erase, h]⟩
  have hqe : q ∉ S.eids := fun h => H.qn (List.mem_append.2 (Or.inl h))
  have hne : nb ∉ S.eids := fun h => hnn nb (by simp [ES.ids, h]) rfl
  have q3 := (k3 q hqe).trans q2
  have hr3 := (H.hd.eqm q3).room
  obtain ⟨m4, y8, w8, a8⟩ := raw_ptr (vE := .var 2) (x := .ptr nb 0) (hr3.le (by omega)) (f 0 (lc := l2) rfl hr3 (by omega)) (p2 m3)
  have hr4 := w8.has hr3
  obtain ⟨m5, y9, w9, a9⟩ := raw_u32 (v := c) (vE := .var 1) (hr4.le (by omega)) (f 12 (lc := l2) rfl hr4 (by omega)) (EvE.var rfl)
  have o5 : ∀ x, x ≠ q → m5 x = m3 x := fun x h => (w9.other x h).trans (w8.other x h)
  have oq : ∀ {o l}, o + l.length ≤ d ∨ (d + 8 ≤ o ∧ o + l.length ≤ d + 12) ∨ d + 16 ≤ o → At m q o l → At m5 q o l := fun h g =>
    w9.at (w8.at (g.eqm q3) (by omega)) (by omega)
  have emsg : ∀ x ∈ S.msgs, x.b ∈ S.ids ∧ x.b ∉ S.eids := fun x hx => by
    have h : x.b ∈ S.msgs.map Msg.b := List.mem_map_of_mem hx
    refine ⟨List.mem_append.2 (Or.inr h), fun g => ?_⟩
    exact (List.nodup_append.1 (List.nodup_cons.1 H.nd).2).2.2 _ g _ h rfl
  have omsg : ∀ x ∈ S.msgs, m5 x.b = m x.b := fun x hx => by
    obtain ⟨g1, g2⟩ := emsg x hx
    rw [o5 _ (fun e => H.qn (e ▸ g1)), k3 _ g2, k2 _ (hnn _ (by simp [g1])) (fun e => H.im (e ▸ g1))]
  have hidn : ({ S with ent := nb, cap := c } : ES).ids = nb :: S.msgs.map Msg.b := by simp [ES.ids, ES.eids, hc.2.2]
  have hnbm : nb ∉ S.msgs.map Msg.b := fun h => hnn nb (by simp only [ES.ids, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr h)) rfl
  have hin : ∀ x, x ∈ S.ids → x ∉ S.eids → x ∈ S.msgs.map Msg.b := fun x h g => (List.mem_append.1 h).resolve_left g
  refine ⟨1, m5, ExS.call_dst (fn := Gen.tg3__error_reserve) ha rfl rfl (ExS.seq y1 (ExS.seq y2 (ExS.seq y3 (ExS.seq y4 (ExS.seq
      (ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip) (ExS.seq y6 (ExS.seq y7 (ExS.seq y8 (ExS.seq y9 (ExS.ret (EvE.const _)))))))))) ),
    Or.inr ⟨rfl, nb, c, ⟨?_, H.err32, H.errs32, Nat.le_of_lt hc.1, hc.2.1, fun _ => ?_, H.chain.eqm omsg, ?_, H.qm, ?_, w9.inv H.qm (w8.inv H.qm I3)⟩, hc.1, ⟨?_, ?_, ?_, fun o l h => oq (by omega), fun x h => ⟨x, h, rfl, Nat.le_refl _⟩, fun x hx o l _ _ h => h.eqm (omsg x hx)⟩⟩⟩
  · have h := H.hd
    refine ⟨?_, oq (by rw [encodeLE_length]; omega) h.h8, a9, oq (by rw [encodeLE_length]; omega) h.h16, oq (by rw [encodeLE_length]; omega) h.h20, oq (by omega) h.h24⟩
    have : ({ S with ent := nb, cap := c } : ES).entp = .ptr nb 0 := by simp [ES.entp, hc.2.2]
    rw [this]; exact w9.at a8 (by rw [encodeLE_length]; omega)
  · have e := (o5 nb (Ne.symm hqn)).trans (k3 nb hne)
    refine ⟨hlt, ?_, a6.eqm e⟩
    obtain ⟨_, b, b', p1, p2, l, _⟩ := w6
    rw [hblk] at p1; cases p1
    exact ⟨b', e.trans p2, by simpa using l⟩
  · rw [hidn]
    have h := H.nd
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hnbm, (List.nodup_append.1 (List.nodup_cons.1 h).2).2.1⟩⟩
    intro g; rcases List.mem_cons.1 g with g | g
    · exact hqn g
    · exact H.qn (List.mem_append.2 (Or.inr g))
  · rw [hidn]; intro g; rcases List.mem_cons.1 g with g | g
    · exact hnm g.symm
    · exact H.im (List.mem_append.2 (Or.inr g))
  · intro x h1 h2 h3 h4
    rw [hidn] at h4
    rw [o5 x h1, k3 x (fun g => h3 (List.mem_append.2 (Or.inl g))), k2 x (fun g => h4 (by simp [g])) h2]
  · intro x h g
    rw [hidn] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact hnone
    · exact absurd (List.mem_append.2 (Or.inr h)) g
  · intro x h g
    rw [hidn] at g
    have hx : x ∈ S.eids := Classical.byContradiction fun g' => g (List.mem_cons_of_mem _ (hin x h g'))
    rw [o5 x (fun e => H.qn (e ▸ h))]; exact z3 x hx

/-! ### `tg3__error_record` -/

/-- Why an entry was not stored: 67,108,864 entries, or no memory. -/
def Full (m : Mem) (S : ES) : Prop :=
  S.log.length = S.cap ∧ (67108864 ≤ S.cap ∨ ∃ m0, AllocInv m0 ∧ readAllocMeta m0 = readAllocMeta m ∧
    allocStep m0 ((if S.cap = 0 then 16 else S.cap * 2) * 32) = .ok (none, m0))

/-- The stack after recording: the counters always move, the entry is appended
    unless there is no room for it. -/
structure Rec (m : Mem) (S : ES) (x : Ent) (S' : ES) : Prop where
  msgs : S'.msgs = S.msgs
  err : S'.err = if x.sev = 2 then 1 else S.err
  errs : S'.errs = if x.sev = 2 then (S.errs + 1) % 4294967296 else S.errs
  log : S'.log = S.log ++ [x] ∨ (S'.log = S.log ∧ Full m S)

theorem record_ok {S : ES} (x : Ent) (H : StackAt m q d S) (hs : x.sev < 4294967296) (hc : x.code < 4294967296)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d, .int IntTy.u32 x.sev, .int IntTy.u32 x.code, x.msg, x.path, .int IntTy.i64 x.off]) :
    ∃ m' S', ExS Gen.prog ⟨lc, m, false⟩ (.call none 219 args) .normal ⟨lc, m', false⟩ ∧ StackAt m' q d S' ∧ Mv q d m S m' S' ∧ Rec m S x S' := by
  let fl := frameLocals [0, 1, 2, 3, 4, 5] [.ptr q d, .int IntTy.u32 x.sev, .int IntTy.u32 x.code, x.msg, x.path, .int IntTy.i64 x.off]
  have f : ∀ {lc : Locals} {m1 : Mem} (k : Nat), lc 0 = some (.ptr q d) → Room m1 q (d + 32) → k ≤ 32 → EvE Gen.prog ⟨lc, m1, false⟩ (.field (.var 0) k) (.ptr q (d + k)) :=
    fun k h g hk => raw_field (EvE.var h) (g.le (by omega))
  have y0 : ExS Gen.prog ⟨fl, m, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 0)) (.ret none) .skip) .normal ⟨fl, m, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 0) rfl)) (truthy_boolVal false) ExS.skip
  -- the counters
  obtain ⟨m1, S1, y1, H1, M1, hm1, he1, hs1, hl1, hc1, hme⟩ : ∃ m1 S1, ExS Gen.prog ⟨fl, m, false⟩ (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 1)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) (.seq (.store (.int ⟨32, true⟩) (.field (.var 0) 16) (.const (.int ⟨32, true⟩ 1))) (.store (.int ⟨32, false⟩) (.field (.var 0) 20) (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 20))) (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 1))))))) .skip)
      .normal ⟨fl, m1, false⟩ ∧ StackAt m1 q d S1 ∧ Mv q d m S m1 S1 ∧ S1.msgs = S.msgs ∧ S1.err = (if x.sev = 2 then 1 else S.err) ∧
        S1.errs = (if x.sev = 2 then (S.errs + 1) % 4294967296 else S.errs) ∧ S1.log = S.log ∧ S1.cap = S.cap ∧ readAllocMeta m1 = readAllocMeta m := by
    have c := eqU32 (castU32 (EvE.var (p := Gen.prog) (s := ⟨fl, m, false⟩) (i := 1) rfl) hs) (EvE.cast (EvE.const (.int IntTy.i32 2)) rfl)
    by_cases h : x.sev = 2
    · have hr := H.hd.room
      obtain ⟨m1, x1, w1, a1⟩ := raw_i32 (v := 1) (vE := .const (.int ⟨32, true⟩ 1)) (hr.le (by omega)) (f 16 (lc := fl) rfl hr (by omega)) (EvE.const _)
      have hr1 := w1.has hr
      have h20 := w1.at H.hd.h20 (by omega)
      obtain ⟨m2, x2, w2, a2⟩ := raw_u32 (v := (S.errs + 1) % 4294967296) (hr1.le (by omega)) (f 20 (lc := fl) rfl hr1 (by omega))
        (castU32 (addU32 (castU32 (ld_int IntTy.u32 rfl (f 20 (lc := fl) rfl hr1 (by omega)) h20 H.errs32) H.errs32) (castU32 (EvE.const (.int IntTy.u32 1)) (by omega))) (Nat.mod_lt _ (by omega)))
      have W := (w1.mono (d' := d + 16) (n' := 8) (by omega) (by omega)).trans (w2.mono (by omega) (by omega))
      have ow : ∀ y ∈ S.ids, m2 y = m y := fun y hy => W.other y fun e => H.qn (e ▸ hy)
      have h := H.hd
      refine ⟨m2, { S with err := 1, errs := (S.errs + 1) % 4294967296 }, iteD c (fun _ => ExS.seq x1 x2) (fun g => absurd ‹x.sev = 2› g),
        ⟨⟨W.at h.h0 (by rw [encodeLE_length]; omega), W.at h.h8 (by rw [encodeLE_length]; omega), W.at h.h12 (by rw [encodeLE_length]; omega), w2.at a1 (by rw [encodeLE_length]; omega), a2, W.at h.h24 (by omega)⟩,
          by simp, Nat.mod_lt _ (by omega), H.le, H.cap32, fun hn => ?_, H.chain.eqm fun y hy => ow _ (List.mem_append.2 (Or.inr (List.mem_map_of_mem hy))), H.nd, H.qm, H.im, W.inv H.qm H.inv⟩,
        ⟨fun y h1 _ _ _ => W.other y h1, fun y h1 h2 => absurd h1 h2, fun y h1 h2 => absurd h1 h2, fun o l h1 h2 => W.at h2 (by omega), fun y hy => ⟨y, hy, rfl, Nat.le_refl _⟩,
          fun y hy o l _ _ h2 => h2.eqm (ow _ (List.mem_append.2 (Or.inr (List.mem_map_of_mem hy))))⟩,
        rfl, by simp [‹x.sev = 2›], by simp [‹x.sev = 2›], rfl, rfl, meta_of_eq (W.other _ (Ne.symm H.qm))⟩
      obtain ⟨p1, ⟨blk, p2, p3⟩, p4⟩ := H.ent hn
      have e := ow S.ent (by have hn : S.cap ≠ 0 := hn; simp [ES.ids, ES.eids, hn])
      exact ⟨p1, ⟨blk, e.trans p2, p3⟩, p4.eqm e⟩
    · exact ⟨m, S, iteD c (fun g => absurd g h) (fun _ => ExS.skip), H, Mv.refl, rfl, by simp [h], by simp [h], rfl, rfl, rfl⟩
  obtain ⟨r, m2, y2, hr⟩ := reserve_ok (i := 7) (lc := fl) (args := [.var 0]) H1 (EvArgs.cons (EvE.var rfl) EvArgs.nil)
  let l7 := fl.upd 7 (.int IntTy.i32 r)
  rcases hr with ⟨rfl, rfl, hfull, hw⟩ | ⟨rfl, e, c, H2, hlt, M2⟩
  · refine ⟨m2, S1, ExS.call (fn := Gen.tg3__error_record) ha rfl rfl (ExS.seq y0 (ExS.seq y1 (ExS.seq y2 (ExS.seq_ret
      (ExS.ite (bc := true) (vc := boolVal true) (EvE.un (EvE.var (i := 7) (v := .int IntTy.i32 0) rfl) rfl) (truthy_boolVal true) ExS.ret_none))))) (Or.inr rfl), H1, M1, ⟨hm1, he1, hs1, Or.inr ⟨hl1, ?_⟩⟩⟩
    rw [hl1, hc1] at hfull
    rw [hc1] at hw
    exact ⟨hfull, hw.imp id fun g => ⟨m2, H1.inv, hme, g⟩⟩
  -- the new entry
  have hcn : c ≠ 0 := by omega
  have hE := H2.ent hcn
  have hc32 := H2.cap32
  dsimp only at hc32
  let N := S1.log.length
  have hr2 := H2.hd.room
  have ent0 : ∀ {lc : Locals} {m3 : Mem}, lc 0 = some (.ptr q d) → m3 q = m2 q → EvE Gen.prog ⟨lc, m3, false⟩ (.load .ptr (.field (.var 0) 0)) (.ptr e 0) := fun h g => by
    have h0 := H2.hd.h0
    rw [show ({ S1 with ent := e, cap := c } : ES).entp = .ptr e 0 by simp [ES.entp, hcn]] at h0
    exact ld_ptr (f 0 h (H2.hd.eqm g).room (by omega)) (h0.eqm g) hE.id32 (by omega)
  have cnt0 : ∀ {lc : Locals} {m3 : Mem}, lc 0 = some (.ptr q d) → m3 q = m2 q → EvE Gen.prog ⟨lc, m3, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.int IntTy.u32 N) :=
    fun h g => ld_int IntTy.u32 rfl (f 8 h (H2.hd.eqm g).room (by omega)) (H2.hd.h8.eqm g) (show S1.log.length < _ by omega)
  have he : Room m2 e (N * 32 + 32) := by obtain ⟨b, g1, g2⟩ := hE.blk; exact ⟨b, g1, by dsimp only at g2; simp only [N]; omega⟩
  let l6 := l7.upd 6 (.ptr e (0 + N * 32))
  have z1 := raw_index (el := 32) (ent0 (lc := l7) rfl rfl) (cnt0 (lc := l7) rfl rfl) rfl (he.le (by omega))
  have p6 : ∀ m, EvE Gen.prog ⟨l6, m, false⟩ (.var 6) (.ptr e (0 + N * 32)) := fun _ => EvE.var rfl
  obtain ⟨m3, x3, w3, a3⟩ := raw_u32 (d := 0 + N * 32 + 0) (vE := .var 1) (he.le (by omega)) (raw_field (p6 m2) (he.le (by omega))) (EvE.var rfl)
  have he3 := w3.has he
  obtain ⟨m4, x4, w4, a4⟩ := raw_u32 (d := 0 + N * 32 + 4) (vE := .var 2) (he3.le (by omega)) (raw_field (p6 m3) (he3.le (by omega))) (EvE.var rfl)
  have he4 := w4.has he3
  obtain ⟨m5, x5, w5, a5⟩ := raw_ptr (d := 0 + N * 32 + 8) (vE := .var 3) (he4.le (by omega)) (raw_field (p6 m4) (he4.le (by omega))) (EvE.var rfl)
  have he5 := w5.has he4
  obtain ⟨m6, x6, w6, a6⟩ := raw_ptr (d := 0 + N * 32 + 16) (vE := .var 4) (he5.le (by omega)) (raw_field (p6 m5) (he5.le (by omega))) (EvE.var rfl)
  have he6 := w6.has he5
  obtain ⟨m7, x7, w7, a7⟩ := raw_store (k := 8) (v := x.off) (x := .int IntTy.i64 x.off) (ty := .int IntTy.i64) (d := 0 + N * 32 + 24) (vE := .var 5) (he6.le (by omega)) (raw_field (p6 m6) (he6.le (by omega))) (EvE.var rfl)
    (fun blk h1 h2 => store_int m6 e _ blk h1 IntTy.i64 x.off h2)
  have W : Wr e (N * 32) 32 m2 m7 := ((((w3.mono (by omega) (by omega)).trans (w4.mono (by omega) (by omega))).trans (w5.mono (by omega) (by omega))).trans (w6.mono (by omega) (by omega))).trans (w7.mono (by omega) (by omega))
  have hei : e ∈ ({ S1 with ent := e, cap := c } : ES).ids := by simp [ES.ids, ES.eids, hcn]
  have hqe : q ≠ e := fun h => H2.qn (h ▸ hei)
  have hem : e ≠ allocMetaBlockId := fun h => H2.im (h ▸ hei)
  have hnew : At m7 e (N * 32) x.enc := by
    have g : ∀ {a}, 0 + N * 32 + a = N * 32 + a := by omega
    have b3 := w7.at (w6.at (w5.at (w4.at a3 (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)
    have b4 := w7.at (w6.at (w5.at a4 (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)
    have b5 := w7.at (w6.at a5 (by rw [encodeLE_length]; omega)) (by rw [encodeLE_length]; omega)
    have b6 := w7.at a6 (by rw [encodeLE_length]; omega)
    rw [g] at b3 b4 b5 b6 a7
    rw [Nat.add_zero] at b3
    refine At.app b3 (At.app (by rw [encodeLE_length]; exact b4) (At.app ?_ (At.app ?_ ?_)))
    · rw [encodeLE_length, encodeLE_length]; exact b5
    · rw [encodeLE_length, encodeLE_length, encodeLE_length]; exact b6
    · rw [encodeLE_length, encodeLE_length, encodeLE_length, encodeLE_length]; exact a7
  have q7 : m7 q = m2 q := W.other q hqe
  have hr7 := (H2.hd.eqm q7).room
  obtain ⟨m8, x8, w8, a8⟩ := raw_u32 (v := N + 1) (hr7.le (by omega)) (f 8 (lc := l6) rfl hr7 (by omega))
    (by have := castU32 (addU32 (castU32 (cnt0 (lc := l6) rfl q7) (show N < _ by simp only [N]; omega)) (castU32 (EvE.const (.int IntTy.u32 1)) (by omega))) (Nat.mod_lt _ (by omega))
        rwa [Nat.mod_eq_of_lt (show N + 1 < 4294967296 by simp only [N]; omega)] at this)
  have e8 : m8 e = m7 e := w8.other e (Ne.symm hqe)
  let S' : ES := ⟨e, c, S1.log ++ [x], S1.err, S1.errs, S1.msgs⟩
  have hids : S'.ids = ({ S1 with ent := e, cap := c } : ES).ids := rfl
  have omsg : ∀ y ∈ S1.msgs, m8 y.b = m2 y.b := fun y hy => by
    have h : y.b ∈ S1.msgs.map Msg.b := List.mem_map_of_mem hy
    have g : y.b ∈ ({ S1 with ent := e, cap := c } : ES).ids := List.mem_append.2 (Or.inr h)
    have hn : y.b ≠ e := fun h' => (List.nodup_append.1 (List.nodup_cons.1 H2.nd).2).2.2 e (by simp [ES.eids, hcn]) _ h h'.symm
    rw [w8.other _ (fun h' => H2.qn (h' ▸ g)), W.other _ hn]
  have H3 : StackAt m8 q d S' := by
    have h := H2.hd
    refine ⟨⟨w8.at (h.h0.eqm q7) (by rw [encodeLE_length]; omega), by rw [show S'.log.length = N + 1 by simp [S', N]]; exact a8, w8.at (h.h12.eqm q7) (by omega), w8.at (h.h16.eqm q7) (by omega), w8.at (h.h20.eqm q7) (by omega), w8.at (h.h24.eqm q7) (by omega)⟩,
      H1.err32, H1.errs32, by simp [S']; omega, hc32, fun _ => ⟨hE.id32, ?_, ?_⟩, H2.chain.eqm omsg, H2.nd, H2.qm, H2.im, w8.inv H2.qm (W.inv hem H2.inv)⟩
    · obtain ⟨blk, g1, g2⟩ := hE.blk
      obtain ⟨_, b, b', p1, p2, l, _⟩ := W
      have g1 : m2 e = some blk := g1
      rw [g1] at p1; cases p1
      exact ⟨b', e8.trans p2, l.trans g2⟩
    · have hl : logB (S1.log ++ [x]) = logB S1.log ++ x.enc := by simp [logB]
      show At m8 e 0 (logB (S1.log ++ [x]))
      rw [hl]
      refine (At.app (W.at hE.log (by rw [logB_len]; simp only [N]; omega)) ?_).eqm e8
      rw [logB_len, Nat.zero_add]; exact hnew
  have M3 : Mv q d m2 { S1 with ent := e, cap := c } m8 S' :=
    ⟨fun y h1 _ h3 _ => (w8.other y h1).trans (W.other y fun h' => h3 (h' ▸ hei)), fun y h1 h2 => absurd h1 h2, fun y h1 h2 => absurd h1 h2,
     fun o l h1 h2 => w8.at (h2.eqm q7) (by omega), fun y hy => ⟨y, hy, rfl, Nat.le_refl _⟩, fun y hy o l _ _ h2 => h2.eqm (omsg y hy)⟩
  have M12 := M1.trans M2 H1.qn H2.qn H1.im H2.im H.qn H.im
  refine ⟨m8, S', ExS.call (fn := Gen.tg3__error_record) ha rfl rfl (ExS.seq y0 (ExS.seq y1 (ExS.seq y2 (ExS.seq
      (ExS.ite (bc := false) (vc := boolVal false) (EvE.un (EvE.var (i := 7) (v := .int IntTy.i32 1) rfl) rfl) (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set z1) (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq x6 (ExS.seq x7 x8)))))))))) (Or.inl rfl), H3,
    M12.trans M3 H2.qn H3.qn H2.im H3.im H.qn H.im, ⟨hm1, he1, hs1, Or.inl (by show S1.log ++ [x] = _; rw [hl1])⟩⟩

/-- No error stack: nothing happens. -/
theorem record_null {vs : List Val} (hl : vs.length = 5) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args (.null :: vs)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 219 args) .normal ⟨lc, m, false⟩ :=
  ExS.call (fn := Gen.tg3__error_record) ha rfl (by simp [hl, Gen.tg3__error_record])
    (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 0) (by rfl))) (truthy_boolVal true) ExS.ret_none)) (Or.inr rfl)

end GlTF.C.Proofs.ErrStack
