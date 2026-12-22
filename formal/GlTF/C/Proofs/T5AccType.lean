/-
  T5: `accessor.type`.
-/
import GlTF.C.Proofs.T5Fixed

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
  {op : Val} {ov : Value}

def litEq (k n : Nat) : Expr :=
  .land (.bin .eq (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 n))))
    (.bin .eq (some IntTy.i32) (.memcmp (.var 0) (.const (.ptr 4096 k)) (.cast IntTy.u64 (.const (.int IntTy.i32 n))))
      (.const (.int IntTy.i32 0)))

theorem cast_u64_i32 {n : Nat} (h : n < 2147483648) :
    evalCast IntTy.u64 (.int IntTy.i32 n) = .ok (.int IntTy.u64 n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.u64, IntTy.i32, IntTy.modulus]; omega

theorem litEq_ev {ro : Bool} {s cs : Bytes} {sb so k n : Nat} (hl : m 4096 = some Gen.literals)
    (h0 : lc 0 = some (.ptr sb so)) (h1 : lc 1 = some (.int IntTy.u64 s.length)) (hs : s.length < 18446744073709551616)
    (ha : At m sb so s) (hn : cs.length = n) (hn' : n < 2147483648) (hk : k + n ≤ Gen.literals.length)
    (hc : (Gen.literals.drop k).take n = cs) :
    EvE Gen.prog ⟨lc, m, ro⟩ (litEq k n) (boolVal (decide (s = cs))) := by
  subst hn
  have hcn : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 cs.length))) (.int IntTy.u64 cs.length) :=
    EvE.cast (EvE.const _) (cast_u64_i32 hn')
  have e1 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h1) hcn (evalBin_eq_u64_lit _ _ hs (by omega))
  by_cases he : s.length = cs.length
  · obtain ⟨blk, g1, g2, g3⟩ := ha
    obtain ⟨v, hv, hvlt⟩ := memcmpAt_result_lt (oa := so) (ob := k) (n := cs.length) g1 hl (by omega) hk
    have hz := memcmpAt_zero_iff g1 hl (by omega) hk hv
    rw [hc, ← he, g3] at hz
    have e2 := EvE.bin (EvE.memcmp (EvE.var (p := Gen.prog) (s := ⟨lc, m, ro⟩) h0) (EvE.const (.ptr 4096 k)) hcn hv)
      (EvE.const (.int IntTy.i32 0)) (evalBin_eq_i32_zero v hvlt)
    have h := EvE.land_true e1 (by simp [he, truthy_boolVal]) e2 (truthy_boolVal _)
    have hb : decide (v = 0) = decide (s = cs) := decide_eq_decide.2 hz
    rw [hb] at h; exact h
  · have : decide (s = cs) = false := by simpa using fun h => he (by rw [h])
    rw [this]
    exact EvE.land_false e1 (by simp [he, truthy_boolVal])

/-- `tg3__accessor_type_from_string` -/
theorem accType_ev {s : Bytes} {sb so : Nat} {a b : Expr} (hl : m 4096 = some Gen.literals)
    (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.ptr sb so)) (hb : EvE Gen.prog ⟨lc, m, false⟩ b (.int IntTy.u64 s.length))
    (hs : s.length < 18446744073709551616) (h : At m sb so s) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 158 [a, b]) (.int IntTy.i32 (GlTF.wrap32 (accessorType s))) := by
  suffices h : ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 s.length], m, true⟩
      Gen.tg3__accessor_type_from_string.body (.ret (some (.int IntTy.i32 (GlTF.wrap32 (accessorType s))))) s' by
    obtain ⟨s', h⟩ := h
    exact EvE.call (fn := Gen.tg3__accessor_type_from_string) (EvArgs.cons ha (EvArgs.cons hb EvArgs.nil)) rfl rfl h
  have key : ∀ {k n : Nat} (cs : Bytes) (r : Expr) (v : Int32) (rest : Stmt) (e : Int32),
      cs.length = n → n < 2147483648 → k + n ≤ Gen.literals.length → (Gen.literals.drop k).take n = cs →
      EvE Gen.prog ⟨frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 s.length], m, true⟩ r (.int IntTy.i32 (GlTF.wrap32 v)) →
      (∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 s.length], m, true⟩ rest
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 e)))) s') →
      ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 s.length], m, true⟩
        (.seq (.ite (litEq k n) (.ret (some r)) .skip) rest)
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 (if s = cs then v else e))))) s' := by
    intro k n cs r v rest e h1 h2 h3 h4 hr ⟨s', hx⟩
    have hc := litEq_ev (ro := true) (lc := frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 s.length]) hl rfl rfl hs h h1 h2 h3 h4
    by_cases he : s = cs
    · rw [if_pos he]
      exact ⟨_, ExS.seq_ret (ExS.ite (bc := true) hc (by simp [he, truthy_boolVal]) (ExS.ret hr))⟩
    · rw [if_neg he]
      exact ⟨_, ExS.seq (ExS.ite (bc := false) hc (by simp [he, truthy_boolVal]) ExS.skip) hx⟩
  unfold accessorType
  refine key (k := 4421) (n := 6) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.bin (EvE.const _) (EvE.const _) rfl) ?_
  refine key (k := 4428) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.const _) ?_
  refine key (k := 4433) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.const _) ?_
  refine key (k := 4438) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.const _) ?_
  refine key (k := 4443) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.bin (EvE.const _) (EvE.const _) rfl) ?_
  refine key (k := 4448) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.bin (EvE.const _) (EvE.const _) rfl) ?_
  refine key (k := 4453) (n := 4) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (EvE.bin (EvE.const _) (EvE.const _) rfl) ?_
  exact ⟨_, ExS.ret (EvE.un (EvE.const _) rfl)⟩

/-- Pointer and 64-bit length of a string value. -/
theorem str_payload64 {j : Nat} {p : Val} {s : Bytes} (S : w.St m A c) (hj : lc j = some p)
    (hp : w.JV p (some (.string s))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.field (.field (.var j) 8) 0) 8))
      (.int IntTy.u64 s.length) := by
  obtain ⟨b, o, ids, rfl, hval, hb, hF⟩ := hp.at S
  cases hval with
  | string hm _ hlen _ h8 h16 hrep _ _ =>
    refine evLoadFld (o := o + 16) (EvE.field (r := .ptr b (o + 8 + 8)) (EvE.field (r := .ptr b (o + 8)) (EvE.field
      (r := .ptr b (o + 8)) (EvE.var hj) ?_) ?_) ?_) hm h16
    · simp only [ptrAddN, hm]; rw [if_pos (by omega)]
    · simp only [ptrAddN, hm, Nat.add_zero]; rw [if_pos (by omega)]
    · simp only [ptrAddN, hm]; rw [if_pos (by omega)]

/-- `tg3__parse_accessor_type` -/
theorem accessorType_ok : w.St m A c → w.Out m A q qo 4 → I32 q qo (-1) m → w.JV op (some ov) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo] →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 160 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 4 I32 ((FromJson.string ov "type" true).map accessorType) := by
  intro S O hd hv ha
  refine Goal.call (fn := Gen.tg3__parse_accessor_type) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.get "type" S (by rfl) hv ?_ fun p hp => ?_
  · key_lit S
  generalize hlc : (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]).upd 3 p = l
  have h0 : l 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
  have h2 : l 2 = some (.ptr q qo) := by rw [← hlc]; rfl
  have h3 : l 3 = some p := by rw [← hlc]; rfl
  have r : w.Run m A c q qo 4 [⟨0, 4, I32 q (qo + 0) (-1)⟩] True m A c :=
    ⟨S.refl _, O, fun f hf => by
      obtain rfl := List.mem_singleton.1 hf
      exact ⟨by simp, O.holds (S.refl Nil) hd (Nat.le_refl _) (by simp)⟩, fun _ => trivial⟩
  have fail : ∀ {m' A' c'}, w.Run m A c q qo 4 [⟨0, 4, I32 q (qo + 0) (-1)⟩] True m' A' c' → hasErr c' →
      ∀ {n : Nat}, Wp (fun o s => (∃ r, o = .ret r) ∧ w.Fin m A c q qo 4 I32
        ((FromJson.string ov "type" true).map accessorType) o s) l m' (.ret (some (.const (.int IntTy.i32 n)))) := by
    intro m' A' c' r he n
    exact Goal.ret (EvE.const _) ⟨⟨_, rfl⟩, Run.fin (s' := ⟨_, _, _⟩) (r.failed (Q' := False) he) (-1) (Or.inr ⟨_, rfl⟩)
      (fun m h => h _ (List.Mem.head _)) fun _ h => h.elim⟩
  have hq : EvE Gen.prog ⟨l, m, false⟩ (.un .lnot IntTy.i32 (.var 3)) (boolVal (!(get? ov (str "type")).isSome)) :=
    EvE.un (EvE.var h3) (by simp only [evalUn, jv_truthy hp]; rfl)
  refine Goal.guard hq (truthy_boolVal _) (fun h => Goal.err r h0 (by sink_ok) fun m A c r he => fail r he) fun h => ?_
  obtain ⟨v, hg⟩ : ∃ v, get? ov (str "type") = some v := by
    cases hg : get? ov (str "type") with
    | none => rw [hg] at h; simp at h
    | some v => exact ⟨v, rfl⟩
  rw [hg] at hp
  have hn : EvE Gen.prog ⟨l, m, false⟩ (.bin .ne (some IntTy.u32)
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 3) 0))) (.cast IntTy.u32 (.const (.int IntTy.i32 4))))
      (boolVal (decide (valTypeCode v ≠ 4))) := by
    obtain ⟨b, o, ids, hpe, hval, _⟩ := hp.at S
    subst hpe
    obtain ⟨blk, hm, hbl, hf⟩ := valAt_type hval
    exact EvE.bin (EvE.cast (evLoadU32Fld (ro := false) (evFieldVar (o := 0) h3 hm (by omega)) hm hf)
      (vfree_cast_u32_self _ hf.2.2)) (EvE.cast (EvE.const (.int IntTy.i32 4)) (vfree_cast_u32_i32 4 (by omega)))
      (evalBin_ne_u32 _ 4 hf.2.2 (by omega))
  refine Goal.guard hn (truthy_boolVal _) (fun h => Goal.err r h0 (by sink_ok) fun m A c r he => fail r he) fun h => ?_
  obtain ⟨s, rfl⟩ : ∃ s, v = .string s := by cases v <;> simp [valTypeCode] at h; exact ⟨_, rfl⟩
  have hsp : FromJson.string ov "type" true = some s := by simp [FromJson.string, memb, field, hg, toString?]
  obtain ⟨⟨sp, e1, e2⟩, -⟩ := str_payload S h3 hp
  rcases e2 with ⟨rfl, rfl⟩ | ⟨sb, so, rfl, e2, -⟩
  · refine Goal.seq (ExS.ite (bc := false) e1 rfl ExS.skip) ?_
    refine Goal.ret (EvE.const _) (Run.fin (s' := ⟨_, _, _⟩) r (-1) (Or.inr ⟨_, rfl⟩)
      (fun m h => h _ (List.Mem.head _)) fun _ _ => by rw [hsp]; rfl)
  · have hsl := (hp.small _ rfl).str
    obtain ⟨m', hx, T, a⟩ := store_i32 S O (EvE.var h2) (accType_ev S.lits e1 (str_payload64 S h3 hp) (by omega) e2)
    refine Goal.seq (ExS.ite (bc := true) e1 rfl hx) ?_
    exact Goal.ret (EvE.const _) ⟨Or.inr ⟨_, rfl⟩, _, _, accessorType s, T, O.holds T a (Nat.le_refl _) (by simp),
      fun _ => by rw [hsp]; rfl⟩

end World
end GlTF.C.Proofs
