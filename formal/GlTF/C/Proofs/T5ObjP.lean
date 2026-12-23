/-
  T5: vertex attributes, morph targets and primitives.
-/
import GlTF.C.Proofs.T5Items
import GlTF.C.Proofs.T5Objects
import GlTF.C.Proofs.T5ObjA

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo N : Nat} {lc : Locals}

/-- A name with an `int32_t` value (`tg3_str_int_pair`). -/
def PairC (q qo : Nat) (x : Bytes × Int32) (m : Mem) : Prop :=
  StrC q (qo + 0) x.1 m ∧ I32 q (qo + 16) x.2 m

theorem object_size_ev {e : Expr} {op : Val} {es : List (Bytes × Value)} (S : w.St m A c)
    (h : EvE Gen.prog ⟨lc, m, false⟩ e op) (hv : w.JV op (some (.object es))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.call 143 [e]) (.int IntTy.u64 es.length) := by
  obtain ⟨l', hx⟩ := object_size_exs (ro := true) (hv.at S).at
  exact EvE.call (fn := Gen.tg3json_object_size) (EvArgs.cons h EvArgs.nil) rfl rfl hx

theorem jv_olen {op : Val} {es : List (Bytes × Value)} (h : w.JV op (some (.object es))) :
    es.length < 18446744073709551616 := by
  obtain ⟨b, o, ids, _, h, _⟩ := h.val
  obtain ⟨blk, _, _, h16, _⟩ := valAt_object h
  exact h16.2.2

/-- Entry `i` of a JSON object: key and value, readable in every later state. -/
theorem attrEntry {op : Val} {es : List (Bytes × Value)} (hv : w.JV op (some (.object es))) {i : Nat}
    (hi : i < es.length) :
    ∃ ab kp vp, w.JV vp (some es[i].2) ∧
      ((kp = .null ∧ es[i].1 = []) ∨ ∃ sb so, kp = .ptr sb so ∧ w.J sb ∧ ∀ {m A c}, w.St m A c → At m sb so es[i].1) ∧
      ∀ {m A c lc}, w.St m A c →
        (∀ {ae ie}, EvE Gen.prog ⟨lc, m, false⟩ ae op → EvE Gen.prog ⟨lc, m, false⟩ ie (.int IntTy.u64 i) →
          EvE Gen.prog ⟨lc, m, false⟩ (.call 144 [ae, ie]) (.ptr ab (24 * i))) ∧
        ∀ {j}, lc j = some (.ptr ab (24 * i)) →
          EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var j) 0)) kp ∧
          EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.field (.var j) 8)) (.int IntTy.u64 es[i].1.length) ∧
          EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var j) 16)) vp := by
  obtain ⟨b, o, ids, rfl, h, hb, hF⟩ := hv.val
  obtain ⟨blk, hm, hlen, h16, hne⟩ := valAt_object h
  obtain ⟨ab, ablk, ids', hab, ha, h8, hl, hin, hsub⟩ := hne (by intro e; rw [e] at hi; simp at hi)
  have hg : es[i]? = some (es[i].1, es[i].2) := List.getElem?_eq_getElem hi
  obtain ⟨hq, hk8, _, vp, vids, hvp, hv16, hval, hvin, hvsub⟩ := objListAt_get ha hl hg
  have hk := objListAt_key ha hl hg
  simp only [Nat.zero_add] at hq hk8 hv16 hk
  have hse := (hv.small _ rfl).entry hg
  have hfe : TreeFits es[i].2 := by
    cases hv.fits _ rfl with | object h => exact h _ (List.getElem_mem hi)
  have hJ : ∀ x, x ∈ ids → w.J x := hF
  have hab' : w.J ab := hJ _ hin
  have key : ∃ kp, ((kp = .null ∧ es[i].1 = []) ∨ ∃ sb so, kp = .ptr sb so ∧ w.J sb ∧ ∀ {m A c}, w.St m A c → At m sb so es[i].1) ∧
      ∀ {m A c lc}, w.St m A c → ∀ {j}, lc j = some (.ptr ab (24 * i)) →
        EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var j) 0)) kp := by
    rcases hk with ⟨h1, h2⟩ | ⟨kb, kblk, h1, h2, h3, h4, h5, h6⟩
    · exact ⟨.null, Or.inl ⟨rfl, h1⟩, fun S j hj => by
        have hma := (S.ro ab hab').1.trans ha
        simpa [optPtr] using evLoadFldPtr (x := none) (evFieldVar (o := 0) hj hma (by omega)) hma h2 (by simp)⟩
    · have hJk := hJ _ (hsub _ h6)
      refine ⟨.ptr kb 0, Or.inr ⟨kb, 0, rfl, hJk, fun S => ⟨kblk, (S.ro kb hJk).1.trans h2, by omega, ?_⟩⟩, fun S j hj => by
        have hma := (S.ro ab hab').1.trans ha
        exact vfree_evLoadPtrAt (evFieldVar (o := 0) hj hma (by omega)) hma h5 h1⟩
      have := congrArg (List.take es[i].1.length) h4
      rw [List.take_take, Nat.min_eq_left (by omega)] at this
      simpa using this
  obtain ⟨kp, hk1, hk2⟩ := key
  refine ⟨ab, kp, .ptr vp 0, ⟨⟨vp, 0, vids, rfl, hval, hJ _ (hsub _ hvin), fun x hx => hJ _ (hsub _ (hvsub x hx))⟩,
    fun v h => by cases h; exact hfe, fun v h => by cases h; exact hse.2⟩, hk1, fun S => ⟨fun h1 h2 => ?_, fun hj => ⟨hk2 S hj, ?_, ?_⟩⟩⟩
  · rename_i m A c lc ae ie
    have hm' := (S.ro b hb).1.trans hm
    have hma := (S.ro ab hab').1.trans ha
    have h' : ValAt m b o (.object es) ids := h.congr (S.ro b hb).1 (fun x hx => (S.ro x (hF x hx)).1)
    obtain ⟨ab2, ablk2, ids2, e1, e2, _⟩ := object_at_ev h1 h2 h' hi
    -- the entries block is determined by the pointer stored in the node
    have e : ab2 = ab := by
      obtain ⟨blk', hm1, _, _, hne'⟩ := valAt_object h'
      rw [hm'] at hm1; cases hm1
      have h0 : (frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i]) 0 = some (.ptr b o) := rfl
      have hg0 := guard_ev (ro := true) (ov := some (.object es)) h0 ⟨b, o, ids, rfl, h'⟩ 6 (by omega)
      have hge : EvE Gen.prog ⟨frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i], m, true⟩
          (.bin .ge (some IntTy.u64) (.var 1) vfCountE) (boolVal (decide (i ≥ es.length))) := by
        refine EvE.bin (EvE.var rfl) (vfree_evCount h0 hm' hlen h16) ?_
        simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.toInt]
      have hc := ev_lor hg0 (fun _ => hge)
      have e3 := EvE.call (f := 144) (fn := Gen.tg3json_object_at) (s' := ⟨frameLocals [0, 1] [.ptr b o, .int IntTy.u64 i], m, true⟩)
        (v := .ptr ab (24 * i)) (EvArgs.cons h1 (EvArgs.cons h2 EvArgs.nil)) rfl rfl
        (ExS.seq (ExS.ite (bc := false) hc (by simp [valTypeCode, hi, truthy_boolVal]) ExS.skip) (ExS.ret (by
          refine EvE.index (vfree_evItems h0 hm' hlen h8 hab) (EvE.var rfl) ?_
          simp [IntTy.u64, ptrAddN, hma, show i * 24 ≤ ablk.length by omega, Nat.mul_comm])))
      have := EvE.det e1 e3
      cases this; rfl
    rw [e] at e1; exact e1
  · rename_i m A c lc j
    have hma := (S.ro ab hab').1.trans ha
    exact evLoadFld (evFieldVar hj hma (by omega)) hma hk8
  · rename_i m A c lc j
    have hma := (S.ro ab hab').1.trans ha
    exact vfree_evLoadPtrAt (evFieldVar hj hma (by omega)) hma hv16 hvp

/-! ### Attributes -/

theorem mapM_get {α β : Type} {el : β → Option α} : ∀ {vs : List β} {items : List α},
    items.length = vs.length → (∀ i, i < vs.length → vs[i]?.bind el = items[i]?) → vs.mapM el = some items
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, x :: items, h, hg => by
    have h0 : el v = some x := by simpa using hg 0 (by simp)
    have ht := mapM_get (vs := vs) (items := items) (el := el) (by simpa using h)
      fun i hi => by simpa using hg (i + 1) (by simpa using hi)
    simp [List.mapM_cons, h0, ht]

def attrBody : Stmt := .seq (.set 7 (.call 144 [(.var 1), (.var 4)])) (.seq (.call none 134 [(.var 0), (.load .ptr (.field (.var 7) 0)), (.cast IntTy.u32 (.load (.int IntTy.u64) (.field (.var 7) 8))), (.field (.index (.var 5) (.var 4) 24) 0)]) (.seq (.call (some 6) 117 [(.load .ptr (.field (.var 7) 16)), (.field (.index (.var 5) (.var 4) 24) 16)]) (.ite (.un .lnot IntTy.i32 (.var 6)) (.seq (.ite (.var 2) (.seq (.store (.int IntTy.i32) (.field (.var 0) 284) (.const (.int IntTy.i32 1))) (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.const (.ptr 4096 5275)), (.const (.ptr 4096 5316)), (.cond (.load .ptr (.field (.var 7) 0)) (.load .ptr (.field (.var 7) 0)) (.const (.ptr 4096 5375)))])) (.seq (.store (.int IntTy.i32) (.field (.var 0) 284) (.const (.int IntTy.i32 1))) (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.const (.ptr 4096 5294)), (.const (.ptr 4096 5376)), (.cond (.load .ptr (.field (.var 7) 0)) (.load .ptr (.field (.var 7) 0)) (.const (.ptr 4096 5375)))]))) (.store (.int IntTy.i32) (.field (.index (.var 5) (.var 4) 24) 16) (.const (.int IntTy.i32 0)))) .skip)))

structure TLoc (w : World) (op t : Val) (n b o i : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h1 : lc 1 = some op
  h2 : lc 2 = some t
  h3 : lc 3 = some (.int IntTy.u64 n)
  h4 : lc 4 = some (.int IntTy.u64 i)
  h5 : lc 5 = some (.ptr b o)

theorem TLoc.upd {op t v : Val} {n b o i j : Nat} (h : w.TLoc op t n b o i lc) (hj : 5 < j) :
    w.TLoc op t n b o i (lc.upd j v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp only [Locals.upd] <;> rw [if_neg (by omega)] <;> assumption

def attr1 (e : Bytes × Value) : Option (Bytes × Int32) := (toInt32? e.2).map fun n => (e.1, Int32.ofInt n)

theorem attr_step {op : Val} {tgt : Bool} {es : List (Bytes × Value)} {n b o i : Nat} (hv : w.JV op (some (.object es)))
    (hi : i < es.length) (hn : n < 18446744073709551616) (hin : i < n) (h : w.TLoc op (boolVal tgt) n b o i lc)
    (S : w.St m A c) (O : w.Out m A b (o + i * 24) 24) :
    ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ attrBody out ⟨lc', m', false⟩ ∧ out = .normal ∧
      w.TLoc op (boolVal tgt) n b o i lc' ∧ w.Res m A c m' b (o + i * 24) 24 PairC (attr1 es[i]) := by
  obtain ⟨ab, kp, vp, hvp, hkp, hev⟩ := attrEntry hv hi
  have hks := ((hv.small _ rfl).entry (List.getElem?_eq_getElem hi)).1
  have x1 := ExS.set (i := 7) ((hev S).1 (EvE.var h.h1) (EvE.var h.h4))
  have h' := h.upd (j := 7) (v := .ptr ab (24 * i)) (by omega)
  have r0 : w.Run m A c b (o + i * 24) 24 [] True m A c := ⟨S.refl _, O, by simp, fun _ => trivial⟩
  obtain ⟨e1, e2, _⟩ := (hev (lc := lc.upd 7 (.ptr ab (24 * i))) S).2 (j := 7) rfl
  obtain ⟨m1, x2, hr⟩ := ctx_str_call (qo := o + i * 24 + 0) (lc := lc.upd 7 (.ptr ab (24 * i))) S (O.sub (by omega) (by omega)) hks
    (EvArgs.cons (EvE.var (i := 0) h'.h0) (EvArgs.cons e1 (EvArgs.cons (EvE.cast e2 (cast_u32_u64 hks))
      (EvArgs.cons (O.ev_field (ev_index O h'.h5 h'.h4) (Nat.zero_le _)) EvArgs.nil))))
    (hkp.imp id fun ⟨sb, so, h1, h2, h3⟩ => ⟨sb, so, h1, h3 S, h2⟩)
  obtain ⟨A1, c1, s, r1⟩ := r0.res (by omega) hr
  obtain ⟨_, _, e3⟩ := (hev (lc := lc.upd 7 (.ptr ab (24 * i))) r1.T.st).2 (j := 7) rfl
  have O1 := r1.out.sub (qo' := o + i * 24 + 16) (n' := 4) (by omega) (by omega)
  obtain ⟨qb, hO⟩ := O1.ex
  have ef : ∀ {l : Locals}, w.TLoc op (boolVal tgt) n b o i l → ∀ {m A c}, w.St m A c → w.Out m A b (o + i * 24) 24 →
      EvE Gen.prog ⟨l, m, false⟩ (.field (.index (.var 5) (.var 4) 24) 16) (.ptr b (o + i * 24 + 16)) :=
    fun hl _ _ _ _ O => O.ev_field (ev_index O hl.h5 hl.h4) (by omega)
  obtain ⟨r, s', hx, hn⟩ := number_to_int32_exs (hvp.at r1.T.st).at
    (fun u hu => by cases hu; exact (hvp.fits _ rfl).numFits) hO.mem hO.len
  have x3 := ExS.call_dst (p := Gen.prog) (d := 6) (f := 117) (fn := Gen.tg3__json_number_to_int32)
    (EvArgs.cons e3 (EvArgs.cons (ef h' r1.T.st r1.out) EvArgs.nil)) rfl rfl hx
  have h'' : w.TLoc op (boolVal tgt) n b o i ((lc.upd 7 (.ptr ab (24 * i))).upd 6 r) := h'.upd (by omega)
  have fin : ∀ {m2 A2 c2 F Q} (x : Int32), w.Run m A c b (o + i * 24) 24 F Q m2 A2 c2 →
      ⟨0, 16, StrC b (o + i * 24 + 0) s⟩ ∈ F → ⟨16, 4, I32 b (o + i * 24 + 16) x⟩ ∈ F →
      (¬ hasErr c2 → Q → attr1 es[i] = some (s, x)) → w.Res m A c m2 b (o + i * 24) 24 PairC (attr1 es[i]) :=
    fun {m2 A2 c2 F Q} x r h1 h2 h3 => (Run.fin (s' := ⟨lc, m2, false⟩) r (s, x) (Or.inl rfl)
      (fun m h => ⟨h _ h1, h _ h2⟩) h3).2
  simp only [Option.bind_some] at hn
  cases ht : toInt32? es[i].2 with
  | none =>
    rw [ht] at hn
    obtain ⟨rfl, hm⟩ := hn
    rw [hm] at x3
    have hn := ev_lnot (EvE.var (p := Gen.prog) (i := 6) (v := boolVal false)
      (s := ⟨(lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal false), m1, false⟩) rfl)
    have hsink : ∀ (p1 p2 : Nat), ∀ m' c', w.St m' A1 c' → ∀ e ∈ [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.const (.ptr 4096 p1)), (.const (.ptr 4096 p2)), (Expr.cond (.load .ptr (.field (.var 7) 0)) (.load .ptr (.field (.var 7) 0)) (.const (.ptr 4096 5375)))],
        ∃ v, EvE Gen.prog ⟨(lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal false), m', false⟩ e v := by
      intro p1 p2 m' c' S'
      have h0 := h''.h0
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨ctxp S' h0 (by omega), ctxp S' h0 (by omega), ⟨_, EvE.cast (EvE.const _) rfl⟩, ⟨_, EvE.cast (EvE.const _) rfl⟩,
        ⟨_, EvE.const _⟩, ⟨_, EvE.const _⟩, ?_⟩
      have ek := ((hev (lc := (lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal false)) S').2 (j := 7) rfl).1
      rcases hkp with ⟨rfl, _⟩ | ⟨sb, so, rfl, _⟩
      · exact ⟨_, EvE.cond (bc := false) ek rfl (EvE.const _)⟩
      · exact ⟨_, EvE.cond (bc := true) ek rfl ek⟩
    have : ∃ m2 c2, ExS Gen.prog ⟨(lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal false), m1, false⟩
        (.ite (.var 2) (errJ [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.const (.ptr 4096 5275)), (.const (.ptr 4096 5316)), (Expr.cond (.load .ptr (.field (.var 7) 0)) (.load .ptr (.field (.var 7) 0)) (.const (.ptr 4096 5375)))])
          (errJ [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)), (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 11))), (.const (.ptr 4096 5294)), (.const (.ptr 4096 5376)), (Expr.cond (.load .ptr (.field (.var 7) 0)) (.load .ptr (.field (.var 7) 0)) (.const (.ptr 4096 5375)))])) .normal
        ⟨(lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal false), m2, false⟩ ∧ w.To m1 A1 c1 m2 A1 c2 Nil ∧ hasErr c2 := by
      cases tgt with
      | true =>
        obtain ⟨m2, c2, x, T, he⟩ := err_step r1.T.st h''.h0 (hsink 5275 5316)
        exact ⟨m2, c2, ExS.ite (bc := true) (EvE.var h''.h2) rfl x, T, he⟩
      | false =>
        obtain ⟨m2, c2, x, T, he⟩ := err_step r1.T.st h''.h0 (hsink 5294 5376)
        exact ⟨m2, c2, ExS.ite (bc := false) (EvE.var h''.h2) rfl x, T, he⟩
    obtain ⟨m2, c2, x4, T, he⟩ := this
    have r2 := r1.nil T
    obtain ⟨m3, x5, T3, a3⟩ := store_i32 (vE := .const (.int IntTy.i32 0)) r2.T.st (r2.out.sub (qo' := o + i * 24 + 16) (n' := 4) (by omega) (by omega))
      (ef h'' r2.T.st r2.out) (EvE.const _)
    have r3 := r2.put (P := I32 b (o + i * 24 + 16) 0) (by omega) T3
      ((r2.out.sub (qo' := o + i * 24 + 16) (n' := 4) (by omega) (by omega)).holds T3 a3 (Nat.le_refl _) (by simp))
    norm_run r3
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.ite (bc := true) hn rfl (ExS.seq x4 x5)))), rfl, h'',
      fin 0 r3 (by fd_mem) (by fd_mem) fun h => absurd he h⟩
  | some z =>
    rw [ht] at hn
    obtain ⟨rfl, hm⟩ := hn
    rw [hm] at x3
    obtain ⟨blk, e, _, T, a⟩ := r1.T.st.write (bs := encodeLE 4 (IntTy.i32.wrap z)) O1 (Nat.le_refl _) (by simp)
      (enc_ne (by omega))
    rw [hO.mem] at e; cases e
    rw [encodeLE_length] at T
    have hn := ev_lnot (EvE.var (p := Gen.prog) (i := 6) (v := boolVal true)
      (s := ⟨(lc.upd 7 (.ptr ab (24 * i))).upd 6 (boolVal true), m1.upd b (splice qb (o + i * 24 + 16) (encodeLE 4 (IntTy.i32.wrap z))), false⟩) rfl)
    have r3 := r1.put (P := I32 b (o + i * 24 + 16) (Int32.ofInt z)) (by omega) T
      (O1.holds T (by rw [wrap32_ofInt]; exact a) (Nat.le_refl _) (by simp))
    norm_run r3
    exact ⟨_, _, _, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.ite (bc := false) hn rfl ExS.skip))), rfl, h'',
      fin (Int32.ofInt z) r3 (by fd_mem) (by fd_mem) fun _ h => by
        have h2 := h.2; simp only [Option.some.injEq] at h2; simp [attr1, ht, h2]⟩

/-- The array returned by `tg3__parse_attributes`: null for no attributes and after errors. -/
def AttrR (w : World) (m : Mem) (A : Arena) (ov : Value) (r : Val) (m' : Mem) (A' : Arena) (xs : List (Bytes × Int32)) : Prop :=
  (r = .null ∧ xs = []) ∨ ∃ b o es, ov = .object es ∧ xs ≠ [] ∧ r = .ptr b o ∧ b < 4294967295 ∧ o + xs.length * 24 < 4294967296 ∧
    xs.length < 4294967296 ∧ xs.length = es.length ∧ Holds w.ap w.cb m' A' (Old m A) (Elems 24 PairC b o xs)

theorem cond_ev {t : Bool} {j : Nat} {a b : Val} (h : lc j = some (boolVal t)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.cond (.var j) (.const a) (.const b)) (if t then a else b) :=
  EvE.cond (bc := t) (EvE.var h) (truthy_boolVal _) (by cases t <;> exact EvE.const _)

theorem attributes_call {args : List Expr} {op : Val} {tgt : Bool} {es : List (Bytes × Value)} {d : Nat}
    (S : w.St m A c) (hv : w.JV op (some (.object es)))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, boolVal tgt]) :
    ∃ r m' A' c' xs, ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 171 args) .normal ⟨lc.upd d r, m', false⟩ ∧
      w.To m A c m' A' c' Nil ∧ w.AttrR m A (.object es) r m' A' xs ∧ (¬ hasErr c' → FromJson.attributes (.object es) = some xs) := by
  suffices H : Wp (fun o s => ∃ r, o = .ret (some r) ∧ ∃ A' c' xs, w.To m A c s.mem A' c' Nil ∧ w.AttrR m A (.object es) r s.mem A' xs ∧
      (¬ hasErr c' → FromJson.attributes (.object es) = some xs))
      (frameLocals [0, 1, 2] [.ptr w.cb 0, op, boolVal tgt]) m Gen.tg3__parse_attributes.body by
    obtain ⟨o, s', hx, r, rfl, A', c', xs, h⟩ := H
    exact ⟨r, s'.mem, A', c', xs, ExS.call_dst (fn := Gen.tg3__parse_attributes) ha rfl rfl hx, h⟩
  have hlen := jv_olen hv
  refine Goal.seq (ExS.set (i := 3) (object_size_ev S (EvE.var (i := 1) rfl) hv)) ?_
  generalize hl0 : (frameLocals [0, 1, 2] [.ptr w.cb 0, op, boolVal tgt]).upd 3 (.int IntTy.u64 es.length) = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some op := by rw [← hl0]; rfl
  have b2 : l0 2 = some (boolVal tgt) := by rw [← hl0]; rfl
  have b3 : l0 3 = some (.int IntTy.u64 es.length) := by rw [← hl0]; rfl
  have fin : ∀ {l' m' A' c'}, w.To m A c m' A' c' Nil → (¬ hasErr c' → FromJson.attributes (.object es) = some []) →
      Wp (fun o s => (∃ r, o = .ret r) ∧ ∃ r, o = .ret (some r) ∧ ∃ A' c' xs, w.To m A c s.mem A' c' Nil ∧
        w.AttrR m A (.object es) r s.mem A' xs ∧ (¬ hasErr c' → FromJson.attributes (.object es) = some xs)) l' m' (.ret (some (.const .null))) :=
    fun T h => ⟨_, _, ExS.ret (EvE.const _), ⟨_, rfl⟩, _, rfl, _, _, [], T, Or.inl ⟨rfl, rfl⟩, h⟩
  have e0 := evEqU64 (s := ⟨l0, m, false⟩) (a := .var 3) (EvE.var b3)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hlen (by decide)
  refine Goal.guard e0 (truthy_boolVal _) (fun h => fin (S.refl _) fun _ => ?_) fun h => ?_
  · have : es = [] := List.length_eq_zero_iff.1 (by simpa using h)
    rw [this]; rfl
  have hpos : 0 < es.length := by simp at h; exact List.length_pos_iff.2 h
  refine Goal.fill (w := w) (C := PairC) (vn := 3) (vok := 6) (vb := 5) (vi := 4) (sz := 24) (n := es.length) (body := attrBody)
    (specs := fun i => es[i]?.bind attr1)
    (L := fun b o i k lc => k = i ∧ w.TLoc op (boolVal tgt) es.length b o i lc)
    (M := fun b o i k lc => k = i + 1 ∧ w.TLoc op (boolVal tgt) es.length b o i lc)
    S hpos hlen (by decide) b0 b3 (cond_ev b2) (fun _ => cond_ev (by simpa [Locals.upd] using b2)) (by decide)
    (fun _ _ _ _ _ h => h.2.h4) (fun _ _ _ _ _ h => h.2.h3) (fun _ _ _ _ _ h => h.2.h4)
    (fun b o i k lc h => ⟨h.1, by obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := h; constructor <;> first | rfl | assumption⟩)
    (fun b o => ⟨rfl, b0, b1, b2, b3, rfl, rfl⟩) ?_
    (fun l' m' A' c' T he => ⟨fin T fun h => absurd he h, fin T fun h => absurd he h⟩) ?_
  · rintro b o i k lc m A c hi _ _ ⟨rfl, hl⟩ S O
    obtain ⟨out, l', m', hx, rfl, hl', hr⟩ := attr_step hv hi hlen hi hl S O
    exact ⟨_, _, m', hx, Or.inl ⟨Or.inl rfl, ⟨rfl, hl'⟩, by simpa [List.getElem?_eq_getElem hi] using hr⟩⟩
  · rintro b o l' m' A' c' items T hb hn ho hle ⟨hk', hl⟩ hH hsp
    refine ⟨_, _, ExS.ret (EvE.var hl.h5), _, rfl, A', c', items, T, Or.inr ⟨b, o, es, rfl, by rintro rfl; simp at hk'; omega, rfl, hb, by rw [hk']; exact ho,
      by omega, hk', hH⟩, fun he => ?_⟩
    obtain ⟨h1, h2⟩ := hsp he
    exact mapM_get h1 h2

/-! ### Morph targets -/

/-- A loop whose iteration `i` fills the bytes `E i`. -/
theorem slots_loop {α : Type} [Inhabited α] {C : Nat → α → Mem → Prop} {E : Nat → Nat → Nat → Prop} {n vi vn : Nat} {specs : Nat → Option α}
    {body : Stmt} {L : Nat → Locals → Prop} (hn : n < 18446744073709551616)
    (hi : ∀ i lc, L i lc → lc vi = some (.int IntTy.u64 i)) (hv : ∀ i lc, L i lc → lc vn = some (.int IntTy.u64 n))
    (hstep : ∀ i lc, L i lc → L (i + 1) (lc.upd vi (.int IntTy.u64 (i + 1))))
    {m0 : Mem} {A0 : Arena} {c0 : Block} {lc0 : Locals} (S0 : w.St m0 A0 c0)
    (hE : ∀ j x a, j < n → E j x a → Old m0 A0 x a) (hdis : ∀ j k x a, j < n → k < n → E j x a → E k x a → j = k)
    (hbody : ∀ i lc m A c, i < n → L i lc → w.To m0 A0 c0 m A c (fun x a => ∃ j, j < n ∧ E j x a) →
      ∃ lc' m' A' c' x, ExS Gen.prog ⟨lc, m, false⟩ body .normal ⟨lc', m', false⟩ ∧ L i lc' ∧
        w.To m A c m' A' c' (E i) ∧ Holds w.ap w.cb m' A' (fun x a => Old m A x a ∧ ¬ E i x a) (C i x) ∧
        (¬ hasErr c' → specs i = some x)) (hL : L 0 lc0) :
    ∃ lc' m' A' c', ∃ items : List α, ExS Gen.prog ⟨lc0, m0, false⟩ (forS vi vn body) .normal ⟨lc', m', false⟩ ∧ L n lc' ∧
      w.To m0 A0 c0 m' A' c' (fun x a => ∃ j, j < n ∧ E j x a) ∧ items.length = n ∧
      Holds w.ap w.cb m' A' (fun x a => Old m0 A0 x a ∧ ∀ j, j < n → ¬ E j x a) (fun m => ∀ i (h : i < items.length), C i items[i] m) ∧
      (¬ hasErr c' → ∀ i, i < n → specs i = items[i]?) := by
  suffices H : ∀ r i (items : List α) lc m A c, n - i = r → i ≤ n → items.length = i → L i lc →
      w.To m0 A0 c0 m A c (fun x a => ∃ j, j < n ∧ E j x a) →
      Holds w.ap w.cb m A (fun x a => Old m0 A0 x a ∧ ∀ j, j < i → ¬ E j x a) (fun m => ∀ i (h : i < items.length), C i items[i] m) →
      (¬ hasErr c → ∀ j, j < i → specs j = items[j]?) →
      ∃ lc' m' A' c', ∃ items : List α, ExS Gen.prog ⟨lc, m, false⟩ (forS vi vn body) .normal ⟨lc', m', false⟩ ∧ L n lc' ∧
        w.To m0 A0 c0 m' A' c' (fun x a => ∃ j, j < n ∧ E j x a) ∧ items.length = n ∧
        Holds w.ap w.cb m' A' (fun x a => Old m0 A0 x a ∧ ∀ j, j < n → ¬ E j x a) (fun m => ∀ i (h : i < items.length), C i items[i] m) ∧
        (¬ hasErr c' → ∀ i, i < n → specs i = items[i]?) from
    H _ 0 [] lc0 m0 A0 c0 rfl (Nat.zero_le _) rfl hL (S0.refl _) (fun _ _ _ _ _ _ i h => absurd h (Nat.not_lt_zero _))
      (fun _ j h => absurd h (Nat.not_lt_zero _))
  intro r
  induction r with
  | zero =>
    intro i items lc m A c hr hin hk hL T hH hsp
    obtain rfl : i = n := by omega
    have hcond := evLtU64 lc m false i i _ _ (EvE.var (hi _ _ hL)) (EvE.var (hv _ _ hL))
    exact ⟨lc, m, A, c, items, ExS.loop_brk (ExS.ite (bc := false) (by simpa using hcond) rfl ExS.brk), hL, T, hk, hH, hsp⟩
  | succ r ih =>
    intro i items lc m A c hr hin hk hL T hH hsp
    have hlt : i < n := by omega
    have hcond := evLtU64 lc m false i n _ _ (EvE.var (hi _ _ hL)) (EvE.var (hv _ _ hL))
    have hcond' : EvE Gen.prog ⟨lc, m, false⟩
        (.bin .lt (some IntTy.u64) (.var vi) (.var vn)) (boolVal true) := by simpa [hlt] using hcond
    obtain ⟨lc1, m1, A1, c1, x, hx, hL1, T1, hC, hsx⟩ := hbody i lc m A c hlt hL T
    have hinc := ExS.set (p := Gen.prog) (i := vi) (evIncU64Var lc1 m1 false vi i (by omega) (hi _ _ hL1))
    have T' := T.trans T1 fun x a _ _ h => ⟨i, hlt, h⟩
    have g1 : Holds w.ap w.cb m1 A1 (fun x a => Old m0 A0 x a ∧ ∀ j, j < i + 1 → ¬ E j x a)
        (fun m => ∀ i (h : i < (items ++ [x]).length), C i (items ++ [x])[i] m) := by
      intro m2 A2 mz h1 h2 h3 j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hji : j < items.length
      · rw [List.getElem_append_left hji]
        refine (hH.step (R := E i) T1.step (fun x a _ _ h => ⟨hE i x a hlt h, fun k hk h' => ?_⟩) T1.st.env.nodup) m2 A2 mz
          (h1.weaken fun x a _ _ h => ⟨h.1, fun k hk => h.2 k (by omega)⟩) h2
          (h3.weaken fun x a _ _ h => ⟨h.1, fun k hk => h.2 k (by omega)⟩) j hji
        have := hdis _ _ _ _ hlt (by omega) h h'; omega
      · obtain rfl : j = items.length := by omega
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [hk]
        exact hC m2 A2 mz (h1.weaken fun x a hx _ h => ⟨T.step.old T.st.env.nodup hx h.1, h.2 i (by omega)⟩) h2
          (h3.weaken fun x a hx _ h => ⟨T.step.old T.st.env.nodup hx h.1, h.2 i (by omega)⟩)
    have g2 : ¬ hasErr c1 → ∀ j, j < i + 1 → specs j = (items ++ [x])[j]? := by
      intro he j hj
      by_cases hji : j < i
      · rw [List.getElem?_append_left (by omega)]; exact hsp (T1.err he) j hji
      · obtain rfl : j = i := by omega
        rw [List.getElem?_append_right (by omega), hk]; simpa using hsx he
    obtain ⟨lc2, m2, A2, c2, items2, hx2, h2⟩ := ih (i + 1) (items ++ [x]) _ m1 A1 c1 (by omega) (by omega)
      (by simp [hk]) (hstep _ _ hL1) T' g1 g2
    exact ⟨lc2, m2, A2, c2, items2, ExS.loop_next (ExS.ite (bc := true) hcond' rfl hx) (Or.inl rfl) hinc hx2, h2⟩

/-- Target `j`: pointer in the array at `(tb, t)`, count in the array at `(cb, d)`. -/
def SlotC (tb t cb d j : Nat) (xs : List (Bytes × Int32)) (m : Mem) : Prop :=
  At m cb (d + j * 4) (encodeLE 4 xs.length) ∧ xs.length < 4294967296 ∧
    ((xs = [] ∧ At m tb (t + j * 8) (encodeLE 8 0)) ∨ ∃ b o, xs ≠ [] ∧ b < 4294967295 ∧ o + xs.length * 24 < 4294967296 ∧
      At m tb (t + j * 8) (encodeLE 8 (ptrPack (.ptr b o))) ∧ Elems 24 PairC b o xs m)

/-- `targets`, `target_attribute_counts` and `targets_count` of a primitive. -/
def TargC (q qo : Nat) (ts : List (List (Bytes × Int32))) (m : Mem) : Prop :=
  At m q (qo + 16) (encodeLE 4 ts.length) ∧ ts.length < 4294967296 ∧
    ((ts = [] ∧ At m q qo (encodeLE 8 0) ∧ At m q (qo + 8) (encodeLE 8 0)) ∨
     ∃ tb t cb d, tb < 4294967295 ∧ t + ts.length * 8 < 4294967296 ∧ cb < 4294967295 ∧ d + ts.length * 4 < 4294967296 ∧
       At m q qo (encodeLE 8 (ptrPack (.ptr tb t))) ∧ At m q (qo + 8) (encodeLE 8 (ptrPack (.ptr cb d))) ∧
       ∀ j (h : j < ts.length), SlotC tb t cb d j ts[j] m)

def TargZ (q qo : Nat) (m : Mem) : Prop :=
  At m q qo (encodeLE 8 0) ∧ At m q (qo + 8) (encodeLE 8 0) ∧ At m q (qo + 16) (encodeLE 4 0)

theorem targZ_holds {R : Nat → Nat → Prop} (O : w.Out m A q qo 20) (T : w.To m A c m' A' c' R) (h : TargZ q qo m') :
    Holds w.ap w.cb m' A' (Rest m A q qo 20) (TargC q qo []) :=
  ((O.holds T h.1 (Nat.le_refl _) (by simp)).and ((O.holds T h.2.1 (by omega) (by simp)).and
    (O.holds T h.2.2 (by omega) (by simp)))).imp fun _ h => ⟨h.2.2, Nat.zero_lt_succ _, Or.inl ⟨rfl, h.1, h.2.1⟩⟩

theorem TargZ.keep (h : TargZ q qo m) (O : w.Out m A q qo 20) (T : w.To m A c m' A' c' Nil) : TargZ q qo m' :=
  ⟨T.at O h.1 (Nat.le_refl _) (by simp) fun _ _ _ h => h, T.at O h.2.1 (by omega) (by simp) fun _ _ _ h => h,
    T.at O h.2.2 (by omega) (by simp) fun _ _ _ h => h⟩

def targBody : Stmt := .seq (.set 8 (.call 123 [(.var 1), (.var 4)])) (.seq (.set 9 (.const .null)) (.seq (.ite (.call 120 [(.var 8)]) (.call (some 9) 171 [(.var 0), (.var 8), (.const (.int IntTy.i32 1))]) .skip) (.seq (.store .ptr (.index (.var 5) (.var 4) 8) (.var 9)) (.store (.int IntTy.u32) (.index (.var 6) (.var 4) 4) (.cond (.var 9) (.cast IntTy.u32 (.call 143 [(.var 8)])) (.const (.int IntTy.u32 0)))))))

structure GLoc (w : World) (p : Val) (q qo n tb t cb d i : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h1 : lc 1 = some p
  h2 : lc 2 = some (.ptr q qo)
  h3 : lc 3 = some (.int IntTy.u64 n)
  h4 : lc 4 = some (.int IntTy.u64 i)
  h5 : lc 5 = some (.ptr tb t)
  h6 : lc 6 = some (.ptr cb d)

theorem GLoc.upd {p v : Val} {n tb t cb d i j : Nat} (h : w.GLoc p q qo n tb t cb d i lc) (hj : 6 < j) :
    w.GLoc p q qo n tb t cb d i (lc.upd j v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> simp only [Locals.upd] <;> rw [if_neg (by omega)] <;> assumption

theorem target_step {p : Val} {vs : List Value} {n tb t cb d i : Nat} (hv : w.JV p (some (.array vs))) (hi : i < vs.length)
    (h : w.GLoc p q qo n tb t cb d i lc) (S : w.St m A c) (O1 : w.Out m A tb (t + i * 8) 8) (O2 : w.Out m A cb (d + i * 4) 4)
    (hdis : ∀ a, Reg tb (t + i * 8) 8 cb a → ¬ Reg cb (d + i * 4) 4 cb a) :
    ∃ lc' m' A' c' x, ExS Gen.prog ⟨lc, m, false⟩ targBody .normal ⟨lc', m', false⟩ ∧ w.GLoc p q qo n tb t cb d i lc' ∧
      w.To m A c m' A' c' (fun x a => Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a) ∧
      Holds w.ap w.cb m' A' (fun x a => Old m A x a ∧ ¬ (Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a)) (SlotC tb t cb d i x) ∧
      (¬ hasErr c' → vs[i]?.bind FromJson.attributes = some x) := by
  have hlen := jv_len hv
  have hgi : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi
  obtain ⟨u, h1, h2⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var h.h1) (EvE.var h.h4) (by omega) (hv.at S)
  simp only [Option.map_some, Option.getD_some, arrItems, hgi] at h2
  have hu : w.JV u (some vs[i]) := JV.of S h2 (fun x hx => by cases hx; exact (hv.fits _ rfl).elem hgi)
    (fun x hx => by cases hx; exact (hv.small _ rfl).elem hgi)
  have h' := (h.upd (j := 8) (v := u) (by omega)).upd (j := 9) (v := .null) (by omega)
  have ho := is_object_ev (s := ⟨(lc.upd 8 u).upd 9 .null, m, false⟩) (a := .var 8) (p := u) (EvE.var rfl) (hu.at S).at
  have : ∃ l1 r m1 A1 c1 xs, ExS Gen.prog ⟨(lc.upd 8 u).upd 9 .null, m, false⟩
      (.ite (.call 120 [(.var 8)]) (.call (some 9) 171 [(.var 0), (.var 8), (.const (.int IntTy.i32 1))]) .skip) .normal ⟨l1, m1, false⟩ ∧
      l1 9 = some r ∧ l1 8 = some u ∧ w.GLoc p q qo n tb t cb d i l1 ∧
      w.To m A c m1 A1 c1 Nil ∧ w.AttrR m A vs[i] r m1 A1 xs ∧ (¬ hasErr c1 → FromJson.attributes vs[i] = some xs) := by
    by_cases hob : isObjV vs[i] = true
    · obtain ⟨es, hes⟩ : ∃ es, vs[i] = .object es := by
        generalize vs[i] = v at hob; cases v <;> simp [isObjV] at hob; exact ⟨_, rfl⟩
      rw [hes] at hu ⊢
      obtain ⟨r, m1, A1, c1, xs, hx, T, hr, hs⟩ := attributes_call (lc := (lc.upd 8 u).upd 9 .null) (tgt := true) (d := 9) S hu
        (EvArgs.cons (EvE.var (i := 0) h'.h0) (EvArgs.cons (EvE.var (i := 8) (v := u) rfl) (EvArgs.cons (EvE.const _) EvArgs.nil)))
      exact ⟨_, r, m1, A1, c1, xs, ExS.ite (bc := true) ho (by simp [hob, truthy_boolVal]) hx, rfl, rfl, h'.upd (by omega), T, hr, hs⟩
    · refine ⟨_, .null, m, A, c, [], ExS.ite (bc := false) ho (by simp [hob, truthy_boolVal]) ExS.skip, rfl, rfl, h', S.refl _,
        Or.inl ⟨rfl, rfl⟩, fun _ => ?_⟩
      generalize vs[i] = v at hob; cases v <;> simp [isObjV] at hob <;> rfl
  obtain ⟨l1, r, m1, A1, c1, xs, x3, hr9, hr8, hl, T1, hr, hs⟩ := this
  have O11 := O1.next T1
  obtain ⟨m2, x4, T2, a2⟩ := store_p T1.st O11 (ev_index O11 hl.h5 hl.h4) (EvE.var hr9)
  have O22 := (O2.next T1).next T2
  have hcount : EvE Gen.prog ⟨l1, m2, false⟩ (.cond (.var 9) (.cast IntTy.u32 (.call 143 [(.var 8)])) (.const (.int IntTy.u32 0)))
      (.int IntTy.u32 xs.length) ∧ xs.length < 4294967296 := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨b, o, es, hes, hne, rfl, h1, h2, h3, h4, h5⟩
    · exact ⟨EvE.cond (bc := false) (EvE.var hr9) rfl (EvE.const _), by simp⟩
    · rw [hes] at hu
      refine ⟨EvE.cond (bc := true) (EvE.var hr9) rfl (EvE.cast (object_size_ev T2.st (EvE.var hr8) hu) ?_), h3⟩
      rw [← h4]; exact cast_u32_u64 h3
  obtain ⟨m3, x5, T3, a3⟩ := store_u32 T2.st O22 (ev_index O22 hl.h6 hl.h4) hcount.1
  have T23 : w.To m1 A1 c1 m3 A1 c1 (fun x a => Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a) :=
    (T2.mono fun x a _ _ h => Or.inl h).trans T3 fun x a _ _ h => Or.inr h
  have T := (T1.any (R := fun x a => Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a)).trans T23 fun _ _ _ _ h => h
  have a2' : At m3 tb (t + i * 8) (encodeLE 8 (ptrPack r)) := T3.at (O11.next T2) a2 (Nat.le_refl _) (by simp) fun a h1 h2 h => by
    obtain ⟨e, h3, h4⟩ := h
    exact hdis a ⟨e.symm, h1, by simpa using h2⟩ ⟨rfl, h3, h4⟩
  have H1 : Holds w.ap w.cb m3 A1 (fun x a => Old m A x a ∧ ¬ (Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a))
      (fun m => At m tb (t + i * 8) (encodeLE 8 (ptrPack r))) :=
    (O1.holds T a2' (Nat.le_refl _) (by simp)).mono fun x a _ _ h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩
  have H2 : Holds w.ap w.cb m3 A1 (fun x a => Old m A x a ∧ ¬ (Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a))
      (fun m => At m cb (d + i * 4) (encodeLE 4 xs.length)) :=
    (O2.holds T a3 (Nat.le_refl _) (by simp)).mono fun x a _ _ h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩
  refine ⟨l1, m3, A1, c1, xs, ExS.seq (ExS.set h1) (ExS.seq (ExS.set (EvE.const _)) (ExS.seq x3 (ExS.seq x4 x5))), hl, T, ?_,
    fun he => by rw [hgi]; exact hs he⟩
  rcases hr with ⟨rfl, rfl⟩ | ⟨b, o, es, hes, hne, rfl, h1, h2, h3, h4, h5⟩
  · exact (H1.and H2).imp fun m h => ⟨h.2, by simp, Or.inl ⟨rfl, h.1⟩⟩
  · have H3 := (h5.step T23.step (fun x a _ _ h => by
      rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact O1.old h1 h2
      · exact O2.old h1 h2) T23.st.env.nodup).mono (W' := fun x a => Old m A x a ∧ ¬ (Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a))
        fun x a _ _ h => h.1
    exact (H3.and (H1.and H2)).imp fun m h => ⟨h.2.2, h3, Or.inr ⟨b, o, hne, h1, h2, h.2.1, h.1⟩⟩

theorem targets_call {args : List Expr} {p : Val} {vs : List Value} (S : w.St m A c) (O : w.Out m A q qo 120)
    (hz : TargZ q (qo + 24) m) (hv : w.JV p (some (.array vs)))
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, p, .ptr q qo]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 172 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q (qo + 24) 20 TargC (vs.mapM FromJson.attributes) := by
  refine Goal.call (fn := Gen.tg3__parse_targets) ha rfl rfl ?_
  have Ot := O.sub (qo' := qo + 24) (n' := 20) (by omega) (by omega)
  have hlen := jv_len hv
  obtain ⟨l1, hs⟩ := array_size_exs (ro := true) (hv.at S).at
  simp only [Option.map_some, Option.getD_some, arrItems] at hs
  refine Goal.seq (ExS.set (i := 3) (EvE.call (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var (i := 1) rfl) EvArgs.nil) rfl rfl hs)) ?_
  generalize hl0 : (frameLocals [0, 1, 2] [.ptr w.cb 0, p, .ptr q qo]).upd 3 (.int IntTy.u64 vs.length) = l0
  have hl0' : (frameLocals Gen.tg3__parse_targets.params [.ptr w.cb 0, p, .ptr q qo]).upd 3 (.int IntTy.u64 vs.length) = l0 := hl0
  rw [hl0']
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b1 : l0 1 = some p := by rw [← hl0]; rfl
  have b2 : l0 2 = some (.ptr q qo) := by rw [← hl0]; rfl
  have b3 : l0 3 = some (.int IntTy.u64 vs.length) := by rw [← hl0]; rfl
  have fin : ∀ {l' m' A' c'}, w.To m A c m' A' c' Nil → (¬ hasErr c' → vs.mapM FromJson.attributes = some []) →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.Fin m A c q (qo + 24) 20 TargC (vs.mapM FromJson.attributes) o s) l' m' (.ret none) :=
    fun T h => ⟨_, _, ExS.ret_none, ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, _, _, [], T.any, targZ_holds Ot T (hz.keep Ot T), h⟩
  have e0 := evEqU64 (s := ⟨l0, m, false⟩) (a := .var 3) (EvE.var b3)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hlen (by decide)
  refine Goal.guard e0 (truthy_boolVal _) (fun h => fin (S.refl _) fun _ => ?_) fun h => ?_
  · have : vs = [] := List.length_eq_zero_iff.1 (by simpa using h)
    rw [this]; rfl
  have hpos : 0 < vs.length := by simp at h; exact List.length_pos_iff.2 h
  obtain ⟨m1, c1, bb, x1, T1, hb⟩ := count_call (d := 7) (path := .ptr 4096 5256) (n := vs.length) (sz := 8) S (by omega)
    (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var b3) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil))))
  refine Goal.seq x1 ?_
  have g1 := ev_lnot (EvE.var (p := Gen.prog) (s := ⟨l0.upd 7 (boolVal bb), m1, false⟩) (i := 7) (v := boolVal bb) rfl)
  rcases hb with ⟨rfl, hn32, hmul⟩ | ⟨rfl, he⟩
  rotate_left
  · exact Goal.guard g1 (truthy_boolVal _) (fun _ => fin T1 fun h => absurd he h) fun h => by simp at h
  refine Goal.guard g1 (truthy_boolVal _) (fun h => by simp at h) fun _ => ?_
  obtain ⟨r, m2, A2, c2, x2, T2, hr⟩ := alloc_call (d := 5) (path := .ptr 4096 5275) (n := vs.length * 8)
    (lc := l0.upd 7 (boolVal true))
    (args := [.var 0, .bin .mul (some IntTy.u64) (.var 3) (.const (.int IntTy.u64 8)), .const (.ptr 4096 5275)])
    T1.st hmul (by omega)
    (EvArgs.cons (EvE.var b0) (EvArgs.cons (ev_mulU64 (EvE.var b3) (EvE.const _) hmul) (EvArgs.cons (EvE.const _) EvArgs.nil)))
  have T12 : w.To m A c m2 A2 c2 Nil := T1.trans T2 fun _ _ _ _ h => h
  refine Goal.seq x2 ?_
  rcases hr with ⟨rfl, he, _⟩ | ⟨tb, t, rfl, rfl, OB, hb32, ho32, hnew⟩
  · have g2 := evLnotNull (EvE.var (p := Gen.prog)
      (s := ⟨(l0.upd 7 (boolVal true)).upd 5 (resVal none), m2, false⟩) (i := 5) rfl)
    exact Goal.guard g2 rfl (fun _ => fin T12 fun h => absurd he h) fun h => by simp at h
  have g2 : EvE Gen.prog ⟨(l0.upd 7 (boolVal true)).upd 5 (.ptr tb t), m2, false⟩
      (.un .lnot IntTy.i32 (.var 5)) (boolVal false) := evLnotPtr (EvE.var (v := .ptr tb t) rfl)
  refine Goal.guard g2 rfl (fun h => by simp at h) fun _ => ?_
  obtain ⟨r, m3, A3, c3, x3, T3, hr⟩ := alloc_call (d := 6) (path := .ptr 4096 5275) (n := vs.length * 4)
    (lc := (l0.upd 7 (boolVal true)).upd 5 (.ptr tb t))
    (args := [.var 0, .bin .mul (some IntTy.u64) (.var 3) (.const (.int IntTy.u64 4)), .const (.ptr 4096 5275)])
    T2.st (by omega) (by omega)
    (EvArgs.cons (EvE.var b0) (EvArgs.cons (ev_mulU64 (EvE.var b3) (EvE.const _) (by omega)) (EvArgs.cons (EvE.const _) EvArgs.nil)))
  have T13 : w.To m A c m3 A3 c3 Nil := T12.trans T3 fun _ _ _ _ h => h
  refine Goal.seq x3 ?_
  rcases hr with ⟨rfl, he, _⟩ | ⟨cb, d, rfl, rfl, OC, hc32, hd32, hnew'⟩
  · have g3 := evLnotNull (EvE.var (p := Gen.prog)
      (s := ⟨((l0.upd 7 (boolVal true)).upd 5 (.ptr tb t)).upd 6 (resVal none), m3, false⟩) (i := 6) rfl)
    exact Goal.guard g3 rfl (fun _ => fin T13 fun h => absurd he h) fun h => by simp at h
  have g3 : EvE Gen.prog ⟨((l0.upd 7 (boolVal true)).upd 5 (.ptr tb t)).upd 6 (.ptr cb d), m3, false⟩
      (.un .lnot IntTy.i32 (.var 6)) (boolVal false) := evLnotPtr (EvE.var (v := .ptr cb d) rfl)
  refine Goal.guard g3 rfl (fun h => by simp at h) fun _ => ?_
  have OB3 := OB.next T3
  have hsep : ∀ x a, Reg tb t (vs.length * 8) x a → ¬ Reg cb d (vs.length * 4) x a := by
    rintro x a ⟨rfl, h1, h2⟩ ⟨rfl, h3, h4⟩
    exact hnew' a h3 h4 (OB.old h1 h2)
  have x4 := ExS.set (p := Gen.prog) (s := ⟨((l0.upd 7 (boolVal true)).upd 5 (.ptr tb t)).upd 6 (.ptr cb d), m3, false⟩)
    (i := 4) (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
  obtain ⟨l4, m4, A4, c4, ts, x5, hl4, T4, hlt, hH, hsp⟩ := slots_loop (w := w) (C := SlotC tb t cb d)
    (E := fun i x a => Reg tb (t + i * 8) 8 x a ∨ Reg cb (d + i * 4) 4 x a) (n := vs.length) (vi := 4) (vn := 3)
    (specs := fun i => vs[i]?.bind FromJson.attributes) (body := targBody) (L := fun i lc => w.GLoc p q qo vs.length tb t cb d i lc)
    (lc0 := (((l0.upd 7 (boolVal true)).upd 5 (.ptr tb t)).upd 6 (.ptr cb d)).upd 4 (.int IntTy.u64 0)) hlen (fun _ _ h => h.h4) (fun _ _ h => h.h3)
    (fun i lc h => by obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h; constructor <;> first | rfl | assumption)
    T3.st (fun j x a hj h => by
      rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact OB3.old (by omega) (by omega)
      · exact OC.old (by omega) (by omega))
    (fun j k x a hj hk h1 h2 => by
      rcases h1 with ⟨e1, h1, h1'⟩ | ⟨e1, h1, h1'⟩ <;> rcases h2 with ⟨e2, h2, h2'⟩ | ⟨e2, h2, h2'⟩
      · omega
      · exact absurd ⟨e2, by omega, by omega⟩ (hsep x a ⟨e1, by omega, by omega⟩)
      · exact absurd ⟨e1, by omega, by omega⟩ (hsep x a ⟨e2, by omega, by omega⟩)
      · omega)
    (fun i lc m A c hi hl T => target_step hv hi hl T.st ((OB3.next T).sub (by omega) (by omega)) ((OC.next T).sub (by omega) (by omega))
      fun a h1 h2 => hsep cb a ⟨h1.1, by have := h1.2.1; omega, by have := h1.2.2; omega⟩ ⟨rfl, by have := h2.2.1; omega, by have := h2.2.2; omega⟩)
    ⟨b0, b1, b2, b3, rfl, rfl, rfl⟩
  refine Goal.seq (ExS.seq x4 x5) ?_
  have T14 : w.To m A c m4 A4 c4 Nil := T13.trans T4 fun x a hx ho ⟨j, hj, h⟩ => by
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact hnew a (by omega) (by omega) (T1.step.old T1.st.env.nodup hx ho)
    · exact hnew' a (by omega) (by omega) (T12.step.old T12.st.env.nodup hx ho)
  have hH' : Holds w.ap w.cb m4 A4 (Old m A) (fun m => ∀ j (h : j < ts.length), SlotC tb t cb d j ts[j] m) :=
    hH.mono fun x a hx _ h => ⟨T13.step.old T13.st.env.nodup hx h, fun j hj h' => by
      rcases h' with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact hnew a (by omega) (by omega) (T1.step.old T1.st.env.nodup hx h)
      · exact hnew' a (by omega) (by omega) (T12.step.old T12.st.env.nodup hx h)⟩
  have O4 := O.next T14
  have ef : ∀ {m A} k, k ≤ 120 → w.Out m A q qo 120 → EvE Gen.prog ⟨l4, m, false⟩ (.field (.var 2) k) (.ptr q (qo + k)) :=
    fun k hk O => O.ev_field (EvE.var hl4.h2) hk
  obtain ⟨m5, y1, U1, a1⟩ := store_p T4.st (O4.sub (qo' := qo + 24) (by omega) (by omega)) (ef 24 (by omega) O4) (EvE.var hl4.h5)
  have O5 := O4.next U1
  obtain ⟨m6, y2, U2, a2⟩ := store_p U1.st (O5.sub (qo' := qo + 32) (by omega) (by omega)) (ef 32 (by omega) O5) (EvE.var hl4.h6)
  have O6 := O5.next U2
  obtain ⟨m7, y3, U3, a3⟩ := store_u32 U2.st (O6.sub (qo' := qo + 40) (by omega) (by omega)) (ef 40 (by omega) O6)
    (EvE.cast (EvE.var hl4.h3) (cast_u32_u64 hn32))
  have U : w.To m4 A4 c4 m7 A4 c4 (Reg q (qo + 24) 20) :=
    ((U1.mono fun x a _ _ h => (⟨h.1, h.2.1, by have := h.2.2; omega⟩ : Reg q (qo + 24) 20 x a)).trans U2
      fun x a _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩).trans U3
      fun x a _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
  have a1' : At m7 q (qo + 24) (encodeLE 8 (ptrPack (.ptr tb t))) :=
    U3.at O6 (U2.at O5 a1 (by omega) (by simp) fun i h1 h2 h => by have := h.2.1; simp at h2; omega) (by omega) (by simp)
      fun i h1 h2 h => by have := h.2.1; simp at h2; omega
  have a2' : At m7 q (qo + 32) (encodeLE 8 (ptrPack (.ptr cb d))) :=
    U3.at O6 a2 (by omega) (by simp) fun i h1 h2 h => by have := h.2.1; simp at h2; omega
  have TT := (T14.any (R := Reg q (qo + 24) 20)).trans U fun _ _ _ _ h => h
  refine Goal.seq y1 (Goal.seq y2 ⟨_, _, y3, Or.inl rfl, A4, c4, ts, TT, ?_, fun he => mapM_of_get hlt (hsp he)⟩)
  have g := (hH'.step U.step (fun x i hx _ h => by
    obtain ⟨rfl, h1, h2⟩ := h; exact Ot.old h1 h2) U.st.env.nodup).mono (W' := Rest m A q (qo + 24) 20) fun x i _ _ h => h.1
  refine (g.and ((Ot.holds TT a1' (Nat.le_refl _) (by simp)).and ((Ot.holds TT a2' (by omega) (by simp)).and
    (Ot.holds TT a3 (by omega) (by simp))))).imp fun m h => ?_
  exact ⟨by rw [hlt]; exact h.2.2.2, by omega, Or.inr ⟨tb, t, cb, d, hb32, by omega, hc32, by omega, h.2.1, h.2.2.1, h.1⟩⟩

/-! ### Primitives, meshes and animations -/

def PrimC (q qo : Nat) (x : Primitive) (m : Mem) : Prop :=
  ArrC 24 PairC q (qo + 0) x.attributes m ∧ I32 q (qo + 12) x.material m ∧ I32 q (qo + 16) x.indices m ∧
    I32 q (qo + 20) x.mode m ∧ TargC q (qo + 24) x.targets m

section
variable {op : Val} {ov : Value} {args : List Expr}

/-- `if (tg3__json_is_object(attrs)) { ... }` -/
theorem prim_attrs {p : Val} {lc : Locals} (S : w.St m A c) (O : w.Out m A q qo 120) (hz : ArrZ q (qo + 0) m)
    (h0 : lc 0 = some (.ptr w.cb 0)) (h2 : lc 2 = some (.ptr q qo)) (h3 : lc 3 = some p)
    (hp : w.JV p (get? ov (str "attributes"))) :
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ (.ite (.call 120 [.var 3]) (.seq (.call (some 5) 171 [.var 0, .var 3, .const (.int IntTy.i32 0)])
        (.ite (.var 5) (.seq (.store .ptr (.field (.var 2) 0) (.var 5))
          (.store (.int IntTy.u32) (.field (.var 2) 8) (.cast IntTy.u32 (.call 143 [.var 3])))) .skip)) .skip) .normal ⟨lc', m', false⟩ ∧
      (∀ j, j < 5 → lc' j = lc j) ∧
      w.Res m A c m' q (qo + 0) 12 (ArrC 24 PairC) (ifObj (obj? ov "attributes") [] FromJson.attributes) := by
  have O12 := O.sub (qo' := qo + 0) (n' := 12) (by omega) (by omega)
  have ho := is_object_ev (s := ⟨lc, m, false⟩) (a := .var 3) (EvE.var h3) (hp.at S).at
  by_cases hob : (get? ov (str "attributes")).any isObjV = true
  rotate_left
  · refine ⟨lc, m, ExS.ite (bc := false) ho (by simp [hob, truthy_boolVal]) ExS.skip, fun _ _ => rfl, A, c, [], S.refl _,
      arrZ_holds O12 (S.refl Nil) hz, fun _ => ?_⟩
    unfold obj?
    cases hg : get? ov (str "attributes") with
    | none => rfl
    | some v => rw [hg] at hob; cases v <;> simp [isObjV] at hob <;> rfl
  obtain ⟨es, hes⟩ : ∃ es, get? ov (str "attributes") = some (.object es) := by
    generalize get? ov (str "attributes") = v at hob
    cases v with
    | none => simp at hob
    | some v => cases v <;> simp [isObjV] at hob; exact ⟨_, rfl⟩
  have hsp : ifObj (obj? ov "attributes") [] FromJson.attributes = FromJson.attributes (.object es) := by
    simp [obj?, hes, ifObj]
  rw [hes] at hp
  obtain ⟨r, m1, A1, c1, xs, x1, T1, hr, hs⟩ := attributes_call (lc := lc) (tgt := false) (d := 5) S hp
    (EvArgs.cons (EvE.var (i := 0) h0) (EvArgs.cons (EvE.var (i := 3) h3) (EvArgs.cons (EvE.const _) EvArgs.nil)))
  have hl : ∀ j, j < 5 → (lc.upd 5 r) j = lc j := fun j hj => by simp only [Locals.upd]; rw [if_neg (by omega)]
  have o1 := fun s' => ExS.ite (p := Gen.prog) (b := .skip) (r := .normal) (s' := s') (bc := true) ho (by simp [hob, truthy_boolVal])
    (a := (.seq (.call (some 5) 171 [.var 0, .var 3, .const (.int IntTy.i32 0)])
        (.ite (.var 5) (.seq (.store .ptr (.field (.var 2) 0) (.var 5))
          (.store (.int IntTy.u32) (.field (.var 2) 8) (.cast IntTy.u32 (.call 143 [.var 3])))) .skip)))
  rcases hr with ⟨rfl, rfl⟩ | ⟨b, o, es', hes', hne, rfl, h1, h2', h3', h4, h5⟩
  · exact ⟨_, m1, o1 _ (ExS.seq x1 (ExS.ite (bc := false) (EvE.var (v := .null) rfl) rfl ExS.skip)), hl, A1, c1, [], T1.any,
      arrZ_holds O12 T1 (hz.keep O12 T1), fun he => by rw [hsp]; exact hs he⟩
  · cases hes'
    have O1 := O.next T1
    have hl2 : (lc.upd 5 (.ptr b o)) 2 = some (.ptr q qo) := h2
    obtain ⟨m2, x2, T2, a2⟩ := store_p (lc := lc.upd 5 (.ptr b o)) T1.st (O1.sub (qo' := qo + 0) (by omega) (by omega))
      (O1.ev_field (EvE.var (i := 2) hl2) (by omega)) (EvE.var (i := 5) (s := ⟨lc.upd 5 (.ptr b o), m1, false⟩) (v := .ptr b o) rfl)
    have O2 := O1.next T2
    obtain ⟨m3, x3, T3, a3⟩ := store_u32 (lc := lc.upd 5 (.ptr b o)) T2.st (O2.sub (qo' := qo + 8) (by omega) (by omega))
      (O2.ev_field (EvE.var (i := 2) hl2) (by omega)) (EvE.cast (object_size_ev T2.st (EvE.var (i := 3) h3) hp) (cast_u32_u64 (by omega)))
    have T23 : w.To m1 A1 c1 m3 A1 c1 (Reg q (qo + 0) 12) :=
      (T2.mono fun x i _ _ h => (⟨h.1, h.2.1, by have := h.2.2; omega⟩ : Reg q (qo + 0) 12 x i)).trans T3
        fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
    have a2' := T3.at O2 a2 (by omega) (by simp) fun i h1 h2 h => by have := h.2.1; simp at h2; omega
    exact ⟨_, m3, o1 _ (ExS.seq x1 (ExS.ite (bc := true) (EvE.var (v := .ptr b o) rfl) rfl (ExS.seq x2 x3))), hl, A1, c1, xs,
      T1.any.trans T23 fun _ _ _ _ h => h, arrC_holds O12 T1 T23 h1 h3' h2' h5 a2' (by rw [h4]; exact a3),
      fun he => by rw [hsp]; exact hs he⟩

/-- `if (tg3json_is_array(targets)) parse_targets(...)` -/
theorem prim_targets {p : Val} {lc : Locals} (S : w.St m A c) (O : w.Out m A q qo 120) (hz : TargZ q (qo + 24) m)
    (h0 : lc 0 = some (.ptr w.cb 0)) (h2 : lc 2 = some (.ptr q qo)) (h4 : lc 4 = some p)
    (hp : w.JV p (get? ov (str "targets"))) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.ite (.call 121 [.var 4]) (.call none 172 [.var 0, .var 4, .var 2]) .skip) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q (qo + 24) 20 TargC ((arr ov "targets").mapM FromJson.attributes) := by
  have ha := is_array_ev (s := ⟨lc, m, false⟩) (a := .var 4) (EvE.var h4) (hp.at S).at
  rcases arr_eq (ov := ov) (key := "targets") with ⟨vs, h1, h2', h3⟩ | ⟨h1, h3⟩
  · rw [h1] at hp
    obtain ⟨m', hx, hr⟩ := targets_call S O hz hp (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h4) (EvArgs.cons (EvE.var h2) EvArgs.nil)))
    exact ⟨m', ExS.ite (bc := true) ha (by rw [h3]; rfl) hx, by rw [h2']; exact hr⟩
  · exact ⟨m, ExS.ite (bc := false) ha (by rw [h3]; rfl) ExS.skip, A, c, [], S.refl _,
      targZ_holds (O.sub (by omega) (by omega)) (S.refl Nil) hz, fun _ => by rw [h1]; rfl⟩

theorem Zs.targZ {q d : Nat} {m : Mem} (h : Zs q d 20 m) : TargZ q d m :=
  ⟨h.at (Nat.le_refl _) (by omega), h.at (by omega) (by omega), h.at (by omega) (by omega)⟩

theorem primitive_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_primitive 120 PrimC FromJson.primitive := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_primitive) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Az q qo 0, I q qo 12 0, I q qo 16 0, I q qo 20 0, ⟨24, 20, TargZ q (qo + 24)⟩] S O a.hp (by omega)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by omega, by omega, fun m h => h.arrZ⟩, ⟨by omega, by omega, fun m h => h.i32⟩, ⟨by omega, by omega, fun m h => h.i32⟩, ⟨by omega, by omega, fun m h => h.i32⟩,
        ⟨by omega, by omega, fun m h => h.targZ⟩⟩) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 4 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.int false "material" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "indices" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "mode" 4 r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.get' "attributes" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  obtain ⟨l1, m1, hx, hl, hr⟩ := prim_attrs (lc := (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]).upd 3 p) r.T.st r.out
    (r.now (off := 0) (wd := 12) (by fd_mem)) rfl rfl rfl hp
  obtain ⟨A1, c1, x3, r⟩ := r.res (by omega) hr
  refine Goal.seq hx ?_
  norm_run r
  have a : w.Args l1 1 2 op ov q qo := ⟨(hl 0 (by omega)).trans rfl, (hl 1 (by omega)).trans rfl, (hl 2 (by omega)).trans rfl, hv⟩
  refine Goal.get' "targets" r.T.st a.ho hv ?_ fun p1 hp1 => ?_
  · key_lit r.T.st
  have a : w.Args (l1.upd 4 p1) 1 2 op ov q qo := ⟨a.h0, a.ho, a.hp, hv⟩
  refine Goal.res r (d := 24) (k := 20) (by omega) (prim_targets r.T.st r.out
    (r.now (off := 24) (wd := 20) (by fd_mem)) a.h0 a.hp rfl hp1) fun m A c x4 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x3, x0, x1, x2, x4⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨0, 12, ArrC 24 PairC q (qo + 0) x3⟩ (by fd_mem), h (I q qo 12 x0) (by fd_mem), h (I q qo 16 x1) (by fd_mem),
      h (I q qo 20 x2) (by fd_mem), h ⟨24, 20, TargC q (qo + 24) x4⟩ (by fd_mem)⟩
  · simp [FromJson.primitive, h]

/-- A member that is an array of objects. -/
theorem Goal.items {α : Type} {f F sz d jo jp : Nat} {C : Nat → Nat → α → Mem → Prop} {el : Value → Option α}
    {Post : Outcome → State → Prop} {lc : Locals} {pe ce : Expr} {kp par : Val} {rest : Stmt} {m0 : Mem} {A0 : Arena} {c0 : Block}
    {Fs : List Fd} {Q : Prop}
    (hF : Gen.prog F = some (itemsF f sz)) (hsz : 0 < sz) (hel : w.ObjOk f sz C el) (key : String)
    (r : w.Run m0 A0 c0 q qo N Fs Q m A c)
    (a : w.Args lc jo jp op ov q qo) (hk : w.Key kp (str key)) (hd : offE jp pe = some d)
    (hd2 : offE jp ce = some (d + 8)) (hN : d + 12 ≤ N) (hz : ⟨d, 12, ArrZ q (qo + d)⟩ ∈ Fs)
    (k : ∀ m' A' c' x, w.Run m0 A0 c0 q qo N (⟨d, 12, ArrC sz C q (qo + d) x⟩ :: cutFd d 12 Fs)
      (Q ∧ (arr ov key).mapM el = some x) m' A' c' → Wp Post lc m' rest) :
    Wp Post lc m (.seq (.call none F [.var 0, .var jo, .const kp, pe, ce, .const par]) rest) :=
  Goal.res r hN (items_call hF hsz hel r.T.st (r.out.sub (qo' := qo + d) (by omega) (by omega)) (r.now hz)
    (EvArgs.cons (EvE.var a.h0) (EvArgs.cons (EvE.var a.ho) (EvArgs.cons (EvE.const _) (EvArgs.cons
      (r.out.offE a.hp hd (by omega)) (EvArgs.cons (by rw [Nat.add_assoc]; exact r.out.offE a.hp hd2 (by omega))
        (EvArgs.cons (EvE.const _) EvArgs.nil)))))) a.jv hk) k

def MeshC (q qo : Nat) (x : Mesh) (m : Mem) : Prop := ArrC 120 PrimC q (qo + 16) x.primitives m
def AnimC (q qo : Nat) (x : Animation) (m : Mem) : Prop :=
  ArrC 176 ChannelC q (qo + 16) x.channels m ∧ ArrC 96 ASamplerC q (qo + 32) x.samplers m

theorem mesh_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_mesh 120 MeshC FromJson.mesh := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_mesh) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Az q qo 16, Az q qo 32] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.items (sz := 120) rfl (by decide) (primitive_ok hopt) "primitives" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.doubles "weights" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1⟩ (fun m h => ?_) fun _ h => ?_
  · exact h ⟨16, 12, ArrC 120 PrimC q (qo + 16) x1⟩ (by fd_mem)
  · simp [FromJson.mesh, h]

theorem animation_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_animation 120 AnimC FromJson.animation := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_animation) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Az q qo 16, Az q qo 32] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.items (sz := 176) rfl (by decide) (animationChannel_ok hopt) "channels" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.items (sz := 96) rfl (by decide) (animationSampler_ok hopt) "samplers" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h ⟨16, 12, ArrC 176 ChannelC q (qo + 16) x1⟩ (by fd_mem), h ⟨32, 12, ArrC 96 ASamplerC q (qo + 32) x2⟩ (by fd_mem)⟩
  · simp [FromJson.animation, h]

end

end World
end GlTF.C.Proofs
