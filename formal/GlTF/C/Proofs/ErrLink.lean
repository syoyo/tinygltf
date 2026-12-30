/-
  The parser proofs and the error stack, put together.

  The parser proofs are about `execStmt`, where a push has no effect. Here:
  whenever such a run succeeds, the run that really calls the C error
  functions at every push (`execP`) succeeds too, with the same result and the
  same parser memory, and the error stack stays well formed.

  `EOk E S`: `E` holds the caller's error stack with contents `S`.
  `EMv E S E' S'`: what the pushes in between did to it.
-/
import GlTF.C.Mono
import GlTF.C.Push
import GlTF.C.Proofs.ErrStack

namespace GlTF.C.Proofs.ErrLink
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Proofs GlTF.C.Proofs.ErrStack
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure EOk (E : EMem) (S : ES) : Prop where
  st : StackAt E.mem errBlockId 0 S
  /-- the buffer of `tg3__error_pushf` -/
  buf : ∃ b, E.mem fmtBlockId = some b ∧ b.length = 1024
  bn : fmtBlockId ∉ S.ids

def isErr (x : Nat × Nat) : Bool := x.1 == 2
def key (x : Ent) : Nat × Nat := (x.sev, x.code)

/-- What a sequence of pushes `new` did to the stack. -/
structure Pushed (S S' : ES) (new : List (Nat × Nat)) : Prop where
  /-- every push of severity "error" is counted -/
  errs : S'.errs = (S.errs + new.countP isErr) % 4294967296
  err : S'.err = if new.any isErr then 1 else S.err
  /-- entries are appended in order; one is missing only if there was no room -/
  log : ∃ kept, S'.log.map key = S.log.map key ++ kept ∧ kept.Sublist new

/-- `mv` ignores the buffer, whose contents are meaningless between pushes. -/
structure EMv (E : EMem) (S : ES) (E' : EMem) (S' : ES) : Prop where
  mv : Mv errBlockId 0 (E.mem.erase fmtBlockId) S (E'.mem.erase fmtBlockId) S'
  new : ∃ new, E'.log = E.log ++ new ∧ Pushed S S' new

theorem EMv.refl {E : EMem} {S : ES} (H : EOk E S) : EMv E S E S :=
  ⟨.refl, [], by simp, by have := H.st.errs32; simp; omega, by simp, [], by simp, .refl _⟩

theorem EMv.trans {E E1 E2 : EMem} {S S1 S2 : ES} (h1 : EMv E S E1 S1) (h2 : EMv E1 S1 E2 S2) (H : EOk E S) (H1 : EOk E1 S1) (H2 : EOk E2 S2) :
    EMv E S E2 S2 := by
  obtain ⟨n1, e1, p1⟩ := h1.new
  obtain ⟨n2, e2, p2⟩ := h2.new
  obtain ⟨k1, l1, s1⟩ := p1.log
  obtain ⟨k2, l2, s2⟩ := p2.log
  refine ⟨h1.mv.trans h2.mv H1.st.qn H2.st.qn H1.st.im H2.st.im H.st.qn H.st.im, n1 ++ n2, by simp [e1, e2], ?_, ?_, k1 ++ k2, by simp [l1, l2], s1.append s2⟩
  · rw [p2.errs, p1.errs, List.countP_append]; omega
  · rw [p2.err, p1.err, List.any_append]
    cases n1.any isErr <;> cases n2.any isErr <;> rfl

/-! ### The buffer -/

theorem Mem.erase_upd (m : Mem) (b : Nat) (x : Block) : (m.upd b x).erase b = m.erase b := by
  funext y; simp only [Mem.erase, Mem.upd]; split <;> simp_all

theorem at_erase {m : Mem} {q o b : Nat} {bs : Bytes} (h : q ≠ b) : At (m.erase b) q o bs ↔ At m q o bs := by
  simp only [At, Mem.erase, if_neg h]

theorem _root_.GlTF.C.Proofs.ErrStack.Mv.erase {m m' : Mem} {q d b : Nat} {S S' : ES} (h : Mv q d m S m' S') (hq : q ≠ b) (h1 : b ∉ S.ids) (h2 : b ∉ S'.ids) :
    Mv q d (m.erase b) S (m'.erase b) S' := by
  have ne : ∀ {l : List Nat} {x : Nat}, b ∉ l → x ∈ l → x ≠ b := fun h g e => h (e ▸ g)
  have mb : ∀ {x}, x ∈ S.msgs → x.b ≠ b := fun hx => ne h1 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, hx, rfl⟩)))
  refine ⟨fun x a1 a2 a3 a4 => ?_, fun x a1 a2 => ?_, fun x a1 a2 => ?_, fun o bs a1 a2 => ?_, h.pool, fun x hx o bs a1 a2 a3 => ?_⟩
  · simp only [Mem.erase]; split
    · rfl
    · exact h.other x a1 a2 a3 a4
  · simp only [Mem.erase, if_neg (ne h2 a1)]; exact h.fresh x a1 a2
  · simp only [Mem.erase, if_neg (ne h1 a1)]; exact h.freed x a1 a2
  · exact (at_erase hq).2 (h.rest o bs a1 ((at_erase hq).1 a2))
  · exact (at_erase (mb hx)).2 (h.text x hx o bs a1 a2 ((at_erase (mb hx)).1 a3))

/-- `tg3__format_error` writes the buffer. -/
theorem EOk.fmt {E : EMem} {S : ES} (H : EOk E S) (x : Bytes) : StackAt (E.mem.upd fmtBlockId x) errBlockId 0 S := by
  have hne : ∀ y ∈ S.ids, (E.mem.upd fmtBlockId x) y = E.mem y := fun y hy => by
    have : y ≠ fmtBlockId := fun e => H.bn (e ▸ hy)
    simp [Mem.upd, this]
  have h := H.st
  refine ⟨h.hd.eqm (by simp [Mem.upd, errBlockId, fmtBlockId]), h.err32, h.errs32, h.le, h.cap32, fun hc => ?_, h.chain.eqm fun y hy => hne _ (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, hy, rfl⟩))),
    h.nd, h.qm, h.im, ?_⟩
  · have e := hne S.ent (List.mem_append.2 (Or.inl (by simp [ES.eids, hc])))
    obtain ⟨a, ⟨blk, b1, b2⟩, c⟩ := h.ent hc
    exact ⟨a, ⟨blk, e.trans b1, b2⟩, c.eqm e⟩
  · obtain ⟨b, hb, _⟩ := H.buf
    exact h.inv.other (y := fmtBlockId) (fun y hy => by simp [Mem.upd, hy]) ⟨b, hb⟩ (by decide)

/-! ### One push -/

theorem runOn_ok {f : Nat} {vs : List Val} {h h' : Mem}
    (hx : ExS Gen.prog ⟨frameLocals (List.range vs.length) vs, h, false⟩ (.call none f ((List.range vs.length).map .var)) .normal ⟨frameLocals (List.range vs.length) vs, h', false⟩) :
    ∃ N, ∀ n, N ≤ n → runOn n f vs h = .ok h' := by
  obtain ⟨N, hN⟩ := hx
  exact ⟨N, fun n hn => by simp only [runOn, hN n hn, Res.bind_eq, Res.bind_ok]; rfl⟩

/-- Recording an entry, seen from outside. -/
theorem Pushed.of_rec {m : Mem} {S S1 S' : ES} {x : Ent} (R : Rec m S1 x S') (h1 : S1.log = S.log) (h2 : S1.err = S.err) (h3 : S1.errs = S.errs) (he : S.errs < 4294967296) :
    Pushed S S' [key x] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R.errs, h3]; by_cases h : x.sev = 2 <;> simp [h, isErr, key] <;> omega
  · rw [R.err, h2]; by_cases h : x.sev = 2 <;> simp [h, isErr, key]
  · rcases R.log with h | ⟨h, _⟩
    · exact ⟨[key x], by simp [h, h1], .refl _⟩
    · exact ⟨[], by simp [h, h1], List.nil_sublist _⟩

theorem fmt_new {m m' : Mem} {S S' : ES} {b : Block} (M : Mv errBlockId 0 m S m' S') (hb : m fmtBlockId = some b) (hn : fmtBlockId ∉ S.ids) :
    fmtBlockId ∉ S'.ids ∧ m' fmtBlockId = some b := by
  have h : fmtBlockId ∉ S'.ids := fun h => by have := M.fresh _ h hn; rw [hb] at this; cases this
  exact ⟨h, (M.other _ (by decide) (by decide) hn h).trans hb⟩

theorem ev6 {h : Mem} {a b c d e f : Val} : EvArgs Gen.prog ⟨frameLocals (List.range 6) [a, b, c, d, e, f], h, false⟩ ((List.range 6).map .var) [a, b, c, d, e, f] :=
  .cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))))

theorem ev7 {h : Mem} {a b c d e f g : Val} : EvArgs Gen.prog ⟨frameLocals (List.range 7) [a, b, c, d, e, f, g], h, false⟩ ((List.range 7).map .var) [a, b, c, d, e, f, g] :=
  .cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))))

theorem u32Arg_cases {v : Val} (h : u32Arg v = true) : ∃ n, v = .int IntTy.u32 n ∧ n < 4294967296 := by
  cases v with
  | int t n => simp [u32Arg] at h; exact ⟨n, by rw [h.1], h.2⟩
  | _ => simp [u32Arg] at h

/-- **One push.** For every `tg3__format_error` result, the C function runs without
    undefined behaviour and leaves a well-formed error stack. -/
theorem push_ok {E : EMem} {S : ES} {vs : List Val} (ω : Nat → Fmt) (H : EOk E S) (hs : sinkOk vs = true) :
    ∃ N E' S', (∀ n, N ≤ n → push ω n E vs = .ok E') ∧ EOk E' S' ∧ EMv E S E' S' := by
  obtain ⟨b0, hb0, hbl⟩ := H.buf
  unfold sinkOk at hs
  split at hs
  · rename_i es t s c msg path t' off
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hs
    obtain ⟨s, e, hs⟩ := u32Arg_cases h2; cases e
    obtain ⟨c, rfl, hc⟩ := u32Arg_cases h3
    rcases errArg_cases h1 with rfl | rfl
    · obtain ⟨N, hN⟩ := runOn_ok (vs := [.null, .int IntTy.u32 s, .int IntTy.u32 c, msg, path, .int IntTy.i64 off]) (record_null (m := E.mem) rfl ev6)
      refine ⟨N, ⟨E.mem, E.k + 1, E.log⟩, S, fun n hn => ?_, ⟨H.st, H.buf, H.bn⟩, ⟨(EMv.refl H).mv, (EMv.refl H).new⟩⟩
      simp only [push, hN n hn, Res.bind_eq, Res.bind_ok, keyOf, List.append_nil]; rfl
    · obtain ⟨m', S', hx, H', M, R⟩ := record_ok ⟨s, c, msg, path, off⟩ H.st hs hc (ev6 (h := E.mem))
      obtain ⟨N, hN⟩ := runOn_ok (vs := [.ptr errBlockId 0, .int IntTy.u32 s, .int IntTy.u32 c, msg, path, .int IntTy.i64 off]) hx
      obtain ⟨f1, f2⟩ := fmt_new M hb0 H.bn
      refine ⟨N, ⟨m', E.k + 1, E.log ++ [(s, c)]⟩, S', fun n hn => ?_, ⟨H', ⟨_, f2, hbl⟩, f1⟩, ⟨M.erase (by decide) H.bn f1, _, rfl, .of_rec R rfl rfl rfl H.st.errs32⟩⟩
      simp only [push, hN n hn, Res.bind_eq, Res.bind_ok, keyOf]; rfl
  · rename_i es a s c path f rest hne
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := hs
    obtain ⟨s, rfl, hs⟩ := u32Arg_cases h2
    obtain ⟨c, rfl, hc⟩ := u32Arg_cases h3
    have hp : ∀ n, push ω n E (es :: a :: .int IntTy.u32 s :: .int IntTy.u32 c :: path :: f :: rest) = (do
        let h ← runOn n 220 [es, .int IntTy.u32 s, .int IntTy.u32 c, path, .ptr fmtBlockId 0, .int IntTy.u64 1024, .int IntTy.i32 (ω E.k).ret] (E.mem.upd fmtBlockId (ω E.k).buf)
        pure ⟨h, E.k + 1, E.log ++ keyOf es (.int IntTy.u32 s) (.int IntTy.u32 c)⟩) := fun n => by
      cases a with
      | int t v => simp [isPtr] at h0
      | _ => simp only [push, hb0]
    have hup : (E.mem.upd fmtBlockId (ω E.k).buf) fmtBlockId = some (ω E.k).buf := by simp [Mem.upd]
    rcases errArg_cases h1 with rfl | rfl
    · obtain ⟨N, hN⟩ := runOn_ok (vs := [.null, .int IntTy.u32 s, .int IntTy.u32 c, path, .ptr fmtBlockId 0, .int IntTy.u64 1024, .int IntTy.i32 (ω E.k).ret])
        (record_text_null (m := E.mem.upd fmtBlockId (ω E.k).buf) rfl ev7)
      refine ⟨N, ⟨E.mem.upd fmtBlockId (ω E.k).buf, E.k + 1, E.log⟩, S, fun n hn => ?_, ⟨H.fmt _, ⟨_, hup, (ω E.k).buf_len⟩, H.bn⟩,
        ⟨by simp only [Mem.erase_upd]; exact .refl, (EMv.refl H).new⟩⟩
      rw [hp, hN n hn]; simp only [Res.bind_eq, Res.bind_ok, keyOf, List.append_nil]; rfl
    · have hat : At (E.mem.upd fmtBlockId (ω E.k).buf) fmtBlockId 0 (ω E.k).buf := ⟨_, hup, by simp, by simp⟩
      obtain ⟨m', S', m1, S1, msg, hx, H', M, e1, _, e3, e4, R, _⟩ := record_text_ok (H.fmt (ω E.k).buf) hat (ω E.k).buf_len (by omega) (by omega) (ω E.k).ret_lt (by omega)
        (by decide) H.bn (by decide) hs hc (path := path) (ev7 (h := E.mem.upd fmtBlockId (ω E.k).buf))
      obtain ⟨N, hN⟩ := runOn_ok (vs := [.ptr errBlockId 0, .int IntTy.u32 s, .int IntTy.u32 c, path, .ptr fmtBlockId 0, .int IntTy.u64 1024, .int IntTy.i32 (ω E.k).ret]) hx
      obtain ⟨f1, f2⟩ := fmt_new M hup H.bn
      refine ⟨N, ⟨m', E.k + 1, E.log ++ [(s, c)]⟩, S', fun n hn => ?_, ⟨H', ⟨_, f2, (ω E.k).buf_len⟩, f1⟩,
        ⟨by have := M.erase (by decide) H.bn f1; rwa [Mem.erase_upd] at this, _, rfl, .of_rec R e1 e3 e4 H.st.errs32⟩⟩
      rw [hp, hN n hn]; simp only [Res.bind_eq, Res.bind_ok, keyOf]; rfl
  · cases hs

/-! ### Whole programs -/

theorem Res.bind_inv {α β : Type} {x : Res α} {f : α → Res β} {v : β} (h : x.bind f = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | ub => cases h
  | timeout => cases h

/-- The result of `execP`, for all large enough fuel. -/
def Runs (p : Prog) (ω : Nat → Fmt) (s : State) (E : EMem) (S : ES) (st : Stmt) (o : Outcome) (s' : State) (E' : EMem) (S' : ES) : Prop :=
  (∃ N, ∀ n, N ≤ n → execP p ω n s E st = .ok (o, s', E')) ∧ EOk E' S' ∧ EMv E S E' S'

/-- The induction step for statements whose evaluator branch is unfolded by `h`. -/
theorem shiftP {p : Prog} {ω : Nat → Fmt} {s : State} {E : EMem} {st : Stmt} {r : Outcome × State × EMem} {N : Nat}
    (h : ∀ n, N ≤ n → execP p ω (n + 1) s E st = .ok r) : ∃ N, ∀ n, N ≤ n → execP p ω n s E st = .ok r :=
  ⟨N + 1, fun n hn => by obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact h k (by omega)⟩

/-- **The link.** Whatever `execStmt` computes, `execP` computes as well. -/
theorem link (p : Prog) (ω : Nat → Fmt) : ∀ n s st o s', execStmt p n s st = .ok (o, s') → ∀ E S, EOk E S →
    ∃ E' S', Runs p ω s E S st o s' E' S' := by
  intro n
  induction n with
  | zero => intro s st o s' h; simp only [execStmt] at h; cases h
  | succ n ih =>
    intro s st o s' h E S H
    cases st with
    | sink args =>
      simp only [execStmt, Res.bind_eq] at h
      obtain ⟨vs, h1, h⟩ := Res.bind_inv h
      obtain ⟨_, h2, h⟩ := Res.bind_inv h
      obtain ⟨_, h3, h⟩ := Res.bind_inv h
      cases h
      have hk : sinkOk vs = true := by
        cases hk : sinkOk vs with
        | true => rfl
        | false => rw [hk] at h3; cases h3
      obtain ⟨N, E', S', hN, H', M⟩ := push_ok ω H hk
      refine ⟨E', S', shiftP (N := max N n) fun k hk => ?_, H', M⟩
      simp only [execP, evalArgs_mono h1 (show n ≤ k by omega), h2, hN k (by omega), Res.bind_eq, Res.bind_ok]; rfl
    | call dst f args =>
      simp only [execStmt, Res.bind_eq] at h
      obtain ⟨vs, h1, h⟩ := Res.bind_inv h
      cases hf : p f with
      | none => rw [hf] at h; cases h
      | some fn =>
        rw [hf] at h
        simp only at h
        split at h
        · rename_i hl
          obtain ⟨⟨o1, s1⟩, h2, h⟩ := Res.bind_inv h
          obtain ⟨E', S', ⟨N, hN⟩, H', M⟩ := ih _ _ _ _ h2 E S H
          refine ⟨E', S', shiftP (N := max N n) fun k hk => ?_, H', M⟩
          simp only [execP, evalArgs_mono h1 (show n ≤ k by omega), hf, hl, if_true, hN k (by omega), Res.bind_eq, Res.bind_ok]
          cases o1 with
          | ret v => cases v <;> cases dst <;> simp_all
          | _ => cases dst <;> simp_all
        · cases h
    | seq a b =>
      simp only [execStmt, Res.bind_eq] at h
      obtain ⟨⟨o1, s1⟩, h1, h⟩ := Res.bind_inv h
      obtain ⟨E1, S1, ⟨N1, hN1⟩, H1, M1⟩ := ih _ _ _ _ h1 E S H
      by_cases ho : o1 = .normal
      · subst ho
        obtain ⟨E2, S2, ⟨N2, hN2⟩, H2, M2⟩ := ih _ _ _ _ h E1 S1 H1
        refine ⟨E2, S2, shiftP (N := max N1 N2) fun k hk => ?_, H2, M1.trans M2 H H1 H2⟩
        simp only [execP, hN1 k (by omega), hN2 k (by omega), Res.bind_eq, Res.bind_ok]
      · refine ⟨E1, S1, shiftP (N := N1) fun k hk => ?_, H1, M1⟩
        simp only [execP, hN1 k (by omega), Res.bind_eq, Res.bind_ok]
        cases o1 <;> simp_all
    | ite c a b =>
      simp only [execStmt, Res.bind_eq] at h
      obtain ⟨vc, h1, h⟩ := Res.bind_inv h
      obtain ⟨bc, h2, h⟩ := Res.bind_inv h
      have hx : execStmt p n s (if bc then a else b) = .ok (o, s') := by cases bc <;> exact h
      obtain ⟨E', S', ⟨N, hN⟩, H', M⟩ := ih _ _ _ _ hx E S H
      refine ⟨E', S', shiftP (N := max N n) fun k hk => ?_, H', M⟩
      simp only [execP, evalExpr_mono h1 (show n ≤ k by omega), h2, Res.bind_eq, Res.bind_ok]
      have := hN k (by omega)
      cases bc <;> exact this
    | loop a b =>
      simp only [execStmt, Res.bind_eq] at h
      obtain ⟨⟨o1, s1⟩, h1, h⟩ := Res.bind_inv h
      obtain ⟨E1, S1, ⟨N1, hN1⟩, H1, M1⟩ := ih _ _ _ _ h1 E S H
      have go : ((execStmt p n s1 b).bind fun x => match x.1 with | .normal => execStmt p n x.2 (.loop a b) | _ => .ub) = .ok (o, s') → (o1 = .normal ∨ o1 = .cont) →
          ∃ E' S', Runs p ω s E S (.loop a b) o s' E' S' := by
        intro h ho
        obtain ⟨⟨o2, s2⟩, h2, h⟩ := Res.bind_inv h
        obtain ⟨E2, S2, ⟨N2, hN2⟩, H2, M2⟩ := ih _ _ _ _ h2 E1 S1 H1
        cases o2 with
        | normal =>
          obtain ⟨E3, S3, ⟨N3, hN3⟩, H3, M3⟩ := ih _ _ _ _ h E2 S2 H2
          refine ⟨E3, S3, shiftP (N := max N1 (max N2 N3)) fun k hk => ?_, H3, (M1.trans M2 H H1 H2).trans M3 H H2 H3⟩
          rcases ho with rfl | rfl <;>
            simp only [execP, hN1 k (by omega), hN2 k (by omega), hN3 k (by omega), Res.bind_eq, Res.bind_ok]
        | _ => cases h
      cases o1 with
      | normal => exact go h (Or.inl rfl)
      | cont => exact go h (Or.inr rfl)
      | brk =>
        cases h
        refine ⟨E1, S1, shiftP (N := N1) fun k hk => ?_, H1, M1⟩
        simp only [execP, hN1 k (by omega), Res.bind_eq, Res.bind_ok]; rfl
      | ret v =>
        cases h
        refine ⟨E1, S1, shiftP (N := N1) fun k hk => ?_, H1, M1⟩
        simp only [execP, hN1 k (by omega), Res.bind_eq, Res.bind_ok]; rfl
    | _ =>
      refine ⟨E, S, shiftP (N := n) fun k hk => ?_, H, .refl H⟩
      simp only [execP, execStmt_mono h (show n + 1 ≤ k + 1 by omega), Res.bind_eq, Res.bind_ok]; rfl

/-- The same for the relation the parser proofs use. -/
theorem _root_.GlTF.C.ExS.reported {p : Prog} {s s' : State} {st : Stmt} {o : Outcome} (h : ExS p s st o s') (ω : Nat → Fmt)
    {E : EMem} {S : ES} (H : EOk E S) : ∃ E' S', Runs p ω s E S st o s' E' S' := by
  obtain ⟨K, h⟩ := h
  exact link p ω K _ _ _ _ (h K (Nat.le_refl _)) E S H

end GlTF.C.Proofs.ErrLink
