/-
  Syntactic frame rule for MiniC: a statement that never assigns local `j`
  (neither by `.set j _` nor as the destination of a statement-level call)
  leaves local `j` unchanged.
-/
import GlTF.C.Logic

namespace GlTF.C
set_option linter.unusedSimpArgs false

/-- `st` may assign local `j`. -/
def Stmt.writes (j : Nat) : Stmt → Bool
  | .set i _ => i == j
  | .call dst _ _ => dst == some j
  | .callS dst _ _ => dst == some j
  | .alloc dst _ => dst == some j
  | .ext _ dst _ => dst == some j
  | .seq a b => a.writes j || b.writes j
  | .ite _ a b => a.writes j || b.writes j
  | .loop b s => b.writes j || s.writes j
  | _ => false

theorem execStmt_frame (p : Prog) (j : Nat) :
    ∀ (n : Nat) (s : State) (st : Stmt) (o : Outcome) (s' : State),
      st.writes j = false → execStmt p n s st = .ok (o, s') →
      s'.locals j = s.locals j := by
  intro n
  induction n with
  | zero => intro s st o s' _ h; simp [execStmt] at h
  | succ fuel ih =>
    intro s st o s' hw h
    cases st with
    | skip => simp [execStmt] at h; obtain ⟨-, rfl⟩ := h; rfl
    | set i e =>
      simp only [execStmt] at h
      simp only [Stmt.writes] at hw
      have hij : i ≠ j := by intro e; subst e; simp at hw
      cases hv : evalExpr p fuel s e <;> rw [hv] at h <;>
        simp [bind, Res.bind, pure] at h
      obtain ⟨-, rfl⟩ := h
      simp [Locals.upd, Ne.symm hij]
    | store ty a e =>
      simp only [execStmt] at h
      cases h1 : evalExpr p fuel s a <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      cases h2 : evalExpr p fuel s e <;> rw [h2] at h <;>
        simp [bind, Res.bind] at h
      cases hro : s.ro <;> simp [hro, guard, failure, bind, Res.bind] at h
      all_goals first
        | (cases h3 : store s.mem ty _ _ <;> rw [h3] at h <;>
            simp [bind, Res.bind, pure] at h; obtain ⟨-, rfl⟩ := h; rfl)
        | skip
    | eval e =>
      simp only [execStmt] at h
      cases h1 : evalExpr p fuel s e <;> rw [h1] at h <;>
        simp [bind, Res.bind, pure] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | call dst f args =>
      simp only [execStmt] at h
      simp only [Stmt.writes] at hw
      cases h1 : evalArgs p fuel s args <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i vs
      cases hf : p f <;> rw [hf] at h <;> simp at h
      rename_i fn
      split at h
      · cases h2 : execStmt p fuel ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body
          <;> rw [h2] at h <;> simp [bind, Res.bind] at h
        rename_i r
        obtain ⟨o1, s1⟩ := r
        simp only at h
        split at h <;> simp [pure] at h <;> obtain ⟨-, rfl⟩ := h
        all_goals first
          | rfl
          | (rename_i d
             have hdj : d ≠ j := by intro e; subst e; simp at hw
             simp [Locals.upd, Ne.symm hdj])
      · simp at h
    | callS dst f args =>
      simp only [execStmt, restoredState] at h
      simp only [Stmt.writes] at hw
      cases h1 : evalArgs p fuel s args <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i vs
      cases hf : p f <;> rw [hf] at h <;> simp at h
      rename_i fn
      split at h
      · cases h2 : execStmt p fuel ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body
          <;> rw [h2] at h <;> simp [bind, Res.bind] at h
        rename_i r
        obtain ⟨o1, s1⟩ := r
        simp only at h
        split at h <;> simp [pure] at h <;> obtain ⟨-, rfl⟩ := h
        all_goals first
          | rfl
          | (rename_i d
             have hdj : d ≠ j := by intro e; subst e; simp at hw
             simp [Locals.upd, Ne.symm hdj])
      · simp at h
    | alloc dst e =>
      simp only [execStmt] at h
      simp only [Stmt.writes] at hw
      cases h1 : evalExpr p fuel s e <;> rw [h1] at h <;>
        simp [bind, Res.bind, pure] at h
      rename_i v
      cases v with
      | int t n =>
        simp only [bind, Res.bind, pure] at h
        cases hs : allocStep s.mem n <;> rw [hs] at h <;>
          simp [bind, Res.bind, pure] at h
        rename_i p1
        obtain ⟨oid, m1⟩ := p1
        cases dst with
        | none =>
          simp [pure] at h
          obtain ⟨-, rfl⟩ := h; rfl
        | some d =>
          have hdj : d ≠ j := by
            intro he; apply Bool.false_ne_true; rw [← hw]; simp [he]
          simp [pure] at h
          obtain ⟨-, rfl⟩ := h
          simp [Locals.upd, Ne.symm hdj]
      | _ => simp at h
    | ext k dst args =>
      simp only [execStmt] at h
      simp only [Stmt.writes] at hw
      cases h1 : evalArgs p fuel s args <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i vs
      cases hro : s.ro <;> simp [hro, guard, failure, bind, Res.bind] at h
      cases h2 : extStep k s.mem vs <;> rw [h2] at h <;> simp [bind, Res.bind] at h
      cases dst with
      | none => simp [pure] at h; obtain ⟨-, rfl⟩ := h; rfl
      | some d =>
        have hdj : d ≠ j := by intro e; subst e; simp at hw
        simp [pure] at h; obtain ⟨-, rfl⟩ := h
        simp [Locals.upd, Ne.symm hdj]
    | sink args =>
      simp only [execStmt] at h
      cases h1 : evalArgs p fuel s args <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i vs
      cases hro : s.ro <;> cases hk : sinkOk vs <;> simp [hro, hk, guard, failure, bind, Res.bind, pure] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | memcpy de se ne =>
      simp only [execStmt] at h
      cases h1 : evalExpr p fuel s de <;> rw [h1] at h <;> simp [bind, Res.bind] at h
      cases h2 : evalExpr p fuel s se <;> rw [h2] at h <;> simp [bind, Res.bind] at h
      cases h3 : evalExpr p fuel s ne <;> rw [h3] at h <;> simp [bind, Res.bind] at h
      cases hro : s.ro <;> simp [hro, guard, failure, bind, Res.bind] at h
      split at h <;> try simp at h
      cases h4 : memcpyMem s.mem _ _ _ <;> rw [h4] at h <;> simp [bind, Res.bind, pure] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | free pe se =>
      simp only [execStmt] at h
      cases h1 : evalExpr p fuel s pe <;> rw [h1] at h <;> simp [bind, Res.bind] at h
      cases h2 : evalExpr p fuel s se <;> rw [h2] at h <;> simp [bind, Res.bind] at h
      cases hro : s.ro <;> simp [hro, guard, failure, bind, Res.bind] at h
      split at h <;> try simp at h
      split at h <;> try simp at h
      split at h <;> try simp at h
      split at h <;> simp [pure] at h
      obtain ⟨-, rfl⟩ := h; rfl
    | freeAny pe =>
      simp only [execStmt] at h
      cases h1 : evalExpr p fuel s pe <;> rw [h1] at h <;> simp [bind, Res.bind] at h
      rename_i pv
      cases hro : s.ro <;> simp [hro, guard, failure, bind, Res.bind] at h
      cases pv with
      | null =>
        simp [pure] at h
        obtain ⟨-, rfl⟩ := h; rfl
      | int _ _ => simp at h
      | f64 _ => simp at h
      | ptr b o =>
        cases o with
        | succ _ => simp at h
        | zero =>
          by_cases hb : b = allocMetaBlockId
          · simp [hb] at h
          · simp [hb] at h
            cases hm : s.mem b with
            | none => simp [hm] at h
            | some blk =>
              simp [hm, pure] at h
              obtain ⟨-, rfl⟩ := h; rfl
    | seq a b =>
      simp only [execStmt] at h
      simp only [Stmt.writes, Bool.or_eq_false_iff] at hw
      cases h1 : execStmt p fuel s a <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i r
      obtain ⟨o1, s1⟩ := r
      have e1 := ih s a o1 s1 hw.1 h1
      simp only at h
      cases o1 <;> simp [pure] at h
      · rw [ih s1 b o s' hw.2 h, e1]
      all_goals (obtain ⟨-, rfl⟩ := h; exact e1)
    | ite c a b =>
      simp only [execStmt] at h
      simp only [Stmt.writes, Bool.or_eq_false_iff] at hw
      cases h1 : evalExpr p fuel s c <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i vc
      cases h2 : truthy vc <;> rw [h2] at h <;> simp [bind, Res.bind] at h
      rename_i bc
      cases bc <;> simp at h
      · exact ih s b o s' hw.2 h
      · exact ih s a o s' hw.1 h
    | loop body step =>
      simp only [execStmt] at h
      have hw' := hw
      simp only [Stmt.writes, Bool.or_eq_false_iff] at hw
      cases h1 : execStmt p fuel s body <;> rw [h1] at h <;>
        simp [bind, Res.bind] at h
      rename_i r
      obtain ⟨o1, s1⟩ := r
      have e1 := ih s body o1 s1 hw.1 h1
      simp only at h
      cases o1 <;> simp [pure] at h
      all_goals first
        | (obtain ⟨-, rfl⟩ := h; exact e1)
        | (cases h2 : execStmt p fuel s1 step <;> rw [h2] at h <;>
            simp [bind, Res.bind] at h
           rename_i r2
           obtain ⟨o2, s2⟩ := r2
           have e2 := ih s1 step o2 s2 hw.2 h2
           cases o2 <;> simp at h
           rw [ih s2 _ o s' hw' h, e2, e1])
    | brk => simp [execStmt] at h; obtain ⟨-, rfl⟩ := h; rfl
    | cont => simp [execStmt] at h; obtain ⟨-, rfl⟩ := h; rfl
    | ret e =>
      cases e with
      | none => simp [execStmt] at h; obtain ⟨-, rfl⟩ := h; rfl
      | some e =>
        simp only [execStmt] at h
        cases h1 : evalExpr p fuel s e <;> rw [h1] at h <;>
          simp [bind, Res.bind, pure] at h
        obtain ⟨-, rfl⟩ := h; rfl

/-- Frame rule for `ExS`. -/
theorem ExS.frame {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (j : Nat) (hw : st.writes j = false) (h : ExS p s st o s') :
    s'.locals j = s.locals j := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_frame p j K s st o s' hw (hK K (Nat.le_refl K))

end GlTF.C
