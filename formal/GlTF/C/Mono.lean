/-
  More fuel never changes a MiniC result.
-/
import GlTF.C.Logic

namespace GlTF.C
set_option linter.unusedSimpArgs false

/-- `y` gives the same result as `x` whenever `x` succeeds. -/
def Res.Le {α : Type} (x y : Res α) : Prop := ∀ v, x = .ok v → y = .ok v

theorem Res.Le.refl {α : Type} (x : Res α) : Res.Le x x := fun _ h => h

theorem Res.Le.bind {α β : Type} {x y : Res α} {f g : α → Res β} (h : Res.Le x y) (h' : ∀ a, Res.Le (f a) (g a)) :
    Res.Le (x.bind f) (y.bind g) := by
  intro v hv
  cases x with
  | ok a => rw [h a rfl]; exact h' a v hv
  | ub => cases hv
  | timeout => cases hv

/-- One more unit of fuel, for all three evaluators. -/
theorem eval_succ (p : Prog) : ∀ n,
    (∀ s e, Res.Le (evalExpr p n s e) (evalExpr p (n + 1) s e)) ∧
    (∀ s es, Res.Le (evalArgs p n s es) (evalArgs p (n + 1) s es)) ∧
    (∀ s st, Res.Le (execStmt p n s st) (execStmt p (n + 1) s st)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun s e v h => ?_, fun s e v h => ?_, fun s e v h => ?_⟩
    · simp only [evalExpr] at h; cases h
    · simp only [evalArgs] at h; cases h
    · simp only [execStmt] at h; cases h
  | succ n ih =>
    obtain ⟨ihE, ihA, ihS⟩ := ih
    refine ⟨fun s e => ?_, fun s es => ?_, fun s st => ?_⟩
    · cases e <;> simp only [evalExpr, Res.bind_eq]
      all_goals repeat' first
        | exact Res.Le.refl _
        | exact ihE _ _
        | exact ihA _ _
        | exact ihS _ _
        | refine Res.Le.bind ?_ fun _ => ?_
        | split
    · cases es <;> simp only [evalArgs, Res.bind_eq]
      all_goals repeat' first
        | exact Res.Le.refl _
        | exact ihE _ _
        | exact ihA _ _
        | refine Res.Le.bind ?_ fun _ => ?_
    · cases st <;> simp only [execStmt, Res.bind_eq]
      all_goals repeat' first
        | exact Res.Le.refl _
        | exact ihE _ _
        | exact ihA _ _
        | exact ihS _ _
        | refine Res.Le.bind ?_ fun _ => ?_
        | split

theorem evalExpr_mono {p : Prog} {n k : Nat} {s : State} {e : Expr} {v : Val} (h : evalExpr p n s e = .ok v) (hk : n ≤ k) :
    evalExpr p k s e = .ok v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact (eval_succ p _).1 s e v ih

theorem evalArgs_mono {p : Prog} {n k : Nat} {s : State} {es : List Expr} {vs : List Val} (h : evalArgs p n s es = .ok vs) (hk : n ≤ k) :
    evalArgs p k s es = .ok vs := by
  induction hk with
  | refl => exact h
  | step _ ih => exact (eval_succ p _).2.1 s es vs ih

theorem execStmt_mono {p : Prog} {n k : Nat} {s : State} {st : Stmt} {r : Outcome × State} (h : execStmt p n s st = .ok r) (hk : n ≤ k) :
    execStmt p k s st = .ok r := by
  induction hk with
  | refl => exact h
  | step _ ih => exact (eval_succ p _).2.2 s st r ih

theorem EvE.of_ok {p : Prog} {n : Nat} {s : State} {e : Expr} {v : Val} (h : evalExpr p n s e = .ok v) : EvE p s e v :=
  ⟨n, fun _ hk => evalExpr_mono h hk⟩

theorem EvArgs.of_ok {p : Prog} {n : Nat} {s : State} {es : List Expr} {vs : List Val} (h : evalArgs p n s es = .ok vs) : EvArgs p s es vs :=
  ⟨n, fun _ hk => evalArgs_mono h hk⟩

theorem ExS.of_ok {p : Prog} {n : Nat} {s s' : State} {st : Stmt} {o : Outcome} (h : execStmt p n s st = .ok (o, s')) : ExS p s st o s' :=
  ⟨n, fun _ hk => execStmt_mono h hk⟩

end GlTF.C
