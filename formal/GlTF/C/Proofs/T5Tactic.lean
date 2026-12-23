/-
  T5: `norm_run r` evaluates the list of known members in the type of a
  hypothesis `r : World.Run ..`, so that later lookups in it stay cheap.
-/
import Lean
import GlTF.C.Proofs.T5Obj

namespace GlTF.C.Proofs.T5Tactic
open Lean Meta Elab Tactic

/-- A literal, if `e` evaluates to one. -/
def natLit (e : Lean.Expr) : MetaM Lean.Expr := do
  let e' ← whnf e
  if e'.isRawNatLit then return mkNatLit e'.rawNatLit?.get! else return e'

partial def normList (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    let hd ← if hd.isAppOfArity ``World.Fd.mk 3 then
        pure (mkApp3 hd.getAppFn (← natLit (hd.getArg! 0)) (← natLit (hd.getArg! 1)) (hd.getArg! 2).headBeta)
      else pure hd
    return mkApp3 e.getAppFn (e.getArg! 0) hd (← normList (e.getArg! 2))
  else return e

elab "norm_run " h:ident : tactic => withMainContext do
  let fv ← getFVarId h
  let ty ← instantiateMVars (← fv.getType)
  let args := ty.getAppArgs
  let some i := args.findIdx? fun a => a.isAppOf ``List.cons || a.isAppOf ``World.cutFd || a.isAppOf ``HAppend.hAppend
    | return
  let F ← normList args[i]!
  let ty' := mkAppN ty.getAppFn (args.set! i F)
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq fv ty']

end GlTF.C.Proofs.T5Tactic
