/-
  MiniC with real error reporting.

  `execStmt` gives `.sink` no effect. `execP` is the same evaluator, except
  that at a `.sink` it calls the C function behind it, on the memory `h` that
  holds the caller's error stack:

    tg3__error_push(es, ...)    runs `tg3__error_record`;
    tg3__error_pushf(es, ...)   lets `tg3__format_error` fill its 1024-byte buffer and
                                runs `tg3__error_record_text`.

  `tg3__format_error` is not modelled: the bytes it leaves and the number it returns
  come from an arbitrary `Fmt`, one per push. The proofs hold for all of them.

  The parser's memory and `h` are separate, each with its own allocator state.
-/
import GlTF.C.Gen

namespace GlTF.C

/-- What one call of `tg3__format_error(buf, 1024, ...)` did. -/
structure Fmt where
  buf : Block
  ret : Nat
  buf_len : buf.length = 1024
  ret_lt : ret < 4294967296

/-- The buffer `buf[1024]` of `tg3__error_pushf`. -/
def fmtBlockId : Nat := 4098

/-- The error reports so far: the memory of the error stack, the number of
    pushes, and the severity and code of each push onto an actual stack (one
    that is not null). `log` is bookkeeping; the C code does not see it. -/
structure EMem where
  mem : Mem
  k : Nat
  log : List (Nat × Nat)

def keyOf : Val → Val → Val → List (Nat × Nat)
  | .ptr _ _, .int _ s, .int _ c => [(s, c)]
  | _, _, _ => []

/-- Run C function `f` on argument values `vs` in memory `h`. -/
def runOn (n : Nat) (f : Nat) (vs : List Val) (h : Mem) : Res Mem := do
  let (_, s) ← execStmt Gen.prog n ⟨frameLocals (List.range vs.length) vs, h, false⟩ (.call none f ((List.range vs.length).map .var))
  pure s.mem

/-- One push. The case split is the one of `sinkOk`. -/
def push (ω : Nat → Fmt) (n : Nat) (E : EMem) : List Val → Res EMem
  | es :: .int t s :: c :: msg :: path :: [off] => do
    let h ← runOn n 219 [es, .int t s, c, msg, path, off] E.mem
    pure ⟨h, E.k + 1, E.log ++ keyOf es (.int t s) c⟩
  | es :: _ :: s :: c :: path :: _ :: _ =>
    match E.mem fmtBlockId with
    | none => .ub
    | some _ => do
      let h ← runOn n 220 [es, s, c, path, .ptr fmtBlockId 0, .int IntTy.u64 1024, .int IntTy.i32 (ω E.k).ret]
        (E.mem.upd fmtBlockId (ω E.k).buf)
      pure ⟨h, E.k + 1, E.log ++ keyOf es s c⟩
  | _ => .ub

/-- `execStmt` with real error reporting. Only statements that can contain a
    `.sink` need a case of their own; calls inside expressions are read-only,
    where a `.sink` is not allowed. -/
def execP (p : Prog) (ω : Nat → Fmt) : Nat → State → EMem → Stmt → Res (Outcome × State × EMem)
  | 0, _, _, _ => .timeout
  | n + 1, s, E, st =>
    match st with
    | .sink args => do
      let vs ← evalArgs p n s args
      guard (!s.ro)
      let E' ← push ω n E vs
      pure (.normal, s, E')
    | .call dst f args => do
      let vs ← evalArgs p n s args
      match p f with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then do
          let (o, s', E') ← execP p ω n ⟨frameLocals fn.params vs, s.mem, s.ro⟩ E fn.body
          let s2 : State := { s with mem := s'.mem }
          match o, dst with
          | .ret (some v), some d => pure (.normal, { s2 with locals := s2.locals.upd d v }, E')
          | .ret _, none => pure (.normal, s2, E')
          | .normal, none => pure (.normal, s2, E')
          | _, _ => .ub
        else .ub
    | .seq a b => do
      let (o, s1, E1) ← execP p ω n s E a
      match o with
      | .normal => execP p ω n s1 E1 b
      | o => pure (o, s1, E1)
    | .ite c a b => do
      let vc ← evalExpr p n s c
      let bc ← truthy vc
      if bc then execP p ω n s E a else execP p ω n s E b
    | .loop body step => do
      let (o, s1, E1) ← execP p ω n s E body
      match o with
      | .brk => pure (.normal, s1, E1)
      | .ret v => pure (.ret v, s1, E1)
      | .normal | .cont => do
        let (o2, s2, E2) ← execP p ω n s1 E1 step
        match o2 with
        | .normal => execP p ω n s2 E2 (.loop body step)
        | _ => .ub
    | st => do
      let (o, s') ← execStmt p (n + 1) s st
      pure (o, s', E)

end GlTF.C
