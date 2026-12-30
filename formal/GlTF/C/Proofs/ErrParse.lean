/-
  The three parse functions with real error reporting: the T6 theorems, run
  through `ErrLink`. In each, `E` holds the caller's error stack (contents
  `S`) and `ω` gives the results of `tg3__format_error`.
-/
import GlTF.C.Proofs.ErrLink

namespace GlTF.C.Proofs.ErrLink
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Proofs GlTF.C.Proofs.ErrStack
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {m : Mem} {q qo : Nat} {lc : Locals} {args : List Expr}

/-- **`tg3_parse`** -/
theorem json_core_reported {cb db wb ib jo jl bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts} (ω : Nat → Fmt) {E : EMem} {S : ES} (H : EOk E S)
    (V : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (hj : jo + jl ≤ inp.length) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr q qo, ev, .ptr ib jo, .int IntTy.u64 jl, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m' E' S', Runs Gen.prog ω ⟨lc, m, false⟩ E S (.call (some i) 214 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ E' S' ∧
      CorePost P [cb, db, wb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => Parsed m' q qo (valueSlice inp jo (jo + jl)) P dir sc none) := by
  obtain ⟨r, m', hx, h⟩ := json_core_ok (i := i) V hj herr ha
  obtain ⟨E', S', R⟩ := hx.reported ω H
  exact ⟨r, m', E', S', R, h⟩

/-- **`tg3_parse_glb`** -/
theorem glb_core_reported {cb db wb fb ib bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts} (ω : Nat → Fmt) {E : EMem} {S : ES} (H : EOk E S)
    (V : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (F : FrameArg m fb cb db wb q ib opv bv P) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m' E' S', Runs Gen.prog ω ⟨lc, m, false⟩ E S (.call (some i) 215 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ E' S' ∧
      CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedGlb m' q qo ib inp P dir sc) := by
  obtain ⟨r, m', hx, h⟩ := glb_core_ok (i := i) V F herr ha
  obtain ⟨E', S', R⟩ := hx.reported ω H
  exact ⟨r, m', E', S', R, h⟩

/-- **`tg3_parse_auto`** -/
theorem auto_core_reported {cb db wb fb ib bl i : Nat} {inp dir sc : Bytes} {opv ev bv : Val} {P : POpts} (ω : Nat → Fmt) {E : EMem} {S : ES} (H : EOk E S)
    (V : Env6 m cb db wb q qo ib inp opv P bv bl dir sc) (F : FrameArg m fb cb db wb q ib opv bv P) (herr : errArg ev = true)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb 0, .ptr db 0, .ptr wb 0, .ptr fb 0, .ptr q qo, ev, .ptr ib 0, .int IntTy.u64 inp.length, bv, .int IntTy.u32 bl, opv]) :
    ∃ r m' E' S', Runs Gen.prog ω ⟨lc, m, false⟩ E S (.call (some i) 216 args) .normal ⟨lc.upd i (.int IntTy.u32 r), m', false⟩ E' S' ∧
      CorePost P [cb, db, wb, fb, allocMetaBlockId, extBlockId] m m' q qo r (fun m' => ParsedAuto m' q qo ib inp P dir sc) := by
  obtain ⟨r, m', hx, h⟩ := auto_core_ok (i := i) V F herr ha
  obtain ⟨E', S', R⟩ := hx.reported ω H
  exact ⟨r, m', E', S', R, h⟩

/-! ### Afterwards -/

/-- `tg3_error_stack_free` after any run that started with an empty stack: it
    succeeds, and every block that was not there before is released (the stack
    itself, the allocator's bookkeeping and the buffer aside). -/
theorem free_after {E E' : EMem} {S' : ES} (M : EMv E .empty E' S') (H : EOk E' S') (ha : EvArgs Gen.prog ⟨lc, E'.mem, false⟩ args [.ptr errBlockId 0]) :
    ∃ h, ExS Gen.prog ⟨lc, E'.mem, false⟩ (.call none 222 args) .normal ⟨lc, h, false⟩ ∧ StackAt h errBlockId 0 .empty ∧
      ∀ x, x ≠ errBlockId → x ≠ allocMetaBlockId → x ≠ fmtBlockId → h x = E.mem x := by
  obtain ⟨h, x, H', k1, k2, _⟩ := free_ok H.st ha
  refine ⟨h, x, H', fun y h1 h2 h3 => ?_⟩
  have e : ∀ {m : Mem}, (m.erase fmtBlockId) y = m y := fun {m} => by simp only [Mem.erase]; exact ite_eq_right h3
  have hn : y ∉ ES.empty.ids := fun h => by simp [ES.ids, ES.eids, ES.empty] at h
  by_cases h : y ∈ S'.ids
  · have := M.mv.fresh y h hn; rw [e] at this; rw [k1 y h, this]
  · have := M.mv.other y h1 h2 hn h; rw [e, e] at this; rw [k2 y h1 h, this]

/-! ### The assumption can be met -/

/-- An error stack that was only initialised, a buffer full of garbage, and an
    allocator with `rm` bytes. -/
def callerErr (rm : Nat) : Mem := fun b =>
  if b = errBlockId then some (List.replicate 32 0)
  else if b = fmtBlockId then some (List.replicate 1024 0x11)
  else if b = allocMetaBlockId then some (encodeLE 8 5000 ++ encodeLE 8 rm)
  else none

theorem callerErr_ok {rm : Nat} (hr : rm < 18446744073709551616) : EOk ⟨callerErr rm, 0, []⟩ .empty := by
  refine ⟨empty_at ⟨_, rfl, by simp, fun i _ h => ?_⟩ (by decide) ⟨5000, rm, ?_, by omega, fun k h1 h2 => ?_⟩, ⟨_, rfl, List.length_replicate ..⟩, by simp [ES.ids, ES.eids, ES.empty]⟩
  · rw [List.getElem?_replicate, ite_eq_left (by omega)]
  · simp [readAllocMeta, callerErr, allocMetaBlockId, errBlockId, fmtBlockId, List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, decodeLE_encodeLE, Nat.mod_eq_of_lt hr]
  · show callerErr rm k = none
    unfold callerErr errBlockId fmtBlockId
    repeat rw [ite_eq_right (by omega)]

end GlTF.C.Proofs.ErrLink
