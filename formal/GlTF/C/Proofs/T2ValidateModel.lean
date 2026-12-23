/-
  `tg3__validate_model`, the real translated wrapper.

  It computes the verified verdict `tg3__validate_code`, then runs the three
  diagnostic-reporting passes (`tg3__validate_indices`,
  `tg3__validate_resources`, `tg3__validate_spec`) and returns the verdict.

  `validate_model_correct`: from a parse context whose options encode `o`
  and a model laid out as `mo`, the wrapper terminates without UB, leaves
  the modelled memory unchanged and returns `Validate.validate o mo`.  The
  reporting passes are proved, not assumed (T2IndicesReport,
  T2ResourcesReport, T2SpecReport); only the diagnostic text their sinks
  push is outside the model.
-/
import GlTF.C.Proofs.T2ResourcesReport

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The parse context's options (at `ctx + 16`) encode `o`: the two
    `validate_*` ints are nonzero exactly when the flag is set, and
    `strictness` equals `TG3_STRICT` (1) exactly when `o` is strict. -/
def OptsAt (m : Mem) (cb cq : Nat) (o : Validate.Options) : Prop :=
  ∃ cblk, m cb = some cblk ∧ cq + 16 + 224 ≤ cblk.length ∧
    (∃ n, n < 4294967296 ∧ List.take 4 (List.drop (cq + 16 + 216) cblk) = encodeLE 4 n ∧
      decide (n ≠ 0) = o.validateIndices) ∧
    (∃ n, n < 4294967296 ∧ List.take 4 (List.drop (cq + 16 + 220) cblk) = encodeLE 4 n ∧
      decide (n ≠ 0) = o.validateRanges) ∧
    (∃ n, n < 4294967296 ∧ List.take 4 (List.drop (cq + 16 + 4) cblk) = encodeLE 4 n ∧
      decide (n = 1) = (o.strictness == .strict))

theorem vm_body_eq : Gen.tg3__validate_model.body =
    .seq (.set 2 (.cast IntTy.u32 (.call 51 [(.var 1),
        (.cond (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 216))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))),
        (.cond (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 220))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))),
        (.cond (.bin .eq (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 4)))
            (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))])))
    (.seq (.ite (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 216))
        (.call none 64 [(.var 0), (.var 1)]) .skip)
    (.seq (.ite (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 220))
        (.call none 66 [(.var 0), (.var 1)]) .skip)
    (.seq (.call none 58 [(.var 0), (.var 1)])
      (.ret (some (.var 2)))))) := rfl

theorem castCode (c : Validate.Code) :
    evalCast IntTy.u32 (.int IntTy.i32 (Code.toC c)) = .ok (.int IntTy.u32 (Code.toC c)) := by
  cases c <;> rfl

theorem evOptField {lc : Locals} {m : Mem} {rr : Bool} {cb cq : Nat} {cblk : Block}
    (h0 : lc 0 = some (.ptr cb cq)) (hm : m cb = some cblk) (o : Nat)
    (hl : cq + 16 + o + 4 ≤ cblk.length) (t : IntTy) (ht : t.width / 8 = 4)
    {n : Nat} (hn : n < 4294967296) (he : List.take 4 (List.drop (cq + 16 + o) cblk) = encodeLE 4 n) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.load (.int t) (.field (.field (.var 0) 16) o)) (.int t n) := by
  have hf : EvE Gen.prog ⟨lc, m, rr⟩ (.field (.field (.var 0) 16) o) (.ptr cb (cq + 16 + o)) :=
    EvE.field (EvE.field (r := .ptr cb (cq + 16)) (EvE.var h0) (by simp [ptrAddN, hm]; omega))
      (by simp [ptrAddN, hm]; omega)
  exact evLoadIntAt lc m rr _ cb (cq + 16 + o) cblk t 4 n hf ht hm hl
    (by rw [show (256 : Nat) ^ 4 = 4294967296 from rfl]; exact hn) he

theorem evFlagCond {lc : Locals} {m : Mem} {rr : Bool} {c : Expr} {n : Nat}
    (hc : EvE Gen.prog ⟨lc, m, rr⟩ c (.int IntTy.i32 n)) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.cond c (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 (flagNat (decide (n ≠ 0)))) := by
  by_cases h : n = 0
  · subst h; simpa [flagNat] using EvE.cond (bc := false) hc (by simp [truthy]) (EvE.const _)
  · simpa [flagNat, h] using EvE.cond (bc := true) hc (by simp [truthy, h]) (EvE.const _)

/-- **`tg3__validate_model` is correct.** -/
theorem validate_model_correct (lc : Locals) (m : Mem) (cb cq mp mq : Nat) (mblk : Block)
    (o : Validate.Options) (mo : Model)
    (h0 : lc 0 = some (.ptr cb cq)) (h1 : lc 1 = some (.ptr mp mq))
    (hc : CtxAt m cb cq) (hO : OptsAt m cb cq o) (hL : ModelLayout m mp mq mblk mo) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3__validate_model.body
      (.ret (some (.int IntTy.u32 (Code.toC (Validate.validate o mo))))) ⟨lc', m, false⟩ := by
  obtain ⟨cblk, hm, hl, ⟨ni, hni, ei, hbi⟩, ⟨nr, hnr, er, hbr⟩, ⟨ns, hns, es, hbs⟩⟩ := hO
  -- the verdict call
  have ai := evOptField (rr := false) h0 hm 216 (by omega) IntTy.i32 rfl hni ei
  have ar := evOptField (rr := false) h0 hm 220 (by omega) IntTy.i32 rfl hnr er
  have as := evOptField (rr := false) h0 hm 4 (by omega) IntTy.u32 rfl hns es
  have asc : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 4))) (.int IntTy.u32 ns) :=
    EvE.cast as (by simp [evalCast, IntTy.u32, IntTy.wrap, IntTy.modulus, IntTy.toInt]; omega)
  have aeq := EvE.bin asc (EvE.cast (EvE.const (.int IntTy.i32 1)) (by rfl))
    (evalBin_eq_u32 ns 1 hns (by decide))
  have fi := evFlagCond ai
  have fr := evFlagCond ar
  have fs : EvE Gen.prog ⟨lc, m, false⟩ (.cond (.bin .eq (some IntTy.u32)
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.field (.var 0) 16) 4)))
      (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
      (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 (flagNat (o.strictness == .strict))) := by
    rw [← hbs]
    by_cases h : ns = 1
    · simpa [flagNat, h] using EvE.cond (bc := true) aeq (by simp [boolVal, truthy, h]) (EvE.const _)
    · simpa [flagNat, h] using EvE.cond (bc := false) aeq (by simp [boolVal, truthy, h]) (EvE.const _)
  rw [hbi] at fi
  rw [hbr] at fr
  have hargs := EvArgs.cons (EvE.var h1) (EvArgs.cons fi (EvArgs.cons fr (EvArgs.cons fs EvArgs.nil)))
  have hcode := EvE.call (p := Gen.prog) (f := 51) (fn := Gen.tg3__validate_code) hargs rfl rfl
    (validate_code_correct_layout _ m true o mo mp mq mblk rfl rfl rfl rfl hL)
  have hset := ExS.set (i := 2) (EvE.cast hcode (castCode _))
  let lc2 := lc.upd 2 (.int IntTy.u32 (Code.toC (Validate.validate o mo)))
  have g0 : lc2 0 = some (.ptr cb cq) := by simp [lc2, Locals.upd, h0]
  have g1 : lc2 1 = some (.ptr mp mq) := by simp [lc2, Locals.upd, h1]
  have pargs : EvArgs Gen.prog ⟨lc2, m, false⟩ [.var 0, .var 1] [.ptr cb cq, .ptr mp mq] :=
    EvArgs.cons (EvE.var g0) (EvArgs.cons (EvE.var g1) EvArgs.nil)
  -- reporting passes
  have bi : ExS Gen.prog ⟨lc2, m, false⟩ (.ite (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 216))
      (.call none 64 [(.var 0), (.var 1)]) .skip) .normal ⟨lc2, m, false⟩ := by
    have a := evOptField (rr := false) g0 hm 216 (by omega) IntTy.i32 rfl hni ei
    by_cases h : ni = 0
    · exact ExS.ite (bc := false) a (by simp [truthy, h]) ExS.skip
    · exact ExS.ite (bc := true) a (by simp [truthy, h])
        (validate_indices_call lc2 m _ cb cq mp mq mblk mo pargs hc hL)
  have br : ExS Gen.prog ⟨lc2, m, false⟩ (.ite (.load (.int IntTy.i32) (.field (.field (.var 0) 16) 220))
      (.call none 66 [(.var 0), (.var 1)]) .skip) .normal ⟨lc2, m, false⟩ := by
    have a := evOptField (rr := false) g0 hm 220 (by omega) IntTy.i32 rfl hnr er
    by_cases h : nr = 0
    · exact ExS.ite (bc := false) a (by simp [truthy, h]) ExS.skip
    · exact ExS.ite (bc := true) a (by simp [truthy, h])
        (validate_resources_call lc2 m _ cb cq mp mq mblk mo pargs hc hL)
  have bs := validate_spec_call lc2 m _ cb cq mp mq mblk mo pargs hc hL.spec
  have hret : ExS Gen.prog ⟨lc2, m, false⟩ (.ret (some (.var 2)))
      (.ret (some (.int IntTy.u32 (Code.toC (Validate.validate o mo))))) ⟨lc2, m, false⟩ :=
    ExS.ret (EvE.var (by simp [lc2, Locals.upd]))
  rw [vm_body_eq]
  exact ⟨lc2, ExS.seq hset (ExS.seq bi (ExS.seq br (ExS.seq bs hret)))⟩

/-- The statement call `d = tg3__validate_model(ctx, m)`: no UB, terminates,
    memory unchanged, and `d` receives `Validate.validate o mo`. -/
theorem validate_model_call (lc : Locals) (m : Mem) (d : Nat) (args : List Expr)
    (cb cq mp mq : Nat) (mblk : Block) (o : Validate.Options) (mo : Model)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr cb cq, .ptr mp mq])
    (hc : CtxAt m cb cq) (hO : OptsAt m cb cq o) (hL : ModelLayout m mp mq mblk mo) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 67 args) .normal
      ⟨lc.upd d (.int IntTy.u32 (Code.toC (Validate.validate o mo))), m, false⟩ := by
  obtain ⟨lc', hb⟩ := validate_model_correct (frameLocals [0, 1] [.ptr cb cq, .ptr mp mq]) m
    cb cq mp mq mblk o mo rfl rfl hc hO hL
  exact ExS.call_dst (fn := Gen.tg3__validate_model) hargs rfl rfl hb

end GlTF.C.Proofs
