/-
  T5: buffer views.
-/
import GlTF.C.Proofs.T5Objects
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

theorem cast_i32_u32 {n : Nat} (h : n < 4294967296) :
    evalCast IntTy.i32 (.int IntTy.u32 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.i32, IntTy.u32, IntTy.modulus]; omega

/-- `x != 0 && (x < 4 || x > 252)` -/
theorem stride_ev {j : Nat} (x : Int32) (hj : lc j = some (.int IntTy.i32 (GlTF.wrap32 x))) :
    EvE Gen.prog ⟨lc, m, false⟩ (.land (.bin .ne (some IntTy.i32) (.var j) (.const (.int IntTy.i32 0)))
      (.lor (.bin .lt (some IntTy.i32) (.var j) (.const (.int IntTy.i32 4)))
        (.bin .gt (some IntTy.i32) (.var j) (.const (.int IntTy.i32 252)))))
      (boolVal (decide (x ≠ 0 ∧ (x.toInt < 4 ∨ 252 < x.toInt)))) := by
  have hw := w32 x
  have e1 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) hj) (EvE.const (.int IntTy.i32 0))
    (evalBin_ne_i32_gen _ 0 hw (by decide))
  have e2 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) hj) (EvE.const (.int IntTy.i32 4))
    (evalBin_lt_i32_toInt _ 4 hw (by decide))
  have e3 := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) hj) (EvE.const (.int IntTy.i32 252))
    (evalBin_gt_i32_toInt _ 252 hw (by decide))
  have := evLandBool _ _ _ _ _ _ _ e1 (evLorBool _ _ _ _ _ _ _ e2 e3)
  rw [toInt_i32_wrap32'] at this
  have h0 : (x ≠ 0) ↔ x.toInt ≠ 0 := by
    rw [Ne, Ne, ← Int32.toInt_inj]; rfl
  have key : ∀ {e : Expr} (b b' : Bool), b = b' → EvE Gen.prog ⟨lc, m, false⟩ e (boolVal b) →
      EvE Gen.prog ⟨lc, m, false⟩ e (boolVal b') := fun _ _ h h' => h ▸ h'
  refine key _ _ ?_ this
  rw [show IntTy.toInt IntTy.i32 0 = 0 from rfl, show IntTy.toInt IntTy.i32 4 = 4 from rfl,
    show IntTy.toInt IntTy.i32 252 = 252 from rfl,
    show decide (x ≠ 0 ∧ (x.toInt < 4 ∨ 252 < x.toInt)) = decide (x.toInt ≠ 0 ∧ (x.toInt < 4 ∨ 252 < x.toInt)) from
      decide_eq_decide.2 (and_congr h0 Iff.rfl)]
  by_cases h1 : x.toInt = 0 <;> by_cases h2 : x.toInt < 4 <;> by_cases h3 : x.toInt > 252 <;> simp [h1, h2, h3]

theorem bufferView_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_buffer_view 128 BufferViewC FromJson.bufferView := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_buffer_view) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, U q qo 24 0, U q qo 32 0, I q qo 40 0, I q qo 44 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int true "buffer" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.uint64 false "byteOffset" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.uint64 true "byteLength" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.int false "byteStride" (0) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  have hs : I32 q (qo + 40) x4 m := r.now (off := 40) (wd := 4) (by fd_mem)
  refine Goal.seq (ExS.set (v := .int IntTy.i32 (GlTF.wrap32 x4)) (EvE.cast (ld32 (j := 2) (d := 40) (t := IntTy.u32) r.out rfl rfl
    (by omega) hs (w32 x4) rfl) (cast_i32_u32 (w32 x4)))) ?_
  have h3 : ((frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]).upd 3 (.int IntTy.i32 (GlTF.wrap32 x4))) 3 =
    some (.int IntTy.i32 (GlTF.wrap32 x4)) := rfl
  have h0 : ((frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]).upd 3 (.int IntTy.i32 (GlTF.wrap32 x4))) 0 =
    some (.ptr w.cb 0) := rfl
  refine Goal.guard (stride_ev x4 h3) (truthy_boolVal _) (fun hb => ?_) fun hb => ?_
  · refine Goal.err r h0 (by sink_ok) fun m A c r he => ?_
    replace r := r.failed (Q' := False) he
    refine Goal.setU32 (j := 2) 0 r rfl rfl (by omega) (EvE.cast (EvE.const _) (vfree_cast_u32_i32 0 (by omega)))
      fun m A c r => ?_
    norm_run r
    refine Goal.ret (EvE.const _) ⟨⟨_, rfl⟩, ?_⟩
    refine Run.fin (s' := ⟨_, _, _⟩) r ⟨x1, x2, x3, 0, 0⟩ (Or.inr ⟨_, rfl⟩) (fun m h => ?_)
      (fun _ h => h.elim)
    exact ⟨h (I q qo 16 x1) (by fd_mem), h (U q qo 24 x2) (by fd_mem), h (U q qo 32 x3) (by fd_mem),
        h ⟨40, 4, (At · q (qo + 40) (encodeLE 4 0))⟩ (by fd_mem), h (I q qo 44 0) (by fd_mem)⟩
  replace a := a.keep (v := .int IntTy.i32 (GlTF.wrap32 x4)) (j := 3) (by decide) (by decide) (by decide)
  refine Goal.int false "target" (0) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x5 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3, x4.toUInt32, x5⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (U q qo 24 x2) (by fd_mem), h (U q qo 32 x3) (by fd_mem), h (I q qo 40 x4) (by fd_mem), h (I q qo 44 x5) (by fd_mem)⟩
  · simp [FromJson.bufferView, h, of_decide_eq_false hb]

end World
end GlTF.C.Proofs
