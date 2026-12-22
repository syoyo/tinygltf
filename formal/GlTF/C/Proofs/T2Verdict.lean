/-
  T2 verdicts: `tg3__spec_ok` ↔ `Validate.specOk` and
  `tg3__validate_code` ↔ `Validate.validate`.

  `tg3__validate_model` returns `tg3__validate_code`; the whole wrapper,
  reporting passes included, is proved in `T2ValidateModel.lean`.

  `spec_ok_correct` is stated over the per-element mask *calls*
  (`MaskCallsAt`): each one says that the expression-level call of
  `tg3__spec_*_mask` on `&arr[i]` evaluates to the element's mask.  The
  per-struct mask theorems in `T2Spec.lean`/`T2.lean` establish this value
  for a struct at offset 0 in non-read-only mode; instantiating
  `MaskCallsAt` for an array element needs their (mechanical)
  generalisation to arbitrary offsets and read-only mode.
-/
import GlTF.C.Proofs.T2IndicesOk
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Calls of one-argument predicates -/

/-- Bridge from a body refinement to an expression-level call `f(m)`. -/
theorem evCall1 {f : Nat} {fn : Func} (hf : Gen.prog f = some fn)
    (hparams : fn.params = [0]) (lc : Locals) (m : Mem) (rr : Bool) (pv v : Val)
    (h0 : lc 0 = some pv)
    (hbody : ∃ s', ExS Gen.prog ⟨frameLocals [0] [pv], m, true⟩ fn.body (.ret (some v)) s') :
    EvE Gen.prog ⟨lc, m, rr⟩ (.call f [.var 0]) v := by
  obtain ⟨s', hb⟩ := hbody
  have hargs : EvArgs Gen.prog ⟨lc, m, rr⟩ [.var 0] [pv] :=
    EvArgs.cons (EvE.var h0) EvArgs.nil
  exact EvE.call hargs hf (by simp [hparams]) (by rw [hparams]; exact hb)

/-! ## Generic mask loop -/

def maskIdx (po sz : Nat) : Expr :=
  .index (.load .ptr (.field (.var 0) po)) (.var 1) sz

/-- Every expression-level call `f(&arr[i])` (with `i` in local 1 and the
    model pointer in local 0) evaluates to the element's mask. -/
def MaskCallsAt (m : Mem) (mp mq po sz f : Nat) {α : Type} (vals : List α)
    (mk : α → UInt32) : Prop :=
  ∀ i (hi : i < vals.length) (lc : Locals) (rr : Bool),
    lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
    EvE Gen.prog ⟨lc, m, rr⟩ (.call f [maskIdx po sz]) (.int IntTy.u32 (mk vals[i]).toNat)

def maskLoopStmt (co po sz f : Nat) : Stmt :=
  .loop (.ite (.bin .lt (some IntTy.u32) (.var 1) (.load (.int IntTy.u32) (.field (.var 0) co)))
      (.ite (.bin .ne (some IntTy.u32) (.call f [maskIdx po sz]) (.const (.int IntTy.u32 0)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip) .brk)
    rangeLoopStepStmt

theorem maskLoop_exs (m : Mem) (mp mq : Nat) (mblk : Block) (co po sz f : Nat)
    {α : Type} (vals : List α) (mk : α → UInt32)
    (hm : m mp = some mblk) (hb : mq + co + 4 ≤ mblk.length)
    (hcount : List.take 4 (List.drop (mq + co) mblk) = encodeLE 4 vals.length)
    (hlen : vals.length < 4294967296)
    (hcalls : MaskCallsAt m mp mq po sz f vals mk) :
    ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 0) →
      ∃ st', ExS Gen.prog ⟨lc, m, rr⟩ (maskLoopStmt co po sz f)
        (chkO (vals.all (fun x => mk x == 0))) st' ∧
        st'.mem = m ∧ st'.locals 0 = lc 0 := by
  intro lc rr h0 h1
  let n := vals.length
  let okAt : Nat → Bool := fun i => if h : i < n then mk vals[i] == 0 else true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧ st.locals 1 = some (.int IntTy.u32 i)
  let Keep : State → Prop := fun st => st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  have hL := loop_exs_gen Gen.prog n
    (.bin .lt (some IntTy.u32) (.var 1) (.load (.int IntTy.u32) (.field (.var 0) co)))
    (.ite (.bin .ne (some IntTy.u32) (.call f [maskIdx po sz]) (.const (.int IntTy.u32 0)))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    rangeLoopStepStmt okAt Inv Keep
    (fun i st hi hI => by
      obtain ⟨l, mm, r⟩ := st
      obtain ⟨hmm, h0', h1'⟩ := hI
      dsimp only at hmm h0' h1'; subst hmm
      exact EvE.bin (EvE.var h1')
        (evFieldU32 l mm r 0 mp mq mblk h0' hm co n (by omega) hlen hcount)
        (evalBin_lt_u32 i n (by omega) hlen))
    (fun i st hi hI hok => by
      obtain ⟨l, mm, r⟩ := st
      obtain ⟨hmm, h0', h1'⟩ := hI
      dsimp only at hmm h0' h1'; subst hmm
      have hc := hcalls i hi l r h0' h1'
      have hz : (mk vals[i]).toNat = 0 := by
        simp only [okAt, dif_pos hi, beq_iff_eq] at hok; simp [hok]
      have hne : EvE Gen.prog ⟨l, mm, r⟩
          (.bin .ne (some IntTy.u32) (.call f [maskIdx po sz]) (.const (.int IntTy.u32 0)))
          (boolVal false) := by
        have := EvE.bin hc (EvE.const _)
          (evalBin_ne_u32 _ 0 (UInt32.toNat_lt _) (by decide))
        simpa [hz] using this
      refine ⟨⟨l, mm, r⟩, _, ExS.ite (bc := false) hne (truthy_boolVal false) ExS.skip,
        rangeLoopStep_exs l mm r i (by omega) (by omega) h1', rfl, ?_, ?_⟩
      · simp [Locals.upd, h0']
      · simp [Locals.upd])
    (fun i st hi hI hok => by
      obtain ⟨l, mm, r⟩ := st
      obtain ⟨hmm, h0', h1'⟩ := hI
      dsimp only at hmm h0' h1'; subst hmm
      have hc := hcalls i hi l r h0' h1'
      have hnz : (mk vals[i]).toNat ≠ 0 := by
        simp only [okAt, dif_pos hi, beq_eq_false_iff_ne, ne_eq] at hok
        intro h; apply hok; exact UInt32.toNat_inj.mp (by simpa using h)
      have hne : EvE Gen.prog ⟨l, mm, r⟩
          (.bin .ne (some IntTy.u32) (.call f [maskIdx po sz]) (.const (.int IntTy.u32 0)))
          (boolVal true) := by
        have := EvE.bin hc (EvE.const _)
          (evalBin_ne_u32 _ 0 (UInt32.toNat_lt _) (by decide))
        simpa [hnz] using this
      exact ⟨⟨l, mm, r⟩, ExS.ite (bc := true) hne (truthy_boolVal true)
        (ExS.ret (EvE.const _)), rfl, h0'⟩)
    (fun i st hI => ⟨hI.1, hI.2.1⟩)
    0 ⟨lc, m, rr⟩ (Nat.zero_le _) ⟨rfl, h0, h1⟩
  obtain ⟨st', hx, hk1, hk2⟩ := hL
  have hall : okRange okAt (n - 0) 0 = vals.all (fun x => mk x == 0) := by
    simpa using okRange_all vals (fun x => mk x == 0) okAt
      (fun i hi => by simp only [okAt]; rw [dif_pos (show i < n from hi)])
  refine ⟨st', ?_, hk1, by rw [hk2, h0]⟩
  simp only [Nat.sub_zero] at hall
  simp only [Nat.sub_zero, hall] at hx
  exact hx

/-! ## `tg3__spec_ok` -/

/-- Layout and mask-call facts for one mask loop. -/
structure MaskArr (m : Mem) (mp mq : Nat) (mblk : Block) (co po sz f : Nat)
    {α : Type} (vals : List α) (mk : α → UInt32) : Prop where
  bound : mq + co + 4 ≤ mblk.length
  count : List.take 4 (List.drop (mq + co) mblk) = encodeLE 4 vals.length
  len : vals.length < 4294967296
  calls : MaskCallsAt m mp mq po sz f vals mk

abbrev SKeep (m : Mem) (mp mq : Nat) (st : State) : Prop :=
  st.mem = m ∧ st.locals 0 = some (.ptr mp mq)

theorem mask_chain (m : Mem) (mp mq : Nat) (mblk : Block) (hm : m mp = some mblk)
    (co po sz f : Nat) {α : Type} (vals : List α) (mk : α → UInt32)
    (hA : MaskArr m mp mq mblk co po sz f vals mk)
    (rest : Stmt) (r : Bool)
    (hR : ∀ st, SKeep m mp mq st → ∃ s2, ExS Gen.prog st rest (retB r) s2 ∧ SKeep m mp mq s2)
    (st : State) (hI : SKeep m mp mq st) :
    ∃ s2, ExS Gen.prog st
      (.seq (.seq (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (maskLoopStmt co po sz f)) rest)
      (retB (vals.all (fun x => mk x == 0) && r)) s2 ∧ SKeep m mp mq s2 := by
  refine chk_seq _ _ ?_ (fun _ s1 h => hR s1 h) (fun _ h => h)
  obtain ⟨lc, mm, rr⟩ := st
  obtain ⟨hmm, h0⟩ := hI
  dsimp only at hmm h0; subst hmm
  have hZ : ExS Gen.prog ⟨lc, mm, rr⟩
      (.set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨lc.upd 1 (.int IntTy.u32 0), mm, rr⟩ :=
    ExS.set (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
  obtain ⟨s1, hS, hm1, h01⟩ := maskLoop_exs mm mp mq mblk co po sz f vals mk hm hA.bound
    hA.count hA.len hA.calls (lc.upd 1 (.int IntTy.u32 0)) rr
    (by simp [Locals.upd, h0]) (by simp [Locals.upd])
  exact ⟨s1, ExS.seq hZ hS, hm1, by rw [h01]; simp [Locals.upd, h0]⟩

/-- **`tg3__spec_ok` refines `Validate.specOk`**, given the model-mask call
    and the per-element mask calls of the ten arrays. -/
theorem spec_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmodel : ∀ (lc : Locals) (rr : Bool), lc 0 = some (.ptr mp mq) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 38 [.var 0])
        (.int IntTy.u32 (Validate.modelMask mo).toNat))
    (hBuf : MaskArr m mp mq mblk 48 40 128 28 mo.buffers Validate.bufferMask)
    (hBV : MaskArr m mp mq mblk 64 56 128 29 mo.bufferViews Validate.bufferViewMask)
    (hAcc : MaskArr m mp mq mblk 16 8 416 30 mo.accessors Validate.accessorMask)
    (hMesh : MaskArr m mp mq mblk 96 88 120 31 mo.meshes Validate.meshMask)
    (hMat : MaskArr m mp mq mblk 80 72 696 32 mo.materials Validate.materialMask)
    (hCam : MaskArr m mp mq mblk 192 184 312 33 mo.cameras Validate.cameraMask)
    (hSmp : MaskArr m mp mq mblk 176 168 104 34 mo.samplers Validate.samplerMask)
    (hSkin : MaskArr m mp mq mblk 160 152 112 35 mo.skins Validate.skinMask)
    (hLight : MaskArr m mp mq mblk 224 216 232 36 mo.lights Validate.lightMask)
    (hAnim : MaskArr m mp mq mblk 32 24 120 37 mo.animations Validate.animationMask) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_ok.body (retB (Validate.specOk mo)) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  have ch := fun {α : Type} co po sz f (vals : List α) mk hA rest r hR =>
    mask_chain m mp mq mblk hm co po sz f vals mk hA rest r hR
  have R10 := fun st (hI : SKeep m mp mq st) =>
    (⟨st, ExS.ret (EvE.const _), hI⟩ :
      ∃ s2, ExS Gen.prog st (.ret (some (.const (.int IntTy.i32 1)))) (retB true) s2 ∧
        SKeep m mp mq s2)
  have R9 := ch _ _ _ _ _ _ hAnim _ _ R10
  have R8 := ch _ _ _ _ _ _ hLight _ _ R9
  have R7 := ch _ _ _ _ _ _ hSkin _ _ R8
  have R6 := ch _ _ _ _ _ _ hSmp _ _ R7
  have R5 := ch _ _ _ _ _ _ hCam _ _ R6
  have R4 := ch _ _ _ _ _ _ hMat _ _ R5
  have R3 := ch _ _ _ _ _ _ hMesh _ _ R4
  have R2 := ch _ _ _ _ _ _ hAcc _ _ R3
  have R1 := ch _ _ _ _ _ _ hBV _ _ R2
  have R0 := ch _ _ _ _ _ _ hBuf _ _ R1
  -- model mask precheck
  have hmc := hmodel loc ro h0
  let cM : Bool := Validate.modelMask mo == 0
  have hpre : ∃ s1, ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.bin .ne (some IntTy.u32) (.call 38 [.var 0]) (.const (.int IntTy.u32 0)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip) (chkO cM) s1 ∧
      SKeep m mp mq s1 := by
    have hne := EvE.bin hmc (EvE.const _)
      (evalBin_ne_u32 _ 0 (UInt32.toNat_lt _) (by decide))
    by_cases hz : Validate.modelMask mo = 0
    · have hz' : (Validate.modelMask mo).toNat = 0 := by simp [hz]
      refine ⟨⟨loc, m, ro⟩, ?_, rfl, h0⟩
      simp only [cM, hz, beq_self_eq_true, chkO, if_true]
      exact ExS.ite (bc := false) (by simpa [hz'] using hne) (truthy_boolVal false) ExS.skip
    · have hz' : (Validate.modelMask mo).toNat ≠ 0 := by
        intro h; apply hz; exact UInt32.toNat_inj.mp (by simpa using h)
      refine ⟨⟨loc, m, ro⟩, ?_, rfl, h0⟩
      have hb : (Validate.modelMask mo == 0) = false := by simpa using hz
      simp only [cM, hb, chkO]
      exact ExS.ite (bc := true) (by simpa [hz'] using hne) (truthy_boolVal true)
        (ExS.ret (EvE.const _))
  obtain ⟨sF, hF, hK⟩ := chk_seq _ _ hpre (fun _ s1 h => R0 s1 h) (fun _ h => h)
  have key : ∀ b : Bool, b = Validate.specOk mo →
      ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_ok.body (retB b) sF →
      ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__spec_ok.body (retB (Validate.specOk mo)) sF := by
    intro b hb h; subst hb; exact h
  refine ⟨sF, key _ ?_ hF, hK.1, by rw [hK.2, h0]⟩
  simp only [Validate.specOk, Bool.and_true, Bool.and_assoc, cM]

/-! ## `tg3__validate_code` -/

/-- The C value of a `Validate.Code` (`tg3_error_code`). -/
def Code.toC : Validate.Code → Nat
  | .ok => 0
  | .invalidIndex => 31
  | .invalidAccessor => 34
  | .invalidValue => 33

def flagNat (b : Bool) : Nat := if b then 1 else 0

theorem evFlagCheck (lc : Locals) (m : Mem) (rr : Bool) (j f : Nat) (b ok : Bool)
    (hj : lc j = some (.int IntTy.i32 (flagNat b)))
    (hc : EvE Gen.prog ⟨lc, m, rr⟩ (.call f [.var 0]) (.int IntTy.i32 (flagNat ok))) :
    EvE Gen.prog ⟨lc, m, rr⟩ (.land (.var j) (.un .lnot IntTy.i32 (.call f [.var 0])))
      (boolVal (b && !ok)) := by
  cases b
  · exact EvE.land_false (EvE.var hj) (by simp [flagNat, truthy])
  · have hbv : boolVal ok = .int IntTy.i32 (flagNat ok) := by cases ok <;> rfl
    have hl := evLnotBool lc m rr (.call f [.var 0]) ok (by rw [hbv]; exact hc)
    exact EvE.land_true (EvE.var hj) (by simp [flagNat, truthy]) hl (truthy_boolVal _)

/-- **`tg3__validate_code` refines `Validate.validate`**: given the three
    predicate calls (discharged by `indices_ok_correct`, `ranges_ok_correct`
    and `spec_ok_correct` through `evCall1`), the C function returns exactly
    the code of `Validate.validate`. -/
theorem validate_code_correct (loc : Locals) (m : Mem) (ro : Bool) (o : Validate.Options)
    (mo : Model)
    (h1 : loc 1 = some (.int IntTy.i32 (flagNat o.validateIndices)))
    (h2 : loc 2 = some (.int IntTy.i32 (flagNat o.validateRanges)))
    (h3 : loc 3 = some (.int IntTy.i32 (flagNat (o.strictness == .strict))))
    (hI : EvE Gen.prog ⟨loc, m, ro⟩ (.call 23 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.indicesOk mo))))
    (hR : EvE Gen.prog ⟨loc, m, ro⟩ (.call 24 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.rangesOk mo))))
    (hS : EvE Gen.prog ⟨loc, m, ro⟩ (.call 50 [.var 0])
      (.int IntTy.i32 (flagNat (Validate.specOk mo)))) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__validate_code.body
      (.ret (some (.int IntTy.i32 (Code.toC (Validate.validate o mo))))) ⟨loc, m, ro⟩ := by
  have c1 := evFlagCheck loc m ro 1 23 _ _ h1 hI
  have c2 := evFlagCheck loc m ro 2 24 _ _ h2 hR
  have c3 := evFlagCheck loc m ro 3 50 _ _ h3 hS
  have hret : ∀ k : Nat, k < 2147483648 →
      ExS Gen.prog ⟨loc, m, ro⟩ (.ret (some (.const (.int IntTy.i32 k))))
        (.ret (some (.int IntTy.i32 k))) ⟨loc, m, ro⟩ := fun k _ => ExS.ret (EvE.const _)
  show ExS Gen.prog ⟨loc, m, ro⟩
    (.seq (.ite _ (.ret (some (.const (.int IntTy.i32 31)))) .skip)
      (.seq (.ite _ (.ret (some (.const (.int IntTy.i32 34)))) .skip)
        (.seq (.ite _ (.ret (some (.const (.int IntTy.i32 33)))) .skip)
          (.ret (some (.const (.int IntTy.i32 0))))))) _ _
  unfold Validate.validate
  by_cases a : (o.validateIndices && !Validate.indicesOk mo) = true
  · rw [if_pos a]
    exact ExS.seq_ret (ExS.ite (bc := true) c1 (by rw [a]; exact truthy_boolVal true)
      (by simpa [Code.toC] using hret 31 (by decide)))
  rw [if_neg a]
  have a' : (o.validateIndices && !Validate.indicesOk mo) = false := by simpa using a
  refine ExS.seq (ExS.ite (bc := false) c1 (by rw [a']; exact truthy_boolVal false) ExS.skip) ?_
  by_cases b : (o.validateRanges && !Validate.rangesOk mo) = true
  · rw [if_pos b]
    exact ExS.seq_ret (ExS.ite (bc := true) c2 (by rw [b]; exact truthy_boolVal true)
      (by simpa [Code.toC] using hret 34 (by decide)))
  rw [if_neg b]
  have b' : (o.validateRanges && !Validate.rangesOk mo) = false := by simpa using b
  refine ExS.seq (ExS.ite (bc := false) c2 (by rw [b']; exact truthy_boolVal false) ExS.skip) ?_
  have hs : (o.strictness = .strict) = ((o.strictness == .strict) = true) := by simp
  by_cases c : ((o.strictness == .strict) && !Validate.specOk mo) = true
  · have c0 : o.strictness = .strict ∧ Validate.specOk mo = false := by simpa using c
    rw [if_pos (by simp [c0.1, c0.2])]
    exact ExS.seq_ret (ExS.ite (bc := true) c3 (by rw [c]; exact truthy_boolVal true)
      (by simpa [Code.toC] using hret 33 (by decide)))
  · have c' : ((o.strictness == .strict) && !Validate.specOk mo) = false := by simpa using c
    rw [if_neg (by intro h; apply c; simpa using h)]
    exact ExS.seq (ExS.ite (bc := false) c3 (by rw [c']; exact truthy_boolVal false) ExS.skip)
      (by simpa [Code.toC] using hret 0 (by decide))

end GlTF.C.Proofs
